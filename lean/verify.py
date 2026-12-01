#!/usr/bin/env python3
"""Verify this frozen release; use --prepare once to fetch pinned dependencies.

Python 3.10+, Git and elan/Lake are required for a full validation. --check-files
uses only Python. No command updates manifests or modifies vendored sources.
Only a complete main-then-port validation produces status PASSED.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import uuid

ROOT = Path(__file__).resolve().parent
PACKAGES = ("formalization/lean", "formalization/ito_port")
MANIFEST = "BUNDLE_MANIFEST.json"
EXCLUDED_PATHS = (
    ".git", "validation", "formalization/lean/.lake",
    "formalization/lean/validation", "formalization/ito_port/.lake",
    "formalization/ito_port/validation", "formalization/frequency_v644/.lake",
)
EXCLUDED_DIRECTORY_NAMES = ("__pycache__",)
TOOLCHAIN = "leanprover/lean4:v4.34.0"
MATHLIB_REV = "5ed2965256430c3649e86755f9576b54eca72435"
CONFIG_NAMES = {"lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"}


class VerificationError(Exception):
    pass


def now() -> str:
    return datetime.now(timezone.utc).isoformat()


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_json(path: Path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise VerificationError(f"Duplicate JSON key: {key}")
            result[key] = value
        return result
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def write_json(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(path)


def excluded(relative: str) -> bool:
    return (relative == MANIFEST or
            any(relative == p or relative.startswith(p + "/") for p in EXCLUDED_PATHS) or
            any(p in EXCLUDED_DIRECTORY_NAMES for p in PurePosixPath(relative).parts))


def inventory(root: Path) -> dict[str, str]:
    """Enumerate every release file, independently of the manifest's file list."""
    files = {}
    for directory, dirs, names in os.walk(root, followlinks=False):
        parent = Path(directory)
        kept = []
        for name in sorted(dirs):
            path = parent / name
            relative = path.relative_to(root).as_posix()
            if excluded(relative):
                continue
            if path.is_symlink():
                raise VerificationError(f"Release directory is a symlink: {relative}")
            kept.append(name)
        dirs[:] = kept
        for name in sorted(names):
            path = parent / name
            relative = path.relative_to(root).as_posix()
            if excluded(relative):
                continue
            if path.is_symlink() or not path.is_file():
                raise VerificationError(f"Release file is not a regular file: {relative}")
            files[relative] = digest(path)
    return files


def check_files(root: Path) -> dict[str, str]:
    if (root / MANIFEST).is_symlink():
        raise VerificationError("Release manifest must not be a symlink")
    manifest = load_json(root / MANIFEST)
    if (manifest.get("schema_version") != 1 or
            manifest.get("excluded_paths") != list(EXCLUDED_PATHS) or
            manifest.get("excluded_directory_names") != list(EXCLUDED_DIRECTORY_NAMES)):
        raise VerificationError("Manifest schema/exclusions differ from the fixed release policy")
    expected = manifest.get("files")
    if not isinstance(expected, dict) or not expected:
        raise VerificationError("Manifest has no file hashes")
    for name, sha in expected.items():
        path = PurePosixPath(name)
        if (not name or path.is_absolute() or ".." in path.parts or
                path.as_posix() != name or "\\" in name or excluded(name) or
                not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{64}", sha)):
            raise VerificationError(f"Invalid manifest entry: {name}")
    actual = inventory(root)
    if actual != expected:
        raise VerificationError(
            f"Release hash mismatch: missing={sorted(expected.keys() - actual.keys())}; "
            f"unexpected={sorted(actual.keys() - expected.keys())}; "
            f"changed={sorted(p for p in actual.keys() & expected.keys() if actual[p] != expected[p])}")
    if "verify.py" not in actual:
        raise VerificationError("Manifest must include verify.py itself")
    return actual


def git(directory: Path, *args: str) -> str:
    result = subprocess.run(["git", "-c", "core.fsmonitor=false", "-C", str(directory), *args],
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        raise VerificationError(f"Git check failed in {directory.name}: {result.stderr.strip()}")
    return result.stdout


def dependency_entries(root: Path) -> list[tuple[str, dict, Path]]:
    result = []
    for relative in PACKAGES:
        package = root / relative
        if (package / "lean-toolchain").read_text().strip() != TOOLCHAIN:
            raise VerificationError(f"Unexpected toolchain pin: {relative}")
        manifest = load_json(package / "lake-manifest.json")
        if manifest.get("packagesDir") != ".lake/packages":
            raise VerificationError(f"Unexpected dependency directory: {relative}")
        names = set()
        for entry in manifest["packages"]:
            name = entry["name"]
            if name in names or not re.fullmatch(r"[A-Za-z0-9_-]+", name):
                raise VerificationError(f"Invalid/duplicate dependency name: {name}")
            names.add(name)
            if entry["type"] == "path":
                if (relative != PACKAGES[1] or name != "switching" or
                        entry.get("dir") != "../lean" or
                        (package / entry["dir"]).resolve() != (root / PACKAGES[0]).resolve()):
                    raise VerificationError("Unexpected local dependency")
                continue
            if (entry["type"] != "git" or entry.get("subDir") is not None or
                    not re.fullmatch(r"[0-9a-f]{40}", entry.get("rev", "")) or
                    not entry.get("url", "").startswith("https://github.com/")):
                raise VerificationError(f"Dependency lacks an accepted full Git pin: {name}")
            if name == "mathlib" and entry["rev"] != MATHLIB_REV:
                raise VerificationError("Unexpected mathlib pin")
            result.append((relative, entry, package / ".lake/packages" / name))
        if "mathlib" not in names or (relative == PACKAGES[1] and "switching" not in names):
            raise VerificationError(f"Required dependency missing: {relative}")
    return result


def inspect_dependency(directory: Path, entry: dict) -> dict:
    if not directory.is_dir():
        raise VerificationError(f"Dependency missing: {entry['name']}; run --prepare")
    if Path(git(directory, "rev-parse", "--show-toplevel").strip()).resolve() != directory.resolve():
        raise VerificationError(f"Dependency is not its own Git checkout: {entry['name']}")
    actual = git(directory, "rev-parse", "HEAD").strip()
    if actual != entry["rev"]:
        raise VerificationError(f"Dependency HEAD mismatch: {entry['name']}")
    if git(directory, "status", "--porcelain=v1", "--untracked-files=all"):
        raise VerificationError(f"Dependency is dirty (tracked or untracked files): {entry['name']}")
    # Git's assume-unchanged/skip-worktree flags must not conceal source edits.
    flags = git(directory, "ls-files", "-v", "-z").split("\0")
    if any(record and record[0] != "H" for record in flags):
        raise VerificationError(f"Dependency has hidden index entries: {entry['name']}")
    # Ignored Lean/configuration files can also change compilation. Generated
    # .lake trees and Python bytecode are the only pruned directories here.
    ignored = git(directory, "ls-files", "--others", "--ignored", "--exclude-standard", "-z")
    for name in filter(None, ignored.split("\0")):
        path = PurePosixPath(name)
        if any(part in {".lake", "__pycache__"} for part in path.parts):
            continue
        if path.suffix == ".lean" or path.name in CONFIG_NAMES:
            raise VerificationError(f"Ignored untracked dependency source/config: {entry['name']}/{name}")
    return {"revision": actual, "tracked_and_untracked_clean": True,
            "ignored_source_config_clean": True}


def check_dependencies(root: Path) -> dict:
    return {f"{relative}/{entry['name']}": inspect_dependency(directory, entry)
            for relative, entry, directory in dependency_entries(root)}


def prepare_dependencies(root: Path, run) -> None:
    for relative, entry, directory in dependency_entries(root):
        if directory.exists() or directory.is_symlink():
            inspect_dependency(directory, entry)  # Never repair/overwrite an existing checkout.
            continue
        directory.parent.mkdir(parents=True, exist_ok=True)
        temporary = Path(tempfile.mkdtemp(prefix=f".prepare-{entry['name']}-", dir=directory.parent))
        try:
            commands = (["git", "init", str(temporary)],
                        ["git", "-C", str(temporary), "remote", "add", "origin", entry["url"]],
                        ["git", "-C", str(temporary), "fetch", "--depth", "1", "origin", entry["rev"]],
                        ["git", "-C", str(temporary), "checkout", "--detach", entry["rev"]])
            for index, command in enumerate(commands):
                run(f"prepare-{Path(relative).name}-{entry['name']}-{index}", command, root)
            inspect_dependency(temporary, entry)
            temporary.rename(directory)
        finally:
            if temporary.exists():
                shutil.rmtree(temporary)


def cache_imports(root: Path, relative: str) -> list[str]:
    imports = set()
    for name in inventory(root):
        if name.startswith(relative + "/") and name.endswith(".lean"):
            for line in (root / name).read_text(encoding="utf-8").splitlines():
                if re.match(r"^\s*import\s+", line):
                    imports.update(token for token in line.split()[1:]
                                   if re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_']+)*", token))
    if not imports:
        raise VerificationError(f"No mathlib imports found in {relative}")
    return sorted(imports)


def validate_package(root: Path, relative: str, run, run_id: str) -> dict:
    package = root / relative
    report_path = package / "validation/report.json"
    write_json(report_path, {"status": "RUNNING", "wrapper_run_id": run_id})
    run(f"validate-{package.name}", [sys.executable, str(package / "validate.py")], package)
    result = load_json(report_path)
    if result.get("status") != "PASSED" or result.get("wrapper_run_id") == run_id:
        raise VerificationError(f"No fresh successful report: {relative}")
    if relative == PACKAGES[0]:
        summary = result.get("audit_summary", "")
        if (result.get("manuscript_alignment") != "MATCH" or
                not re.fullmatch(r"AUDIT_OK declarations=\d+ theorems=\d+", summary)):
            raise VerificationError("Fresh main report lacks manuscript alignment/audit summary")
    else:
        summary = result.get("audit", {}).get("summary", "")
        if (result.get("manuscript_alignment", {}).get("status") != "MATCH" or
                not re.fullmatch(r"PORT_AUDIT_OK declarations=\d+ theorems=\d+ modules=\d+", summary)):
            raise VerificationError("Fresh port report lacks manuscript alignment/audit summary")
    return {"status": "PASSED", "summary": summary,
            "raw_report": f"{relative}/validation/report.json", "raw_report_sha256": digest(report_path)}


def main(argv=None, root: Path = ROOT) -> int:
    arguments = list(sys.argv[1:] if argv is None else argv)
    report_name = "files-report.json" if "--check-files" in arguments else "report.json"
    report_path = root / "validation" / report_name
    report = {"status": "RUNNING", "stage": "arguments", "started_utc": now(),
              "run_id": uuid.uuid4().hex, "steps": [], "proof_validation": "NOT_RUN"}

    def save():
        # Published summary is portable; raw logs and original package reports
        # stay in generated, excluded validation directories.
        text = json.dumps(report).replace(str(root), "<BUNDLE_ROOT>")
        text = text.replace(str(Path.home()), "<HOME>")
        write_json(report_path, json.loads(text))

    save()  # Invalidate any previous PASSED result before checking inputs/tools.
    original_manifest_hash = None
    checked_dependencies = False
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR",
                "MATHLIB_CACHE_GET_URL"):
        env.pop(key, None)
    env.update(ELAN_TOOLCHAIN=TOOLCHAIN, LAKE_NO_CACHE="1", MATHLIB_NO_CACHE_ON_UPDATE="1")

    def run(label, command, cwd):
        report["stage"] = label
        log = root / "validation" / f"{label}.log"
        step = {"stage": label, "started_utc": now(), "log": f"validation/{label}.log"}
        report["steps"].append(step)
        save()
        print(f"Running {label}...", flush=True)
        with log.open("w", encoding="utf-8") as output:
            completed = subprocess.run(command, cwd=cwd, env=env, stdout=output,
                                       stderr=subprocess.STDOUT, check=False)
        step.update(returncode=completed.returncode, finished_utc=now(), log_sha256=digest(log))
        save()
        if completed.returncode:
            raise VerificationError(f"{label} failed (exit {completed.returncode}); see validation/{label}.log")
        return log.read_text(encoding="utf-8", errors="replace").strip()

    code = 1
    try:
        parser = argparse.ArgumentParser(description=__doc__)
        options = parser.add_mutually_exclusive_group()
        options.add_argument("--check-files", action="store_true", help="Check release file hashes only; no proof claim")
        options.add_argument("--prepare", action="store_true", help="Fetch exact pinned dependencies/caches, then validate")
        args = parser.parse_args(arguments)
        report["mode"] = "check-files" if args.check_files else "prepare-and-validate" if args.prepare else "validate"
        if not args.check_files:
            for relative in PACKAGES:
                write_json(root / relative / "validation/report.json", {
                    "status": "NOT_RUN", "wrapper_run_id": report["run_id"],
                    "reason": "Current full verification has not validated this package",
                })
        report["stage"] = "release_files"
        before = check_files(root)
        original_manifest_hash = digest(root / MANIFEST)
        report.update(manifest_sha256=original_manifest_hash, release_files=len(before))
        if args.check_files:
            report["status"] = "FILES_CHECKED"
            code = 0
        else:
            report["stage"] = "toolchain"
            lake = shutil.which("lake")
            candidate = Path.home() / ".elan/bin/lake"
            if lake is None and candidate.is_file():
                lake = str(candidate)
            if lake is None:
                raise VerificationError("Lake missing; install elan with the pinned toolchain")
            env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
            if args.prepare:
                prepare_dependencies(root, run)
            report["stage"] = "dependencies_before"
            report["dependencies_before"] = check_dependencies(root)
            checked_dependencies = True
            report["toolchain"] = TOOLCHAIN
            report["build_mode"] = "incremental_lake_build_with_fresh_axiom_audits"
            report["preexisting_build_directories"] = {
                relative: (root / relative / ".lake/build").is_dir() for relative in PACKAGES}
            report["external_dependency_checkouts"] = [
                f"{relative}/{entry['name']}"
                for relative, entry, directory in dependency_entries(root)
                if not directory.resolve().is_relative_to(root.resolve())]
            for relative in PACKAGES:
                version = run(f"lean-version-{Path(relative).name}", [lake, "env", "lean", "--version"], root / relative)
                if not re.search(r"\bversion 4\.34\.0(?:,|\s|$)", version):
                    raise VerificationError(f"Unexpected Lean version: {version}")
            if args.prepare:
                for relative in PACKAGES:
                    run(f"cache-{Path(relative).name}", [lake, "exe", "cache", "get", *cache_imports(root, relative)], root / relative)
                check_dependencies(root)
                check_files(root)
            report["proof_validation"] = "RUNNING"
            report["packages"] = {}
            for relative in PACKAGES:
                report["packages"][relative] = validate_package(root, relative, run, report["run_id"])
            report["proof_validation"] = "PASSED"
            report["status"] = "PASSED"
            code = 0
    except SystemExit as error:
        code = int(error.code or 0)
        report.update(status="NOT_RUN" if code == 0 else "FAILED", error="Argument parsing/help")
    except KeyboardInterrupt:
        code = 130
        report.update(status="FAILED", error="Verification interrupted", failed_step=report["stage"])
    except Exception as error:
        report.update(status="FAILED", error=str(error), failed_step=report["stage"])
    finally:
        # These checks also run after unsuccessful builds/preparation.
        try:
            if original_manifest_hash is not None:
                if digest(root / MANIFEST) != original_manifest_hash:
                    raise VerificationError("Release manifest changed during verification")
                check_files(root)
                report["release_source_stability"] = "UNCHANGED"
            if checked_dependencies:
                report["dependencies_after"] = check_dependencies(root)
                if report["dependencies_after"] != report["dependencies_before"]:
                    raise VerificationError("Dependencies changed during verification")
        except Exception as error:
            code = 1
            report.update(status="FAILED", error=str(error), failed_step="final_integrity")
        if code:
            report["status"] = "FAILED"
            if report["proof_validation"] in {"RUNNING", "PASSED"}:
                report["proof_validation"] = "FAILED"
        report["finished_utc"] = now()
        save()
    print(f"{report['status']}: validation/{report_name}")
    return code


if __name__ == "__main__":
    def interrupted(signum, frame):
        raise KeyboardInterrupt
    signal.signal(signal.SIGTERM, interrupted)
    raise SystemExit(main())
