#!/usr/bin/env python3
"""Build, kernel-replay and audit the published v6.4.4 extension."""
from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

PACKAGE = Path(__file__).resolve().parent
ROOT = PACKAGE.parents[1]
sys.path.insert(0, str(ROOT))
import verify as release

ARCHIVE = PACKAGE / "source-verification.json"
OUT = ROOT / "validation/frequency-v644"
REPORT = OUT / "report.json"


def check_inputs(files, archive):
    prefix = PACKAGE.relative_to(ROOT).as_posix() + "/"
    actual = {name.removeprefix(prefix): sha for name, sha in files.items()
              if name.startswith(prefix) and (name.endswith(".lean") or
                                               Path(name).name in release.CONFIG_NAMES)}
    original = dict(archive["extension_sha256"])
    # The author's verifier checked an additional source-workspace snapshot.
    # The public verifier covers the released base and extension via BUNDLE_MANIFEST.
    del original["verify.py"]
    if actual != original:
        raise ValueError("Published Lean sources/configuration differ from the source-workspace record")
    return actual


def check_pins():
    # The extension reuses the exact Git packages prepared for the public Itô port.
    port = PACKAGE.parent / "ito_port"
    manifest = release.load_json(PACKAGE / "lake-manifest.json")
    port_manifest = release.load_json(port / "lake-manifest.json")
    if ((PACKAGE / "lean-toolchain").read_text().strip() != release.TOOLCHAIN or
            (PACKAGE / manifest["packagesDir"]).resolve() != (port / ".lake/packages").resolve()):
        raise ValueError("Extension toolchain or shared dependency location differs from the base")
    deps = manifest["packages"]
    git_pins = sorted((d["name"], d["url"], d["rev"]) for d in deps if d["type"] == "git")
    base_pins = sorted((d["name"], d["url"], d["rev"])
                       for d in port_manifest["packages"] if d["type"] == "git")
    local = sorted((d["name"], (PACKAGE / d["dir"]).resolve()) for d in deps if d["type"] == "path")
    if (git_pins != base_pins or len(git_pins) + len(local) != len(deps) or
            local != [("ito_port", port), ("switching", PACKAGE.parent / "lean")]):
        raise ValueError("Extension dependency pins differ from the verified public siblings")


def check_audits(replay, audit, archive, source_hashes):
    modules = sorted(name[:-5].replace("/", ".") for name in source_hashes
                     if name.endswith(".lean") and name != "Audit.lean")
    replayed = sorted(re.findall(r"^replaying ([\w.]+)$", replay, re.MULTILINE))
    imported = sorted(re.findall(r"\bFREQUENCY_MODULE ([\w.]+)$", audit, re.MULTILINE))
    endpoints = re.findall(r"\bFREQUENCY_ENDPOINT ([\w.]+)$", audit, re.MULTILINE)
    counts = re.findall(r"\bFREQUENCY_AUDIT_OK declarations=(\d+) theorems=(\d+)$", audit, re.MULTILINE)
    expected_counts = [(str(archive["audited_declarations"]), str(archive["audited_theorems"]))]
    if not (modules == imported == replayed == sorted(archive["kernel_replayed_modules"])):
        raise ValueError("Source, kernel replay and audited modules must match the frozen module list")
    if sorted(endpoints) != sorted(archive["required_endpoints"]):
        raise ValueError("Audit endpoints differ from the frozen public theorem list")
    if counts != expected_counts:
        raise ValueError("Declaration/theorem totals differ from the source-workspace audit")
    return dict(kernel_replayed_modules=replayed, required_endpoints=endpoints,
                audited_declarations=int(counts[0][0]), audited_theorems=int(counts[0][1]),
                allowed_transitive_axioms=archive["allowed_transitive_axioms"])


def main():
    report = {"status": "RUNNING", "stage": "release files", "started_utc": release.now()}
    release.write_json(REPORT, report)
    try:
        files = release.check_files(ROOT)
        manifest_hash = release.digest(ROOT / release.MANIFEST)
        archive = release.load_json(ARCHIVE)
        sources = check_inputs(files, archive)
        report.update(manifest_sha256=manifest_hash, release_files=len(files), extension_sha256=sources,
                      source_verification_sha256=release.digest(ARCHIVE))
        report["stage"] = "dependency check"
        check_pins()
        report["dependencies_before"] = release.check_dependencies(ROOT)
        report["external_dependency_checkouts"] = [
            f"{relative}/{entry['name']}" for relative, entry, directory in release.dependency_entries(ROOT)
            if not directory.resolve().is_relative_to(ROOT)]
        report["preexisting_extension_build"] = (PACKAGE / ".lake/build").exists()
        report["preexisting_base_builds"] = {p: (ROOT / p / ".lake/build").exists() for p in release.PACKAGES}
        lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
        env = os.environ.copy()
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR", "MATHLIB_CACHE_GET_URL"):
            env.pop(key, None)
        env.update(ELAN_TOOLCHAIN=release.TOOLCHAIN, LAKE_NO_CACHE="1", MATHLIB_NO_CACHE_ON_UPDATE="1")
        env.setdefault("LEAN_NUM_THREADS", "1")
        env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")

        def run(stage, *args):
            report["stage"] = stage
            release.write_json(REPORT, report)
            log = OUT / f"{stage}.log"
            print(f"Running {stage}...", flush=True)
            with log.open("w", encoding="utf-8") as output:
                result = subprocess.run([lake, *args], cwd=PACKAGE, env=env,
                                        stdout=output, stderr=subprocess.STDOUT)
            report.setdefault("logs_sha256", {})[log.name] = release.digest(log)
            if result.returncode:
                raise ValueError(f"{stage} exited {result.returncode}. See {log.relative_to(ROOT)}")
            return log.read_text(encoding="utf-8")

        version = run("version", "env", "lean", "--version").strip()
        if not re.search(r"\bversion 4\.34\.0(?:,|\s|$)", version):
            raise ValueError(f"Unexpected Lean version: {version}")
        report["lean"] = version
        run("build", "--wfail", "build", "FrequencyV644")
        replay = run("kernel", "env", "leanchecker", "--verbose", "FrequencyV644")
        audit = run("axioms", "env", "lean", "-DwarningAsError=true", "Audit.lean")
        report.update(check_audits(replay, audit, archive, sources))
        report["stage"] = "final integrity"
        report["dependencies_after"] = release.check_dependencies(ROOT)
        if (report["dependencies_after"] != report["dependencies_before"] or
                release.check_files(ROOT) != files or release.digest(ROOT / release.MANIFEST) != manifest_hash):
            raise ValueError("Published inputs or dependencies changed during verification")
        report.update(status="PASSED", stage="complete")
    except (Exception, KeyboardInterrupt) as error:
        report.update(status="FAILED", error=str(error) or "Interrupted")
        print(f"Failed during {report['stage']}: {report['error']}", file=sys.stderr)
    finally:
        report["finished_utc"] = release.now()
        release.write_json(REPORT, report)
    print(f"{report['status']}: {REPORT.relative_to(ROOT)}", flush=True)
    return 0 if report["status"] == "PASSED" else 1


if __name__ == "__main__":
    raise SystemExit(main())
