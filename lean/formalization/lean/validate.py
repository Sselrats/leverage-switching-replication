#!/usr/bin/env python3
"""Build the pinned project and audit declarations in every Switching module."""

from __future__ import annotations

import hashlib
import json
import os
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
from datetime import datetime, timezone


ROOT = Path(__file__).resolve().parent
OUT = ROOT / "validation"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_hashes() -> dict[str, str]:
    files = [ROOT / name for name in (
        "Switching.lean", "Audit.lean", "lean-toolchain", "lakefile.toml",
        "lake-manifest.json", "validate.py", "source-baseline.json",
    )]
    files.extend(sorted((ROOT / "Switching").rglob("*.lean")))
    return {str(p.relative_to(ROOT)): digest(p) for p in files}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", action="store_true",
                        help="Install pinned Lake dependencies and fetch only required mathlib caches.")
    args = parser.parse_args()
    lake = shutil.which("lake")
    if lake is None:
        candidate = Path.home() / ".elan" / "bin" / "lake"
        if candidate.is_file():
            lake = str(candidate)
    if lake is None:
        print("Lake is missing. Install elan, then run this command again.", file=sys.stderr)
        return 1

    OUT.mkdir(exist_ok=True)
    report_path = OUT / "report.json"
    # A failed new validation must never leave a stale successful report.
    report = {
        "status": "RUNNING",
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "scope": "Analytic, measure-level and partial probabilistic results under explicit hypotheses; not a CIR verification.",
    }
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    env = os.environ.copy()
    env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    # Avoid Lake's separate Reservoir barrel downloads. The explicit mathlib
    # cache command below still fetches the pinned Lean library artifacts.
    env["LAKE_NO_CACHE"] = "1"
    steps = [
        ("build", [lake, "--wfail", "build"]),
        ("axioms", [lake, "env", "lean", "-DwarningAsError=true", "Audit.lean"]),
    ]
    if args.prepare:
        imports = set()
        for path in (ROOT / "Switching").rglob("*.lean"):
            for line in path.read_text().splitlines():
                if line.startswith("import Mathlib."):
                    imports.add(line.split()[1])
        if not imports:
            print("No mathlib imports found; refusing an empty cache request.", file=sys.stderr)
            report.update(status="FAILED", failed_step="prepare_imports")
            report_path.write_text(json.dumps(report, indent=2) + "\n")
            return 1
        steps = [("update", [lake, "update"]),
                 ("cache", [lake, "exe", "cache", "get", *sorted(imports)])] + steps
    for label, cmd in steps:
        print(f"Running {label}...", flush=True)
        if label == "build":
            build_sources = source_hashes()
        result = subprocess.run(cmd, cwd=ROOT, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (OUT / f"{label}.log").write_text(result.stdout)
        if result.returncode or (label == "axioms" and "AUDIT_OK" not in result.stdout):
            report.update(status="FAILED", failed_step=label,
                          returncode=result.returncode)
            report_path.write_text(json.dumps(report, indent=2) + "\n")
            print(result.stdout, file=sys.stderr)
            return 1
        if label == "axioms":
            expected_modules = {"Switching"} | {
                ".".join(path.relative_to(ROOT).with_suffix("").parts)
                for path in (ROOT / "Switching").rglob("*.lean")
            }
            audited_modules = {
                line.removeprefix("AUDIT_MODULE ").strip()
                for line in result.stdout.splitlines() if line.startswith("AUDIT_MODULE ")
            }
            missing_modules = sorted(expected_modules - audited_modules)
            if missing_modules:
                report.update(status="FAILED", failed_step="module_coverage",
                              missing_modules=missing_modules)
                report_path.write_text(json.dumps(report, indent=2) + "\n")
                print(f"Modules omitted from audit: {missing_modules}", file=sys.stderr)
                return 1
            report["audited_modules"] = sorted(audited_modules)
            report["audit_summary"] = next(
                line for line in result.stdout.splitlines() if "AUDIT_OK" in line
            )

    final_sources = source_hashes()
    if build_sources != final_sources:
        changed = sorted(p for p in build_sources.keys() | final_sources.keys()
                         if build_sources.get(p) != final_sources.get(p))
        report.update(status="FAILED", failed_step="source_stability", changed_sources=changed)
        report_path.write_text(json.dumps(report, indent=2) + "\n")
        print(f"Sources changed during validation; rerun: {changed}", file=sys.stderr)
        return 1
    baseline_path = ROOT / "source-baseline.json"
    if baseline_path.exists():
        baseline = json.loads(baseline_path.read_text())
        report["manuscript_version"] = baseline["version"]
        report["manuscript_snapshot_commit"] = baseline["commit"]
        report["manuscript_snapshot_kind"] = baseline.get("snapshot_kind", "git_commit")
        report["manuscript_workspace_head"] = baseline.get("workspace_head")
        drift = [p for p, sha in baseline["sha256"].items()
                 if not (ROOT.parent.parent / p).exists() or
                 digest(ROOT.parent.parent / p) != sha]
        report["manuscript_alignment"] = "REVIEW_REQUIRED" if drift else "MATCH"
        report["changed_manuscripts"] = drift
    report["sha256"] = final_sources
    report["status"] = "PASSED"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report["audit_summary"])
    print(f"Validation report: {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
