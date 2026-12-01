#!/usr/bin/env python3
"""Adversarial wrapper tests. No Lean build, network request, or source-repo write."""
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

module_path = Path(__file__).resolve().parents[1] / "verify.py"
if not module_path.is_file():
    module_path = Path(__file__).with_name("cir-public-verify.py")
spec = importlib.util.spec_from_file_location("verify", module_path)
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)


def command(path, *args):
    return subprocess.run(["git", "-C", str(path), *args], check=True,
                          text=True, capture_output=True).stdout.strip()


def repository(path):
    path.mkdir(parents=True)
    command(path, "init")
    (path / "Source.lean").write_text("theorem example : True := trivial\n")
    (path / ".gitignore").write_text("ignored.lean\n.lake/\n")
    command(path, "add", ".")
    command(path, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
            "commit", "-m", "fixture")
    return {"name": "fixture", "rev": command(path, "rev-parse", "HEAD"),
            "type": "git", "url": "https://github.com/example/fixture"}


class WrapperTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        (self.root / "verify.py").write_text("# fixture release wrapper\n")
        (self.root / "README.md").write_text("immutable release\n")
        self.manifest()

    def tearDown(self):
        self.temporary.cleanup()

    def manifest(self):
        v.write_json(self.root / v.MANIFEST, {
            "schema_version": 1, "excluded_paths": list(v.EXCLUDED_PATHS),
            "excluded_directory_names": list(v.EXCLUDED_DIRECTORY_NAMES),
            "files": v.inventory(self.root),
        })

    def test_file_check_does_not_claim_proof_validation(self):
        self.assertEqual(v.main(["--check-files"], self.root), 0)
        report = v.load_json(self.root / "validation/files-report.json")
        self.assertEqual(report["status"], "FILES_CHECKED")
        self.assertEqual(report["proof_validation"], "NOT_RUN")

    def test_file_check_preserves_full_validation_report(self):
        original = {"status": "PASSED", "run_id": "earlier-full-validation"}
        v.write_json(self.root / "validation/report.json", original)
        self.assertEqual(v.main(["--check-files"], self.root), 0)
        self.assertEqual(v.load_json(self.root / "validation/report.json"), original)

    def test_changed_and_unlisted_files_fail(self):
        (self.root / "README.md").write_text("changed")
        with self.assertRaisesRegex(v.VerificationError, "changed=.*README"):
            v.check_files(self.root)
        self.manifest()
        (self.root / "Hidden.lean").write_text("axiom unsound : False")
        with self.assertRaisesRegex(v.VerificationError, "unexpected=.*Hidden"):
            v.check_files(self.root)

    def test_added_exclusion_and_duplicate_keys_fail(self):
        manifest = v.load_json(self.root / v.MANIFEST)
        manifest["excluded_paths"].append("Hidden.lean")
        v.write_json(self.root / v.MANIFEST, manifest)
        with self.assertRaisesRegex(v.VerificationError, "exclusions"):
            v.check_files(self.root)
        (self.root / v.MANIFEST).write_text('{"files":{},"files":{}}')
        with self.assertRaisesRegex(v.VerificationError, "Duplicate"):
            v.check_files(self.root)

    def test_unlisted_symlink_directory_fails(self):
        (self.root / "hidden").symlink_to(self.root / "validation", target_is_directory=True)
        (self.root / "validation").mkdir()
        with self.assertRaisesRegex(v.VerificationError, "symlink"):
            v.check_files(self.root)

    def test_dependency_head_and_tracked_dirt_fail(self):
        directory = self.root / "dep"
        entry = repository(directory)
        self.assertEqual(v.inspect_dependency(directory, entry)["revision"], entry["rev"])
        with self.assertRaisesRegex(v.VerificationError, "HEAD mismatch"):
            v.inspect_dependency(directory, {**entry, "rev": "0" * 40})
        (directory / "Source.lean").write_text("axiom unsafe : False")
        with self.assertRaisesRegex(v.VerificationError, "dirty"):
            v.inspect_dependency(directory, entry)

    def test_dependency_untracked_and_ignored_sources_fail(self):
        directory = self.root / "dep"
        entry = repository(directory)
        source = directory / "Extra.lean"
        source.write_text("axiom unsafe : False")
        with self.assertRaisesRegex(v.VerificationError, "dirty"):
            v.inspect_dependency(directory, entry)
        source.unlink()
        (directory / "ignored.lean").write_text("axiom unsafe : False")
        with self.assertRaisesRegex(v.VerificationError, "Ignored untracked"):
            v.inspect_dependency(directory, entry)

    def test_hidden_index_flags_fail(self):
        directory = self.root / "dep"
        entry = repository(directory)
        command(directory, "update-index", "--assume-unchanged", "Source.lean")
        (directory / "Source.lean").write_text("axiom unsafe : False")
        with self.assertRaisesRegex(v.VerificationError, "hidden index"):
            v.inspect_dependency(directory, entry)

    def fake_run(self, fail=False, mutate=None):
        def run(command, cwd, env, stdout, stderr, check):
            if command[-1] == "--version":
                stdout.write("Lean (version 4.34.0, test fixture)\n")
            else:
                if fail:
                    return subprocess.CompletedProcess(command, 1)
                package = Path(cwd)
                report = ({"status": "PASSED", "manuscript_alignment": "MATCH",
                           "audit_summary": "AUDIT_OK declarations=1 theorems=1"}
                          if package.name == "lean" else
                          {"status": "PASSED", "manuscript_alignment": {"status": "MATCH"},
                           "audit": {"summary": "PORT_AUDIT_OK declarations=1 theorems=1 modules=1"}})
                v.write_json(package / "validation/report.json", report)
                if mutate:
                    mutate()
            return subprocess.CompletedProcess(command, 0)
        return run

    def mocked_full(self, fail=False, mutate=None, deps=None):
        for relative in v.PACKAGES:
            (self.root / relative).mkdir(parents=True, exist_ok=True)
        self.manifest()
        v.write_json(self.root / "validation/report.json", {"status": "PASSED", "old": True})
        for relative in v.PACKAGES:
            v.write_json(self.root / relative / "validation/report.json", {"status": "PASSED", "old": True})
        with patch.object(v.shutil, "which", return_value="/fixture/lake"), \
                patch.object(v, "check_dependencies", side_effect=deps or (lambda root: {"dep": {"revision": "a"}})), \
                patch.object(v, "dependency_entries", return_value=[]), \
                patch.object(v.subprocess, "run", side_effect=self.fake_run(fail, mutate)):
            return v.main([], self.root)

    def test_mocked_complete_run_orders_main_before_port(self):
        self.assertEqual(self.mocked_full(), 0)
        report = v.load_json(self.root / "validation/report.json")
        self.assertEqual(report["status"], "PASSED")
        stages = [step["stage"] for step in report["steps"]]
        self.assertLess(stages.index("validate-lean"), stages.index("validate-ito_port"))
        self.assertNotIn(str(self.root), (self.root / "validation/report.json").read_text())

    def test_failed_run_cannot_reuse_stale_pass(self):
        self.assertEqual(self.mocked_full(fail=True), 1)
        report = v.load_json(self.root / "validation/report.json")
        self.assertEqual(report["status"], "FAILED")
        self.assertEqual(report["failed_step"], "validate-lean")
        self.assertNotEqual(v.load_json(self.root / v.PACKAGES[0] / "validation/report.json")["status"], "PASSED")
        self.assertNotIn("old", report)
        self.assertEqual(v.load_json(self.root / v.PACKAGES[1] / "validation/report.json")["status"], "NOT_RUN")

    def test_missing_lake_invalidates_both_old_package_reports(self):
        for relative in v.PACKAGES:
            v.write_json(self.root / relative / "validation/report.json", {"status": "PASSED", "old": True})
        self.manifest()
        with patch.object(v.shutil, "which", return_value=None), \
                patch.object(v.Path, "home", return_value=self.root / "missing-home"):
            self.assertEqual(v.main([], self.root), 1)
        for relative in v.PACKAGES:
            self.assertEqual(v.load_json(self.root / relative / "validation/report.json")["status"], "NOT_RUN")

    def test_zero_exit_without_fresh_report_cannot_reuse_stale_pass(self):
        package = self.root / v.PACKAGES[0]
        v.write_json(package / "validation/report.json", {"status": "PASSED", "old": True})
        with self.assertRaisesRegex(v.VerificationError, "No fresh"):
            v.validate_package(self.root, v.PACKAGES[0], lambda *args: None, "fresh-run")
        self.assertEqual(v.load_json(package / "validation/report.json")["status"], "RUNNING")

    def test_after_build_dependency_drift_fails(self):
        self.assertEqual(self.mocked_full(deps=[{"dep": {"revision": "a"}}, {"dep": {"revision": "b"}}]), 1)
        report = v.load_json(self.root / "validation/report.json")
        self.assertEqual(report["status"], "FAILED")
        self.assertEqual(report["failed_step"], "final_integrity")

    def test_after_build_source_mutation_fails(self):
        def mutate():
            (self.root / "README.md").write_text("modified while building")
        self.assertEqual(self.mocked_full(mutate=mutate), 1)
        self.assertEqual(v.load_json(self.root / "validation/report.json")["status"], "FAILED")

    def test_bad_arguments_and_manifest_fail_closed(self):
        v.write_json(self.root / "validation/report.json", {"status": "PASSED"})
        self.assertNotEqual(v.main(["--nonexistent"], self.root), 0)
        self.assertEqual(v.load_json(self.root / "validation/report.json")["status"], "FAILED")
        v.write_json(self.root / "validation/report.json", {"status": "PASSED"})
        (self.root / v.MANIFEST).unlink()
        self.assertEqual(v.main(["--check-files"], self.root), 1)
        self.assertEqual(v.load_json(self.root / "validation/files-report.json")["status"], "FAILED")

    def test_prepare_fetches_exact_commit_without_update(self):
        origin = self.root / "origin"
        entry = repository(origin)
        # A newer origin commit exists; preparation must still select the pin.
        (origin / "Later.lean").write_text("def later := 1\n")
        command(origin, "add", ".")
        command(origin, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                "commit", "-m", "later")
        destination = self.root / "packages/fixture"
        commands = []
        def run(label, args, cwd):
            args = [str(origin) if value == entry["url"] else value for value in args]
            commands.append(args)
            subprocess.run(args, cwd=cwd, check=True, text=True, capture_output=True)
        with patch.object(v, "dependency_entries", return_value=[("formalization/lean", entry, destination)]):
            v.prepare_dependencies(self.root, run)
        self.assertEqual(command(destination, "rev-parse", "HEAD"), entry["rev"])
        self.assertFalse((destination / "Later.lean").exists())
        self.assertFalse(any("update" in args for args in commands))


if __name__ == "__main__":
    unittest.main(verbosity=2)
