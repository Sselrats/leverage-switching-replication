"""Regression checks for the v6.4.4 extension's frozen audit result."""
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import unittest

PACKAGE = Path(__file__).resolve().parents[1] / "formalization/frequency_v644"
spec = spec_from_file_location("frequency_v644_verify", PACKAGE / "verify.py")
extension = module_from_spec(spec)
spec.loader.exec_module(extension)


class FrozenAuditTests(unittest.TestCase):
    def setUp(self):
        self.archive = json.loads((PACKAGE / "source-verification.json").read_text())
        self.sources = dict(self.archive["extension_sha256"])
        self.modules = self.archive["kernel_replayed_modules"]
        self.endpoints = self.archive["required_endpoints"]
        self.kernel = "\n".join(f"replaying {name}" for name in self.modules)
        self.audit = "\n".join(
            [f"FREQUENCY_MODULE {name}" for name in self.modules] +
            [f"FREQUENCY_ENDPOINT {name}" for name in self.endpoints] +
            ["FREQUENCY_AUDIT_OK declarations=77 theorems=52"])

    def test_frozen_result(self):
        result = extension.check_audits(self.kernel, self.audit, self.archive, self.sources)
        self.assertEqual(result["required_endpoints"], self.endpoints)
        self.assertEqual(result["kernel_replayed_modules"], self.modules)

    def test_endpoint_missing_duplicated_or_renamed(self):
        line = "FREQUENCY_ENDPOINT " + self.endpoints[-1]
        for replacement in ("", line + "\n" + line, line + "Changed"):
            with self.subTest(replacement=replacement), self.assertRaisesRegex(ValueError, "endpoints"):
                extension.check_audits(self.kernel, self.audit.replace(line, replacement),
                                       self.archive, self.sources)

    def test_incomplete_kernel_replay(self):
        with self.assertRaisesRegex(ValueError, "modules"):
            extension.check_audits(self.kernel.split("\n", 1)[1], self.audit, self.archive, self.sources)

    def test_omitted_declarations(self):
        with self.assertRaisesRegex(ValueError, "totals"):
            extension.check_audits(self.kernel, self.audit.replace("theorems=52", "theorems=51"),
                                   self.archive, self.sources)
