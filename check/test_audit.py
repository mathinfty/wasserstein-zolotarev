"""Fast regression tests for the audit driver. Run from the repository root."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import replay
import verify


class AuditTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.source = self.folder / "Statement.lean"
        self.source.write_text("theorem test : True := trivial\n", encoding="utf8")
        self.log = self.folder / "Example.log"
        self.report = ("Lean test\nMathlib " + verify.MATHLIB + "\nCommand: lean Example.lean\n"
                       "Source SHA256: abc\nLean exit code: 0\nPASS\n")

    def test_default_directory_is_not_the_distributed_audit(self):
        self.assertEqual(verify.DEFAULT_OUT, verify.ROOT / "tmp" / "audit")
        self.assertEqual(replay.DEFAULT_OUT, verify.DEFAULT_OUT)

    def test_custom_output_does_not_use_the_distributed_log(self):
        source = verify.ROOT / "lean" / "SharpTransport.lean"
        shipped = verify.ROOT / "audit" / "SharpTransport.log"
        version = shipped.read_text(encoding="utf8").splitlines()[0]
        replay.require_report(shipped, replay.digest(source), version)
        with patch.object(replay, "checked_run") as lean:
            with self.assertRaisesRegex(RuntimeError, "Run verify.py first"):
                replay.replay(source.stem, {}, ["lean"], version, 2, self.folder)
            lean.assert_not_called()

    def test_report_must_match_source_and_toolchain_and_pass(self):
        self.log.write_text(self.report, encoding="utf8")
        replay.require_report(self.log, "abc", "Lean test")
        for bad in [self.report.replace("abc", "abcdef"), self.report.replace("Lean test", "Lean old"),
                    self.report.replace(verify.MATHLIB, "wrong"), self.report.replace("code: 0", "code: 1"),
                    self.report.replace("PASS", "BYPASS"), self.report + "FAIL\n"]:
            with self.subTest(report=bad):
                self.log.write_text(bad, encoding="utf8")
                with self.assertRaises(RuntimeError):
                    replay.require_report(self.log, "abc", "Lean test")

    def test_one_report_for_each_public_theorem(self):
        good = "'Paper.test' depends on axioms: [propext]\n"
        self.assertEqual(replay.validate_reports(self.source, good), 1)
        self.assertEqual(replay.validate_reports(self.source,
                         "'Paper.test' does not depend on any axioms\n"), 1)
        for bad in ["", good * 2, good.replace("Paper.test", "Paper.other"),
                    good.replace("propext", "sorryAx")]:
            with self.subTest(output=bad):
                with self.assertRaises(RuntimeError):
                    replay.validate_reports(self.source, bad)


if __name__ == "__main__":
    unittest.main()
