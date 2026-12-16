#!/usr/bin/env python3
"""Regression tests for compare_declarations.py."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from compare_declarations import main  # noqa: E402

FLIP = [
    "T.Sign.flip\tkind\tdefinition",
    "T.Sign.flip\ttype\t(∀()a:`T.Sign. `T.Sign)",
    "T.Sign.flip\tvalue\tv1",
]


class CompareTest(unittest.TestCase):
    def write(self, *lines):
        """A list file with the given lines."""
        tmp = tempfile.NamedTemporaryFile("w", suffix=".tsv", delete=False, encoding="utf-8")
        self.addCleanup(Path(tmp.name).unlink)
        tmp.write("".join(line + "\n" for line in lines))
        tmp.close()
        return tmp.name

    def run_main(self, before, after):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            status = main(["--before", *before, "--after", *after])
        return status, out.getvalue()

    def test_equal_lists_agree(self):
        status, out = self.run_main([self.write(*FLIP)], [self.write(*reversed(FLIP))])
        self.assertEqual(status, 0)
        self.assertIn("definition: 1 before, 1 after", out)
        self.assertIn("The 1 declarations agree.", out)

    def test_changed_value_is_reported(self):
        changed = FLIP[:2] + ["T.Sign.flip\tvalue\tv2"]
        status, out = self.run_main([self.write(*FLIP)], [self.write(*changed)])
        self.assertEqual(status, 1)
        self.assertIn("changed: T.Sign.flip: value", out)

    def test_missing_and_new_names_are_reported(self):
        renamed = [line.replace("T.Sign.flip", "T.Sign.swap") for line in FLIP]
        status, out = self.run_main([self.write(*FLIP)], [self.write(*renamed)])
        self.assertEqual(status, 1)
        self.assertIn("only before: T.Sign.flip", out)
        self.assertIn("only after: T.Sign.swap", out)

    def test_lists_of_one_side_are_read_together(self):
        sign = ["T.Sign\tkind\tinductive", "T.Sign\ttype\tSort(1)"]
        status, _ = self.run_main(
            [self.write(*FLIP, *sign)], [self.write(*FLIP), self.write(*sign)])
        self.assertEqual(status, 0)

    def test_repeated_private_names_must_match_in_number(self):
        lemma = ["private T.aux\tkind\ttheorem", "private T.aux\ttype\tP"]
        status, out = self.run_main([self.write(*lemma, *lemma)], [self.write(*lemma)])
        self.assertEqual(status, 1)
        self.assertIn("changed: private T.aux: kind, type", out)

    def test_malformed_line_is_refused(self):
        with self.assertRaises(SystemExit):
            self.run_main([self.write("no tabs here")], [self.write(*FLIP)])


if __name__ == "__main__":
    unittest.main()
