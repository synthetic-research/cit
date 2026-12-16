#!/usr/bin/env python3
"""Regression tests for check_import_boundary.py."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_import_boundary import FOLDERS, HeaderError, check, imports, main, reach  # noqa: E402


def write_tree(test, contents):
    """Write `contents` (relative path -> text) into a temporary repository for `test`."""
    tmp = tempfile.TemporaryDirectory()
    test.addCleanup(tmp.cleanup)
    repo = Path(tmp.name)
    for rel, text in contents.items():
        path = repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    return repo


def root(*names):
    """The root `TranscendentalSyntax.lean`, importing the given modules."""
    return {"TranscendentalSyntax.lean": "".join(f"import {n}\n" for n in names)}


class ImportsTest(unittest.TestCase):
    def test_header_forms(self):
        text = (
            "module\n"
            "/- a /- nested -/ comment -/\n"
            "public import A.B -- trailing\n"
            "meta import all C\n"
            "import «D».E\n"
            "def x := 1\n"
        )
        self.assertEqual(imports(text), ["A.B", "C", "D.E"])

    def test_fails_closed(self):
        for text in ("/- open\nimport A\n", "import\n", "import A\ndef x := 1\nimport B\n"):
            with self.subTest(text=text), self.assertRaises(HeaderError):
                imports(text)


class CheckTest(unittest.TestCase):
    def test_clean_tree(self):
        repo = write_tree(self, {
            **root("TranscendentalSyntax.Execution.Execution",
                   "TranscendentalSyntax.Execution.Labelled.Union"),
            "TranscendentalSyntax/Terms/Term.lean": "",
            "TranscendentalSyntax/Execution/Execution.lean":
                "import TranscendentalSyntax.Terms.Term\nimport Lean\n",
            # A listed sub-folder of a listed folder is a folder of the library.
            "TranscendentalSyntax/Execution/Labelled/Union.lean":
                "import TranscendentalSyntax.Terms.Term\n",
        })
        self.assertEqual(check(repo), [])

    def test_outside_the_folders(self):
        repo = write_tree(self, {
            **root("TranscendentalSyntax.Old", "TranscendentalSyntax.Execution",
                   "TranscendentalSyntax.Other.A", "TranscendentalSyntax.Width.A",
                   "TranscendentalSyntax.Terms.Term"),
            "TranscendentalSyntax/Terms/Term.lean": "",
            "TranscendentalSyntax/Old.lean": "",
            # A module named like a folder is outside it.
            "TranscendentalSyntax/Execution.lean": "",
            "TranscendentalSyntax/Other/A.lean": "",
            # `Width/` only groups its sub-folders.
            "TranscendentalSyntax/Width/A.lean": "",
        })
        found = check(repo)
        self.assertEqual(len(found), 4)
        self.assertTrue(all("outside the library's folders" in v for v in found))
        self.assertEqual(sorted(v.split(":")[0] for v in found),
                         ["TranscendentalSyntax/Execution.lean", "TranscendentalSyntax/Old.lean",
                          "TranscendentalSyntax/Other/A.lean", "TranscendentalSyntax/Width/A.lean"])

    def test_imports_follow_the_graph(self):
        modules = {
            # Not permitted: the theory of cycles does not depend on width.
            "Cycles/Loop": "import TranscendentalSyntax.Width.Chains.Path\n",
            # Permitted: Cycles/ReverseProbes -> Width/BinaryClauses.
            "Cycles/ReverseProbes/Sound": "import TranscendentalSyntax.Width.BinaryClauses.Size\n",
            # Not permitted: against the edges.
            "Terms/Term": "-- a comment\nimport TranscendentalSyntax.Interactions.Literals\n",
            # Not permitted: no theory imports the audit, and the examples are not theory.
            "Examples/Tools/Classes": "import TranscendentalSyntax.Audit.Witnesses\n",
            # Permitted, through Examples/Staging -> Examples/Tools -> Sources/Tests -> Staging.
            "Audit/Witnesses": "import TranscendentalSyntax.Staging.Expansion\n",
            # Permitted: the same folder.
            "Width/Chains/Path": "import TranscendentalSyntax.Width.Chains.Height\n",
            "Width/Chains/Height": "",
            "Width/BinaryClauses/Size": "",
            "Interactions/Literals": "",
            "Staging/Expansion": "",
        }
        repo = write_tree(self, {
            **root(*(f"TranscendentalSyntax.{m.replace('/', '.')}" for m in modules)),
            **{f"TranscendentalSyntax/{m}.lean": text for m, text in modules.items()},
        })
        self.assertEqual(check(repo), [
            "TranscendentalSyntax/Cycles/Loop.lean:1: imports "
            "TranscendentalSyntax.Width.Chains.Path, but Cycles/ does not reach Width/Chains/",
            "TranscendentalSyntax/Examples/Tools/Classes.lean:1: imports "
            "TranscendentalSyntax.Audit.Witnesses, but Examples/Tools/ does not reach Audit/",
            "TranscendentalSyntax/Terms/Term.lean:2: imports "
            "TranscendentalSyntax.Interactions.Literals, but Terms/ does not reach Interactions/",
        ])

    def test_the_graph_is_closed_and_acyclic(self):
        for folder, targets in FOLDERS.items():
            for target in targets:
                with self.subTest(folder=folder, target=target):
                    self.assertIn(target, FOLDERS)
                    self.assertNotIn(folder, reach(target))

    def test_what_the_graph_guarantees(self):
        theory = [f for f in FOLDERS if not f.startswith(("Examples", "Audit"))]
        for folder in theory:
            with self.subTest(folder=folder):
                self.assertFalse(any(f.startswith(("Examples", "Audit")) for f in reach(folder)))
        self.assertEqual(reach("Cycles"), {"Cycles", "Execution", "Interactions",
                                           "Terms/Unification", "Terms"})

    def test_reachability(self):
        repo = write_tree(self, {
            **root("TranscendentalSyntax.Terms.A"),
            "TranscendentalSyntax/Terms/A.lean": "import TranscendentalSyntax.Terms.B\n",
            "TranscendentalSyntax/Terms/B.lean": "",
            "TranscendentalSyntax/Examples/Tools/Orphan.lean":
                "import TranscendentalSyntax.Terms.A\n",
        })
        found = check(repo)
        self.assertEqual(len(found), 1)
        self.assertIn("Examples/Tools/Orphan.lean", found[0])
        self.assertIn("not reachable", found[0])

    def test_missing_root(self):
        repo = write_tree(self, {"TranscendentalSyntax/Terms/A.lean": ""})
        found = check(repo)
        self.assertTrue(any("root is missing" in v for v in found))
        self.assertTrue(any("Terms/A.lean" in v and "not reachable" in v for v in found))

    def test_header_error_is_a_violation(self):
        repo = write_tree(self, {
            **root("TranscendentalSyntax.Terms.A"),
            "TranscendentalSyntax/Terms/A.lean": "/- never closed\n",
        })
        self.assertTrue(any("unterminated block comment" in v for v in check(repo)))

    def test_main_exit_codes(self):
        good = write_tree(self, {**root()})
        bad = write_tree(self, {**root(), "TranscendentalSyntax/Terms/Orphan.lean": ""})
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(main(["x", str(good)]), 0)
            self.assertEqual(main(["x", str(bad)]), 1)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(["x", str(good / "missing")]), 2)



class OtherLibraryTest(unittest.TestCase):
    """`--library NAME`: a second package's library, such as `TranscendentalSyntaxMathlib`."""

    def package(self, extra):
        return write_tree(self, {
            "TranscendentalSyntaxMathlib.lean": "import TranscendentalSyntaxMathlib.A\n",
            "TranscendentalSyntaxMathlib/A.lean":
                "import TranscendentalSyntaxMathlib.Sub.B\nimport Mathlib.Data.Nat.Basic\n",
            # Any layout under the library's directory.
            "TranscendentalSyntaxMathlib/Sub/B.lean": "import TranscendentalSyntax.Terms.Term\n",
            # Dependencies are not scanned.
            ".lake/packages/mathlib/Mathlib/Data/Nat/Basic.lean": "",
            ".lake/packages/mathlib/TranscendentalSyntaxMathlib/Stray.lean": "",
            **extra,
        })

    def test_clean_package(self):
        self.assertEqual(check(self.package({}), "TranscendentalSyntaxMathlib"), [])

    def test_missing_root_import(self):
        repo = self.package(
            {"TranscendentalSyntaxMathlib/Orphan.lean": "import TranscendentalSyntaxMathlib.A\n"})
        self.assertEqual(check(repo, "TranscendentalSyntaxMathlib"), [
            "TranscendentalSyntaxMathlib/Orphan.lean: is not reachable from "
            "TranscendentalSyntaxMathlib.lean, so Lake does not build it"])

    def test_misplaced_source(self):
        repo = self.package({"Orphan.lean": ""})
        self.assertEqual(check(repo, "TranscendentalSyntaxMathlib"), [
            "Orphan.lean: is outside the library's directory TranscendentalSyntaxMathlib/"])

    def test_missing_root(self):
        repo = write_tree(self, {"TranscendentalSyntaxMathlib/A.lean": ""})
        found = check(repo, "TranscendentalSyntaxMathlib")
        self.assertTrue(any("TranscendentalSyntaxMathlib.lean: the root is missing" in v
                            for v in found))
        self.assertTrue(any("TranscendentalSyntaxMathlib/A.lean" in v and "not reachable" in v
                            for v in found))

    def test_core_rules_unchanged(self):
        # The core's folder rule still applies to the core, and only to it.
        repo = write_tree(self, {**root(), "TranscendentalSyntax/Stray.lean": "",
                                 "Stray.lean": ""})
        self.assertEqual(check(repo), [
            "TranscendentalSyntax/Stray.lean: is outside the library's folders (FOLDERS in "
            "check_import_boundary.py)",
            "TranscendentalSyntax/Stray.lean: is not reachable from TranscendentalSyntax.lean, "
            "so Lake does not build it"])

    def test_main_with_library(self):
        good = self.package({})
        bad = self.package({"TranscendentalSyntaxMathlib/Orphan.lean": ""})
        lib = "TranscendentalSyntaxMathlib"
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(main(["x", "--library", lib, str(good)]), 0)
            self.assertEqual(main(["x", "--library", lib, str(bad)]), 1)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(["x", "--library"]), 2)
            self.assertEqual(main(["x", "--library", lib, str(good), "extra"]), 2)


if __name__ == "__main__":
    unittest.main()
