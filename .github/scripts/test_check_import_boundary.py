#!/usr/bin/env python3
"""Regression tests for check_import_boundary.py."""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_import_boundary import (  # noqa: E402
    FOLDERS, PACKAGE, PACKAGE_FOLDERS, HeaderError, check, header, imports, main, package_reach,
    reach, read_lean_imports)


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

    def test_comments_are_whitespace(self):
        # Lean reads each of these headers as importing the scanner: a comment separates tokens
        # as whitespace does, so `import/- c -/Name` is an import of `Name`.
        for text in ("import/- separator -/TranscendentalSyntax.Width.Scanner.Scanner\n",
                     "import/- a /- nested -/ b -/«TranscendentalSyntax».Width.«Scanner».Scanner\n",
                     "import--comment\nTranscendentalSyntax.Width.Scanner.Scanner\n"):
            with self.subTest(text=text):
                self.assertEqual(imports(text), ["TranscendentalSyntax.Width.Scanner.Scanner"])
        self.assertEqual(imports("import A/- c -/import B\n"), ["A", "B"])

    def test_lines(self):
        # A comment over several lines keeps the lines of what follows it.
        text = "-- c\nimport A\nimport/- x\n y -/B import--c\n  C\n/-! doc -/\ndef f := 1\n"
        self.assertEqual(header(text), [("A", 2), ("B", 4), ("C", 5)])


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
            # Not permitted: the theory of cycles does not depend on binary clauses.
            "Cycles/Loop": "import TranscendentalSyntax.Width.BinaryClauses.Size\n",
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
            "TranscendentalSyntax.Width.BinaryClauses.Size, but Cycles/ does not reach "
            "Width/BinaryClauses/",
            "TranscendentalSyntax/Examples/Tools/Classes.lean:1: imports "
            "TranscendentalSyntax.Audit.Witnesses, but Examples/Tools/ does not reach Audit/",
            "TranscendentalSyntax/Terms/Term.lean:2: imports "
            "TranscendentalSyntax.Interactions.Literals, but Terms/ does not reach Interactions/",
        ])

    def test_commented_imports_follow_the_graph(self):
        repo = write_tree(self, {
            **root("TranscendentalSyntax.Cycles.Loop", "TranscendentalSyntax.Cycles.Words",
                   "TranscendentalSyntax.Width.Scanner.Scanner"),
            # Not permitted, with a comment between the keyword and the module.
            "TranscendentalSyntax/Cycles/Loop.lean":
                "import TranscendentalSyntax.Execution.Execution\n"
                "import/- separator -/TranscendentalSyntax.Width.Scanner.Scanner\n",
            # Permitted, with a comment in the same place.
            "TranscendentalSyntax/Cycles/Words.lean":
                "import /- a comment -/ TranscendentalSyntax.Execution.Execution\n",
            "TranscendentalSyntax/Execution/Execution.lean": "",
            "TranscendentalSyntax/Width/Scanner/Scanner.lean": "",
        })
        self.assertEqual(check(repo), [
            "TranscendentalSyntax/Cycles/Loop.lean:2: imports "
            "TranscendentalSyntax.Width.Scanner.Scanner, but Cycles/ does not reach "
            "Width/Scanner/",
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
                                           "Width/Chains", "Terms/Unification", "Terms"})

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



class PackageTest(unittest.TestCase):
    """`--library TranscendentalSyntaxMathlib`: the second package, with its own folders and graph."""

    def tree(self, modules):
        """A package whose root imports `modules` (path under the library -> text)."""
        return write_tree(self, {
            f"{PACKAGE}.lean": "".join(f"import {PACKAGE}.{m.replace('/', '.')}\n"
                                       for m in modules),
            **{f"{PACKAGE}/{m}.lean": text for m, text in modules.items()},
        })

    def test_clean_package(self):
        repo = self.tree({
            "Algebra/Exponential": "import Mathlib.RingTheory.PowerSeries.Basic\n",
            "ContractionSystems/Classes": f"import {PACKAGE}.Algebra.Exponential\n",
            # The one core module that ExecutionRules/ may import.
            "ExecutionRules/Rules": "import TranscendentalSyntax.Interactions.Sign\n",
            # Through the core's Ground/, which reaches the core's Execution/.
            "Lists/AtOne/Series": "import TranscendentalSyntax.Execution.Execution\n",
        })
        self.assertEqual(check(repo, PACKAGE), [])

    def test_outside_the_folders(self):
        repo = self.tree({
            "Old": "",
            # `Lists/` and `Lists/Execution/` only group their sub-folders.
            "Lists/A": "",
            "Lists/Execution/B": "",
            "Other/C": "",
        })
        found = check(repo, PACKAGE)
        self.assertEqual(sorted(v.split(":")[0] for v in found), [
            f"{PACKAGE}/Lists/A.lean", f"{PACKAGE}/Lists/Execution/B.lean", f"{PACKAGE}/Old.lean",
            f"{PACKAGE}/Other/C.lean"])
        self.assertTrue(all("outside the library's folders (PACKAGE_FOLDERS in " in v
                            for v in found))

    def test_imports_follow_the_graph(self):
        repo = self.tree({
            # Not permitted: the types do not depend on the list model.
            "Types/Types": f"import {PACKAGE}.Lists.Families.Orbits\n",
            # Not permitted: ExecutionRules/ imports the core's signs and nothing else of it.
            "ExecutionRules/Rules": "import TranscendentalSyntax.Interactions.Sign\n"
                                    "import TranscendentalSyntax.Interactions.Literals\n",
            # Not permitted: the algebra imports nothing of the core.
            "Algebra/Exponential": "import TranscendentalSyntax.Terms.Term\n",
            # Not permitted: Lists/AtOne/ does not reach the core's width.
            "Lists/AtOne/Series": "import TranscendentalSyntax.Width.Chains.Path\n",
            # Permitted, through Lists/Cycles -> Lists/Translation -> Lists/Execution/Weighted.
            "Lists/Cycles/Counters/Unary": f"import {PACKAGE}.Lists.Execution.Weighted.Weights\n"
                                           f"import {PACKAGE}.Algebra.Matrix.Boundary.Finite\n",
            # Permitted: the core's Cycles/Counters/ and what it reaches.
            "Lists/Cycles/Counters/Tuple": "import TranscendentalSyntax.Cycles.Counters.Tuple\n"
                                           "import TranscendentalSyntax.Execution.Execution\n",
            # Permitted: Lists/Families -> Lists/Execution/Weighted, and through it the core's
            # Execution/ (the owner's decision of 2026-12-16).
            "Lists/Families/Classes": f"import {PACKAGE}.Lists.Execution.Weighted.Weights\n"
                                      "import TranscendentalSyntax.Execution.Execution\n",
            "Lists/Families/Orbits": "",
            "Lists/Execution/Weighted/Weights": "",
            "Algebra/Matrix/Boundary/Finite": "",
            # Permitted: the core's modules Staging/Expansion and Staging/Contraction. Not
            # permitted: any other module of the core's Staging/.
            "Width/Decorations": "import TranscendentalSyntax.Staging.Expansion\n"
                                 "import TranscendentalSyntax.Staging.Staging\n",
            "Width/MatchingContraction": "import TranscendentalSyntax.Staging.Contraction\n",
        })
        self.assertEqual(sorted(check(repo, PACKAGE)), [
            f"{PACKAGE}/Algebra/Exponential.lean:1: imports TranscendentalSyntax.Terms.Term, but "
            "Algebra/ does not reach the core's Terms/",
            f"{PACKAGE}/ExecutionRules/Rules.lean:2: imports "
            "TranscendentalSyntax.Interactions.Literals, but ExecutionRules/ does not reach the "
            "core's Interactions/",
            f"{PACKAGE}/Lists/AtOne/Series.lean:1: imports TranscendentalSyntax.Width.Chains.Path, "
            "but Lists/AtOne/ does not reach the core's Width/Chains/",
            f"{PACKAGE}/Types/Types.lean:1: imports {PACKAGE}.Lists.Families.Orbits, but Types/ "
            "does not reach Lists/Families/",
            f"{PACKAGE}/Width/Decorations.lean:2: imports TranscendentalSyntax.Staging.Staging, "
            "but Width/ does not reach the core's Staging/",
        ])

    def test_the_graph_is_closed_and_acyclic(self):
        for folder, targets in PACKAGE_FOLDERS.items():
            for target in targets:
                with self.subTest(folder=folder, target=target):
                    if target.startswith("core:"):
                        core = target[len("core:"):]
                        self.assertTrue(core in FOLDERS or core.rpartition("/")[0] in FOLDERS)
                    else:
                        self.assertIn(target, PACKAGE_FOLDERS)
                        self.assertNotIn(folder, package_reach(target))

    def test_what_the_graph_guarantees(self):
        # Outside Lists/, Width/, Unification/ and EquationalTheories/, no folder reaches the list
        # model, and the only core module reached is the one of signs, from ExecutionRules/ and
        # ProofNets/.
        for folder in PACKAGE_FOLDERS:
            if folder.startswith("Lists/") or folder in {"Width", "Unification",
                                                         "EquationalTheories"}:
                continue
            with self.subTest(folder=folder):
                reached = package_reach(folder)
                self.assertFalse(any(f.startswith("Lists/") for f in reached))
                self.assertLessEqual({f for f in reached if f.startswith("core:")},
                                     {"core:Interactions/Sign"})
        self.assertEqual(package_reach("ExecutionRules"),
                         {"ExecutionRules", "core:Interactions/Sign"})
        # The equational theories reach the core's module of ranked terms only.
        self.assertEqual(package_reach("EquationalTheories"),
                         {"EquationalTheories", "core:Sources/RankedTerms"})
        # The classical cases reach the configuration algebra, with what it reaches, the
        # boundary elimination of matrices, with the matrices, and the interaction graphs of
        # Analysis, which reaches nothing else; no other folder reaches them.
        self.assertEqual(package_reach("Analysis"), {"Analysis"})
        self.assertEqual(package_reach("Lists/Classical"),
                         {"Lists/Classical", "Lists/ConfigurationAlgebra", "ContractionSystems",
                          "Algebra", "core:Interactions", "core:Terms/Unification", "core:Terms",
                          "Algebra/Matrix/Boundary", "Algebra/Matrix", "Analysis"})
        for folder in PACKAGE_FOLDERS:
            if folder != "Lists/Classical":
                self.assertNotIn("Lists/Classical", package_reach(folder))
        # Ranked lists modulo a theory reach the equational theories and the configuration
        # algebra, and through it the contraction systems; no other folder reaches them.
        self.assertEqual(package_reach("Lists/ModuloTheories"),
                         {"Lists/ModuloTheories", "EquationalTheories", "core:Sources/RankedTerms",
                          "Lists/ConfigurationAlgebra", "ContractionSystems", "Algebra",
                          "core:Interactions", "core:Terms/Unification", "core:Terms"})
        for folder in PACKAGE_FOLDERS:
            if folder != "Lists/ModuloTheories":
                self.assertNotIn("Lists/ModuloTheories", package_reach(folder))
        # Width/ extends the core's Width/Chains/ and Width/Patterns/: it reaches those folders,
        # with what they reach in the core, the independent unification theory, and two modules
        # of the core's Staging/, not the folder: Staging/Expansion, for expanding the matchings
        # of the programme of decorations, and Staging/Contraction, for contracting matchings
        # into decorations.
        self.assertEqual(package_reach("Unification"),
                         {"Unification", "core:Terms/Unification", "core:Terms"})
        self.assertEqual(package_reach("Width"),
                         {"Width", "Unification", "core:Width/Chains", "core:Width/Patterns",
                          "core:Width/BinaryClauses", "core:Ground", "core:Execution",
                          "core:Interactions", "core:Terms/Unification", "core:Terms",
                          "core:Staging/Contraction", "core:Staging/Expansion"})
        self.assertNotIn("core:Staging", package_reach("Width"))
        # The typed graphs and their based ops reach only the abstract contraction systems.
        self.assertEqual(package_reach("FeynmanCategories"),
                         {"FeynmanCategories", "ContractionSystems", "Algebra"})
        # An edge to a core folder brings what that folder reaches in the core.
        self.assertLessEqual({"core:Ground", "core:Execution", "core:Interactions",
                              "core:Terms/Unification", "core:Terms"},
                             package_reach("Lists/AtOne"))
        # The connection I2: the series at 1 are a model of the rules of execution, in
        # Lists/AtOne/Prog/, which reaches both; Lists/AtOne/ itself does not reach the rules.
        self.assertLessEqual({"Lists/AtOne", "ExecutionRules"}, package_reach("Lists/AtOne/Prog"))
        self.assertNotIn("ExecutionRules", package_reach("Lists/AtOne"))
        # Paper III's logic on the series at 1, in Lists/AtOne/Logic/, reaches their Prog and the
        # connections of Prog with types; neither reaches it back.
        self.assertLessEqual({"Lists/AtOne/Prog", "Connections", "Types"},
                             package_reach("Lists/AtOne/Logic"))
        self.assertNotIn("Lists/AtOne/Logic", package_reach("Lists/AtOne/Prog"))
        self.assertNotIn("Lists/AtOne/Logic", package_reach("Connections"))
        # The graphs and the proof nets are combinatorics: Graphs/ reaches nothing but Mathlib, and
        # ProofNets/ reaches Graphs/ and the core's module of signs. The logic on the series at 1
        # reaches both.
        self.assertEqual(package_reach("Graphs"), {"Graphs"})
        self.assertEqual(package_reach("ProofNets"),
                         {"ProofNets", "Graphs", "core:Interactions/Sign"})
        self.assertLessEqual({"ProofNets", "Graphs"}, package_reach("Lists/AtOne/Logic"))
        # The uniform points of formulas over any model of execution in one set of symbols reach
        # the proof nets, for their formulas, linkings and proofs, and nothing of the list model.
        self.assertEqual(package_reach("UniformPoints"),
                         {"UniformPoints", "ProofNets", "Graphs", "core:Interactions/Sign"})
        # The series at 1 are such a model: the logic on them reaches the uniform points.
        self.assertIn("UniformPoints", package_reach("Lists/AtOne/Logic"))


class LeanImportsTest(unittest.TestCase):
    """`--lean-imports FILE`: the imports that Lean read, from `CheckImports.lean --imports FILE`."""

    def tree(self):
        return write_tree(self, {
            **root("TranscendentalSyntax.Cycles.Loop"),
            "TranscendentalSyntax/Cycles/Loop.lean":
                "import TranscendentalSyntax.Execution.Execution\n",
            "TranscendentalSyntax/Execution/Execution.lean": "",
        })

    def lean(self, loop):
        """Lean's reading, with its implicit `Init`, and the imports `loop` for `Cycles/Loop`."""
        return {
            "TranscendentalSyntax": ["Init", "TranscendentalSyntax.Cycles.Loop"],
            "TranscendentalSyntax.Cycles.Loop": ["Init", *loop],
            "TranscendentalSyntax.Execution.Execution": ["Init"],
        }

    def test_agreement(self):
        lean = self.lean(["TranscendentalSyntax.Execution.Execution"])
        self.assertEqual(check(self.tree(), lean_imports=lean), [])

    def test_disagreement(self):
        # Lean reads an import that this check's reading of the header does not show: it is
        # reported, and the graph is checked with Lean's imports.
        lean = self.lean(["TranscendentalSyntax.Execution.Execution",
                          "TranscendentalSyntax.Width.BinaryClauses.Size"])
        self.assertEqual(check(self.tree(), lean_imports=lean), [
            "TranscendentalSyntax/Cycles/Loop.lean: imports TranscendentalSyntax.Execution."
            "Execution, TranscendentalSyntax.Width.BinaryClauses.Size of the project as Lean "
            "reads it, but TranscendentalSyntax.Execution.Execution as this check reads it",
            "TranscendentalSyntax/Cycles/Loop.lean: imports "
            "TranscendentalSyntax.Width.BinaryClauses.Size, but Cycles/ does not reach "
            "Width/BinaryClauses/",
        ])

    def test_file_and_main(self):
        repo = self.tree()
        good = repo / "good.tsv"
        good.write_text("TranscendentalSyntax\tInit\tTranscendentalSyntax.Cycles.Loop\n"
                        "TranscendentalSyntax.Cycles.Loop\tInit\t"
                        "TranscendentalSyntax.Execution.Execution\n"
                        "TranscendentalSyntax.Execution.Execution\tInit\n", encoding="utf-8")
        bad = repo / "bad.tsv"
        bad.write_text("TranscendentalSyntax.Cycles.Loop\t"
                       "TranscendentalSyntax.Width.BinaryClauses.Size\n", encoding="utf-8")
        self.assertEqual(read_lean_imports(good)["TranscendentalSyntax.Execution.Execution"],
                         ["Init"])
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(main(["x", "--lean-imports", str(good), str(repo)]), 0)
            self.assertEqual(main(["x", "--lean-imports", str(bad), str(repo)]), 1)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(["x", "--lean-imports", str(repo / "missing.tsv"), str(repo)]),
                             2)
            self.assertEqual(main(["x", "--lean-imports"]), 2)


class OtherLibraryTest(unittest.TestCase):
    """`--library NAME` for a library with no folders listed: any layout under `NAME/`."""

    def package(self, extra):
        return write_tree(self, {
            "OtherLibrary.lean": "import OtherLibrary.A\n",
            "OtherLibrary/A.lean": "import OtherLibrary.Sub.B\nimport Mathlib.Data.Nat.Basic\n",
            # Any layout under the library's directory.
            "OtherLibrary/Sub/B.lean": "import TranscendentalSyntax.Terms.Term\n",
            # Dependencies are not scanned.
            ".lake/packages/mathlib/Mathlib/Data/Nat/Basic.lean": "",
            ".lake/packages/mathlib/OtherLibrary/Stray.lean": "",
            **extra,
        })

    def test_clean_package(self):
        self.assertEqual(check(self.package({}), "OtherLibrary"), [])

    def test_missing_root_import(self):
        repo = self.package({"OtherLibrary/Orphan.lean": "import OtherLibrary.A\n"})
        self.assertEqual(check(repo, "OtherLibrary"), [
            "OtherLibrary/Orphan.lean: is not reachable from OtherLibrary.lean, so Lake does not "
            "build it"])

    def test_misplaced_source(self):
        repo = self.package({"Orphan.lean": ""})
        self.assertEqual(check(repo, "OtherLibrary"), [
            "Orphan.lean: is outside the library's directory OtherLibrary/"])

    def test_missing_root(self):
        repo = write_tree(self, {"OtherLibrary/A.lean": ""})
        found = check(repo, "OtherLibrary")
        self.assertTrue(any("OtherLibrary.lean: the root is missing" in v for v in found))
        self.assertTrue(any("OtherLibrary/A.lean" in v and "not reachable" in v for v in found))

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
        bad = self.package({"OtherLibrary/Orphan.lean": ""})
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(main(["x", "--library", "OtherLibrary", str(good)]), 0)
            self.assertEqual(main(["x", "--library", "OtherLibrary", str(bad)]), 1)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(main(["x", "--library"]), 2)
            self.assertEqual(main(["x", "--library", "OtherLibrary", str(good), "extra"]), 2)

if __name__ == "__main__":
    unittest.main()
