#!/usr/bin/env python3
"""Regression tests for CheckImports.lean, on a small library built for the test.

Builds a library `Fixture` in a temporary Lake package and runs CheckImports.lean on it. Needs
`lake` on the path; the package uses the core's `lean-toolchain`.

Run from anywhere: python3 .github/scripts/test_check_imports.py
"""
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent

MODULES = {
    "Base": """def Fixture.double (n : Nat) : Nat := n + n
def Fixture.positive (n : Nat) (_ : 0 < n) : Nat := n
inductive Fixture.Shape where
  | dot
""",
    # Names below declarations of `Fixture.Base`, stated or generated here:
    # - a theorem stated here whose name begins with `eq_`, below the definition `Fixture.double`;
    # - a theorem stated here with the name `eq_1` of an equation lemma, below the inductive type
    #   `Fixture.Shape`, for which Lean reserves no such name;
    # - the equation lemma `Fixture.double.eq_1` and the congruence lemma
    #   `Fixture.positive.congr_simp`, which Lean generates here, where they are first used.
    # In Lean v4.37.0, equation lemmas are generated only when first used.
    "Lemmas": """import Fixture.Base
theorem Fixture.double.eq_add_self (n : Nat) : Fixture.double n = n + n := rfl
theorem Fixture.Shape.eq_1 : Fixture.Shape.dot = Fixture.Shape.dot := rfl
theorem Fixture.double_zero : Fixture.double 0 = 0 := Fixture.double.eq_1 0
def Fixture.congrHere := @Fixture.positive.congr_simp
""",
    # Uses the theorem `eq_add_self` of `Fixture.Lemmas`, so it uses that module.
    "UsesLemma": """import Fixture.Base
import Fixture.Lemmas
theorem Fixture.usesLemma : Fixture.double 1 = 1 + 1 := Fixture.double.eq_add_self 1
""",
    # Uses the theorem `Fixture.Shape.eq_1` of `Fixture.Lemmas`, so it uses that module.
    "UsesStated": """import Fixture.Base
import Fixture.Lemmas
theorem Fixture.usesStated : Fixture.Shape.dot = Fixture.Shape.dot := Fixture.Shape.eq_1
""",
    # Uses only the generated equation lemma, which counts as a use of `Fixture.Base`, so the
    # import of `Fixture.Lemmas` is unused although the lemma was first generated there.
    "UsesEquation": """import Fixture.Base
import Fixture.Lemmas
theorem Fixture.usesEquation : Fixture.double 2 = 2 + 2 := Fixture.double.eq_1 2
""",
    # The same with the generated congruence lemma.
    "UsesCongruence": """import Fixture.Base
import Fixture.Lemmas
def Fixture.usesCongruence := @Fixture.positive.congr_simp
""",
    # The use of the equation lemma, with the import of `Fixture.Lemmas` kept by the marker.
    "Kept": """import Fixture.Base
import Fixture.Lemmas -- import-check: keep
theorem Fixture.kept : Fixture.double 3 = 3 + 3 := Fixture.double.eq_1 3
""",
}

REPORTED = [
    "Fixture/UsesCongruence.lean: imports Fixture.Lemmas but uses nothing it defines",
    "Fixture/UsesEquation.lean: imports Fixture.Lemmas but uses nothing it defines",
]


def build_and_check(root):
    """Write the library `Fixture` in a Lake package at `root`, build it and run CheckImports.lean
    on it. Returns the exit code and the output, standard error first."""
    root.mkdir()
    (root / "lakefile.toml").write_text(
        'name = "fixture"\ndefaultTargets = ["Fixture"]\n\n[[lean_lib]]\nname = "Fixture"\n',
        encoding="utf-8")
    shutil.copy(REPO / "transcendental-syntax" / "lean-toolchain", root / "lean-toolchain")
    (root / "Fixture").mkdir()
    for module, text in MODULES.items():
        (root / "Fixture" / f"{module}.lean").write_text(text, encoding="utf-8")
    imports = "".join(f"import Fixture.{m}\n" for m in sorted(MODULES))
    (root / "Fixture.lean").write_text(imports, encoding="utf-8")
    build = subprocess.run(["lake", "build"], cwd=root, capture_output=True, text=True)
    if build.returncode != 0:
        raise RuntimeError(f"the fixture did not build:\n{build.stdout}\n{build.stderr}")
    run = subprocess.run(
        ["lake", "env", "lean", "--run", str(HERE / "CheckImports.lean"), "--library", "Fixture"],
        cwd=root, capture_output=True, text=True)
    return run.returncode, run.stderr + run.stdout


class CheckImportsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.status, cls.out = build_and_check(Path(cls.tmp.name) / "fixture")

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def reported(self):
        return [line for line in self.out.splitlines() if "uses nothing it defines" in line]

    def assertCheckedAll(self):
        """The count of unused imports is printed only after every module was checked."""
        self.assertIn(f"{len(REPORTED)} unused import(s).", self.out)

    def test_a_theorem_named_eq_counts_for_its_own_module(self):
        self.assertCheckedAll()
        self.assertNotIn("Fixture/UsesLemma.lean", self.out)

    def test_a_theorem_named_like_an_unreserved_equation_lemma_counts_for_its_own_module(self):
        self.assertCheckedAll()
        self.assertNotIn("Fixture/UsesStated.lean", self.out)

    def test_a_generated_equation_lemma_counts_for_its_parent(self):
        self.assertIn(REPORTED[1], self.reported(), self.out)

    def test_a_generated_congruence_lemma_counts_for_its_parent(self):
        self.assertIn(REPORTED[0], self.reported(), self.out)

    def test_only_these_imports_are_reported(self):
        self.assertEqual(self.status, 1, self.out)
        self.assertEqual(sorted(self.reported()), REPORTED, self.out)

    def test_the_marker_keeps_an_import(self):
        self.assertCheckedAll()
        self.assertNotIn("Fixture/Kept.lean", self.out)


if __name__ == "__main__":
    unittest.main()
