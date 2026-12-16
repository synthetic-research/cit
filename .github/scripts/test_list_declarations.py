#!/usr/bin/env python3
"""Regression tests for ListDeclarations.lean, on a small library built for the test.

Builds two versions of a library `Fixture` in temporary Lake packages, lists each with
ListDeclarations.lean and compares the lists with compare_declarations.py. Needs `lake` on the
path; the packages use the core's `lean-toolchain`.

Run from anywhere: python3 .github/scripts/test_list_declarations.py
"""
import contextlib
import io
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE))

from compare_declarations import main as compare  # noqa: E402

# A module that moves keeps its private declaration, its local notation, whose parser spells its
# own private name, and its matchers. `simp` rewrites the discriminant of the match in `unwrap`, so
# Lean makes congruence equations for its matcher.
MOVES = """namespace Fixture.Moves
private def secret : Nat := 2
local notation "Γ" => secret
def usesNotation : Nat := Γ + 1
def byCases : Nat → Nat
  | 0 => 1
  | _ + 1 => 2
def unwrap (o : Option Nat) : Nat :=
  match o.map id with
  | some n => n
  | none => 0
theorem unwrap_some (n : Nat) : unwrap (some n) = n := by
  simp [unwrap]
end Fixture.Moves
"""

# A macro whose binder is hygienic: `hyg x` is `fun x✝ => x`, which returns the outer `x`.
MACRO = """namespace Fixture.Binders
macro "hyg " t:term : term => `(fun x => $t)
"""


def private_def(namespace, name, value, attribute=""):
    return f"namespace {namespace}\n{attribute}private def {name} : Nat := {value}\n"


BEFORE = {
    "Old/Moves": MOVES,
    # `result` uses the helper of its own module.
    "Helpers/A": private_def("Fixture.Helpers", "aux", 0)
                 + "def result : Nat := aux\nend Fixture.Helpers\n",
    "Helpers/B": private_def("Fixture.Helpers", "aux", 1) + "end Fixture.Helpers\n",
    "Binders": MACRO + "def pick (x : Nat) : Nat → Nat := hyg x\nend Fixture.Binders\n",
    "Twins/A": private_def("Fixture.Twins", "twin", 0, "@[reducible] ") + "end Fixture.Twins\n",
    "Twins/B": private_def("Fixture.Twins", "twin", 1) + "end Fixture.Twins\n",
}

AFTER = {
    # The same module at another path.
    "New/Place/Moves": MOVES,
    # `result` moves to the other module with the same text, so it uses the other helper.
    "Helpers/A": private_def("Fixture.Helpers", "aux", 0) + "end Fixture.Helpers\n",
    "Helpers/B": private_def("Fixture.Helpers", "aux", 1)
                 + "def result : Nat := aux\nend Fixture.Helpers\n",
    # The inner `x` instead of the outer one: the same text once macro scopes are erased.
    "Binders": MACRO + "def pick (x : Nat) : Nat → Nat := fun x => x\nend Fixture.Binders\n",
    # The two private namesakes exchange their reducibility.
    "Twins/A": private_def("Fixture.Twins", "twin", 0) + "end Fixture.Twins\n",
    "Twins/B": private_def("Fixture.Twins", "twin", 1, "@[reducible] ") + "end Fixture.Twins\n",
}

EXPECTED = [
    "changed: Fixture.Binders.pick: value",
    "changed: Fixture.Helpers.result: value",
    "changed: private Fixture.Twins.twin: reducibility, value",
]


def build_and_list(root, modules):
    """Write the library `Fixture` with `modules` in a Lake package at `root`, build it and list
    its declarations, and the names left out in `excluded.tsv` beside the list. Returns the path of
    the list."""
    root.mkdir()
    (root / "lakefile.toml").write_text(
        'name = "fixture"\ndefaultTargets = ["Fixture"]\n\n[[lean_lib]]\nname = "Fixture"\n',
        encoding="utf-8")
    shutil.copy(REPO / "transcendental-syntax" / "lean-toolchain", root / "lean-toolchain")
    for module, text in modules.items():
        path = root / "Fixture" / f"{module}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    imports = "".join(f"import Fixture.{m.replace('/', '.')}\n" for m in sorted(modules))
    (root / "Fixture.lean").write_text(imports, encoding="utf-8")
    subprocess.run(["lake", "build"], cwd=root, check=True, capture_output=True, text=True)
    output = root / "declarations.tsv"
    subprocess.run(
        ["lake", "env", "lean", "--run", str(HERE / "ListDeclarations.lean"),
         "--library", "Fixture", "--output", str(output), "--excluded", str(root / "excluded.tsv")],
        cwd=root, check=True, capture_output=True, text=True)
    return output


class ListDeclarationsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        tmp = Path(cls.tmp.name)
        cls.before = build_and_list(tmp / "before", BEFORE)
        cls.after = build_and_list(tmp / "after", AFTER)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def compare(self, before, after):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            status = compare(["--before", str(before), "--after", str(after)])
        return status, out.getvalue()

    def test_a_list_agrees_with_itself(self):
        status, out = self.compare(self.before, self.before)
        self.assertEqual(status, 0, out)

    def test_moves_agree_and_the_three_changes_are_reported(self):
        status, out = self.compare(self.before, self.after)
        self.assertEqual(status, 1, out)
        found = [line for line in out.splitlines() if line.startswith(("changed", "only"))]
        self.assertEqual(found, EXPECTED, out)

    def test_bound_variables_show_their_depth(self):
        text = self.before.read_text(encoding="utf-8")
        line = next(l for l in text.splitlines() if l.startswith("Fixture.Binders.pick\tvalue"))
        self.assertIn("(λ()x@0:`Nat. (λ()x@1:`Nat. x@0))", line)

    def test_congruence_equations_of_matchers_are_left_out(self):
        # The congruence equations of the matcher of `unwrap` are generated theorems, so they are
        # left out of the list, like equation lemmas.
        excluded = (self.before.parent / "excluded.tsv").read_text(encoding="utf-8")
        self.assertIn("Fixture.Moves.unwrap.match_1.congr_eq_1\tgenerated theorem", excluded)
        self.assertNotIn(".congr_eq_", self.before.read_text(encoding="utf-8"))

    def test_private_uses_carry_their_content(self):
        text = self.before.read_text(encoding="utf-8")
        line = next(l for l in text.splitlines() if l.startswith("Fixture.Helpers.result\tvalue"))
        self.assertRegex(line, r"`private Fixture\.Helpers\.aux⟨\d+⟩")


if __name__ == "__main__":
    unittest.main()
