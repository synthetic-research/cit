import Lean

/-!
# CI check: every project import is used

Each import of a project module in a module of the checked library must be used: the module must
reference at least one declaration defined in the imported module. The checked library is the
core library `TranscendentalSyntax` by default, or the one named by `--library`; its modules are
project modules, and so are those of every library named by `--dependency`.
An import kept only for what it brings in transitively is reported,
so the import graph keeps reflecting real dependencies instead of the order
in which modules were written.

Run from the core's directory `transcendental-syntax/` after `lake build`, which builds the library:

    lake env lean --run ../.github/scripts/CheckImports.lean

and, for the package `transcendental-syntax-mathlib/`, whose modules import the core library and
Mathlib, from its directory after its build; imports of Mathlib are not checked:

    lake env lean --run ../.github/scripts/CheckImports.lean --library TranscendentalSyntaxMathlib \
      --dependency TranscendentalSyntax

A use of a declaration that Lean generates on demand, under a name that it reserves below a parent
declaration (an equation lemma `f.eq_1`, an induction principle `f.induct`, a congruence lemma
`f.congr_simp`, ...), counts as a use of the module of the parent (see `owner`).

An import needed for a reason this check cannot see, such as notation, can be
kept by ending its line with `-- import-check: keep`.

With `--imports FILE`, the script also writes the imports that Lean read for every module of
the checked library, its root included: a line for each module, with its name and the modules
it imports, separated by tabs. `check_import_boundary.py --lean-imports FILE` compares them with
its own reading of the headers.
-/

open Lean

/-- The command line: the checked library and the other project libraries. -/
structure ImportOptions where
  library : Name := `TranscendentalSyntax
  dependencies : List Name := []
  /-- Where to write the imports that Lean read, if anywhere. -/
  importsFile : Option System.FilePath := none

/-- Read `--library L`, `--dependency D` (repeatable) and `--imports FILE`. -/
def parseArgs : List String → ImportOptions → Except String ImportOptions
  | "--library" :: lib :: rest, o => parseArgs rest { o with library := lib.toName }
  | "--dependency" :: dep :: rest, o =>
    parseArgs rest { o with dependencies := o.dependencies ++ [dep.toName] }
  | "--imports" :: file :: rest, o => parseArgs rest { o with importsFile := some file }
  | arg :: _, _ => .error s!"unknown or incomplete option {arg}"
  | [], o => .ok o

/-- Modules of the project's libraries: the checked one and its dependencies. -/
def inProject (o : ImportOptions) (n : Name) : Bool :=
  (o.library :: o.dependencies).any (·.isPrefixOf n)

/-- Checked modules: every module of the checked library except the root, whose job is to
import everything. -/
def isChecked (o : ImportOptions) (n : Name) : Bool :=
  o.library.isPrefixOf n && n != o.library

/-- Lean generates some declarations on demand, in whichever module first needs them, under names
that it reserves below a parent declaration, so a use of one counts as a use of its parent. These
are the names that `Lean.isReservedName` accepts and whose parent is a declaration:
* the equation lemmas `f.eq_1`, `f.eq_2`, ..., `f.eq_def` and `f.eq_unfold`;
* the functional induction and cases principles `f.induct`, `f.mutual_induct`, `f.fun_cases` and
  their `_unfolding` forms;
* the congruence lemmas `f.congr_simp` and `f.hcongr_1`, `f.hcongr_2`, ...;
* the others that Lean registers, such as `C.hinj` for a constructor `C`.

`Lean.isReservedName` runs every predicate that Lean registers for these names. Most also check the
parent's kind: `f.eq_1` is reserved only when `f` is a safe definition that is not a matcher, and
`f.induct` only when `f` is defined by structural or well-founded recursion. Any other name below a
declaration counts for the module that holds it: a theorem `f.eq_iff`, or a theorem `T.eq_1` stated
for an inductive type `T`. So does an equation lemma of a matcher, whose name is private to the
module that makes it. -/
def owner (env : Environment) : Name → Name
  | c@(.str p _) => if Lean.isReservedName env c && env.contains p then p else c
  | c => c

/-- Imports whose line ends with the `-- import-check: keep` marker. -/
def keptImports (path : System.FilePath) : IO NameSet := do
  let mut kept : NameSet := {}
  for line in ← IO.FS.lines path do
    if line.startsWith "import " && (line.splitOn "-- import-check: keep").length > 1 then
      let module := ((line.drop 7).takeWhile (fun c => !c.isWhitespace)).toString
      kept := kept.insert module.toName
  return kept

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let o ← IO.ofExcept (parseArgs args {})
  let env ← importModules #[{ module := o.library }] {} 0
  let names := env.header.moduleNames
  if let some file := o.importsFile then
    let mut lines := ""
    for i in [0:names.size] do
      let m := names[i]!
      unless o.library.isPrefixOf m do continue
      let imported := env.header.moduleData[i]!.imports.toList.map
        (·.module.toString (escape := false))
      lines := lines ++ "\t".intercalate (m.toString (escape := false) :: imported) ++ "\n"
    IO.FS.writeFile file lines
  let mut failures := 0
  for i in [0:names.size] do
    let m := names[i]!
    unless isChecked o m do continue
    let data := env.header.moduleData[i]!
    let mut used : NameSet := {}
    for ci in data.constants do
      let refs := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      for c in refs do
        if let some j := env.getModuleIdxFor? (owner env c) then
          used := used.insert names[j.toNat]!
    let path : System.FilePath := (m.toString.replace "." "/") ++ ".lean"
    let kept ← keptImports path
    for imp in data.imports do
      let n := imp.module
      if inProject o n && !used.contains n && !kept.contains n then
        IO.eprintln s!"{path}: imports {n} but uses nothing it defines"
        failures := failures + 1
  if failures > 0 then
    IO.eprintln s!"{failures} unused import(s). Import the modules whose declarations you use \
      directly; if an import was needed only for what it brings in transitively, import those \
      modules instead."
    return 1
  IO.println "Every project import is used."
  return 0
