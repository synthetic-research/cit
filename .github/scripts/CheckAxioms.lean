import Lean

/-!
# CI check: the axioms of every project declaration

Audits every declaration of a library: by default the core library `TranscendentalSyntax`, or
the library named by `--library`. It fails if any of them depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`; `sorry` and `native_decide` both introduce such
axioms.

The modules are found in the source tree: the root `L.lean` of the library `L` and every `.lean`
file under `L/`, at any depth, in the directory given by `--directory` (by default the current
one). The audit therefore does not depend on what the root imports. A module that has not been
built makes the check fail.

Each declaration's axioms are read from the sets that Lean records when it
compiles a module, which `#print axioms` also reads. Within a cycle of
declarations, such as an inductive type and its constructors, one member's set
can miss an axiom that reaches it only through another member, but every axiom
is in the set of each declaration that uses it directly. Since every project
declaration is audited, a `sorry`, `native_decide` or `axiom` in the project is
reported, though not necessarily at every declaration that depends on it.

Run from the core's directory `transcendental-syntax/` after `lake build`:

    lake env lean --run ../.github/scripts/CheckAxioms.lean

and, for the package `transcendental-syntax-mathlib/` (library `TranscendentalSyntaxMathlib`),
from its directory after its build:

    lake env lean --run ../.github/scripts/CheckAxioms.lean --library TranscendentalSyntaxMathlib

Other arguments are module names, imported and audited too. CI checks that the audit, run as
above, reports a `sorry`, a `native_decide`, a project `axiom`, a use of it and a use of that use,
planted in a new module that the root does not import.
-/

open Lean

/-- The library audited when none is named: the core library, with its root `L.lean` and its
modules under `L/`. -/
def defaultLibrary : Name := `TranscendentalSyntax

/-- The command line: the libraries to audit, the directory holding their sources, and extra
modules. -/
structure AuditOptions where
  libraries : List Name := []
  directory : System.FilePath := "."
  extra : List Name := []

/-- Read `--library L` (repeatable), `--directory D` and extra module names. -/
def parseArgs : List String → AuditOptions → Except String AuditOptions
  | "--library" :: lib :: rest, o =>
    parseArgs rest { o with libraries := o.libraries ++ [lib.toName] }
  | "--directory" :: dir :: rest, o => parseArgs rest { o with directory := dir }
  | arg :: rest, o =>
    if arg.startsWith "--" then .error s!"unknown or incomplete option {arg}"
    else parseArgs rest { o with extra := o.extra ++ [arg.toName] }
  | [], o => .ok o

/-- The modules whose source files are under `dir`, at any depth, named with the prefix `pre`. -/
partial def modulesUnder (dir : System.FilePath) (pre : Name) : IO (Array Name) := do
  let mut found := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      found := found ++ (← modulesUnder entry.path (pre.str entry.fileName))
    else if entry.path.extension == some "lean" then
      if let some stem := entry.path.fileStem then
        found := found.push (pre.str stem)
  return found

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `collectAxioms` only reads the environment. -/
instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

-- `unsafe` for `enableInitializersExecution`: the recorded axiom sets are
-- environment-extension data, which `importModules` loads only after it.
unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let opts ← IO.ofExcept (parseArgs args {})
  let libraries := if opts.libraries.isEmpty then [defaultLibrary] else opts.libraries
  let extra := opts.extra
  let mut modules := extra.toArray
  for lib in libraries do
    modules := (modules.push lib) ++
      (← modulesUnder (opts.directory / lib.toString) lib)
  let env ← importModules (modules.map ({ module := · })) {} 0 (loadExts := true)
  let names := env.header.moduleNames
  let mut audited := 0
  let mut count := 0
  let mut failures := 0
  for i in [0:names.size] do
    unless libraries.any (·.isPrefixOf names[i]!) || extra.contains names[i]! do continue
    audited := audited + 1
    for c in env.header.moduleData[i]!.constNames do
      count := count + 1
      let axs := ((collectAxioms c : StateM Environment (Array Name)).run' env).filter
        (!allowed.contains ·)
      unless axs.isEmpty do
        IO.eprintln s!"{c} depends on {axs.toList}"
        failures := failures + 1
  if failures > 0 then
    IO.eprintln s!"{failures} declaration(s) depend on disallowed axioms."
    return 1
  IO.println s!"Audited {count} declarations in {audited} modules: all within propext, \
    Classical.choice, Quot.sound."
  return 0
