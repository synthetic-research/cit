import Lean

/-!
# The declarations of a library, for comparing two versions of it

Lists every declaration of a library, by default the core library `TranscendentalSyntax`, or the
libraries named by `--library`, with what a restructuring must keep:

| Kind | Listed |
| --- | --- |
| theorem | name and statement |
| definition, opaque constant | name, type, defining value, reducibility and safety |
| inductive type | name, type, parameters, indices and constructors |
| constructor | name, type, index and number of fields |
| axiom | name and type |
| instance | also its registration: global or scoped, with its priority; default instances too |

Every declaration also lists its universe parameters.

**Proofs are not compared.** Each proof inside a type or a value becomes a placeholder, so two
versions agree when their statements and defining values agree up to the irrelevance of proofs.

**Names are compared as they would be after a move.**
- A private name loses its module part, which changes with the module's path. It is marked
  `private` instead. So does a private name that a value spells out with `Name.mkStr` and
  `Name.mkNum`, as the parser of a local notation spells its own name.
- Where a type or a value uses a private declaration, its name is followed by a hash of its
  content. Two modules may each have a private declaration of one name, so a declaration that
  moves from one to the other and keeps its text may use another one.
- Macro scopes are erased. A bound variable is shown with its name and its depth, the number of
  binders around it, so two binders whose names agree once macro scopes are erased stay apart.
- A generated definition is named by its content where a type or a value uses it: a hash of its
  own type and value, shown in the same way. These are the matchers (`match_1`) and the
  definitions with a name part starting with `_`, such as the functionals of recursive
  definitions. Lean shares a matcher between the declarations of one module that need the same
  one, so a declaration that moves may use a matcher of another name with the same content.
- The content of a declaration is its universe parameters, type and value, and for an inductive
  type its constructors with their types. A use of a declaration whose content is being computed
  shows `⟨cycle k⟩`, where `k` counts the declarations opened since. A hash that met such a
  use of a declaration other than its own is computed again wherever it is needed, so that it
  does not depend on the order in which the declarations are listed.

**Declarations that Lean generates are left out of the list:**
- recursors, and the constructions derived from an inductive type (`casesOn`, `recOn`,
  `brecOn`, `below`, `noConfusion` and others);
- theorems with generated names: proofs that Lean abstracts (`proof_1`), equation lemmas
  (`eq_1`), the congruence equations that Lean makes for a matcher (`match_1.congr_eq_1`) and
  theorems made by tactics;
- the generated definitions above, which are compared where they are used;
- declarations with no position in the source whose last name part is one that Lean generates,
  such as `injEq`, `sizeOf_spec`, `eq_def`, `induct` or `splitter`. Lean makes some of these
  only on demand, so they may exist in one version and not the other.

`--excluded FILE` writes the names left out, with the reason.

The modules are found as in `CheckAxioms.lean`: the root `L.lean` of the library `L` and every
`.lean` file under `L/`, in the directory given by `--directory` (by default the current one).
Run from the core's directory `transcendental-syntax/` after `lake build`:

    lake env lean --run ../.github/scripts/ListDeclarations.lean --output core.tsv

and, for the package `transcendental-syntax-mathlib/` (library `TranscendentalSyntaxMathlib`),
from its directory after its build:

    lake env lean --run ../.github/scripts/ListDeclarations.lean \
      --library TranscendentalSyntaxMathlib --output package.tsv

Each declaration is a record of lines, each a name, a field and its value, separated by tabs.
A record starts with its `kind` line; its other lines follow, sorted, and the records are sorted.
`compare_declarations.py` compares the lists of two versions.
-/

open Lean Meta

/-- The library listed when none is named. -/
def defaultLibrary : Name := `TranscendentalSyntax

/-- The command line. -/
structure ListOptions where
  libraries : List Name := []
  directory : System.FilePath := "."
  output : Option System.FilePath := none
  excluded : Option System.FilePath := none

/-- Read `--library L` (repeatable), `--directory D`, `--output F` and `--excluded F`. -/
def parseArgs : List String → ListOptions → Except String ListOptions
  | "--library" :: lib :: rest, o =>
    parseArgs rest { o with libraries := o.libraries ++ [lib.toName] }
  | "--directory" :: dir :: rest, o => parseArgs rest { o with directory := dir }
  | "--output" :: file :: rest, o => parseArgs rest { o with output := some file }
  | "--excluded" :: file :: rest, o => parseArgs rest { o with excluded := some file }
  | arg :: _, _ => .error s!"unknown or incomplete option {arg}"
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

/-- A name as compared: without the module part of a private name, and without macro scopes. -/
def showName (n : Name) : String :=
  match privateToUserName? n with
  | some u => s!"private {u.eraseMacroScopes}"
  | none => toString n.eraseMacroScopes

/-- A natural number literal: raw, or under `OfNat.ofNat`. -/
def natLiteral? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal k) => some k
  | _ => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, .lit (.natVal k), _]) => some k
    | _ => none

/-- The name that an expression spells with `Name.anonymous`, `Name.mkStr` and `Name.mkNum`, the
form in which a value holds a name, if it is one. -/
partial def nameLiteral? (e : Expr) : Option Name :=
  match e.getAppFnArgs with
  | (``Name.anonymous, #[]) => some .anonymous
  | (``Name.mkStr, #[p, .lit (.strVal s)]) => (nameLiteral? p).map (·.str s)
  | (``Name.mkNum, #[p, k]) => do return (← nameLiteral? p).num (← natLiteral? k)
  | _ => none

/-- The name that decides whether a name is generated: the user's name of a private one. -/
def userName (n : Name) : Name :=
  (privateToUserName? n).getD n

def binderMark : BinderInfo → String
  | .default => "()"
  | .implicit => "{}"
  | .strictImplicit => "⦃⦄"
  | .instImplicit => "[]"

/-- The placeholder for a proof. -/
def proofMark : String := "⟨proof⟩"

/-- A congruence equation that Lean makes for a matcher: `f.match_1.congr_eq_1`, where
`f.match_1` is a matcher. -/
def isMatcherCongrEq (env : Environment) : Name → Bool
  | .str m s =>
    let digits := s.toList.drop "congr_eq_".length
    s.startsWith "congr_eq_" && !digits.isEmpty && digits.all Char.isDigit && isMatcherCore env m
  | _ => false

/-- A generated definition: a matcher, or a definition with a name part starting with `_`. -/
def isGenerated (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  (ci matches .defnInfo _ || ci matches .opaqueInfo _) &&
    (isMatcherCore env c || (userName c).isInternal)

/-- The content hashes computed so far that may be used again, and the declarations whose
content is being computed that the current computation has met (`⟨cycle k⟩`). -/
structure Hashes where
  done : IO.Ref (Std.HashMap Name String)
  met : IO.Ref (List Name)

/-- A local of the context as text: its name, without macro scopes, and its depth. -/
def showLocal (x : Expr) : MetaM String := do
  let d ← x.fvarId!.getDecl
  return s!"{d.userName.eraseMacroScopes}@{d.index}"

mutual

/-- An expression as text, with each proof replaced by `proofMark`, each generated definition by
its content, and each private declaration by its name and its content. Binder names, depths and
kinds, universe levels, literals and projections are kept. `open_` holds the declarations whose
content is being computed, the last opened first. -/
partial def showExpr (hashes : Hashes) (open_ : List Name) (e : Expr) : MetaM String := do
  match e with
  | .sort u => return s!"Sort({u})"
  | .lit (.natVal k) => return s!"{k}n"
  | .lit (.strVal s) => return s!"{repr s}"
  | .mdata _ b => return ← showExpr hashes open_ b
  | _ => pure ()
  if let some n := nameLiteral? e then
    if isPrivateName n then
      return s!"(name {showName n})"
  if ← tryCatch (isProof e) (fun _ => pure false) then
    return proofMark
  let go := showExpr hashes open_
  match e with
  | .bvar i => return s!"#{i}"
  | .fvar _ => showLocal e
  | .mvar m => return s!"?{m.name}"
  | .const n us =>
    let levels := if us.isEmpty then "" else s!".{us}"
    let env ← getEnv
    if let some ci := env.find? n then
      if isGenerated env n ci then
        return s!"⟨generated {← contentHash hashes open_ n ci}⟩{levels}"
    return s!"`{← showConst hashes open_ n}{levels}"
  | .app f a => return s!"({← go f} {← go a})"
  | .lam n t b bi =>
    let ts ← go t
    withLocalDecl n bi t fun x => do
      return s!"(λ{binderMark bi}{← showLocal x}:{ts}. {← go (b.instantiate1 x)})"
  | .forallE n t b bi =>
    let ts ← go t
    withLocalDecl n bi t fun x => do
      return s!"(∀{binderMark bi}{← showLocal x}:{ts}. {← go (b.instantiate1 x)})"
  | .letE n t v b nd =>
    let ts ← go t
    let vs ← go v
    withLetDecl n t v fun x => do
      return s!"(let{if nd then "!" else ""} {← showLocal x}:{ts} := {vs}; " ++
        s!"{← go (b.instantiate1 x)})"
  | .proj s i b => return s!"({← go b}).{← showConst hashes open_ s}#{i}"
  | _ => return toString e

/-- A declaration that a type or a value uses, other than a generated definition: its name, and
for a private declaration a hash of its content. -/
partial def showConst (hashes : Hashes) (open_ : List Name) (n : Name) : MetaM String := do
  if isPrivateName n then
    if let some ci := (← getEnv).find? n then
      return s!"{showName n}⟨{← contentHash hashes open_ n ci}⟩"
  return showName n

/-- A hash of the content of a declaration: its universe parameters, type and value, and for an
inductive type its constructors with their types, shown by `showExpr` with no local in context.
A use of a declaration whose content is being computed shows `⟨cycle k⟩`, with `k` its place in
`open_`. A hash that met such a use of another declaration is not kept, since it depends on
where the computation started. -/
partial def contentHash (hashes : Hashes) (open_ : List Name) (n : Name) (ci : ConstantInfo) :
    MetaM String := do
  if let some h := (← hashes.done.get).get? n then
    return h
  if let some k := open_.idxOf? n then
    hashes.met.modify (n :: ·)
    return s!"⟨cycle {k}⟩"
  let outer ← hashes.met.get
  hashes.met.set []
  let inner := showExpr hashes (n :: open_)
  let text ← withLCtx {} {} do
    let value ← match ci.value? (allowOpaque := true) with
      | some v => inner v
      | none => pure ""
    let mut ctors := #[]
    if let .inductInfo i := ci then
      for c in i.ctors do
        if let some cc := (← getEnv).find? c then
          ctors := ctors.push s!"{showName c} : {← inner cc.type}"
    return s!"{ci.levelParams}\n{← inner ci.type}\n{value}\n{ctors}"
  let h := toString (hash text)
  let met := (← hashes.met.get).filter (· != n)
  hashes.met.set (outer ++ met)
  if met.isEmpty then
    hashes.done.modify (·.insert n h)
  return h

end

/-- Last name parts that Lean generates. A declaration with one of them is left out when it has no
position in the source. -/
def generatedParts : List String :=
  ["below", "ibelow", "brecOn", "binductionOn", "recOn", "casesOn", "noConfusion",
    "noConfusionType", "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "injEq", "inj",
    "sizeOf_spec", "induct", "mutual_induct", "fun_cases", "induct_unfolding", "eq_def",
    "eq_unfold", "splitter", "congr_simp"]

/-- Why a declaration is left out, if it is. -/
def leftOut (env : Environment) (c : Name) (ci : ConstantInfo) : MetaM (Option String) := do
  let u := userName c
  if ci matches .recInfo _ then return some "recursor"
  if isAuxRecursor env c || isNoConfusion env c then return some "derived from an inductive type"
  if ci matches .thmInfo _ then
    if u.isInternal || u.isInternalDetail || isMatcherCongrEq env c then
      return some "generated theorem"
  if isGenerated env c ci then return some "generated definition, compared where it is used"
  if let .str _ s := u then
    if generatedParts.contains s && (← findDeclarationRangesCore? c).isNone then
      return some "generated, with no position in the source"
  return none

def safetyText : DefinitionSafety → String
  | .safe => "safe"
  | .unsafe => "unsafe"
  | .partial => "partial"

/-- The record of one declaration: its `kind` line, then its other lines, sorted. -/
def linesOf (hashes : Hashes) (env : Environment) (c : Name) (ci : ConstantInfo) :
    MetaM (Array String) := do
  let n := showName c
  let line (field value : String) := s!"{n}\t{field}\t{value}"
  let kind := match ci with
    | .thmInfo _ => "theorem"
    | .defnInfo _ => "definition"
    | .opaqueInfo _ => "opaque"
    | .axiomInfo _ => "axiom"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
    | .quotInfo _ => "quotient"
  let mut out := #[line "universes" (toString ci.levelParams),
    line "type" (← showExpr hashes [] ci.type)]
  match ci with
  | .defnInfo d =>
    out := out.push (line "value" (← showExpr hashes [] d.value))
    out := out.push (line "reducibility" (getReducibilityStatusCore env c).toAttrString)
    out := out.push (line "safety" (safetyText d.safety))
  | .opaqueInfo d =>
    out := out.push (line "value" (← showExpr hashes [] d.value))
    out := out.push (line "safety" (if d.isUnsafe then "unsafe" else "safe"))
  | .axiomInfo d =>
    out := out.push (line "safety" (if d.isUnsafe then "unsafe" else "safe"))
  | .inductInfo i =>
    out := out.push (line "parameters" (toString i.numParams))
    out := out.push (line "indices" (toString i.numIndices))
    out := out.push (line "constructors" (toString (i.ctors.map showName)))
    out := out.push (line "recursive" (toString i.isRec))
    out := out.push (line "safety" (if i.isUnsafe then "unsafe" else "safe"))
  | .ctorInfo k =>
    out := out.push (line "constructor index" (toString k.cidx))
    out := out.push (line "fields" (toString k.numFields))
  | _ => pure ()
  -- registration as an instance
  if let some e := (instanceExtension.getState env).instanceNames.find? c then
    out := out.push (line "instance" s!"global, priority {e.priority}")
  for (ns, entries) in (instanceExtension.ext.getState env).scopedEntries.map.toList do
    for e in entries.toList do
      if e.globalName? == some c then
        out := out.push (line "instance" s!"scoped in {ns}, priority {e.priority}")
  if (instanceExtension.getState env).erased.contains c then
    out := out.push (line "instance" "erased")
  for (cls, insts) in (defaultInstanceExtension.getState env).defaultInstances.toList do
    for (i, prio) in insts do
      if i == c then
        out := out.push (line "default instance" s!"of {showName cls}, priority {prio}")
  return #[line "kind" kind] ++ out.qsort (· < ·)

/-- The record of every declaration, and the names left out with the reason. -/
def listAll (hashes : Hashes) (env : Environment) (decls : Array Name) :
    MetaM (Array (Array String) × Array String) := do
  let mut records := #[]
  let mut excluded := #[]
  for c in decls do
    let some ci := env.find? c | continue
    if let some why ← leftOut env c ci then
      excluded := excluded.push s!"{showName c}\t{why}"
    else
      records := records.push (← linesOf hashes env c ci)
  return (records, excluded)

-- `unsafe` for `enableInitializersExecution`: the instances, positions and reducibility are
-- environment-extension data, which `importModules` loads only after it.
unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let opts ← IO.ofExcept (parseArgs args {})
  let some output := opts.output | throw (IO.userError "--output FILE is required")
  let libraries := if opts.libraries.isEmpty then [defaultLibrary] else opts.libraries
  let mut modules := #[]
  for lib in libraries do
    modules := (modules.push lib) ++ (← modulesUnder (opts.directory / lib.toString) lib)
  let env ← importModules (modules.map ({ module := · })) {} 0 (loadExts := true)
  let names := env.header.moduleNames
  let mut decls := #[]
  let mut listed := 0
  for i in [0:names.size] do
    unless libraries.any (·.isPrefixOf names[i]!) do continue
    listed := listed + 1
    decls := decls ++ env.header.moduleData[i]!.constNames
  let ctx : Core.Context := {
    fileName := "<ListDeclarations>"
    fileMap := default
    maxHeartbeats := 0 }
  let hashes : Hashes := { done := ← IO.mkRef {}, met := ← IO.mkRef [] }
  let ((records, excluded), _) ← ((listAll hashes env decls).run' {} {}).toIO ctx { env }
  let sorted := (records.map fun r => String.intercalate "\n" r.toList).qsort (· < ·)
  let lineCount := records.foldl (· + ·.size) 0
  IO.FS.writeFile output (String.intercalate "\n" sorted.toList ++ "\n")
  if let some file := opts.excluded then
    IO.FS.writeFile file (String.intercalate "\n" (excluded.qsort (· < ·)).toList ++ "\n")
  IO.println s!"Listed {decls.size - excluded.size} declarations of {listed} modules \
    ({lineCount} lines); left out {excluded.size} that Lean generates."
  return 0
