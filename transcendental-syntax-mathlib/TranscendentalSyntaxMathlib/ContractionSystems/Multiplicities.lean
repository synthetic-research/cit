import TranscendentalSyntaxMathlib.ContractionSystems.TwoStages

/-!
# Multiplicities

Paper I (Structure) at main 0e8f3800, Section 4: Theorem 4.34 (Staging adds multiplicities,
`thm:multiplicities`, STR-076), parts (1), (2) and (4), with Lemma 4.19 (Lone instances,
`staging:lem:lone`, STR-062), the selections of sets of symbols of Definition 4.7
(`def:selection`, STR-050), Definition 4.8 (Multiplicities, `def:multiplicities`, STR-051) and
Lemma 4.9(3) (`lem:selection-monoid`, STR-052): Lemma 4.19 for every contraction system that
satisfies (C2) and `C/∅ = C`, the theorem for every one that satisfies (C1)-(C4), and every
groupoid over `R_k`.

* **The selections `(A, R)` and `(m, R)`** (Definitions 4.7 and 4.8): `symbolSelection` and
  `multiplicitySelection`, with the types `𝕋_A` on a set of symbols (`typesOn`) and the symbol of
  a pair of complementary types (`pairSym`). They give no marks to the sets of types that are not
  complementary. On a free pair on `f`, `(m, R)` has `m_f` marks (`multiplicityMarks_of_isFree`).
* **Lemma 4.9(3)**: `(m, R) · (m', R) = (m + m', R)` and `(0, R) = (0, ∅)`
  (`multiplicitySelection_add`, `multiplicitySelection_zero`); `(1_A, R) = (A, R)`
  (`multiplicitySelection_indicator`), so `(A, R) · (B, R) = (1_A + 1_B, R) = (B, R) · (A, R)`
  (`symbolSelection_mul`).
* **Equal selections** (`intRelabel`): for selections `σ = τ`, `Int_σ(X)` is read as `Int_τ(X)`
  by the identity on families, matchings, marks, residuals and morphisms
  (`Execution.relabel`), an equivalence over `R_k` that keeps weights and degrees and is natural
  in maps over `R_k`. `expandTo` and `collapseTo` read Expand and Collapse of Theorem 4.18 into a
  selection equal to `σ · σ'`, with the properties of Theorem 4.18.
* **Lemma 4.19**: for a groupoid `Y` inert for `σ` (`Inert`), `ι_Y : Y → Int_σ(Y)`,
  `y ↦ ((y)_{v ∈ {1}}, ∅, ∅)` and `g ↦ (id, g)` (`lone`, `loneExecution`, `loneHom`), is an
  equivalence over `R_k` (`lone_isEquivalence`) with the bijections `r ↦ (1, r)` on residuals
  (`lone_pos`), natural in maps between such groupoids (`lone_naturality`), that keeps weights
  and degrees (`lone_keeps`); every groupoid is inert for `(0, ∅)` (`inert_one`). The one instance
  with no link is an execution as soon as none of its types is required
  (`loneExecutionOfNotRequired`); `loneExecution` is its case for an inert groupoid.
* **Theorem 4.34(1)**: `expandMult`, from `Int_{(m', R)}(Int_{(m, R)}(X))` to
  `Int_{(m + m', R)}(X)`, is Expand of Theorem 4.18 for `(m, R)` and `(m', R)` read in this way
  (`expandMult_obj`), so its objects are the expansions of Definition 4.17(1), which glue the
  executions of the first stage into the instances of the second. It is an equivalence over
  `R_k` (`expandMult_isEquivalence`) that keeps weights and degrees (`expandMult_keeps`) and is
  natural in maps over `R_k` (`expandMult_naturality`), with the quasi-inverse collapse
  (`collapseMult`, `collapseMult_comp_expandMult`, `expandMult_comp_collapseMult`); a free link
  on `f` of the second stage with the stage mark `c'` gets the stage mark `m_f + c'`
  (`expandMult_c_map_val_of_isFree`). `R_k` is a groupoid over itself by the identity, with
  every weight and degree `1` (`configurationsOver`).
* **Theorem 4.34(2)**: `ι_X : X → Int_{(0, R)}(X)` is `ι_X` of Lemma 4.19 for `(0, ∅)`, read
  through `(0, R) = (0, ∅)` (`loneMult`): an equivalence over `R_k`, natural in `X`, that keeps
  weights and degrees (`loneMult_isEquivalence`, `loneMult_naturality`, `loneMult_keeps`).
* **Theorem 4.34(4)**: executions with one requirement commute and add up
  (`symbolSelection_int_comm`), and `n` executions on `A` are one execution with the
  multiplicity `n 1_A`: for `n + 1` executions (`intIter`) by `intIter_symbolSelection`, and for
  none by (2) (`symbolSelection_no_execution`).

Lean reads the text as for Theorem 4.18. Selections give marks to every pair of types, read only
on the complementary pairs. The index set `{1}` of a lone instance is `PUnit`. Part (3), read as
the laws (P) and (T1)-(T3) and the rest of the pseudo-action, is in `Coherence.lean`,
`CoherenceLaws.lean` and `PseudoAction.lean`. The equality of the other composites, with more
stages or more units, is by hand, as is the stellar form.
-/

open CategoryTheory

universe u v w w' x x' y y'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  (K : ContractionSystem Sym Ty Conf)

/-! ## The selections of sets of symbols and of multiplicities -/

/-- The types on a set of symbols `A`, `𝕋_A`: those whose symbol is in `A`. -/
def typesOn (A : Set Sym) : Set Ty := {a | ∃ f ∈ A, K.sym a = some f}

/-- `𝕋_{A ∪ B} = 𝕋_A ∪ 𝕋_B`. -/
theorem typesOn_union (A B : Set Sym) : K.typesOn (A ∪ B) = K.typesOn A ∪ K.typesOn B :=
  Set.ext fun _ =>
    ⟨fun ⟨f, hf, h⟩ => hf.elim (fun hA => Or.inl ⟨f, hA, h⟩) fun hB => Or.inr ⟨f, hB, h⟩,
      fun h => h.elim (fun ⟨f, hf, h⟩ => ⟨f, Or.inl hf, h⟩) fun ⟨f, hf, h⟩ => ⟨f, Or.inr hf, h⟩⟩

/-- `𝕋_∅ = ∅`. -/
theorem typesOn_empty : K.typesOn (∅ : Set Sym) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hf, _⟩ => hf

open Classical in
/-- The symbol of a set of at most two types: the common symbol of two complementary types, and
`none` for the others. -/
noncomputable def pairSym : Sym2 Ty → Option Sym :=
  Sym2.lift ⟨fun a b => if K.Compl a b then K.sym a else none, fun a b => by
    by_cases h : K.Compl a b
    · simp [h, K.compl_symm h, K.sym_eq h]
    · have h' : ¬ K.Compl b a := fun h' => h (K.compl_symm h')
      simp [h, h']⟩

/-- The symbol of two complementary types is their common symbol. -/
theorem pairSym_mk_of_compl {a b : Ty} (h : K.Compl a b) : K.pairSym s(a, b) = K.sym a := by
  classical
  simp [pairSym, h]

/-- Two types that are not complementary have no symbol together. -/
theorem pairSym_mk_of_not_compl {a b : Ty} (h : ¬ K.Compl a b) : K.pairSym s(a, b) = none := by
  classical
  simp [pairSym, h]

/-- Every type of a set of two types with a symbol `f` has the symbol `f`. -/
theorem sym_of_mem_of_pairSym {e : Sym2 Ty} {f : Sym} (he : K.pairSym e = some f) {a : Ty}
    (ha : a ∈ e) : K.sym a = some f := by
  induction e using Sym2.ind with
  | mk b c =>
    by_cases h : K.Compl b c
    · rw [pairSym_mk_of_compl K h] at he
      rcases Sym2.mem_iff.1 ha with rfl | rfl
      · exact he
      · exact (K.sym_eq h).symm.trans he
    · rw [pairSym_mk_of_not_compl K h] at he
      exact absurd he (by simp)

open Classical in
/-- **The selection of a set of symbols relative to a set of types** (Paper I, Definition 4.7,
STR-050): `(A, R) := (m_A, R ∩ 𝕋_A)`, where `m_A{ℓ, ℓ'} = [sym(ℓ) ∈ A]` on a pair of
complementary types, and `0` on the other sets of at most two types. -/
noncomputable def symbolSelection (R : Set Ty) (A : Set Sym) : Selection ℕ Ty :=
  ⟨fun e => (K.pairSym e).elim 0 fun f => if f ∈ A then 1 else 0, R ∩ K.typesOn A⟩

open Classical in
/-- The marks of the selection of a multiplicity `m` relative to `R` (Paper I, Definition 4.8):
on a pair of complementary types on `f`, `m_f` if it is free relative to `R`, and `[f ∈ |m|]` if
it is forced; `0` on the other sets of at most two types. -/
noncomputable def multiplicityMarks (R : Set Ty) (m : Sym → ℕ) (e : Sym2 Ty) : ℕ :=
  (K.pairSym e).elim 0 fun f => if IsFree R e then m f else if m f = 0 then 0 else 1

/-- **The selection of a multiplicity relative to a set of types** (Paper I, Definition 4.8,
STR-051): `(m, R) := (m̂, R ∩ 𝕋_{|m|})`, with the marks `multiplicityMarks`. -/
noncomputable def multiplicitySelection (R : Set Ty) (m : Sym → ℕ) : Selection ℕ Ty :=
  ⟨K.multiplicityMarks R m, R ∩ K.typesOn (Function.support m)⟩

/-- The marks of `(m, R)` are `multiplicityMarks R m`. -/
theorem multiplicitySelection_marks (R : Set Ty) (m : Sym → ℕ) :
    (K.multiplicitySelection R m).marks = K.multiplicityMarks R m :=
  rfl

/-- The required types of `(m, R)` are `R ∩ 𝕋_{|m|}`. -/
theorem multiplicitySelection_required (R : Set Ty) (m : Sym → ℕ) :
    (K.multiplicitySelection R m).required = R ∩ K.typesOn (Function.support m) :=
  rfl

/-- On a free pair of complementary types on `f`, the selection of `m` has `m_f` marks. -/
theorem multiplicityMarks_of_isFree {R : Set Ty} (m : Sym → ℕ) {e : Sym2 Ty} {f : Sym}
    (he : K.pairSym e = some f) (hfree : IsFree R e) : K.multiplicityMarks R m e = m f := by
  classical
  simp [multiplicityMarks, he, hfree]

/-- **Paper I, Lemma 4.9(3)** (STR-052): `(m, R) · (m', R) = (m + m', R)`. -/
theorem multiplicitySelection_add (R : Set Ty) (m m' : Sym → ℕ) :
    K.multiplicitySelection R m * K.multiplicitySelection R m' =
      K.multiplicitySelection R (m + m') := by
  classical
  refine Selection.ext ?_ ?_
  · funext e
    rw [Selection.mul_marks]
    show K.multiplicityMarks R m e + Selection.freeMarks (R ∩ K.typesOn (Function.support m))
      (K.multiplicityMarks R m') e = K.multiplicityMarks R (m + m') e
    cases hs : K.pairSym e with
    | none =>
      simp [multiplicityMarks, hs, Selection.freeMarks]
    | some f =>
      by_cases hfree : IsFree R e
      · have hfree' : IsFree (R ∩ K.typesOn (Function.support m)) e :=
          fun a ha haR => hfree a ha haR.1
        rw [Selection.freeMarks_of_isFree hfree', multiplicityMarks_of_isFree K m hs hfree,
          multiplicityMarks_of_isFree K m' hs hfree, multiplicityMarks_of_isFree K _ hs hfree,
          Pi.add_apply]
      · by_cases hm : m f = 0
        · have hfree' : IsFree (R ∩ K.typesOn (Function.support m)) e := by
            rintro a ha ⟨-, g, hg, hag⟩
            rw [sym_of_mem_of_pairSym K hs ha] at hag
            cases hag
            exact hg hm
          rw [Selection.freeMarks_of_isFree hfree']
          simp [multiplicityMarks, hs, hfree, hm]
        · have hforced : ¬ IsFree (R ∩ K.typesOn (Function.support m)) e := by
            intro h'
            apply hfree
            intro a ha haR
            exact h' a ha ⟨haR, f, hm, sym_of_mem_of_pairSym K hs ha⟩
          rw [Selection.freeMarks_of_not_isFree hforced]
          simp [multiplicityMarks, hs, hfree, hm]
  · rw [Selection.mul_required]
    show R ∩ K.typesOn (Function.support m) ∪ R ∩ K.typesOn (Function.support m') =
      R ∩ K.typesOn (Function.support (m + m'))
    rw [← Set.inter_union_distrib_left, ← typesOn_union]
    congr 2
    ext f
    simp only [Set.mem_union, Function.mem_support, Pi.add_apply, ne_eq]
    omega

/-- **Paper I, Lemma 4.9(3)** (STR-052): `(0, R) = (0, ∅)`, the unit of the selections. -/
theorem multiplicitySelection_zero (R : Set Ty) : K.multiplicitySelection R 0 = 1 := by
  classical
  refine Selection.ext ?_ ?_
  · funext e
    rw [Selection.one_marks]
    show K.multiplicityMarks R 0 e = 0
    cases hs : K.pairSym e with
    | none => simp [multiplicityMarks, hs]
    | some f => simp [multiplicityMarks, hs]
  · rw [Selection.one_required]
    show R ∩ K.typesOn (Function.support (0 : Sym → ℕ)) = ∅
    rw [Function.support_zero, typesOn_empty, Set.inter_empty]

/-- `(1_A, R) = (A, R)`: both give every pair of complementary types on `f` the mark
`[f ∈ A]` (Paper I, after Definition 4.8). -/
theorem multiplicitySelection_indicator (R : Set Ty) (A : Set Sym) :
    K.multiplicitySelection R (A.indicator 1) = K.symbolSelection R A := by
  classical
  refine Selection.ext ?_ ?_
  · funext e
    show K.multiplicityMarks R (A.indicator 1) e =
      (K.pairSym e).elim 0 fun f => if f ∈ A then 1 else 0
    cases hs : K.pairSym e with
    | none => simp [multiplicityMarks, hs]
    | some f =>
      by_cases hf : f ∈ A
      · simp [multiplicityMarks, hs, hf]
      · simp [multiplicityMarks, hs, hf]
  · show R ∩ K.typesOn (Function.support (A.indicator 1)) = R ∩ K.typesOn A
    congr 2
    ext f
    simp

/-- **Paper I, Lemma 4.9(3)** (STR-052): `(A, R) · (B, R) = (1_A + 1_B, R) = (B, R) · (A, R)`
for sets of symbols `A` and `B`. -/
theorem symbolSelection_mul (R : Set Ty) (A B : Set Sym) :
    K.symbolSelection R A * K.symbolSelection R B =
      K.multiplicitySelection R (A.indicator 1 + B.indicator 1) ∧
    K.symbolSelection R B * K.symbolSelection R A =
      K.multiplicitySelection R (A.indicator 1 + B.indicator 1) := by
  rw [← multiplicitySelection_indicator, ← multiplicitySelection_indicator,
    multiplicitySelection_add, multiplicitySelection_add, add_comm (B.indicator 1)]
  exact ⟨rfl, rfl⟩

/-! ## Executions of equal selections -/

section Relabel

variable {K}

attribute [local instance] GroupoidOver.decEqPositions

variable (h2 : K.Natural) {σ τ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}
  {X' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- An execution of `σ` read as one of a selection `τ = σ`: the same family, matching, marks and
residual. -/
def Execution.relabel (h : σ = τ) (e : Execution σ X) : Execution τ X where
  toMarked :=
    { y := e.toMarked.y
      N := e.toMarked.N
      c := e.toMarked.c
      res := e.toMarked.res
      isMatching := e.toMarked.isMatching
      contract_eq := e.toMarked.contract_eq
      complete := by subst h; exact e.toMarked.complete
      one_le := e.toMarked.one_le
      le_marks := by subst h; exact e.toMarked.le_marks
      eq_zero := e.toMarked.eq_zero }
  connected := e.connected

/-- `Int_σ(X)` read as `Int_τ(X)` for selections `σ = τ`: the identity on families, matchings,
marks and morphisms, with the identity bijections on residuals. -/
noncomputable def intRelabel (h : σ = τ) : MapOver (int h2 σ X) (int h2 τ X) where
  functor :=
    { obj := Execution.relabel h
      map := fun {e e'} f =>
        let g : Marked.Hom e.toMarked e'.toMarked := f
        (⟨g.base, g.map_N, g.map_c⟩ :
          Marked.Hom (e.relabel h).toMarked (e'.relabel h).toMarked)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  iso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    ContractionSystem.hom_ext <| Equiv.ext fun _ => rfl

/-- Relabelling along `rfl` is the identity map over `R_k`. -/
theorem intRelabel_rfl : intRelabel h2 (rfl : σ = σ) (X := X) = MapOver.id _ :=
  rfl

/-- The bijections of `intRelabel` on residuals are identities. -/
theorem intRelabel_pos (h : σ = τ) (e : (int h2 σ X).Obj) (r : ((int h2 σ X).over.proj.obj e).S) :
    (intRelabel h2 h).pos e r = r :=
  rfl

/-- Relabelling keeps weights and degrees. -/
theorem intRelabel_keeps (h : σ = τ) : (intRelabel h2 h (X := X)).Keeps :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Relabelling is an equivalence of groupoids. -/
theorem intRelabel_isEquivalence (h : σ = τ) :
    (intRelabel h2 h (X := X)).functor.IsEquivalence := by
  subst h
  rw [intRelabel_rfl]
  exact inferInstanceAs (𝟭 _).IsEquivalence

/-- Relabelling is natural in maps `X → X'` over `R_k`. -/
theorem intRelabel_naturality (F : MapOver X X') (h : σ = τ) :
    (intMap F h2 σ).comp (intRelabel h2 h) = (intRelabel h2 h).comp (intMap F h2 τ) := by
  subst h
  rw [intRelabel_rfl, intRelabel_rfl, MapOver.comp_id, MapOver.id_comp]

end Relabel

/-! ## Expansion into an equal selection -/

section ExpandTo

variable {K}

attribute [local instance] GroupoidOver.decEqPositions

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {σ σ' τ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}
  {X' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- Expansion read into `Int_τ(X)` for a selection `τ = σ · σ'`. -/
noncomputable def expandTo (h : σ * σ' = τ) : MapOver (int h2 σ' (int h2 σ X)) (int h2 τ X) :=
  (expand h1 h2 h3 h4).comp (intRelabel h2 h)

/-- Collapse read from `Int_τ(X)` for a selection `τ = σ · σ'`. -/
noncomputable def collapseTo (h : σ * σ' = τ) : MapOver (int h2 τ X) (int h2 σ' (int h2 σ X)) :=
  (intRelabel h2 h.symm).comp (collapse h1 h2 h3 h4)

/-- Expansion read into `Int_{σ·σ'}(X)` itself is `expand`. -/
theorem expandTo_rfl : expandTo h1 h2 h3 h4 (rfl : σ * σ' = σ * σ') (X := X) =
    expand h1 h2 h3 h4 := by
  rw [expandTo, intRelabel_rfl, MapOver.comp_id]

/-- Collapse read from `Int_{σ·σ'}(X)` itself is `collapse`. -/
theorem collapseTo_rfl : collapseTo h1 h2 h3 h4 (rfl : σ * σ' = σ * σ') (X := X) =
    collapse h1 h2 h3 h4 := by
  rw [collapseTo, intRelabel_rfl, MapOver.id_comp]

/-- Expansion read into `Int_τ(X)` is an equivalence of groupoids. -/
theorem expandTo_isEquivalence (h : σ * σ' = τ) :
    (expandTo h1 h2 h3 h4 h (X := X)).functor.IsEquivalence := by
  subst h
  rw [expandTo_rfl]
  exact expand_isEquivalence h1 h2 h3 h4

/-- Expansion read into `Int_τ(X)` keeps weights and degrees. -/
theorem expandTo_keeps (h : σ * σ' = τ) : (expandTo h1 h2 h3 h4 h (X := X)).Keeps :=
  (expand_keeps h1 h2 h3 h4).comp (intRelabel_keeps h2 h)

/-- Expansion after collapse, read through `τ`, is isomorphic over `R_k` to the identity. -/
theorem collapseTo_comp_expandTo (h : σ * σ' = τ) :
    ((collapseTo h1 h2 h3 h4 h (X := X)).comp (expandTo h1 h2 h3 h4 h)).IsoOver
      (MapOver.id _) := by
  subst h
  rw [expandTo_rfl, collapseTo_rfl]
  exact collapse_comp_expand h1 h2 h3 h4

/-- Collapse after expansion, read through `τ`, is isomorphic over `R_k` to the identity. -/
theorem expandTo_comp_collapseTo (h : σ * σ' = τ) :
    ((expandTo h1 h2 h3 h4 h (X := X)).comp (collapseTo h1 h2 h3 h4 h)).IsoOver
      (MapOver.id _) := by
  subst h
  rw [expandTo_rfl, collapseTo_rfl]
  exact expand_comp_collapse h1 h2 h3 h4

/-- Expansion read into `Int_τ(X)` is natural in maps `X → X'` over `R_k`. -/
theorem expandTo_naturality (h : σ * σ' = τ) (F : MapOver X X') :
    (intMap (intMap F h2 σ) h2 σ').comp (expandTo h1 h2 h3 h4 h) =
      (expandTo h1 h2 h3 h4 h).comp (intMap F h2 τ) := by
  subst h
  rw [expandTo_rfl, expandTo_rfl]
  exact expand_naturality h1 h2 h3 h4 F

end ExpandTo

/-! ## Lone instances -/

section Lone

variable {K}

attribute [local instance] GroupoidOver.decEqPositions

/-- A groupoid over `R_k` is **inert** for a selection `σ` (Paper I, Lemma 4.19) when no type of
a configuration `C_y` is required, and no type of a `C_y` is complementary to a type of a
`C_{y'}` with marks, for objects `y` and `y'` and types that may be equal. -/
def Inert (σ : Selection ℕ Ty) (Y : GroupoidOver.{u, v, w, w', x, x'} K) : Prop :=
  (∀ (y : Y.Obj) (r : (Y.over.proj.obj y).S), K.typ (Y.over.proj.obj y).C r ∉ σ.required) ∧
    ∀ (y y' : Y.Obj) (r : (Y.over.proj.obj y).S) (r' : (Y.over.proj.obj y').S),
      K.Compl (K.typ (Y.over.proj.obj y).C r) (K.typ (Y.over.proj.obj y').C r') →
        σ.marks s(K.typ (Y.over.proj.obj y).C r, K.typ (Y.over.proj.obj y').C r') = 0

/-- Every groupoid over `R_k` is inert for the unit selection `(0, ∅)` (Paper I, Lemma 4.19). -/
theorem inert_one (Y : GroupoidOver.{u, v, w, w', x, x'} K) : Inert (1 : Selection ℕ Ty) Y :=
  ⟨fun _ _ h => by rw [Selection.one_required] at h; exact Set.notMem_empty _ h,
    fun _ _ _ _ _ => by rw [Selection.one_marks]; rfl⟩

variable (h2 : K.Natural)
  (h0 : ∀ ⦃S : Type u⦄ [Finite S] (C : Conf S),
    K.contract C ∅ = some (K.transport (Unmatched.emptyEquiv S) C))
  {σ : Selection ℕ Ty} {Y : GroupoidOver.{u, v, w, w', x, x'} K}
  {Y' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- The family `(y)_{v ∈ {1}}` of one instance, indexed by `PUnit`. -/
abbrev loneFamily (y : Y.Obj) : Family Y := ⟨PUnit, fun _ => y⟩

/-- The position `(1, r)` of the family of one instance has the type of `r`. -/
theorem typ_loneFamily (y : Y.Obj) (r : (loneFamily y).Pos) :
    K.typ (loneFamily y).conf r = K.typ (Y.over.proj.obj y).C r.2 :=
  K.typ_prod _ r

/-- The execution `((y)_{v ∈ {1}}, ∅, ∅)` of one instance whose types are not required (Paper I,
Lemma 4.19 and the proof of Proposition 4.20(4)): complete, as no type of `C_y` is required. -/
noncomputable def loneExecutionOfNotRequired (y : Y.Obj)
    (hy : ∀ r, K.typ (Y.over.proj.obj y).C r ∉ σ.required) : (int h2 σ Y).Obj where
  toMarked :=
    { y := loneFamily y
      N := ∅
      c := 0
      res := K.transport (Unmatched.emptyEquiv _) (loneFamily y).conf
      isMatching := ⟨fun t ht => absurd ht (Finset.notMem_empty t),
        fun t ht => absurd ht (Finset.notMem_empty t)⟩
      contract_eq := h0 _
      complete := fun r hr => absurd (by rwa [typ_loneFamily] at hr) (hy r.2)
      one_le := fun t ht => absurd ht (Finset.notMem_empty t)
      le_marks := fun t ht => absurd ht (Finset.notMem_empty t)
      eq_zero := fun _ _ => rfl }
  connected := ⟨⟨PUnit.unit⟩, fun v w => by cases v; cases w; exact Relation.EqvGen.refl _⟩

/-- The execution `((y)_{v ∈ {1}}, ∅, ∅)` of one instance (Paper I, Lemma 4.19). -/
noncomputable def loneExecution (hY : Inert σ Y) (y : Y.Obj) : (int h2 σ Y).Obj :=
  loneExecutionOfNotRequired h2 h0 y (hY.1 y)

/-- The morphism `(id, g)` between executions of one instance (Paper I, Lemma 4.19). -/
noncomputable def loneHom (hY : Inert σ Y) {y y' : Y.Obj} (g : y ⟶ y') :
    loneExecution h2 h0 hY y ⟶ loneExecution h2 h0 hY y' :=
  (⟨IndexedFamily.Hom.mk (Equiv.refl _) fun _ => g, Finset.map_empty _, fun _ => rfl⟩ :
    Marked.Hom (loneExecution h2 h0 hY y).toMarked (loneExecution h2 h0 hY y').toMarked)

/-- The functor `ι_Y`, `y ↦ ((y)_{v ∈ {1}}, ∅, ∅)` and `g ↦ (id, g)` (Paper I, Lemma 4.19). -/
noncomputable def loneFunctor (hY : Inert σ Y) : Y.Obj ⥤ (int h2 σ Y).Obj where
  obj := loneExecution h2 h0 hY
  map := loneHom h2 h0 hY
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The bijection `r ↦ (1, r)` from the positions of `C_y` to those of the residual of
`ι_Y(y)`. -/
def loneEquiv (y : Y.Obj) :
    (Y.over.proj.obj y).S ≃ Unmatched (∅ : Finset (Sym2 (loneFamily y).Pos)) :=
  (Equiv.uniqueSigma fun _ : PUnit => (Y.over.proj.obj y).S).symm.trans (Unmatched.emptyEquiv _)

/-- Carried along `r ↦ (1, r)`, the configuration `C_y` is the residual of `ι_Y(y)`. -/
theorem transport_loneEquiv (y : Y.Obj) :
    K.transport (loneEquiv y) (Y.over.proj.obj y).C =
      K.transport (Unmatched.emptyEquiv _) (loneFamily y).conf := by
  rw [loneEquiv, K.transport_trans]
  exact congrArg (K.transport (Unmatched.emptyEquiv _))
    (K.prod_unique (fun _ : PUnit => (Y.over.proj.obj y).S) fun _ => (Y.over.proj.obj y).C).symm

/-- **`ι_Y` as a map over `R_k`** (Paper I, Lemma 4.19), with the bijections `r ↦ (1, r)` on
residuals. -/
noncomputable def lone (hY : Inert σ Y) : MapOver Y (int h2 σ Y) where
  functor := loneFunctor h2 h0 hY
  iso := NatIso.ofComponents (fun y => isoMk (loneEquiv y) (transport_loneEquiv y)) fun _ =>
    ContractionSystem.hom_ext <| Equiv.ext fun _ => rfl

/-- **Paper I, Lemma 4.19**: the bijections of `ι_Y` on residuals are `r ↦ (1, r)`. -/
theorem lone_pos (hY : Inert σ Y) (y : Y.Obj) (r : (Y.over.proj.obj y).S) :
    ((lone h2 h0 hY).pos y r).1 = ⟨PUnit.unit, r⟩ :=
  rfl

/-- **Paper I, Lemma 4.19**: `ι_Y` keeps weights and degrees. -/
theorem lone_keeps (hY : Inert σ Y) : (lone h2 h0 hY).Keeps :=
  ⟨fun y => Fintype.prod_unique fun _ : PUnit => Y.over.weight y,
    fun y => Fintype.sum_unique fun _ : PUnit => Y.over.degree y⟩

/-- `ι_Y` is full: a morphism between executions of one instance is `(id, g)`, for its
morphism `g` at the instance. -/
instance lone_full (hY : Inert σ Y) : (lone h2 h0 hY).functor.Full where
  map_surjective {y y'} f := ⟨IndexedFamily.Hom.map (Marked.Hom.base f) PUnit.unit, by
    refine Marked.Hom.ext (IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl) fun i => ?_)
    cases i
    exact (Category.comp_id _).symm⟩

/-- `ι_Y` is faithful. -/
instance lone_faithful (hY : Inert σ Y) : (lone h2 h0 hY).functor.Faithful where
  map_injective {y y'} {g g'} h := by
    have hb : (⟨Equiv.refl PUnit, fun _ => g⟩ : IndexedFamily.Hom (loneFamily y) (loneFamily y')) =
        ⟨Equiv.refl PUnit, fun _ => g'⟩ :=
      congrArg Marked.Hom.base h
    obtain ⟨-, hm⟩ := IndexedFamily.Hom.mk.inj hb
    exact congrFun (eq_of_heq hm) PUnit.unit

/-- Two instances of a family that a path of pairs joins are equal when every pair has its
positions on one instance. -/
theorem _root_.Contraction.IndexedFamily.eq_of_eqvGen_meets_of_fst_eq {Y₀ : Type*} [Groupoid Y₀]
    {S : Y₀ ⥤ Type u} {F : IndexedFamily Y₀} {N : Finset (Sym2 (F.Pos S))}
    (hN : ∀ P ∈ N, ∀ p ∈ P, ∀ p' ∈ P, p.1 = p'.1) {v v' : F.Index}
    (h : Relation.EqvGen (IndexedFamily.Meets S F N) v v') : v = v' := by
  induction h with
  | rel _ _ h => obtain ⟨P, hP, p, hp, p', hp', rfl, rfl⟩ := h; exact hN P hP p hp p' hp'
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Two instances of a family that a path of pairs of `∅` joins are equal. -/
theorem _root_.Contraction.IndexedFamily.eq_of_eqvGen_meets_empty {Y₀ : Type*} [Groupoid Y₀]
    {S : Y₀ ⥤ Type u} {F : IndexedFamily Y₀} {v v' : F.Index}
    (h : Relation.EqvGen (IndexedFamily.Meets S F ∅) v v') : v = v' :=
  IndexedFamily.eq_of_eqvGen_meets_of_fst_eq (fun _ hP => absurd hP (Finset.notMem_empty _)) h

/-- An execution of `σ` on a groupoid inert for `σ` has no pair: a pair would join two
complementary types with a mark. -/
theorem N_eq_empty_of_inert (hY : Inert σ Y) (Δ : (int h2 σ Y).Obj) : Δ.toMarked.N = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
  obtain ⟨a, b, -, rfl, hc⟩ := Δ.toMarked.isMatching.1 t ht
  have h1 := Δ.toMarked.one_le _ ht
  have h3 := Δ.toMarked.le_marks _ ht
  rw [K.typ_prod, K.typ_prod] at hc
  have h4 := hY.2 _ _ a.2 b.2 hc
  have h5 : K.pairTypes ((fam Y).over.proj.obj Δ.toMarked.y).C s(a, b) =
      s(K.typ (Y.over.proj.obj (Δ.toMarked.y.member a.1)).C a.2,
        K.typ (Y.over.proj.obj (Δ.toMarked.y.member b.1)).C b.2) :=
    (congrArg₂ (fun p q => s(p, q)) (K.typ_prod _ a) (K.typ_prod _ b) :)
  rw [h5, h4] at h3
  omega

/-- `ι_Y` is essentially surjective: an execution of `σ` on a groupoid inert for `σ` has no
pair, hence one instance, and is `ι_Y` of that instance up to isomorphism. -/
instance lone_essSurj (hY : Inert σ Y) : (lone h2 h0 hY).functor.EssSurj where
  mem_essImage Δ := by
    have hN := N_eq_empty_of_inert h2 hY Δ
    obtain ⟨⟨v₀⟩, hconn⟩ := Δ.connected
    have hv : ∀ v, v = v₀ := fun v =>
      IndexedFamily.eq_of_eqvGen_meets_empty (by rw [← hN]; exact hconn v v₀)
    let perm : PUnit.{u + 1} ≃ Δ.toMarked.y.Index :=
      ⟨fun _ => v₀, fun _ => PUnit.unit, fun _ => rfl, fun v => (hv v).symm⟩
    let f : Marked.Hom (loneExecution h2 h0 hY (Δ.toMarked.y.member v₀)).toMarked Δ.toMarked :=
      ⟨IndexedFamily.Hom.mk perm fun _ => 𝟙 _, by rw [hN]; rfl, fun t =>
        Δ.toMarked.eq_zero _ (by rw [hN]; exact Finset.notMem_empty _)⟩
    exact ⟨Δ.toMarked.y.member v₀, ⟨(Groupoid.isoEquivHom _ _).symm f⟩⟩

/-- `ι_Y` is an equivalence of groupoids: full, faithful and essentially surjective. -/
instance (hY : Inert σ Y) : (lone h2 h0 hY).functor.IsEquivalence where

/-- **Paper I, Lemma 4.19**: `ι_Y` is an equivalence over `R_k`. -/
theorem lone_isEquivalence (hY : Inert σ Y) : (lone h2 h0 hY).functor.IsEquivalence :=
  inferInstance

/-- The two composites of `lone_naturality` agree on objects: `ι_{Y'}(G y)` is the image of
`ι_Y(y)`. -/
theorem lone_naturality_obj (hY : Inert σ Y) (hY' : Inert σ Y') (F : MapOver Y Y') (y : Y.Obj) :
    loneExecution h2 h0 hY' (F.functor.obj y) =
      (intMap F h2 σ).functor.obj (loneExecution h2 h0 hY y) :=
  Execution.ext (Marked.ext rfl (heq_of_eq (Finset.map_empty _).symm) HEq.rfl)

/-- **Paper I, Lemma 4.19**: `ι` is natural in maps `(G, a) : Y → Y'` over `R_k` between inert
groupoids, `ι_{Y'} ∘ (G, a) = Int_σ(G, a) ∘ ι_Y` as maps over `R_k`. -/
theorem lone_naturality (hY : Inert σ Y) (hY' : Inert σ Y') (F : MapOver Y Y') :
    F.comp (lone h2 h0 hY') = (lone h2 h0 hY).comp (intMap F h2 σ) :=
  MapOver.ext_pos
    (Functor.hext (lone_naturality_obj h2 h0 hY hY' F) fun y y' _ =>
      Marked.hom_hext (congrArg Execution.toMarked (lone_naturality_obj h2 h0 hY hY' F y))
        (congrArg Execution.toMarked (lone_naturality_obj h2 h0 hY hY' F y')) HEq.rfl)
    fun y r => by
      have hN := eq_of_heq (congr_arg_heq (fun e : Execution σ Y' => e.toMarked.N)
        (lone_naturality_obj h2 h0 hY hY' F y) :)
      exact (Subtype.heq_iff_coe_eq fun s => Iff.of_eq (congrArg (fun N => ∀ t ∈ N, s ∉ t) hN)).2
        rfl

end Lone

/-! ## Staging adds multiplicities -/

/-- `R_k` as a groupoid over itself (Paper I, Theorem 4.34): over itself by the identity, with
every weight and degree `1`. -/
def configurationsOver : GroupoidOver.{u, v, w, w', max (u + 1) v, u} K where
  Obj := K.Configurations
  «over» :=
    { proj := 𝟭 _
      weight := fun _ => 1
      degree := fun _ => 1
      weight_eq_of_hom := fun _ => rfl
      degree_eq_of_hom := fun _ => rfl }

section Multiplicities

variable {K}

attribute [local instance] GroupoidOver.decEqPositions

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) (R : Set Ty)
  (m m' : Sym → ℕ) {X : GroupoidOver.{u, v, w, w', x, x'} K}
  {X' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- **Expansion of multiplicities** (Paper I, Theorem 4.34(1)), from
`Int_{(m', R)}(Int_{(m, R)}(X))` to `Int_{(m + m', R)}(X)`: `Expand` for `(m, R)` and `(m', R)`,
read into `Int_{(m + m', R)}(X)` through `(m, R) · (m', R) = (m + m', R)` (Lemma 4.9(3)). -/
noncomputable def expandMult :
    MapOver (int h2 (K.multiplicitySelection R m') (int h2 (K.multiplicitySelection R m) X))
      (int h2 (K.multiplicitySelection R (m + m')) X) :=
  expandTo h1 h2 h3 h4 (K.multiplicitySelection_add R m m')

/-- **Collapse of multiplicities** (Paper I, Theorem 4.34(1)), the quasi-inverse of
`expandMult`. -/
noncomputable def collapseMult :
    MapOver (int h2 (K.multiplicitySelection R (m + m')) X)
      (int h2 (K.multiplicitySelection R m') (int h2 (K.multiplicitySelection R m) X)) :=
  collapseTo h1 h2 h3 h4 (K.multiplicitySelection_add R m m')

/-- **Paper I, Theorem 4.34(1)**: the expansion of `Γ` is the expansion of Theorem 4.18, the
gluing of Definition 4.17(1), read as an execution of `(m + m', R)`. -/
theorem expandMult_obj
    (Γ : (int h2 (K.multiplicitySelection R m') (int h2 (K.multiplicitySelection R m) X)).Obj) :
    (expandMult h1 h2 h3 h4 R m m').functor.obj Γ =
      ((expand h1 h2 h3 h4).functor.obj Γ).relabel (K.multiplicitySelection_add R m m') :=
  rfl

/-- **Paper I, Theorem 4.34(1)**: expansion of multiplicities is an equivalence over `R_k`. -/
theorem expandMult_isEquivalence :
    (expandMult h1 h2 h3 h4 R m m' (X := X)).functor.IsEquivalence :=
  expandTo_isEquivalence h1 h2 h3 h4 _

/-- **Paper I, Theorem 4.34(1)**: expansion of multiplicities keeps weights and degrees. -/
theorem expandMult_keeps : (expandMult h1 h2 h3 h4 R m m' (X := X)).Keeps :=
  expandTo_keeps h1 h2 h3 h4 _

/-- **Paper I, Theorem 4.34(1)**: `Expand ∘ Collapse` is isomorphic over `R_k` to the identity. -/
theorem collapseMult_comp_expandMult :
    ((collapseMult h1 h2 h3 h4 R m m' (X := X)).comp (expandMult h1 h2 h3 h4 R m m')).IsoOver
      (MapOver.id _) :=
  collapseTo_comp_expandTo h1 h2 h3 h4 _

/-- **Paper I, Theorem 4.34(1)**: `Collapse ∘ Expand` is isomorphic over `R_k` to the identity. -/
theorem expandMult_comp_collapseMult :
    ((expandMult h1 h2 h3 h4 R m m' (X := X)).comp (collapseMult h1 h2 h3 h4 R m m')).IsoOver
      (MapOver.id _) :=
  expandTo_comp_collapseTo h1 h2 h3 h4 _

/-- **Paper I, Theorem 4.34(1)**: expansion of multiplicities is natural in maps `X → X'` over
`R_k`. -/
theorem expandMult_naturality (F : MapOver X X') :
    (intMap (intMap F h2 (K.multiplicitySelection R m)) h2 (K.multiplicitySelection R m')).comp
        (expandMult h1 h2 h3 h4 R m m') =
      (expandMult h1 h2 h3 h4 R m m').comp (intMap F h2 (K.multiplicitySelection R (m + m'))) :=
  expandTo_naturality h1 h2 h3 h4 _ F

/-- **The stage marks of the expansion** (Paper I, Theorem 4.34(1)): a free link on `f` formed in
the second stage with the stage mark `c'` gets the stage mark `m_f + c'`. -/
theorem expandMult_c_map_val_of_isFree
    (Γ : (int h2 (K.multiplicitySelection R m') (int h2 (K.multiplicitySelection R m) X)).Obj)
    {t' : Sym2 (Unmatched (unionN fun j => (Γ.toMarked.y.member j).toMarked))}
    (ht' : t' ∈ (markedMapObj h2 _ (unionMap h2 h3 h4) Γ.toMarked).N) {f : Sym}
    (hf : K.pairSym (K.pairTypes ((fam X).over.proj.obj
      ((expandMult h1 h2 h3 h4 R m m').functor.obj Γ).toMarked.y).C (Sym2.map Subtype.val t')) =
        some f)
    (hfree : IsFree R (K.pairTypes ((fam X).over.proj.obj
      ((expandMult h1 h2 h3 h4 R m m').functor.obj Γ).toMarked.y).C (Sym2.map Subtype.val t'))) :
    ((expandMult h1 h2 h3 h4 R m m').functor.obj Γ).toMarked.c (Sym2.map Subtype.val t') =
      m f + (markedMapObj h2 _ (unionMap h2 h3 h4) Γ.toMarked).c t' :=
  (expandMarked_c_map_val h1 h2 h3 h4 Γ.toMarked ht').trans
    (congrArg (· + _) (multiplicityMarks_of_isFree K m hf hfree))

/-- **Paper I, Theorem 4.34(2)**: `ι_X : X → Int_{(0, R)}(X)`, the map of Lemma 4.19 for the
unit `(0, ∅)`, read through `(0, R) = (0, ∅)` (Lemma 4.9(3)). -/
noncomputable def loneMult : MapOver X (int h2 (K.multiplicitySelection R 0) X) :=
  (lone h2 h4.1 (inert_one X)).comp (intRelabel h2 (K.multiplicitySelection_zero R).symm)

/-- **Paper I, Theorem 4.34(2)**: `ι_X` is an equivalence over `R_k`. -/
theorem loneMult_isEquivalence : (loneMult h2 h4 R (X := X)).functor.IsEquivalence := by
  have := lone_isEquivalence h2 h4.1 (inert_one X)
  have := intRelabel_isEquivalence h2 (K.multiplicitySelection_zero R).symm (X := X)
  exact inferInstanceAs (Functor.IsEquivalence (_ ⋙ _))

/-- **Paper I, Theorem 4.34(2)**: `ι_X` keeps weights and degrees. -/
theorem loneMult_keeps : (loneMult h2 h4 R (X := X)).Keeps :=
  (lone_keeps h2 h4.1 (inert_one X)).comp (intRelabel_keeps h2 _)

/-- **Paper I, Theorem 4.34(2)**: `ι_X` is natural in `X`,
`ι_{X'} ∘ (G, a) = Int_{(0, R)}(G, a) ∘ ι_X` as maps over `R_k`. -/
theorem loneMult_naturality (F : MapOver X X') :
    F.comp (loneMult h2 h4 R) =
      (loneMult h2 h4 R).comp (intMap F h2 (K.multiplicitySelection R 0)) := by
  rw [loneMult, loneMult, ← MapOver.comp_assoc,
    lone_naturality h2 h4.1 (inert_one X) (inert_one X') F, MapOver.comp_assoc,
    intRelabel_naturality, ← MapOver.comp_assoc]

include h1 h3 h4 in
/-- **Paper I, Theorem 4.34(4)**: executions with one requirement commute and add up,
`Int_{(B, R)}(Int_{(A, R)}(X)) ≃ Int_{(1_A + 1_B, R)}(X) ≃ Int_{(A, R)}(Int_{(B, R)}(X))`, by
equivalences over `R_k` that keep weights and degrees. -/
theorem symbolSelection_int_comm (A B : Set Sym) :
    (∃ E : MapOver (int h2 (K.symbolSelection R B) (int h2 (K.symbolSelection R A) X))
        (int h2 (K.multiplicitySelection R (A.indicator 1 + B.indicator 1)) X),
      E.functor.IsEquivalence ∧ E.Keeps) ∧
    ∃ E : MapOver (int h2 (K.symbolSelection R A) (int h2 (K.symbolSelection R B) X))
        (int h2 (K.multiplicitySelection R (A.indicator 1 + B.indicator 1)) X),
      E.functor.IsEquivalence ∧ E.Keeps :=
  ⟨⟨_, expandTo_isEquivalence h1 h2 h3 h4 (K.symbolSelection_mul R A B).1,
      expandTo_keeps h1 h2 h3 h4 (K.symbolSelection_mul R A B).1⟩,
    ⟨_, expandTo_isEquivalence h1 h2 h3 h4 (K.symbolSelection_mul R A B).2,
      expandTo_keeps h1 h2 h3 h4 (K.symbolSelection_mul R A B).2⟩⟩

variable (X) in
/-- `Int_σ^{n+1}(X)`: `n + 1` executions of `σ`, one after the other. -/
noncomputable def intIter (σ : Selection ℕ Ty) :
    ℕ → GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K
  | 0 => int h2 σ X
  | n + 1 => int h2 σ (intIter σ n)

include h1 h3 h4 in
/-- **Paper I, Theorem 4.34(4)**: `n + 1` executions on `A` are one execution with the
multiplicity `(n + 1) 1_A`, by an equivalence over `R_k` that keeps weights and degrees. -/
theorem intIter_symbolSelection (A : Set Sym) (n : ℕ) :
    ∃ E : MapOver (intIter h2 X (K.symbolSelection R A) n)
        (int h2 (K.multiplicitySelection R ((n + 1) • A.indicator 1)) X),
      E.functor.IsEquivalence ∧ E.Keeps := by
  induction n with
  | zero =>
    have h : K.symbolSelection R A = K.multiplicitySelection R ((0 + 1) • A.indicator 1) := by
      rw [zero_add, one_nsmul, multiplicitySelection_indicator]
    exact ⟨intRelabel h2 h, intRelabel_isEquivalence h2 h, intRelabel_keeps h2 h⟩
  | succ n ih =>
    obtain ⟨E, hE, hk⟩ := ih
    have h : K.multiplicitySelection R ((n + 1) • A.indicator 1) * K.symbolSelection R A =
        K.multiplicitySelection R ((n + 1 + 1) • A.indicator 1) := by
      rw [← multiplicitySelection_indicator, multiplicitySelection_add, succ_nsmul _ (n + 1)]
    have h5 := intMap_isEquivalence h2 (K.symbolSelection R A) E
    have h6 := expandTo_isEquivalence h1 h2 h3 h4 h (X := X)
    show ∃ E : MapOver (int h2 (K.symbolSelection R A) (intIter h2 X (K.symbolSelection R A) n))
        (int h2 (K.multiplicitySelection R ((n + 1 + 1) • A.indicator 1)) X),
      E.functor.IsEquivalence ∧ E.Keeps
    exact ⟨(intMap E h2 _).comp (expandTo h1 h2 h3 h4 h),
      inferInstanceAs (Functor.IsEquivalence (_ ⋙ _)),
      (intMap_keeps E h2 _ hk).comp (expandTo_keeps h1 h2 h3 h4 h)⟩

include h4 in
/-- **Paper I, Theorem 4.34(4)**, for no execution: `X ≃ Int_{(0 · 1_A, R)}(X)`, which is (2). -/
theorem symbolSelection_no_execution (A : Set Sym) :
    ∃ E : MapOver X (int h2 (K.multiplicitySelection R ((0 : ℕ) • A.indicator 1)) X),
      E.functor.IsEquivalence ∧ E.Keeps := by
  have h : K.multiplicitySelection R 0 = K.multiplicitySelection R ((0 : ℕ) • A.indicator 1) := by
    rw [zero_nsmul]
  have := loneMult_isEquivalence h2 h4 R (X := X)
  have := intRelabel_isEquivalence h2 h (X := X)
  exact ⟨(loneMult h2 h4 R).comp (intRelabel h2 h),
    inferInstanceAs (Functor.IsEquivalence (_ ⋙ _)),
    (loneMult_keeps h2 h4 R).comp (intRelabel_keeps h2 h)⟩

end Multiplicities

end ContractionSystem

end Contraction
