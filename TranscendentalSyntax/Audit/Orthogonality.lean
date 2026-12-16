import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022
import TranscendentalSyntax.Audit.PrintedRoots
import TranscendentalSyntax.Sources.Tests.Roots
import TranscendentalSyntax.Sources.Tests.Orthogonality

/-!
# Orthogonality and behaviours, in ES2022's words

ES2022's Definition 5.1 (p. 44): "We define binary relations of orthogonality between two
constellations `Φ₁` and `Φ₂` w.r.t. a set of colours `A ⊆ C`:
`Φ₁ ⊥fin_A Φ₂` when `|Ex_A(Φ₁ ⊎ Φ₂)| < ∞`; `Φ₁ ⊥1_A Φ₂` when `|Ex_A(Φ₁ ⊎ Φ₂)| = 1`;
`Φ₁ ⊥R_A Φ₂` when `Ex(Φ₁ ⊎ Φ₂) = {Roots(Φ₁ ⊎ Φ₂)}` where `Roots(Φ)` is the star of uncoloured
rays in `Φ`. The orthogonal of a set of constellations `A` is defined by
`A^⊥_A := {Φ | ∀Φ′ ∈ A, Φ ⊥_A Φ′}`." The thesis's §69.4 (p. 323) states the same three relations
over a set of colours `C`, with `AEx`, the execution as classes (§69.3). Definitions 5.10 and 5.11
(p. 48): "A pre-behaviour `A` is a set of constellations"; "A pre-behaviour `A` is a behaviour when
there exists a pre-behaviour `B` such that `A = B^⊥`."

Read as follows.

* Each relation is read on counts and on sets of entries (the paper's Definition 2.13,
  `def:readings`): `|Ψ| < ∞` is finitely many classes, or finitely many entries up to renaming and
  reordering (`Finite`); `|Ψ| = 1` is exactly one class, or some class and one entry
  (`Single`); `Ψ = {s}` is exactly one class, whose star is `s`, or some class and the single entry
  `s` (`IsSingleton`), stars compared as clauses up to `Clause.Variant` (`Same`).
* ⊥R is read with `Ex_A`, where ES2022 prints `Ex` (all colours); the two agree when `A` is all
  colours, the only selection the audit uses with ⊥R. `Roots(Φ)` is the star of the uncoloured
  rays of the stars of `Φ`, listed once each (`ListsUncoloured`); the stars are renamed apart, the
  `n`-th by `slot n` (`roots`), since ES2022's stars each have their own variables. When
  infinitely many stars have uncoloured rays, no list exists, and ⊥R fails.
* For comparison, `Test` has a fourth test, not ES2022's: ⊥R with the roots as printed
  (`Test.printedRoots`, `printedRoots`), the uncoloured rays joined in order and not renamed, the
  old library's reading (`Audit/PrintedRoots.lean`).
* A pre-behaviour is a set of constellations indexed in one universe (`PreBehaviour`).

What is proved:

* the tests read an execution up to the reading: equal constellations, in a reading, pass the same
  tests (`Finite.of_same`, `Single.of_same`, `IsSingleton.of_same`), and counts imply entries
  (`Finite.entries`, `Single.entries`, `IsSingleton.entries`);
* the orthogonal of the singleton `{Φ′}` is the set of constellations orthogonal to `Φ′`
  (`mem_orthogonal_singleton`), and it is a behaviour (`isBehaviour_orthogonal`);
* **ES2022's tests are the library's.** For a selection closed under `op`, each relation, in each
  reading, is the library's test of the two translated programmes on the underlying symbols with
  structural maximality (`Sources/Tests/Orthogonality`, `Sources/Tests/Roots`): `orthogonal_fin_counts_iff`,
  `orthogonal_fin_entries_iff`, `orthogonal_one_counts_iff`, `orthogonal_one_entries_iff`,
  `orthogonal_roots_counts_iff`, `orthogonal_roots_entries_iff`. The last two go through a lemma
  that reads `Ex_A(Φ₁ ⊎ Φ₂) = {s}` for any star `s` (`isSingleton_counts_iff`,
  `isSingleton_entries_iff`).
* **⊥R as printed is the library's**, likewise (`Orthogonal.PrintedRoots`,
  `Orthogonal.PrintedRootsSets` of `Audit/PrintedRoots`): `orthogonal_printedRoots_counts_iff`,
  `orthogonal_printedRoots_entries_iff`.
* **The two readings of ⊥R agree when the terms are ground.** ES2022's roots as printed are the
  library's printed roots of the translated programme (`printedRoots_map`); when the terms of the
  translated programme are ground (`GroundTerms`), they are the roots renamed apart
  (`printedRoots_eq_roots`). So on two constellations with ground terms, ⊥R as printed and ⊥R
  renamed apart are equivalent, in each reading and for every selection
  (`orthogonal_printedRoots_iff_roots`). Unions and executions of constellations with ground terms
  have ground terms (`groundTerms_union`, `groundTerms_ex`).
-/

namespace TranscendentalSyntax

namespace ES2022

universe u v v₁ v₂

variable {Symbol : Type u}

/-! ## The tests, as properties of an execution -/

section Tests

variable {κ : Type v} {κ' : Type v₁}

/-- `|Ψ| < ∞`: finitely many stars, on counts; finitely many up to renaming and reordering, on
entries. -/
def Finite : Reading → (κ → Star Symbol) → Prop
  | .counts, _ => ∃ L : List κ, ∀ k, k ∈ L
  | .entries, Ψ => ∃ L : List (Star Symbol), ∀ k, ∃ s ∈ L,
      Clause.Variant (programme Ψ k) (s.map Ray.toItem)

/-- `|Ψ| = 1`: exactly one star, on counts; some star, and every star a variant of it, on
entries. -/
def Single : Reading → (κ → Star Symbol) → Prop
  | .counts, _ => ∃ k : κ, ∀ k', k' = k
  | .entries, Ψ => ∃ k, ∀ k', Clause.Variant (programme Ψ k') (programme Ψ k)

/-- `Ψ = {s}`: exactly one star, a variant of `s`, on counts; some star, and every star a variant
of `s`, on entries. -/
def IsSingleton : Reading → (κ → Star Symbol) → Star Symbol → Prop
  | .counts, Ψ, s => ∃ k, (∀ k', k' = k) ∧ Clause.Variant (programme Ψ k) (s.map Ray.toItem)
  | .entries, Ψ, s => Nonempty κ ∧ ∀ k, Clause.Variant (programme Ψ k) (s.map Ray.toItem)

theorem Finite.entries {Ψ : κ → Star Symbol} (h : Finite .counts Ψ) : Finite .entries Ψ := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L.map Ψ, fun k => ⟨Ψ k, List.mem_map_of_mem (hL k), Clause.Variant.refl _⟩⟩

theorem Single.entries {Ψ : κ → Star Symbol} (h : Single .counts Ψ) : Single .entries Ψ := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun k' => hk k' ▸ Clause.Variant.refl _⟩

theorem IsSingleton.entries {Ψ : κ → Star Symbol} {s : Star Symbol}
    (h : IsSingleton .counts Ψ s) : IsSingleton .entries Ψ s := by
  obtain ⟨k, hk, hv⟩ := h
  exact ⟨⟨k⟩, fun k' => hk k' ▸ hv⟩

/-- A single star is a finite execution. -/
theorem Single.finite {r : Reading} {Ψ : κ → Star Symbol} (h : Single r Ψ) : Finite r Ψ := by
  cases r
  · obtain ⟨k, hk⟩ := h
    exact ⟨[Ψ k], fun k' => ⟨Ψ k, List.mem_singleton_self _, hk k'⟩⟩
  · obtain ⟨k, hk⟩ := h
    exact ⟨[k], fun k' => hk k' ▸ List.mem_singleton_self _⟩

/-- A singleton is a single star. -/
theorem IsSingleton.single {r : Reading} {Ψ : κ → Star Symbol} {s : Star Symbol}
    (h : IsSingleton r Ψ s) : Single r Ψ := by
  cases r
  · obtain ⟨⟨k⟩, hk⟩ := h
    exact ⟨k, fun k' => (hk k').trans (hk k).symm⟩
  · obtain ⟨k, hk, -⟩ := h
    exact ⟨k, hk⟩

/-- Constellations equal in a reading are finite together. -/
theorem Finite.of_same {r : Reading} {Ψ : κ → Star Symbol} {Ψ' : κ' → Star Symbol}
    (h : Same r Ψ Ψ') (hf : Finite r Ψ) : Finite r Ψ' := by
  cases r
  · obtain ⟨L, hL⟩ := hf
    refine ⟨L, fun k' => ?_⟩
    obtain ⟨k, hk⟩ := h.2 k'
    obtain ⟨s, hs, hv⟩ := hL k
    exact ⟨s, hs, hk.trans hv⟩
  · obtain ⟨m⟩ := h
    obtain ⟨L, hL⟩ := hf
    refine ⟨L.map m.toFun, fun k' => ?_⟩
    rw [← m.right_inv k']
    exact List.mem_map_of_mem (hL _)

/-- Constellations equal in a reading have a single star together. -/
theorem Single.of_same {r : Reading} {Ψ : κ → Star Symbol} {Ψ' : κ' → Star Symbol}
    (h : Same r Ψ Ψ') (hs : Single r Ψ) : Single r Ψ' := by
  cases r
  · obtain ⟨k, hk⟩ := hs
    obtain ⟨k', hk'⟩ := h.1 k
    refine ⟨k', fun k'' => ?_⟩
    obtain ⟨k₀, hk₀⟩ := h.2 k''
    exact hk₀.trans ((hk k₀).trans hk')
  · obtain ⟨m⟩ := h
    obtain ⟨k, hk⟩ := hs
    refine ⟨m.toFun k, fun k' => ?_⟩
    rw [← m.right_inv k', hk (m.invFun k')]

/-- Constellations equal in a reading are the same singleton together. -/
theorem IsSingleton.of_same {r : Reading} {Ψ : κ → Star Symbol} {Ψ' : κ' → Star Symbol}
    {s : Star Symbol} (h : Same r Ψ Ψ') (hs : IsSingleton r Ψ s) : IsSingleton r Ψ' s := by
  cases r
  · obtain ⟨⟨k⟩, hk⟩ := hs
    obtain ⟨k', -⟩ := h.1 k
    refine ⟨⟨k'⟩, fun k'' => ?_⟩
    obtain ⟨k₀, hk₀⟩ := h.2 k''
    exact hk₀.trans (hk k₀)
  · obtain ⟨m⟩ := h
    obtain ⟨k, hk, hv⟩ := hs
    refine ⟨m.toFun k, fun k' => ?_, (m.variant k).symm.trans hv⟩
    rw [← m.right_inv k', hk (m.invFun k')]

end Tests

/-! ## Roots -/

/-- The ray is uncoloured. -/
def Ray.isUncoloured : Ray Symbol → Bool
  | .uncoloured _ => true
  | .coloured _ _ => false

/-- The uncoloured rays of a star, in order. -/
def uncoloured (s : Star Symbol) : Star Symbol :=
  s.filter Ray.isUncoloured

section Roots

variable {ι : Type v}

/-- The uncoloured rays of the stars at the indices of a list, in order, those of the star at
position `n` of the list renamed by `slot (n₀ + n)`. -/
def rootsFrom (Φ : ι → Star Symbol) : Nat → List ι → Star Symbol
  | _, [] => []
  | n, i :: L => (uncoloured (Φ i)).map (Ray.rename (slot n)) ++ rootsFrom Φ (n + 1) L

/-- `Roots(Φ)` over a list of indices (ES2022, Definition 5.1): the uncoloured rays of the stars at
the indices, in order, those of the `n`-th star renamed by `slot n`. -/
def roots (Φ : ι → Star Symbol) (L : List ι) : Star Symbol :=
  rootsFrom Φ 0 L

/-- The list names, once each, every star of the constellation with an uncoloured ray. -/
structure ListsUncoloured (Φ : ι → Star Symbol) (L : List ι) : Prop where
  nodup : L.Nodup
  mem : ∀ i, uncoloured (Φ i) ≠ [] → i ∈ L

theorem uncoloured_map (s : Star Symbol) :
    (uncoloured s).map Ray.toItem = Clause.terms (s.map Ray.toItem) := by
  unfold uncoloured Clause.terms
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro r _
  cases r <;> rfl

theorem rootsFrom_map (Φ : ι → Star Symbol) :
    ∀ (n : Nat) (L : List ι),
      (rootsFrom Φ n L).map Ray.toItem = _root_.TranscendentalSyntax.rootsFrom (programme Φ) n L
  | _, [] => rfl
  | n, i :: L => by
    rw [rootsFrom, _root_.TranscendentalSyntax.rootsFrom, List.map_append, rootsFrom_map Φ (n + 1) L,
      List.map_map]
    congr 1
    rw [programme, ← uncoloured_map, List.map_map]
    congr 1
    funext r
    exact Ray.toItem_rename _ r

/-- ES2022's roots are the library's roots of the translated programme. -/
theorem roots_map (Φ : ι → Star Symbol) (L : List ι) :
    (roots Φ L).map Ray.toItem = _root_.TranscendentalSyntax.roots (programme Φ) L :=
  rootsFrom_map Φ 0 L

theorem uncoloured_eq_nil_iff (Φ : ι → Star Symbol) (i : ι) :
    uncoloured (Φ i) = [] ↔ (programme Φ i).terms = [] := by
  rw [programme, ← uncoloured_map, List.map_eq_nil_iff]

/-- A list names the stars with uncoloured rays exactly when it names the clauses with terms. -/
theorem listsUncoloured_iff (Φ : ι → Star Symbol) (L : List ι) :
    ListsUncoloured Φ L ↔ ListsTerms (programme Φ) L := by
  constructor
  · rintro ⟨hn, hm⟩
    exact ⟨hn, fun i hi => hm i fun h => hi ((uncoloured_eq_nil_iff Φ i).mp h)⟩
  · rintro ⟨hn, hm⟩
    exact ⟨hn, fun i hi => hm i fun h => hi ((uncoloured_eq_nil_iff Φ i).mpr h)⟩

/-- `Roots(Φ)` as printed, over a list of indices: the uncoloured rays of the stars at the indices,
in order, not renamed. This is the old library's reading, kept for comparison
(`Audit/PrintedRoots.lean`). -/
def printedRoots (Φ : ι → Star Symbol) : List ι → Star Symbol
  | [] => []
  | i :: L => uncoloured (Φ i) ++ printedRoots Φ L

/-- ES2022's roots as printed are the library's printed roots of the translated programme. -/
theorem printedRoots_map (Φ : ι → Star Symbol) :
    ∀ L : List ι,
      (printedRoots Φ L).map Ray.toItem = _root_.TranscendentalSyntax.printedRoots (programme Φ) L
  | [] => rfl
  | i :: L => by
    rw [printedRoots, _root_.TranscendentalSyntax.printedRoots_cons, List.map_append,
      printedRoots_map Φ L, uncoloured_map]
    rfl

/-- **Ground agreement, for stars.** When the translated programme has ground terms, ES2022's roots
as printed are the roots renamed apart. -/
theorem printedRoots_eq_roots {Φ : ι → Star Symbol} (h : GroundTerms (programme Φ))
    (L : List ι) : printedRoots Φ L = roots Φ L :=
  (List.map_inj_right fun _ _ e => Ray.toItem_injective e).1 (by
    rw [printedRoots_map, roots_map, _root_.TranscendentalSyntax.printedRoots_eq_roots h])

end Roots

/-! ## The orthogonalities -/

/-- The three tests of ES2022's Definition 5.1 (and of the thesis's §69.4), and ⊥R with the roots as
printed, kept for comparison. -/
inductive Test where
  /-- `⊥fin`: finitely many. -/
  | fin
  /-- `⊥1`: exactly one. -/
  | one
  /-- `⊥R`: the roots alone. -/
  | roots
  /-- `⊥R` with the roots as printed (`printedRoots`): the uncoloured rays, not renamed apart. This
  is the old library's reading of ⊥R, kept for comparison; it is not one of ES2022's tests. -/
  | printedRoots
  deriving DecidableEq, Repr

section Orthogonality

variable [DecidableEq Symbol]

/-- `Φ₁ ⊥_A Φ₂` (ES2022, Definition 5.1; thesis, §69.4), in a reading, for one of the tests, on
the execution `Ex_A(Φ₁ ⊎ Φ₂)`. -/
def Orthogonal {ι₁ : Type v₁} {ι₂ : Type v₂} (r : Reading) (t : Test) (A : Colour Symbol → Prop)
    (Φ₁ : ι₁ → Star Symbol) (Φ₂ : ι₂ → Star Symbol) : Prop :=
  match t with
  | .fin => Finite r (ex (union Φ₁ Φ₂) A)
  | .one => Single r (ex (union Φ₁ Φ₂) A)
  | .roots => ∃ L, ListsUncoloured (union Φ₁ Φ₂) L ∧
      IsSingleton r (ex (union Φ₁ Φ₂) A) (roots (union Φ₁ Φ₂) L)
  | .printedRoots => ∃ L, ListsUncoloured (union Φ₁ Φ₂) L ∧
      IsSingleton r (ex (union Φ₁ Φ₂) A) (printedRoots (union Φ₁ Φ₂) L)

/-- A pre-behaviour (ES2022, Definition 5.10): a set of constellations, here those indexed by types
of one universe. -/
def PreBehaviour (Symbol : Type u) : Type (max u (v + 1)) :=
  (ι : Type v) → (ι → Star Symbol) → Prop

namespace PreBehaviour

/-- The orthogonal `B^⊥` (ES2022, after Definition 5.1): the constellations orthogonal to every
member of `B`. -/
def orthogonal (r : Reading) (t : Test) (A : Colour Symbol → Prop)
    (B : PreBehaviour.{u, v} Symbol) : PreBehaviour.{u, v} Symbol :=
  fun _ Φ => ∀ (ι' : Type v) (Φ' : ι' → Star Symbol), B ι' Φ' → Orthogonal r t A Φ Φ'

/-- A behaviour (ES2022, Definition 5.11): the orthogonal of some pre-behaviour. -/
def IsBehaviour (r : Reading) (t : Test) (A : Colour Symbol → Prop)
    (X : PreBehaviour.{u, v} Symbol) : Prop :=
  ∃ B : PreBehaviour.{u, v} Symbol, ∀ ι Φ, X ι Φ ↔ B.orthogonal r t A ι Φ

/-- The pre-behaviour `{Φ′}`. -/
def singleton {ι' : Type v} (Φ' : ι' → Star Symbol) : PreBehaviour.{u, v} Symbol :=
  fun κ Ψ => ∃ h : ι' = κ, Ψ = h ▸ Φ'

/-- The orthogonal of a set is a behaviour. -/
theorem isBehaviour_orthogonal (r : Reading) (t : Test) (A : Colour Symbol → Prop)
    (B : PreBehaviour.{u, v} Symbol) : IsBehaviour r t A (B.orthogonal r t A) :=
  ⟨B, fun _ _ => Iff.rfl⟩

/-- The orthogonal of `{Φ′}` is the set of constellations orthogonal to `Φ′`. -/
theorem mem_orthogonal_singleton {r : Reading} {t : Test} {A : Colour Symbol → Prop}
    {ι ι' : Type v} {Φ : ι → Star Symbol} {Φ' : ι' → Star Symbol} :
    (singleton Φ').orthogonal r t A ι Φ ↔ Orthogonal r t A Φ Φ' := by
  constructor
  · intro h
    exact h ι' Φ' ⟨rfl, rfl⟩
  · rintro h κ Ψ ⟨rfl, rfl⟩
    exact h

end PreBehaviour

end Orthogonality

/-! ## ES2022's tests are the library's -/

theorem programme_union {ι₁ : Type v₁} {ι₂ : Type v₂} (Φ₁ : ι₁ → Star Symbol)
    (Φ₂ : ι₂ → Star Symbol) :
    programme (union Φ₁ Φ₂) = Sum.elim (programme Φ₁) (programme Φ₂) := by
  funext i
  cases i <;> rfl

section Library

variable [DecidableEq Symbol] {ι₁ : Type v₁} {ι₂ : Type v₂}

variable {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol} {A : Colour Symbol → Prop}

theorem finite_counts_iff (hA : OpClosed A) :
    Finite .counts (ex (union Φ₁ Φ₂) A) ↔
      ∃ L : List (_root_.TranscendentalSyntax.Execution (programme (union Φ₁ Φ₂))
        (underlyingSymbols A) .maximal), ∀ κ, κ ∈ L := by
  have m := Execution.matching (Φ := union Φ₁ Φ₂) hA
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L.map m.toFun, fun κ => ?_⟩
    rw [← m.right_inv κ]
    exact List.mem_map_of_mem (hL _)
  · rintro ⟨L, hL⟩
    refine ⟨L.map m.invFun, fun κ => ?_⟩
    rw [← m.left_inv κ]
    exact List.mem_map_of_mem (hL _)

/-- **⊥fin on counts is the library's `Orthogonal.FiniteClasses`.** -/
theorem orthogonal_fin_counts_iff (hA : OpClosed A) :
    Orthogonal .counts .fin A Φ₁ Φ₂ ↔
      _root_.TranscendentalSyntax.Orthogonal.FiniteClasses (programme Φ₁) (programme Φ₂)
        (underlyingSymbols A) .maximal := by
  show Finite .counts (ex (union Φ₁ Φ₂) A) ↔
    _root_.TranscendentalSyntax.Execution.FiniteClasses (Sum.elim (programme Φ₁) (programme Φ₂))
      (underlyingSymbols A) .maximal
  rw [finite_counts_iff hA, ← programme_union,
    _root_.TranscendentalSyntax.Execution.finiteClasses_iff_list]

/-- **⊥fin on entries is the library's `Orthogonal.FiniteResolvents`.** -/
theorem orthogonal_fin_entries_iff (hA : OpClosed A) :
    Orthogonal .entries .fin A Φ₁ Φ₂ ↔
      _root_.TranscendentalSyntax.Orthogonal.FiniteResolvents (programme Φ₁) (programme Φ₂)
        (underlyingSymbols A) .maximal := by
  have m := Execution.matching (Φ := union Φ₁ Φ₂) hA
  show Finite .entries (ex (union Φ₁ Φ₂) A) ↔
    _root_.TranscendentalSyntax.Execution.FiniteResolvents
      (Sum.elim (programme Φ₁) (programme Φ₂)) (underlyingSymbols A) .maximal
  rw [← programme_union]
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L.map (List.map Ray.toItem), fun δ hδ => ?_⟩
    obtain ⟨s, hs, hv⟩ := hL (m.invFun (_root_.TranscendentalSyntax.Execution.mk _ _ _ δ hδ))
    refine ⟨s.map Ray.toItem, List.mem_map_of_mem hs, ?_⟩
    have h₁ := m.variant (m.invFun (_root_.TranscendentalSyntax.Execution.mk _ _ _ δ hδ))
    rw [m.right_inv] at h₁
    exact (_root_.TranscendentalSyntax.Execution.resolvent_mk_variant hδ).symm.trans
      (h₁.symm.trans hv)
  · rintro ⟨L, hL⟩
    refine ⟨L.map (List.map Ray.ofItem), fun κ => ?_⟩
    obtain ⟨c, hc, hv⟩ := hL _
      (_root_.TranscendentalSyntax.Execution.rep_accepted _ _ _ (m.toFun κ))
    refine ⟨c.map Ray.ofItem, List.mem_map_of_mem hc, ?_⟩
    have hc' : (c.map Ray.ofItem).map Ray.toItem = c := by
      simp [List.map_map, Function.comp_def]
    rw [hc']
    exact (m.variant κ).trans hv

/-- **⊥1 on counts is the library's `Orthogonal.OneClass`.** -/
theorem orthogonal_one_counts_iff (hA : OpClosed A) :
    Orthogonal .counts .one A Φ₁ Φ₂ ↔
      _root_.TranscendentalSyntax.Orthogonal.OneClass (programme Φ₁) (programme Φ₂)
        (underlyingSymbols A) .maximal := by
  have m := Execution.matching (Φ := union Φ₁ Φ₂) hA
  show Single .counts (ex (union Φ₁ Φ₂) A) ↔
    _root_.TranscendentalSyntax.Execution.OneClass (Sum.elim (programme Φ₁) (programme Φ₂))
      (underlyingSymbols A) .maximal
  rw [← programme_union, _root_.TranscendentalSyntax.Execution.oneClass_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨m.toFun k⟩, fun κ κ' => ?_⟩
    rw [← m.right_inv κ, ← m.right_inv κ', hk (m.invFun κ), hk (m.invFun κ')]
  · rintro ⟨⟨κ⟩, hall⟩
    refine ⟨m.invFun κ, fun k => ?_⟩
    rw [← m.left_inv k, hall (m.toFun k) κ]

/-- **⊥1 on entries is the library's `Orthogonal.OneResolvent`.** -/
theorem orthogonal_one_entries_iff (hA : OpClosed A) :
    Orthogonal .entries .one A Φ₁ Φ₂ ↔
      _root_.TranscendentalSyntax.Orthogonal.OneResolvent (programme Φ₁) (programme Φ₂)
        (underlyingSymbols A) .maximal := by
  have m := Execution.matching (Φ := union Φ₁ Φ₂) hA
  show Single .entries (ex (union Φ₁ Φ₂) A) ↔
    _root_.TranscendentalSyntax.Execution.OneResolvent (Sum.elim (programme Φ₁) (programme Φ₂))
      (underlyingSymbols A) .maximal
  rw [← programme_union, _root_.TranscendentalSyntax.Execution.oneResolvent_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨m.toFun k⟩, fun κ κ' => ?_⟩
    have h₁ := m.variant (m.invFun κ)
    have h₂ := m.variant (m.invFun κ')
    rw [m.right_inv] at h₁ h₂
    exact h₁.symm.trans ((hk _).trans ((hk _).symm.trans h₂))
  · rintro ⟨⟨κ⟩, hall⟩
    refine ⟨m.invFun κ, fun k => ?_⟩
    have h₁ := m.variant (m.invFun κ)
    rw [m.right_inv] at h₁
    exact (m.variant k).trans ((hall _ κ).trans h₁.symm)

/-- `Ex_A(Φ₁ ⊎ Φ₂) = {s}` on counts is the library's shape on counts at the clause of `s`: exactly
one class, whose resolvent is a variant of it. -/
theorem isSingleton_counts_iff (hA : OpClosed A) (s : Star Symbol) :
    IsSingleton .counts (ex (union Φ₁ Φ₂) A) s ↔
      _root_.TranscendentalSyntax.Execution.OneClassWith (Sum.elim (programme Φ₁) (programme Φ₂))
        (underlyingSymbols A) .maximal (s.map Ray.toItem) := by
  have m := Execution.matching (Φ := union Φ₁ Φ₂) hA
  rw [← programme_union, _root_.TranscendentalSyntax.Execution.oneClassWith_iff,
    _root_.TranscendentalSyntax.Execution.oneClass_iff]
  unfold _root_.TranscendentalSyntax.Execution.OneResolventWith
  constructor
  · rintro ⟨k, hk, hv⟩
    refine ⟨⟨⟨m.toFun k⟩, fun κ κ' => ?_⟩,
      ⟨_root_.TranscendentalSyntax.Execution.rep _ _ _ (m.toFun k),
        _root_.TranscendentalSyntax.Execution.rep_accepted _ _ _ _⟩, fun δ hδ => ?_⟩
    · rw [← m.right_inv κ, ← m.right_inv κ', hk (m.invFun κ), hk (m.invFun κ')]
    · have h₁ := m.variant (m.invFun (_root_.TranscendentalSyntax.Execution.mk _ _ _ δ hδ))
      rw [m.right_inv, hk (m.invFun _)] at h₁
      exact (_root_.TranscendentalSyntax.Execution.resolvent_mk_variant hδ).symm.trans
        (h₁.symm.trans hv)
  · rintro ⟨⟨⟨κ⟩, hall⟩, -, hres⟩
    refine ⟨m.invFun κ, fun k => ?_, ?_⟩
    · rw [← m.left_inv k, hall (m.toFun k) κ]
    · have h₁ := m.variant (m.invFun κ)
      rw [m.right_inv] at h₁
      exact h₁.trans (hres _ (_root_.TranscendentalSyntax.Execution.rep_accepted _ _ _ κ))

/-- `Ex_A(Φ₁ ⊎ Φ₂) = {s}` on entries is the library's shape on sets at the clause of `s`: some
accepted interaction, and the resolvent of each a variant of it. -/
theorem isSingleton_entries_iff (hA : OpClosed A) (s : Star Symbol) :
    IsSingleton .entries (ex (union Φ₁ Φ₂) A) s ↔
      _root_.TranscendentalSyntax.Execution.OneResolventWith
        (Sum.elim (programme Φ₁) (programme Φ₂)) (underlyingSymbols A) .maximal
        (s.map Ray.toItem) := by
  have m := Execution.matching (Φ := union Φ₁ Φ₂) hA
  rw [← programme_union]
  unfold _root_.TranscendentalSyntax.Execution.OneResolventWith
  constructor
  · rintro ⟨⟨k⟩, hall⟩
    refine ⟨⟨_root_.TranscendentalSyntax.Execution.rep _ _ _ (m.toFun k),
      _root_.TranscendentalSyntax.Execution.rep_accepted _ _ _ _⟩, fun δ hδ => ?_⟩
    have h₁ := m.variant (m.invFun (_root_.TranscendentalSyntax.Execution.mk _ _ _ δ hδ))
    rw [m.right_inv] at h₁
    exact (_root_.TranscendentalSyntax.Execution.resolvent_mk_variant hδ).symm.trans
      (h₁.symm.trans (hall _))
  · rintro ⟨⟨δ, hδ⟩, hres⟩
    refine ⟨⟨m.invFun (_root_.TranscendentalSyntax.Execution.mk _ _ _ δ hδ)⟩, fun k => ?_⟩
    exact (m.variant k).trans
      (hres _ (_root_.TranscendentalSyntax.Execution.rep_accepted _ _ _ (m.toFun k)))

/-- **⊥R on counts is the library's `Orthogonal.Roots`.** -/
theorem orthogonal_roots_counts_iff (hA : OpClosed A) :
    Orthogonal .counts .roots A Φ₁ Φ₂ ↔
      _root_.TranscendentalSyntax.Orthogonal.Roots (programme Φ₁) (programme Φ₂)
        (underlyingSymbols A) .maximal := by
  show (∃ L, ListsUncoloured (union Φ₁ Φ₂) L ∧
      IsSingleton .counts (ex (union Φ₁ Φ₂) A) (roots (union Φ₁ Φ₂) L)) ↔
    ∃ L, ListsTerms (Sum.elim (programme Φ₁) (programme Φ₂)) L ∧
      _root_.TranscendentalSyntax.Execution.RootsClass (Sum.elim (programme Φ₁) (programme Φ₂))
        (underlyingSymbols A) .maximal L
  refine exists_congr fun L => and_congr ?_ ?_
  · rw [listsUncoloured_iff, programme_union]
  · rw [isSingleton_counts_iff hA, roots_map, programme_union,
      _root_.TranscendentalSyntax.Execution.rootsClass_iff_oneClassWith]

/-- **⊥R on entries is the library's `Orthogonal.RootsSets`.** -/
theorem orthogonal_roots_entries_iff (hA : OpClosed A) :
    Orthogonal .entries .roots A Φ₁ Φ₂ ↔
      _root_.TranscendentalSyntax.Orthogonal.RootsSets (programme Φ₁) (programme Φ₂)
        (underlyingSymbols A) .maximal := by
  show (∃ L, ListsUncoloured (union Φ₁ Φ₂) L ∧
      IsSingleton .entries (ex (union Φ₁ Φ₂) A) (roots (union Φ₁ Φ₂) L)) ↔
    ∃ L, ListsTerms (Sum.elim (programme Φ₁) (programme Φ₂)) L ∧
      _root_.TranscendentalSyntax.Execution.RootsResolvent
        (Sum.elim (programme Φ₁) (programme Φ₂)) (underlyingSymbols A) .maximal L
  refine exists_congr fun L => and_congr ?_ ?_
  · rw [listsUncoloured_iff, programme_union]
  · rw [isSingleton_entries_iff hA, roots_map, programme_union,
      _root_.TranscendentalSyntax.Execution.rootsResolvent_iff_oneResolventWith]

/-- **⊥R as printed, on counts, is the library's `Orthogonal.PrintedRoots`.** -/
theorem orthogonal_printedRoots_counts_iff (hA : OpClosed A) :
    Orthogonal .counts .printedRoots A Φ₁ Φ₂ ↔
      _root_.TranscendentalSyntax.Orthogonal.PrintedRoots (programme Φ₁) (programme Φ₂)
        (underlyingSymbols A) .maximal := by
  show (∃ L, ListsUncoloured (union Φ₁ Φ₂) L ∧
      IsSingleton .counts (ex (union Φ₁ Φ₂) A) (printedRoots (union Φ₁ Φ₂) L)) ↔
    ∃ L, ListsTerms (Sum.elim (programme Φ₁) (programme Φ₂)) L ∧
      _root_.TranscendentalSyntax.Execution.OneClassWith (Sum.elim (programme Φ₁) (programme Φ₂))
        (underlyingSymbols A) .maximal
        (_root_.TranscendentalSyntax.printedRoots (Sum.elim (programme Φ₁) (programme Φ₂)) L)
  refine exists_congr fun L => and_congr ?_ ?_
  · rw [listsUncoloured_iff, programme_union]
  · rw [isSingleton_counts_iff hA, printedRoots_map, programme_union]

/-- **⊥R as printed, on entries, is the library's `Orthogonal.PrintedRootsSets`.** -/
theorem orthogonal_printedRoots_entries_iff (hA : OpClosed A) :
    Orthogonal .entries .printedRoots A Φ₁ Φ₂ ↔
      _root_.TranscendentalSyntax.Orthogonal.PrintedRootsSets (programme Φ₁) (programme Φ₂)
        (underlyingSymbols A) .maximal := by
  show (∃ L, ListsUncoloured (union Φ₁ Φ₂) L ∧
      IsSingleton .entries (ex (union Φ₁ Φ₂) A) (printedRoots (union Φ₁ Φ₂) L)) ↔
    ∃ L, ListsTerms (Sum.elim (programme Φ₁) (programme Φ₂)) L ∧
      _root_.TranscendentalSyntax.Execution.OneResolventWith
        (Sum.elim (programme Φ₁) (programme Φ₂)) (underlyingSymbols A) .maximal
        (_root_.TranscendentalSyntax.printedRoots (Sum.elim (programme Φ₁) (programme Φ₂)) L)
  refine exists_congr fun L => and_congr ?_ ?_
  · rw [listsUncoloured_iff, programme_union]
  · rw [isSingleton_entries_iff hA, printedRoots_map, programme_union]

end Library

/-! ## The two readings of ⊥R agree on ground terms -/

section Agreement

variable [DecidableEq Symbol] {ι₁ : Type v₁} {ι₂ : Type v₂}

omit [DecidableEq Symbol] in
/-- A union of constellations with ground terms has ground terms. -/
theorem groundTerms_union {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol}
    (h₁ : GroundTerms (programme Φ₁)) (h₂ : GroundTerms (programme Φ₂)) :
    GroundTerms (programme (union Φ₁ Φ₂)) := by
  rw [programme_union]
  exact h₁.sum_elim h₂

/-- **The two readings of ⊥R agree when the terms are ground.** When the translated programmes of
both constellations have ground terms, ⊥R with the roots as printed is ⊥R with the roots renamed
apart, in each reading and for every selection. -/
theorem orthogonal_printedRoots_iff_roots {r : Reading} {A : Colour Symbol → Prop}
    {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol} (h₁ : GroundTerms (programme Φ₁))
    (h₂ : GroundTerms (programme Φ₂)) :
    Orthogonal r .printedRoots A Φ₁ Φ₂ ↔ Orthogonal r .roots A Φ₁ Φ₂ := by
  have h := groundTerms_union h₁ h₂
  show (∃ L, ListsUncoloured (union Φ₁ Φ₂) L ∧
      IsSingleton r (ex (union Φ₁ Φ₂) A) (printedRoots (union Φ₁ Φ₂) L)) ↔
    ∃ L, ListsUncoloured (union Φ₁ Φ₂) L ∧
      IsSingleton r (ex (union Φ₁ Φ₂) A) (roots (union Φ₁ Φ₂) L)
  simp only [printedRoots_eq_roots h]

/-- **An execution keeps ground terms.** Each term of the actualisation of a diagram is a term of a
star, renamed and substituted, so the stars of `Ex_A(Φ)` have ground terms when those of `Φ` have.
-/
theorem groundTerms_ex {ι : Type v} {Φ : ι → Star Symbol} (h : GroundTerms (programme Φ))
    (A : Colour Symbol → Prop) : GroundTerms (programme (ex Φ A)) := by
  intro κ
  show (Clause.terms ((Diagram.actualisationWith _ _).map Ray.toItem)).Ground
  rw [Diagram.actualisationWith_map]
  exact groundTerms_resolventWith h _ _

end Agreement

end ES2022

end TranscendentalSyntax
