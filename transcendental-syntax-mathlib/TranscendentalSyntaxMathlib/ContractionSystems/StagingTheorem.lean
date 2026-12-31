import TranscendentalSyntaxMathlib.ContractionSystems.ComparingSelections
import TranscendentalSyntaxMathlib.ContractionSystems.Multiplicities

/-!
# The staging theorem in contraction systems

Paper I (Structure) at main 63647c06, Section 4.4: the general form of Theorem 4.24 (*The staging
theorem*, `thm:staging`, STR-066), its map `Θ` and part (i), with the paper's proof, for every
contraction system that satisfies (C1)–(C4), sets of symbols `A` and `B`, sets of types `R₁`, `R₂`
and `L`, and every groupoid `X` over `R_k^L`.

* `stagedRequired`: the requirement `Q'' := (R₁ ∩ 𝕋_A) ∪ (R₂ ∩ 𝕋_B)`. `CoveringOn`: `L` is
  covering on a set of symbols `H` relative to `R`, the definition before the theorem.
  `StagingConditionA`: condition (a).
* `symbolSelection_mul_marks_of_compl`: `σ := (A, R₁) · (B, R₂)` gives a pair on the symbol `f`
  the marks `[f ∈ A] + [no end in R₁ ∩ 𝕋_A] [f ∈ B]`; `support_symbolSelection_mul`:
  `|σ| = (A ∪ B, Q'')`.
* `simpleOn_symbolSelection_mul_iff`: `σ` is simple on `L` exactly when (b) holds;
  `agreeOn_stagedRequired_iff`: `(A ∪ B, Q'')` and `(A ∪ B, R₂)` agree on `L` exactly when (a)
  holds.
* `stagingTheta`: **`Θ = U_σ ∘ Expand`**, read into `Int_{(A ∪ B, Q'')}(X)` through
  `|σ| = (A ∪ B, Q'')`, a map over `R_k` that keeps weights and degrees (`stagingTheta_keeps`), and
  an equivalence when `σ` gives every link of every object of `Int_{|σ|}(X)` at most one mark
  (`stagingTheta_isEquivalence`).
* `stagingMap`: `Θ` read into `Int_{(A ∪ B, R₂)}(X)` under (a), through Proposition 4.20(1), with
  `stagingMap_keeps`.
* `staging_of_conditionA_of_coveringOn`: **Theorem 4.24(i)**: under (a) and (b),
  `Int_{(A ∪ B, Q'')}(X) = Int_{(A ∪ B, R₂)}(X)`, every mark of an expansion is `1`
  (`expand_c_eq_one`), and `Θ` is an equivalence onto `Int_{(A ∪ B, R₂)}(X)`
  (`stagingMap_isEquivalence`); `stagingMapEquivalence` is that equivalence with collapse
  (`collapseObj`, `collapseIso`) in its functor back (`stagingMapEquivalence_inverse_obj`,
  `functorOfPreimages_expand_eq_collapseFunctor`).
* Each conclusion of (i) needs one condition only: `staging_of_conditionA`, the identification
  under (a) alone (`intAgree`); and `staging_of_coveringOn`, under (b) alone, every mark of an
  expansion is `1`, and `Θ` is an equivalence onto `Int_{(A ∪ B, Q'')}(X)` (`expand_c_eq_one`,
  `stagingTheta_isEquivalence_of_coveringOn`).
* `marksAtMostOne_of_stagingTheta_isEquivalence`: when `Θ` is an equivalence at `X`, `σ` gives
  every link of every object of `Int_{|σ|}(X)` at most one mark;
  `stagingTheta_isEquivalence_of_genericOver`: `Θ` is an equivalence at every groupoid over
  `R_k^L` if it is one at the generic `R_k^L`, as for `U_σ` in Proposition 4.20(3);
  `stagingTheta_isEquivalence_genericOver_iff`: exactly when, for the groupoids over `R_k^L` in
  the universes of `R_k^L`.

Readings of the paper's text, besides those of `ComparingSelections.lean` in this folder:
* The selection `(A, R)` of a set of symbols `A` and a set of types `R` is
  `symbolSelection R A` of `Multiplicities.lean`, with the marks `[f ∈ A]` on the pairs of
  complementary types on the symbol `f` and the requirement `R ∩ 𝕋_A`; Lean's `σ · σ'` is `σ * σ'`.
* `Θ` is `U_σ ∘ Expand` followed by the identification `|σ| = (A ∪ B, Q'')`, an equation of
  selections, read through `intRelabel`. "`Θ` is an equivalence onto `Int_{(A ∪ B, R₂)}(X)`" is
  read as: `Θ` followed by the map `intAgree` of Proposition 4.20(1) from `Int_{(A ∪ B, Q'')}(X)`
  to `Int_{(A ∪ B, R₂)}(X)` is an equivalence over `R_k`.
* "Every mark of an expansion is `1`" is read for the expansions `Expand(Γ)` of the objects `Γ` of
  `Int_{(B, R₂)}(Int_{(A, R₁)}(X))`, at the links of `Expand(Γ)`.

(ii) is in `SeparatingGroupoids.lean`, except for its remark "as in stellar resolution", which
rests on Lemma "Stellar resolution is a contraction system" and stays by hand. By hand remain also
the programme form of the theorem beyond programmes whose clauses carry no groups, which reads
programmes as contraction systems through Lemma "The stellar reading" and Corollary "Sums"; and,
for programmes whose clauses carry no groups, the equivalence over `Rc` on isomorphisms (Lean
compares the residuals of objects), the composites isomorphic to the identities by renamings of
instances alone, and the consequences `(X_A)_B ≃ X_{A ∪ B}` and `X_∅ ≃ X`.

The proof is the paper's: `σ` requires `Q''` and has the support `(A ∪ B, Q'')`, so `Θ` is a map
over `R_k` that keeps weights and degrees, by Theorem 4.18 and Proposition 4.20(2); by (a),
`(A ∪ B, Q'')` and `(A ∪ B, R₂)` agree on `L`, and by (b), `σ` is simple on `L`, so that by
Proposition 4.20(1) and (3), `Int_{(A ∪ B, Q'')}(X) = Int_{(A ∪ B, R₂)}(X)` and `U_σ` is an
isomorphism, and `Θ` is an equivalence by Theorem 4.18.

The package declarations used are `Selection` with its fields `marks` and `required`, the product
of selections, `IsFree` and `Selection.freeMarks`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `GroupoidOver.Bundled` with its field
`Obj`, `MapOver.comp`, `MapOver.Keeps`, `MapOver.Keeps.comp`, `functorOfPreimages` and
`equivalenceOfPreimages`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `ContractionSystem` with its fields
`Compl`, `sym`, `isSome_sym` and `sym_eq`, `TypesKept`, `Natural`, `Local`, `Staged`,
`ContractionSystem.GroupoidOver` and `ContractionSystem.MapOver`
(`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`); `Marked` with its fields
`N`, `c` and `one_le` (`TranscendentalSyntaxMathlib/ContractionSystems/MarkedMatchings.lean`);
`Family.Pos` and `int` (`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`); `expand`,
`expand_keeps`, `expand_isEquivalence`, `expand_full`, `expand_faithful`, `collapseObj`,
`collapseIso` and `collapseFunctor`
(`TranscendentalSyntaxMathlib/ContractionSystems/TwoStages.lean`); `typesOn`,
`typesOn_union`, `pairSym`, `pairSym_mk_of_compl`, `sym_of_mem_of_pairSym`, `symbolSelection`,
`intRelabel`, `intRelabel_keeps`, `intRelabel_isEquivalence` and `Execution.relabel`
(`TranscendentalSyntaxMathlib/ContractionSystems/Multiplicities.lean`); and `Selection.support`,
`AgreeOn`, `AgreeOn.symm`, `SimpleOn`, `simpleOn_iff`, `OverTypes`, `intAgree`, `intAgree_pos`,
`intAgree_keeps`, `intAgree_bijective`, `intAgree_isEquivalence`, `intAgree_full`,
`intAgree_faithful`, `Execution.agree`, `forgetMarks`, `forgetMarks_keeps`,
`forgetMarks_isEquivalence`, `forgetMarks_faithful`, `Execution.unmark`,
`Execution.forgetMarks_unmark`, `MarksAtMostOne`, `Execution.c_le_one_of_marksAtMostOne`,
`marksAtMostOne_of_full`, `marksAtMostOne_of_simpleOn`, `genericOver`, `overTypes_genericOver`
and `marksAtMostOne_of_genericOver`
(`TranscendentalSyntaxMathlib/ContractionSystems/ComparingSelections.lean`).
No core declaration is used.
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  (K : ContractionSystem Sym Ty Conf)

/-! ## The two stages as one selection -/

/-- The requirement `Q'' := (R₁ ∩ 𝕋_A) ∪ (R₂ ∩ 𝕋_B)` of the stages `(A, R₁)` and then `(B, R₂)`
(Paper I, Theorem 4.24). -/
def stagedRequired (R₁ R₂ : Set Ty) (A B : Set Sym) : Set Ty :=
  (R₁ ∩ K.typesOn A) ∪ (R₂ ∩ K.typesOn B)

/-- `L` is **covering** on a set of symbols `H` relative to `R` (Paper I, before Theorem 4.24):
every two complementary types in `L` whose symbol lies in `H`, possibly one type complementary to
itself, include one in `R`. -/
def CoveringOn (L : Set Ty) (H : Set Sym) (R : Set Ty) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, K.Compl a b → a ∈ K.typesOn H → a ∈ R ∨ b ∈ R

/-- **Condition (b) at one pair of types** `a` and `b` (Paper I, before Theorem 4.24): if `a` and
`b` lie in `L` and are complementary, and `a` lies on `H`, one of them lies in `R`. -/
def CoveringAt (L : Set Ty) (H : Set Sym) (R : Set Ty) (a b : Ty) : Prop :=
  a ∈ L → b ∈ L → K.Compl a b → a ∈ K.typesOn H → a ∈ R ∨ b ∈ R

/-- `L` is covering on `H` relative to `R` exactly when it is covering at every pair of types. -/
theorem coveringOn_iff_forall_coveringAt {L : Set Ty} {H : Set Sym} {R : Set Ty} :
    K.CoveringOn L H R ↔ ∀ a b, K.CoveringAt L H R a b :=
  ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩

/-- **Condition (a)** of Theorem 4.24(i): `R₁ ∩ 𝕋_A ∩ L ⊆ R₂` and `R₂ ∩ 𝕋_{A \ B} ∩ L ⊆ R₁`; on
`A \ B` the first stage requires the same types of `L` as the direct execution, and on `A ∩ B`
only types that the direct execution requires. -/
def StagingConditionA (L R₁ R₂ : Set Ty) (A B : Set Sym) : Prop :=
  R₁ ∩ K.typesOn A ∩ L ⊆ R₂ ∧ R₂ ∩ K.typesOn (A \ B) ∩ L ⊆ R₁

/-- `𝕋_A ⊆ 𝕋_{A'}` when `A ⊆ A'`. -/
theorem typesOn_mono {A A' : Set Sym} (h : A ⊆ A') : K.typesOn A ⊆ K.typesOn A' :=
  fun _ ⟨f, hf, e⟩ => ⟨f, h hf, e⟩

/-- A type has at most one symbol: a type on `A \ B` is not on `B`. -/
theorem notMem_typesOn_of_mem_typesOn_diff {A B : Set Sym} {a : Ty}
    (ha : a ∈ K.typesOn (A \ B)) : a ∉ K.typesOn B := fun ⟨g, hg, eg⟩ => by
  obtain ⟨f, hf, ef⟩ := ha
  rw [ef] at eg
  exact hf.2 (Option.some_injective _ eg ▸ hg)

/-- The marks of `(A, R₁) · (B, R₂)` on two complementary types with the symbol `f`:
`[f ∈ A] + [no end in R₁ ∩ 𝕋_A] [f ∈ B]` (Paper I, Definition 4.7 and the proof of
Theorem 4.24). -/
theorem symbolSelection_mul_marks_of_compl (R₁ R₂ : Set Ty) (A B : Set Sym) {a b : Ty} {f : Sym}
    (hab : K.Compl a b) (hf : K.sym a = some f) [Decidable (f ∈ A)] [Decidable (f ∈ B)]
    [Decidable (IsFree (R₁ ∩ K.typesOn A) s(a, b))] :
    (K.symbolSelection R₁ A * K.symbolSelection R₂ B).marks s(a, b) =
      (if f ∈ A then 1 else 0) +
        if IsFree (R₁ ∩ K.typesOn A) s(a, b) then (if f ∈ B then 1 else 0) else 0 := by
  classical
  show (K.symbolSelection R₁ A).marks s(a, b) +
      Selection.freeMarks (K.symbolSelection R₁ A).required (K.symbolSelection R₂ B).marks
        s(a, b) = _
  simp only [symbolSelection, Selection.freeMarks, pairSym_mk_of_compl K hab, hf, Option.elim]
  congr 1 <;> split_ifs <;> rfl

/-- **The support of the two stages** (Paper I, proof of Theorem 4.24):
`|(A, R₁) · (B, R₂)| = (A ∪ B, Q'')`. The composite gives a pair on `f` the marks
`[f ∈ A] + [no end in R₁ ∩ 𝕋_A] [f ∈ B]`: one if `f ∈ A ∪ B`, but two if `f ∈ A ∩ B` and the
pair has no end in `R₁`, and none otherwise; it requires `Q''`. -/
theorem support_symbolSelection_mul (R₁ R₂ : Set Ty) (A B : Set Sym) :
    (K.symbolSelection R₁ A * K.symbolSelection R₂ B).support =
      K.symbolSelection (K.stagedRequired R₁ R₂ A B) (A ∪ B) := by
  classical
  refine Selection.ext (funext fun e => ?_) ?_
  · show min ((K.symbolSelection R₁ A).marks e +
        Selection.freeMarks (K.symbolSelection R₁ A).required (K.symbolSelection R₂ B).marks e)
          1 = (K.symbolSelection (K.stagedRequired R₁ R₂ A B) (A ∪ B)).marks e
    simp only [symbolSelection, Selection.freeMarks]
    cases hp : K.pairSym e with
    | none => by_cases hfr : IsFree (R₁ ∩ K.typesOn A) e <;> simp [hfr]
    | some f =>
      simp only [Option.elim, Set.mem_union]
      by_cases hA : f ∈ A
      · simp [hA]
      · have hfree : IsFree (R₁ ∩ K.typesOn A) e := fun c hc hc' => by
          obtain ⟨g, hg, hcg⟩ := hc'.2
          rw [K.sym_of_mem_of_pairSym hp hc] at hcg
          exact hA (Option.some_injective _ hcg ▸ hg)
        by_cases hB : f ∈ B <;> simp [hA, hB, hfree]
  · show (K.symbolSelection R₁ A).required ∪ (K.symbolSelection R₂ B).required =
      K.stagedRequired R₁ R₂ A B ∩ K.typesOn (A ∪ B)
    ext a
    simp only [symbolSelection, stagedRequired, typesOn_union, Set.mem_union,
      Set.mem_inter_iff]
    tauto

/-- **Condition (b)** says exactly that `(A, R₁) · (B, R₂)` is simple on `L`: it gives no two
complementary types of `L` two marks (Paper I, proof of Theorem 4.24). -/
theorem simpleOn_symbolSelection_mul_iff {L R₁ R₂ : Set Ty} {A B : Set Sym} :
    K.SimpleOn L (K.symbolSelection R₁ A * K.symbolSelection R₂ B) ↔
      K.CoveringOn L (A ∩ B) R₁ := by
  classical
  rw [simpleOn_iff]
  constructor
  · intro h a ha b hb hab haH
    by_contra hn
    rw [not_or] at hn
    obtain ⟨f, ⟨hfA, hfB⟩, hf⟩ := haH
    have hfree : IsFree (R₁ ∩ K.typesOn A) s(a, b) := by
      intro c hc hc'
      rcases Sym2.mem_iff.1 hc with rfl | rfl
      · exact hn.1 hc'.1
      · exact hn.2 hc'.1
    have := h a ha b hb hab
    rw [symbolSelection_mul_marks_of_compl K R₁ R₂ A B hab hf, ite_eq_left hfA, ite_eq_left hfree,
      ite_eq_left hfB] at this
    omega
  · intro h a ha b hb hab
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (K.isSome_sym hab)
    rw [symbolSelection_mul_marks_of_compl K R₁ R₂ A B hab hf]
    by_cases hfA : f ∈ A
    · by_cases hfB : f ∈ B
      · have hnf : ¬ IsFree (R₁ ∩ K.typesOn A) s(a, b) := by
          intro hfree
          rcases h a ha b hb hab ⟨f, ⟨hfA, hfB⟩, hf⟩ with h' | h'
          · exact hfree a (Sym2.mem_mk_left a b) ⟨h', f, hfA, hf⟩
          · exact hfree b (Sym2.mem_mk_right a b) ⟨h', f, hfA, (K.sym_eq hab).symm.trans hf⟩
        rw [ite_eq_left hfA, ite_eq_right hnf]
      · rw [ite_eq_left hfA, ite_eq_right hfB]
        split_ifs <;> omega
    · rw [ite_eq_right hfA]
      split_ifs <;> omega

/-- **Condition (a)** says exactly that `(A ∪ B, Q'')` and `(A ∪ B, R₂)` agree on `L`: they give
the same marks, and require the same types of `L` (Paper I, proof of Theorem 4.24). -/
theorem agreeOn_stagedRequired_iff {L R₁ R₂ : Set Ty} {A B : Set Sym} :
    K.AgreeOn L (K.symbolSelection (K.stagedRequired R₁ R₂ A B) (A ∪ B))
        (K.symbolSelection R₂ (A ∪ B)) ↔ K.StagingConditionA L R₁ R₂ A B := by
  classical
  have hA : K.typesOn A ⊆ K.typesOn (A ∪ B) := K.typesOn_mono Set.subset_union_left
  have hAB : K.typesOn (A \ B) ⊆ K.typesOn A := K.typesOn_mono Set.sdiff_subset
  constructor
  · intro h
    refine ⟨fun a ⟨⟨ha1, haA⟩, haL⟩ => ?_, fun a ⟨⟨ha2, haAB⟩, haL⟩ => ?_⟩
    · exact ((h.1 a haL).1 ⟨Or.inl ⟨ha1, haA⟩, hA haA⟩).1
    · rcases ((h.1 a haL).2 ⟨ha2, hA (hAB haAB)⟩).1 with h' | h'
      · exact h'.1
      · exact absurd h'.2 (K.notMem_typesOn_of_mem_typesOn_diff haAB)
  · rintro ⟨ha, hb⟩
    refine ⟨fun a haL => ⟨fun ⟨h', hu⟩ => ⟨?_, hu⟩, fun ⟨h', hu⟩ => ⟨?_, hu⟩⟩,
      fun _ _ _ _ _ => rfl⟩
    · rcases h' with h' | h'
      · exact ha ⟨h', haL⟩
      · exact h'.1
    · by_cases haB : a ∈ K.typesOn B
      · exact Or.inr ⟨h', haB⟩
      · have haA : a ∈ K.typesOn A := by
          rcases (K.typesOn_union A B ▸ hu : a ∈ K.typesOn A ∪ K.typesOn B) with h'' | h''
          · exact h''
          · exact absurd h'' haB
        have haAB : a ∈ K.typesOn (A \ B) := by
          obtain ⟨f, hf, ef⟩ := haA
          exact ⟨f, ⟨hf, fun hfB => haB ⟨f, hfB, ef⟩⟩, ef⟩
        exact Or.inl ⟨hb ⟨⟨h', haAB⟩, haL⟩, haA⟩

/-! ## The map `Θ` and Theorem 4.24(i) -/

section Theta

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **`Θ`** (Paper I, Theorem 4.24, the general form): forgetting the marks of expansion,
`Θ = U_σ ∘ Expand : Int_{(B, R₂)}(Int_{(A, R₁)}(X)) → Int_{(A ∪ B, Q'')}(X)`, for
`σ = (A, R₁) · (B, R₂)`, read through `|σ| = (A ∪ B, Q'')`. -/
noncomputable def stagingTheta (R₁ R₂ : Set Ty) (A B : Set Sym)
    (X : GroupoidOver.{u, v, w, w', x, x'} K) :
    MapOver (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X))
      (int h2 (K.symbolSelection (K.stagedRequired R₁ R₂ A B) (A ∪ B)) X) :=
  ((expand h1 h2 h3 h4).comp (forgetMarks h2)).comp
    (intRelabel h2 (K.support_symbolSelection_mul R₁ R₂ A B))

/-- **Theorem 4.24**, the general form: `Θ` is a map over `R_k` that keeps weights and
degrees. -/
theorem stagingTheta_keeps (R₁ R₂ : Set Ty) (A B : Set Sym)
    (X : GroupoidOver.{u, v, w, w', x, x'} K) :
    (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B X).Keeps :=
  ((expand_keeps h1 h2 h3 h4).comp (forgetMarks_keeps h2)).comp (intRelabel_keeps h2 _)

variable {L R₁ R₂ : Set Ty} {A B : Set Sym} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- **Theorem 4.24(i)**: under (b), every mark of an expansion is `1`. -/
theorem expand_c_eq_one (hX : OverTypes L X) (hb : K.CoveringOn L (A ∩ B) R₁)
    (Γ : (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)).Obj)
    {t : Sym2 ((expand h1 h2 h3 h4).functor.obj Γ).toMarked.y.Pos}
    (ht : t ∈ ((expand h1 h2 h3 h4).functor.obj Γ).toMarked.N) :
    ((expand h1 h2 h3 h4).functor.obj Γ).toMarked.c t = 1 := by
  have hm : MarksAtMostOne (K.symbolSelection R₁ A * K.symbolSelection R₂ B) X :=
    marksAtMostOne_of_simpleOn hX (K.simpleOn_symbolSelection_mul_iff.2 hb)
  have h₁ := ((expand h1 h2 h3 h4).functor.obj Γ).toMarked.one_le t ht
  have h₂ := ((expand h1 h2 h3 h4).functor.obj Γ).c_le_one_of_marksAtMostOne hm t
  omega

/-- **Theorem 4.24(i)**, the core of the proof: when `σ = (A, R₁) · (B, R₂)` gives at most one
mark to every link of every object of `Int_{|σ|}(X)`, `Θ` is an equivalence over `R_k`, since
forgetting marks is then one (Proposition 4.20(3)), and so is expansion (Theorem 4.18). -/
theorem stagingTheta_isEquivalence
    (hm : MarksAtMostOne (K.symbolSelection R₁ A * K.symbolSelection R₂ B) X) :
    (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B X).functor.IsEquivalence := by
  have := forgetMarks_isEquivalence h2 hm
  have := expand_isEquivalence h1 h2 h3 h4 (σ := K.symbolSelection R₁ A)
    (σ' := K.symbolSelection R₂ B) (X := X)
  have : ((expand h1 h2 h3 h4 (σ := K.symbolSelection R₁ A) (σ' := K.symbolSelection R₂ B)
      (X := X)).comp (forgetMarks h2)).functor.IsEquivalence :=
    inferInstanceAs (Functor.IsEquivalence (_ ⋙ _))
  have := intRelabel_isEquivalence h2 (K.support_symbolSelection_mul R₁ R₂ A B) (X := X)
  exact inferInstanceAs (Functor.IsEquivalence (_ ⋙ _))

/-- **Theorem 4.24(i)** under (b) alone: `Θ` is an equivalence over `R_k` onto
`Int_{(A ∪ B, Q'')}(X)` for `X` over `R_k^L`; (a) serves only to read this target as
`Int_{(A ∪ B, R₂)}(X)`. By (b), `(A, R₁) · (B, R₂)` is simple on `L`, so that forgetting marks is
an isomorphism (Proposition 4.20(3)). -/
theorem stagingTheta_isEquivalence_of_coveringOn (hX : OverTypes L X)
    (hb : K.CoveringOn L (A ∩ B) R₁) :
    (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B X).functor.IsEquivalence := by
  have hm : MarksAtMostOne (K.symbolSelection R₁ A * K.symbolSelection R₂ B) X :=
    marksAtMostOne_of_simpleOn hX (K.simpleOn_symbolSelection_mul_iff.2 hb)
  exact K.stagingTheta_isEquivalence h1 h2 h3 h4 hm

/-- When `Θ` is an equivalence at `X`, `σ = (A, R₁) · (B, R₂)` gives at most one mark to every
link of every object of `Int_{|σ|}(X)`: expansion and the identification `|σ| = (A ∪ B, Q'')` are
equivalences, so forgetting marks is one, and Proposition 4.20(3) applies. -/
theorem marksAtMostOne_of_stagingTheta_isEquivalence
    (h : (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B X).functor.IsEquivalence) :
    MarksAtMostOne (K.symbolSelection R₁ A * K.symbolSelection R₂ B) X := by
  have := expand_isEquivalence h1 h2 h3 h4 (σ := K.symbolSelection R₁ A)
    (σ' := K.symbolSelection R₂ B) (X := X)
  have := intRelabel_isEquivalence h2 (K.support_symbolSelection_mul R₁ R₂ A B) (X := X)
  have h₀ : (((expand h1 h2 h3 h4 (σ := K.symbolSelection R₁ A) (σ' := K.symbolSelection R₂ B)
      (X := X)).functor ⋙
      (forgetMarks h2 (σ := K.symbolSelection R₁ A * K.symbolSelection R₂ B) (X := X)).functor) ⋙
      (intRelabel h2 (K.support_symbolSelection_mul R₁ R₂ A B) (X := X)).functor).IsEquivalence :=
    h
  have h₁ : ((expand h1 h2 h3 h4 (σ := K.symbolSelection R₁ A) (σ' := K.symbolSelection R₂ B)
      (X := X)).functor ⋙
      (forgetMarks h2 (σ := K.symbolSelection R₁ A * K.symbolSelection R₂ B)
        (X := X)).functor).IsEquivalence :=
    Functor.isEquivalence_of_comp_right _
      (intRelabel h2 (K.support_symbolSelection_mul R₁ R₂ A B) (X := X)).functor
  have hF : (forgetMarks h2 (σ := K.symbolSelection R₁ A * K.symbolSelection R₂ B)
      (X := X)).functor.IsEquivalence :=
    Functor.isEquivalence_of_comp_left (expand h1 h2 h3 h4 (σ := K.symbolSelection R₁ A)
      (σ' := K.symbolSelection R₂ B) (X := X)).functor _
  exact marksAtMostOne_of_full h2 hF.full

/-- `Θ` is an equivalence at every groupoid over `R_k^L` if it is one at the generic groupoid
`R_k^L`. Expansion and the identification `|σ| = (A ∪ B, Q'')` are equivalences, so `Θ` is one
exactly when forgetting marks is, and Proposition 4.20(3) carries this from `R_k^L` to `X`. -/
theorem stagingTheta_isEquivalence_of_genericOver (hX : OverTypes L X)
    (h : (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B (genericOver K L)).functor.IsEquivalence) :
    (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B X).functor.IsEquivalence :=
  K.stagingTheta_isEquivalence h1 h2 h3 h4
    (marksAtMostOne_of_genericOver h2 hX
      (K.marksAtMostOne_of_stagingTheta_isEquivalence h1 h2 h3 h4 h))

/-- `Θ` is an equivalence at the generic groupoid `R_k^L` exactly when it is one at every groupoid
over `R_k^L` in the universes of `R_k^L`, of which `R_k^L` is one
(`stagingTheta_isEquivalence_of_genericOver`). -/
theorem stagingTheta_isEquivalence_genericOver_iff :
    (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B (genericOver K L)).functor.IsEquivalence ↔
      ∀ X : GroupoidOver.{u, v, w, w', max (u + 1) v, u} K, OverTypes L X →
        (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B X).functor.IsEquivalence :=
  ⟨fun h _ hX => K.stagingTheta_isEquivalence_of_genericOver h1 h2 h3 h4 hX h,
    fun h => h _ (overTypes_genericOver L)⟩

/-- **Theorem 4.24(i)**, the map: `Θ`, read into `Int_{(A ∪ B, R₂)}(X)`, which under (a) is
`Int_{(A ∪ B, Q'')}(X)` for `X` over `R_k^L` (Proposition 4.20(1)). -/
noncomputable def stagingMap (hX : OverTypes L X) (ha : K.StagingConditionA L R₁ R₂ A B) :
    MapOver (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X))
      (int h2 (K.symbolSelection R₂ (A ∪ B)) X) :=
  (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B X).comp
    (intAgree h2 hX (K.agreeOn_stagedRequired_iff.2 ha))

/-- The map of Theorem 4.24(i) keeps weights and degrees. -/
theorem stagingMap_keeps (hX : OverTypes L X) (ha : K.StagingConditionA L R₁ R₂ A B) :
    (K.stagingMap h1 h2 h3 h4 hX ha).Keeps :=
  (K.stagingTheta_keeps h1 h2 h3 h4 R₁ R₂ A B X).comp (intAgree_keeps h2 hX _)

/-- **Theorem 4.24(i)**: under (a) and (b), `Θ` is an equivalence over `R_k` onto
`Int_{(A ∪ B, R₂)}(X)`, for every contraction system with (C1)–(C4) and every groupoid `X` over
`R_k^L`. By (b), `(A, R₁) · (B, R₂)` is simple on `L`, so forgetting marks is an isomorphism
(Proposition 4.20(3)); by (a), `(A ∪ B, Q'')` and `(A ∪ B, R₂)` agree on `L` (Proposition
4.20(1)); and expansion is an equivalence (Theorem 4.18). -/
theorem stagingMap_isEquivalence (hX : OverTypes L X) (ha : K.StagingConditionA L R₁ R₂ A B)
    (hb : K.CoveringOn L (A ∩ B) R₁) :
    (K.stagingMap h1 h2 h3 h4 hX ha).functor.IsEquivalence := by
  have := K.stagingTheta_isEquivalence_of_coveringOn h1 h2 h3 h4 (R₂ := R₂) hX hb
  have := intAgree_isEquivalence h2 hX (K.agreeOn_stagedRequired_iff.2 ha)
  exact inferInstanceAs (Functor.IsEquivalence (_ ⋙ _))

/-- **Theorem 4.24(i)**, its identification, under (a) alone: `Int_{(A ∪ B, Q'')}(X) =
Int_{(A ∪ B, R₂)}(X)`, read as a map over `R_k` with the identity bijections on residuals that is
bijective on objects, an equivalence, and keeps weights and degrees (Proposition 4.20(1)). -/
theorem staging_of_conditionA (hX : OverTypes L X) (ha : K.StagingConditionA L R₁ R₂ A B) :
    (∀ e r, (intAgree h2 hX (K.agreeOn_stagedRequired_iff.2 ha)).pos e r = r) ∧
      Function.Bijective (intAgree h2 hX (K.agreeOn_stagedRequired_iff.2 ha)).functor.obj ∧
      (intAgree h2 hX (K.agreeOn_stagedRequired_iff.2 ha)).functor.IsEquivalence ∧
      (intAgree h2 hX (K.agreeOn_stagedRequired_iff.2 ha)).Keeps :=
  ⟨intAgree_pos h2 hX _, intAgree_bijective h2 hX _, intAgree_isEquivalence h2 hX _,
    intAgree_keeps h2 hX _⟩

/-- **Theorem 4.24(i)**, its conclusions under (b) alone: every mark of an expansion is `1`, and
`Θ` is an equivalence over `R_k` onto `Int_{(A ∪ B, Q'')}(X)` that keeps weights and degrees. -/
theorem staging_of_coveringOn (hX : OverTypes L X) (hb : K.CoveringOn L (A ∩ B) R₁) :
    (∀ (Γ : (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)).Obj)
      (t : Sym2 ((expand h1 h2 h3 h4).functor.obj Γ).toMarked.y.Pos),
      t ∈ ((expand h1 h2 h3 h4).functor.obj Γ).toMarked.N →
        ((expand h1 h2 h3 h4).functor.obj Γ).toMarked.c t = 1) ∧
    (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B X).functor.IsEquivalence ∧
    (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B X).Keeps :=
  ⟨fun Γ _ ht => K.expand_c_eq_one h1 h2 h3 h4 hX hb Γ ht,
    K.stagingTheta_isEquivalence_of_coveringOn h1 h2 h3 h4 hX hb,
    K.stagingTheta_keeps h1 h2 h3 h4 R₁ R₂ A B X⟩

/-- **Theorem 4.24(i)** (Paper I, `thm:staging`, STR-066), the general form: for a contraction
system with (C1)–(C4), sets of symbols `A` and `B`, sets of types `R₁`, `R₂` and `L`, and `X` over
`R_k^L`, under (a) and (b): `Int_{(A ∪ B, Q'')}(X) = Int_{(A ∪ B, R₂)}(X)`, read as a map over
`R_k` with the identity bijections on residuals that is bijective on objects, an equivalence, and
keeps weights and degrees; every mark of an expansion is `1`; and `Θ` is an equivalence over `R_k`
onto `Int_{(A ∪ B, R₂)}(X)` that keeps weights and degrees. The identification needs (a) alone
(`staging_of_conditionA`), and the marks need (b) alone (`staging_of_coveringOn`). -/
theorem staging_of_conditionA_of_coveringOn (hX : OverTypes L X)
    (ha : K.StagingConditionA L R₁ R₂ A B) (hb : K.CoveringOn L (A ∩ B) R₁) :
    ((∀ e r, (intAgree h2 hX (K.agreeOn_stagedRequired_iff.2 ha)).pos e r = r) ∧
      Function.Bijective (intAgree h2 hX (K.agreeOn_stagedRequired_iff.2 ha)).functor.obj ∧
      (intAgree h2 hX (K.agreeOn_stagedRequired_iff.2 ha)).functor.IsEquivalence ∧
      (intAgree h2 hX (K.agreeOn_stagedRequired_iff.2 ha)).Keeps) ∧
    (∀ (Γ : (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)).Obj)
      (t : Sym2 ((expand h1 h2 h3 h4).functor.obj Γ).toMarked.y.Pos),
      t ∈ ((expand h1 h2 h3 h4).functor.obj Γ).toMarked.N →
        ((expand h1 h2 h3 h4).functor.obj Γ).toMarked.c t = 1) ∧
    (K.stagingMap h1 h2 h3 h4 hX ha).functor.IsEquivalence ∧
    (K.stagingMap h1 h2 h3 h4 hX ha).Keeps :=
  ⟨K.staging_of_conditionA h2 hX ha, (K.staging_of_coveringOn h1 h2 h3 h4 hX hb).1,
    K.stagingMap_isEquivalence h1 h2 h3 h4 hX ha hb, K.stagingMap_keeps h1 h2 h3 h4 hX ha⟩

/-- **`Θ` of Theorem 4.24(i) with collapse as its functor back**, under (a) and (b): the
equivalence whose functor is that of `stagingMap`, and whose functor back sends an execution `Δ`
of `(A ∪ B, R₂)`, read in `Int_{(A ∪ B, Q'')}(X)` and then in `Int_σ(X)` with the marks `1`, to
its collapse (Theorem 4.18); its counit is made of the renamings `collapseIso`, read through
these identifications. -/
noncomputable def stagingMapEquivalence (hX : OverTypes L X)
    (ha : K.StagingConditionA L R₁ R₂ A B) (hb : K.CoveringOn L (A ∩ B) R₁) :
    (int h2 (K.symbolSelection R₂ B) (int h2 (K.symbolSelection R₁ A) X)).Obj ≌
      (int h2 (K.symbolSelection R₂ (A ∪ B)) X).Obj :=
  have hm : MarksAtMostOne (K.symbolSelection R₁ A * K.symbolSelection R₂ B) X :=
    marksAtMostOne_of_simpleOn hX (K.simpleOn_symbolSelection_mul_iff.2 hb)
  have := forgetMarks_isEquivalence h2 hm
  have := intRelabel_isEquivalence h2 (K.support_symbolSelection_mul R₁ R₂ A B) (X := X)
  have := intAgree_isEquivalence h2 hX (K.agreeOn_stagedRequired_iff.2 ha)
  (((equivalenceOfPreimages
        (.ofFullyFaithful (expand h1 h2 h3 h4 (σ := K.symbolSelection R₁ A)
          (σ' := K.symbolSelection R₂ B) (X := X)).functor)
        (collapseObj h1 h2 h3 h4) (collapseIso h1 h2 h3 h4)).trans
      (equivalenceOfPreimages (.ofFullyFaithful (forgetMarks h2).functor) Execution.unmark
        fun Δ => eqToIso Δ.forgetMarks_unmark)).trans
    (equivalenceOfPreimages
      (.ofFullyFaithful (intRelabel h2 (K.support_symbolSelection_mul R₁ R₂ A B)).functor)
      (Execution.relabel (K.support_symbolSelection_mul R₁ R₂ A B).symm)
      fun Δ => Iso.refl Δ)).trans
    (equivalenceOfPreimages
      (.ofFullyFaithful (intAgree h2 hX (K.agreeOn_stagedRequired_iff.2 ha)).functor)
      (Execution.agree hX (K.agreeOn_stagedRequired_iff.2 ha).symm) fun Δ => Iso.refl Δ)

/-- **The functor back of `stagingMapEquivalence` is collapse** (Paper I, Definition 4.17(2)), on
objects: an execution `Δ` of `(A ∪ B, R₂)` is read in `Int_{(A ∪ B, Q'')}(X)`
(`Execution.agree`) and in `Int_σ(X)` (`Execution.relabel`), with the marks `1`
(`Execution.unmark`), and then collapsed by `collapseObj`: the family of the executions of its
first-stage components, with the pairs of the second stage. -/
theorem stagingMapEquivalence_inverse_obj (hX : OverTypes L X)
    (ha : K.StagingConditionA L R₁ R₂ A B) (hb : K.CoveringOn L (A ∩ B) R₁)
    (Δ : (int h2 (K.symbolSelection R₂ (A ∪ B)) X).Obj) :
    (K.stagingMapEquivalence h1 h2 h3 h4 hX ha hb).inverse.obj Δ =
      collapseObj h1 h2 h3 h4 (σ := K.symbolSelection R₁ A) (σ' := K.symbolSelection R₂ B)
        (Execution.unmark (Execution.relabel (K.support_symbolSelection_mul R₁ R₂ A B).symm
          (Execution.agree hX (K.agreeOn_stagedRequired_iff.2 ha).symm Δ))) :=
  rfl

/-- **On morphisms, the first functor back of `stagingMapEquivalence` is collapse as a functor**
(Paper I, Theorem 4.18(3)): the functor back from the preimages `collapseObj` with the renamings
`collapseIso` is `collapseFunctor`. -/
theorem functorOfPreimages_expand_eq_collapseFunctor {σ σ' : Selection ℕ Ty} :
    functorOfPreimages (.ofFullyFaithful (expand h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor)
      (collapseObj h1 h2 h3 h4) (collapseIso h1 h2 h3 h4) = collapseFunctor h1 h2 h3 h4 :=
  rfl

end Theta

end ContractionSystem

end Contraction
