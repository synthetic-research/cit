import TranscendentalSyntaxMathlib.Algebra.ContextCardinals
import TranscendentalSyntaxMathlib.ContractionSystems.ExecutionCharacters

/-!
# Factoring

Paper I (Structure) at main c21fa109, Section "What a context can see": Corollary "Factoring"
(STR-128), parts (1) and (2), in the form of the contraction systems in which
`TranscendentalSyntaxMathlib/ContractionSystems/ExecutionCharacters.lean` states Corollary
"Characters of executions" (STR-191): for every contraction system that satisfies (C2), with the
executions `Int_σ` of groupoids over `R_k` in place of the executions of programmes, and any
selections `σ_k` in place of the pairs `(A_k, R_k)`.

* `stages`: the stages `Y^(0) := X` and `Y^(k) := Int_{σ_k}(Y^(k-1) + W^(k))`, with the sum of
  `GroupoidOver.Bundled.sum`.
* `finite_stages`: **each stage is finite in each degree**, with degrees at least `1`, when `X` and
  the `W^(k)` are.
* `natCard_classesOver_stages`: **the counts by Burnside's lemma**, the number of classes of
  `Y^(k)` of degree `n` over `L` is `(1/|Aut(L)|) ∑_{y ∈ Aut(L)} χ_{Y^(k)}(n, L; y)`.
* `characterSeries_stages_congr`, `natCard_classesOver_stages_congr` and
  `residuals_stages_congr`: **the character, the counts and the residuals of `Y^(k)` are
  determined by `χ_X`, the `W^(i)` and the `σ_i`**: two groupoids `X` and `X'` with the same
  character have stages with the same characters, the same numbers of classes of each degree over
  each configuration, and the same residuals.
* `mk_classesOver_int_sum_congr`: **Corollary "Factoring"(2)**: two groupoids `X` and `X'` over
  `R_k`, finite in each degree with the same character, have executions `Int_σ(X + W)` and
  `Int_σ(X' + W)` with the same counts, refined by degree, as cardinals, for every groupoid `W`
  over `R_k` with degrees at least `1`, finite in each degree or not, and every selection `σ`;
  `encard_classesOver_int_sum_congr`, the same in `ℕ∞`, which does not tell infinite counts apart.

Readings of the paper's text, besides those of `ExecutionCharacters.lean` in this folder and of
`TranscendentalSyntaxMathlib/Algebra/ContextCounts.lean`:
* `R_c` is read as `R_k` of a contraction system that satisfies (C2), the programmes as the
  groupoids over `R_k`, and `(Y + W)^γ_A`, an execution relative to a requirement that the
  completion `γ` determines, as `Int_σ(Y + W)` for a selection `σ`. The requirements are not part
  of the groupoids over `R_k`: each selection `σ_k` stands for the pair `(A_k, R_k)`. So "its
  character is determined by `χ_X`, `Req(X)`, the `W^(i)` and the `A_i`" is read as: determined by
  `χ_X`, the `W^(i)` and the `σ_i`; and part (2) is proved for every selection `σ`, for `X + W` and
  `X' + W` alike.
* The configuration `K` of the corollary is named `L`, since `K` names the contraction system.
* The `W^(k)` and the `σ_k` are sequences indexed by `ℕ`, of which the stages use the terms from
  `1` on, as the paper's `W^(1), W^(2), …`; the hypotheses are asked of these terms only.
* "Finite in each degree" is read as in Corollary "Characters of executions": degrees at least `1`
  and finitely many classes of each degree, the hom-sets being finite. The context `W` of (2) has
  degrees at least `1`, as every programme of Paper I, and may have infinitely many classes of a
  degree.
* The residuals of a groupoid over `R_k` are the classes of the configurations `p(x)` of its
  objects; two groupoids have the same residuals when the same configurations `L` have a morphism
  to some `p(x)`.
* "The same counts, refined by degree" is read in (2) as the equality of the counts as cardinals,
  as in Definition "Observations"(2), through a bijection of the classes of each degree over each
  configuration (`mk_classesOver_int_sum_congr`); the form in `ℕ∞`
  (`encard_classesOver_int_sum_congr`) is weaker exactly when the counts are infinite. In (1) the
  counts are finite, and read in `ℕ`.
* By hand remain: the stellar form, through Lemma "The stellar reading", as for Corollary
  "Characters of executions"; that `(Y^(k-1) + W^(k))^γ_{A_k}` is `Int_{A_k, R_k}` of
  `Y^(k-1) + W^(k)` and that its requirement is `R_k`, with `R_k := Req(Y^(k-1)) ∪ Req(W^(k))`
  under structural maximality and `R_k := R_cp` under completeness (Definition "The two
  completions" and Proposition `prop:execution-programme` (STR-033)), so that the requirements of
  the stages are determined by `Req(X)`, the `W^(i)` and `γ`, and under completeness the
  selections, and so the characters, do not depend on `Req(X)`; and, in (2), that
  `Req(X) = Req(X')` under structural maximality gives the same selection for `X + W` and `X' + W`.

The proof of (1) is the paper's: induction on `k`, with Lemma `lem:character-invariance`(2)
(STR-190), characters add (`GroupoidOver.characterSeries_sum`, through `ContextCounts.lean`), and
Corollary "Characters of executions" as its proof gives it: Theorem "Counts compose" for the
polynomial of execution, whose right side reads a groupoid only through its character
(`GroupoidPolynomial.characterSeries_over_congr`, through `ContextCounts.lean`), carried to
`Int_σ` by Theorem "Execution is a polynomial functor" and Lemma `lem:character-invariance`(1)
(STR-190) (`polyExtToInt_isEquivalence`, `GroupoidOver.characterSeries_eq_of_isEquivalence`);
finiteness is the first claim of that corollary (`charactersOfExecutions`). The counts follow by
Lemma `lem:cosets` (STR-126) and Burnside's lemma (`GroupoidOver.natCard_classesOver_eq`), and the
residuals are the configurations with a nonzero count. The proof of (2) as cardinals is that of
`TranscendentalSyntaxMathlib/Algebra/ContextCardinals.lean`, the paper's proof, with a strong
induction on the finite sets `S` of classes of the context in place of its inclusion and exclusion
formula, carried to `Int_σ` through `Φ` by a bijection of the classes
(`GroupoidOver.classesOverEquiv`); that of the form in `ℕ∞` is the one of `ContextCounts.lean`,
with no inclusion and exclusion (`GroupoidOver.encard_classesOver_of_isEquivalence`).

The package declarations used are `IsoClasses`, `isoClass`, `isoClass_out` and
`nonempty_hom_out` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `GroupoidOver`
with its fields `proj`, `degree` and `degree_eq_of_hom`, `GroupoidOver.Bundled` with its fields
`Obj` and `over`, and `MapOver.Keeps` with its field `degree`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `GroupoidOver.classesOver`,
`GroupoidOver.finite_classesOver`, `GroupoidOver.character`, `GroupoidOver.characterSeries` and
`GroupoidOver.natCard_classesOver_eq` (`TranscendentalSyntaxMathlib/Algebra/Characters.lean`);
`GroupoidOver.Bundled.sum` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSums.lean`);
`GroupoidOver.characterSeries_eq_of_isEquivalence`
(`TranscendentalSyntaxMathlib/Algebra/CharacterInvariance.lean`);
`GroupoidOver.finite_setOf_degree_sum`, `GroupoidOver.encard_classesOver_of_isEquivalence`,
`GroupoidOver.character_eq_of_characterSeries_eq`,
`GroupoidPolynomial.characterSeries_over_sum_congr` and
`GroupoidPolynomial.encard_classesOver_over_sum_congr`
(`TranscendentalSyntaxMathlib/Algebra/ContextCounts.lean`); `GroupoidOver.classesOverEquiv` and
`GroupoidPolynomial.nonempty_equiv_classesOver_over_sum`
(`TranscendentalSyntaxMathlib/Algebra/ContextCardinals.lean`); `Selection`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `ContractionSystem`,
`ContractionSystem.Natural`, `ContractionSystem.GroupoidOver` and `Configurations`
(`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`); `int`
(`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`); `polyExtToInt`,
`polyExtToInt_keeps` and `polyExtToInt_isEquivalence`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExecutionPolynomial.lean`); and
`locallyFinite_executionPolynomial` and `charactersOfExecutions`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExecutionCharacters.lean`). No core declaration
is used.
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v} {K : ContractionSystem Sym Ty Conf}
  (h2 : K.Natural)

/-! ## One stage -/

section Stage

variable (σ : Selection ℕ Ty) {X X' W : GroupoidOver.{u, v, w, w', x, x'} K}

/-- One stage `Int_σ(X + W)` is finite in each degree, with degrees at least `1`, when `X` and `W`
are (Corollary "Characters of executions"). -/
theorem finite_int_sum (hX : ∀ n, {κ : IsoClasses X.Obj | X.over.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.over.degree x)
    (hW : ∀ n, {κ : IsoClasses W.Obj | W.over.degree κ.out = n}.Finite)
    (hW1 : ∀ x, 1 ≤ W.over.degree x) :
    (∀ n, {κ : IsoClasses (int h2 σ (X.sum W)).Obj |
      (int h2 σ (X.sum W)).over.degree κ.out = n}.Finite) ∧
    ∀ Γ, 1 ≤ (int h2 σ (X.sum W)).over.degree Γ := by
  refine (charactersOfExecutions h2 σ (X.sum W) (GroupoidOver.finite_setOf_degree_sum hX hW) ?_
    (fun κ => κ.out) isoClass_out).1
  rintro (x | x)
  exacts [h1 x, hW1 x]

/-- One stage: `Int_σ(X + W)` and `Int_σ(X' + W)` have the same character when `X` and `X'` have,
for `W` finite in each degree. -/
theorem characterSeries_int_sum_congr
    (hX : ∀ n, {κ : IsoClasses X.Obj | X.over.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.over.degree x)
    (hX' : ∀ n, {κ : IsoClasses X'.Obj | X'.over.degree κ.out = n}.Finite)
    (h1' : ∀ x, 1 ≤ X'.over.degree x)
    (hW : ∀ n, {κ : IsoClasses W.Obj | W.over.degree κ.out = n}.Finite)
    (hW1 : ∀ x, 1 ≤ W.over.degree x) (h : X.over.characterSeries = X'.over.characterSeries) :
    (int h2 σ (X.sum W)).over.characterSeries = (int h2 σ (X'.sum W)).over.characterSeries := by
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := σ) (X := X.sum W)
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := σ) (X := X'.sum W)
  rw [← GroupoidOver.characterSeries_eq_of_isEquivalence (polyExtToInt h2 σ (X.sum W))
      polyExtToInt_keeps.degree,
    ← GroupoidOver.characterSeries_eq_of_isEquivalence (polyExtToInt h2 σ (X'.sum W))
      polyExtToInt_keeps.degree]
  exact GroupoidPolynomial.characterSeries_over_sum_congr (locallyFinite_executionPolynomial h2 σ)
    hX h1 hX' h1' hW hW1 h

end Stage

/-! ## The stages of Corollary "Factoring"(1) -/

section Stages

variable (σ : ℕ → Selection ℕ Ty)

/-- **The stages** of Corollary "Factoring"(1): `Y^(0) := X` and
`Y^(k) := Int_{σ_k}(Y^(k-1) + W^(k))`, in a universe that `Int` keeps. -/
noncomputable def stages (X : GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K)
    (W : ℕ → GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K) :
    ℕ → GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K
  | 0 => X
  | k + 1 => int h2 (σ (k + 1)) ((stages X W k).sum (W (k + 1)))

variable {X X' : GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K}
  {W : ℕ → GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K}

/-- **Each stage is finite in each degree**, with degrees at least `1`, when `X` and the `W^(k)`
are. -/
theorem finite_stages (hX : ∀ n, {κ : IsoClasses X.Obj | X.over.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.over.degree x)
    (hW : ∀ i n,
      {κ : IsoClasses (W (i + 1)).Obj | (W (i + 1)).over.degree κ.out = n}.Finite)
    (hW1 : ∀ i x, 1 ≤ (W (i + 1)).over.degree x) (k : ℕ) :
    (∀ n, {κ : IsoClasses (stages h2 σ X W k).Obj |
      (stages h2 σ X W k).over.degree κ.out = n}.Finite) ∧
    ∀ x, 1 ≤ (stages h2 σ X W k).over.degree x := by
  induction k with
  | zero => exact ⟨hX, h1⟩
  | succ k ih => exact finite_int_sum h2 (σ (k + 1)) ih.1 ih.2 (hW k) (hW1 k)

/-- **The counts of a stage by Burnside's lemma**: the number of classes of `Y^(k)` of degree `n`
over `L` is `(1/|Aut(L)|) ∑_{y ∈ Aut(L)} χ_{Y^(k)}(n, L; y)`. -/
theorem natCard_classesOver_stages
    (hX : ∀ n, {κ : IsoClasses X.Obj | X.over.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.over.degree x)
    (hW : ∀ i n,
      {κ : IsoClasses (W (i + 1)).Obj | (W (i + 1)).over.degree κ.out = n}.Finite)
    (hW1 : ∀ i x, 1 ≤ (W (i + 1)).over.degree x) (k n : ℕ) (L : K.Configurations) :
    (Nat.card ((stages h2 σ X W k).over.classesOver n L) : ℚ) =
      (Nat.card (Aut L) : ℚ)⁻¹ * ∑ᶠ y : Aut L, ((stages h2 σ X W k).over.character n L y : ℚ) :=
  GroupoidOver.natCard_classesOver_eq _ ((finite_stages h2 σ hX h1 hW hW1 k).1 n)

/-- **The character of a stage is determined** by `χ_X`, the `W^(i)` and the `σ_i`: two groupoids
`X` and `X'` with the same character have stages with the same characters. -/
theorem characterSeries_stages_congr
    (hX : ∀ n, {κ : IsoClasses X.Obj | X.over.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.over.degree x)
    (hX' : ∀ n, {κ : IsoClasses X'.Obj | X'.over.degree κ.out = n}.Finite)
    (h1' : ∀ x, 1 ≤ X'.over.degree x)
    (hW : ∀ i n,
      {κ : IsoClasses (W (i + 1)).Obj | (W (i + 1)).over.degree κ.out = n}.Finite)
    (hW1 : ∀ i x, 1 ≤ (W (i + 1)).over.degree x)
    (h : X.over.characterSeries = X'.over.characterSeries) (k : ℕ) :
    (stages h2 σ X W k).over.characterSeries = (stages h2 σ X' W k).over.characterSeries := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨hY, hY1⟩ := finite_stages h2 σ hX h1 hW hW1 k
    obtain ⟨hY', hY1'⟩ := finite_stages h2 σ hX' h1' hW hW1 k
    exact characterSeries_int_sum_congr h2 (σ (k + 1)) hY hY1 hY' hY1' (hW k) (hW1 k)
      ih

/-- **The counts of a stage are determined** by `χ_X`, the `W^(i)` and the `σ_i`: two groupoids
with the same character have stages with as many classes of each degree over each configuration.
-/
theorem natCard_classesOver_stages_congr
    (hX : ∀ n, {κ : IsoClasses X.Obj | X.over.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.over.degree x)
    (hX' : ∀ n, {κ : IsoClasses X'.Obj | X'.over.degree κ.out = n}.Finite)
    (h1' : ∀ x, 1 ≤ X'.over.degree x)
    (hW : ∀ i n,
      {κ : IsoClasses (W (i + 1)).Obj | (W (i + 1)).over.degree κ.out = n}.Finite)
    (hW1 : ∀ i x, 1 ≤ (W (i + 1)).over.degree x)
    (h : X.over.characterSeries = X'.over.characterSeries) (k n : ℕ) (L : K.Configurations) :
    Nat.card ((stages h2 σ X W k).over.classesOver n L) =
      Nat.card ((stages h2 σ X' W k).over.classesOver n L) := by
  have hc := GroupoidOver.character_eq_of_characterSeries_eq
    (finite_stages h2 σ hX h1 hW hW1 k).2 (finite_stages h2 σ hX' h1' hW hW1 k).2
    (characterSeries_stages_congr h2 σ hX h1 hX' h1' hW hW1 h k)
  have e := natCard_classesOver_stages h2 σ hX h1 hW hW1 k n L
  have e' := natCard_classesOver_stages h2 σ hX' h1' hW hW1 k n L
  rw [hc] at e
  exact_mod_cast e.trans e'.symm

/-- **The residuals of a stage are determined** by `χ_X`, the `W^(i)` and the `σ_i`: they are the
configurations with a nonzero count. -/
theorem residuals_stages_congr
    (hX : ∀ n, {κ : IsoClasses X.Obj | X.over.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.over.degree x)
    (hX' : ∀ n, {κ : IsoClasses X'.Obj | X'.over.degree κ.out = n}.Finite)
    (h1' : ∀ x, 1 ≤ X'.over.degree x)
    (hW : ∀ i n,
      {κ : IsoClasses (W (i + 1)).Obj | (W (i + 1)).over.degree κ.out = n}.Finite)
    (hW1 : ∀ i x, 1 ≤ (W (i + 1)).over.degree x)
    (h : X.over.characterSeries = X'.over.characterSeries) (k : ℕ) (L : K.Configurations) :
    (∃ y, Nonempty (L ⟶ (stages h2 σ X W k).over.proj.obj y)) ↔
      ∃ y', Nonempty (L ⟶ (stages h2 σ X' W k).over.proj.obj y') := by
  have key (Y : GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K)
      (hY : ∀ n, {κ : IsoClasses Y.Obj | Y.over.degree κ.out = n}.Finite) :
      (∃ y, Nonempty (L ⟶ Y.over.proj.obj y)) ↔ ∃ n, 0 < Nat.card (Y.over.classesOver n L) := by
    constructor
    · rintro ⟨y, ⟨g⟩⟩
      refine ⟨Y.over.degree y, ?_⟩
      have := (GroupoidOver.finite_classesOver Y.over (K := L) (hY (Y.over.degree y))).to_subtype
      obtain ⟨h⟩ := nonempty_hom_out y
      refine Nat.card_pos_iff.2 ⟨⟨⟨isoClass y, ?_, ⟨g ≫ Y.over.proj.map (inv h)⟩⟩⟩, inferInstance⟩
      exact (Y.over.degree_eq_of_hom h).symm
    · rintro ⟨n, hn⟩
      obtain ⟨⟨κ, -, ⟨g⟩⟩⟩ := (Nat.card_pos_iff.1 hn).1
      exact ⟨κ.out, ⟨g⟩⟩
  rw [key _ (finite_stages h2 σ hX h1 hW hW1 k).1, key _ (finite_stages h2 σ hX' h1' hW hW1 k).1]
  simp only [natCard_classesOver_stages_congr h2 σ hX h1 hX' h1' hW hW1 h k _ L]

end Stages

/-! ## Corollary "Factoring"(2) -/

/-- **Corollary "Factoring"(2)** in the form of the contraction systems, the counts as cardinals:
two groupoids `X` and `X'` over `R_k` with degrees at least `1`, finitely many classes of each
degree and the same character have executions `Int_σ(X + W)` and `Int_σ(X' + W)` with, in each
degree `n` and over each configuration `L`, the same number of classes, as a cardinal, for every
groupoid `W` over `R_k` with degrees at least `1`, finite in each degree or not, and every
selection `σ`. -/
theorem mk_classesOver_int_sum_congr (σ : Selection ℕ Ty)
    {X X' W : GroupoidOver.{u, v, w, w', x, x'} K}
    (hX : ∀ n, {κ : IsoClasses X.Obj | X.over.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.over.degree x)
    (hX' : ∀ n, {κ : IsoClasses X'.Obj | X'.over.degree κ.out = n}.Finite)
    (h1' : ∀ x, 1 ≤ X'.over.degree x) (hW1 : ∀ x, 1 ≤ W.over.degree x)
    (h : X.over.characterSeries = X'.over.characterSeries) (n : ℕ) (L : K.Configurations) :
    Cardinal.mk ((int h2 σ (X.sum W)).over.classesOver n L) =
      Cardinal.mk ((int h2 σ (X'.sum W)).over.classesOver n L) := by
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := σ) (X := X.sum W)
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := σ) (X := X'.sum W)
  obtain ⟨e⟩ := GroupoidPolynomial.nonempty_equiv_classesOver_over_sum
    (locallyFinite_executionPolynomial h2 σ) hX h1 hX' h1' hW1 h n L
  exact Cardinal.mk_congr (((GroupoidOver.classesOverEquiv (polyExtToInt h2 σ (X.sum W))
      polyExtToInt_keeps.degree n L).symm.trans e).trans
    (GroupoidOver.classesOverEquiv (polyExtToInt h2 σ (X'.sum W)) polyExtToInt_keeps.degree n L))

/-- **Corollary "Factoring"(2)** in the form of the contraction systems: two groupoids `X` and `X'`
over `R_k` with degrees at least `1`, finitely many classes of each degree and the same character
have executions `Int_σ(X + W)` and `Int_σ(X' + W)` with, in each degree `n` and over each
configuration `L`, the same number of classes, in `ℕ∞`, for every groupoid `W` over `R_k` with
degrees at least `1`, finite in each degree or not, and every selection `σ`; `ℕ∞` does not tell
infinite counts apart, as `mk_classesOver_int_sum_congr` does. -/
theorem encard_classesOver_int_sum_congr (σ : Selection ℕ Ty)
    {X X' W : GroupoidOver.{u, v, w, w', x, x'} K}
    (hX : ∀ n, {κ : IsoClasses X.Obj | X.over.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.over.degree x)
    (hX' : ∀ n, {κ : IsoClasses X'.Obj | X'.over.degree κ.out = n}.Finite)
    (h1' : ∀ x, 1 ≤ X'.over.degree x) (hW1 : ∀ x, 1 ≤ W.over.degree x)
    (h : X.over.characterSeries = X'.over.characterSeries) (n : ℕ) (L : K.Configurations) :
    ((int h2 σ (X.sum W)).over.classesOver n L).encard =
      ((int h2 σ (X'.sum W)).over.classesOver n L).encard := by
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := σ) (X := X.sum W)
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := σ) (X := X'.sum W)
  rw [GroupoidOver.encard_classesOver_of_isEquivalence (polyExtToInt h2 σ (X.sum W))
      polyExtToInt_keeps.degree,
    GroupoidOver.encard_classesOver_of_isEquivalence (polyExtToInt h2 σ (X'.sum W))
      polyExtToInt_keeps.degree]
  exact GroupoidPolynomial.encard_classesOver_over_sum_congr
    (locallyFinite_executionPolynomial h2 σ) hX h1 hX' h1' hW1 h n L

end ContractionSystem

end Contraction
