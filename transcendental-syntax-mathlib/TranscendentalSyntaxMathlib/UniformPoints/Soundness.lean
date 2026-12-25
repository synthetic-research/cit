import Mathlib.Tactic.Abel
import TranscendentalSyntaxMathlib.ProofNets.MixNets
import TranscendentalSyntaxMathlib.ProofNets.Sequentialization
import TranscendentalSyntaxMathlib.UniformPoints.Formulas

/-!
# Proofs give uniform points

Paper III (Logic) at main c907da17, Lemma 5.3 (LOG-048, proof nets are uniform) for tight types,
read in one set of symbols over any model of the rules of `Execution.lean`, at any focus `q`: the
lemma S0 of the targets of Theorem 5.84 (LOG-194). For a proof of a sequent with linking `π`, the
series `λ_π` is a point of the sequent in every interpretation by tight types; with the mix rule,
when the focus accepts sums of scalars. The interval clause of Lemma 5.3 is not covered.

* **The axiom** (`Interpretation.Snake`, `wire_mem_seqPoints`). In Paper III a leaf `α*` stands
  for the dual of the type of `α`, relabelled, and the identity law relabels a test of `α*` along
  the wire to a point of `α`: Paper III's "tests of `R*` are points of `R` through the duality".
  An interpretation has the *snake property* for the atoms `atom` when, for a leaf `i` of the sign
  `+` and a leaf `j` of the sign `-` of the same atom, executing `j` in a test of `j` plus the
  wire `[i^+(y), j^-(y)]` gives a point of `i`. Then the wire is a point of `α* ⅋ α`, by staging;
  conversely, an interpretation in which every such wire is a point of `α* ⅋ α` has the snake
  property (`Interpretation.snake_iff`).
* **The par rule** (`mem_polarOn_closureOn_add`): if `λ` is a point of `Γ, G, H`, then
  `w := (x_Γ + λ)_Γ` is in the polar of the sums of tests of `G` and `H`, by staging, so every
  test of `G ⅋ H`, which lies in the closure of those sums, accepts it.
* **The tensor rule** (`add_mem_polarOn_tensor`): by staging, a test `z` of `G ⊗ H` meets
  `λ₁ + λ₂` against tests `x_Γ` and `x_Δ` in `z ∘ (g + h)`, where `g := (x_Γ + λ₁)_Γ` is a point of
  `G` and `h` one of `H`.
* **The mix rule** (`add_mem_polarOn_mix`): by independent parts, the outcome is
  `(x_Γ + λ₁)_Γ + (x_Δ + λ₂)_Δ`, a sum of two accepted scalars.
* **The lemma** (`linkSeries_mem_seqPoints`, `linkSeries_mem_points`,
  `linkSeries_mem_uniformPoints`), by induction on the proof, for sequents with distinct leaves;
  for proof nets through sequentialization (`IsProofNet.linkSeries_mem_uniformPoints`), and for
  mix nets through Fleury and Retoré's theorem when the focus accepts sums
  (`IsMixNet.linkSeries_mem_uniformPoints`).

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Sequent.leaves`, `Sequent.leaves_cons`, `Sequent.leaves_nil`,
`Sequent.leaves_append`, `Sequent.DistinctLeaves`, `Sequent.distinctLeaves_cons`,
`Sequent.distinctLeaves_append`, `ProofLinking`, `ProofLinking.disjoint_of_disjoint_leaves`,
`IsProofNet`, `IsMixNet`, `IsProofNet.proofLinking`, `IsMixNet.proofLinking` (from `ProofNets/`);
and the declarations of `Execution.lean`, `Polars.lean` and `Formulas.lean`.
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open TranscendentalSyntax.ProofNets
open OneSetExecution
open scoped Pointwise

universe u v w

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

/-- A focus **accepts sums** of scalars when it accepts `c + c'` whenever it accepts the scalars
`c` and `c'`: `F + F ⊆ F` (Paper III at main c907da17, Lemma 5.3 (LOG-048)). -/
def AcceptsSums (q : Ser → Prop) : Prop :=
  ∀ c c' : Ser, IsScalar c → IsScalar c' → q c → q c' → q (c + c')

/-! ## The rules on types -/

section Rules

variable {q : Ser → Prop}

/-- **The par rule**: on disjoint interfaces, a member of the polar of `U + U'` lies in the polar
of `cl(U) + U'`. If `u` is a point of `Γ, G, H`, the outcome of `z + y` with `z` a test of
`G ⅋ H` and `y` one of `Γ` is `z` against `w := (u + y)_Q`, which is in the polar of `U`. -/
theorem mem_polarOn_closureOn_add {t : Sym → Sign} {P Q : Set Sym} (hPQ : Disjoint P Q)
    {U U' : Set Ser} (hU : ∀ x ∈ U, LiesOn x (flipSigns t) P)
    (hU' : ∀ y ∈ U', LiesOn y (flipSigns t) Q) {u : Ser}
    (hu : u ∈ polarOn q t (P ∪ Q) (U + U')) :
    u ∈ polarOn q t (P ∪ Q) (closureOn q (flipSigns t) P U + U') := by
  refine ⟨hu.1, ?_⟩
  rintro _ ⟨z, hz, y, hy, rfl⟩
  have hw := execute_mem_polarOn_of_add hPQ hU hU' hu hy
  have hz' : z ∈ polarOn q (flipSigns t) P (polarOn q t P U) := by
    have := hz
    rwa [closureOn, flipSigns_flipSigns] at this
  have hzQ : NoLiteralOn z Q := hz'.1.noLiteralOn hPQ
  have h := hz'.2 _ hw
  rw [execute_add_execute Q P (u + y) z hzQ, Set.union_comm Q P,
    show u + y + z = z + y + u by abel] at h
  exact h

/-- **The tensor rule**: if `u` is a point of `A ⅋ P`, a map from `P*` to `A`, and `v` a point of
`B ⅋ Q`, then `u + v` is a point of `(A ⊗ B) ⅋ P ⅋ Q`: by staging, a test of the tensor meets the
points of `A` and `B` that `u` and `v` give against tests of `P` and `Q`. The tensor of `A` and
`B` has the tests `pol(pol(TA) + pol(TB))`. -/
theorem add_mem_polarOn_tensor {t : Sym → Sign} {A B P Q : Set Sym} (hAP : Disjoint A P)
    (hAQ : Disjoint A Q) (hBP : Disjoint B P) (hBQ : Disjoint B Q) (hPQ : Disjoint P Q)
    {TA TB TP TQ : Set Ser} (hTA : ∀ x ∈ TA, LiesOn x (flipSigns t) A)
    (hTB : ∀ x ∈ TB, LiesOn x (flipSigns t) B)
    (hTP : ∀ x ∈ TP, LiesOn x (flipSigns t) P)
    (hTQ : ∀ x ∈ TQ, LiesOn x (flipSigns t) Q)
    {u v : Ser} (hu : u ∈ polarOn q t (A ∪ P) (TA + TP))
    (hv : v ∈ polarOn q t (B ∪ Q) (TB + TQ)) :
    u + v ∈ polarOn q t ((A ∪ B) ∪ (P ∪ Q))
      (polarOn q (flipSigns t) (A ∪ B) (polarOn q t A TA + polarOn q t B TB) + (TP + TQ)) := by
  refine ⟨(hu.1.mono (Set.union_subset_union Set.subset_union_left Set.subset_union_left)).add
    (hv.1.mono (Set.union_subset_union Set.subset_union_right Set.subset_union_right)), ?_⟩
  rintro _ ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
  have hu' := execute_mem_polarOn_of_add hAP hTA hTP hu hy
  have hv' := execute_mem_polarOn_of_add hBQ hTB hTQ hv hz
  have h : q (execute (A ∪ B) ((execute P (u + y) + execute Q (v + z)) + x)) :=
    hx.2 _ ⟨_, hu', _, hv', rfl⟩
  -- the two executions are independent parts
  have huy : NoLiteralOn (u + y) Q :=
    (hu.1.noLiteralOn (Set.disjoint_union_left.2 ⟨hAQ, hPQ⟩)).add ((hTP y hy).noLiteralOn hPQ)
  have hvz : NoLiteralOn (v + z) P :=
    (hv.1.noLiteralOn (Set.disjoint_union_left.2 ⟨hBP, hPQ.symm⟩)).add
      ((hTQ z hz).noLiteralOn hPQ.symm)
  rw [← execute_union P Q (u + y) (v + z) hPQ huy hvz] at h
  have hxPQ : NoLiteralOn x (P ∪ Q) :=
    hx.1.noLiteralOn (Set.disjoint_union_right.2
      ⟨Set.disjoint_union_left.2 ⟨hAP, hBP⟩, Set.disjoint_union_left.2 ⟨hAQ, hBQ⟩⟩)
  rw [execute_add_execute (P ∪ Q) (A ∪ B) _ x hxPQ, Set.union_comm (P ∪ Q),
    show u + y + (v + z) + x = x + (y + z) + (u + v) by abel] at h
  exact h

/-- **The mix rule**: if the focus accepts sums of scalars, the sum of a point of `P` and a point
of `Q` is a point of `P ⅋ Q`, by independent parts. -/
theorem add_mem_polarOn_mix (hq : AcceptsSums q) {t : Sym → Sign} {P Q : Set Sym}
    {TP TQ : Set Ser} (hTP : ∀ x ∈ TP, LiesOn x (flipSigns t) P)
    (hTQ : ∀ x ∈ TQ, LiesOn x (flipSigns t) Q) (hPQ : Disjoint P Q)
    {u v : Ser} (hu : u ∈ polarOn q t P TP) (hv : v ∈ polarOn q t Q TQ) :
    u + v ∈ polarOn q t (P ∪ Q) (TP + TQ) := by
  refine ⟨(hu.1.mono Set.subset_union_left).add (hv.1.mono Set.subset_union_right), ?_⟩
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hyu : NoLiteralOn (y + u) Q := ((hTP y hy).noLiteralOn hPQ).add (hu.1.noLiteralOn hPQ)
  have hzv : NoLiteralOn (z + v) P :=
    ((hTQ z hz).noLiteralOn hPQ.symm).add (hv.1.noLiteralOn hPQ.symm)
  rw [show y + z + (u + v) = (y + u) + (z + v) by abel,
    execute_union P Q _ _ hPQ hyu hzv]
  exact hq _ _ (isScalar_execute_add (hTP y hy) hu.1) (isScalar_execute_add (hTQ z hz) hv.1)
    (hu.2 y hy) (hv.2 z hz)

end Rules

/-! ## Axioms give points -/

namespace Interpretation

variable {q : Ser → Prop} {s : Sym → Sign}

/-- **The snake property** of an interpretation, for the atoms `atom` of the leaves: for a leaf
`i` of the sign `+` and a leaf `j` of the sign `-` of the same atom, executing `j` in a test of `j`
plus the wire `[i^+(y), j^-(y)]` gives a point of `i`. In Paper III, where a leaf `α*` stands for
the dual of the type of `α`, relabelled, this is the identity law of Theorem 2.8 (LOG-008): the
test of `j`, a point of the atom's type relabelled to `j`, is relabelled to `i`. -/
def Snake {Atom : Type w} (T : Interpretation q s) (atom : Sym → Atom) : Prop :=
  ∀ i j, s i = .pos → s j = .neg → atom i = atom j → i ≠ j →
    ∀ x ∈ T.leafTests j, execute {j} (x + wire i j) ∈ T.leafPoints i

end Interpretation

variable [DecidableEq Sym] {q : Ser → Prop} {s : Sym → Sign} {Atom : Type w}
  {atom : Sym → Atom} {mix : Bool}

/-- **An axiom gives a point** (Paper III at main c907da17, Lemma 5.3 (LOG-048), the axiom case of
its proof): in an interpretation with the snake property, the wire `[i^+(y), j^-(y)]` of a leaf
`i` of the sign `+` and a leaf `j` of the sign `-` of the same atom is a point of `α* ⅋ α`. By
staging, a test `x_j + x_i` meets it in `x_i` against `(x_j + w)_j`, a point of `i`. -/
theorem wire_mem_seqPoints (T : Interpretation q s) (hT : T.Snake atom) {i j : Sym}
    (hi : s i = .pos) (hj : s j = .neg) (hij : atom i = atom j) (hne : i ≠ j) :
    (linkSeries {(i, j)} : Ser) ∈ T.seqPoints [.leaf j, .leaf i] := by
  have hR : (↑(Sequent.leaves [Formula.leaf j, Formula.leaf i]) : Set Sym) = {j} ∪ {i} := by
    rw [Sequent.leaves_cons, Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty,
      Finset.coe_union, Formula.leaves, Formula.leaves, Finset.coe_singleton,
      Finset.coe_singleton]
  rw [linkSeries_singleton, Interpretation.seqPoints, hR, Interpretation.seqTests_cons,
    Interpretation.seqTests_cons, Interpretation.seqTests_nil, add_zero,
    Interpretation.tests_leaf, Interpretation.tests_leaf]
  refine ⟨liesOn_wire (Or.inr rfl) (Or.inl rfl) hi hj, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hyj : NoLiteralOn y {j} :=
    ((T.isTight_leaf i).liesOn_tests y hy).noLiteralOn (Set.disjoint_singleton.2 hne)
  have hp := hT i j hi hj hij hne x hx
  have h := (T.isTight_leaf i).meet hp hy
  rw [execute_add_execute {j} {i} _ y hyj, show x + wire i j + y = x + y + wire i j by abel] at h
  exact h

/-- **The axioms give points exactly under the snake property**: an interpretation has the snake
property for `atom` if and only if, for every leaf `i` of the sign `+` and leaf `j` of the sign `-`
of the same atom, the wire `[i^+(y), j^-(y)]` is a point of `α* ⅋ α`. One direction is
`wire_mem_seqPoints`; for the other, by staging, a test `y` of `i` meets `(x + w)_j`, for a test
`x` of `j`, in `(x + y + w)_{j,i}`, which the wire passes. -/
theorem Interpretation.snake_iff (T : Interpretation q s) :
    T.Snake atom ↔ ∀ i j, s i = .pos → s j = .neg → atom i = atom j → i ≠ j →
      (linkSeries {(i, j)} : Ser) ∈ T.seqPoints [.leaf j, .leaf i] := by
  refine ⟨fun hT i j hi hj hij hne => wire_mem_seqPoints T hT hi hj hij hne,
    fun h i j hi hj hij hne x hx => ?_⟩
  have hw := h i j hi hj hij hne
  have hR : (↑(Sequent.leaves [Formula.leaf j, Formula.leaf i]) : Set Sym) = {j} ∪ {i} := by
    rw [Sequent.leaves_cons, Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty,
      Finset.coe_union, Formula.leaves, Formula.leaves, Finset.coe_singleton,
      Finset.coe_singleton]
  rw [linkSeries_singleton, Interpretation.seqPoints, hR, Interpretation.seqTests_cons,
    Interpretation.seqTests_cons, Interpretation.seqTests_nil, add_zero,
    Interpretation.tests_leaf, Interpretation.tests_leaf] at hw
  rw [(T.isTight_leaf i).2]
  refine ⟨fun a t ha => ?_, fun y hy => ?_⟩
  · obtain ⟨haj, ha⟩ := hasLiteral_execute ha
    rcases hasLiteral_add ha with ha | ha
    · exact absurd (((T.isTight_leaf j).liesOn_tests x hx).mem ha) haj
    · rcases hasLiteral_wire ha with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact ⟨Set.mem_singleton a, hi.symm⟩
      · exact absurd (Set.mem_singleton a) haj
  · have hyj : NoLiteralOn y {j} :=
      ((T.isTight_leaf i).liesOn_tests y hy).noLiteralOn (Set.disjoint_singleton.2 hne)
    have h' := hw.2 _ ⟨x, hx, y, hy, rfl⟩
    rw [add_comm y, execute_add_execute {j} {i} _ y hyj,
      show x + wire i j + y = x + y + wire i j by abel]
    exact h'

/-! ## Proofs give points -/

/-- **The series of the linking of a proof is a point of its conclusion** (Paper III at main
c907da17, Lemma 5.3 (LOG-048), the induction of its proof; the lemma S0 of the targets of Theorem
5.84 (LOG-194)), in every interpretation by tight types with the snake property: by the axiom,
par, tensor and mix rules on types, the last if the focus accepts sums. -/
theorem linkSeries_mem_seqPoints (T : Interpretation q s) (hT : T.Snake atom)
    (hq : mix = true → AcceptsSums q) {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix Γ L) (hΓ : Sequent.DistinctLeaves Γ) :
    (linkSeries L : Ser) ∈ T.seqPoints Γ := by
  induction h with
  | @axiomRule i j hi hj hij =>
    refine wire_mem_seqPoints T hT hi hj hij fun hij' => ?_
    obtain ⟨-, hd, -⟩ := Sequent.distinctLeaves_cons.1 hΓ
    simp only [Formula.leaves, Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty,
      Finset.disjoint_singleton] at hd
    exact hd hij'.symm
  | @par G H Γ L h₀ ih =>
    obtain ⟨⟨hG, hH, hGH⟩, hd, hΓ'⟩ := Sequent.distinctLeaves_cons.1 hΓ
    simp only [Formula.leaves, Finset.disjoint_union_left] at hd
    have hD : Sequent.DistinctLeaves (G :: H :: Γ) :=
      Sequent.distinctLeaves_cons.2 ⟨hG, by
        rw [Sequent.leaves_cons, Finset.disjoint_union_right]; exact ⟨hGH, hd.1⟩,
        Sequent.distinctLeaves_cons.2 ⟨hH, hd.2, hΓ'⟩⟩
    have h := ih hD
    rw [Interpretation.seqPoints, Interpretation.seqTests_cons, Interpretation.seqTests_cons,
      ← add_assoc, Sequent.leaves_cons, Sequent.leaves_cons, ← Finset.union_assoc,
      Finset.coe_union] at h
    have hdisj : Disjoint (↑(G.leaves ∪ H.leaves) : Set Sym) ↑(Sequent.leaves Γ) :=
      Finset.disjoint_coe.2 (Finset.disjoint_union_left.2 hd)
    rw [Interpretation.seqPoints, Interpretation.seqTests_cons, Interpretation.tests_par,
      Sequent.leaves_cons, Formula.leaves, Finset.coe_union]
    exact mem_polarOn_closureOn_add hdisj T.liesOn_of_mem_add_tests
      (fun x hx => T.liesOn_of_mem_seqTests hx) h
  | @tensor G H Γ Δ L L' h₁ h₂ ih ih' =>
    obtain ⟨⟨hG, hH, hGH⟩, hd, hΓΔ⟩ := Sequent.distinctLeaves_cons.1 hΓ
    obtain ⟨hΓ', hΔ', hd'⟩ := Sequent.distinctLeaves_append.1 hΓΔ
    simp only [Formula.leaves, Sequent.leaves_append, Finset.disjoint_union_left,
      Finset.disjoint_union_right] at hd
    have hD₁ : Sequent.DistinctLeaves (G :: Γ) := Sequent.distinctLeaves_cons.2 ⟨hG, hd.1.1, hΓ'⟩
    have hD₂ : Sequent.DistinctLeaves (H :: Δ) := Sequent.distinctLeaves_cons.2 ⟨hH, hd.2.2, hΔ'⟩
    have hdisj : Disjoint (Sequent.leaves (G :: Γ)) (Sequent.leaves (H :: Δ)) := by
      simp only [Sequent.leaves_cons, Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hGH, hd.1.2.symm⟩, ⟨hd.2.1, hd'⟩⟩
    have hu := ih hD₁
    have hv := ih' hD₂
    rw [Interpretation.seqPoints, Interpretation.seqTests_cons, Sequent.leaves_cons,
      Finset.coe_union] at hu hv
    rw [linkSeries_union (h₁.disjoint_of_disjoint_leaves h₂ hdisj), Interpretation.seqPoints,
      Interpretation.seqTests_cons, T.seqTests_append, Interpretation.tests_tensor,
      Sequent.leaves_cons, Sequent.leaves_append, Formula.leaves, Finset.coe_union,
      Finset.coe_union, Finset.coe_union, T.points_eq_polarOn G, T.points_eq_polarOn H]
    exact add_mem_polarOn_tensor (Finset.disjoint_coe.2 hd.1.1) (Finset.disjoint_coe.2 hd.2.1)
      (Finset.disjoint_coe.2 hd.1.2) (Finset.disjoint_coe.2 hd.2.2) (Finset.disjoint_coe.2 hd')
      (fun x hx => T.liesOn_of_mem_tests hx) (fun x hx => T.liesOn_of_mem_tests hx)
      (fun x hx => T.liesOn_of_mem_seqTests hx) (fun x hx => T.liesOn_of_mem_seqTests hx)
      hu hv
  | @exchange Γ Δ L hp h₀ ih =>
    rw [← T.seqPoints_perm hp]
    exact ih (hΓ.perm hp.symm)
  | @mix Γ Δ L L' hm h₁ h₂ ih ih' =>
    obtain ⟨hΓ', hΔ', hd⟩ := Sequent.distinctLeaves_append.1 hΓ
    rw [linkSeries_union (h₁.disjoint_of_disjoint_leaves h₂ hd), Interpretation.seqPoints,
      T.seqTests_append, Sequent.leaves_append, Finset.coe_union]
    exact add_mem_polarOn_mix (hq hm) (fun x hx => T.liesOn_of_mem_seqTests hx)
      (fun x hx => T.liesOn_of_mem_seqTests hx) (Finset.disjoint_coe.2 hd) (ih hΓ') (ih' hΔ')

/-- A formula with distinct leaves is a sequent with distinct leaves. -/
theorem distinctLeaves_singleton {F : Formula Sym} (hF : F.DistinctLeaves) :
    Sequent.DistinctLeaves [F] :=
  Sequent.distinctLeaves_cons.2 ⟨hF, by simp, by simp [Sequent.DistinctLeaves]⟩

/-- **Lemma S0** (Paper III at main c907da17, Lemma 5.3 (LOG-048) for tight types): for a proof of
a formula with distinct leaves and linking `π`, `λ_π` is a point of its type in every
interpretation by tight types with the snake property; with the mix rule, when the focus accepts
sums. -/
theorem linkSeries_mem_points (T : Interpretation q s) (hT : T.Snake atom)
    (hq : mix = true → AcceptsSums q) {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix [F] L) (hF : F.DistinctLeaves) :
    (linkSeries L : Ser) ∈ T.points F := by
  rw [← T.seqPoints_singleton]
  exact linkSeries_mem_seqPoints T hT hq h (distinctLeaves_singleton hF)

/-- **Lemma S0 for uniform points**: for a class of interpretations with the snake property, the
series of the linking of a proof is a uniform point. -/
theorem linkSeries_mem_uniformPoints {I : Set (Interpretation q s)}
    (hI : ∀ T ∈ I, T.Snake atom) (hq : mix = true → AcceptsSums q) {F : Formula Sym}
    {L : Finset (Sym × Sym)} (h : ProofLinking atom s mix [F] L) (hF : F.DistinctLeaves) :
    (linkSeries L : Ser) ∈ uniformPoints I F :=
  fun T hT => linkSeries_mem_points T (hI T hT) hq h hF

/-- **Proof nets are uniform** (Paper III at main c907da17, Lemma 5.3 (LOG-048), for tight types),
through sequentialization (`IsProofNet.proofLinking`). -/
theorem IsProofNet.linkSeries_mem_uniformPoints {I : Set (Interpretation q s)}
    (hI : ∀ T ∈ I, T.Snake atom) {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsProofNet atom s F L) : (linkSeries L : Ser) ∈ uniformPoints I F :=
  UniformPoints.linkSeries_mem_uniformPoints hI (fun h => absurd h Bool.false_ne_true)
    h.proofLinking h.1

/-- **Mix nets are uniform when the focus accepts sums** (Paper III at main c907da17, Lemma 5.3
(LOG-048), the clause on mix nets, for tight types), through Fleury and Retoré's theorem
(`IsMixNet.proofLinking`). -/
theorem IsMixNet.linkSeries_mem_uniformPoints {I : Set (Interpretation q s)}
    (hI : ∀ T ∈ I, T.Snake atom) (hq : AcceptsSums q) {F : Formula Sym}
    {L : Finset (Sym × Sym)} (h : IsMixNet atom s F L) :
    (linkSeries L : Ser) ∈ uniformPoints I F :=
  UniformPoints.linkSeries_mem_uniformPoints hI (fun _ => hq) h.proofLinking h.1

end Contraction.UniformPoints
