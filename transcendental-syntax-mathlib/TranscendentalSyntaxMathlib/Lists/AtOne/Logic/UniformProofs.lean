import TranscendentalSyntaxMathlib.Lists.AtOne.Identity
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Interpretations
import TranscendentalSyntaxMathlib.ProofNets.Linkings

/-!
# Proof nets are uniform

Paper III (Logic) at main 1bc4e5e9, Section 5, before Section 5.1: the series of linkings, from
the paragraph "Formulas and proofs", and Lemma 5.3 (LOG-048, proof nets are uniform) for tight
types, read on the series at 1 in one set of symbols, at any focus. The linkings themselves, the
correctness criterion and the linkings given by proofs, from the same paragraph, are
combinatorial: they are in `ProofNets/Linkings.lean`, beside the switchings (`IsLinking`,
`IsProofNet`, `IsMixNet`, `ProofLinking`, `ProofLinking.isLinking`).

* **The series of a linking** (`pairWire`, `linkingSeries`): the sum of the wires
  `[i^+(y), j^-(y)]` of its pairs.
* **The type of a sequent** (`Sequent.tests`, `Sequent.points`): the par of its formulas, with
  the sums of their tests as tests; any brackets give the same points (`polarOn_closureOn_add`,
  the par rule).
* **The lemma** (`ProofLinking.linkingSeries_mem_points`, `linkingSeries_mem_uniformPoints`):
  the series of the linking of a proof is a point of the sequent in every interpretation by
  tight types, by induction on the proof. An axiom gives a wire, which relabels a point of the
  atom from one leaf to the other (`linkingSeries_pair_mem_points`, by the identity law); the par
  rule does not change the type (`polarOn_closureOn_add`); the tensor rule tensors two maps
  (`add_mem_polarOn_tensor`, by staging and independent parts); the mix rule adds two points,
  which pass the tests of the par when the focus accepts sums (`add_mem_polarOn_mix`). The focus
  enters only in the mix rule.

Core declarations used: `Sign`, `Item`, `Literal`, `Term`. Package declarations used:
`ProofLinking`, `ProofLinking.mem_leaves`, `ProofLinking.disjoint_of_disjoint_leaves`,
`Sequent.leaves`, `Sequent.leaves_nil`, `Sequent.leaves_cons`, `Sequent.leaves_append`,
`Sequent.leaves_perm`, `Sequent.DistinctLeaves`, `Sequent.distinctLeaves_cons`,
`Sequent.distinctLeaves_append` (from `Linkings`); `Configuration.mk`, `Configuration.mk_perm`,
`Configuration.heads`, `Series.single`, `Series.LiesOn`, `Series.NoLiteralOn`,
`Series.execution`, `Series.execution_staging`, `Series.execution_independent`, `Series.wires`,
`wire`, `wiresProgramme`, `Series.execution_add_wires_relabel`, `mem_heads_mk_literal`;
`Series.relabel`, `Series.execution_relabel`, `Series.relabel_add`, `Series.relabel_relabel`,
`Series.relabel_congr`, `Series.relabel_of_isScalar` (from `Relabelling`); from
`InterfacePolars`, `BlockTests` and `Interpretations`: `signedOn`, `flipSigns`, `polarOn`,
`closureOn`, `polarOn_closureOn`, `subset_closureOn`, `add_mem_closureOn`, `Formula`,
`Formula.tests`, `Formula.points`, `Formula.points_eq_polarOn`, `Interpretation`,
`leafGenerators`, `tightInterpretations`, `uniformPoints`, `tests_leaf_pos`, `tests_leaf_neg`,
`noLiteralOn_univ_execution`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open scoped Pointwise

universe u v

variable {Sym : Type u} [DecidableEq Sym]

/-! ## Linkings and their series -/

/-- The wire of a pair `(i, j)` of a leaf `α` and a leaf `α*`: the clause `[i^+(y), j^-(y)]`. -/
def pairWire (p : Sym × Sym) : Configuration Sym :=
  Configuration.mk [.literal ⟨.pos, p.1, .var 0⟩, .literal ⟨.neg, p.2, .var 0⟩]

/-- **The series of a linking**: the sum of the wires of its pairs. -/
noncomputable def linkingSeries (L : Finset (Sym × Sym)) : Series Sym :=
  ∑ p ∈ L, Series.single (pairWire p) 1

omit [DecidableEq Sym] in
theorem heads_pairWire (p : Sym × Sym) :
    (pairWire p).heads = {(.pos, p.1), (.neg, p.2)} := by
  ext x
  simp only [pairWire, Configuration.heads_mk, listHeads, List.mem_cons, List.not_mem_nil,
    or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl | rfl, hx⟩ <;> simp only [Item.head, Option.some.injEq] at hx <;> simp [← hx]
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

theorem linkingSeries_union {L L' : Finset (Sym × Sym)} (h : Disjoint L L') :
    linkingSeries (L ∪ L') = linkingSeries L + linkingSeries L' :=
  Finset.sum_union h

omit [DecidableEq Sym] in
theorem linkingSeries_singleton (p : Sym × Sym) :
    linkingSeries {p} = Series.single (pairWire p) 1 :=
  Finset.sum_singleton _ _

omit [DecidableEq Sym] in
/-- The series of a linking lies on the leaves of its pairs, with the sign `+` at the first ends
and `-` at the second. -/
theorem liesOn_linkingSeries {s : Sym → Sign} {X : Set Sym} {L : Finset (Sym × Sym)}
    (h : ∀ p ∈ L, p.1 ∈ X ∧ p.2 ∈ X ∧ s p.1 = .pos ∧ s p.2 = .neg) :
    (linkingSeries L).LiesOn (signedOn s X) := by
  refine Series.liesOn_sum L _ fun p hp => Series.liesOn_single 1 ?_
  obtain ⟨h1, h2, hs1, hs2⟩ := h p hp
  rw [heads_pairWire]
  rintro x (rfl | rfl)
  · exact ⟨h1, hs1.symm⟩
  · exact ⟨h2, hs2.symm⟩

variable {Atom : Type v}

/-! ## The type of a sequent -/

section Sequent

open TranscendentalSyntax.ProofNets.Sequent

variable (q : Series Sym → Prop) (s : Sym → Sign) (V : Sym → Set (Series Sym))

/-- The tests of a sequent, the par of its formulas: the sums of a test of each formula. -/
def _root_.TranscendentalSyntax.ProofNets.Sequent.tests : List (Formula Sym) → Set (Series Sym)
  | [] => 0
  | G :: Γ => G.tests q s V + tests Γ

/-- The points of a sequent: the polar of its tests, on its leaves. -/
def _root_.TranscendentalSyntax.ProofNets.Sequent.points (Γ : List (Formula Sym)) :
    Set (Series Sym) :=
  polarOn q s ↑(leaves Γ) (tests q s V Γ)

@[simp] theorem _root_.TranscendentalSyntax.ProofNets.Sequent.tests_nil : tests q s V [] = 0 := rfl

@[simp] theorem _root_.TranscendentalSyntax.ProofNets.Sequent.tests_cons (G : Formula Sym)
    (Γ : List (Formula Sym)) : tests q s V (G :: Γ) = G.tests q s V + tests q s V Γ := rfl

theorem _root_.TranscendentalSyntax.ProofNets.Sequent.tests_append :
    ∀ (Γ Δ : List (Formula Sym)), tests q s V (Γ ++ Δ) = tests q s V Γ + tests q s V Δ
  | [], Δ => by simp
  | G :: Γ, Δ => by simp [tests_append Γ Δ, add_assoc]

theorem _root_.TranscendentalSyntax.ProofNets.Sequent.tests_perm {Γ Δ : List (Formula Sym)}
    (h : Γ.Perm Δ) : tests q s V Γ = tests q s V Δ := by
  induction h with
  | nil => rfl
  | cons G _ ih => simp [ih]
  | swap G H Γ => simp [add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem _root_.TranscendentalSyntax.ProofNets.Sequent.points_perm {Γ Δ : List (Formula Sym)}
    (h : Γ.Perm Δ) : points q s V Γ = points q s V Δ := by
  rw [points, points, leaves_perm h, tests_perm q s V h]

variable {q s V}

theorem _root_.TranscendentalSyntax.ProofNets.Sequent.liesOn_of_mem_tests :
    ∀ {Γ : List (Formula Sym)} {x : Series Sym},
    x ∈ tests q s V Γ → x.LiesOn (signedOn (flipSigns s) ↑(leaves Γ))
  | [], x, hx => by
    rw [tests_nil, Set.mem_zero] at hx
    rw [hx]
    exact Series.liesOn_zero _
  | G :: Γ, _, hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ((Formula.liesOn_of_mem_tests ha).mono (signedOn_mono _ ?_)).add
      ((liesOn_of_mem_tests hb).mono (signedOn_mono _ ?_))
    · rw [leaves_cons, Finset.coe_union]
      exact Set.subset_union_left
    · rw [leaves_cons, Finset.coe_union]
      exact Set.subset_union_right

/-- The points of a sequent of one formula are those of the formula. -/
theorem _root_.TranscendentalSyntax.ProofNets.Sequent.points_singleton (F : Formula Sym) :
    points q s V [F] = F.points q s V := by
  rw [points, leaves_cons, leaves_nil, Finset.union_empty, tests_cons, tests_nil, add_zero,
    Formula.points_eq_polarOn]

end Sequent

/-! ## The rules on types -/

section Rules

variable {q : Series Sym → Prop}

/-- A focus *accepts sums* when it accepts `s + s'` whenever it accepts `s` and `s'`. -/
def AcceptsSums (q : Series Sym → Prop) : Prop :=
  ∀ a b : Series Sym, q a → q b → q (a + b)

/-- **Executing one side of a point of a par**: if `u` is in the polar of `U + U'` on the
disjoint interfaces `P ∪ Q`, and `y` is in `U'`, then executing `Q` in `u + y` gives a member of
the polar of `U` on `P`. -/
theorem execution_mem_polarOn_of_add {t : Sym → Sign} {P Q : Set Sym} (hPQ : Disjoint P Q)
    {U U' : Set (Series Sym)} (hU : ∀ x ∈ U, x.LiesOn (signedOn (flipSigns t) P))
    (hU' : ∀ y ∈ U', y.LiesOn (signedOn (flipSigns t) Q))
    {u : Series Sym} (hu : u ∈ polarOn q t (P ∪ Q) (U + U')) {y : Series Sym} (hy : y ∈ U') :
    (u + y).execution Q ∈ polarOn q t P U := by
  refine ⟨?_, fun x hx => ?_⟩
  · refine ((hu.1.mono Set.subset_union_left).add
      ((hU' y hy).mono Set.subset_union_right)).execution_of ?_
    rintro p (⟨hp, hpt⟩ | ⟨hp, -⟩) hpQ
    · exact ⟨hp.resolve_right hpQ, hpt⟩
    · exact absurd hp hpQ
  · have hxQ : x.NoLiteralOn Q := noLiteralOn_of_liesOn (hU x hx) hPQ
    rw [add_comm, Series.execution_staging _ _ hxQ, Set.union_comm Q P,
      show u + y + x = x + y + u by abel]
    exact hu.2 _ ⟨x, hx, y, hy, rfl⟩

/-- **The par rule**: on disjoint interfaces, the polar of `U + U'` is that of `cl(U) + U'`, so
the points of a sequent do not depend on the brackets of its pars. -/
theorem polarOn_closureOn_add {t : Sym → Sign} {P Q : Set Sym} (hPQ : Disjoint P Q)
    {U U' : Set (Series Sym)} (hU : ∀ x ∈ U, x.LiesOn (signedOn (flipSigns t) P))
    (hU' : ∀ y ∈ U', y.LiesOn (signedOn (flipSigns t) Q)) :
    polarOn q t (P ∪ Q) (closureOn q (flipSigns t) P U + U') = polarOn q t (P ∪ Q) (U + U') := by
  refine Set.Subset.antisymm (polarOn_anti (Set.add_subset_add_right (subset_closureOn hU)))
    fun u hu => ?_
  have hUU' : ∀ z ∈ U + U', z.LiesOn (signedOn (flipSigns t) (P ∪ Q)) :=
    liesOn_of_mem_add (fun x hx => (hU x hx).mono (signedOn_mono _ Set.subset_union_left))
      (fun y hy => (hU' y hy).mono (signedOn_mono _ Set.subset_union_right))
  have hcl := polarOn_closureOn (q := q) (t := flipSigns t) hUU'
  rw [flipSigns_flipSigns] at hcl
  rw [← hcl] at hu
  refine ⟨hu.1, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hu.2 _ (add_mem_closureOn hPQ hU (fun y hy => hU' y hy) hx (subset_closureOn hU' hy))

/-- **The tensor rule**: if `u` is a point of `A ⅋ P`, a map from `P*` to `A`, and `v` a point of
`B ⅋ Q`, then `u + v` is a point of `(A ⊗ B) ⅋ P ⅋ Q`, a map from `P* ⊗ Q*` to `A ⊗ B`: by
staging, a test of the tensor meets the points of `A` and `B` that `u` and `v` give against
tests of `P` and `Q`. The tensor of `A` and `B` has the tests `pol(pol(TA) + pol(TB))`. -/
theorem add_mem_polarOn_tensor {t : Sym → Sign} {A B P Q : Set Sym} (hAP : Disjoint A P)
    (hAQ : Disjoint A Q) (hBP : Disjoint B P) (hBQ : Disjoint B Q) (hPQ : Disjoint P Q)
    {TA TB TP TQ : Set (Series Sym)} (hTA : ∀ x ∈ TA, x.LiesOn (signedOn (flipSigns t) A))
    (hTB : ∀ x ∈ TB, x.LiesOn (signedOn (flipSigns t) B))
    (hTP : ∀ x ∈ TP, x.LiesOn (signedOn (flipSigns t) P))
    (hTQ : ∀ x ∈ TQ, x.LiesOn (signedOn (flipSigns t) Q))
    {u v : Series Sym} (hu : u ∈ polarOn q t (A ∪ P) (TA + TP))
    (hv : v ∈ polarOn q t (B ∪ Q) (TB + TQ)) :
    u + v ∈ polarOn q t ((A ∪ B) ∪ (P ∪ Q))
      (polarOn q (flipSigns t) (A ∪ B) (polarOn q t A TA + polarOn q t B TB) + (TP + TQ)) := by
  refine ⟨(hu.1.mono (signedOn_mono _ ?_)).add (hv.1.mono (signedOn_mono _ ?_)), ?_⟩
  · exact Set.union_subset_union Set.subset_union_left Set.subset_union_left
  · exact Set.union_subset_union Set.subset_union_right Set.subset_union_right
  rintro _ ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
  have hu' := execution_mem_polarOn_of_add hAP hTA hTP hu hy
  have hv' := execution_mem_polarOn_of_add hBQ hTB hTQ hv hz
  have h : q (((u + y).execution P + (v + z).execution Q + x).execution (A ∪ B)) :=
    hx.2 _ ⟨_, hu', _, hv', rfl⟩
  show q ((x + (y + z) + (u + v)).execution ((A ∪ B) ∪ (P ∪ Q)))
  -- the two executions are independent parts
  have huy : (u + y).NoLiteralOn Q :=
    (noLiteralOn_of_liesOn hu.1 (Set.disjoint_union_left.2 ⟨hAQ, hPQ⟩)).add
      (noLiteralOn_of_liesOn (hTP y hy) hPQ)
  have hvz : (v + z).NoLiteralOn P :=
    (noLiteralOn_of_liesOn hv.1 (Set.disjoint_union_left.2 ⟨hBP, hPQ.symm⟩)).add
      (noLiteralOn_of_liesOn (hTQ z hz) hPQ.symm)
  rw [← Series.execution_independent _ _ huy hvz] at h
  have hxPQ : x.NoLiteralOn (P ∪ Q) :=
    noLiteralOn_of_liesOn hx.1 (Set.disjoint_union_right.2
      ⟨Set.disjoint_union_left.2 ⟨hAP, hBP⟩, Set.disjoint_union_left.2 ⟨hAQ, hBQ⟩⟩)
  rw [Series.execution_staging _ _ hxPQ, Set.union_comm (P ∪ Q),
    show u + y + (v + z) + x = x + (y + z) + (u + v) by abel] at h
  exact h

/-- **The mix rule**: if the focus accepts sums, the sum of a point of `P` and a point of `Q`
is a point of `P ⅋ Q`, by independent parts. -/
theorem add_mem_polarOn_mix (hq : AcceptsSums q) {t : Sym → Sign} {P Q : Set Sym}
    {TP TQ : Set (Series Sym)}
    (hTP : ∀ x ∈ TP, x.LiesOn (signedOn (flipSigns t) P))
    (hTQ : ∀ x ∈ TQ, x.LiesOn (signedOn (flipSigns t) Q)) (hPQ : Disjoint P Q)
    {u v : Series Sym} (hu : u ∈ polarOn q t P TP) (hv : v ∈ polarOn q t Q TQ) :
    u + v ∈ polarOn q t (P ∪ Q) (TP + TQ) := by
  refine ⟨(hu.1.mono (signedOn_mono _ Set.subset_union_left)).add
    (hv.1.mono (signedOn_mono _ Set.subset_union_right)), ?_⟩
  rintro _ ⟨y, hy, z, hz, rfl⟩
  have hyu : (y + u).NoLiteralOn Q :=
    (noLiteralOn_of_liesOn (hTP y hy) hPQ).add (noLiteralOn_of_liesOn hu.1 hPQ)
  have hzv : (z + v).NoLiteralOn P :=
    (noLiteralOn_of_liesOn (hTQ z hz) hPQ.symm).add (noLiteralOn_of_liesOn hv.1 hPQ.symm)
  show q ((y + z + (u + v)).execution (P ∪ Q))
  rw [show y + z + (u + v) = (y + u) + (z + v) by abel,
    Series.execution_independent _ _ hyu hzv]
  exact hq _ _ (hu.2 y hy) (hv.2 z hz)

end Rules

/-! ## Proofs give points -/

section Points

variable {q : Series Sym → Prop} {atom : Sym → Atom} {s : Sym → Sign} {mix : Bool}
  {V : Sym → Set (Series Sym)}

/-- **The series of the linking of a proof is a point of its conclusion** (Paper III at main
1bc4e5e9, Lemma 5.3 (LOG-048), the induction of its proof), for any generators at the leaves in
which each axiom gives a point: by the par, tensor and mix rules on types, the last if the focus
accepts sums. -/
theorem _root_.TranscendentalSyntax.ProofNets.ProofLinking.linkingSeries_mem_points
    (hq : mix = true → AcceptsSums q)
    (hax : ∀ i j : Sym, s i = .pos → s j = .neg → atom i = atom j → i ≠ j →
      linkingSeries {(i, j)} ∈ Sequent.points q s V [.leaf j, .leaf i])
    {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)} (h : ProofLinking atom s mix Γ L)
    (hΓ : Sequent.DistinctLeaves Γ) : linkingSeries L ∈ Sequent.points q s V Γ := by
  induction h with
  | @axiomRule i j hi hj hij =>
    refine hax i j hi hj hij fun hij' => ?_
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
    rw [Sequent.points, Sequent.tests_cons, Sequent.tests_cons, ← add_assoc,
      Sequent.leaves_cons, Sequent.leaves_cons, ← Finset.union_assoc, Finset.coe_union] at h
    have hdisj : Disjoint (↑(G.leaves ∪ H.leaves) : Set Sym) ↑(Sequent.leaves Γ) :=
      Finset.disjoint_coe.2 (Finset.disjoint_union_left.2 hd)
    have hGs : (↑G.leaves : Set Sym) ⊆ ↑(G.leaves ∪ H.leaves) := by
      rw [Finset.coe_union]; exact Set.subset_union_left
    have hHs : (↑H.leaves : Set Sym) ⊆ ↑(G.leaves ∪ H.leaves) := by
      rw [Finset.coe_union]; exact Set.subset_union_right
    have hT : ∀ x ∈ G.tests q s V + H.tests q s V,
        x.LiesOn (signedOn (flipSigns s) ↑(G.leaves ∪ H.leaves)) :=
      liesOn_of_mem_add (fun x hx => (Formula.liesOn_of_mem_tests hx).mono (signedOn_mono _ hGs))
        (fun x hx => (Formula.liesOn_of_mem_tests hx).mono (signedOn_mono _ hHs))
    rw [Sequent.points, Sequent.tests_cons, Formula.tests_par, Sequent.leaves_cons,
      Formula.leaves, Finset.coe_union,
      polarOn_closureOn_add hdisj hT (fun x hx => Sequent.liesOn_of_mem_tests hx)]
    exact h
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
    rw [Sequent.points, Sequent.tests_cons, Sequent.leaves_cons, Finset.coe_union] at hu hv
    rw [linkingSeries_union (h₁.disjoint_of_disjoint_leaves h₂ hdisj), Sequent.points,
      Sequent.tests_cons, Sequent.tests_append, Formula.tests_tensor, Sequent.leaves_cons,
      Sequent.leaves_append, Formula.leaves, Finset.coe_union, Finset.coe_union, Finset.coe_union,
      Formula.points_eq_polarOn (F := G), Formula.points_eq_polarOn (F := H)]
    exact add_mem_polarOn_tensor (Finset.disjoint_coe.2 hd.1.1) (Finset.disjoint_coe.2 hd.2.1)
      (Finset.disjoint_coe.2 hd.1.2) (Finset.disjoint_coe.2 hd.2.2) (Finset.disjoint_coe.2 hd')
      (fun x hx => Formula.liesOn_of_mem_tests hx) (fun x hx => Formula.liesOn_of_mem_tests hx)
      (fun x hx => Sequent.liesOn_of_mem_tests hx) (fun x hx => Sequent.liesOn_of_mem_tests hx)
      hu hv
  | @exchange Γ Δ L hp h₀ ih =>
    rw [← Sequent.points_perm q s V hp]
    exact ih (hΓ.perm hp.symm)
  | @mix Γ Δ L L' hm h₁ h₂ ih ih' =>
    obtain ⟨hΓ', hΔ', hd⟩ := Sequent.distinctLeaves_append.1 hΓ
    rw [linkingSeries_union (h₁.disjoint_of_disjoint_leaves h₂ hd), Sequent.points,
      Sequent.tests_append, Sequent.leaves_append, Finset.coe_union]
    exact add_mem_polarOn_mix (hq hm) (fun x hx => Sequent.liesOn_of_mem_tests hx)
      (fun x hx => Sequent.liesOn_of_mem_tests hx) (Finset.disjoint_coe.2 hd) (ih hΓ') (ih' hΔ')

end Points

/-! ## Axioms give points in every interpretation by tight types -/

omit [DecidableEq Sym] in
/-- The wires of one symbol: one wire. -/
theorem Series.wires_singleton (a : Sym) (sgn : Sym → Sign) (ρ : Sym → Sym) :
    Series.wires {a} sgn ρ = Series.single (Configuration.mk (wire sgn ρ a)) 1 := by
  classical
  funext E
  change ∑' x : {x : ({a} : Set Sym) // Configuration.mk (wire sgn ρ x.1) = E}, (1 : ENNReal) =
    Series.single (Configuration.mk (wire sgn ρ a)) 1 E
  by_cases h : Configuration.mk (wire sgn ρ a) = E
  · subst h
    have hu : ∀ x : {x : ({a} : Set Sym) //
        Configuration.mk (wire sgn ρ x.1) = Configuration.mk (wire sgn ρ a)},
        x = ⟨⟨a, rfl⟩, rfl⟩ := by
      rintro ⟨⟨b, hb⟩, hx⟩
      obtain rfl : b = a := hb
      rfl
    rw [tsum_eq_single ⟨⟨a, rfl⟩, rfl⟩ fun x hx => absurd (hu x) hx]
    simp [Series.single]
  · have : IsEmpty {x : ({a} : Set Sym) // Configuration.mk (wire sgn ρ x.1) = E} :=
      ⟨fun ⟨⟨b, hb⟩, hx⟩ => h (by obtain rfl : b = a := hb; exact hx)⟩
    rw [tsum_empty]
    simp [Series.single, Ne.symm h]

variable {q : Series Sym → Prop} {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}

/-- **An axiom gives a point** (Paper III at main 1bc4e5e9, Lemma 5.3 (LOG-048), the axiom case
of its proof): in an interpretation by tight types, the wire `[i^+(y), j^-(y)]` of a leaf `i` of
`α` and a leaf `j` of `α*` is a point of `α* ⅋ α`. A test of the sequent is a point of the type
of `α` relabelled to `j` plus a test of it relabelled to `i`; executing `j` relabels the point to
`i` (the identity law), and executing `i` then meets the point and the test on `o`, relabelled. -/
theorem linkingSeries_pair_mem_points {I : Interpretation Atom Sym}
    (hI : I ∈ tightInterpretations o) {i j : Sym} (hi : s i = .pos) (hj : s j = .neg)
    (hij : atom i = atom j) (hne : i ≠ j) :
    linkingSeries {(i, j)} ∈
      Sequent.points q s (leafGenerators q o atom s I) [.leaf j, .leaf i] := by
  have hleaves : (↑(Sequent.leaves [Formula.leaf j, Formula.leaf i]) : Set Sym) = {j} ∪ {i} := by
    ext x
    simp [Sequent.leaves, Formula.leaves, or_comm]
  rw [linkingSeries_singleton, Sequent.points, hleaves, Sequent.tests_cons, Sequent.tests_cons,
    Sequent.tests_nil, add_zero, tests_leaf_neg hj, tests_leaf_pos hI hi, hij]
  refine ⟨?_, ?_⟩
  · refine Series.liesOn_single 1 ?_
    rw [heads_pairWire]
    rintro x (rfl | rfl)
    · exact ⟨Or.inr rfl, hi.symm⟩
    · exact ⟨Or.inl rfl, hj.symm⟩
  rintro _ ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩
  show q ((g.relabel (Equiv.swap o j) + h.relabel (Equiv.swap o i) +
    Series.single (pairWire (i, j)) 1).execution ({j} ∪ {i}))
  have hgo : g.LiesOn (signedOn posSigns {o}) := hg.1
  have hho : h.LiesOn (signedOn negSigns {o}) := hh.1
  have hx : (g.relabel (Equiv.swap o j)).LiesOn (signedOn posSigns {j}) := by
    have := hgo.relabel (Equiv.swap o j)
    rw [relabelHeads_signedOn, swap_image_singleton] at this
    exact this
  have ht : (h.relabel (Equiv.swap o i)).LiesOn (signedOn negSigns {i}) := by
    have := hho.relabel (Equiv.swap o i)
    rw [relabelHeads_signedOn, swap_image_singleton] at this
    exact this
  have htj : (h.relabel (Equiv.swap o i)).NoLiteralOn {j} :=
    noLiteralOn_of_liesOn ht (Set.disjoint_singleton.2 hne)
  have hW : Series.single (pairWire (i, j)) 1 = Series.wires {j} posSigns (Equiv.swap j i) := by
    rw [Series.wires_singleton, pairWire]
    congr 1
    rw [wire, Equiv.swap_apply_left]
    exact Configuration.mk_perm (List.Perm.swap _ _ [])
  have hid : (g.relabel (Equiv.swap o j) + Series.wires {j} posSigns (Equiv.swap j i)).execution
      {j} = g.relabel (Equiv.swap o i) := by
    rw [Series.execution_add_wires_relabel (Equiv.swap j i) _
      (fun E hE p hp _ => (hx E hE hp).2) (fun E hE p hp hpj => absurd (hx E hE hp).1 hpj)
      fun a ha => by
        rw [Set.mem_singleton_iff.1 ha, Equiv.swap_apply_left, Set.mem_singleton_iff]
        exact hne,
      Series.relabel_relabel]
    refine Series.relabel_congr hgo fun p hp => ?_
    rw [Set.mem_singleton_iff.1 hp.1]
    simp
  have hscalar : ((g + h).execution {o}).NoLiteralOn Set.univ :=
    noLiteralOn_univ_execution (t := posSigns)
      ((hgo.mono Set.subset_union_left).add (hho.mono Set.subset_union_right))
  rw [show g.relabel (Equiv.swap o j) + h.relabel (Equiv.swap o i) +
      Series.single (pairWire (i, j)) 1 =
      (g.relabel (Equiv.swap o j) + Series.single (pairWire (i, j)) 1) +
        h.relabel (Equiv.swap o i) by abel,
    ← Series.execution_staging _ _ htj, hW, hid, ← Series.relabel_add,
    ← swap_image_singleton o i, Series.execution_relabel, Series.relabel_of_isScalar hscalar,
    add_comm]
  exact hg.2 h hh

/-- **Proof nets are uniform** (Paper III at main 1bc4e5e9, Lemma 5.3 (LOG-048)), for tight types,
at every focus, for the linkings given by proofs: the series of the linking of a proof of a
formula is a uniform point of it for every class of interpretations by tight types; with the
mix rule, if the focus accepts sums. In `UniformNets.lean`, this lemma gives the soundness half
of Danos and Regnier's theorem (`isProofNet_of_proofLinking`), which `ProofLinking.isProofNet` in
`ProofNets/NetsOfProofs.lean` also proves directly. For a proof net, the required
proof without mix is supplied by `IsProofNet.proofLinking` in `ProofNets/Sequentialization.lean`,
and `IsProofNet.linkingSeries_mem_uniformPoints` in `UniformProofNets.lean` states the lemma for
proof nets. For a mix net, Fleury and Retoré's theorem (`IsMixNet.proofLinking` in
`ProofNets/MixNets.lean`, from the cherry lemma) supplies the proof with mix, and
`IsMixNet.linkingSeries_mem_uniformPoints` in `UniformProofNets.lean` states the lemma for mix
nets. -/
theorem linkingSeries_mem_uniformPoints {mix : Bool} (hq : mix = true → AcceptsSums q)
    {C : Set (Interpretation Atom Sym)} (hC : C ⊆ tightInterpretations o) {F : Formula Sym}
    (hF : F.DistinctLeaves) {L : Finset (Sym × Sym)} (hL : ProofLinking atom s mix [F] L) :
    linkingSeries L ∈ uniformPoints q o atom s C F := by
  have hΓ : Sequent.DistinctLeaves [F] :=
    Sequent.distinctLeaves_cons.2 ⟨hF, by simp, ⟨by simp, List.Pairwise.nil⟩⟩
  refine ⟨liesOn_linkingSeries fun p hp => ?_, fun I hI => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hL.mem_leaves p hp
    simp only [Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty] at h1 h2
    exact ⟨h1, h2, h3, h4⟩
  · rw [← Sequent.points_singleton]
    exact hL.linkingSeries_mem_points hq
      (fun i j hi hj hij hne => linkingSeries_pair_mem_points (hC hI) hi hj hij hne) hΓ

end Contraction.AtOne
