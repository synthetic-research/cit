import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Interpretations
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.OneSetModel
import TranscendentalSyntaxMathlib.UniformPoints.Soundness

/-!
# Proof nets are uniform

Paper III (Logic) at main 1bc4e5e9, Section 5, before Section 5.1: Lemma 5.3 (LOG-048, proof nets
are uniform) for tight types, read on the series at 1 in one set of symbols, at any focus. The
lemma is proved once, over every model of the rules of execution in one set of symbols, in
`UniformPoints/Soundness.lean`: the induction on the proof, with the axiom, par, tensor and mix
rules on types. The series at 1 are such a model (`OneSetModel.lean`, which also gives the series
of a linking, `linkingSeries`), and this module reads the lemma there. The linkings themselves,
the correctness criterion and the linkings given by proofs, from the paragraph "Formulas and
proofs", are combinatorial: they are in `ProofNets/Linkings.lean`, beside the switchings
(`IsLinking`, `IsProofNet`, `IsMixNet`, `ProofLinking`, `ProofLinking.isLinking`).

* **The type of a sequent** (`Sequent.tests`, `Sequent.points`): the par of its formulas, with the
  sums of their tests as tests. For generators on their leaves, these are the tests and points of
  the sequent in the interpretation of the generators (`seqTests_leafInterpretation`,
  `seqPoints_leafInterpretation`).
* **The snake property at 1** (`Series.wires_singleton`, `leafGenerators_liesOn`,
  `snake_leafGenerators`): in an interpretation by tight types, the generators of a leaf lie on
  the leaf, and a test of a leaf `α*`, a point `g` of the atom's type relabelled to the leaf, plus
  the wire to a leaf `α`, executed on the leaf `α*`, is `g` relabelled to the leaf `α` (the
  identity law), a point of the leaf `α`.
* **The lemma** (`ProofLinking.linkingSeries_mem_points`, `linkingSeries_mem_uniformPoints`): the
  series of the linking of a proof is a point of the sequent for generators on their leaves in
  which each axiom gives a point (`UniformPoints.linkSeries_mem_seqPoints`, with
  `UniformPoints.Interpretation.snake_iff`), and a uniform point for every class of
  interpretations by tight types (`UniformPoints.linkSeries_mem_points`, with the snake property
  at 1). The focus enters only in the mix rule, through `UniformPoints.AcceptsSums`: the focus
  accepts the sum of two scalars that it accepts, as in Paper III, where a focus is a predicate
  on the scalars (Definition 3.2, LOG-015).

Core declarations used: `Sign`, `Item`, `Literal`, `Term`. Package declarations used:
`ProofLinking`, `ProofLinking.mem_leaves`, `Sequent.leaves`, `Sequent.leaves_nil`,
`Sequent.leaves_cons`, `Sequent.DistinctLeaves` (from `Linkings`); `Configuration.mk`,
`Configuration.mk_perm`, `Series.single`, `Series.LiesOn`, `Series.execution`, `Series.wires`,
`wire`, `Series.execution_add_wires_relabel` (from `AtOne.Series` and `AtOne.Identity`);
`Series.relabel`, `Series.relabel_relabel`, `Series.relabel_congr`, `Series.LiesOn.relabel`,
`relabelHeads_signedOn` (from `Relabelling` and `Interpretations`); `signedOn`, `polarOn`,
`Formula.tests`, `Formula.points`, `Interpretation`, `posSigns`, `sideGenerators`,
`leafGenerators`, `tightInterpretations`, `uniformPoints`, `swap_image_singleton`,
`tests_leaf_neg`, `points_leaf_pos` (from `InterfacePolars`, `BlockTests` and `Interpretations`);
`pairWire`, `linkingSeries`, `uniformPoints_liesOn_iff`, `uniformPoints_polarOn_eq`,
`linkSeries_eq_linkingSeries`, `leafInterpretation`, `points_leafInterpretation`,
`tests_leafInterpretation` (from
`OneSetModel`); `UniformPoints.Interpretation.seqTests`, `UniformPoints.Interpretation.seqPoints`,
`UniformPoints.liesOn_linkSeries` (from `UniformPoints/Formulas.lean`);
`UniformPoints.AcceptsSums`, `UniformPoints.Interpretation.Snake`,
`UniformPoints.Interpretation.snake_iff`, `UniformPoints.linkSeries_mem_seqPoints`,
`UniformPoints.linkSeries_mem_points` (from `UniformPoints/Soundness.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open scoped Pointwise

universe u v

variable {Sym : Type u} [DecidableEq Sym]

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

variable {q s V}

/-- For generators on their leaves, the tests of a sequent are those of the interpretation of the
generators. -/
theorem seqTests_leafInterpretation (hV : ∀ a, ∀ v ∈ V a, v.LiesOn (signedOn s {a})) :
    ∀ Γ : List (Formula Sym), (leafInterpretation q s V hV).seqTests Γ = tests q s V Γ
  | [] => rfl
  | G :: Γ => by
    rw [UniformPoints.Interpretation.seqTests_cons, tests_leafInterpretation,
      seqTests_leafInterpretation hV Γ]
    rfl

/-- For generators on their leaves, the points of a sequent are those of the interpretation of
the generators. -/
theorem seqPoints_leafInterpretation (hV : ∀ a, ∀ v ∈ V a, v.LiesOn (signedOn s {a}))
    (Γ : List (Formula Sym)) : (leafInterpretation q s V hV).seqPoints Γ = points q s V Γ := by
  rw [UniformPoints.Interpretation.seqPoints, seqTests_leafInterpretation,
    uniformPoints_polarOn_eq]
  rfl

end Sequent

/-! ## The snake property at 1 -/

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

variable {Atom : Type v} {q : Series Sym → Prop} {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}

/-- **The generators of a leaf lie on the leaf** under an interpretation by tight types: at a leaf
`a`, they are generators of the type of its atom or of its dual on `{o}`, with the sign `s a`,
relabelled from `o` to `a`. -/
theorem leafGenerators_liesOn {I : Interpretation Atom Sym} (hI : I ∈ tightInterpretations o)
    (a : Sym) : ∀ v ∈ leafGenerators q o atom s I a, v.LiesOn (signedOn s {a}) := by
  rintro _ ⟨g, hg, rfl⟩
  have hg' : g.LiesOn (signedOn (fun _ => s a) {o}) := by
    revert hg
    cases s a with
    | pos => exact fun hg => hI (atom a) g hg
    | neg => exact fun hg => hg.1
  have h := hg'.relabel (Equiv.swap o a)
  rw [relabelHeads_signedOn, swap_image_singleton] at h
  exact h.mono fun p hp => ⟨hp.1, hp.2.trans (by rw [Set.mem_singleton_iff.1 hp.1])⟩

/-- **The snake property at 1** (Paper III at main 1bc4e5e9, Lemma 5.3 (LOG-048), the axiom case
of its proof): the interpretation of the generators of the leaves under an interpretation by
tight types has the snake property. A test of a leaf `j` of `α*` is a point `g` of the type of
`α` relabelled to `j`; executing `j` in it plus the wire `[i^+(y), j^-(y)]` relabels it to `i`, by
the identity law (`Series.execution_add_wires_relabel`); and `g` relabelled to `i` is a point of
the leaf `i` of `α`. -/
theorem snake_leafGenerators {I : Interpretation Atom Sym} (hI : I ∈ tightInterpretations o) :
    (leafInterpretation q s (leafGenerators q o atom s I) (leafGenerators_liesOn hI)).Snake
      atom := by
  intro i j hi hj hij hne x hx
  have hx' : x ∈ (Formula.leaf j).tests q s (leafGenerators q o atom s I) := hx
  rw [tests_leaf_neg hj] at hx'
  obtain ⟨g, hg, rfl⟩ := hx'
  show (g.relabel (Equiv.swap o j) + Series.single (pairWire (i, j)) 1).execution {j} ∈
    (Formula.leaf i).points q s (leafGenerators q o atom s I)
  rw [points_leaf_pos hI hi, hij]
  refine ⟨g, hg, ?_⟩
  have hgo : g.LiesOn (signedOn posSigns {o}) := hg.1
  have hgj : (g.relabel (Equiv.swap o j)).LiesOn (signedOn posSigns {j}) := by
    have := hgo.relabel (Equiv.swap o j)
    rw [relabelHeads_signedOn, swap_image_singleton] at this
    exact this
  have hW : Series.single (pairWire (i, j)) 1 = Series.wires {j} posSigns (Equiv.swap j i) := by
    rw [Series.wires_singleton, pairWire]
    congr 1
    rw [wire, Equiv.swap_apply_left]
    exact Configuration.mk_perm (List.Perm.swap _ _ [])
  rw [hW, Series.execution_add_wires_relabel (Equiv.swap j i) _
      (fun E hE p hp _ => (hgj E hE hp).2) (fun E hE p hp hpj => absurd (hgj E hE hp).1 hpj)
      fun a ha => by
        rw [Set.mem_singleton_iff.1 ha, Equiv.swap_apply_left, Set.mem_singleton_iff]
        exact hne,
    Series.relabel_relabel]
  refine (Series.relabel_congr hgo fun p hp => ?_).symm
  rw [Set.mem_singleton_iff.1 hp.1]
  simp

/-! ## Proofs give points -/

/-- **The series of the linking of a proof is a point of its conclusion** (Paper III at main
1bc4e5e9, Lemma 5.3 (LOG-048), the induction of its proof), for any generators on their leaves
in which each axiom gives a point: `UniformPoints.linkSeries_mem_seqPoints` for the interpretation
of the generators, which has the snake property as its axioms give points
(`UniformPoints.Interpretation.snake_iff`). The mix rule needs a focus that accepts sums. -/
theorem _root_.TranscendentalSyntax.ProofNets.ProofLinking.linkingSeries_mem_points {mix : Bool}
    {V : Sym → Set (Series Sym)} (hq : mix = true → UniformPoints.AcceptsSums q)
    (hV : ∀ a, ∀ v ∈ V a, v.LiesOn (signedOn s {a}))
    (hax : ∀ i j : Sym, s i = .pos → s j = .neg → atom i = atom j → i ≠ j →
      linkingSeries {(i, j)} ∈ Sequent.points q s V [.leaf j, .leaf i])
    {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)} (h : ProofLinking atom s mix Γ L)
    (hΓ : Sequent.DistinctLeaves Γ) : linkingSeries L ∈ Sequent.points q s V Γ := by
  rw [← seqPoints_leafInterpretation hV, ← linkSeries_eq_linkingSeries]
  refine UniformPoints.linkSeries_mem_seqPoints _ ((UniformPoints.Interpretation.snake_iff _).2
    fun i j hi hj hij hne => ?_) hq h hΓ
  rw [seqPoints_leafInterpretation hV, linkSeries_eq_linkingSeries]
  exact hax i j hi hj hij hne

/-- **Proof nets are uniform** (Paper III at main 1bc4e5e9, Lemma 5.3 (LOG-048)), for tight types,
at every focus, for the linkings given by proofs: the series of the linking of a proof of a
formula is a uniform point of it for every class of interpretations by tight types; with the
mix rule, if the focus accepts sums. It is `UniformPoints.linkSeries_mem_points` for the
interpretation of the generators of the leaves, which has the snake property at 1
(`snake_leafGenerators`). In `UniformNets.lean`, this lemma gives the soundness half of Danos and
Regnier's theorem (`isProofNet_of_proofLinking`), which `ProofLinking.isProofNet` in
`ProofNets/NetsOfProofs.lean` also proves directly. For a proof net, the required proof without
mix is supplied by `IsProofNet.proofLinking` in `ProofNets/Sequentialization.lean`, and
`IsProofNet.linkingSeries_mem_uniformPoints` in `NetPoints.lean` states the lemma for proof nets.
For a mix net, Fleury and Retoré's theorem (`IsMixNet.proofLinking` in `ProofNets/MixNets.lean`,
from the cherry lemma) supplies the proof with mix, and `IsMixNet.linkingSeries_mem_uniformPoints`
in `NetPoints.lean` states the lemma for mix nets. -/
theorem linkingSeries_mem_uniformPoints {mix : Bool} (hq : mix = true → UniformPoints.AcceptsSums q)
    {C : Set (Interpretation Atom Sym)} (hC : C ⊆ tightInterpretations o) {F : Formula Sym}
    (hF : F.DistinctLeaves) {L : Finset (Sym × Sym)} (hL : ProofLinking atom s mix [F] L) :
    linkingSeries L ∈ uniformPoints q o atom s C F := by
  rw [← linkSeries_eq_linkingSeries]
  refine ⟨uniformPoints_liesOn_iff.1 (UniformPoints.liesOn_linkSeries fun p hp => ?_),
    fun I hI => ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hL.mem_leaves p hp
    simp only [Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty] at h1 h2
    exact ⟨h1, h2, h3, h4⟩
  · rw [← points_leafInterpretation (leafGenerators_liesOn (hC hI))]
    exact UniformPoints.linkSeries_mem_points _ (snake_leafGenerators (hC hI)) hq hL hF

end Contraction.AtOne
