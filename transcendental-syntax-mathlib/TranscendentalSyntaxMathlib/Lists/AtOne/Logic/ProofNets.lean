import TranscendentalSyntaxMathlib.Lists.AtOne.Identity
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Interpretations

/-!
# Proof nets are uniform

Paper III (Logic) at main 1bc4e5e9, Section 5.1: linkings, their series, the correctness
criterion (before Definition 5.1), and Lemma 5.3 (LOG-048, proof nets are uniform) for tight
types, read on the series at 1 in one set of symbols, at any focus.

* **Linkings** (`IsLinking`, `pairWire`, `linkingSeries`): a linking pairs each leaf `α`, of the
  sign `+`, with a leaf `α*`, of the sign `-`, of the same atom; its series is the sum of the
  wires `[i^+(y), j^-(y)]` of its pairs.
* **The correctness criterion** (`Switching.Joined`, `Switching.LinksConnect`,
  `Switching.LinksAcyclic`, `IsProofNet`, `IsMixNet`), on the switchings and blocks of
  `Switchings.lean`. A switching graph is the syntax tree without one premise edge at each par,
  with an edge for each pair. Each component of the switched syntax tree is a tree whose leaves
  form a block, so contracting it to its block keeps trees and forests: the switching graph is a
  tree exactly when the multigraph on the blocks, with an edge for each pair, is connected and
  every pair is a bridge, the reading of trees in `Execution/Trees.lean`; and a forest exactly
  when every pair is a bridge.
* **Proofs** (`ProofLinking`): the linkings given by the axioms of proofs of a sequent, a list of
  formulas, with the rules axiom, par, tensor, exchange and, where allowed, mix
  (`ProofLinking.isLinking`). Danos and Regnier's theorem, that the proof nets are these
  linkings, and Fleury and Retoré's, for mix nets, are not formalised here.
* **The type of a sequent** (`Sequent.leaves`, `Sequent.DistinctLeaves`, `Sequent.tests`,
  `Sequent.points`): the par of its formulas, with the sums of their tests as tests; any
  brackets give the same points (`polarOn_closureOn_add`, the par rule).
* **The lemma** (`ProofLinking.linkingSeries_mem_points`, `linkingSeries_mem_uniformPoints`):
  the series of the linking of a proof is a point of the sequent in every interpretation by
  tight types, by induction on the proof. An axiom gives a wire, which relabels a point of the
  atom from one leaf to the other (`linkingSeries_pair_mem_points`, by the identity law); the par
  rule does not change the type (`polarOn_closureOn_add`); the tensor rule tensors two maps
  (`add_mem_polarOn_tensor`, by staging and independent parts); the mix rule adds two points,
  which pass the tests of the par when the focus accepts sums (`add_mem_polarOn_mix`). The focus
  enters only in the mix rule.

Core declarations used: `Sign`, `Item`, `Literal`, `Term`. Package declarations used:
`Configuration.mk`, `Configuration.mk_perm`, `Configuration.heads`, `Series.single`,
`Series.LiesOn`, `Series.NoLiteralOn`, `Series.execution`, `Series.execution_staging`,
`Series.execution_independent`, `Series.wires`, `wire`, `wiresProgramme`,
`Series.execution_add_wires_relabel`, `mem_heads_mk_literal`, `Series.relabel`,
`Series.execution_relabel`; from `InterfacePolars`, `BlockTests` and `Interpretations`:
`signedOn`, `flipSigns`, `polarOn`, `closureOn`, `polarOn_closureOn`, `subset_closureOn`,
`add_mem_closureOn`, `Formula`, `Formula.tests`, `Formula.points`, `Formula.points_eq_polarOn`,
`Switching`, `Switching.blocks`, `Interpretation`, `leafGenerators`, `tightInterpretations`,
`uniformPoints`, `tests_leaf_pos`, `tests_leaf_neg`, `Series.relabel_congr`,
`Series.relabel_of_isScalar`, `noLiteralOn_univ_execution`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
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

/-- **A linking** of the leaves `X` (Paper III at main 1bc4e5e9, Section 5.1, before Definition
5.1): pairs `(i, j)` of a leaf `i` of the sign `+`, a leaf `α`, and a leaf `j` of the sign `-`, a
leaf `α*`, of the same atom, with each leaf of `X` in exactly one pair. -/
structure IsLinking (atom : Sym → Atom) (s : Sym → Sign) (X : Finset Sym)
    (L : Finset (Sym × Sym)) : Prop where
  fst_mem : ∀ p ∈ L, p.1 ∈ X
  snd_mem : ∀ p ∈ L, p.2 ∈ X
  sign_fst : ∀ p ∈ L, s p.1 = .pos
  sign_snd : ∀ p ∈ L, s p.2 = .neg
  atom_eq : ∀ p ∈ L, atom p.1 = atom p.2
  existsUnique : ∀ a ∈ X, ∃! p, p ∈ L ∧ (p.1 = a ∨ p.2 = a)

/-! ## The correctness criterion -/

namespace Switching

variable {F : Formula Sym}

/-- A pair joins two blocks when it has one end in each. -/
def PairJoins (p : Sym × Sym) (b b' : Finset Sym) : Prop :=
  (p.1 ∈ b ∧ p.2 ∈ b') ∨ (p.2 ∈ b ∧ p.1 ∈ b')

/-- Two blocks of `w` are *joined* by the pairs of `L`: a path of blocks of `w`, each step along
a pair of `L`. -/
def Joined (w : Switching F) (L : Finset (Sym × Sym)) : Finset Sym → Finset Sym → Prop :=
  Relation.ReflTransGen fun b b' => b ∈ w.blocks ∧ b' ∈ w.blocks ∧ ∃ p ∈ L, PairJoins p b b'

/-- The switching graph of `L` at `w` is connected: the pairs join every two blocks. -/
def LinksConnect (w : Switching F) (L : Finset (Sym × Sym)) : Prop :=
  ∀ b ∈ w.blocks, ∀ b' ∈ w.blocks, w.Joined L b b'

/-- The switching graph of `L` at `w` has no cycle: every pair is a bridge, its ends lying in
blocks that the other pairs do not join. A pair with both ends in one block, and either of two
pairs joining the same two blocks, are not bridges. -/
def LinksAcyclic (w : Switching F) (L : Finset (Sym × Sym)) : Prop :=
  ∀ p ∈ L, ∀ b ∈ w.blocks, ∀ b' ∈ w.blocks, p.1 ∈ b → p.2 ∈ b' → ¬ w.Joined (L.erase p) b b'

end Switching

/-- **A proof net** (Paper III at main 1bc4e5e9, Section 5.1, before Definition 5.1): a linking
of the distinct leaf occurrences of `F` whose switching graphs are trees, read on the blocks of the switchings. -/
def IsProofNet (atom : Sym → Atom) (s : Sym → Sign) (F : Formula Sym)
    (L : Finset (Sym × Sym)) : Prop :=
  F.DistinctLeaves ∧ IsLinking atom s F.leaves L ∧ ∀ w : Switching F, w.LinksConnect L ∧ w.LinksAcyclic L

/-- **A mix net** (Paper III at main 1bc4e5e9, Section 5.1, before Definition 5.1): a linking of
the distinct leaf occurrences of `F` whose switching graphs are forests. -/
def IsMixNet (atom : Sym → Atom) (s : Sym → Sign) (F : Formula Sym)
    (L : Finset (Sym × Sym)) : Prop :=
  F.DistinctLeaves ∧ IsLinking atom s F.leaves L ∧ ∀ w : Switching F, w.LinksAcyclic L

/-- A repeated leaf label is not a proof net, even if taking a set of leaves would collapse
the repetitions to one label. -/
theorem not_isProofNet_repeatedLeaf (atom : Sym → Atom) (s : Sym → Sign) (i j : Sym)
    (L : Finset (Sym × Sym)) :
    ¬ IsProofNet atom s (.par (.par (.leaf i) (.leaf i)) (.leaf j)) L := by
  intro h
  have hd : Disjoint ({i} : Finset Sym) {i} := h.1.1.2.2
  have hi : i ∈ ({i} : Finset Sym) := Finset.mem_singleton_self i
  exact (Finset.disjoint_left.mp hd) hi hi

/-- Mix also requires distinct leaf occurrences. -/
theorem not_isMixNet_repeatedLeaf (atom : Sym → Atom) (s : Sym → Sign) (i j : Sym)
    (L : Finset (Sym × Sym)) :
    ¬ IsMixNet atom s (.par (.par (.leaf i) (.leaf i)) (.leaf j)) L := by
  intro h
  have hd : Disjoint ({i} : Finset Sym) {i} := h.1.1.2.2
  have hi : i ∈ ({i} : Finset Sym) := Finset.mem_singleton_self i
  exact (Finset.disjoint_left.mp hd) hi hi

/-! ## Sequents -/

namespace Sequent

/-- The leaves of a sequent: those of its formulas. -/
def leaves : List (Formula Sym) → Finset Sym
  | [] => ∅
  | G :: Γ => G.leaves ∪ leaves Γ

@[simp] theorem leaves_nil : leaves ([] : List (Formula Sym)) = ∅ := rfl

@[simp] theorem leaves_cons (G : Formula Sym) (Γ : List (Formula Sym)) :
    leaves (G :: Γ) = G.leaves ∪ leaves Γ := rfl

theorem mem_leaves {a : Sym} : ∀ {Γ : List (Formula Sym)}, a ∈ leaves Γ ↔ ∃ G ∈ Γ, a ∈ G.leaves
  | [] => by simp
  | G :: Γ => by simp [mem_leaves]

theorem leaves_append : ∀ (Γ Δ : List (Formula Sym)), leaves (Γ ++ Δ) = leaves Γ ∪ leaves Δ
  | [], Δ => by simp
  | G :: Γ, Δ => by simp [leaves_append Γ Δ, Finset.union_assoc]

theorem leaves_perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) : leaves Γ = leaves Δ := by
  ext a
  simp only [mem_leaves]
  exact ⟨fun ⟨G, hG, ha⟩ => ⟨G, h.subset hG, ha⟩, fun ⟨G, hG, ha⟩ => ⟨G, h.symm.subset hG, ha⟩⟩

theorem disjoint_leaves_iff {X : Finset Sym} :
    ∀ {Γ : List (Formula Sym)}, Disjoint X (leaves Γ) ↔ ∀ H ∈ Γ, Disjoint X H.leaves
  | [] => by simp
  | H :: Γ => by simp [disjoint_leaves_iff]

/-- The leaves of a sequent are distinct: within each formula and across formulas. -/
def DistinctLeaves (Γ : List (Formula Sym)) : Prop :=
  (∀ G ∈ Γ, G.DistinctLeaves) ∧ Γ.Pairwise fun G H => Disjoint G.leaves H.leaves

theorem distinctLeaves_cons {G : Formula Sym} {Γ : List (Formula Sym)} :
    DistinctLeaves (G :: Γ) ↔
      G.DistinctLeaves ∧ Disjoint G.leaves (leaves Γ) ∧ DistinctLeaves Γ := by
  simp only [DistinctLeaves, List.forall_mem_cons, List.pairwise_cons, disjoint_leaves_iff]
  tauto

theorem distinctLeaves_append {Γ Δ : List (Formula Sym)} :
    DistinctLeaves (Γ ++ Δ) ↔
      DistinctLeaves Γ ∧ DistinctLeaves Δ ∧ Disjoint (leaves Γ) (leaves Δ) := by
  have h : Disjoint (leaves Γ) (leaves Δ) ↔ ∀ G ∈ Γ, ∀ H ∈ Δ, Disjoint G.leaves H.leaves := by
    rw [disjoint_comm, disjoint_leaves_iff]
    exact ⟨fun h G hG H hH => disjoint_leaves_iff.1 (h G hG).symm H hH,
      fun h G hG => (disjoint_leaves_iff.2 fun H hH => h G hG H hH).symm⟩
  simp only [DistinctLeaves, List.forall_mem_append, List.pairwise_append, h]
  tauto

theorem DistinctLeaves.perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) (hΓ : DistinctLeaves Γ) :
    DistinctLeaves Δ :=
  ⟨fun G hG => hΓ.1 G (h.symm.subset hG),
    hΓ.2.perm h fun hGH => hGH.symm⟩

variable (q : Series Sym → Prop) (s : Sym → Sign) (V : Sym → Set (Series Sym))

/-- The tests of a sequent, the par of its formulas: the sums of a test of each formula. -/
def tests : List (Formula Sym) → Set (Series Sym)
  | [] => 0
  | G :: Γ => G.tests q s V + tests Γ

/-- The points of a sequent: the polar of its tests, on its leaves. -/
def points (Γ : List (Formula Sym)) : Set (Series Sym) :=
  polarOn q s ↑(leaves Γ) (tests q s V Γ)

@[simp] theorem tests_nil : tests q s V [] = 0 := rfl

@[simp] theorem tests_cons (G : Formula Sym) (Γ : List (Formula Sym)) :
    tests q s V (G :: Γ) = G.tests q s V + tests q s V Γ := rfl

theorem tests_append : ∀ (Γ Δ : List (Formula Sym)),
    tests q s V (Γ ++ Δ) = tests q s V Γ + tests q s V Δ
  | [], Δ => by simp
  | G :: Γ, Δ => by simp [tests_append Γ Δ, add_assoc]

theorem tests_perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) :
    tests q s V Γ = tests q s V Δ := by
  induction h with
  | nil => rfl
  | cons G _ ih => simp [ih]
  | swap G H Γ => simp [add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem points_perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) :
    points q s V Γ = points q s V Δ := by
  rw [points, points, leaves_perm h, tests_perm q s V h]

variable {q s V}

theorem liesOn_of_mem_tests : ∀ {Γ : List (Formula Sym)} {x : Series Sym},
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
theorem points_singleton (F : Formula Sym) : points q s V [F] = F.points q s V := by
  rw [points, leaves_cons, leaves_nil, Finset.union_empty, tests_cons, tests_nil, add_zero,
    Formula.points_eq_polarOn]

end Sequent

/-! ## Proofs and their linkings -/

/-- **The linking of a proof** (Paper III at main 1bc4e5e9, Section 5.1): `ProofLinking atom s mix Γ
L` says that `L` is the linking given by the axioms of a proof of the sequent `Γ`, built by the
rules axiom, par, tensor, exchange and, if `mix` holds, mix. An axiom `⊢ α*, α` pairs a leaf `i`
of the sign `+` with a leaf `j` of the sign `-` of the same atom. -/
inductive ProofLinking (atom : Sym → Atom) (s : Sym → Sign) (mix : Bool) :
    List (Formula Sym) → Finset (Sym × Sym) → Prop
  | axiomRule {i j : Sym} : s i = .pos → s j = .neg → atom i = atom j →
      ProofLinking atom s mix [.leaf j, .leaf i] {(i, j)}
  | par {G H : Formula Sym} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)} :
      ProofLinking atom s mix (G :: H :: Γ) L → ProofLinking atom s mix (.par G H :: Γ) L
  | tensor {G H : Formula Sym} {Γ Δ : List (Formula Sym)} {L L' : Finset (Sym × Sym)} :
      ProofLinking atom s mix (G :: Γ) L → ProofLinking atom s mix (H :: Δ) L' →
      ProofLinking atom s mix (.tensor G H :: (Γ ++ Δ)) (L ∪ L')
  | exchange {Γ Δ : List (Formula Sym)} {L : Finset (Sym × Sym)} :
      Γ.Perm Δ → ProofLinking atom s mix Γ L → ProofLinking atom s mix Δ L
  | mix {Γ Δ : List (Formula Sym)} {L L' : Finset (Sym × Sym)} : mix = true →
      ProofLinking atom s mix Γ L → ProofLinking atom s mix Δ L' →
      ProofLinking atom s mix (Γ ++ Δ) (L ∪ L')

namespace ProofLinking

variable {atom : Sym → Atom} {s : Sym → Sign} {mix : Bool}

/-- The pairs of the linking of a proof are leaves of its conclusion, with the signs `+` and
`-`, and of the same atom. -/
theorem mem_leaves {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix Γ L) :
    ∀ p ∈ L, p.1 ∈ Sequent.leaves Γ ∧ p.2 ∈ Sequent.leaves Γ ∧ s p.1 = .pos ∧ s p.2 = .neg ∧
      atom p.1 = atom p.2 := by
  induction h with
  | axiomRule hi hj hij =>
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    simp [Formula.leaves, hi, hj, hij]
  | par _ ih =>
    intro p hp
    obtain ⟨h1, h2, h3⟩ := ih p hp
    simp only [Sequent.leaves_cons, Formula.leaves, Finset.mem_union] at h1 h2 ⊢
    exact ⟨by tauto, by tauto, h3⟩
  | tensor _ _ ih ih' =>
    intro p hp
    simp only [Sequent.leaves_cons, Sequent.leaves_append, Formula.leaves,
      Finset.mem_union] at ih ih' ⊢
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨h1, h2, h3⟩ := ih p hp
      exact ⟨by tauto, by tauto, h3⟩
    · obtain ⟨h1, h2, h3⟩ := ih' p hp
      exact ⟨by tauto, by tauto, h3⟩
  | exchange hp _ ih =>
    rw [← Sequent.leaves_perm hp]
    exact ih
  | mix _ _ _ ih ih' =>
    intro p hp
    simp only [Sequent.leaves_append, Finset.mem_union] at ih ih' ⊢
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨h1, h2, h3⟩ := ih p hp
      exact ⟨Or.inl h1, Or.inl h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := ih' p hp
      exact ⟨Or.inr h1, Or.inr h2, h3⟩

/-- The linkings of a proof with disjoint conclusions are disjoint. -/
theorem disjoint_of_disjoint_leaves {Γ Δ : List (Formula Sym)} {L L' : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix Γ L) (h' : ProofLinking atom s mix Δ L')
    (hd : Disjoint (Sequent.leaves Γ) (Sequent.leaves Δ)) : Disjoint L L' :=
  Finset.disjoint_left.2 fun p hp hp' =>
    Finset.disjoint_left.1 hd (h.mem_leaves p hp).1 (h'.mem_leaves p hp').1

/-- The linking of a proof is a linking of the leaves of its conclusion. -/
theorem isLinking {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix Γ L) (hΓ : Sequent.DistinctLeaves Γ) :
    IsLinking atom s (Sequent.leaves Γ) L := by
  refine ⟨fun p hp => (h.mem_leaves p hp).1, fun p hp => (h.mem_leaves p hp).2.1,
    fun p hp => (h.mem_leaves p hp).2.2.1, fun p hp => (h.mem_leaves p hp).2.2.2.1,
    fun p hp => (h.mem_leaves p hp).2.2.2.2, ?_⟩
  -- each leaf is in exactly one pair
  induction h with
  | @axiomRule i j hi hj hij =>
    intro a ha
    refine ⟨(i, j), ⟨Finset.mem_singleton_self _, ?_⟩, fun p hp => Finset.mem_singleton.1 hp.1⟩
    simp only [Sequent.leaves_cons, Sequent.leaves_nil, Formula.leaves, Finset.union_empty,
      Finset.mem_union, Finset.mem_singleton] at ha
    exact ha.elim (fun h => Or.inr h.symm) fun h => Or.inl h.symm
  | @par G H Γ L h₀ ih =>
    intro a ha
    have hΓ' : Sequent.DistinctLeaves (G :: H :: Γ) := by
      obtain ⟨⟨hG, hH, hGH⟩, hd, hΓ⟩ := Sequent.distinctLeaves_cons.1 hΓ
      simp only [Formula.leaves, Finset.disjoint_union_left] at hd
      exact Sequent.distinctLeaves_cons.2 ⟨hG, by
        rw [Sequent.leaves_cons, Finset.disjoint_union_right]; exact ⟨hGH, hd.1⟩,
        Sequent.distinctLeaves_cons.2 ⟨hH, hd.2, hΓ⟩⟩
    refine ih hΓ' a ?_
    simp only [Sequent.leaves_cons, Formula.leaves, Finset.mem_union] at ha ⊢
    tauto
  | @tensor G H Γ Δ L L' h₁ h₂ ih ih' =>
    intro a ha
    obtain ⟨⟨hG, hH, hGH⟩, hd, hΓΔ⟩ := Sequent.distinctLeaves_cons.1 hΓ
    obtain ⟨hΓ', hΔ', hd'⟩ := Sequent.distinctLeaves_append.1 hΓΔ
    simp only [Formula.leaves, Sequent.leaves_append, Finset.disjoint_union_left,
      Finset.disjoint_union_right] at hd
    have hD₁ : Sequent.DistinctLeaves (G :: Γ) := Sequent.distinctLeaves_cons.2 ⟨hG, hd.1.1, hΓ'⟩
    have hD₂ : Sequent.DistinctLeaves (H :: Δ) := Sequent.distinctLeaves_cons.2 ⟨hH, hd.2.2, hΔ'⟩
    have hdisj : Disjoint (Sequent.leaves (G :: Γ)) (Sequent.leaves (H :: Δ)) := by
      simp only [Sequent.leaves_cons, Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hGH, hd.1.2.symm⟩, ⟨hd.2.1, hd'⟩⟩
    have ha' : a ∈ Sequent.leaves (G :: Γ) ∨ a ∈ Sequent.leaves (H :: Δ) := by
      simp only [Sequent.leaves_cons, Sequent.leaves_append, Formula.leaves,
        Finset.mem_union] at ha ⊢
      tauto
    rcases ha' with ha' | ha'
    · obtain ⟨p, ⟨hp, hpa⟩, huniq⟩ := ih hD₁ a ha'
      refine ⟨p, ⟨Finset.mem_union_left _ hp, hpa⟩, fun p' ⟨hp', hpa'⟩ => ?_⟩
      rcases Finset.mem_union.1 hp' with hp' | hp'
      · exact huniq p' ⟨hp', hpa'⟩
      · exfalso
        have hm := h₂.mem_leaves p' hp'
        refine Finset.disjoint_left.1 hdisj ha' ?_
        rcases hpa' with rfl | rfl
        · exact hm.1
        · exact hm.2.1
    · obtain ⟨p, ⟨hp, hpa⟩, huniq⟩ := ih' hD₂ a ha'
      refine ⟨p, ⟨Finset.mem_union_right _ hp, hpa⟩, fun p' ⟨hp', hpa'⟩ => ?_⟩
      rcases Finset.mem_union.1 hp' with hp' | hp'
      · exfalso
        have hm := h₁.mem_leaves p' hp'
        refine Finset.disjoint_left.1 hdisj ?_ ha'
        rcases hpa' with rfl | rfl
        · exact hm.1
        · exact hm.2.1
      · exact huniq p' ⟨hp', hpa'⟩
  | @exchange Γ Δ L hp h₀ ih =>
    intro a ha
    exact ih (hΓ.perm hp.symm) a (by rwa [Sequent.leaves_perm hp])
  | @mix Γ Δ L L' _ h₁ h₂ ih ih' =>
    intro a ha
    obtain ⟨hΓ', hΔ', hd⟩ := Sequent.distinctLeaves_append.1 hΓ
    rw [Sequent.leaves_append, Finset.mem_union] at ha
    rcases ha with ha | ha
    · obtain ⟨p, ⟨hp, hpa⟩, huniq⟩ := ih hΓ' a ha
      refine ⟨p, ⟨Finset.mem_union_left _ hp, hpa⟩, fun p' ⟨hp', hpa'⟩ => ?_⟩
      rcases Finset.mem_union.1 hp' with hp' | hp'
      · exact huniq p' ⟨hp', hpa'⟩
      · exfalso
        have hm := h₂.mem_leaves p' hp'
        refine Finset.disjoint_left.1 hd ha ?_
        rcases hpa' with rfl | rfl
        · exact hm.1
        · exact hm.2.1
    · obtain ⟨p, ⟨hp, hpa⟩, huniq⟩ := ih' hΔ' a ha
      refine ⟨p, ⟨Finset.mem_union_right _ hp, hpa⟩, fun p' ⟨hp', hpa'⟩ => ?_⟩
      rcases Finset.mem_union.1 hp' with hp' | hp'
      · exfalso
        have hm := h₁.mem_leaves p' hp'
        refine Finset.disjoint_left.1 hd ?_ ha
        rcases hpa' with rfl | rfl
        · exact hm.1
        · exact hm.2.1
      · exact huniq p' ⟨hp', hpa'⟩

end ProofLinking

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
theorem ProofLinking.linkingSeries_mem_points (hq : mix = true → AcceptsSums q)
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
mix rule, if the focus accepts sums. Danos and Regnier's theorem, that these linkings are the
proof nets, and Fleury and Retoré's, for mix nets, are cited by the paper and not formalised. -/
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
