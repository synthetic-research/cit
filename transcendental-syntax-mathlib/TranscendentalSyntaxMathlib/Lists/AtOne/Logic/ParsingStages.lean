import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.FormulaSteps
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Linkings
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Multigraphs

/-!
# Parsing stages of a proof net

The invariant of a bottom-up reading of a proof net, the route to sequentialization (every proof
net is the linking of a proof), which is not formalised. A stage
(`ParsingStage atom s F L S μ B link`) has a skeleton `S` whose leaf `a` stands for the
subformula `μ a` of `F`, and boxes `B` of leaves of `S`, each the list of conclusions of a proof
without mix, with the linking `link X`. At every switching of `S`, the incidence multigraph of the
blocks and the boxes (`incidence`) is a tree, in the reading of `Multigraphs`: connected, with
every edge a bridge.

* **Parts** (`partOf`, `partOf_eq`, `Switching.biUnion_blocks`, `Switching.nonempty`): the member
  of a partition that contains a symbol; the blocks of a switching cover the leaves, and every
  formula has a switching.
* **Axiom boxes** (`axiomBoxes`, `axiomLink`, `IsLinking.fst_ne_snd`, `IsLinking.exists_pair`,
  `IsLinking.eq_of_mem`, `IsLinking.disjoint_axiomBoxes`, `IsLinking.partOf_axiomBoxes`,
  `IsLinking.axiomLink_eq`, `eq_of_mem_pair`): the two leaves of each pair of a linking make a
  box, with the pair as its linking, and these boxes are pairwise disjoint.
* **The incidence multigraph of a proof net** (`incidence`, `incidence_verts`, `incidence_edges`,
  `incidence_ends`, `IsProofNet.incidence_isTree`, `Switching.PairJoins.symm`,
  `Switching.Joined.symm`): at every switching, the incidence
  multigraph of the blocks and the axiom boxes is a tree. It subdivides the multigraph of the
  blocks with an edge for each pair, which is a tree by the criterion.
* **Stages** (`ParsingStage`, `IsProofNet.parsingStage`, `ParsingStage.card_boxes`,
  `ParsingStage.proofLinking`): a proof net gives a stage, with the formula as skeleton and the
  axioms as boxes; a stage has one more box than its skeleton has tensors; and at a stage whose
  skeleton is a leaf, the linking is that of a proof of `F` without mix.

No statement of the papers is proved here. What remains for sequentialization is that the steps
of `FormulaSteps` keep stages, and that one of them applies while the skeleton is not a leaf.
`Switching.biUnion_blocks` and `Switching.nonempty` are proved here because the module that has
the same facts imports interpretations, which this one does not need.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Switching`, `Switching.root`, `Switching.blocks`,
`Switching.blocks_leaf`, `Switching.blocks_tensor`, `Switching.blocks_left`,
`Switching.blocks_right`, `Switching.root_mem_blocks`, `Switching.wellFormed`,
`Switching.WellFormed.disjoint` (from `Switchings`); `IsLinking`, `Switching.PairJoins`,
`Switching.Joined`, `IsProofNet`, `ProofLinking` (from `Linkings`); `Formula.tensors`,
`Formula.subst`, `Formula.subst_leaf`, `Formula.card_leaves`, `Switching.card_blocks` (from
`FormulaSteps`); `Multigraph`, `Multigraph.Joins`, `Multigraph.Joins.symm`, `Multigraph.Joined`,
`Multigraph.Joined.symm`, `Multigraph.eraseEdge`, `Multigraph.eraseEdge_edges`,
`Multigraph.eraseEdge_ends`, `Multigraph.IsTree`, `Multigraph.IsTree.card` (from `Multigraphs`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax

universe u v

namespace Switching

/-- **Every formula has a switching**, for instance the one that keeps the left premise at each
par. -/
theorem nonempty {Sym : Type u} : ∀ F : Formula Sym, Nonempty (Switching F)
  | .leaf a => ⟨.leaf a⟩
  | .tensor G H =>
    let ⟨g⟩ := nonempty G
    let ⟨h⟩ := nonempty H
    ⟨.tensor g h⟩
  | .par G H =>
    let ⟨g⟩ := nonempty G
    let ⟨h⟩ := nonempty H
    ⟨.left g h⟩

variable {Sym : Type u} [DecidableEq Sym]

/-- **The blocks of a switching cover the leaves**, and lie among them. -/
theorem biUnion_blocks : ∀ {F : Formula Sym} (w : Switching F), w.blocks.biUnion id = F.leaves
  | _, leaf a => by simp [blocks_leaf, Formula.leaves]
  | _, tensor g h => by
    rw [blocks_tensor, Finset.biUnion_insert, Finset.union_biUnion, Formula.leaves,
      ← biUnion_blocks g, ← biUnion_blocks h, blocks, blocks, Finset.biUnion_insert,
      Finset.biUnion_insert]
    ext x
    simp only [Finset.mem_union, id]
    tauto
  | _, left g h => by
    rw [blocks_left, Finset.union_biUnion, biUnion_blocks g, biUnion_blocks h]
    rfl
  | _, right g h => by
    rw [blocks_right, Finset.union_biUnion, biUnion_blocks g, biUnion_blocks h]
    rfl

variable {F : Formula Sym}

omit [DecidableEq Sym] in
/-- A pair that joins two blocks joins them either way round. -/
theorem PairJoins.symm {p : Sym × Sym} {b b' : Finset Sym} (h : PairJoins p b b') :
    PairJoins p b' b :=
  h.elim (fun h => Or.inr ⟨h.2, h.1⟩) fun h => Or.inl ⟨h.2, h.1⟩

/-- Two blocks joined by the pairs of `L` are joined either way round. -/
theorem Joined.symm {w : Switching F} {L : Finset (Sym × Sym)} {b b' : Finset Sym}
    (h : w.Joined L b b') : w.Joined L b' b := by
  unfold Joined at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hj ih =>
    obtain ⟨h1, h2, p, hp, hpj⟩ := hj
    exact .head ⟨h2, h1, p, hp, hpj.symm⟩ ih

end Switching

variable {Sym : Type u} [DecidableEq Sym]

/-! ## The part that contains a symbol -/

/-- **The part of `P` that contains `y`**: the union of the members of `P` that contain `y`.
When the members are pairwise disjoint, it is the member that contains `y`, if there is one. -/
def partOf (P : Finset (Finset Sym)) (y : Sym) : Finset Sym :=
  (P.filter fun K => y ∈ K).biUnion id

/-- With pairwise disjoint members, the part that contains `y` is the member that contains it. -/
theorem partOf_eq {P : Finset (Finset Sym)} (hP : ∀ K ∈ P, ∀ K' ∈ P, K ≠ K' → Disjoint K K')
    {K : Finset Sym} (hK : K ∈ P) {y : Sym} (hy : y ∈ K) : partOf P y = K := by
  have h : (P.filter fun K' => y ∈ K') = {K} := by
    ext K'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hK', hyK'⟩
      by_contra hne
      exact Finset.disjoint_left.1 (hP K' hK' K hK hne) hyK' hy
    · rintro rfl
      exact ⟨hK, hy⟩
  rw [partOf, h, Finset.singleton_biUnion]
  rfl

/-! ## The boxes of the axioms of a linking -/

/-- The boxes of the axioms of a linking: the two leaves of each pair. -/
def axiomBoxes (L : Finset (Sym × Sym)) : Finset (Finset Sym) :=
  L.image fun p => {p.1, p.2}

/-- The linking of an axiom box: the pairs of `L` whose leaves make up `X`. -/
def axiomLink (L : Finset (Sym × Sym)) (X : Finset Sym) : Finset (Sym × Sym) :=
  L.filter fun p => {p.1, p.2} = X

namespace IsLinking

variable {Atom : Type v} {atom : Sym → Atom} {s : Sym → Sign} {X : Finset Sym}
  {L : Finset (Sym × Sym)}

omit [DecidableEq Sym] in
/-- The two leaves of a pair are distinct, as their signs are. -/
theorem fst_ne_snd (h : IsLinking atom s X L) {p : Sym × Sym} (hp : p ∈ L) : p.1 ≠ p.2 := by
  intro he
  have h1 := h.sign_fst p hp
  rw [he, h.sign_snd p hp] at h1
  cases h1

omit [DecidableEq Sym] in
/-- Every leaf has a pair. -/
theorem exists_pair (h : IsLinking atom s X L) {y : Sym} (hy : y ∈ X) :
    ∃ p ∈ L, p.1 = y ∨ p.2 = y :=
  let ⟨p, ⟨hp, hpy⟩, _⟩ := h.existsUnique y hy
  ⟨p, hp, hpy⟩

omit [DecidableEq Sym] in
/-- Two pairs with a common leaf are equal. -/
theorem eq_of_mem (h : IsLinking atom s X L) {p q : Sym × Sym} (hp : p ∈ L) (hq : q ∈ L)
    {y : Sym} (hyp : p.1 = y ∨ p.2 = y) (hyq : q.1 = y ∨ q.2 = y) : p = q := by
  have hy : y ∈ X := hyp.elim (fun e => e ▸ h.fst_mem p hp) fun e => e ▸ h.snd_mem p hp
  obtain ⟨r, _, hr⟩ := h.existsUnique y hy
  exact (hr p ⟨hp, hyp⟩).trans (hr q ⟨hq, hyq⟩).symm

/-- The axiom boxes are pairwise disjoint. -/
theorem disjoint_axiomBoxes (h : IsLinking atom s X L) :
    ∀ Y ∈ axiomBoxes L, ∀ Y' ∈ axiomBoxes L, Y ≠ Y' → Disjoint Y Y' := by
  simp only [axiomBoxes, Finset.mem_image]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
  refine Finset.disjoint_left.2 fun z hzp hzq => hne ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzp hzq
  rw [h.eq_of_mem hp hq (hzp.elim (fun e => Or.inl e.symm) fun e => Or.inr e.symm)
    (hzq.elim (fun e => Or.inl e.symm) fun e => Or.inr e.symm)]

/-- The box of a leaf is the box of its pair. -/
theorem partOf_axiomBoxes (h : IsLinking atom s X L) {p : Sym × Sym} (hp : p ∈ L) {y : Sym}
    (hy : p.1 = y ∨ p.2 = y) : partOf (axiomBoxes L) y = {p.1, p.2} :=
  partOf_eq h.disjoint_axiomBoxes (Finset.mem_image_of_mem _ hp)
    (by rcases hy with rfl | rfl <;> simp)

/-- The linking of the box of a pair is that pair. -/
theorem axiomLink_eq (h : IsLinking atom s X L) {p : Sym × Sym} (hp : p ∈ L) :
    axiomLink L {p.1, p.2} = {p} := by
  ext q
  simp only [axiomLink, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hqp⟩
    have h1 : p.1 ∈ ({q.1, q.2} : Finset Sym) := by rw [hqp]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact h.eq_of_mem hq hp (h1.elim (fun e => Or.inl e.symm) fun e => Or.inr e.symm) (Or.inl rfl)
  · rintro rfl
    exact ⟨hp, rfl⟩

end IsLinking

/-! ## The incidence multigraph of the blocks and the boxes -/

/-- **The incidence multigraph** of the blocks of a switching `w` of `S` and the boxes `B`: a
vertex for each block (on the left) and each box (on the right), and for each leaf `y` of `S` an
edge from the block of `y` to the box of `y`. -/
def incidence {S : Formula Sym} (w : Switching S) (B : Finset (Finset Sym)) :
    Multigraph (Finset Sym ⊕ Finset Sym) Sym where
  verts := w.blocks.disjSum B
  edges := S.leaves
  ends y := (.inl (partOf w.blocks y), .inr (partOf B y))

@[simp] theorem incidence_verts {S : Formula Sym} (w : Switching S) (B : Finset (Finset Sym)) :
    (incidence w B).verts = w.blocks.disjSum B := rfl

@[simp] theorem incidence_edges {S : Formula Sym} (w : Switching S) (B : Finset (Finset Sym)) :
    (incidence w B).edges = S.leaves := rfl

@[simp] theorem incidence_ends {S : Formula Sym} (w : Switching S) (B : Finset (Finset Sym))
    (y : Sym) : (incidence w B).ends y = (.inl (partOf w.blocks y), .inr (partOf B y)) := rfl

omit [DecidableEq Sym] in
/-- Of two symbols `a` and `b`, at most one differs from a third symbol `y` that is one of them. -/
theorem eq_of_mem_pair {a b x y z : Sym} (hy : y = a ∨ y = b) (hx : x = a ∨ x = b)
    (hz : z = a ∨ z = b) (hxy : x ≠ y) (hzy : z ≠ y) : x = z := by
  rcases hy with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hxy | exact absurd rfl hzy

variable {Atom : Type v} {atom : Sym → Atom} {s : Sym → Sign}

/-- **The incidence multigraph of a proof net is a tree**: at every switching, the multigraph
of the blocks and the axiom boxes, with an edge for each leaf, is a tree. It subdivides the
multigraph of the blocks with an edge for each pair, which is a tree by the criterion. -/
theorem IsProofNet.incidence_isTree {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsProofNet atom s F L) (w : Switching F) : (incidence w (axiomBoxes L)).IsTree := by
  obtain ⟨hF, hL, hw⟩ := h
  obtain ⟨hconn, hacyc⟩ := hw w
  have hW := Switching.wellFormed w hF
  have hblock : ∀ y ∈ F.leaves, y ∈ partOf w.blocks y ∧ partOf w.blocks y ∈ w.blocks := by
    intro y hy
    rw [← Switching.biUnion_blocks w, Finset.mem_biUnion] at hy
    obtain ⟨K, hK, hyK⟩ := hy
    rw [partOf_eq hW.disjoint hK hyK]
    exact ⟨hyK, hK⟩
  have hp1 : ∀ p ∈ L, p.1 ∈ F.leaves := hL.fst_mem
  have hp2 : ∀ p ∈ L, p.2 ∈ F.leaves := hL.snd_mem
  -- the two edges of an axiom box
  have hj1 : ∀ p ∈ L, (incidence w (axiomBoxes L)).Joins (.inl (partOf w.blocks p.1))
      (.inr {p.1, p.2}) := fun p hp =>
    ⟨p.1, hp1 p hp, Or.inl (by rw [incidence_ends, hL.partOf_axiomBoxes hp (Or.inl rfl)])⟩
  have hj2 : ∀ p ∈ L, (incidence w (axiomBoxes L)).Joins (.inl (partOf w.blocks p.2))
      (.inr {p.1, p.2}) := fun p hp =>
    ⟨p.2, hp2 p hp, Or.inl (by rw [incidence_ends, hL.partOf_axiomBoxes hp (Or.inr rfl)])⟩
  refine ⟨?_, ?_, ?_⟩
  · -- the ends are vertices
    intro y hy
    obtain ⟨p, hp, hpy⟩ := hL.exists_pair hy
    simp only [incidence_ends, incidence_verts, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
    exact ⟨(hblock y hy).2, by
      rw [hL.partOf_axiomBoxes hp hpy]; exact Finset.mem_image_of_mem _ hp⟩
  · -- connected: blocks are joined through the axiom boxes, and every box has a block
    have hlift : ∀ K K', w.Joined L K K' →
        (incidence w (axiomBoxes L)).Joined (.inl K) (.inl K') := by
      intro K K' hKK'
      unfold Switching.Joined at hKK'
      induction hKK' with
      | refl => exact .refl
      | tail _ hj ih =>
        obtain ⟨hK₁, hK₂, p, hp, hpj⟩ := hj
        have j1 := hj1 p hp
        have j2 := hj2 p hp
        rcases hpj with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · rw [partOf_eq hW.disjoint hK₁ h1] at j1
          rw [partOf_eq hW.disjoint hK₂ h2] at j2
          exact (ih.tail j1).tail j2.symm
        · rw [partOf_eq hW.disjoint hK₁ h2] at j2
          rw [partOf_eq hW.disjoint hK₂ h1] at j1
          exact (ih.tail j2).tail j1.symm
    have hbase : ∀ v ∈ (incidence w (axiomBoxes L)).verts, ∃ K ∈ w.blocks,
        (incidence w (axiomBoxes L)).Joined v (.inl K) := by
      intro v hv
      rcases v with K | Y
      · exact ⟨K, Finset.inl_mem_disjSum.1 hv, .refl⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.inr_mem_disjSum.1 hv)
        exact ⟨_, (hblock p.1 (hp1 p hp)).2, Relation.ReflTransGen.single (hj1 p hp).symm⟩
    intro u hu v hv
    obtain ⟨K, hK, huK⟩ := hbase u hu
    obtain ⟨K', hK', hvK'⟩ := hbase v hv
    exact (huK.trans (hlift K K' (hconn K hK K' hK'))).trans hvK'.symm
  · -- every edge is a bridge: a path around the edge `y` projects to a path of blocks around
    -- the pair of `y`
    intro y hy
    obtain ⟨p, hp, hpy⟩ := hL.exists_pair hy
    let J : Finset Sym → Prop := fun K => w.Joined (L.erase p) (partOf w.blocks y) K
    let Inv : Finset Sym ⊕ Finset Sym → Prop := Sum.elim J
      fun Y => ∀ z ∈ Y, z ≠ y → z ∈ F.leaves → J (partOf w.blocks z)
    have key : ∀ v, ((incidence w (axiomBoxes L)).eraseEdge y).Joined
        (.inl (partOf w.blocks y)) v → Inv v := by
      intro v hv
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hj ih =>
        obtain ⟨e, he, hends⟩ := hj
        simp only [Multigraph.eraseEdge_edges, Finset.mem_erase] at he
        obtain ⟨hey, he⟩ := he
        obtain ⟨q, hq, hqe⟩ := hL.exists_pair he
        simp only [Multigraph.eraseEdge_ends, incidence_ends, hL.partOf_axiomBoxes hq hqe,
          Prod.mk.injEq] at hends
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · -- from the block of `e` to the box of its pair
          intro z hz hzy hzF
          have ih' : J (partOf w.blocks e) := ih
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          by_cases hqp : q = p
          · subst hqp
            have hze : z = e := eq_of_mem_pair (hpy.elim (fun h => Or.inl h.symm)
              fun h => Or.inr h.symm) hz (hqe.elim (fun h => Or.inl h.symm)
              fun h => Or.inr h.symm) hzy hey
            rw [hze]
            exact ih'
          · by_cases hze : z = e
            · rw [hze]
              exact ih'
            refine ih'.tail ⟨(hblock e he).2, (hblock z hzF).2, q,
              Finset.mem_erase.2 ⟨hqp, hq⟩, ?_⟩
            rcases hqe with rfl | rfl <;> rcases hz with rfl | rfl
            · exact absurd rfl hze
            · exact Or.inl ⟨(hblock _ he).1, (hblock _ hzF).1⟩
            · exact Or.inr ⟨(hblock _ he).1, (hblock _ hzF).1⟩
            · exact absurd rfl hze
        · -- from the box of the pair of `e` to the block of `e`
          exact ih e (by rcases hqe with rfl | rfl <;> simp) hey he
    intro hpath
    have hend := key _ hpath
    simp only [incidence_ends] at hend
    rw [hL.partOf_axiomBoxes hp hpy] at hend
    have hne := hL.fst_ne_snd hp
    rcases hpy with rfl | rfl
    · have h2 := hend p.2 (by simp) hne.symm (hp2 p hp)
      exact hacyc p hp _ (hblock _ hy).2 _ (hblock _ (hp2 p hp)).2 (hblock _ hy).1
        (hblock _ (hp2 p hp)).1 h2
    · have h1 := hend p.1 (by simp) hne (hp1 p hp)
      exact hacyc p hp _ (hblock _ (hp1 p hp)).2 _ (hblock _ hy).2 (hblock _ (hp1 p hp)).1
        (hblock _ hy).1 h1.symm

/-! ## Stages -/

/-- **A stage of the parsing** of a linking `L` of `F`. The skeleton `S` has distinct leaves;
its leaf `a` stands for the formula `μ a`, so that `S.subst μ = F`. The boxes `B` are nonempty,
pairwise disjoint, and cover the leaves of `S`. Each box lists the conclusions of a proof
without mix, with the linking `link X`, and these linkings make up `L`. At every switching of
`S`, the incidence multigraph of the blocks and the boxes is a tree. -/
structure ParsingStage (atom : Sym → Atom) (s : Sym → Sign) (F : Formula Sym)
    (L : Finset (Sym × Sym)) (S : Formula Sym) (μ : Sym → Formula Sym)
    (B : Finset (Finset Sym)) (link : Finset Sym → Finset (Sym × Sym)) : Prop where
  subst_eq : S.subst μ = F
  distinctLeaves : S.DistinctLeaves
  nonempty : ∀ X ∈ B, X.Nonempty
  disjoint : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → Disjoint X Y
  cover : B.biUnion id = S.leaves
  proof : ∀ X ∈ B, ∃ l : List Sym, l.Nodup ∧ l.toFinset = X ∧
    ProofLinking atom s false (l.map μ) (link X)
  linking_eq : L = B.biUnion link
  tree : ∀ w : Switching S, (incidence w B).IsTree

/-- **The first stage of a proof net**: the skeleton is the formula, and the boxes are the
axioms. -/
theorem IsProofNet.parsingStage {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsProofNet atom s F L) :
    ParsingStage atom s F L F .leaf (axiomBoxes L) (axiomLink L) := by
  have hL := h.2.1
  refine ⟨Formula.subst_leaf F, h.1, ?_, hL.disjoint_axiomBoxes, ?_, ?_, ?_,
    h.incidence_isTree⟩
  · simp only [axiomBoxes, Finset.mem_image]
    rintro _ ⟨p, _, rfl⟩
    exact Finset.insert_nonempty _ _
  · ext y
    simp only [Finset.mem_biUnion, axiomBoxes, Finset.mem_image, id]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hL.fst_mem p hp
      · exact hL.snd_mem p hp
    · intro hy
      obtain ⟨p, hp, hpy⟩ := hL.exists_pair hy
      exact ⟨_, ⟨p, hp, rfl⟩, by rcases hpy with rfl | rfl <;> simp⟩
  · simp only [axiomBoxes, Finset.mem_image]
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨[p.2, p.1], ?_, ?_, ?_⟩
    · simp [(hL.fst_ne_snd hp).symm]
    · rw [List.toFinset_cons, List.toFinset_cons, List.toFinset_nil, Finset.pair_comm]
      rfl
    · rw [hL.axiomLink_eq hp]
      exact .axiomRule (hL.sign_fst p hp) (hL.sign_snd p hp) (hL.atom_eq p hp)
  · ext q
    simp only [Finset.mem_biUnion, axiomBoxes, Finset.mem_image, axiomLink, Finset.mem_filter]
    constructor
    · intro hq
      exact ⟨_, ⟨q, hq, rfl⟩, hq, rfl⟩
    · rintro ⟨_, _, hq, _⟩
      exact hq

/-- **The number of boxes**: a stage has one more box than its skeleton has tensors. The
incidence multigraph of a switching is a tree, with an edge for each of the `t + p + 1` leaves
and a vertex for each of the `p + 1` blocks and each box. -/
theorem ParsingStage.card_boxes {F : Formula Sym} {L : Finset (Sym × Sym)} {S : Formula Sym}
    {μ : Sym → Formula Sym} {B : Finset (Finset Sym)} {link : Finset Sym → Finset (Sym × Sym)}
    (hσ : ParsingStage atom s F L S μ B link) : B.card = S.tensors + 1 := by
  obtain ⟨w⟩ := Switching.nonempty S
  have hne : (incidence w B).verts.Nonempty :=
    ⟨.inl w.root, Finset.inl_mem_disjSum.2 w.root_mem_blocks⟩
  have hcard := (hσ.tree w).card hne
  rw [incidence_edges, incidence_verts, Finset.card_disjSum,
    Formula.card_leaves hσ.distinctLeaves, Switching.card_blocks w hσ.distinctLeaves] at hcard
  omega

/-- **The last stage**: when the skeleton is a leaf, there is one box, and `L` is the linking
of a proof of `F` without mix. -/
theorem ParsingStage.proofLinking {F : Formula Sym} {L : Finset (Sym × Sym)} {r : Sym}
    {μ : Sym → Formula Sym} {B : Finset (Finset Sym)} {link : Finset Sym → Finset (Sym × Sym)}
    (hσ : ParsingStage atom s F L (.leaf r) μ B link) : ProofLinking atom s false [F] L := by
  have hcard := hσ.card_boxes
  rw [Formula.tensors] at hcard
  obtain ⟨X, hX⟩ := Finset.card_eq_one.1 hcard
  have hXr : X = {r} := by
    have h := hσ.cover
    rw [hX, Finset.singleton_biUnion] at h
    exact h
  obtain ⟨l, hl, hlX, hp⟩ := hσ.proof X (by rw [hX]; exact Finset.mem_singleton_self X)
  have hlr : l = [r] := by
    rw [hXr] at hlX
    match l, hl, hlX with
    | [], _, h => exact absurd h.symm (Finset.singleton_nonempty r).ne_empty
    | [x], _, h =>
      have hx : x ∈ ({r} : Finset Sym) := h ▸ by simp
      rw [Finset.mem_singleton.1 hx]
    | x :: y :: t, hl, h =>
      have hx : x ∈ ({r} : Finset Sym) := h ▸ by simp
      have hy : y ∈ ({r} : Finset Sym) := h ▸ by simp
      rw [Finset.mem_singleton] at hx hy
      exact absurd (List.mem_cons_self ..) (hx.trans hy.symm ▸ (List.nodup_cons.1 hl).1)
  have hF : μ r = F := hσ.subst_eq
  rw [hσ.linking_eq, hX, Finset.singleton_biUnion, ← hF]
  rw [hlr] at hp
  exact hp

end Contraction.AtOne
