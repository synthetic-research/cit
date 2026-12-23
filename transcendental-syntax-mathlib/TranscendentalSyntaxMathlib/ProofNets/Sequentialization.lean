import TranscendentalSyntaxMathlib.ProofNets.StageSteps

/-!
# Sequentialization

Danos and Regnier's theorem in the direction of sequentialization: every proof net is the linking
of a proof without mix (`IsProofNet.proofLinking`). Paper III (Logic) at main 01d262a2 cites the
theorem in Section 5, in the paragraph "Formulas and proofs" before Section 5.1, with the
definition of proof nets (label `def:nets`), and uses it in the proof of Lemma 5.3 (LOG-048, proof
nets are uniform). The other direction, that the linking of a proof without mix is a proof net,
is `ProofLinking.isProofNet` in `NetsOfProofs.lean`, which states the theorem as an equivalence
(`isProofNet_iff_proofLinking`). Fleury and Retoré's theorem, for mix nets, is
`IsMixNet.proofLinking` in `MixNets.lean`, proved there from the cherry lemma (`cherryLemma` in
`Graphs/FlippableCherries.lean`).

The proof uses Danos's parsing criterion, presented as a parsing procedure by Guerrini.
See P.-L. Curien, [Introduction to linear logic and ludics, Part II][curien], §1, Definition 1.8,
Lemma 1.9 and Propositions 1.10–1.11, for the contractions, preservation of the switching
criterion and the argument that switches away from a class.

Here each box carries a proof and its linking. The incidence graph of blocks and boxes is a tree.
To find a step, we use the fact that there is one more box than there are tensors
(`ParsingStage.card_boxes`) in place of the maximal path in Curien's Proposition 1.10.

The net gives a first stage (`IsProofNet.parsingStage`). Each step of `StageSteps` removes one
connective of the skeleton. A step applies until the skeleton is a leaf, where the stage gives
the proof (`ParsingStage.proofLinking`).

[curien]: https://curien.galene.org/ECI2023/ll-LL-ludintroII.pdf#page=5

* **A step always applies** (`ParsingStage.exists_next`, `Formula.leafSymbol`,
  `Formula.mem_leafSymbol`, `Formula.tensorChildren`, `Formula.card_tensorChildren_le`,
  `Switching.awayFrom`, `Switching.singleton_mem_others_awayFrom`). A tensor of two leaves has
  them in two boxes, as otherwise its two edges would join one block to one box; then the tensor
  step applies. Without one, each tensor has at most one premise that is a leaf, and there is one
  more box than tensors, so some box holds no such premise; a par whose two premises are leaves in
  that box gives a par step. Without one, the switching away from the box makes each of its
  leaves a block by itself, so the box and these blocks are a whole component of the incidence
  multigraph, which is connected. Then every leaf lies in the box, and so do the two leaves of the
  par of two leaves that the skeleton has, a contradiction.
* **The theorem** (`ParsingStage.proofLinking_of_le`, `IsProofNet.proofLinking`): by induction on
  the number of connectives of the skeleton.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`, `Switching`,
`Switching.root`, `Switching.others`, `Switching.blocks`, `Switching.mem_blocks_of_mem_others`,
`Switching.leftmost`, `Switching.wellFormed`, `Switching.WellFormed.disjoint`
(from `Switchings`); `IsProofNet`,
`ProofLinking` (from `Linkings`); `Formula.tensors`, `Formula.pars`, `Formula.Subterm`,
`Formula.Subterm.exists_block`, `Formula.Subterm.leaves_subset`, `Formula.ReplaceAt.of_subterm`,
`Formula.TensorStep`, `Formula.TensorStep.mem_leaves`, `Formula.TensorStep.ne`,
`Formula.TensorStep.counts`, `Formula.ParStep`, `Formula.ParStep.counts`, `Formula.exists_ready`
(from `FormulaSteps`); `Multigraph.Joined`, `Multigraph.eraseEdge_edges`,
`Multigraph.eraseEdge_ends`, `Multigraph.IsTree.bridge`, `Multigraph.IsTree.connected`
(from `Multigraphs`); `partOf`, `partOf_eq`, `incidence`, `incidence_edges`, `incidence_ends`,
`ParsingStage`, `ParsingStage.distinctLeaves`, `ParsingStage.disjoint`,
`ParsingStage.cover`, `ParsingStage.tree`, `ParsingStage.card_boxes`, `ParsingStage.proofLinking`,
`IsProofNet.parsingStage` (from `ParsingStages`); `ParsingStage.tensorStep`, `ParsingStage.parStep`,
`ParsingStage.mem_partOf_boxes`, `Switching.mem_partOf_blocks` (from `StageSteps`).
-/

namespace TranscendentalSyntax.ProofNets

open TranscendentalSyntax.Graphs

universe u v

variable {Sym : Type u} [DecidableEq Sym]

namespace Formula

/-- The symbol of a formula that is a leaf, as a set: `{a}` for the leaf `a`, and empty for a
tensor or a par. -/
def leafSymbol : Formula Sym → Finset Sym
  | leaf a => {a}
  | tensor _ _ => ∅
  | par _ _ => ∅

omit [DecidableEq Sym] in
theorem mem_leafSymbol {G : Formula Sym} {c : Sym} : c ∈ G.leafSymbol ↔ G = leaf c := by
  cases G with
  | leaf a =>
    rw [leafSymbol, Finset.mem_singleton, leaf.injEq]
    exact eq_comm
  | tensor _ _ => simp [leafSymbol]
  | par _ _ => simp [leafSymbol]

/-- **The premises of tensors that are leaves.** -/
def tensorChildren : Formula Sym → Finset Sym
  | leaf _ => ∅
  | tensor G H => G.leafSymbol ∪ H.leafSymbol ∪ (G.tensorChildren ∪ H.tensorChildren)
  | par G H => G.tensorChildren ∪ H.tensorChildren

/-- **Without a tensor of two leaves, there are at most as many premises of tensors that are
leaves as there are tensors**: each tensor has at most one. -/
theorem card_tensorChildren_le : ∀ {S : Formula Sym},
    (∀ a b, ¬ Subterm (tensor (leaf a) (leaf b)) S) → S.tensorChildren.card ≤ S.tensors
  | leaf _, _ => by simp [tensorChildren]
  | tensor G H, h => by
    have hG := card_tensorChildren_le (S := G) fun a b hs => h a b (.tensorLeft H hs)
    have hH := card_tensorChildren_le (S := H) fun a b hs => h a b (.tensorRight G hs)
    have h1 : (G.leafSymbol ∪ H.leafSymbol).card ≤ 1 := by
      cases G with
      | leaf a =>
        cases H with
        | leaf b => exact absurd .refl (h a b)
        | tensor _ _ => simp [leafSymbol]
        | par _ _ => simp [leafSymbol]
      | tensor _ _ => cases H <;> simp [leafSymbol]
      | par _ _ => cases H <;> simp [leafSymbol]
    have h2 := Finset.card_union_le (G.leafSymbol ∪ H.leafSymbol)
      (G.tensorChildren ∪ H.tensorChildren)
    have h3 := Finset.card_union_le G.tensorChildren H.tensorChildren
    rw [tensorChildren, tensors]
    omega
  | par G H, h => by
    have hG := card_tensorChildren_le (S := G) fun a b hs => h a b (.parLeft H hs)
    have hH := card_tensorChildren_le (S := H) fun a b hs => h a b (.parRight G hs)
    have h3 := Finset.card_union_le G.tensorChildren H.tensorChildren
    rw [tensorChildren, tensors]
    omega

end Formula

namespace Switching

/-- **The switching away from `X`**: at each par whose left premise is a leaf in `X`, it keeps
the right premise, and it keeps the left premise at every other par. -/
def awayFrom (X : Finset Sym) : (S : Formula Sym) → Switching S
  | .leaf a => .leaf a
  | .tensor G H => .tensor (awayFrom X G) (awayFrom X H)
  | .par G H => if (G.leafSymbol ∩ X).Nonempty then .right (awayFrom X G) (awayFrom X H)
      else .left (awayFrom X G) (awayFrom X H)

/-- **A leaf in `X` that is not a premise of a tensor is a block by itself** in the switching
away from `X`, and not the root, when no par has its two premises leaves in `X`. -/
theorem singleton_mem_others_awayFrom {X : Finset Sym} {x : Sym} (hx : x ∈ X) :
    ∀ {S : Formula Sym}, x ∈ S.leaves → S ≠ .leaf x → x ∉ S.tensorChildren →
      (∀ c d, Formula.Subterm (.par (.leaf c) (.leaf d)) S → ¬ (c ∈ X ∧ d ∈ X)) →
      {x} ∈ (awayFrom X S).others
  | .leaf a, hxS, hne, _, _ => by
    rw [Formula.leaves, Finset.mem_singleton] at hxS
    exact absurd (by rw [hxS]) hne
  | .tensor G H, hxS, _, ht, hp => by
    simp only [Formula.tensorChildren, Finset.mem_union, not_or] at ht
    rw [awayFrom, others]
    rcases Finset.mem_union.1 hxS with hxG | hxH
    · refine Finset.mem_union_left _ (singleton_mem_others_awayFrom hx hxG (fun e => ?_) ht.2.1
        fun c d hs => hp c d (.tensorLeft H hs))
      exact ht.1.1 (Formula.mem_leafSymbol.2 e)
    · refine Finset.mem_union_right _ (singleton_mem_others_awayFrom hx hxH (fun e => ?_) ht.2.2
        fun c d hs => hp c d (.tensorRight G hs))
      exact ht.1.2 (Formula.mem_leafSymbol.2 e)
  | .par G H, hxS, _, ht, hp => by
    simp only [Formula.tensorChildren, Finset.mem_union, not_or] at ht
    rcases Finset.mem_union.1 hxS with hxG | hxH
    · by_cases hGx : G = .leaf x
      · subst hGx
        rw [awayFrom, ite_eq_left ⟨x, Finset.mem_inter.2 ⟨Finset.mem_singleton_self x, hx⟩⟩]
        simp [others, root, awayFrom]
      · have ih := singleton_mem_others_awayFrom hx hxG hGx ht.1
          fun c d hs => hp c d (.parLeft H hs)
        rw [awayFrom]
        split_ifs <;> simp [others, ih]
    · by_cases hHx : H = .leaf x
      · subst hHx
        have hG : ¬ (G.leafSymbol ∩ X).Nonempty := by
          rintro ⟨c, hc⟩
          obtain ⟨hcG, hcX⟩ := Finset.mem_inter.1 hc
          rw [Formula.mem_leafSymbol] at hcG
          subst hcG
          exact hp c x .refl ⟨hcX, hx⟩
        rw [awayFrom, ite_eq_right hG]
        simp [others, root, awayFrom]
      · have ih := singleton_mem_others_awayFrom hx hxH hHx ht.2
          fun c d hs => hp c d (.parRight G hs)
        rw [awayFrom]
        split_ifs <;> simp [others, ih]

end Switching

namespace ParsingStage

variable {Atom : Type v} {atom : Sym → Atom} {s : Sym → Sign} {F : Formula Sym}
  {L : Finset (Sym × Sym)} {S : Formula Sym} {μ : Sym → Formula Sym}
  {B : Finset (Finset Sym)} {link : Finset Sym → Finset (Sym × Sym)}

/-- **A step always applies** at a stage whose skeleton is not a leaf. A tensor of two leaves has
them in two boxes, as two edges from one block to one box would make a cycle; then the tensor
step applies. Without a tensor of two leaves, the stage has more boxes than there are premises
of tensors that are leaves, so some box `X` holds none. A par with its two premises leaves in `X`
gives a par step. Without one, the switching away from `X` makes each leaf of `X` a block by
itself, so `X` and these blocks are a whole component: every leaf lies in `X`, and the par of two
leaves that the skeleton has is one. -/
theorem exists_next (hσ : ParsingStage atom s F L S μ B link) (hS : ∀ c, S ≠ .leaf c) :
    ∃ (S' : Formula Sym) (μ' : Sym → Formula Sym) (B' : Finset (Finset Sym))
      (link' : Finset Sym → Finset (Sym × Sym)),
      ParsingStage atom s F L S' μ' B' link' ∧ S'.tensors + S'.pars < S.tensors + S.pars := by
  have hD := hσ.distinctLeaves
  by_cases hT : ∃ a b, Formula.Subterm (.tensor (.leaf a) (.leaf b)) S
  · -- a tensor of two leaves: the leaves lie in two boxes, and the tensor step applies
    obtain ⟨a, b, hab⟩ := hT
    obtain ⟨S', h⟩ := Formula.ReplaceAt.of_subterm (.leaf a) hab
    have h : Formula.TensorStep a b S S' := h
    obtain ⟨haX, hX⟩ := hσ.mem_partOf_boxes (h.mem_leaves).1
    obtain ⟨hbY, hY⟩ := hσ.mem_partOf_boxes (h.mem_leaves).2
    by_cases hXY : partOf B a = partOf B b
    · exfalso
      obtain ⟨w⟩ : Nonempty (Switching S) := ⟨Switching.leftmost S⟩
      obtain ⟨K, hK, haK, hbK⟩ := hab.exists_block w
      have hW := Switching.wellFormed w hD
      apply (hσ.tree w).bridge a (h.mem_leaves).1
      refine Relation.ReflTransGen.single ⟨b, ?_, Or.inl ?_⟩
      · rw [Multigraph.eraseEdge_edges, incidence_edges]
        exact Finset.mem_erase.2 ⟨(h.ne hD).symm, (h.mem_leaves).2⟩
      · rw [Multigraph.eraseEdge_ends, incidence_ends, incidence_ends,
          partOf_eq hW.disjoint hK haK, partOf_eq hW.disjoint hK hbK, hXY]
    · refine ⟨S', _, _, _, hσ.tensorStep h hX hY haX hbY hXY, ?_⟩
      have := h.counts
      omega
  · -- no tensor of two leaves: some box holds no premise of a tensor
    have hT' : ∀ a b, ¬ Formula.Subterm (.tensor (.leaf a) (.leaf b)) S := fun a b h =>
      hT ⟨a, b, h⟩
    obtain ⟨X, hX, hpure⟩ : ∃ X ∈ B, ∀ x ∈ X, x ∉ S.tensorChildren := by
      have hlt : (S.tensorChildren.image (partOf B)).card < B.card := by
        rw [hσ.card_boxes]
        exact Finset.card_image_le.trans_lt (Nat.lt_succ_of_le (Formula.card_tensorChildren_le hT'))
      obtain ⟨X, hX, hXn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨X, hX, fun x hx hxt => hXn (Finset.mem_image.2 ⟨x, hxt, partOf_eq hσ.disjoint hX hx⟩)⟩
    have hXS : X ⊆ S.leaves := fun x hx => by
      rw [← hσ.cover]
      exact Finset.mem_biUnion.2 ⟨X, hX, hx⟩
    by_cases hP : ∃ c d, Formula.Subterm (.par (.leaf c) (.leaf d)) S ∧ c ∈ X ∧ d ∈ X
    · -- a par with its two premises leaves in `X`: the par step applies
      obtain ⟨c, d, hcd, hc, hd⟩ := hP
      obtain ⟨S', h⟩ := Formula.ReplaceAt.of_subterm (.leaf c) hcd
      have h : Formula.ParStep c d S S' := h
      refine ⟨S', _, _, _, hσ.parStep h hX hc hd, ?_⟩
      have := h.counts
      omega
    · -- otherwise `X` and the blocks of its leaves are a whole component
      exfalso
      have hP' : ∀ c d, Formula.Subterm (.par (.leaf c) (.leaf d)) S → ¬ (c ∈ X ∧ d ∈ X) :=
        fun c d h hcd => hP ⟨c, d, h, hcd⟩
      have hW := Switching.wellFormed (Switching.awayFrom X S) hD
      have hsingle : ∀ x ∈ X, {x} ∈ (Switching.awayFrom X S).blocks := fun x hx =>
        Switching.mem_blocks_of_mem_others _ (Switching.singleton_mem_others_awayFrom hx
          (hXS hx) (hS x) (hpure x hx) hP')
      have hcomp : ∀ v, (incidence (Switching.awayFrom X S) B).Joined (.inr X) v →
          v = .inr X ∨ ∃ x ∈ X, v = .inl {x} := by
        intro v hv
        induction hv with
        | refl => exact Or.inl rfl
        | tail _ hj ih =>
          obtain ⟨e, he, hends⟩ := hj
          rw [incidence_edges] at he
          rw [incidence_ends] at hends
          rcases ih with rfl | ⟨x, hx, rfl⟩
          · rcases hends with hends | hends
            · simp at hends
            · simp only [Prod.mk.injEq, Sum.inr.injEq] at hends
              obtain ⟨rfl, hBe⟩ := hends
              have heX : e ∈ X := hBe ▸ (hσ.mem_partOf_boxes he).1
              exact Or.inr ⟨e, heX, by
                rw [partOf_eq hW.disjoint (hsingle e heX) (Finset.mem_singleton_self e)]⟩
          · rcases hends with hends | hends
            · simp only [Prod.mk.injEq, Sum.inl.injEq] at hends
              obtain ⟨hKe, rfl⟩ := hends
              have hex : e = x := Finset.mem_singleton.1
                (hKe ▸ ((Switching.awayFrom X S).mem_partOf_blocks hD he).1)
              exact Or.inl (by rw [partOf_eq hσ.disjoint hX (by rw [hex]; exact hx)])
            · simp at hends
      have hall : S.leaves ⊆ X := by
        intro y hy
        obtain ⟨hyK, hK⟩ := (Switching.awayFrom X S).mem_partOf_blocks hD hy
        rcases hcomp _ ((hσ.tree _).connected _ (Finset.inr_mem_disjSum.2 hX) _
          (Finset.inl_mem_disjSum.2 hK)) with h | ⟨x, hx, h⟩
        · simp at h
        · rw [Sum.inl.injEq] at h
          rw [h, Finset.mem_singleton] at hyK
          rw [hyK]
          exact hx
      obtain ⟨c, d, hcd | hcd⟩ := Formula.exists_ready hS
      · exact hT' c d hcd
      · exact hP' c d hcd ⟨hall (hcd.leaves_subset (by simp [Formula.leaves])),
          hall (hcd.leaves_subset (by simp [Formula.leaves]))⟩

/-- Every stage with at most `n` connectives in its skeleton gives a proof of `F` with the
linking `L`. -/
theorem proofLinking_of_le (n : ℕ) : ∀ {S : Formula Sym} {μ : Sym → Formula Sym}
    {B : Finset (Finset Sym)} {link : Finset Sym → Finset (Sym × Sym)},
    S.tensors + S.pars ≤ n → ParsingStage atom s F L S μ B link →
      ProofLinking atom s false [F] L := by
  induction n with
  | zero =>
    intro S μ B link hn hσ
    by_cases hS : ∀ c, S ≠ .leaf c
    · obtain ⟨_, _, _, _, _, hlt⟩ := hσ.exists_next hS
      omega
    · obtain ⟨r, hr⟩ := Classical.not_forall.1 hS
      rw [Classical.not_not.1 hr] at hσ
      exact hσ.proofLinking
  | succ n ih =>
    intro S μ B link hn hσ
    by_cases hS : ∀ c, S ≠ .leaf c
    · obtain ⟨_, _, _, _, hσ', hlt⟩ := hσ.exists_next hS
      exact ih (by omega) hσ'
    · obtain ⟨r, hr⟩ := Classical.not_forall.1 hS
      rw [Classical.not_not.1 hr] at hσ
      exact hσ.proofLinking

end ParsingStage

/-- **Sequentialization**: a proof net is the linking of a proof without mix. -/
theorem IsProofNet.proofLinking {Atom : Type v} {atom : Sym → Atom} {s : Sym → Sign}
    {F : Formula Sym} {L : Finset (Sym × Sym)} (h : IsProofNet atom s F L) :
    ProofLinking atom s false [F] L :=
  ParsingStage.proofLinking_of_le _ le_rfl h.parsingStage

end TranscendentalSyntax.ProofNets
