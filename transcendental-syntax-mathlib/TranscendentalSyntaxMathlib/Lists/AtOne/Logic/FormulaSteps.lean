import Mathlib.Data.Finset.Card
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Switchings

/-!
# Steps on formulas

Formulas with a symbol at each leaf, and their switchings, under steps that replace one
occurrence of a subterm `P` by `Q` (`Formula.ReplaceAt`). A tensor step contracts a tensor of two
leaves `a` and `b` to the leaf `a` (`Formula.TensorStep`); a par step does the same with a par
of two leaves (`Formula.ParStep`).

* **Counts** (`Formula.tensors`, `Formula.pars`, `Formula.card_leaves`,
  `Switching.card_blocks`): with distinct leaves, a formula with `t` tensors and `p` pars has
  `t + p + 1` leaves, and each of its switchings has `p + 1` blocks.
* **Subterms and substitution** (`Formula.Subterm`, `Formula.subst`, `Formula.subst_leaf`,
  `Formula.subst_congr`, `Formula.Subterm.leaves_subset`, `Formula.Subterm.distinctLeaves`): a
  subterm's leaves are leaves of the formula; substitution depends only on the leaves, and
  substituting each leaf by itself changes nothing.
* **Replacing a subterm** (`Formula.ReplaceAt.subterm`, `Formula.ReplaceAt.of_subterm`,
  `Formula.ReplaceAt.leaves`, `Formula.ReplaceAt.leaves_subset`,
  `Formula.ReplaceAt.distinctLeaves`, `Formula.ReplaceAt.tensors`, `Formula.ReplaceAt.pars`,
  `Formula.ReplaceAt.subst`, `Formula.ReplaceAt.leaves_erase`): every occurrence of a subterm
  can be replaced; the leaves, the counts and the substitutions change as expected, and distinct
  leaves stay distinct when `Q` has no new leaf.
* **The two steps** (`Formula.TensorStep.mem_leaves`, `Formula.TensorStep.ne`,
  `Formula.TensorStep.leaves`, `Formula.TensorStep.distinctLeaves`, `Formula.TensorStep.counts`,
  `Formula.TensorStep.subst`, and the same for `Formula.ParStep`):
  a step drops the leaf `b` and one connective; substituting `μ a ⊗ μ b`, or `μ a ⅋ μ b`, for
  `a` after the step gives what `μ` gives before it.
* **Switchings along the steps** (`Formula.TensorStep.switching`,
  `Formula.TensorStep.exists_switching`, `Formula.ParStep.switching`,
  `Formula.ParStep.exists_switching`, `Switching.image_erase_eq_self`,
  `Switching.notMem_of_notMem_leaves`): every switching after a tensor step comes from a
  switching before it, with the same blocks once `b` is erased; every switching after a par step
  comes from the switching before it that keeps the premise `a` at that par, whose blocks are
  those after the step and the block `{b}`.
* **Blocks of subterms** (`Formula.Subterm.exists_switching`, `Formula.Subterm.exists_block`):
  the blocks of a switching of a subterm lie in blocks of a switching of the formula, so the two
  leaves of a tensor of leaves share a block in every switching.
* **Ready subterms** (`Formula.exists_ready`): a formula that is not a leaf has a tensor or a par
  of two leaves.

No statement of the papers is proved here. The steps are those of a bottom-up reading of a proof
net, a route to sequentialization, which is not formalised.

Package declarations used: `Formula`, `Formula.leaves`, `Formula.DistinctLeaves`, `Switching`,
`Switching.root`, `Switching.others`, `Switching.blocks`, `Switching.blocks_leaf`,
`Switching.blocks_tensor`, `Switching.blocks_left`, `Switching.blocks_right`,
`Switching.mem_blocks_of_mem_others`, `Switching.root_mem_blocks`, `Switching.wellFormed`,
`Switching.WellFormed.subset`, `Switching.WellFormed.root_not_mem`, `Switching.disjoint_blocks`
(from `Switchings`).
-/

namespace Contraction.AtOne

universe u

namespace Formula

variable {Sym : Type u}

/-- **The number of tensors** of a formula. -/
def tensors : Formula Sym → ℕ
  | leaf _ => 0
  | tensor G H => G.tensors + H.tensors + 1
  | par G H => G.tensors + H.tensors

/-- **The number of pars** of a formula. -/
def pars : Formula Sym → ℕ
  | leaf _ => 0
  | tensor G H => G.pars + H.pars
  | par G H => G.pars + H.pars + 1

/-- **Substitution**: each leaf `a` replaced by the formula `μ a`. -/
def subst (μ : Sym → Formula Sym) : Formula Sym → Formula Sym
  | leaf a => μ a
  | tensor G H => tensor (G.subst μ) (H.subst μ)
  | par G H => par (G.subst μ) (H.subst μ)

/-- **`P` is a subterm of `F`**: `F` itself, or a subterm of one of its premises. -/
inductive Subterm (P : Formula Sym) : Formula Sym → Prop
  | refl : Subterm P P
  | tensorLeft {G : Formula Sym} (H : Formula Sym) : Subterm P G → Subterm P (tensor G H)
  | tensorRight (G : Formula Sym) {H : Formula Sym} : Subterm P H → Subterm P (tensor G H)
  | parLeft {G : Formula Sym} (H : Formula Sym) : Subterm P G → Subterm P (par G H)
  | parRight (G : Formula Sym) {H : Formula Sym} : Subterm P H → Subterm P (par G H)

/-- **`S'` is `S` with one occurrence of the subterm `P` replaced by `Q`.** -/
inductive ReplaceAt (P Q : Formula Sym) : Formula Sym → Formula Sym → Prop
  | base : ReplaceAt P Q P Q
  | tensorLeft {G G' : Formula Sym} (H : Formula Sym) :
      ReplaceAt P Q G G' → ReplaceAt P Q (tensor G H) (tensor G' H)
  | tensorRight (G : Formula Sym) {H H' : Formula Sym} :
      ReplaceAt P Q H H' → ReplaceAt P Q (tensor G H) (tensor G H')
  | parLeft {G G' : Formula Sym} (H : Formula Sym) :
      ReplaceAt P Q G G' → ReplaceAt P Q (par G H) (par G' H)
  | parRight (G : Formula Sym) {H H' : Formula Sym} :
      ReplaceAt P Q H H' → ReplaceAt P Q (par G H) (par G H')

/-- **A tensor step**: one tensor of the two leaves `a` and `b` becomes the leaf `a`. -/
abbrev TensorStep (a b : Sym) : Formula Sym → Formula Sym → Prop :=
  ReplaceAt (tensor (leaf a) (leaf b)) (leaf a)

/-- **A par step**: one par of the two leaves `a` and `b` becomes the leaf `a`. -/
abbrev ParStep (a b : Sym) : Formula Sym → Formula Sym → Prop :=
  ReplaceAt (par (leaf a) (leaf b)) (leaf a)

/-- **A formula that is not a leaf has a ready subterm**: a tensor or a par of two leaves. -/
theorem exists_ready : ∀ {S : Formula Sym}, (∀ c, S ≠ leaf c) →
    ∃ a b, Subterm (tensor (leaf a) (leaf b)) S ∨ Subterm (par (leaf a) (leaf b)) S
  | leaf c, h => absurd rfl (h c)
  | tensor G H, _ => by
    by_cases hG : ∀ c, G ≠ leaf c
    · obtain ⟨a, b, h⟩ := exists_ready hG
      exact ⟨a, b, h.imp (.tensorLeft H) (.tensorLeft H)⟩
    by_cases hH : ∀ c, H ≠ leaf c
    · obtain ⟨a, b, h⟩ := exists_ready hH
      exact ⟨a, b, h.imp (.tensorRight G) (.tensorRight G)⟩
    obtain ⟨a, ha⟩ := Classical.not_forall.1 hG
    obtain ⟨b, hb⟩ := Classical.not_forall.1 hH
    rw [Classical.not_not.1 ha, Classical.not_not.1 hb]
    exact ⟨a, b, Or.inl .refl⟩
  | par G H, _ => by
    by_cases hG : ∀ c, G ≠ leaf c
    · obtain ⟨a, b, h⟩ := exists_ready hG
      exact ⟨a, b, h.imp (.parLeft H) (.parLeft H)⟩
    by_cases hH : ∀ c, H ≠ leaf c
    · obtain ⟨a, b, h⟩ := exists_ready hH
      exact ⟨a, b, h.imp (.parRight G) (.parRight G)⟩
    obtain ⟨a, ha⟩ := Classical.not_forall.1 hG
    obtain ⟨b, hb⟩ := Classical.not_forall.1 hH
    rw [Classical.not_not.1 ha, Classical.not_not.1 hb]
    exact ⟨a, b, Or.inr .refl⟩

namespace ReplaceAt

variable {P Q S S' : Formula Sym}

/-- The replaced subterm is a subterm. -/
theorem subterm (h : ReplaceAt P Q S S') : Subterm P S := by
  induction h with
  | base => exact .refl
  | tensorLeft H _ ih => exact .tensorLeft H ih
  | tensorRight G _ ih => exact .tensorRight G ih
  | parLeft H _ ih => exact .parLeft H ih
  | parRight G _ ih => exact .parRight G ih

/-- **Every occurrence of a subterm can be replaced.** -/
theorem of_subterm (Q : Formula Sym) (h : Subterm P S) : ∃ S', ReplaceAt P Q S S' := by
  induction h with
  | refl => exact ⟨Q, .base⟩
  | tensorLeft H _ ih => exact let ⟨_, h⟩ := ih; ⟨_, .tensorLeft H h⟩
  | tensorRight G _ ih => exact let ⟨_, h⟩ := ih; ⟨_, .tensorRight G h⟩
  | parLeft H _ ih => exact let ⟨_, h⟩ := ih; ⟨_, .parLeft H h⟩
  | parRight G _ ih => exact let ⟨_, h⟩ := ih; ⟨_, .parRight G h⟩

/-- **The counts after a replacement.** -/
theorem tensors (h : ReplaceAt P Q S S') : S.tensors + Q.tensors = S'.tensors + P.tensors := by
  induction h with
  | base => exact Nat.add_comm _ _
  | tensorLeft _ _ ih | tensorRight _ _ ih | parLeft _ _ ih | parRight _ _ ih =>
    simp only [Formula.tensors]
    omega

theorem pars (h : ReplaceAt P Q S S') : S.pars + Q.pars = S'.pars + P.pars := by
  induction h with
  | base => exact Nat.add_comm _ _
  | tensorLeft _ _ ih | tensorRight _ _ ih | parLeft _ _ ih | parRight _ _ ih =>
    simp only [Formula.pars]
    omega

end ReplaceAt

/-- **A tensor step removes one tensor.** -/
theorem TensorStep.counts {a b : Sym} {S S' : Formula Sym} (h : TensorStep a b S S') :
    S'.tensors + 1 = S.tensors ∧ S'.pars = S.pars := by
  have ht := ReplaceAt.tensors h
  have hp := ReplaceAt.pars h
  simp only [Formula.tensors, Formula.pars] at ht hp
  omega

/-- **A par step removes one par.** -/
theorem ParStep.counts {a b : Sym} {S S' : Formula Sym} (h : ParStep a b S S') :
    S'.pars + 1 = S.pars ∧ S'.tensors = S.tensors := by
  have ht := ReplaceAt.tensors h
  have hp := ReplaceAt.pars h
  simp only [Formula.tensors, Formula.pars] at ht hp
  omega

/-- Substituting each leaf by itself gives the formula back. -/
theorem subst_leaf : ∀ F : Formula Sym, F.subst leaf = F
  | leaf _ => rfl
  | tensor G H => by rw [subst, subst_leaf G, subst_leaf H]
  | par G H => by rw [subst, subst_leaf G, subst_leaf H]

variable [DecidableEq Sym]

theorem subst_congr {μ μ' : Sym → Formula Sym} :
    ∀ {F : Formula Sym}, (∀ x ∈ F.leaves, μ x = μ' x) → F.subst μ = F.subst μ'
  | leaf a, h => h a (Finset.mem_singleton_self a)
  | tensor G H, h => by
    simp only [subst]
    rw [subst_congr fun x hx => h x (Finset.mem_union_left _ hx),
      subst_congr fun x hx => h x (Finset.mem_union_right _ hx)]
  | par G H, h => by
    simp only [subst]
    rw [subst_congr fun x hx => h x (Finset.mem_union_left _ hx),
      subst_congr fun x hx => h x (Finset.mem_union_right _ hx)]

/-- **A formula with distinct leaves has one more leaf than connectives.** -/
theorem card_leaves : ∀ {F : Formula Sym}, F.DistinctLeaves →
    F.leaves.card = F.tensors + F.pars + 1
  | leaf _, _ => by simp [leaves, tensors, pars]
  | tensor G H, ⟨hG, hH, hGH⟩ => by
    simp only [leaves, tensors, pars]
    rw [Finset.card_union_of_disjoint hGH, card_leaves hG, card_leaves hH]
    omega
  | par G H, ⟨hG, hH, hGH⟩ => by
    simp only [leaves, tensors, pars]
    rw [Finset.card_union_of_disjoint hGH, card_leaves hG, card_leaves hH]
    omega

namespace Subterm

variable {P S : Formula Sym}

theorem leaves_subset (h : Subterm P S) : P.leaves ⊆ S.leaves := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tensorLeft H _ ih | parLeft H _ ih => exact ih.trans Finset.subset_union_left
  | tensorRight G _ ih | parRight G _ ih => exact ih.trans Finset.subset_union_right

theorem distinctLeaves (h : Subterm P S) (hS : S.DistinctLeaves) : P.DistinctLeaves := by
  induction h with
  | refl => exact hS
  | tensorLeft H _ ih | parLeft H _ ih => exact ih hS.1
  | tensorRight G _ ih | parRight G _ ih => exact ih hS.2.1

/-- **The blocks of a subterm lie in blocks of the formula**: every switching of a formula
comes with a switching of a subterm, each of whose blocks lies in a block of the first. -/
theorem exists_switching (h : Subterm P S) (w : Switching S) :
    ∃ p : Switching P, ∀ K ∈ p.blocks, ∃ K' ∈ w.blocks, K ⊆ K' := by
  induction h with
  | refl => exact ⟨w, fun K hK => ⟨K, hK, Finset.Subset.refl _⟩⟩
  | tensorLeft H _ ih =>
    cases w with
    | tensor g k =>
      obtain ⟨p, hp⟩ := ih g
      refine ⟨p, fun K hK => ?_⟩
      obtain ⟨K', hK', hKK'⟩ := hp K hK
      rcases Finset.mem_insert.1 hK' with rfl | hK'
      · exact ⟨_, Switching.root_mem_blocks _, hKK'.trans Finset.subset_union_left⟩
      · exact ⟨K', Finset.mem_insert_of_mem (Finset.mem_union_left _ hK'), hKK'⟩
  | tensorRight G _ ih =>
    cases w with
    | tensor k g =>
      obtain ⟨p, hp⟩ := ih g
      refine ⟨p, fun K hK => ?_⟩
      obtain ⟨K', hK', hKK'⟩ := hp K hK
      rcases Finset.mem_insert.1 hK' with rfl | hK'
      · exact ⟨_, Switching.root_mem_blocks _, hKK'.trans Finset.subset_union_right⟩
      · exact ⟨K', Finset.mem_insert_of_mem (Finset.mem_union_right _ hK'), hKK'⟩
  | parLeft H _ ih =>
    cases w with
    | left g k | right g k =>
      obtain ⟨p, hp⟩ := ih g
      refine ⟨p, fun K hK => ?_⟩
      obtain ⟨K', hK', hKK'⟩ := hp K hK
      first
        | exact ⟨K', (Switching.blocks_left g k).symm ▸ Finset.mem_union_left _ hK', hKK'⟩
        | exact ⟨K', (Switching.blocks_right g k).symm ▸ Finset.mem_union_left _ hK', hKK'⟩
  | parRight G _ ih =>
    cases w with
    | left k g | right k g =>
      obtain ⟨p, hp⟩ := ih g
      refine ⟨p, fun K hK => ?_⟩
      obtain ⟨K', hK', hKK'⟩ := hp K hK
      first
        | exact ⟨K', (Switching.blocks_left k g).symm ▸ Finset.mem_union_right _ hK', hKK'⟩
        | exact ⟨K', (Switching.blocks_right k g).symm ▸ Finset.mem_union_right _ hK', hKK'⟩

/-- **The two leaves of a tensor of leaves share a block** in every switching. -/
theorem exists_block {a b : Sym} (h : Subterm (tensor (leaf a) (leaf b)) S) (w : Switching S) :
    ∃ K ∈ w.blocks, a ∈ K ∧ b ∈ K := by
  obtain ⟨p, hp⟩ := h.exists_switching w
  cases p with
  | tensor g k =>
    cases g
    cases k
    obtain ⟨K', hK', hKK'⟩ := hp _ (Switching.root_mem_blocks _)
    exact ⟨K', hK', hKK' (by simp [Switching.root]), hKK' (by simp [Switching.root])⟩

end Subterm

namespace ReplaceAt

variable {P Q S S' : Formula Sym}

/-- **The leaves after a replacement**, with distinct leaves. -/
theorem leaves (h : ReplaceAt P Q S S') :
    S.DistinctLeaves → S'.leaves = S.leaves \ P.leaves ∪ Q.leaves := by
  induction h with
  | base => intro _; ext x; simp
  | @tensorLeft G G' H h ih | @parLeft G G' H h ih =>
    rintro ⟨hG, -, hGH⟩
    have hHP : ∀ x ∈ H.leaves, x ∉ P.leaves := fun x hx hxP =>
      Finset.disjoint_left.1 hGH (h.subterm.leaves_subset hxP) hx
    ext x
    simp only [Formula.leaves, ih hG, Finset.mem_union, Finset.mem_sdiff]
    have := hHP x
    tauto
  | @tensorRight G H H' h ih | @parRight G H H' h ih =>
    rintro ⟨-, hH, hGH⟩
    have hGP : ∀ x ∈ G.leaves, x ∉ P.leaves := fun x hx hxP =>
      Finset.disjoint_left.1 hGH hx (h.subterm.leaves_subset hxP)
    ext x
    simp only [Formula.leaves, ih hH, Finset.mem_union, Finset.mem_sdiff]
    have := hGP x
    tauto

/-- No new leaf, when `Q` has none that `P` lacks. -/
theorem leaves_subset (h : ReplaceAt P Q S S') (hQP : Q.leaves ⊆ P.leaves) :
    S'.leaves ⊆ S.leaves := by
  induction h with
  | base => exact hQP
  | tensorLeft H _ ih | parLeft H _ ih => exact Finset.union_subset_union ih (Finset.Subset.refl _)
  | tensorRight G _ ih | parRight G _ ih =>
    exact Finset.union_subset_union (Finset.Subset.refl _) ih

/-- **Distinct leaves stay distinct**, when `Q` has distinct leaves and none that `P` lacks. -/
theorem distinctLeaves (h : ReplaceAt P Q S S') (hQ : Q.DistinctLeaves)
    (hQP : Q.leaves ⊆ P.leaves) : S.DistinctLeaves → S'.DistinctLeaves := by
  induction h with
  | base => exact fun _ => hQ
  | tensorLeft H h ih | parLeft H h ih =>
    exact fun ⟨hG, hH, hGH⟩ => ⟨ih hG, hH, hGH.mono_left (h.leaves_subset hQP)⟩
  | tensorRight G h ih | parRight G h ih =>
    exact fun ⟨hG, hH, hGH⟩ => ⟨hG, ih hH, hGH.mono_right (h.leaves_subset hQP)⟩

/-- **Substitution after a replacement**: if `Q` under `μ'` is `P` under `μ`, and `μ'` agrees
with `μ` on the other leaves, the replacement does not change the substituted formula. -/
theorem subst (h : ReplaceAt P Q S S') {μ μ' : Sym → Formula Sym}
    (hQP : Q.subst μ' = P.subst μ) :
    S.DistinctLeaves → (∀ x ∈ S.leaves, x ∉ P.leaves → μ' x = μ x) →
      S'.subst μ' = S.subst μ := by
  induction h with
  | base => exact fun _ _ => hQP
  | @tensorLeft G G' H h ih | @parLeft G G' H h ih =>
    rintro ⟨hG, -, hGH⟩ hout
    simp only [Formula.subst]
    rw [ih hG fun x hx => hout x (Finset.mem_union_left _ hx),
      subst_congr fun x hx => hout x (Finset.mem_union_right _ hx) fun hxP =>
        Finset.disjoint_left.1 hGH (h.subterm.leaves_subset hxP) hx]
  | @tensorRight G H H' h ih | @parRight G H H' h ih =>
    rintro ⟨-, hH, hGH⟩ hout
    simp only [Formula.subst]
    rw [ih hH fun x hx => hout x (Finset.mem_union_right _ hx),
      subst_congr fun x hx => hout x (Finset.mem_union_left _ hx) fun hxP =>
        Finset.disjoint_left.1 hGH hx (h.subterm.leaves_subset hxP)]

/-- **Contracting two leaves `a` and `b` to `a` drops the leaf `b`.** -/
theorem leaves_erase {a b : Sym} (h : ReplaceAt P (leaf a) S S') (hS : S.DistinctLeaves)
    (hP : P.leaves = {a} ∪ {b}) (hab : a ≠ b) : S'.leaves = S.leaves.erase b := by
  have ha : a ∈ S.leaves :=
    h.subterm.leaves_subset (hP ▸ Finset.mem_union_left _ (Finset.mem_singleton_self a))
  rw [h.leaves hS, hP]
  ext x
  simp only [Formula.leaves, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_erase]
  constructor
  · rintro (⟨hx, hxa⟩ | rfl)
    · exact ⟨fun hxb => hxa (Or.inr hxb), hx⟩
    · exact ⟨hab, ha⟩
  · rintro ⟨hxb, hx⟩
    by_cases hxa : x = a
    · exact Or.inr hxa
    · exact Or.inl ⟨hx, fun h => h.elim hxa hxb⟩

end ReplaceAt

end Formula

namespace Switching

variable {Sym : Type u} [DecidableEq Sym]

/-- **A switching of a formula with distinct leaves has one block more than pars.** -/
theorem card_blocks : ∀ {F : Formula Sym} (w : Switching F), F.DistinctLeaves →
    w.blocks.card = F.pars + 1
  | _, leaf a, _ => by simp [blocks_leaf, Formula.pars]
  | _, tensor (G := G) (H := H) g h, hF => by
    obtain ⟨hG, hH, hGH⟩ := hF
    have hg := wellFormed g hG
    have hh := wellFormed h hH
    have hroot : g.root ∪ h.root ∉ g.others ∪ h.others :=
      (wellFormed (tensor g h) ⟨hG, hH, hGH⟩).root_not_mem
    have hcg := card_blocks g hG
    have hch := card_blocks h hH
    rw [blocks, Finset.card_insert_of_notMem hg.root_not_mem] at hcg
    rw [blocks, Finset.card_insert_of_notMem hh.root_not_mem] at hch
    rw [blocks_tensor, Finset.card_insert_of_notMem hroot,
      Finset.card_union_of_disjoint (disjoint_blocks hg hh hGH (Finset.subset_insert _ _)
        (Finset.subset_insert _ _))]
    simp only [Formula.pars]
    omega
  | _, left (G := G) (H := H) g h, hF | _, right (G := G) (H := H) g h, hF => by
    obtain ⟨hG, hH, hGH⟩ := hF
    simp only [blocks_left, blocks_right]
    rw [Finset.card_union_of_disjoint (disjoint_blocks (wellFormed g hG) (wellFormed h hH) hGH
      (Finset.Subset.refl _) (Finset.Subset.refl _)), card_blocks g hG, card_blocks h hH]
    simp only [Formula.pars]
    omega

/-- Erasing a symbol that lies in no block leaves the blocks as they are. -/
theorem image_erase_eq_self {B : Finset (Finset Sym)} {b : Sym} (hB : ∀ K ∈ B, b ∉ K) :
    B.image (·.erase b) = B := by
  ext K
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨K', hK', rfl⟩
    rwa [Finset.erase_eq_of_notMem (hB K' hK')]
  · exact fun hK => ⟨K, hK, Finset.erase_eq_of_notMem (hB K hK)⟩

/-- No block of a switching of `H` contains a symbol that is not a leaf of `H`. -/
theorem notMem_of_notMem_leaves {H : Formula Sym} (k : Switching H) (hH : H.DistinctLeaves)
    {b : Sym} (hb : b ∉ H.leaves) : ∀ K ∈ k.blocks, b ∉ K :=
  fun K hK hbK => hb ((wellFormed k hH).subset K hK hbK)

end Switching

namespace Formula

variable {Sym : Type u} [DecidableEq Sym]

namespace TensorStep

variable {a b : Sym} {S S' : Formula Sym}

theorem mem_leaves (h : TensorStep a b S S') : a ∈ S.leaves ∧ b ∈ S.leaves :=
  ⟨h.subterm.leaves_subset (Finset.mem_union_left _ (Finset.mem_singleton_self a)),
    h.subterm.leaves_subset (Finset.mem_union_right _ (Finset.mem_singleton_self b))⟩

theorem ne (h : TensorStep a b S S') (hS : S.DistinctLeaves) : a ≠ b := fun hab =>
  Finset.disjoint_singleton.1 (h.subterm.distinctLeaves hS).2.2 hab

/-- **A tensor step drops the leaf `b`.** -/
theorem leaves (h : TensorStep a b S S') (hS : S.DistinctLeaves) :
    S'.leaves = S.leaves.erase b :=
  ReplaceAt.leaves_erase h hS rfl (h.ne hS)

theorem distinctLeaves (h : TensorStep a b S S') (hS : S.DistinctLeaves) : S'.DistinctLeaves :=
  ReplaceAt.distinctLeaves h trivial Finset.subset_union_left hS

/-- **Substituting `μ a ⊗ μ b` for `a` undoes a tensor step.** -/
theorem subst (h : TensorStep a b S S') (hS : S.DistinctLeaves) (μ : Sym → Formula Sym) :
    S'.subst (Function.update μ a (tensor (μ a) (μ b))) = S.subst μ := by
  refine ReplaceAt.subst h ?_ hS fun x _ hx => Function.update_of_ne (fun hxa => hx ?_) _ _
  · simp [Formula.subst]
  · exact Finset.mem_union_left _ (Finset.mem_singleton.2 hxa)

/-- The blocks after a tensor step, root and others apart. -/
theorem switching (h : TensorStep a b S S') :
    S.DistinctLeaves → ∀ w' : Switching S', ∃ w : Switching S,
      w'.root = w.root.erase b ∧ w'.others = w.others.image (·.erase b) := by
  induction h with
  | base =>
    rintro ⟨-, -, hab⟩ w'
    cases w'
    refine ⟨.tensor (.leaf a) (.leaf b), ?_, ?_⟩
    · have hab : a ≠ b := fun h => Finset.disjoint_singleton.1 hab h
      ext x
      simp only [Switching.root, Finset.mem_singleton, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro rfl
        exact ⟨hab, Or.inl rfl⟩
      · rintro ⟨hxb, rfl | rfl⟩
        · rfl
        · exact absurd rfl hxb
    · simp [Switching.others]
  | @tensorLeft G G' H h ih =>
    rintro ⟨hG, hH, hGH⟩ w'
    cases w' with
    | tensor g' k =>
      obtain ⟨g, hr, ho⟩ := ih hG g'
      have hb : b ∉ H.leaves := Finset.disjoint_left.1 hGH (TensorStep.mem_leaves h).2
      have hk := k.notMem_of_notMem_leaves hH hb
      refine ⟨.tensor g k, ?_, ?_⟩
      · simp only [Switching.root, hr, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem (hk _ k.root_mem_blocks)]
      · simp only [Switching.others, ho, Finset.image_union, Switching.image_erase_eq_self
          fun K hK => hk K (Switching.mem_blocks_of_mem_others k hK)]
  | @tensorRight G H H' h ih =>
    rintro ⟨hG, hH, hGH⟩ w'
    cases w' with
    | tensor k h' =>
      obtain ⟨g, hr, ho⟩ := ih hH h'
      have hb : b ∉ G.leaves := fun hbG =>
        Finset.disjoint_left.1 hGH hbG (TensorStep.mem_leaves h).2
      have hk := k.notMem_of_notMem_leaves hG hb
      refine ⟨.tensor k g, ?_, ?_⟩
      · simp only [Switching.root, hr, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem (hk _ k.root_mem_blocks)]
      · simp only [Switching.others, ho, Finset.image_union, Switching.image_erase_eq_self
          fun K hK => hk K (Switching.mem_blocks_of_mem_others k hK)]
  | @parLeft G G' H h ih =>
    rintro ⟨hG, hH, hGH⟩ w'
    have hb : b ∉ H.leaves := Finset.disjoint_left.1 hGH (TensorStep.mem_leaves h).2
    cases w' with
    | left g' k =>
      obtain ⟨g, hr, ho⟩ := ih hG g'
      have hk := k.notMem_of_notMem_leaves hH hb
      refine ⟨.left g k, hr, ?_⟩
      simp only [Switching.others, ho, Finset.image_union, Finset.image_insert,
        Finset.erase_eq_of_notMem (hk _ k.root_mem_blocks), Switching.image_erase_eq_self
          fun K hK => hk K (Switching.mem_blocks_of_mem_others k hK)]
    | right g' k =>
      obtain ⟨g, hr, ho⟩ := ih hG g'
      have hk := k.notMem_of_notMem_leaves hH hb
      refine ⟨.right g k, ?_, ?_⟩
      · simp only [Switching.root, Finset.erase_eq_of_notMem (hk _ k.root_mem_blocks)]
      · simp only [Switching.others, hr, ho, Finset.image_union, Finset.image_insert,
          Switching.image_erase_eq_self
            fun K hK => hk K (Switching.mem_blocks_of_mem_others k hK)]
  | @parRight G H H' h ih =>
    rintro ⟨hG, hH, hGH⟩ w'
    have hb : b ∉ G.leaves := fun hbG => Finset.disjoint_left.1 hGH hbG (TensorStep.mem_leaves h).2
    cases w' with
    | left k h' =>
      obtain ⟨g, hr, ho⟩ := ih hH h'
      have hk := k.notMem_of_notMem_leaves hG hb
      refine ⟨.left k g, ?_, ?_⟩
      · simp only [Switching.root, Finset.erase_eq_of_notMem (hk _ k.root_mem_blocks)]
      · simp only [Switching.others, hr, ho, Finset.image_union, Finset.image_insert,
          Switching.image_erase_eq_self
            fun K hK => hk K (Switching.mem_blocks_of_mem_others k hK)]
    | right k h' =>
      obtain ⟨g, hr, ho⟩ := ih hH h'
      have hk := k.notMem_of_notMem_leaves hG hb
      refine ⟨.right k g, hr, ?_⟩
      simp only [Switching.others, ho, Finset.image_union, Finset.image_insert,
        Finset.erase_eq_of_notMem (hk _ k.root_mem_blocks), Switching.image_erase_eq_self
          fun K hK => hk K (Switching.mem_blocks_of_mem_others k hK)]

/-- **Switchings along a tensor step**: every switching after the step comes from a switching
before it, whose blocks with `b` erased are its blocks. -/
theorem exists_switching (h : TensorStep a b S S') (hS : S.DistinctLeaves) (w' : Switching S') :
    ∃ w : Switching S, w'.blocks = w.blocks.image (·.erase b) := by
  obtain ⟨w, hr, ho⟩ := h.switching hS w'
  exact ⟨w, by rw [Switching.blocks, Switching.blocks, Finset.image_insert, hr, ho]⟩

end TensorStep

namespace ParStep

variable {a b : Sym} {S S' : Formula Sym}

theorem mem_leaves (h : ParStep a b S S') : a ∈ S.leaves ∧ b ∈ S.leaves :=
  ⟨h.subterm.leaves_subset (Finset.mem_union_left _ (Finset.mem_singleton_self a)),
    h.subterm.leaves_subset (Finset.mem_union_right _ (Finset.mem_singleton_self b))⟩

theorem ne (h : ParStep a b S S') (hS : S.DistinctLeaves) : a ≠ b := fun hab =>
  Finset.disjoint_singleton.1 (h.subterm.distinctLeaves hS).2.2 hab

/-- **A par step drops the leaf `b`.** -/
theorem leaves (h : ParStep a b S S') (hS : S.DistinctLeaves) :
    S'.leaves = S.leaves.erase b :=
  ReplaceAt.leaves_erase h hS rfl (h.ne hS)

theorem distinctLeaves (h : ParStep a b S S') (hS : S.DistinctLeaves) : S'.DistinctLeaves :=
  ReplaceAt.distinctLeaves h trivial Finset.subset_union_left hS

/-- **Substituting `μ a ⅋ μ b` for `a` undoes a par step.** -/
theorem subst (h : ParStep a b S S') (hS : S.DistinctLeaves) (μ : Sym → Formula Sym) :
    S'.subst (Function.update μ a (par (μ a) (μ b))) = S.subst μ := by
  refine ReplaceAt.subst h ?_ hS fun x _ hx => Function.update_of_ne (fun hxa => hx ?_) _ _
  · simp [Formula.subst]
  · exact Finset.mem_union_left _ (Finset.mem_singleton.2 hxa)

/-- The blocks before a par step, root and others apart. -/
theorem switching (h : ParStep a b S S') : ∀ w' : Switching S', ∃ w : Switching S,
    w.root = w'.root ∧ w.others = insert {b} w'.others := by
  induction h with
  | base =>
    intro w'
    cases w'
    exact ⟨.left (.leaf a) (.leaf b), rfl, by simp [Switching.others, Switching.root]⟩
  | tensorLeft H _ ih =>
    intro w'
    cases w' with
    | tensor g' k =>
      obtain ⟨g, hr, ho⟩ := ih g'
      exact ⟨.tensor g k, by simp only [Switching.root, hr],
        by simp only [Switching.others, ho, Finset.insert_union]⟩
  | tensorRight G _ ih =>
    intro w'
    cases w' with
    | tensor k h' =>
      obtain ⟨g, hr, ho⟩ := ih h'
      exact ⟨.tensor k g, by simp only [Switching.root, hr],
        by simp only [Switching.others, ho, Finset.union_insert]⟩
  | parLeft H _ ih =>
    intro w'
    cases w' with
    | left g' k =>
      obtain ⟨g, hr, ho⟩ := ih g'
      exact ⟨.left g k, hr, by simp only [Switching.others, ho, Finset.insert_union]⟩
    | right g' k =>
      obtain ⟨g, hr, ho⟩ := ih g'
      exact ⟨.right g k, rfl, by
        simp only [Switching.others, hr, ho, Finset.insert_union, Finset.insert_comm]⟩
  | parRight G _ ih =>
    intro w'
    cases w' with
    | left k h' =>
      obtain ⟨g, hr, ho⟩ := ih h'
      exact ⟨.left k g, rfl, by
        simp only [Switching.others, hr, ho, Finset.union_insert, Finset.insert_comm]⟩
    | right k h' =>
      obtain ⟨g, hr, ho⟩ := ih h'
      exact ⟨.right k g, hr, by simp only [Switching.others, ho, Finset.union_insert]⟩

/-- **Switchings along a par step**: every switching after the step comes from the switching
before it that keeps the premise `a` at that par; its blocks are those after the step and the
block `{b}`, which is not one of them. -/
theorem exists_switching (h : ParStep a b S S') (hS : S.DistinctLeaves) (w' : Switching S') :
    ∃ w : Switching S, w.blocks = insert {b} w'.blocks ∧ {b} ∉ w'.blocks := by
  obtain ⟨w, hr, ho⟩ := h.switching w'
  refine ⟨w, by rw [Switching.blocks, Switching.blocks, hr, ho, Finset.insert_comm], fun hb => ?_⟩
  have := (Switching.wellFormed w' (h.distinctLeaves hS)).subset _ hb (Finset.mem_singleton_self b)
  rw [h.leaves hS] at this
  exact Finset.notMem_erase b _ this

end ParStep

end Formula


end Contraction.AtOne
