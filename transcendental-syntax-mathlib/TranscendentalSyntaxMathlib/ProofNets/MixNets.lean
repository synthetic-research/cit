import Mathlib.Data.List.Forall2
import TranscendentalSyntaxMathlib.Graphs.FlippableCherries
import TranscendentalSyntaxMathlib.ProofNets.NodeGraphs
import TranscendentalSyntaxMathlib.ProofNets.Sequentialization

/-!
# Fleury and Retoré's theorem

Paper III (Logic) at main 1bc4e5e9 cites Fleury and Retoré's theorem in Section 5, the paragraph
"Formulas and proofs" (before Section 5.1), and uses it for the clause of Lemma 5.3 (LOG-048) on
mix nets: every mix net is the linking of a proof with mix. This module proves it from the cherry
lemma (`cherryLemma`, proved in `FlippableCherries`).

* **Flipping a par into a tensor** (`Formula.flipAt`, `Formula.leaves_flipAt`,
  `Formula.distinctLeaves_flipAt`, `Formula.nodes_flipAt`, `Formula.leafPos_flipAt`,
  `Formula.tensorEdges_flipAt`, `Formula.parNodes_flipAt`, `Formula.parGraph_flipAt`). The par
  graph of the formula with the par at `q` made into a tensor is the par graph with the par `q`
  flipped (`ParGraph.flip`).
* **Proofs of a flipped formula** (`Formula.Unflip`, `Formula.Unflip.refl`,
  `Formula.unflip_flipAt`, `ProofLinking.unflip`). A tensor rule on a flipped par becomes a mix,
  an exchange and a par rule. So a proof of a formula with some pars made into tensors gives a
  proof with mix of the formula, with the same linking.
* **The theorem** (`IsMixNet.proofLinking`), by induction on the number of pars. If the pairs
  connect the blocks of every switching, the net is a proof net, and sequentialization
  (`IsProofNet.proofLinking`) gives a proof without mix. Otherwise a switching graph of the par
  graph leaves apart two nodes that the whole graph joins (`Formula.exists_not_joined`). By the
  cherry lemma (`cherryLemma`), some par can then be flipped (`ParGraph.exists_flippable`);
  flipping it keeps a mix net (`ParGraph.noCycle_flip_iff`, `Formula.isMixNet_iff`), with one par
  fewer.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Switching` (from `Switchings`); `IsLinking`, `IsProofNet`, `IsMixNet`,
`Switching.LinksConnect`, `ProofLinking` (from `Linkings`); `IsProofNet.proofLinking` (from
`Sequentialization`); `ParGraph`, `ParGraph.flip`, `ParGraph.noCycle_flip_iff`,
`ParGraph.exists_flippable` (from `CherryGraphs`); `cherryLemma` (from `FlippableCherries`);
`Formula.nodes`, `Formula.tensorEdges`, `Formula.parNodes`, `Formula.leafPos`, `Formula.parGraph`,
`Formula.wellFormed_parGraph`, `Formula.exists_not_joined`, `Formula.isMixNet_iff`,
`Switching.choice` (from `NodeGraphs`).
-/

namespace TranscendentalSyntax.ProofNets

open TranscendentalSyntax.Graphs

universe u v

namespace Formula

variable {Sym : Type u}

/-- **Flipping the par at `q` into a tensor**: nothing changes if there is no par at `q`. -/
def flipAt : Formula Sym → List Bool → Formula Sym
  | leaf a, _ => leaf a
  | tensor G H, [] => tensor G H
  | par G H, [] => tensor G H
  | tensor G H, false :: q => tensor (G.flipAt q) H
  | tensor G H, true :: q => tensor G (H.flipAt q)
  | par G H, false :: q => par (G.flipAt q) H
  | par G H, true :: q => par G (H.flipAt q)

theorem nodes_flipAt : ∀ (F : Formula Sym) (q : List Bool), (F.flipAt q).nodes = F.nodes
  | leaf _, _ => rfl
  | tensor _ _, [] => rfl
  | par _ _, [] => rfl
  | tensor G _, false :: q => by simp only [flipAt, nodes, nodes_flipAt G q]
  | tensor _ H, true :: q => by simp only [flipAt, nodes, nodes_flipAt H q]
  | par G _, false :: q => by simp only [flipAt, nodes, nodes_flipAt G q]
  | par _ H, true :: q => by simp only [flipAt, nodes, nodes_flipAt H q]

/-- Flipping the par at `q` adds its two edges to the tensor edges. -/
theorem tensorEdges_flipAt : ∀ {F : Formula Sym} {q : List Bool}, q ∈ F.parNodes →
    (F.flipAt q).tensorEdges = insert (q, false) (insert (q, true) F.tensorEdges)
  | leaf _, _, hq => by simp [parNodes] at hq
  | tensor _ _, [], hq => by simp [parNodes] at hq
  | par _ _, [], _ => rfl
  | tensor G _, false :: q, hq => by
    have hq' : q ∈ G.parNodes := by simpa [parNodes] using hq
    ext ⟨p, b⟩
    simp only [flipAt, tensorEdges, tensorEdges_flipAt hq', Finset.image_insert,
      Finset.mem_insert, Finset.mem_union]
    tauto
  | tensor _ H, true :: q, hq => by
    have hq' : q ∈ H.parNodes := by simpa [parNodes] using hq
    ext ⟨p, b⟩
    simp only [flipAt, tensorEdges, tensorEdges_flipAt hq', Finset.image_insert,
      Finset.mem_insert, Finset.mem_union]
    tauto
  | par G _, false :: q, hq => by
    have hq' : q ∈ G.parNodes := by simpa [parNodes] using hq
    ext ⟨p, b⟩
    simp only [flipAt, tensorEdges, tensorEdges_flipAt hq', Finset.image_insert,
      Finset.mem_insert, Finset.mem_union]
    tauto
  | par _ H, true :: q, hq => by
    have hq' : q ∈ H.parNodes := by simpa [parNodes] using hq
    ext ⟨p, b⟩
    simp only [flipAt, tensorEdges, tensorEdges_flipAt hq', Finset.image_insert,
      Finset.mem_insert, Finset.mem_union]
    tauto

/-- Flipping the par at `q` removes it from the pars. -/
theorem parNodes_flipAt : ∀ {F : Formula Sym} {q : List Bool}, q ∈ F.parNodes →
    (F.flipAt q).parNodes = F.parNodes.erase q
  | leaf _, _, hq => by simp [parNodes] at hq
  | tensor _ _, [], hq => by simp [parNodes] at hq
  | par _ _, [], _ => by
    ext x
    rcases x with _ | ⟨_ | _, x⟩ <;> simp [flipAt, parNodes]
  | tensor G _, false :: q, hq => by
    have hq' : q ∈ G.parNodes := by simpa [parNodes] using hq
    ext x
    rcases x with _ | ⟨_ | _, x⟩ <;> simp [flipAt, parNodes, parNodes_flipAt hq']
  | tensor _ H, true :: q, hq => by
    have hq' : q ∈ H.parNodes := by simpa [parNodes] using hq
    ext x
    rcases x with _ | ⟨_ | _, x⟩ <;> simp [flipAt, parNodes, parNodes_flipAt hq']
  | par G _, false :: q, hq => by
    have hq' : q ∈ G.parNodes := by simpa [parNodes] using hq
    ext x
    rcases x with _ | ⟨_ | _, x⟩ <;> simp [flipAt, parNodes, parNodes_flipAt hq']
  | par _ H, true :: q, hq => by
    have hq' : q ∈ H.parNodes := by simpa [parNodes] using hq
    ext x
    rcases x with _ | ⟨_ | _, x⟩ <;> simp [flipAt, parNodes, parNodes_flipAt hq']

/-- **Unflipping**: `Unflip F F'` when `F'` is `F` with some pars made into tensors. -/
inductive Unflip : Formula Sym → Formula Sym → Prop
  | leaf (a : Sym) : Unflip (leaf a) (leaf a)
  | tensor {G H G' H' : Formula Sym} : Unflip G G' → Unflip H H' →
      Unflip (tensor G H) (tensor G' H')
  | par {G H G' H' : Formula Sym} : Unflip G G' → Unflip H H' → Unflip (par G H) (par G' H')
  /-- A par made into a tensor. -/
  | flip {G H G' H' : Formula Sym} : Unflip G G' → Unflip H H' →
      Unflip (par G H) (tensor G' H')

theorem Unflip.refl : ∀ F : Formula Sym, Unflip F F
  | Formula.leaf a => .leaf a
  | Formula.tensor G H => .tensor (Unflip.refl G) (Unflip.refl H)
  | Formula.par G H => .par (Unflip.refl G) (Unflip.refl H)

/-- A formula unflips its flips. -/
theorem unflip_flipAt : ∀ (F : Formula Sym) (q : List Bool), Unflip F (F.flipAt q)
  | leaf a, _ => .leaf a
  | tensor G H, [] => Unflip.refl (tensor G H)
  | par G H, [] => .flip (Unflip.refl G) (Unflip.refl H)
  | tensor G H, false :: q => .tensor (unflip_flipAt G q) (Unflip.refl H)
  | tensor G H, true :: q => .tensor (Unflip.refl G) (unflip_flipAt H q)
  | par G H, false :: q => .par (unflip_flipAt G q) (Unflip.refl H)
  | par G H, true :: q => .par (Unflip.refl G) (unflip_flipAt H q)

variable [DecidableEq Sym]

theorem leaves_flipAt : ∀ (F : Formula Sym) (q : List Bool), (F.flipAt q).leaves = F.leaves
  | leaf _, _ => rfl
  | tensor _ _, [] => rfl
  | par _ _, [] => rfl
  | tensor G _, false :: q => by simp only [flipAt, leaves, leaves_flipAt G q]
  | tensor _ H, true :: q => by simp only [flipAt, leaves, leaves_flipAt H q]
  | par G _, false :: q => by simp only [flipAt, leaves, leaves_flipAt G q]
  | par _ H, true :: q => by simp only [flipAt, leaves, leaves_flipAt H q]

theorem distinctLeaves_flipAt : ∀ (F : Formula Sym) (q : List Bool),
    (F.flipAt q).DistinctLeaves ↔ F.DistinctLeaves
  | leaf _, _ => Iff.rfl
  | tensor _ _, [] => Iff.rfl
  | par _ _, [] => Iff.rfl
  | tensor G _, false :: q => by
    simp only [flipAt, DistinctLeaves, distinctLeaves_flipAt G q, leaves_flipAt G q]
  | tensor _ H, true :: q => by
    simp only [flipAt, DistinctLeaves, distinctLeaves_flipAt H q, leaves_flipAt H q]
  | par G _, false :: q => by
    simp only [flipAt, DistinctLeaves, distinctLeaves_flipAt G q, leaves_flipAt G q]
  | par _ H, true :: q => by
    simp only [flipAt, DistinctLeaves, distinctLeaves_flipAt H q, leaves_flipAt H q]

theorem leafPos_flipAt : ∀ (F : Formula Sym) (q : List Bool), (F.flipAt q).leafPos = F.leafPos
  | leaf _, _ => rfl
  | tensor _ _, [] => rfl
  | par _ _, [] => rfl
  | tensor G _, false :: q => by
    funext a
    simp only [flipAt, leafPos, leafPos_flipAt G q, leaves_flipAt G q]
  | tensor _ H, true :: q => by
    funext a
    simp only [flipAt, leafPos, leafPos_flipAt H q]
  | par G _, false :: q => by
    funext a
    simp only [flipAt, leafPos, leafPos_flipAt G q, leaves_flipAt G q]
  | par _ H, true :: q => by
    funext a
    simp only [flipAt, leafPos, leafPos_flipAt H q]

/-- **The par graph of a flip is the par graph with the par flipped.** -/
theorem parGraph_flipAt {F : Formula Sym} {q : List Bool} (hq : q ∈ F.parNodes)
    (L : Finset (Sym × Sym)) : (F.flipAt q).parGraph L = (F.parGraph L).flip q := by
  simp only [parGraph, ParGraph.flip, nodes_flipAt, leafPos_flipAt, tensorEdges_flipAt hq,
    parNodes_flipAt hq, ParGraph.mk.injEq, true_and, and_true]
  ext e
  rcases e with e | p <;> simp

end Formula

namespace ProofLinking

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type v} {atom : Sym → Atom} {s : Sym → Sign}

private theorem forall₂_append_split {α β : Type*} {R : α → β → Prop} {l : List α} {l₁ l₂ : List β}
    (h : List.Forall₂ R l (l₁ ++ l₂)) :
    ∃ m₁ m₂, l = m₁ ++ m₂ ∧ List.Forall₂ R m₁ l₁ ∧ List.Forall₂ R m₂ l₂ :=
  ⟨_, _, (List.take_append_drop l₁.length l).symm, List.forall₂_take_append _ _ _ h,
    List.forall₂_drop_append _ _ _ h⟩

/-- **A proof of a flip gives a proof with mix**, with the same linking: a tensor rule on a
flipped par becomes a mix, an exchange and a par rule. -/
theorem unflip {mix : Bool} {Γ' : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix Γ' L) :
    ∀ {Γ : List (Formula Sym)}, List.Forall₂ Formula.Unflip Γ Γ' →
      ProofLinking atom s true Γ L := by
  induction h with
  | axiomRule hi hj hij =>
    intro Γ hΓ
    rcases hΓ with _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩
    cases h1
    cases h2
    exact .axiomRule hi hj hij
  | par _ ih =>
    intro Γ hΓ
    rcases hΓ with _ | ⟨hX, hΓ₀⟩
    cases hX with
    | par hG hH => exact .par (ih (.cons hG (.cons hH hΓ₀)))
  | tensor _ _ ih1 ih2 =>
    intro Γ hΓ
    rcases hΓ with _ | ⟨hX, hΓ₀⟩
    obtain ⟨Γ₁, Δ₁, rfl, h1, h2⟩ := forall₂_append_split hΓ₀
    cases hX with
    | tensor hG hH => exact .tensor (ih1 (.cons hG h1)) (ih2 (.cons hH h2))
    | flip hG hH =>
      exact .par (.exchange (List.Perm.cons _ List.perm_middle)
        (.mix rfl (ih1 (.cons hG h1)) (ih2 (.cons hH h2))))
  | exchange hp _ ih =>
    intro Γ hΓ
    have hc : Relation.Comp (List.Forall₂ Formula.Unflip) List.Perm Γ _ := ⟨_, hΓ, hp.symm⟩
    rw [List.forall₂_comp_perm_eq_perm_comp_forall₂] at hc
    obtain ⟨m, hm, hm'⟩ := hc
    exact .exchange hm.symm (ih hm')
  | mix _ _ _ ih1 ih2 =>
    intro Γ hΓ
    obtain ⟨Γ₁, Δ₁, rfl, h1, h2⟩ := forall₂_append_split hΓ
    exact .mix rfl (ih1 h1) (ih2 h2)

end ProofLinking

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type v} {atom : Sym → Atom} {s : Sym → Sign}

/-- **Fleury and Retoré's theorem** (cited in Paper III at main 1bc4e5e9, Section 5, the paragraph
"Formulas and proofs", and used for the clause of Lemma 5.3, LOG-048, on mix nets): every mix net
is the linking of a proof with mix. A par is made into a tensor by the cherry lemma
(`cherryLemma`). -/
theorem IsMixNet.proofLinking {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsMixNet atom s F L) : ProofLinking atom s true [F] L := by
  obtain ⟨n, hn⟩ : ∃ n, F.parNodes.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    by_cases hc : ∀ w : Switching F, w.LinksConnect L
    · have hP : IsProofNet atom s F L := ⟨h.1, h.2.1, fun w => ⟨hc w, h.2.2 w⟩⟩
      exact hP.proofLinking.unflip (.cons (Formula.Unflip.refl F) .nil)
    · obtain ⟨w, hw⟩ := not_forall.1 hc
      obtain ⟨hD, hLk, hN⟩ := Formula.isMixNet_iff.1 h
      have hL : ∀ p ∈ L, p.1 ∈ F.leaves ∧ p.2 ∈ F.leaves :=
        fun p hp => ⟨hLk.fst_mem p hp, hLk.snd_mem p hp⟩
      obtain ⟨x, y, hxy, hnxy⟩ := Formula.exists_not_joined hD hL hw
      obtain ⟨q, hq, hfl⟩ := ParGraph.exists_flippable cherryLemma (F.parGraph L)
        (Formula.wellFormed_parGraph hL) hN ⟨w.choice, x, y, hxy, hnxy⟩
      have hN' : ((F.flipAt q).parGraph L).NoCycle := by
        rw [Formula.parGraph_flipAt hq]
        exact (ParGraph.noCycle_flip_iff (Formula.wellFormed_parGraph hL) hN hq).2 hfl
      have h' : IsMixNet atom s (F.flipAt q) L := by
        refine Formula.isMixNet_iff.2 ⟨(Formula.distinctLeaves_flipAt F q).2 hD, ?_, hN'⟩
        rw [Formula.leaves_flipAt]
        exact hLk
      have hlt : (F.flipAt q).parNodes.card < n := by
        rw [Formula.parNodes_flipAt hq, ← hn]
        exact Finset.card_erase_lt_of_mem hq
      exact (ih _ hlt h' rfl).unflip (.cons (Formula.unflip_flipAt F q) .nil)

end TranscendentalSyntax.ProofNets
