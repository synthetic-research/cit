import TranscendentalSyntaxMathlib.ProofNets.MixCounts

/-!
# The nets of proofs

Danos and Regnier's theorem and Fleury and Retoré's theorem in the direction from proofs to nets:
the linking of a proof without mix is a proof net (`ProofLinking.isProofNet`), and the linking of
a proof with mix is a mix net (`ProofLinking.isMixNet`), for a formula with distinct leaves.
Paper III (Logic) at main ade8d9eb cites both theorems in Section 5, in the paragraph "Formulas
and proofs" before Section 5.1, with the definition of proof nets and mix nets (label `def:nets`).
With sequentialization (`IsProofNet.proofLinking` in `Sequentialization.lean`) and Fleury and
Retoré's direction from mix nets to proofs (`IsMixNet.proofLinking` in `MixNets.lean`), this
module states both theorems as equivalences. The proof is combinatorial: it uses no
interpretation and no series. `isProofNet_of_proofLinking` in `Lists/AtOne/Logic/UniformNets.lean`
proves the direction without mix from the semantics.

The proof is by induction on the proof, for a sequent: a switching of a sequent is a switching of
each of its formulas, and its blocks are theirs (`Sequent.SwitchingBlocks`, in `MixCounts.lean`).
`MixCounts.lean` proves there that the pairs of a proof without mix join every two blocks
(`ProofLinking.blocksConnect`); this module proves that the pairs of a proof, with or without
mix, make no cycle.

* **No cycle on the blocks** (`BlocksAcyclic`, `blocksAcyclic_iff_linksAcyclic`,
  `BlocksJoined.eq_of_empty`): every pair is a bridge, its ends lying in blocks that the other
  pairs do not join. At the blocks of a switching of a formula this is the acyclicity of the
  correctness criterion, `Switching.LinksAcyclic`.
* **Projecting onto one premise** (`BlocksJoined.project`, `BlocksAcyclic.of_sides`). At a tensor
  rule and at a mix rule the two premises have disjoint leaves, and a block of the conclusion
  that meets the leaves of one premise is a block of that premise or, at a tensor, the merged
  root block, whose leaves in that premise form its root block. Sending each block of the
  conclusion to itself if it is a block of the premise, and to the root block of the premise
  otherwise, sends a path along the pairs to a path along the pairs of the premise: a step along
  a pair of the other premise joins two blocks that both go to the root block. So a pair of a
  premise that is a bridge there is a bridge in the conclusion.
* **The pairs of a proof make no cycle** (`ProofLinking.blocksAcyclic`,
  `ProofLinking.linksAcyclic`), by induction on the proof. An axiom has two blocks, which only its
  pair joins; a par and an exchange keep the blocks and the pairs; a tensor and a mix combine
  their two premises as above.
* **The theorems** (`ProofLinking.isProofNet`, `ProofLinking.isMixNet`,
  `isProofNet_iff_proofLinking`, `proofLinking_and_not_isProofNet`, `isMixNet_iff_proofLinking`):
  with the connectedness of `ProofLinking.linksConnect` for a proof without mix, the soundness
  halves of the two theorems; the two theorems as equivalences, for a formula with distinct
  leaves; and the need for distinct leaves: two copies of one axiom, joined by a tensor and then
  by two pars, give a proof of `((j ⊗ j) ⅋ i) ⅋ i` whose linking `{(i, j)}` is not a proof net.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Switching`, `Switching.root`, `Switching.others`, `Switching.blocks`,
`Switching.blocks_leaf`, `Switching.blocks_tensor`, `Switching.blocks_left`,
`Switching.blocks_right`, `Switching.root_mem_blocks`, `Switching.mem_blocks_of_mem_others`
(from `Switchings`); `IsLinking`, `IsProofNet`, `IsMixNet`, `Switching.PairJoins`,
`Switching.LinksAcyclic`, `Sequent.leaves`, `Sequent.leaves_cons`, `Sequent.leaves_nil`,
`Sequent.DistinctLeaves`, `Sequent.distinctLeaves_cons`, `Sequent.distinctLeaves_append`,
`Sequent.DistinctLeaves.perm`, `ProofLinking`, `ProofLinking.axiomRule`, `ProofLinking.par`,
`ProofLinking.tensor`, `ProofLinking.mem_leaves`, `ProofLinking.isLinking` (from `Linkings`);
`IsProofNet.proofLinking` (from `Sequentialization`); `IsMixNet.proofLinking` (from `MixNets`);
`Sequent.distinctLeaves_cons_cons_of_par`, `Sequent.distinctLeaves_of_tensor`,
`Sequent.SwitchingBlocks`, `Sequent.switchingBlocks_append`, `Sequent.switchingBlocks_perm`,
`Sequent.SwitchingBlocks.subset_nonempty`, `BlocksJoined`, `ProofLinking.linksConnect` (from
`MixCounts`).
-/

namespace TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type v}

/-! ## No cycle on the blocks -/

/-- The pairs of `L` **make no cycle** on the blocks `B`: every pair is a bridge, its ends lying
in blocks that the other pairs do not join. At the blocks of a switching `w`, this is
`w.LinksAcyclic L` (`blocksAcyclic_iff_linksAcyclic`). -/
def BlocksAcyclic (B : Finset (Finset Sym)) (L : Finset (Sym × Sym)) : Prop :=
  ∀ p ∈ L, ∀ b ∈ B, ∀ b' ∈ B, p.1 ∈ b → p.2 ∈ b' → ¬ BlocksJoined B (L.erase p) b b'

/-- At the blocks of a switching of a formula, making no cycle on the blocks is the acyclicity
of the correctness criterion. -/
theorem blocksAcyclic_iff_linksAcyclic {F : Formula Sym} (w : Switching F)
    (L : Finset (Sym × Sym)) : BlocksAcyclic w.blocks L ↔ w.LinksAcyclic L :=
  Iff.rfl

namespace BlocksJoined

omit [DecidableEq Sym] in
/-- Without pairs, a path of blocks stays at its first block. -/
theorem eq_of_empty {B : Finset (Finset Sym)} {b b' : Finset Sym}
    (h : BlocksJoined B ∅ b b') : b' = b :=
  (Relation.reflTransGen_iff_eq fun _ ⟨_, _, q, hq, _⟩ => Finset.notMem_empty q hq).1 h

omit [DecidableEq Sym] in
/-- **Projecting a path of blocks onto one side.** Let the blocks of `B` lie in the leaves `X`,
and let each block of `C` that meets `X` be a block of `B` or have its leaves in `X` in one block
`r` of `B`. If each pair of `M` is a pair of `L` with its ends in `X` or has no end in `X`, then
two blocks of `C` that the pairs of `M` join, with leaves `x` and `x'` in `X`, give two blocks of
`B` that contain `x` and `x'` and that the pairs of `L` join. Each block of `C` goes to itself if
it is a block of `B`, and to `r` otherwise: a step along a pair of `L` goes to a step, and a step
along a pair with no end in `X` joins two blocks outside `B`, which both go to `r`. -/
theorem project {C B : Finset (Finset Sym)} {X r : Finset Sym} {M L : Finset (Sym × Sym)}
    (hB : ∀ c ∈ B, c ⊆ X) (hC : ∀ c ∈ C, ∀ x ∈ c, x ∈ X → c ∈ B ∨ (r ∈ B ∧ x ∈ r))
    (hM : ∀ q ∈ M, (q ∈ L ∧ q.1 ∈ X ∧ q.2 ∈ X) ∨ (q.1 ∉ X ∧ q.2 ∉ X))
    {b b' : Finset Sym} (h : BlocksJoined C M b b') (hb : b ∈ C) (hb' : b' ∈ C) {x x' : Sym}
    (hx : x ∈ b) (hxX : x ∈ X) (hx' : x' ∈ b') (hx'X : x' ∈ X) :
    ∃ c ∈ B, ∃ c' ∈ B, x ∈ c ∧ x' ∈ c' ∧ BlocksJoined B L c c' := by
  classical
  -- each block of `C` goes to itself if it is a block of `B`, and to `r` otherwise
  let φ : Finset Sym → Finset Sym := fun c => if c ∈ B then c else r
  -- a block of `C` with a leaf `y` in `X` goes to a block of `B` that contains `y`
  have hin : ∀ c ∈ C, ∀ y ∈ c, y ∈ X → φ c ∈ B ∧ y ∈ φ c := by
    intro c hc y hyc hyX
    by_cases hcB : c ∈ B
    · simp only [φ, ite_eq_left hcB]
      exact ⟨hcB, hyc⟩
    · simp only [φ, ite_eq_right hcB]
      exact (hC c hc y hyc hyX).resolve_left hcB
  -- a block with a leaf outside `X` is not a block of `B`, and goes to `r`
  have hout : ∀ c, ∀ y ∈ c, y ∉ X → φ c = r := fun c y hyc hyX =>
    ite_eq_right fun hcB => hyX (hB c hcB hyc)
  have key : ∀ {d}, BlocksJoined C M b d → BlocksJoined B L (φ b) (φ d) := by
    intro d hd
    induction hd with
    | refl => exact .refl
    | @tail c c' _ hcc' ih =>
      obtain ⟨hc, hc', q, hq, hqj⟩ := hcc'
      rcases hM q hq with ⟨hqL, hq1, hq2⟩ | ⟨hq1, hq2⟩
      · rcases hqj with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact ih.tail ⟨(hin c hc _ h1 hq1).1, (hin c' hc' _ h2 hq2).1, q, hqL,
            Or.inl ⟨(hin c hc _ h1 hq1).2, (hin c' hc' _ h2 hq2).2⟩⟩
        · exact ih.tail ⟨(hin c hc _ h2 hq2).1, (hin c' hc' _ h1 hq1).1, q, hqL,
            Or.inr ⟨(hin c hc _ h2 hq2).2, (hin c' hc' _ h1 hq1).2⟩⟩
      · have e : φ c' = φ c := by
          rcases hqj with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · rw [hout c' _ h2 hq2, hout c _ h1 hq1]
          · rw [hout c' _ h1 hq1, hout c _ h2 hq2]
        rw [e]
        exact ih
  exact ⟨φ b, (hin b hb x hx hxX).1, φ b', (hin b' hb' x' hx' hx'X).1, (hin b hb x hx hxX).2,
    (hin b' hb' x' hx' hx'X).2, key h⟩

end BlocksJoined

/-- **No cycle across two sides.** Let the leaves `X₁` and `X₂` be disjoint; let the pairs of
`L₁` and the blocks of `B₁` lie in `X₁`, and those of `L₂` and `B₂` in `X₂`; and let each block
of `C` that meets `X₁` be a block of `B₁` or have its leaves in `X₁` in one block `r₁` of `B₁`,
and likewise for `X₂`, `B₂` and `r₂`. If the pairs of `L₁` make no cycle on `B₁`, and those of
`L₂` none on `B₂`, then the pairs of `L₁ ∪ L₂` make none on `C`: a path around a pair of `L₁`
projects onto a path of `B₁` around it (`BlocksJoined.project`), and likewise for `L₂`. -/
theorem BlocksAcyclic.of_sides {C B₁ B₂ : Finset (Finset Sym)} {X₁ X₂ r₁ r₂ : Finset Sym}
    {L₁ L₂ : Finset (Sym × Sym)} (h₁ : BlocksAcyclic B₁ L₁) (h₂ : BlocksAcyclic B₂ L₂)
    (hX : Disjoint X₁ X₂) (hB₁ : ∀ c ∈ B₁, c ⊆ X₁) (hB₂ : ∀ c ∈ B₂, c ⊆ X₂)
    (hL₁ : ∀ q ∈ L₁, q.1 ∈ X₁ ∧ q.2 ∈ X₁) (hL₂ : ∀ q ∈ L₂, q.1 ∈ X₂ ∧ q.2 ∈ X₂)
    (hC₁ : ∀ c ∈ C, ∀ x ∈ c, x ∈ X₁ → c ∈ B₁ ∨ (r₁ ∈ B₁ ∧ x ∈ r₁))
    (hC₂ : ∀ c ∈ C, ∀ x ∈ c, x ∈ X₂ → c ∈ B₂ ∨ (r₂ ∈ B₂ ∧ x ∈ r₂)) :
    BlocksAcyclic C (L₁ ∪ L₂) := by
  intro p hp b hb b' hb' h1 h2 hj
  rcases Finset.mem_union.1 hp with hp | hp
  · -- a pair of `L₁`: the other pairs are pairs of `L₁`, or have no end in `X₁`
    have hM : ∀ q ∈ (L₁ ∪ L₂).erase p,
        (q ∈ L₁.erase p ∧ q.1 ∈ X₁ ∧ q.2 ∈ X₁) ∨ (q.1 ∉ X₁ ∧ q.2 ∉ X₁) := by
      intro q hq
      obtain ⟨hqp, hq⟩ := Finset.mem_erase.1 hq
      rcases Finset.mem_union.1 hq with hq | hq
      · exact Or.inl ⟨Finset.mem_erase.2 ⟨hqp, hq⟩, hL₁ q hq⟩
      · exact Or.inr ⟨fun h => Finset.disjoint_left.1 hX h (hL₂ q hq).1,
          fun h => Finset.disjoint_left.1 hX h (hL₂ q hq).2⟩
    obtain ⟨c, hc, c', hc', h1', h2', hj'⟩ :=
      hj.project hB₁ hC₁ hM hb hb' h1 (hL₁ p hp).1 h2 (hL₁ p hp).2
    exact h₁ p hp c hc c' hc' h1' h2' hj'
  · -- a pair of `L₂`: the other pairs are pairs of `L₂`, or have no end in `X₂`
    have hM : ∀ q ∈ (L₁ ∪ L₂).erase p,
        (q ∈ L₂.erase p ∧ q.1 ∈ X₂ ∧ q.2 ∈ X₂) ∨ (q.1 ∉ X₂ ∧ q.2 ∉ X₂) := by
      intro q hq
      obtain ⟨hqp, hq⟩ := Finset.mem_erase.1 hq
      rcases Finset.mem_union.1 hq with hq | hq
      · exact Or.inr ⟨fun h => Finset.disjoint_right.1 hX h (hL₁ q hq).1,
          fun h => Finset.disjoint_right.1 hX h (hL₁ q hq).2⟩
      · exact Or.inl ⟨Finset.mem_erase.2 ⟨hqp, hq⟩, hL₂ q hq⟩
    obtain ⟨c, hc, c', hc', h1', h2', hj'⟩ :=
      hj.project hB₂ hC₂ hM hb hb' h1 (hL₂ p hp).1 h2 (hL₂ p hp).2
    exact h₂ p hp c hc c' hc' h1' h2' hj'

/-! ## The pairs of a proof make no cycle -/

section Proofs

variable {atom : Sym → Atom} {s : Sym → Sign}

/-- **The pairs of a proof make no cycle** at any switching of its conclusion: for a proof, with
or without mix, of a sequent with distinct leaves, every pair of its linking is a bridge on the
blocks of every switching of the sequent. By induction on the proof. An axiom `⊢ α*, α` has the
two blocks `{j}` and `{i}`, which only its pair joins; a par and an exchange keep the blocks and
the pairs; at a tensor and at a mix, the two premises have disjoint leaves, and a path around a
pair of one premise projects onto a path of that premise around it (`BlocksAcyclic.of_sides`).
At a tensor, the merged root block projects onto the root block of the premise. -/
theorem ProofLinking.blocksAcyclic {mix : Bool} {Γ : List (Formula Sym)}
    {L : Finset (Sym × Sym)} (h : ProofLinking atom s mix Γ L) (hΓ : Sequent.DistinctLeaves Γ) :
    ∀ B, Sequent.SwitchingBlocks Γ B → BlocksAcyclic B L := by
  induction h with
  | @axiomRule i j hi hj _ =>
    rintro B ⟨wj, _, ⟨wi, B', hB', rfl⟩, rfl⟩
    rw [show B' = ∅ from hB']
    cases wj
    cases wi
    simp only [Switching.blocks_leaf, Finset.union_empty]
    intro p hp b hb b' hb' h1 h2 hpath
    rw [Finset.mem_singleton] at hp
    subst hp
    rw [Finset.erase_singleton] at hpath
    -- without its only pair, a path of blocks stays at its first block
    obtain rfl := hpath.eq_of_empty
    -- the two leaves of the axiom differ, as their signs do
    have hij : i ≠ j := fun e => by
      rw [e, hj] at hi
      cases hi
    simp only [Finset.mem_union, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hij (Finset.mem_singleton.1 h1)
    · exact hij (Finset.mem_singleton.1 h2).symm
  | par _ ih =>
    rintro B ⟨w, B', hB', rfl⟩
    have hD := Sequent.distinctLeaves_cons_cons_of_par hΓ
    cases w with
    | left g k =>
      rw [Switching.blocks_left, Finset.union_assoc]
      exact ih hD _ ⟨g, k.blocks ∪ B', ⟨k, B', hB', rfl⟩, rfl⟩
    | right g k =>
      rw [Switching.blocks_right, Finset.union_assoc]
      exact ih hD _ ⟨g, k.blocks ∪ B', ⟨k, B', hB', rfl⟩, rfl⟩
  | @tensor G H Γ Δ L L' h₁ h₂ ih ih' =>
    rintro B ⟨w, B₀, hB₀, rfl⟩
    obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := Sequent.switchingBlocks_append.1 hB₀
    obtain ⟨hD₁, hD₂, hd⟩ := Sequent.distinctLeaves_of_tensor hΓ
    cases w with
    | tensor g k =>
      have hS₁ := Sequent.SwitchingBlocks.subset_nonempty (Γ := G :: Γ) ⟨g, B₁, hB₁, rfl⟩ hD₁
      have hS₂ := Sequent.SwitchingBlocks.subset_nonempty (Γ := H :: Δ) ⟨k, B₂, hB₂, rfl⟩ hD₂
      -- the blocks of one premise hold no leaf of the other
      have hX₁ : ∀ {c}, c ∈ g.blocks ∪ B₁ → ∀ {x}, x ∈ c → x ∉ Sequent.leaves (H :: Δ) :=
        fun hc _ hx hxX => Finset.disjoint_right.1 hd hxX ((hS₁ _ hc).1 hx)
      have hX₂ : ∀ {c}, c ∈ k.blocks ∪ B₂ → ∀ {x}, x ∈ c → x ∉ Sequent.leaves (G :: Γ) :=
        fun hc _ hx hxX => Finset.disjoint_left.1 hd hxX ((hS₂ _ hc).1 hx)
      rw [Switching.blocks_tensor]
      refine BlocksAcyclic.of_sides (r₁ := g.root) (r₂ := k.root) (ih hD₁ _ ⟨g, B₁, hB₁, rfl⟩)
        (ih' hD₂ _ ⟨k, B₂, hB₂, rfl⟩) hd (fun c hc => (hS₁ c hc).1) (fun c hc => (hS₂ c hc).1)
        (fun q hq => ⟨(h₁.mem_leaves q hq).1, (h₁.mem_leaves q hq).2.1⟩)
        (fun q hq => ⟨(h₂.mem_leaves q hq).1, (h₂.mem_leaves q hq).2.1⟩) ?_ ?_
      · -- a block of the conclusion with a leaf of `G, Γ`
        intro c hc x hxc hxX
        simp only [Finset.mem_union, Finset.mem_insert] at hc
        rcases hc with (rfl | hc | hc) | hc | hc
        · rcases Finset.mem_union.1 hxc with hx | hx
          · exact Or.inr ⟨Finset.mem_union_left _ g.root_mem_blocks, hx⟩
          · exact absurd hxX (hX₂ (Finset.mem_union_left _ k.root_mem_blocks) hx)
        · exact Or.inl (Finset.mem_union_left _ (g.mem_blocks_of_mem_others hc))
        · exact absurd hxX (hX₂ (Finset.mem_union_left _ (k.mem_blocks_of_mem_others hc)) hxc)
        · exact Or.inl (Finset.mem_union_right _ hc)
        · exact absurd hxX (hX₂ (Finset.mem_union_right _ hc) hxc)
      · -- a block of the conclusion with a leaf of `H, Δ`
        intro c hc x hxc hxX
        simp only [Finset.mem_union, Finset.mem_insert] at hc
        rcases hc with (rfl | hc | hc) | hc | hc
        · rcases Finset.mem_union.1 hxc with hx | hx
          · exact absurd hxX (hX₁ (Finset.mem_union_left _ g.root_mem_blocks) hx)
          · exact Or.inr ⟨Finset.mem_union_left _ k.root_mem_blocks, hx⟩
        · exact absurd hxX (hX₁ (Finset.mem_union_left _ (g.mem_blocks_of_mem_others hc)) hxc)
        · exact Or.inl (Finset.mem_union_left _ (k.mem_blocks_of_mem_others hc))
        · exact absurd hxX (hX₁ (Finset.mem_union_right _ hc) hxc)
        · exact Or.inl (Finset.mem_union_right _ hc)
  | exchange hp _ ih =>
    intro B hB
    exact ih (hΓ.perm hp.symm) B ((Sequent.switchingBlocks_perm hp).2 hB)
  | @mix Γ Δ L L' _ h₁ h₂ ih ih' =>
    intro B hB
    obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := Sequent.switchingBlocks_append.1 hB
    obtain ⟨hΓ', hΔ', hd⟩ := Sequent.distinctLeaves_append.1 hΓ
    have hS₁ := hB₁.subset_nonempty hΓ'
    have hS₂ := hB₂.subset_nonempty hΔ'
    refine BlocksAcyclic.of_sides (r₁ := ∅) (r₂ := ∅) (ih hΓ' B₁ hB₁) (ih' hΔ' B₂ hB₂) hd
      (fun c hc => (hS₁ c hc).1) (fun c hc => (hS₂ c hc).1)
      (fun q hq => ⟨(h₁.mem_leaves q hq).1, (h₁.mem_leaves q hq).2.1⟩)
      (fun q hq => ⟨(h₂.mem_leaves q hq).1, (h₂.mem_leaves q hq).2.1⟩) ?_ ?_
    · -- a block of the conclusion with a leaf of `Γ` is a block of `Γ`
      intro c hc x hxc hxX
      rcases Finset.mem_union.1 hc with hc | hc
      · exact Or.inl hc
      · exact absurd ((hS₂ c hc).1 hxc) (Finset.disjoint_left.1 hd hxX)
    · -- a block of the conclusion with a leaf of `Δ` is a block of `Δ`
      intro c hc x hxc hxX
      rcases Finset.mem_union.1 hc with hc | hc
      · exact absurd ((hS₁ c hc).1 hxc) (Finset.disjoint_right.1 hd hxX)
      · exact Or.inl hc

/-- A formula with distinct leaves is a sequent with distinct leaves. -/
private theorem distinctLeaves_singleton {F : Formula Sym} (hF : F.DistinctLeaves) :
    Sequent.DistinctLeaves [F] :=
  Sequent.distinctLeaves_cons.2 ⟨hF, by simp, by simp [Sequent.DistinctLeaves]⟩

/-- **The pairs of a proof make no cycle** at any switching of its conclusion, a formula with
distinct leaves: with or without mix, every pair of its linking is a bridge. -/
theorem ProofLinking.linksAcyclic {mix : Bool} {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix [F] L) (hF : F.DistinctLeaves) (w : Switching F) :
    w.LinksAcyclic L := by
  have h' := h.blocksAcyclic (distinctLeaves_singleton hF) (w.blocks ∪ ∅) ⟨w, ∅, rfl, rfl⟩
  rw [Finset.union_empty] at h'
  exact h'

/-- The linking of a proof of a formula with distinct leaves is a linking of its leaves. -/
private theorem ProofLinking.isLinking_singleton {mix : Bool} {F : Formula Sym}
    {L : Finset (Sym × Sym)} (h : ProofLinking atom s mix [F] L) (hF : F.DistinctLeaves) :
    IsLinking atom s F.leaves L := by
  have hL := h.isLinking (distinctLeaves_singleton hF)
  rwa [Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty] at hL

/-- **The linking of a proof without mix is a proof net**, for a formula with distinct leaves:
the soundness half of Danos and Regnier's theorem, which Paper III (Logic) at main ade8d9eb cites
in Section 5, the paragraph "Formulas and proofs". Its pairs join every two blocks of every
switching (`ProofLinking.linksConnect`) and make no cycle (`ProofLinking.linksAcyclic`). -/
theorem ProofLinking.isProofNet {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s false [F] L) (hF : F.DistinctLeaves) : IsProofNet atom s F L :=
  ⟨hF, h.isLinking_singleton hF, fun w => ⟨h.linksConnect hF w, h.linksAcyclic hF w⟩⟩

/-- **The linking of a proof with mix is a mix net**, for a formula with distinct leaves: the
soundness half of Fleury and Retoré's theorem, which Paper III (Logic) at main ade8d9eb cites in
Section 5, the paragraph "Formulas and proofs". The proof may use the mix rule or not: its pairs
make no cycle at any switching (`ProofLinking.linksAcyclic`). -/
theorem ProofLinking.isMixNet {mix : Bool} {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix [F] L) (hF : F.DistinctLeaves) : IsMixNet atom s F L :=
  ⟨hF, h.isLinking_singleton hF, h.linksAcyclic hF⟩

end Proofs

/-! ## Danos and Regnier's theorem and Fleury and Retoré's theorem -/

/-- **Danos and Regnier's theorem without mix** (cited by Paper III (Logic) at main ade8d9eb,
Section 5, the paragraph "Formulas and proofs"), for a formula with distinct leaves: its proof
nets are the linkings of its proofs without mix. Sequentialization gives one direction
(`IsProofNet.proofLinking`) and `ProofLinking.isProofNet` the other. -/
theorem isProofNet_iff_proofLinking {atom : Sym → Atom} {s : Sym → Sign} {F : Formula Sym}
    (hF : F.DistinctLeaves) {L : Finset (Sym × Sym)} :
    IsProofNet atom s F L ↔ ProofLinking atom s false [F] L :=
  ⟨IsProofNet.proofLinking, fun h => h.isProofNet hF⟩

/-- **The equivalence needs distinct leaves.** Two copies of one axiom `⊢ j, i`, joined by a
tensor and then by two pars, give a proof of `((j ⊗ j) ⅋ i) ⅋ i` whose linking is `{(i, j)}`, as
the union of the two linkings merges the copies; it is not a proof net, as the leaves repeat. -/
theorem proofLinking_and_not_isProofNet {atom : Sym → Atom} {s : Sym → Sign} {i j : Sym}
    (hi : s i = .pos) (hj : s j = .neg) (hij : atom i = atom j) :
    ProofLinking atom s false [.par (.par (.tensor (.leaf j) (.leaf j)) (.leaf i)) (.leaf i)]
        {(i, j)} ∧
      ¬ IsProofNet atom s (.par (.par (.tensor (.leaf j) (.leaf j)) (.leaf i)) (.leaf i))
        {(i, j)} := by
  refine ⟨?_, fun h => ?_⟩
  · have ha : ProofLinking atom s false [.leaf j, .leaf i] {(i, j)} := .axiomRule hi hj hij
    have ht := ProofLinking.tensor ha ha
    rw [Finset.union_self] at ht
    exact .par (.par ht)
  · have hd : Disjoint ({j} : Finset Sym) {j} := h.1.1.1.2.2
    exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self j) (Finset.mem_singleton_self j)

/-- **Fleury and Retoré's theorem** (cited by Paper III (Logic) at main ade8d9eb, Section 5, the
paragraph "Formulas and proofs"), for a formula with distinct leaves: its mix nets are the
linkings of its proofs with mix. `IsMixNet.proofLinking` gives one direction and
`ProofLinking.isMixNet` the other. -/
theorem isMixNet_iff_proofLinking {atom : Sym → Atom} {s : Sym → Sign} {F : Formula Sym}
    (hF : F.DistinctLeaves) {L : Finset (Sym × Sym)} :
    IsMixNet atom s F L ↔ ProofLinking atom s true [F] L :=
  ⟨IsMixNet.proofLinking, fun h => h.isMixNet hF⟩

end TranscendentalSyntax.ProofNets
