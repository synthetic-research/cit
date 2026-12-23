import TranscendentalSyntaxMathlib.ProofNets.MixNets
import TranscendentalSyntaxMathlib.ProofNets.Sequentialization

/-!
# Counting the mix rules of a proof

Paper III (Logic) at main c907da17, Section 5, the subsection "Every formula in the third class",
the paragraph "Mix nets and proof nets", which Theorem 5.84 (LOG-194) uses: the proofs with a
count of their mix rules, the count, and that every proof of a mix net that is not a proof net
uses the mix rule.

* **Counted proofs** (`CountedProofLinking`, `CountedProofLinking.proofLinking`,
  `CountedProofLinking.proofLinking_false`, `ProofLinking.exists_counted`): the linking of a proof
  with `m` mix rules. Every proof has a count, `0` for a proof without mix, and a proof with no mix
  rule is a proof without mix.
* **The count** (`Sequent.tensors`, `CountedProofLinking.card_eq`): Paper III's "the number of
  axioms minus the number of tensors and of mix rules is `1` for an axiom, and the par, the tensor
  and the mix rule keep it": a proof of a sequent with distinct leaves, `t` tensors and `m` mix
  rules has `t + m + 1` axioms.
* **A proof without mix connects every switching** (`Sequent.SwitchingBlocks`, `BlocksJoined`,
  `BlocksConnect`, `ProofLinking.blocksConnect`, `ProofLinking.linksConnect`): at every switching of
  the conclusion of a proof without mix, the pairs of its linking join every two blocks. By
  induction on the proof; at a tensor, the two premises' graphs are connected and share the merged
  root block. This is the half of the soundness of Danos and Regnier's criterion that the count
  needs; the other half, that no switching has a cycle, holds for mix nets by definition.
  `NetsOfProofs.lean` proves that other half for every proof, with or without mix, on the same
  switchings of sequents (`ProofLinking.blocksAcyclic`).
* **Mix nets and proof nets** (`IsMixNet.isProofNet_of_proofLinking`,
  `IsMixNet.pos_of_countedProofLinking`, `IsMixNet.exists_countedProofLinking`,
  `IsProofNet.countedProofLinking`): a mix net with a proof without mix is a proof net, so every
  proof of a mix net that is not a proof net uses the mix rule, and such a proof exists by Fleury
  and Retoré's theorem (`IsMixNet.proofLinking`); a proof net has a proof with no mix rule, by
  sequentialization (`IsProofNet.proofLinking`). Paper III obtains the first fact from the count
  of components of a forest; here it comes from connectedness.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Formula.tensors`, `Switching`, `Switching.blocks`, `Switching.root`,
`Switching.others`, `Switching.blocks_leaf`, `Switching.blocks_tensor`, `Switching.blocks_left`,
`Switching.blocks_right`, `Switching.root_mem_blocks`, `Switching.mem_blocks_of_mem_others`,
`Switching.wellFormed`, `Switching.PairJoins`, `Switching.LinksConnect`, `Sequent.leaves`,
`Sequent.DistinctLeaves`, `Sequent.distinctLeaves_cons`, `Sequent.distinctLeaves_append`,
`Sequent.DistinctLeaves.perm`, `ProofLinking`, `ProofLinking.disjoint_of_disjoint_leaves`,
`IsProofNet`, `IsMixNet` (from `Switchings`, `FormulaSteps` and `Linkings`);
`IsMixNet.proofLinking` (from `MixNets`); `IsProofNet.proofLinking` (from `Sequentialization`).
-/

namespace TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type v}

/-! ## Counted proofs -/

/-- **The linking of a proof with `m` mix rules** (Paper III at main c907da17, the paragraph "Mix
nets and proof nets"): `CountedProofLinking atom s m Γ L` says that `L` is the linking of a proof of
the sequent `Γ` with the rules axiom, par, tensor, exchange and mix, `m` of them mix rules. -/
inductive CountedProofLinking (atom : Sym → Atom) (s : Sym → Sign) :
    ℕ → List (Formula Sym) → Finset (Sym × Sym) → Prop
  | axiomRule {i j : Sym} : s i = .pos → s j = .neg → atom i = atom j →
      CountedProofLinking atom s 0 [.leaf j, .leaf i] {(i, j)}
  | par {m : ℕ} {G H : Formula Sym} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)} :
      CountedProofLinking atom s m (G :: H :: Γ) L →
      CountedProofLinking atom s m (.par G H :: Γ) L
  | tensor {m m' : ℕ} {G H : Formula Sym} {Γ Δ : List (Formula Sym)}
      {L L' : Finset (Sym × Sym)} :
      CountedProofLinking atom s m (G :: Γ) L → CountedProofLinking atom s m' (H :: Δ) L' →
      CountedProofLinking atom s (m + m') (.tensor G H :: (Γ ++ Δ)) (L ∪ L')
  | exchange {m : ℕ} {Γ Δ : List (Formula Sym)} {L : Finset (Sym × Sym)} :
      Γ.Perm Δ → CountedProofLinking atom s m Γ L → CountedProofLinking atom s m Δ L
  | mix {m m' : ℕ} {Γ Δ : List (Formula Sym)} {L L' : Finset (Sym × Sym)} :
      CountedProofLinking atom s m Γ L → CountedProofLinking atom s m' Δ L' →
      CountedProofLinking atom s (m + m' + 1) (Γ ++ Δ) (L ∪ L')

variable {atom : Sym → Atom} {s : Sym → Sign}

namespace CountedProofLinking

/-- A proof with its mix rules counted is a proof with mix. -/
theorem proofLinking {m : ℕ} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : CountedProofLinking atom s m Γ L) : ProofLinking atom s true Γ L := by
  induction h with
  | axiomRule hi hj hij => exact .axiomRule hi hj hij
  | par _ ih => exact .par ih
  | tensor _ _ ih ih' => exact .tensor ih ih'
  | exchange hp _ ih => exact .exchange hp ih
  | mix _ _ ih ih' => exact .mix rfl ih ih'

/-- A proof with no mix rule is a proof without mix. -/
theorem proofLinking_false {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : CountedProofLinking atom s 0 Γ L) : ProofLinking atom s false Γ L := by
  suffices ∀ {m Γ L}, CountedProofLinking atom s m Γ L → m = 0 → ProofLinking atom s false Γ L
    from this h rfl
  intro m Γ L h
  induction h with
  | axiomRule hi hj hij => exact fun _ => .axiomRule hi hj hij
  | par _ ih => exact fun hm => .par (ih hm)
  | tensor _ _ ih ih' => exact fun hm => .tensor (ih (by omega)) (ih' (by omega))
  | exchange hp _ ih => exact fun hm => .exchange hp (ih hm)
  | mix _ _ _ _ => exact fun hm => absurd hm (by omega)

end CountedProofLinking

/-- **Every proof has a count of its mix rules**, `0` for a proof without mix. -/
theorem ProofLinking.exists_counted {mix : Bool} {Γ : List (Formula Sym)}
    {L : Finset (Sym × Sym)} (h : ProofLinking atom s mix Γ L) :
    ∃ m, CountedProofLinking atom s m Γ L ∧ (mix = false → m = 0) := by
  induction h with
  | axiomRule hi hj hij => exact ⟨0, .axiomRule hi hj hij, fun _ => rfl⟩
  | par _ ih =>
    obtain ⟨m, hm, h0⟩ := ih
    exact ⟨m, .par hm, h0⟩
  | tensor _ _ ih ih' =>
    obtain ⟨m, hm, h0⟩ := ih
    obtain ⟨m', hm', h0'⟩ := ih'
    exact ⟨m + m', .tensor hm hm', fun h => by rw [h0 h, h0' h]⟩
  | exchange hp _ ih =>
    obtain ⟨m, hm, h0⟩ := ih
    exact ⟨m, .exchange hp hm, h0⟩
  | mix hmix _ _ ih ih' =>
    obtain ⟨m, hm, -⟩ := ih
    obtain ⟨m', hm', -⟩ := ih'
    exact ⟨m + m' + 1, .mix hm hm', fun h => absurd (hmix.symm.trans h) (by decide)⟩

/-! ## The count -/

omit [DecidableEq Sym] in
/-- **The number of tensors of a sequent.** -/
def Sequent.tensors (Γ : List (Formula Sym)) : ℕ :=
  (Γ.map Formula.tensors).sum

/-- The leaves of `G ⅋ H, Γ` are distinct exactly when those of `G, H, Γ` are. -/
theorem Sequent.distinctLeaves_cons_cons_of_par {G H : Formula Sym} {Γ : List (Formula Sym)}
    (h : Sequent.DistinctLeaves (.par G H :: Γ)) : Sequent.DistinctLeaves (G :: H :: Γ) := by
  obtain ⟨⟨hG, hH, hGH⟩, hd, hΓ⟩ := Sequent.distinctLeaves_cons.1 h
  simp only [Formula.leaves, Finset.disjoint_union_left] at hd
  exact Sequent.distinctLeaves_cons.2 ⟨hG, by
    rw [Sequent.leaves_cons, Finset.disjoint_union_right]; exact ⟨hGH, hd.1⟩,
    Sequent.distinctLeaves_cons.2 ⟨hH, hd.2, hΓ⟩⟩

/-- The premises of a tensor rule with a conclusion with distinct leaves have distinct leaves,
and disjoint ones. -/
theorem Sequent.distinctLeaves_of_tensor {G H : Formula Sym} {Γ Δ : List (Formula Sym)}
    (h : Sequent.DistinctLeaves (.tensor G H :: (Γ ++ Δ))) :
    Sequent.DistinctLeaves (G :: Γ) ∧ Sequent.DistinctLeaves (H :: Δ) ∧
      Disjoint (Sequent.leaves (G :: Γ)) (Sequent.leaves (H :: Δ)) := by
  obtain ⟨⟨hG, hH, hGH⟩, hd, hΓΔ⟩ := Sequent.distinctLeaves_cons.1 h
  obtain ⟨hΓ, hΔ, hd'⟩ := Sequent.distinctLeaves_append.1 hΓΔ
  simp only [Formula.leaves, Sequent.leaves_append, Finset.disjoint_union_left,
    Finset.disjoint_union_right] at hd
  refine ⟨Sequent.distinctLeaves_cons.2 ⟨hG, hd.1.1, hΓ⟩,
    Sequent.distinctLeaves_cons.2 ⟨hH, hd.2.2, hΔ⟩, ?_⟩
  simp only [Sequent.leaves_cons, Finset.disjoint_union_left, Finset.disjoint_union_right]
  exact ⟨⟨hGH, hd.1.2.symm⟩, ⟨hd.2.1, hd'⟩⟩

/-- **The count of mix rules** (Paper III at main c907da17, the paragraph "Mix nets and proof
nets": "the number of axioms minus the number of tensors and of mix rules is `1` for an axiom, and
the par, the tensor and the mix rule keep it"): a proof of a sequent with distinct leaves, `t`
tensors and `m` mix rules has `t + m + 1` axioms. So a proof of a formula with `n` leaves and `t`
tensors uses the mix rule `n/2 - t - 1` times. -/
theorem CountedProofLinking.card_eq {m : ℕ} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : CountedProofLinking atom s m Γ L) (hΓ : Sequent.DistinctLeaves Γ) :
    L.card = Sequent.tensors Γ + m + 1 := by
  induction h with
  | axiomRule => simp [Sequent.tensors, Formula.tensors]
  | par _ ih =>
    rw [ih (Sequent.distinctLeaves_cons_cons_of_par hΓ)]
    simp only [Sequent.tensors, List.map_cons, List.sum_cons, Formula.tensors]
    omega
  | tensor h₁ h₂ ih ih' =>
    obtain ⟨hD₁, hD₂, hd⟩ := Sequent.distinctLeaves_of_tensor hΓ
    rw [Finset.card_union_of_disjoint
      (h₁.proofLinking.disjoint_of_disjoint_leaves h₂.proofLinking hd), ih hD₁, ih' hD₂]
    simp only [Sequent.tensors, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      Formula.tensors]
    omega
  | exchange hp _ ih =>
    rw [ih (hΓ.perm hp.symm), Sequent.tensors, Sequent.tensors, (hp.map _).sum_eq]
  | mix h₁ h₂ ih ih' =>
    obtain ⟨hΓ', hΔ', hd⟩ := Sequent.distinctLeaves_append.1 hΓ
    rw [Finset.card_union_of_disjoint
      (h₁.proofLinking.disjoint_of_disjoint_leaves h₂.proofLinking hd), ih hΓ', ih' hΔ']
    simp only [Sequent.tensors, List.map_append, List.sum_append]
    omega

/-! ## A proof without mix connects every switching -/

/-- **The blocks of a switching of a sequent**: `SwitchingBlocks Γ B` when `B` is the union of
the blocks of a switching of each formula of `Γ`. -/
def Sequent.SwitchingBlocks : List (Formula Sym) → Finset (Finset Sym) → Prop
  | [] => fun B => B = ∅
  | G :: Γ => fun B => ∃ w : Switching G, ∃ B', Sequent.SwitchingBlocks Γ B' ∧ B = w.blocks ∪ B'

namespace Sequent

theorem switchingBlocks_cons {G : Formula Sym} {Γ : List (Formula Sym)}
    {B : Finset (Finset Sym)} :
    SwitchingBlocks (G :: Γ) B ↔ ∃ w : Switching G, ∃ B', SwitchingBlocks Γ B' ∧ B = w.blocks ∪ B' :=
  Iff.rfl

theorem switchingBlocks_append : ∀ {Γ Δ : List (Formula Sym)} {B : Finset (Finset Sym)},
    SwitchingBlocks (Γ ++ Δ) B ↔
      ∃ B₁ B₂, SwitchingBlocks Γ B₁ ∧ SwitchingBlocks Δ B₂ ∧ B = B₁ ∪ B₂
  | [], Δ, B => by
    constructor
    · intro h
      exact ⟨∅, B, rfl, h, (Finset.empty_union B).symm⟩
    · rintro ⟨B₁, B₂, h₁, h₂, rfl⟩
      rw [show B₁ = ∅ from h₁, Finset.empty_union]
      exact h₂
  | G :: Γ, Δ, B => by
    rw [List.cons_append, switchingBlocks_cons]
    constructor
    · rintro ⟨w, B', hB', rfl⟩
      obtain ⟨B₁, B₂, h₁, h₂, rfl⟩ := (switchingBlocks_append (Γ := Γ)).1 hB'
      exact ⟨w.blocks ∪ B₁, B₂, ⟨w, B₁, h₁, rfl⟩, h₂, (Finset.union_assoc _ _ _).symm⟩
    · rintro ⟨_, B₂, ⟨w, B₁, h₁, rfl⟩, h₂, rfl⟩
      exact ⟨w, B₁ ∪ B₂, (switchingBlocks_append (Γ := Γ)).2 ⟨B₁, B₂, h₁, h₂, rfl⟩,
        Finset.union_assoc _ _ _⟩

theorem switchingBlocks_perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ)
    {B : Finset (Finset Sym)} : SwitchingBlocks Γ B ↔ SwitchingBlocks Δ B := by
  induction h generalizing B with
  | nil => exact Iff.rfl
  | cons G _ ih =>
    simp only [switchingBlocks_cons]
    exact exists_congr fun w => exists_congr fun B' => and_congr_left' ih
  | swap G H Γ =>
    simp only [switchingBlocks_cons]
    constructor
    · rintro ⟨w, _, ⟨w', B', hB', rfl⟩, rfl⟩
      exact ⟨w', w.blocks ∪ B', ⟨w, B', hB', rfl⟩, by
        rw [← Finset.union_assoc, Finset.union_comm w.blocks, Finset.union_assoc]⟩
    · rintro ⟨w, _, ⟨w', B', hB', rfl⟩, rfl⟩
      exact ⟨w', w.blocks ∪ B', ⟨w, B', hB', rfl⟩, by
        rw [← Finset.union_assoc, Finset.union_comm w.blocks, Finset.union_assoc]⟩
  | trans _ _ ih ih' => exact ih.trans ih'

/-- With distinct leaves, the blocks of a switching of a sequent lie in its leaves and are
nonempty. -/
theorem SwitchingBlocks.subset_nonempty : ∀ {Γ : List (Formula Sym)} {B : Finset (Finset Sym)},
    SwitchingBlocks Γ B → DistinctLeaves Γ → ∀ b ∈ B, b ⊆ leaves Γ ∧ b.Nonempty
  | [], B, hB, _ => by
    rw [show B = ∅ from hB]
    simp
  | G :: Γ, B, hB, hd => by
    obtain ⟨w, B', hB', rfl⟩ := hB
    obtain ⟨hG, -, hΓ⟩ := distinctLeaves_cons.1 hd
    intro b hb
    rcases Finset.mem_union.1 hb with hb | hb
    · have hw := Switching.wellFormed w hG
      exact ⟨(hw.subset b hb).trans (by rw [leaves_cons]; exact Finset.subset_union_left),
        hw.nonempty b hb⟩
    · obtain ⟨h1, h2⟩ := SwitchingBlocks.subset_nonempty hB' hΓ b hb
      exact ⟨h1.trans (by rw [leaves_cons]; exact Finset.subset_union_right), h2⟩

end Sequent

/-- The pairs of `L` **join** the blocks `b` and `b'` of `B`: a path of blocks of `B`, each step
along a pair of `L`. At the blocks of a switching `w`, this is `w.Joined L`. -/
def BlocksJoined (B : Finset (Finset Sym)) (L : Finset (Sym × Sym)) :
    Finset Sym → Finset Sym → Prop :=
  Relation.ReflTransGen fun b b' => b ∈ B ∧ b' ∈ B ∧ ∃ p ∈ L, Switching.PairJoins p b b'

/-- The pairs of `L` **connect** the blocks `B`: they join every two of them. At the blocks of a
switching `w`, this is `w.LinksConnect L`. -/
def BlocksConnect (B : Finset (Finset Sym)) (L : Finset (Sym × Sym)) : Prop :=
  ∀ b ∈ B, ∀ b' ∈ B, BlocksJoined B L b b'

namespace BlocksJoined

variable {B B' : Finset (Finset Sym)} {L L' : Finset (Sym × Sym)}

omit [DecidableEq Sym] in
theorem symm {b b' : Finset Sym} (h : BlocksJoined B L b b') : BlocksJoined B L b' b := by
  induction h with
  | refl => exact .refl
  | tail _ hj ih =>
    obtain ⟨h1, h2, p, hp, hpj⟩ := hj
    exact .head ⟨h2, h1, p, hp, hpj.symm⟩ ih

omit [DecidableEq Sym] in
/-- **Paths along larger blocks**: a map that sends each block of `B` to a block of `B'` that
contains it sends paths along pairs of `L` to paths along pairs of `L' ⊇ L`. -/
theorem map (φ : Finset Sym → Finset Sym) (hφ : ∀ b ∈ B, φ b ∈ B' ∧ b ⊆ φ b) (hL : L ⊆ L')
    {b c : Finset Sym} (h : BlocksJoined B L b c) : BlocksJoined B' L' (φ b) (φ c) := by
  induction h with
  | refl => exact .refl
  | tail _ hj ih =>
    obtain ⟨h1, h2, p, hp, hpj⟩ := hj
    refine ih.tail ⟨(hφ _ h1).1, (hφ _ h2).1, p, hL hp, ?_⟩
    rcases hpj with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨(hφ _ h1).2 h3, (hφ _ h2).2 h4⟩
    · exact Or.inr ⟨(hφ _ h1).2 h3, (hφ _ h2).2 h4⟩

end BlocksJoined

omit [DecidableEq Sym] in
/-- Blocks all joined to one of them are connected. -/
theorem blocksConnect_of_joined {B : Finset (Finset Sym)} {L : Finset (Sym × Sym)}
    {b₀ : Finset Sym} (h : ∀ b ∈ B, BlocksJoined B L b b₀) : BlocksConnect B L :=
  fun b hb b' hb' => (h b hb).trans (h b' hb').symm

/-- **A proof without mix connects every switching** of its conclusion: for a proof without mix of
a sequent with distinct leaves, the pairs of its linking join every two blocks of every switching
of the sequent. By induction on the proof. At a tensor, each block of either premise is joined to
the root of its switching, by the induction, and the two roots merge into one block. -/
theorem ProofLinking.blocksConnect {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s false Γ L) (hΓ : Sequent.DistinctLeaves Γ) :
    ∀ B, Sequent.SwitchingBlocks Γ B → BlocksConnect B L := by
  induction h with
  | @axiomRule i j _ _ _ =>
    rintro B ⟨wj, _, ⟨wi, B', hB', rfl⟩, rfl⟩
    rw [show B' = ∅ from hB']
    cases wj
    cases wi
    simp only [Switching.blocks_leaf, Finset.union_empty]
    have hstep : BlocksJoined ({{j}} ∪ {{i}}) {(i, j)} {j} {i} :=
      .single ⟨by simp, by simp, (i, j), by simp, Or.inr ⟨by simp, by simp⟩⟩
    refine blocksConnect_of_joined (b₀ := {i}) fun b hb => ?_
    rcases Finset.mem_union.1 hb with hb | hb <;> rw [Finset.mem_singleton] at hb <;> subst hb
    · exact hstep
    · exact .refl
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
  | @tensor G H Γ Δ L L' _ _ ih ih' =>
    rintro B ⟨w, B₀, hB₀, rfl⟩
    obtain ⟨B₁, B₂, hB₁, hB₂, rfl⟩ := Sequent.switchingBlocks_append.1 hB₀
    obtain ⟨⟨hG, hH, -⟩, hd, hΓΔ⟩ := Sequent.distinctLeaves_cons.1 hΓ
    obtain ⟨hΓ', hΔ', -⟩ := Sequent.distinctLeaves_append.1 hΓΔ
    simp only [Formula.leaves, Sequent.leaves_append, Finset.disjoint_union_left,
      Finset.disjoint_union_right] at hd
    obtain ⟨hD₁, hD₂, -⟩ := Sequent.distinctLeaves_of_tensor hΓ
    cases w with
    | tensor g k =>
      have hc₁ := ih hD₁ _ ⟨g, B₁, hB₁, rfl⟩
      have hc₂ := ih' hD₂ _ ⟨k, B₂, hB₂, rfl⟩
      have hg := Switching.wellFormed g hG
      have hk := Switching.wellFormed k hH
      rw [Switching.blocks_tensor]
      have hM : g.root ∪ k.root ∈ insert (g.root ∪ k.root) (g.others ∪ k.others) ∪ (B₁ ∪ B₂) :=
        Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      -- each side maps into the conclusion, its root to the merged root
      have side : ∀ {E : Formula Sym} (e : Switching E) (Bₑ : Finset (Finset Sym))
          (Lₑ : Finset (Sym × Sym)), BlocksConnect (e.blocks ∪ Bₑ) Lₑ → Lₑ ⊆ L ∪ L' →
          e.root ⊆ g.root ∪ k.root →
          (∀ b ∈ e.blocks ∪ Bₑ, b ≠ e.root →
            b ∈ insert (g.root ∪ k.root) (g.others ∪ k.others) ∪ (B₁ ∪ B₂)) →
          ∀ b ∈ e.blocks ∪ Bₑ, b ≠ e.root →
            BlocksJoined (insert (g.root ∪ k.root) (g.others ∪ k.others) ∪ (B₁ ∪ B₂)) (L ∪ L')
              b (g.root ∪ k.root) := by
        intro E e Bₑ Lₑ hc hL hroot hmem b hb hne
        have h := (hc b hb e.root (Finset.mem_union_left _ e.root_mem_blocks)).map
          (fun c => if c = e.root then g.root ∪ k.root else c) (fun c hc' => by
            by_cases hcr : c = e.root
            · rw [ite_eq_left hcr, hcr]
              exact ⟨hM, hroot⟩
            · rw [ite_eq_right hcr]
              exact ⟨hmem c hc' hcr, subset_rfl⟩) hL
        rwa [ite_eq_right hne, ite_eq_left rfl] at h
      have hmem₁ : ∀ b ∈ g.blocks ∪ B₁, b ≠ g.root →
          b ∈ insert (g.root ∪ k.root) (g.others ∪ k.others) ∪ (B₁ ∪ B₂) := by
        intro b hb hne
        rcases Finset.mem_union.1 hb with hb | hb
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ ((Finset.mem_insert.1 hb).resolve_left hne)))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb)
      have hmem₂ : ∀ b ∈ k.blocks ∪ B₂, b ≠ k.root →
          b ∈ insert (g.root ∪ k.root) (g.others ∪ k.others) ∪ (B₁ ∪ B₂) := by
        intro b hb hne
        rcases Finset.mem_union.1 hb with hb | hb
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ ((Finset.mem_insert.1 hb).resolve_left hne)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb)
      have side₁ := side g B₁ L hc₁ Finset.subset_union_left Finset.subset_union_left hmem₁
      have side₂ := side k B₂ L' hc₂ Finset.subset_union_right Finset.subset_union_right hmem₂
      -- the blocks of the other formulas are not the roots
      have hB₁ne : ∀ b ∈ B₁, b ≠ g.root := by
        intro b hb hbr
        obtain ⟨hsub, a, ha⟩ := hB₁.subset_nonempty hΓ' b hb
        exact Finset.disjoint_left.1 hd.1.1 (hg.subset _ g.root_mem_blocks (hbr ▸ ha)) (hsub ha)
      have hB₂ne : ∀ b ∈ B₂, b ≠ k.root := by
        intro b hb hbr
        obtain ⟨hsub, a, ha⟩ := hB₂.subset_nonempty hΔ' b hb
        exact Finset.disjoint_left.1 hd.2.2 (hk.subset _ k.root_mem_blocks (hbr ▸ ha)) (hsub ha)
      refine blocksConnect_of_joined (b₀ := g.root ∪ k.root) fun b hb => ?_
      rcases Finset.mem_union.1 hb with hb | hb
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact .refl
        rcases Finset.mem_union.1 hb with hb | hb
        · exact side₁ b (Finset.mem_union_left _ (g.mem_blocks_of_mem_others hb))
            fun h => hg.root_not_mem (h ▸ hb)
        · exact side₂ b (Finset.mem_union_left _ (k.mem_blocks_of_mem_others hb))
            fun h => hk.root_not_mem (h ▸ hb)
      · rcases Finset.mem_union.1 hb with hb | hb
        · exact side₁ b (Finset.mem_union_right _ hb) (hB₁ne b hb)
        · exact side₂ b (Finset.mem_union_right _ hb) (hB₂ne b hb)
  | exchange hp _ ih =>
    intro B hB
    exact ih (hΓ.perm hp.symm) B ((Sequent.switchingBlocks_perm hp).2 hB)
  | mix hm _ _ _ _ => exact absurd hm (by decide)

/-- **A proof without mix connects every switching** of its conclusion, a formula with distinct
leaves: the pairs of its linking join every two blocks. -/
theorem ProofLinking.linksConnect {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s false [F] L) (hF : F.DistinctLeaves) (w : Switching F) :
    w.LinksConnect L := by
  have hD : Sequent.DistinctLeaves [F] :=
    Sequent.distinctLeaves_cons.2 ⟨hF, by simp, by simp [Sequent.DistinctLeaves]⟩
  have h' := h.blocksConnect hD (w.blocks ∪ ∅) ⟨w, ∅, rfl, rfl⟩
  rw [Finset.union_empty] at h'
  exact h'

/-! ## Mix nets and proof nets -/

/-- **A mix net with a proof without mix is a proof net**: its switchings have no cycle, as it is
a mix net, and are connected, as the proof has no mix rule. -/
theorem IsMixNet.isProofNet_of_proofLinking {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsMixNet atom s F L) (hp : ProofLinking atom s false [F] L) : IsProofNet atom s F L :=
  ⟨h.1, h.2.1, fun w => ⟨hp.linksConnect h.1 w, h.2.2 w⟩⟩

/-- **Every proof of a mix net that is not a proof net uses the mix rule** (Paper III at main
c907da17, the paragraph "Mix nets and proof nets", where it follows from the count of components;
here from `IsMixNet.isProofNet_of_proofLinking`). -/
theorem IsMixNet.pos_of_countedProofLinking {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsMixNet atom s F L) (hn : ¬IsProofNet atom s F L) {m : ℕ}
    (hm : CountedProofLinking atom s m [F] L) : 0 < m :=
  Nat.pos_of_ne_zero fun h0 => hn (h.isProofNet_of_proofLinking (h0 ▸ hm).proofLinking_false)

/-- **A mix net is the linking of a proof with some number of mix rules**, by Fleury and Retoré's
theorem (`IsMixNet.proofLinking`). -/
theorem IsMixNet.exists_countedProofLinking {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsMixNet atom s F L) : ∃ m, CountedProofLinking atom s m [F] L :=
  let ⟨m, hm, _⟩ := h.proofLinking.exists_counted
  ⟨m, hm⟩

/-- **A proof net is the linking of a proof with no mix rule**, by sequentialization
(`IsProofNet.proofLinking`). -/
theorem IsProofNet.countedProofLinking {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsProofNet atom s F L) : CountedProofLinking atom s 0 [F] L := by
  obtain ⟨m, hm, h0⟩ := h.proofLinking.exists_counted
  rwa [h0 rfl] at hm

end TranscendentalSyntax.ProofNets
