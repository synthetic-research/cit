import TranscendentalSyntaxMathlib.ProofNets.FormulaSteps
import TranscendentalSyntaxMathlib.ProofNets.NetsOfProofs
import TranscendentalSyntaxMathlib.ProofNets.ParInversion

/-!
# Proofs of leaves beside a tensor of leaves

Paper III (Logic) at main 67ceca11, Theorem 8.29 (LOG-468), item (1), and its proof in
`app-proofs-configurations.tex`: the sequent `⊢ ℓ_1, …, ℓ_n, G`, where the `ℓ_i` are leaves and
`G` is a tensor of leaves `m_1, …, m_n`, and the end of the proof, "each `π_σ` is a proof net".
Here the sequent is `G :: l.map Formula.leaf`, with `G` a formula without pars.

* **Leaves of a list of leaves** (`Sequent.leaves_map_leaf`, `Sequent.distinctLeaves_map_leaf`):
  the leaves of the sequent of the leaves of `l` are the members of `l`, and they are distinct
  exactly when `l` has no repetition.
* **The proof of a bijection** (`orientedPair`, `ProofLinking.of_leafTensor`): for a map `τ`
  from the leaves of `G` onto `l`, one-to-one, that keeps atoms and flips signs, the pairs
  `{m, τ m}`, each with its positive leaf first, are the linking of a proof without mix of
  `⊢ G, l`: an axiom at each leaf of `G` and the tensor rule at each tensor of `G`, the leaves of
  `l` split between the two sides as `τ` sends them. The pairs of distinct leaves of `G` differ
  (`injOn_orientedPair`), and every formula has a leaf (`Formula.leaves_nonempty`).
* **Danos and Regnier's theorem for a sequent** (`isProofNet_sequentPar_iff`): the proof nets of
  the par of a sequent with distinct leaves are the linkings of its proofs without mix. It is
  the statement of `Contraction.AtOne.isProofNet_sequentPar_iff` in
  `Lists/AtOne/Logic/UniformProofNets.lean`, here in `ProofNets/`, where the modules of
  `Lists/AtOne/Cfg/Logic/` can import it.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves` (from `Switchings`); `Formula.pars` (from `FormulaSteps`);
`Sequent.leaves`, `Sequent.leaves_cons`, `Sequent.DistinctLeaves`, `ProofLinking`,
`ProofLinking.axiomRule`, `ProofLinking.tensor`, `ProofLinking.exchange` (from `Linkings`);
`Sequent.par`, `Sequent.distinctLeaves_par`, `ProofLinking.sequentPar_iff` (from
`ParInversion`); `IsProofNet`, `isProofNet_iff_proofLinking` (from `NetsOfProofs`).
-/

namespace TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type v}

/-! ## Sequents of leaves -/

namespace Sequent

/-- The leaves of the sequent of the leaves of a list are its members. -/
theorem leaves_map_leaf : ∀ l : List Sym, leaves (l.map Formula.leaf) = l.toFinset
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, leaves_cons, leaves_map_leaf l, List.toFinset_cons, Formula.leaves,
      Finset.insert_eq]

/-- The leaves of the sequent of the leaves of a list are distinct exactly when the list has no
repetition. -/
theorem distinctLeaves_map_leaf {l : List Sym} :
    DistinctLeaves (l.map Formula.leaf) ↔ l.Nodup := by
  simp only [DistinctLeaves, List.forall_mem_map, Formula.DistinctLeaves, implies_true,
    true_and, List.pairwise_map, Formula.leaves, Finset.disjoint_singleton]
  rfl

end Sequent

/-- Every formula has a leaf. -/
theorem Formula.leaves_nonempty : ∀ G : Formula Sym, G.leaves.Nonempty
  | .leaf a => Finset.singleton_nonempty a
  | .tensor G _ => (Formula.leaves_nonempty G).mono Finset.subset_union_left
  | .par G _ => (Formula.leaves_nonempty G).mono Finset.subset_union_left

/-! ## The proof of a bijection -/

omit [DecidableEq Sym] in
/-- **The pair of two leaves** `b` and `a` of opposite signs, the positive one first: `(b, a)`
when `b` is positive, `(a, b)` otherwise. -/
def orientedPair (s : Sym → Sign) (b a : Sym) : Sym × Sym :=
  if s b = .pos then (b, a) else (a, b)

/-- **The pairs of a map from the leaves of `G` to other leaves are distinct**: the leaf of `G`
in the pair `orientedPair s b (τ b)` is `b`. -/
theorem injOn_orientedPair {s : Sym → Sign} {G : Formula Sym} {I : Finset Sym}
    (hdisj : Disjoint G.leaves I) {τ : Sym → Sym} (hτ : ∀ b ∈ G.leaves, τ b ∈ I) :
    Set.InjOn (fun b => orientedPair s b (τ b)) ↑G.leaves := by
  intro b hb b' hb' h
  simp only [orientedPair] at h
  split_ifs at h
  · exact (Prod.mk.inj h).1
  · have hb'I := hτ b' hb'
    rw [← (Prod.mk.inj h).1] at hb'I
    exact absurd hb'I (Finset.disjoint_left.1 hdisj hb)
  · have hbI := hτ b hb
    rw [(Prod.mk.inj h).1] at hbI
    exact absurd hbI (Finset.disjoint_left.1 hdisj hb')
  · exact (Prod.mk.inj h).2

/-- **The proof of a bijection** (Paper III at main 67ceca11, the proof of Theorem 8.29(1),
"each `π_σ` is a proof net"): let `G` be a formula without pars with distinct leaves, and `l` a
list without repetition of other leaves; for a map `τ` from the leaves of `G` onto `l`,
one-to-one, that keeps atoms and flips signs, the pairs `{m, τ m}`, each with its positive leaf
first, are the linking of a proof without mix of `⊢ G, l`. At a leaf `m` of `G` the proof is the
axiom `⊢ m, τ m`; at a tensor `G ⊗ H` it is the tensor rule, the leaves of `l` split between `G`
and `H` as `τ` sends them. -/
theorem ProofLinking.of_leafTensor {atom : Sym → Atom} {s : Sym → Sign} (τ : Sym → Sym) :
    ∀ {G : Formula Sym}, G.pars = 0 → G.DistinctLeaves → ∀ {l : List Sym}, l.Nodup →
      Disjoint G.leaves l.toFinset →
      (∀ b ∈ G.leaves, τ b ∈ l ∧ atom (τ b) = atom b ∧ s (τ b) = (s b).flip) →
      Set.InjOn τ ↑G.leaves → (∀ a ∈ l, ∃ b ∈ G.leaves, τ b = a) →
      ProofLinking atom s false (G :: l.map Formula.leaf)
        (G.leaves.image fun b => orientedPair s b (τ b))
  | .leaf b, _, _, l, hl, _, hτ, _, hsurj => by
    obtain ⟨hbl, hatom, hsign⟩ := hτ b (Finset.mem_singleton_self b)
    have hall : ∀ a ∈ l, a = τ b := fun a ha => by
      obtain ⟨b', hb', rfl⟩ := hsurj a ha
      rw [Finset.mem_singleton.1 hb']
    have hl' : l = [τ b] := by
      cases l with
      | nil => exact absurd hbl List.not_mem_nil
      | cons a k =>
        obtain rfl := hall a (List.mem_cons.2 (Or.inl rfl))
        have hk : k = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx =>
          (List.nodup_cons.1 hl).1 (hall x (List.mem_cons.2 (Or.inr hx)) ▸ hx)
        rw [hk]
    subst hl'
    rw [Formula.leaves, Finset.image_singleton, List.map_cons, List.map_nil, orientedPair]
    cases hb : s b with
    | pos =>
      rw [hb] at hsign
      rw [ite_eq_left rfl]
      exact .exchange (List.Perm.swap _ _ []) (.axiomRule hb hsign hatom.symm)
    | neg =>
      rw [hb] at hsign
      rw [ite_eq_right (by decide)]
      exact .axiomRule hsign hb hatom
  | .tensor G H, hp, hd, l, hl, hdisj, hτ, hinj, hsurj => by
    obtain ⟨hG, hH⟩ : G.pars = 0 ∧ H.pars = 0 := by
      simp only [Formula.pars] at hp
      omega
    obtain ⟨hdG, hdH, hGH⟩ := hd
    let p : Sym → Bool := fun a => decide (a ∈ G.leaves.image τ)
    have hsub : ∀ {k : List Sym}, k ⊆ l → Disjoint (G.leaves ∪ H.leaves) k.toFinset := by
      intro k hk
      refine Finset.disjoint_left.2 fun b hb hb' => Finset.disjoint_left.1 hdisj hb ?_
      exact List.mem_toFinset.2 (hk (List.mem_toFinset.1 hb'))
    have hGl : ∀ b ∈ G.leaves, b ∈ (G.tensor H).leaves := fun b hb => Finset.mem_union_left _ hb
    have hHl : ∀ b ∈ H.leaves, b ∈ (G.tensor H).leaves := fun b hb => Finset.mem_union_right _ hb
    have hnot : ∀ b ∈ H.leaves, τ b ∉ G.leaves.image τ := by
      intro b hb hb'
      obtain ⟨b', hb'G, hbb'⟩ := Finset.mem_image.1 hb'
      have := hinj (hGl b' hb'G) (hHl b hb) hbb'
      exact Finset.disjoint_left.1 hGH hb'G (this ▸ hb)
    have h₁ := ProofLinking.of_leafTensor (atom := atom) (s := s) τ hG hdG (l := l.filter p)
      (hl.filter p) (Finset.disjoint_of_subset_left Finset.subset_union_left
        (hsub List.filter_sublist.subset))
      (fun b hb => ⟨List.mem_filter.2 ⟨(hτ b (hGl b hb)).1,
        decide_eq_true (Finset.mem_image_of_mem τ hb)⟩, (hτ b (hGl b hb)).2⟩)
      (hinj.mono fun b hb => hGl b hb)
      (fun a ha => Finset.mem_image.1 (of_decide_eq_true (List.mem_filter.1 ha).2))
    have h₂ := ProofLinking.of_leafTensor (atom := atom) (s := s) τ hH hdH
      (l := l.filter fun a => !p a) (hl.filter _)
      (Finset.disjoint_of_subset_left Finset.subset_union_right (hsub List.filter_sublist.subset))
      (fun b hb => ⟨List.mem_filter.2 ⟨(hτ b (hHl b hb)).1, by
        simp only [p, Bool.not_eq_true', decide_eq_false_iff_not]
        exact hnot b hb⟩, (hτ b (hHl b hb)).2⟩)
      (hinj.mono fun b hb => hHl b hb)
      (fun a ha => by
        obtain ⟨ha, hpa⟩ := List.mem_filter.1 ha
        obtain ⟨b, hb, rfl⟩ := hsurj a ha
        refine ⟨b, ?_, rfl⟩
        rcases Finset.mem_union.1 hb with hb | hb
        · simp only [p, Bool.not_eq_true', decide_eq_false_iff_not] at hpa
          exact absurd (Finset.mem_image_of_mem τ hb) hpa
        · exact hb)
    have h := ProofLinking.tensor h₁ h₂
    rw [← List.map_append] at h
    rw [Formula.leaves, Finset.image_union]
    exact ProofLinking.exchange ((List.filter_append_perm p l).map Formula.leaf |>.cons _) h
  | .par G H, hp, _, _, _, _, _, _, _ => by
    simp only [Formula.pars] at hp
    omega

/-! ## Danos and Regnier's theorem for a sequent -/

/-- **Danos and Regnier's theorem without mix, for a sequent** with distinct leaves: the proof
nets of the par of its formulas are the linkings of the proofs of the sequent without mix, by
the theorem for a formula (`isProofNet_iff_proofLinking`) and par inversion. -/
theorem isProofNet_sequentPar_iff {atom : Sym → Atom} {s : Sym → Sign} {G : Formula Sym}
    {Γ : List (Formula Sym)} (hΓ : Sequent.DistinctLeaves (G :: Γ)) {L : Finset (Sym × Sym)} :
    IsProofNet atom s (Sequent.par G Γ) L ↔ ProofLinking atom s false (G :: Γ) L :=
  (isProofNet_iff_proofLinking ((Sequent.distinctLeaves_par G Γ).2 hΓ)).trans
    ProofLinking.sequentPar_iff

end TranscendentalSyntax.ProofNets
