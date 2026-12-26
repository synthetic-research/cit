import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.GroundLiteralTypes

/-!
# The linking of a uniform point over `Kar(Cfg)`: step (S3) of the converse of Theorem 8.29(3)

Paper III (Logic) at main 56c3623e, the proof of Theorem 8.29 (LOG-468), item (3) at `=[ ]`,
`app-proofs-configurations.tex`, in one set of symbols, in the model of `ProductModel.lean`: step
(S3), "Read `γ` as `P_2` and test each negative leaf `q` outside `b` by `e^{[a^+(c_{κ(q)})]}`,
`κ(q) ∈ {0, 1}`. By (B2) all literals at a positive leaf `i ∈ b`, in all `K`, get one label; if
they were wired to two leaves `q_1 ≠ q_2`, the choice `κ(q_1) ≠ κ(q_2)` would contradict this.
So all literals at `i` go to one leaf `π(i)`; `P_2'` gives the dual, and with (S1) `π` is a
linking and `K = ∏_{l ∈ π} w_l^{m_l}`."

* **The partner leaf** (`partnerLeaf`, `leaf_eq_of_x_eq`, `NormalFamily.a_eq_partnerLeaf`): for a
  uniform point, the literals at one leaf `l`, in all configurations of nonzero weight, share
  their variables with literals at one leaf `π(l)`. For the block `b` of the leftmost switching
  that holds `l`, the partner of a literal at `l` lies at a leaf `q` outside `b`, by (S1)
  (`NormalFamily.notMem_of_x_eq`); by the all-or-none choice of the one-leaf ground test
  (`exists_wiredLeaves`) at `q`, every literal at `l`, in every configuration, shares its
  variable with a literal at `q`, which is its partner, as each variable occurs in exactly two
  literals (`NormalFamily.exists_partner_unique`).
* **Linkings from involutions** (`isLinking_image_of_involution`): a map of the leaves that keeps
  atoms, flips signs and is its own inverse pairs each positive leaf `l` with its image, in a
  linking.
* **The linking** (`partnerLeaf_spec`, `partnerLinking`, `mem_partnerLinking`,
  `isLinking_partnerLinking`, `notMem_of_mem_partnerLinking`): each leaf has literals in some
  configuration, by (S1) (`exists_mem_heads`), so `π` is such an involution, and it sends each
  leaf out of its block in every switching; the pairs `(l, π(l))` of the positive leaves `l` form
  a linking, no pair of which has both ends in one block of a switching.
* **The product** (`eq_prod_partnerLinking`, `exists_linking_of_uniform`): every configuration
  of nonzero weight is the product of the wires of its positive literals and their partners
  (`NormalFamily.exists_eq_prod_wires`), so a product of powers `w_l^{m_l}` of the wires of the
  pairs of `π`: the paper's step (S3).

The paper reads `γ` as `P_2`, with the labels `κ(q)` of two constants; here one constant
suffices, through the all-or-none choice of the one-leaf ground test (`exists_wiredLeaves`, in
`GroundLiteralTypes.lean`). That choice holds for the literals of both signs, so the dual, the
paper's `P_2'`, is the same statement. The leaf `π(l)` is chosen once, from one configuration in
which a literal at `l` has a partner, and `NormalFamily.a_eq_partnerLeaf` shows that it serves
every configuration. The declarations are in the namespace `CfgMixNets` of the converse of
Theorem 8.29(3).

Package declarations used: `NormalFamily`, `NormalFamily.exists_partner_unique`,
`NormalFamily.notMem_of_x_eq`, `NormalFamily.exists_eq_prod_wires`, `exists_normalFamily`,
`exists_wiredLeaves` (from `Lists/AtOne/Cfg/Logic/GroundLiteralTypes.lean`);
`mem_seqPoints_freeInterpretation`, `exists_mem_heads`, `exists_mem_blocks_leftmost` (from
`Lists/AtOne/Cfg/Logic/FreeLiteralTypes.lean`); `CfgSeries.slackInterpretations` (from
`Lists/AtOne/Cfg/Logic/SlackInterpretations.lean`); `UniformPoints.slackUniformPoints` (from
`UniformPoints/Slack.lean`); `CfgWires.wireConfiguration` (from `Lists/AtOne/Cfg/Wires.lean`);
`Configuration.heads_ofFamily` (from `Lists/AtOne/Cfg/Expectation.lean`); `IsLinking`,
`Sequent.leaves`, `Sequent.DistinctLeaves` (from `ProofNets/Linkings.lean`); `Sequent.par`,
`Sequent.leaves_par` (from `ProofNets/ParInversion.lean`); `Switching`, `Switching.blocks` (from
`ProofNets/Switchings.lean`). Core declarations used: `Sign`, `Sign.flip`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open UniformPoints (slackUniformPoints)

universe u w

namespace CfgMixNets

variable {Sym : Type u}

/-! ## The partner leaf -/

open Classical in
/-- **The partner leaf** `π(l)` of a leaf `l` for the series `f` (the paper's step (S3)): the leaf
of the partner of a literal at `l`, another literal with its variable, in a normal family of a
configuration of nonzero weight of `f`, chosen once; `l` itself if there is none. For a uniform
point, the partner of every literal at `l`, in every configuration, lies at `π(l)`
(`NormalFamily.a_eq_partnerLeaf`). -/
noncomputable def partnerLeaf (s : Sym → Sign) (X : Finset Sym) (f : CfgSeries Sym) (l : Sym) :
    Sym :=
  if h : ∃ l', ∃ K, f K ≠ 0 ∧ ∃ (N : NormalFamily s X K) (k j : Fin N.n),
      N.a k = l ∧ N.a j = l' ∧ j ≠ k ∧ N.x j = N.x k then h.choose else l

variable [DecidableEq Sym] {Atom : Type w} {q : CfgSeries Sym → Prop} {s : Sym → Sign} {o : Sym}
  {atom : Sym → Atom}

/-- **The partners of the literals at one leaf lie at one leaf** (the paper's step (S3), "all
literals at `i` go to one leaf `π(i)`"): for literals `k` of `K` and `k'` of `K'` at one leaf, in
two configurations of nonzero weight of a uniform point, their partners `j ≠ k` and `j' ≠ k'`,
the other literals with their variables, lie at one leaf. For the block `b` of the leftmost
switching that holds the leaf, `j` lies outside `b`, by (S1); by the all-or-none choice of the
one-leaf ground test (`exists_wiredLeaves`) at the leaf of `j`, `k'` shares its variable with a
literal there, which is `j'`, as each variable occurs in exactly two literals. -/
theorem leaf_eq_of_x_eq (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {K K' : Configuration Sym} (hK : f K ≠ 0) (hK' : f K' ≠ 0)
    (N : NormalFamily s (Sequent.leaves (G :: Γ)) K)
    (N' : NormalFamily s (Sequent.leaves (G :: Γ)) K')
    {k j : Fin N.n} {k' j' : Fin N'.n} (ha : N'.a k' = N.a k) (hj : j ≠ k)
    (hxj : N.x j = N.x k) (hj' : j' ≠ k') (hxj' : N'.x j' = N'.x k') : N'.a j' = N.a j := by
  have hl : N.a k ∈ (Sequent.par G Γ).leaves := by
    rw [Sequent.leaves_par]
    exact N.mem k
  obtain ⟨b, hb, hkb⟩ := exists_mem_blocks_leftmost hl
  have hjb : N.a j ∉ b :=
    N.notMem_of_x_eq hd (mem_seqPoints_freeInterpretation (hq := hq) hf) hK hj hxj _ hb hkb
  obtain ⟨W, hW⟩ := exists_wiredLeaves hq hd hf _ hb (Finset.mem_sdiff.2 ⟨N.mem j, hjb⟩)
  have hk'b : N'.a k' ∈ b := by
    rw [ha]
    exact hkb
  have hkW : N.a k ∈ W := (hW K hK N k hkb).1 ⟨j, Set.mem_singleton _, hxj⟩
  obtain ⟨i, hi, hxi⟩ := (hW K' hK' N' k' hk'b).2 (by rw [ha]; exact hkW)
  obtain ⟨p, -, -, -, -, hu⟩ := N'.exists_partner_unique hq hd hf hK' k'
  have hj'p : j' = p := (hu j' hxj').resolve_left hj'
  rcases hu i hxi with h | h
  · rw [h, ha] at hi
    exact (hjb (by rw [← Set.mem_singleton_iff.1 hi]; exact hkb)).elim
  · rw [hj'p, ← h]
    exact Set.mem_singleton_iff.1 hi

/-- **Every partner lies at the partner leaf** (the paper's step (S3), "So all literals at `i` go
to one leaf `π(i)`"): in every configuration of nonzero weight of a uniform point, the partner
`j ≠ k` of a literal `k` at `l`, another literal with its variable, lies at `π(l)`, by
`leaf_eq_of_x_eq` with the configuration from which `π(l)` was chosen. -/
theorem NormalFamily.a_eq_partnerLeaf (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) (N : NormalFamily s (Sequent.leaves (G :: Γ)) K)
    {k j : Fin N.n} (hj : j ≠ k) (hxj : N.x j = N.x k) :
    N.a j = partnerLeaf s (Sequent.leaves (G :: Γ)) f (N.a k) := by
  unfold partnerLeaf
  split_ifs with h
  · obtain ⟨K', hK', N', k', j', hk', hj', hjk', hxj'⟩ := h.choose_spec
    rw [← hj']
    exact (leaf_eq_of_x_eq hq hd hf hK hK' N N' hk' hj hxj hjk' hxj').symm
  · exact (h ⟨N.a j, K, hK, N, k, j, rfl, rfl, hj, hxj⟩).elim

/-- **The partner leaf is an involution** (the paper's step (S3), with (S1)): for a leaf `l`, the
leaf `π(l)` is a leaf of the same atom and the other sign, outside the block of `l` in every
switching, and `π(π(l)) = l`. The leaf `l` has literals in some configuration, by (S1)
(`exists_mem_heads`), each with a partner (`NormalFamily.exists_partner_unique`) in another block
of every switching (`NormalFamily.notMem_of_x_eq`). -/
theorem partnerLeaf_spec (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {l : Sym} (hl : l ∈ Sequent.leaves (G :: Γ)) :
    partnerLeaf s (Sequent.leaves (G :: Γ)) f l ∈ Sequent.leaves (G :: Γ) ∧
      atom (partnerLeaf s (Sequent.leaves (G :: Γ)) f l) = atom l ∧
      s (partnerLeaf s (Sequent.leaves (G :: Γ)) f l) = (s l).flip ∧
      partnerLeaf s (Sequent.leaves (G :: Γ)) f (partnerLeaf s (Sequent.leaves (G :: Γ)) f l) =
        l ∧
      ∀ w : Switching (Sequent.par G Γ), ∀ b ∈ w.blocks, l ∈ b →
        partnerLeaf s (Sequent.leaves (G :: Γ)) f l ∉ b := by
  have hfree := mem_seqPoints_freeInterpretation (hq := hq) hf
  obtain ⟨K, hK, hhead⟩ := exists_mem_heads hd hfree hl
  obtain ⟨N⟩ := exists_normalFamily hd hfree hK
  rw [← N.ofFamily_eq, Configuration.heads_ofFamily] at hhead
  obtain ⟨k, hk⟩ := hhead
  obtain rfl : N.a k = l := (Prod.mk.inj (Option.some.inj hk)).2
  obtain ⟨j, hjk, hja, hjs, hjx, -⟩ := N.exists_partner_unique hq hd hf hK k
  rw [← N.a_eq_partnerLeaf hq hd hf hK hjk hjx]
  exact ⟨N.mem j, hja, hjs, (N.a_eq_partnerLeaf hq hd hf hK (Ne.symm hjk) hjx.symm).symm,
    fun w b hb hkb => N.notMem_of_x_eq hd hfree hK hjk hjx w hb hkb⟩

/-! ## The linking -/

/-- **Linkings from involutions**: a map `π` of the leaves `X` that keeps atoms, flips signs and
is its own inverse on `X` pairs each positive leaf `l` with `π(l)`, in a linking of `X`. -/
theorem isLinking_image_of_involution {X : Finset Sym} {π : Sym → Sym}
    (hX : ∀ l ∈ X, π l ∈ X) (ha : ∀ l ∈ X, atom (π l) = atom l)
    (hs : ∀ l ∈ X, s (π l) = (s l).flip) (hπ : ∀ l ∈ X, π (π l) = l) :
    IsLinking atom s X ((X.filter fun l => s l = .pos).image fun l => (l, π l)) := by
  have hmem : ∀ p, p ∈ (X.filter fun l => s l = .pos).image (fun l => (l, π l)) ↔
      ∃ l ∈ X, s l = .pos ∧ (l, π l) = p := fun p => by
    simp only [Finset.mem_image, Finset.mem_filter, and_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨l, hl, -, rfl⟩ := (hmem p).1 hp
    exact hl
  · intro p hp
    obtain ⟨l, hl, -, rfl⟩ := (hmem p).1 hp
    exact hX l hl
  · intro p hp
    obtain ⟨l, -, hls, rfl⟩ := (hmem p).1 hp
    exact hls
  · intro p hp
    obtain ⟨l, hl, hls, rfl⟩ := (hmem p).1 hp
    show s (π l) = .neg
    rw [hs l hl, hls]
    rfl
  · intro p hp
    obtain ⟨l, hl, -, rfl⟩ := (hmem p).1 hp
    exact (ha l hl).symm
  · intro a hxa
    cases hsa : s a with
    | pos =>
      refine ⟨(a, π a), ⟨(hmem _).2 ⟨a, hxa, hsa, rfl⟩, Or.inl rfl⟩, ?_⟩
      rintro p ⟨hp, hpa⟩
      obtain ⟨l, hl, hls, rfl⟩ := (hmem p).1 hp
      rcases hpa with h | h
      · rw [show l = a from h]
      · have h' := hs l hl
        rw [show π l = a from h, hsa, hls] at h'
        exact absurd h' (by decide)
    | neg =>
      have hπpos : s (π a) = .pos := by
        rw [hs a hxa, hsa]
        rfl
      refine ⟨(π a, a), ⟨(hmem _).2 ⟨π a, hX a hxa, hπpos, by rw [hπ a hxa]⟩, Or.inr rfl⟩, ?_⟩
      rintro p ⟨hp, hpa⟩
      obtain ⟨l, hl, hls, rfl⟩ := (hmem p).1 hp
      rcases hpa with h | h
      · rw [show l = a from h, hsa] at hls
        exact absurd hls (by decide)
      · have h' : l = π a := by
          rw [← hπ l hl, show π l = a from h]
        rw [h', hπ a hxa]

/-- **The linking of the partner leaves** (the paper's `π`): the pairs `(l, π(l))` of the positive
leaves `l` of `X`. -/
noncomputable def partnerLinking (s : Sym → Sign) (X : Finset Sym) (f : CfgSeries Sym) :
    Finset (Sym × Sym) :=
  (X.filter fun l => s l = .pos).image fun l => (l, partnerLeaf s X f l)

/-- The pairs of the linking of the partner leaves. -/
theorem mem_partnerLinking {X : Finset Sym} {f : CfgSeries Sym} {p : Sym × Sym} :
    p ∈ partnerLinking s X f ↔ ∃ l ∈ X, s l = .pos ∧ (l, partnerLeaf s X f l) = p := by
  simp only [partnerLinking, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- **The partner leaves form a linking** (the paper's step (S3), "with (S1) `π` is a linking"):
by `partnerLeaf_spec` and `isLinking_image_of_involution`. -/
theorem isLinking_partnerLinking (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ)) :
    IsLinking atom s (Sequent.leaves (G :: Γ)) (partnerLinking s (Sequent.leaves (G :: Γ)) f) :=
  isLinking_image_of_involution (π := partnerLeaf s (Sequent.leaves (G :: Γ)) f)
    (fun _ hl => (partnerLeaf_spec hq hd hf hl).1) (fun _ hl => (partnerLeaf_spec hq hd hf hl).2.1)
    (fun _ hl => (partnerLeaf_spec hq hd hf hl).2.2.1)
    fun _ hl => (partnerLeaf_spec hq hd hf hl).2.2.2.1

/-- **No pair of the linking lies in one block** (used by the paper's step (S4): "no link has both
ends in `b`, by (S2)"): the two leaves of a pair of the linking of the partner leaves are in
different blocks of every switching. -/
theorem notMem_of_mem_partnerLinking (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {p : Sym × Sym} (hp : p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f)
    (w : Switching (Sequent.par G Γ)) {b : Finset Sym} (hb : b ∈ w.blocks) (h1 : p.1 ∈ b) :
    p.2 ∉ b := by
  obtain ⟨l, hl, -, rfl⟩ := mem_partnerLinking.1 hp
  exact (partnerLeaf_spec hq hd hf hl).2.2.2.2 w b hb h1

/-! ## The product -/

/-- **A product of powers of the wires of the linking** (the paper's step (S3), "`K = ∏_{l ∈ π}
w_l^{m_l}`"): every configuration of nonzero weight of a uniform point is a product of powers of
the wires `[a⁺(y), b⁻(y)]` (`CfgWires.wireConfiguration`) of the pairs `(a, b)` of the linking of
the partner leaves: the product of the wires of its positive literals and their partners
(`NormalFamily.exists_eq_prod_wires`), each at the partner leaf. -/
theorem eq_prod_partnerLinking (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) :
    ∃ m : Sym × Sym → ℕ, K = ∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f,
      CfgWires.wireConfiguration .neg p.1 p.2 ^ m p := by
  obtain ⟨N⟩ := exists_normalFamily hd (mem_seqPoints_freeInterpretation (hq := hq) hf) hK
  obtain ⟨P, hP, hKP⟩ := N.exists_eq_prod_wires hq hd hf hK
  set A := Finset.univ.filter fun k => s (N.a k) = .pos with hA
  have hmemA : ∀ k, k ∈ A ↔ s (N.a k) = .pos := fun k => by
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun p => (A.filter fun k =>
    (N.a k, partnerLeaf s (Sequent.leaves (G :: Γ)) f (N.a k)) = p).card, ?_⟩
  calc K = ∏ k ∈ A, CfgWires.wireConfiguration .neg (N.a k)
        (partnerLeaf s (Sequent.leaves (G :: Γ)) f (N.a k)) :=
        hKP.trans (Finset.prod_congr rfl fun k _ => by
          rw [N.a_eq_partnerLeaf hq hd hf hK (hP k).1 (hP k).2.2.2])
    _ = ∏ p ∈ A.image fun k => (N.a k, partnerLeaf s (Sequent.leaves (G :: Γ)) f (N.a k)),
          CfgWires.wireConfiguration .neg p.1 p.2 ^ (A.filter fun k =>
            (N.a k, partnerLeaf s (Sequent.leaves (G :: Γ)) f (N.a k)) = p).card :=
        Finset.prod_comp (fun p : Sym × Sym => CfgWires.wireConfiguration .neg p.1 p.2)
          fun k => (N.a k, partnerLeaf s (Sequent.leaves (G :: Γ)) f (N.a k))
    _ = ∏ p ∈ partnerLinking s (Sequent.leaves (G :: Γ)) f,
          CfgWires.wireConfiguration .neg p.1 p.2 ^ (A.filter fun k =>
            (N.a k, partnerLeaf s (Sequent.leaves (G :: Γ)) f (N.a k)) = p).card := by
        refine Finset.prod_subset ?_ ?_
        · intro p hp
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
          exact mem_partnerLinking.2 ⟨N.a k, N.mem k, (hmemA k).1 hk, rfl⟩
        · intro p _ hp
          have h0 : (A.filter fun k =>
              (N.a k, partnerLeaf s (Sequent.leaves (G :: Γ)) f (N.a k)) = p).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k hk hkp
            exact hp (Finset.mem_image.2 ⟨k, hk, hkp⟩)
          rw [h0, pow_zero]

/-- **Step (S3)** (the paper: "So all literals at `i` go to one leaf `π(i)`; `P_2'` gives the
dual, and with (S1) `π` is a linking and `K = ∏_{l ∈ π} w_l^{m_l}`"): for a uniform point at a
focus that accepts `[ ]`, of a sequent with distinct leaves, there is a linking `L` of its leaves,
no pair of which has both ends in one block of a switching, such that every configuration of
nonzero weight is a product of powers of the wires of the pairs of `L`: the linking of the
partner leaves. -/
theorem exists_linking_of_uniform (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ)) :
    ∃ L : Finset (Sym × Sym), IsLinking atom s (Sequent.leaves (G :: Γ)) L ∧
      (∀ p ∈ L, ∀ w : Switching (Sequent.par G Γ), ∀ b ∈ w.blocks, p.1 ∈ b → p.2 ∉ b) ∧
      ∀ K, f K ≠ 0 → ∃ m : Sym × Sym → ℕ,
        K = ∏ p ∈ L, CfgWires.wireConfiguration .neg p.1 p.2 ^ m p :=
  ⟨partnerLinking s (Sequent.leaves (G :: Γ)) f, isLinking_partnerLinking hq hd hf,
    fun _ hp w _ hb h1 => notMem_of_mem_partnerLinking hq hd hf hp w hb h1,
    fun _ hK => eq_prod_partnerLinking hq hd hf hK⟩

end CfgMixNets

end Contraction.AtOne
