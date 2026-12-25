import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.UniformProofs
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.WireSums

/-!
# Uniform points are proof nets: step (g), last part

Step (g) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6 (label `proofs:thm:rec-tight`), ends: "So `u` is the series of a linking of
`F`, with the weight `1` on each wire. In the free interpretation, by (a), an accepted
interaction is a tree with one instance of each block test and of each wire, joined at the
leaves; so the pairs and the blocks of any switching form a tree, and the linking is a proof
net." The module `WireSums` proves the first sentence. This module proves the second, at the
record focus on the series at 1, for the correctness criterion of the module `Linkings`: at
every switching, the pairs join every two blocks (`Switching.LinksConnect`) and every pair is a
bridge (`Switching.LinksAcyclic`).

* **The graph argument** (`NetHypotheses`, `NetHypotheses.linksConnect`,
  `NetHypotheses.linksAcyclic`): let `Γ` be an accepted interaction, a tree, of a series `ρ`
  whose clauses are the wires of the pairs of a linking `L` (as for the series of `L`,
  `exists_pair_of_linkingSeries_ne_zero`) and of one main clause for each block of a switching,
  with one instance of each main clause and one link at each leaf `a`, which joins the main
  clause of the block of `a` to a wire with the leaf `a` (`LeafLink`;
  `NetHypotheses.main_label`, `NetHypotheses.point_wire`, `NetHypotheses.main_ne_point`). The
  links at two leaves meet at one main clause exactly when the leaves share a block
  (`NetHypotheses.main_eq_iff`), and at one wire exactly when they are in one pair
  (`NetHypotheses.point_eq_of_mem`, `NetHypotheses.exists_pair_of_point_eq`), and every link is
  the link at a leaf (`NetHypotheses.exists_eq_link`). So the instances whose leaves lie in
  blocks joined to a given block are closed under the links, and contain every instance, as `Γ`
  is connected; and if the pairs other than `p` joined the blocks of the two leaves of `p`, the
  links at their leaves and the link at `p.2` would join the two ends of the link at `p.1`
  without it, which is a bridge of the tree.
* **The free interpretation** (`isProofNet_freePoint`): if the series of a linking `L` of `F` is
  a point of `F` at `F_rec` in the free interpretation, by `A_y` at every atom, then step (a),
  with single leaf parts, gives these hypotheses at every switching
  (`exists_accepted_mainClause`, `exists_leafLink_blockTests`), so `L` is a proof net.
* **Uniform points** (`isProofNet_uniform`, `isProofNet_tight`): with `linkingSeries_uniform` and
  `linkingSeries_tight`, a uniform point is the series of a proof net, for a class with the free
  interpretation, `A_#^d` and `A_#^d` with the spare clause (`countPoint_of_points`), and for the
  tight interpretations.
* **Two interpretations** (`isProofNet_twoInterpretations`): the direction of the corollary "Two
  interpretations" (label `proofs:cor:rec-count`, being placed in Paper III (Logic) Section 5.6)
  that the theorem gives: a point of `F` in the free interpretation and in `A_#^d` with the spare
  clause is the series of a proof net, as the second makes it a count point (`countPoint_spare`,
  `points_spareInterpretation`).
* **Proofs give proof nets** (`linkingSeries_pairWire`, `linkingSeries_injective`,
  `ProofLinking.nonempty`, `isProofNet_of_proofLinking_of_ne`, `isProofNet_of_proofLinking`):
  with the lemma "Proof nets are uniform" (label `lem:nets-uniform`), which the module
  `UniformProofs` proves for the linkings of proofs (`linkingSeries_mem_uniformPoints`), the linking
  of a proof without mix is a proof net, as a linking is determined by its series: the soundness
  half of Danos and Regnier's theorem, obtained from the semantics. Any two distinct symbols
  serve for the record focus, and the two leaves of a pair of the linking, which is not empty,
  are two such symbols. `ProofNets/NetsOfProofs.lean` also proves this half directly, by
  induction on the proof (`ProofLinking.isProofNet`).

The paper's "one instance of each wire" is not used as such: the proof uses that the links at the
two leaves of a pair meet at one wire, as every literal at a leaf in a clause of `ρ` is the end
of the one link at that leaf (`LeafLink.eq_point`). In the other direction, every proof net
gives a proof without mix (`IsProofNet.proofLinking` in `ProofNets/Sequentialization.lean`).
Applying `linkingSeries_mem_uniformPoints` in `UniformProofs.lean` to that proof gives uniformity
for tight types, which `NetPoints.lean` states (`IsProofNet.linkingSeries_mem_uniformPoints`).
This module states the direction from the two point memberships to a proof net.
`UniformProofNets.lean` states the converse and the corollary as an equivalence
(`IsProofNet.mem_points_twoInterpretations`, `mem_points_twoInterpretations_iff`). That no
single tight interpretation works for every formula is `not_forall_characterisesProofs` in
`UniformProofNets.lean`.

Core declarations used: `Sign` (from `Interactions.Sign`); `Term` (from `Terms.Term`);
`Term.vars` (from `Interactions.Renaming`); `Interaction`, `Interaction.literal`,
`Interaction.Reaches`, `Interaction.Admissible.connected`, `Interaction.Admissible.complementary`,
`Link`, `Occurrence` (from `Interactions.Interaction`); `Interaction.item_eq_some`,
`Interaction.literal_eq_some` (from `Interactions.Occurrences`); `Interaction.mem_of_closed`
(from `Interactions.Connectivity`); `Interaction.removeLink`, `Interaction.IsTree` (from
`Execution.Trees`); `Interaction.Accepted`, `Interaction.Accepted.admissible`,
`Completion.closed` (from `Execution.Completion`).
Package declarations used: `linkingSeries_uniform`, `linkingSeries_tight`, `pairWire_injective`
(from `WireSums`); `pairWire`, `heads_pairWire`, `linkingSeries` (from `OneSetModel`);
`linkingSeries_mem_uniformPoints` (from `UniformProofs`); `IsLinking`, `Switching.Joined`,
`Switching.LinksConnect`, `Switching.LinksAcyclic`, `IsProofNet`, `ProofLinking`,
`ProofLinking.mem_leaves` (from `Linkings`); `Formula`,
`Formula.leaves`, `Formula.DistinctLeaves`, `Switching`,
`Switching.blocks`, `Switching.root`, `Switching.root_mem_blocks`, `Switching.wellFormed`,
`Switching.WellFormed.subset`, `Switching.WellFormed.nonempty`, `Switching.WellFormed.disjoint`
(from `Switchings`); `freeKind`, `LeafKind.IsVariable.isSingle`,
`reaches_of_ends`, `LeafLink.ends_swap`, `LeafLink.not_reaches` (from `LeafPartition`);
`LeafLink`, `LeafLink.eq_point`, `LeafLink.symbol_eq`, `literal_of_label_some`,
`indexConfiguration`, `indexConfiguration_of_none`, `countProgramme_clause`,
`eq_of_labelCount_le_one`, `Configuration.literalCount`, `Configuration.literalCount_prod`,
`Configuration.head_mem_heads`, `Switching.exists_mem_blocks`, `LeafKind.IsSingle`,
`pointAndAux_of_isSingle`, `mainClause_hypotheses`, `exists_leafLink_blockTests` (from
`LeafLinks`); `literalCount_kindMain_of_ne` (from `LeafArguments`); `pointAndAux`, `mainClause`,
`LeafKind.shapes`, `LeafKind.IsGenerated`, `shapeInterpretation`, `shapeInterpretation_mem`,
`points_shapeInterpretation`, `exists_accepted_mainClause` (from `UniformRecords`); `LeafKind`,
`LeafKind.Valid`, `LeafKind.valid_single_var`, `kindMain`, `kindAux`, `kindGenerators` (from
`RecordedBlockTests`); `CountIndex`, `countLabel`, `countProgramme` (from `RecordsCount`);
`labelCount`, `Series.single_apply_self`, `Series.single_apply_of_ne` (from `LabelledClasses`);
`spareInterpretation`, `points_spareInterpretation`, `countPoint_spare` (from `SpareClauses`);
`countPoint_of_points` (from `NegativeLeaves`); `markShape` (from `LeafFacts`); `RecAccepts` (from
`AtomTests`); `Interpretation`, `leafGenerators`, `tightInterpretations`, `uniformPoints` (from
`Interpretations`); `Formula.points`, `Formula.liesOn_of_mem_points` (from `BlockTests`);
`signedOn`, `flipSigns` (from `InterfacePolars`); `Series.single` (from `AtOne.Scalars`);
`Series`, `Series.LiesOn`, `Configuration.mk_out`, `Configuration.heads`,
`Configuration.heads_mk` (from `AtOne.Series`); `Configuration` (from
`ConfigurationAlgebra.Configuration`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u} [DecidableEq Sym]

/-! ## The clauses of the series of a linking -/

omit [DecidableEq Sym] in
/-- **A clause of the series of a linking is the wire of one of its pairs.** -/
theorem exists_pair_of_linkingSeries_ne_zero {L : Finset (Sym × Sym)} {E : Configuration Sym}
    (h : linkingSeries L E ≠ 0) : ∃ q ∈ L, E = pairWire q := by
  classical
  rw [linkingSeries, Finset.sum_apply] at h
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨q, hq, ?_⟩
  by_contra hE
  exact hne (Series.single_apply_of_ne _ hE)

/-! ## The tree of an accepted interaction, for any series -/

section Trees

variable {F : Formula Sym} {w : Switching F} {Atom : Type v}

/-- **The hypotheses of the graph argument**, for any series `ρ`: `ρ` lies on the leaves of `F`
with the signs `s`, and its clauses are the wires of the pairs of a linking `L` of `F`; each
`τ_j`, for a block `j` of the switching `w`, is one main clause `C_j` of the weight `1`, whose
literals lie at the leaves of `j`, with the other signs; and `Γ` is an accepted interaction of
`ρ` and the `τ_j`, closed on the leaves of `F`, with one instance of each `C_j`, and a tree. -/
structure NetHypotheses (w : Switching F) (s : Sym → Sign) (atom : Sym → Atom)
    (L : Finset (Sym × Sym)) (ρ : Series Sym) (τ : w.blocks → Series Sym)
    (C : w.blocks → Configuration Sym) (Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ)) :
    Prop where
  distinct : F.DistinctLeaves
  linking : IsLinking atom s F.leaves L
  liesOn : ρ.LiesOn (signedOn s ↑F.leaves)
  wires : ∀ E, ρ E ≠ 0 → ∃ q ∈ L, E = pairWire q
  single : ∀ j, τ j = Series.single (C j) 1
  heads : ∀ j, (C j).heads ⊆ signedOn (flipSigns s) ↑F.leaves
  block : ∀ j a, 0 < (C j).literalCount a → a ∈ j.1
  accepted : Γ.Accepted (countProgramme ρ τ).clause (· ∈ (↑F.leaves : Set Sym)) .closed
  labels : ∀ j, labelCount (countLabel ρ τ) j Γ = 1
  tree : Γ.IsTree

variable {s : Sym → Sign} {atom : Sym → Atom} {L : Finset (Sym × Sym)} {ρ : Series Sym}
  {τ : w.blocks → Series Sym} {C : w.blocks → Configuration Sym}
  {Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
  {lk : Sym → Link} {mn pt : Sym → Occurrence}

namespace NetHypotheses

/-- **The link at a leaf joins the main clause of its block.** -/
theorem main_label (hH : NetHypotheses w s atom L ρ τ C Γ)
    (hlk : ∀ a ∈ F.leaves, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {a : Sym}
    (ha : a ∈ F.leaves) :
    ∃ i j, Γ.instances[(mn a).inst]? = some i ∧ countLabel ρ τ i = some j ∧ a ∈ j.1 := by
  obtain ⟨i, j, hi, hj⟩ := (hlk a ha).main_label
  obtain ⟨x, hx, hxa, -⟩ := (hlk a ha).main_literal
  have h := (literal_of_label_some hH.single hH.heads hx hi hj).2.2.1
  rw [hxa] at h
  exact ⟨i, j, hi, hj, hH.block j a h⟩

/-- **The link at a leaf joins a wire of `L` with that leaf.** -/
theorem point_wire (hH : NetHypotheses w s atom L ρ τ C Γ)
    (hlk : ∀ a ∈ F.leaves, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {a : Sym}
    (ha : a ∈ F.leaves) :
    ∃ i, Γ.instances[(pt a).inst]? = some i ∧ countLabel ρ τ i = none ∧
      ∃ q ∈ L, indexConfiguration i = pairWire q ∧ (a = q.1 ∨ a = q.2) := by
  obtain ⟨i, hi, hl⟩ := (hlk a ha).point_label
  obtain ⟨x, hx, hxa, -⟩ := (hlk a ha).point_literal
  obtain ⟨q, hq, hE⟩ := hH.wires _ (indexConfiguration_of_none hl)
  obtain ⟨i', hi', hpos⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
  rw [hi, Option.some.injEq] at hi'
  subst hi'
  rw [countProgramme_clause] at hpos
  have hhead := Configuration.head_mem_heads (List.mem_of_getElem? hpos)
  rw [hE, heads_pairWire] at hhead
  refine ⟨i, hi, hl, q, hq, hE, ?_⟩
  rcases hhead with h | h
  · exact Or.inl (hxa.symm.trans (congrArg Prod.snd h))
  · exact Or.inr (hxa.symm.trans (congrArg Prod.snd (Set.mem_singleton_iff.1 h)))

/-- The main end of the link at a leaf and the point end of the link at a leaf lie in different
instances. -/
theorem main_ne_point (hH : NetHypotheses w s atom L ρ τ C Γ)
    (hlk : ∀ a ∈ F.leaves, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {a a' : Sym}
    (ha : a ∈ F.leaves) (ha' : a' ∈ F.leaves) : (mn a).inst ≠ (pt a').inst := by
  intro h
  obtain ⟨i, j, hi, hj, -⟩ := hH.main_label hlk ha
  obtain ⟨i', hi', hl', -⟩ := hH.point_wire hlk ha'
  rw [h, hi', Option.some.injEq] at hi
  subst hi
  rw [hl'] at hj
  cases hj

/-- **Two leaves have their links at one main clause exactly when they share a block.** -/
theorem main_eq_iff (hH : NetHypotheses w s atom L ρ τ C Γ)
    (hlk : ∀ a ∈ F.leaves, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {a a' : Sym}
    (ha : a ∈ F.leaves) (ha' : a' ∈ F.leaves) :
    (mn a).inst = (mn a').inst ↔ ∃ b ∈ w.blocks, a ∈ b ∧ a' ∈ b := by
  obtain ⟨i, j, hi, hj, haj⟩ := hH.main_label hlk ha
  obtain ⟨i', j', hi', hj', haj'⟩ := hH.main_label hlk ha'
  constructor
  · intro h
    rw [h, hi', Option.some.injEq] at hi
    subst hi
    rw [hj', Option.some.injEq] at hj
    subst hj
    exact ⟨j'.1, j'.2, haj, haj'⟩
  · rintro ⟨b, hb, hab, ha'b⟩
    have hwf := w.wellFormed hH.distinct
    have hjb : j.1 = b := by
      by_contra hne
      exact Finset.disjoint_left.1 (hwf.disjoint _ j.2 _ hb hne) haj hab
    have hj'b : j'.1 = b := by
      by_contra hne
      exact Finset.disjoint_left.1 (hwf.disjoint _ j'.2 _ hb hne) haj' ha'b
    have hjj : j = j' := Subtype.ext (hjb.trans hj'b.symm)
    subst hjj
    exact eq_of_labelCount_le_one (hH.labels j).le hi hj hi' hj'

/-- **The two leaves of a pair have their links at one wire.** -/
theorem point_eq_of_mem (hH : NetHypotheses w s atom L ρ τ C Γ)
    (hlk : ∀ a ∈ F.leaves, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {q : Sym × Sym}
    (hq : q ∈ L) : (pt q.1).inst = (pt q.2).inst := by
  have hq1 : q.1 ∈ F.leaves := hH.linking.fst_mem q hq
  have hq2 : q.2 ∈ F.leaves := hH.linking.snd_mem q hq
  obtain ⟨i, hi, hl, q', hq', hE, h1⟩ := hH.point_wire hlk hq1
  have hqq : q' = q := by
    obtain ⟨p, -, hp⟩ := hH.linking.existsUnique q.1 hq1
    exact (hp q' ⟨hq', h1.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩).trans
      (hp q ⟨hq, Or.inl rfl⟩).symm
  subst hqq
  have hhead : (Sign.neg, q'.2) ∈ (indexConfiguration i).heads := by
    rw [hE, heads_pairWire]
    exact Set.mem_insert_of_mem _ rfl
  rw [← Configuration.mk_out (indexConfiguration i), Configuration.heads_mk] at hhead
  obtain ⟨x, hxE, hx⟩ := hhead
  cases x with
  | term t => cases hx
  | literal y =>
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hxE
    have hy : y.symbol = q'.2 := congrArg Prod.snd (Option.some.inj hx)
    have hlit : Γ.literal (countProgramme ρ τ).clause ⟨(pt q'.1).inst, k⟩ = some y := by
      rw [Interaction.literal_eq_some, Interaction.item_eq_some]
      exact ⟨i, hi, by rw [countProgramme_clause]; exact hk⟩
    have e := congrArg Occurrence.inst ((hlk q'.2 hq2).eq_point hH.liesOn hH.accepted hlit hy hi hl)
    exact e

/-- **Two leaves have their links at one wire only when they are in one pair.** -/
theorem exists_pair_of_point_eq (hH : NetHypotheses w s atom L ρ τ C Γ)
    (hlk : ∀ a ∈ F.leaves, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {a a' : Sym}
    (ha : a ∈ F.leaves) (ha' : a' ∈ F.leaves) (h : (pt a).inst = (pt a').inst) :
    ∃ q ∈ L, (a = q.1 ∨ a = q.2) ∧ (a' = q.1 ∨ a' = q.2) := by
  obtain ⟨i, hi, -, q, hq, hE, haq⟩ := hH.point_wire hlk ha
  obtain ⟨i', hi', -, q', hq', hE', ha'q'⟩ := hH.point_wire hlk ha'
  rw [h, hi', Option.some.injEq] at hi
  subst hi
  obtain rfl := pairWire_injective (hE.symm.trans hE')
  exact ⟨q, hq, haq, ha'q'⟩

/-- **Every link is the link at a leaf.** -/
theorem exists_eq_link (hH : NetHypotheses w s atom L ρ τ C Γ)
    (hlk : ∀ a ∈ F.leaves, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {l : Link}
    (hl : l ∈ Γ.links) : ∃ c ∈ F.leaves, l = lk c := by
  obtain ⟨x, y, hx, -, hA, -⟩ := hH.accepted.admissible.complementary l hl
  exact ⟨x.symbol, hA, (hlk x.symbol hA).unique l hl x hx rfl⟩

/-- **The pairs join every two blocks** (`Switching.LinksConnect`): the accepted interaction is
connected; the main clause of a block and the wire of a pair are linked only at the leaves of
that block and of that pair, so a path of links between the main clauses of two blocks is a path
of pairs between them. -/
theorem linksConnect (hH : NetHypotheses w s atom L ρ τ C Γ)
    (hlk : ∀ a ∈ F.leaves, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) : w.LinksConnect L := by
  intro b hb b' hb'
  have hwf := w.wellFormed hH.distinct
  let J : Sym → Prop := fun c => ∀ b'' ∈ w.blocks, c ∈ b'' → w.Joined L b b''
  have hblock : ∀ b₀ ∈ w.blocks, ∀ c ∈ b₀, ∀ c' ∈ b₀, J c → J c' := by
    intro b₀ hb₀ c hc c' hc' h b'' hb'' hc''
    have e : b'' = b₀ := by
      by_contra hne
      exact Finset.disjoint_left.1 (hwf.disjoint _ hb'' _ hb₀ hne) hc'' hc'
    subst e
    exact h b'' hb'' hc
  have hpair : ∀ q ∈ L, J q.1 → J q.2 := by
    intro q hq h b₂ hb₂ h₂
    obtain ⟨b₁, hb₁, h₁⟩ := Switching.exists_mem_blocks w (hH.linking.fst_mem q hq)
    exact (h b₁ hb₁ h₁).tail ⟨hb₁, hb₂, q, hq, Or.inl ⟨h₁, h₂⟩⟩
  have hpair' : ∀ q ∈ L, J q.2 → J q.1 := by
    intro q hq h b₁ hb₁ h₁
    obtain ⟨b₂, hb₂, h₂⟩ := Switching.exists_mem_blocks w (hH.linking.snd_mem q hq)
    exact (h b₂ hb₂ h₂).tail ⟨hb₂, hb₁, q, hq, Or.inr ⟨h₂, h₁⟩⟩
  have hwire : ∀ c ∈ F.leaves, ∀ c' ∈ F.leaves, (pt c).inst = (pt c').inst → J c → J c' := by
    intro c hc c' hc' e h
    obtain ⟨q, hq, hcq, hc'q⟩ := hH.exists_pair_of_point_eq hlk hc hc' e
    have h₁ : J q.1 := by
      rcases hcq with rfl | rfl
      · exact h
      · exact hpair' q hq h
    rcases hc'q with rfl | rfl
    · exact h₁
    · exact hpair q hq h₁
  let S : ℕ → Prop := fun n => ∀ c ∈ F.leaves, ((mn c).inst = n ∨ (pt c).inst = n) → J c
  have hS : ∀ l ∈ Γ.links, S l.1.inst ↔ S l.2.inst := by
    intro l hl
    obtain ⟨c₀, hc₀, rfl⟩ := hH.exists_eq_link hlk hl
    have key : S (mn c₀).inst ↔ S (pt c₀).inst := by
      constructor
      · intro h c hc hcn
        rcases hcn with e | e
        · exact absurd e (hH.main_ne_point hlk hc hc₀)
        · exact hwire c₀ hc₀ c hc e.symm (h c₀ hc₀ (Or.inl rfl))
      · intro h c hc hcn
        rcases hcn with e | e
        · obtain ⟨b₀, hb₀, h₀, h₁⟩ := (hH.main_eq_iff hlk hc₀ hc).1 e.symm
          exact hblock b₀ hb₀ c₀ h₀ c h₁ (h c₀ hc₀ (Or.inr rfl))
        · exact absurd e.symm (hH.main_ne_point hlk hc₀ hc)
    rcases (hlk c₀ hc₀).ends with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [← e₁, ← e₂]
      exact key
    · rw [← e₁, ← e₂]
      exact key.symm
  obtain ⟨a, ha⟩ := hwf.nonempty b hb
  obtain ⟨a', ha'⟩ := hwf.nonempty b' hb'
  have haF := hwf.subset b hb ha
  have ha'F := hwf.subset b' hb' ha'
  have hJa : J a := by
    intro b'' hb'' hab''
    have e : b'' = b := by
      by_contra hne
      exact Finset.disjoint_left.1 (hwf.disjoint _ hb'' _ hb hne) hab'' ha
    subst e
    exact .refl
  have hSa : S (mn a).inst := by
    intro c hc hcn
    rcases hcn with e | e
    · obtain ⟨b₀, hb₀, h₀, h₁⟩ := (hH.main_eq_iff hlk hc haF).1 e
      exact hblock b₀ hb₀ a h₁ c h₀ hJa
    · exact absurd e.symm (hH.main_ne_point hlk haF hc)
  have hlt : ∀ c ∈ F.leaves, (mn c).inst < Γ.instances.length := by
    intro c hc
    obtain ⟨i, -, hi, -⟩ := hH.main_label hlk hc
    exact (List.getElem?_eq_some_iff.1 hi).1
  exact Interaction.mem_of_closed hH.accepted.admissible.connected hS (hlt a haF) hSa
    (hlt a' ha'F) a' ha'F (Or.inl rfl) b' hb' ha'

/-- **Every pair is a bridge** (`Switching.LinksAcyclic`): if the pairs other than `p` joined
the block of `p.1` to the block of `p.2`, the links at their leaves would join the main clause
of the first block to that of the second, and the link at `p.2` would join it to the wire of
`p`, so the link at `p.1` would not be a bridge of the tree. -/
theorem linksAcyclic (hH : NetHypotheses w s atom L ρ τ C Γ)
    (hlk : ∀ a ∈ F.leaves, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) : w.LinksAcyclic L := by
  intro p hp b hb b' hb' h₁ h₂ hj
  have hwf := w.wellFormed hH.distinct
  have hp₁ : p.1 ∈ F.leaves := hH.linking.fst_mem p hp
  have hp₂ : p.2 ∈ F.leaves := hH.linking.snd_mem p hp
  have hne : ∀ q ∈ L, q ≠ p → ∀ c ∈ F.leaves, (c = q.1 ∨ c = q.2) → lk c ≠ lk p.1 := by
    intro q hq hqp c hc hcq e
    have hcp : c = p.1 := (hlk c hc).symbol_eq (hlk p.1 hp₁) e
    obtain ⟨r, -, hr⟩ := hH.linking.existsUnique p.1 hp₁
    have hq' : q ∈ L ∧ (q.1 = p.1 ∨ q.2 = p.1) := by
      refine ⟨hq, ?_⟩
      rcases hcq with e' | e'
      · exact Or.inl (e'.symm.trans hcp)
      · exact Or.inr (e'.symm.trans hcp)
    exact hqp ((hr q hq').trans (hr p ⟨hp, Or.inl rfl⟩).symm)
  have hcross : ∀ q ∈ L, q ≠ p →
      (Γ.removeLink (lk p.1)).Reaches (mn q.1).inst (mn q.2).inst := by
    intro q hq hqp
    have hq₁ : q.1 ∈ F.leaves := hH.linking.fst_mem q hq
    have hq₂ : q.2 ∈ F.leaves := hH.linking.snd_mem q hq
    have h := reaches_of_ends (hlk q.1 hq₁).mem (hne q hq hqp q.1 hq₁ (Or.inl rfl))
      (hlk q.1 hq₁).ends (Interaction.Reaches.refl (mn q.1).inst)
    rw [hH.point_eq_of_mem hlk hq] at h
    exact reaches_of_ends (hlk q.2 hq₂).mem (hne q hq hqp q.2 hq₂ (Or.inr rfl))
      (hlk q.2 hq₂).ends_swap h
  have hlift : ∀ b₂, w.Joined (L.erase p) b b₂ → ∀ c ∈ b₂,
      (Γ.removeLink (lk p.1)).Reaches (mn p.1).inst (mn c).inst := by
    intro b₂ hj₂
    induction hj₂ with
    | refl =>
      intro c hc
      rw [(hH.main_eq_iff hlk hp₁ (hwf.subset b hb hc)).2 ⟨b, hb, h₁, hc⟩]
      exact .refl _
    | tail _ hstep ih =>
      obtain ⟨-, hb₂, q, hq, hjoin⟩ := hstep
      obtain ⟨hqp, hqL⟩ := Finset.mem_erase.1 hq
      intro c hc
      have hcF := hwf.subset _ hb₂ hc
      rcases hjoin with ⟨hq₁, hq₂⟩ | ⟨hq₂, hq₁⟩
      · rw [← (hH.main_eq_iff hlk (hH.linking.snd_mem q hqL) hcF).2 ⟨_, hb₂, hq₂, hc⟩]
        exact (ih q.1 hq₁).trans (hcross q hqL hqp)
      · rw [← (hH.main_eq_iff hlk (hH.linking.fst_mem q hqL) hcF).2 ⟨_, hb₂, hq₁, hc⟩]
        exact (ih q.2 hq₂).trans (hcross q hqL hqp).symm
  have hne₂ : lk p.2 ≠ lk p.1 := by
    intro e
    have e' := (hlk p.2 hp₂).symbol_eq (hlk p.1 hp₁) e
    have hs₁ := hH.linking.sign_fst p hp
    have hs₂ := hH.linking.sign_snd p hp
    rw [e', hs₁] at hs₂
    cases hs₂
  have h := reaches_of_ends (hlk p.2 hp₂).mem hne₂ (hlk p.2 hp₂).ends (hlift b' hj p.2 h₂)
  rw [← hH.point_eq_of_mem hlk hp] at h
  exact (hlk p.1 hp₁).not_reaches hH.accepted hH.tree h

end NetHypotheses

end Trees

/-! ## The free interpretation -/

section Free

variable {m n : Sym} {F : Formula Sym} {Atom : Type v} {o : Sym}

/-- **The linking is a proof net** (the last paragraph of step (g) of the proof of the theorem
"Tight types at F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6): if the series
of a linking `L` of `F` is a point of `F` at `F_rec` in the free interpretation, in which every
atom stands for `A_y`, then `L` is a proof net. At each switching, the accepted interaction of
step (a) has one instance of each main clause, one link at each leaf and is a tree; the pairs
join the blocks along its links, and every pair is a bridge, as every link is. -/
theorem isProofNet_freePoint {atom : Sym → Atom} (y : ℕ) (hn : n ≠ m) (s : Sym → Sign)
    (hF : F.DistinctLeaves) {L : Finset (Sym × Sym)} (hL : IsLinking atom s F.leaves L)
    (hu : linkingSeries L ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]})))) :
    IsProofNet atom s F L := by
  have hshape : ∀ a ∈ F.leaves, (freeKind s y a).shapes =
      (fun _ : Atom => ({[.var y]} : Set (List (Term Sym)))) (atom a) := by
    intro a _
    unfold freeKind
    split_ifs <;> rfl
  have hgen : ∀ a ∈ F.leaves,
      ((freeKind s y a).IsGenerated ↔ s a = (fun _ : Atom => Sign.pos) (atom a)) := by
    intro a _
    unfold freeKind
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => trivial⟩
    · exact ⟨fun h' => False.elim h', fun h' => absurd h' h⟩
  have hκ : ∀ a ∈ F.leaves, (freeKind s y a).Valid := by
    intro a _
    unfold freeKind
    split_ifs
    · exact LeafKind.valid_single_var _ y
    · trivial
  have hsingle : ∀ a ∈ F.leaves, (freeKind s y a).IsSingle := by
    intro a _
    unfold freeKind
    split_ifs
    · exact LeafKind.IsVariable.isSingle ⟨y, rfl⟩
    · exact LeafKind.IsVariable.isSingle ⟨y, rfl⟩
  have hpts : linkingSeries L ∈ F.points (RecAccepts m) s
      (kindGenerators m s (freeKind s y)) := by
    rw [← points_shapeInterpretation (m := m) (o := o) (atom := atom) (s := s)
      (σ := fun _ : Atom => Sign.pos) (𝒬 := fun _ : Atom => ({[.var y]} : Set (List (Term Sym))))
      (κ := freeKind s y) (F := F) hshape hgen]
    exact hu
  refine ⟨hF, hL, fun w => ?_⟩
  obtain ⟨-, -, -, Γ, hΓ, -, hΓ1, hΓt⟩ := exists_accepted_mainClause hn s w hF hκ hpts
  have hρu := pointAndAux_of_isSingle (s := s) w hF hsingle (linkingSeries L)
  obtain ⟨hC, -⟩ := mainClause_hypotheses (s := s) w hF hsingle
  have hmain : ∃ j, labelCount (countLabel (pointAndAux (linkingSeries L)
      (kindAux s (freeKind s y)) w.blocks)
      fun j : w.blocks => mainClause (kindMain s (freeKind s y)) j.1) j Γ ≠ 0 :=
    ⟨⟨w.root, w.root_mem_blocks⟩, by rw [hΓ1]; exact one_ne_zero⟩
  have hex : ∀ a, ∃ (l : Link) (main point : Occurrence), a ∈ F.leaves →
      LeafLink (pointAndAux (linkingSeries L) (kindAux s (freeKind s y)) w.blocks)
        (fun j : w.blocks => mainClause (kindMain s (freeKind s y)) j.1) s Γ a l main point := by
    intro a
    by_cases ha : a ∈ F.leaves
    · obtain ⟨l, main, point, h⟩ :=
        exists_leafLink_blockTests hn s w hF hκ hsingle hpts hΓ hmain ha
      exact ⟨l, main, point, fun _ => h⟩
    · exact ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0⟩, ⟨0, 0⟩, fun h => absurd h ha⟩
  choose lk mn pt hlk using hex
  have hH : NetHypotheses w s atom L
      (pointAndAux (linkingSeries L) (kindAux s (freeKind s y)) w.blocks)
      (fun j : w.blocks => mainClause (kindMain s (freeKind s y)) j.1)
      (fun j : w.blocks => ∏ i ∈ j.1, kindMain s (freeKind s y) i) Γ :=
    { distinct := hF
      linking := hL
      liesOn := by
        rw [hρu]
        exact Formula.liesOn_of_mem_points hpts
      wires := fun E hE => exists_pair_of_linkingSeries_ne_zero (by rw [← hρu]; exact hE)
      single := fun _ => rfl
      heads := hC
      block := fun j a h => by
        by_contra ha
        rw [Configuration.literalCount_prod, Finset.sum_eq_zero fun i hi =>
          literalCount_kindMain_of_ne fun e : i = a => ha (e ▸ hi)] at h
        exact lt_irrefl 0 h
      accepted := hΓ
      labels := hΓ1
      tree := hΓt }
  exact ⟨hH.linksConnect hlk, hH.linksAcyclic hlk⟩

/-- **Step (g) for uniform points: `u` is the series of a proof net** (the theorem "Tight types
at F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6): for a uniform point `u` of
`F` for a class of interpretations that contains the free interpretation, `A_#^d` and `A_#^d`
with the spare clause, with marks `d` that tell the atoms of the leaves apart, `u` is the series
of a proof net. `A_#^d` makes `u` a count point (`countPoint_of_points`); so does `A_#^d` with the
spare clause, which is why `isProofNet_twoInterpretations` does without `A_#^d`. -/
theorem isProofNet_uniform {Cl : Set (Interpretation Atom Sym)} {atom : Sym → Atom} (y : ℕ)
    (hfree : shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}) ∈ Cl)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n)
    (hdinj : ∀ a ∈ F.leaves, ∀ b ∈ F.leaves, d (atom a) = d (atom b) → atom a = atom b)
    (hcount : shapeInterpretation m o (fun _ => .pos)
      (fun α => Set.range (markShape (d α) (.symbol n))) ∈ Cl)
    {b : Term Sym} (hb : b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α)
    (hspare : spareInterpretation m o (fun α => Set.range (markShape (d α) (.symbol n))) b ∈ Cl)
    (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s Cl F) :
    ∃ L : Finset (Sym × Sym), IsProofNet atom s F L ∧ u = linkingSeries L := by
  obtain ⟨L, hL, rfl⟩ := linkingSeries_uniform y hfree hd hdinj hb hspare hn s hF hu
    (countPoint_of_points hn s hF hd (hu.2 _ hcount))
  exact ⟨L, isProofNet_freePoint y hn s hF hL (hu.2 _ hfree), rfl⟩

/-- **The corollary "Two interpretations"** (label `proofs:cor:rec-count`, being placed in Paper III
(Logic) Section 5.6), the direction that the theorem "Tight types at F_rec" (LOG-154) gives: let `d`
be marks that tell the atoms of the leaves apart, terms without variables with `d α ≠ c_0 = n`, and
`b` a term without variables with `b ≠ c_0` and `b ≠ d α` for every atom `α`. A series `u` that is a
point of `F` at `F_rec` in the two interpretations, the free one, by `A_y` at every atom, and
`A_#^d` with the spare clause, is the series of a proof net. The second interpretation makes `u` a
count point (`countPoint_spare`), which is all that steps (e) and (f) use, and serves step (g)
itself. The first serves steps (b) to (d) and the correctness criterion. For the converse,
`IsProofNet.proofLinking` gives a proof without mix to which the lemma "Proof nets are
uniform" (`linkingSeries_mem_uniformPoints`, label `lem:nets-uniform`) applies: that is
`IsProofNet.mem_points_twoInterpretations` in `UniformProofNets.lean`, with the corollary as an
equivalence (`mem_points_twoInterpretations_iff`). That no single tight interpretation works for
every formula is `not_forall_characterisesProofs` in `UniformProofNets.lean`. -/
theorem isProofNet_twoInterpretations {atom : Sym → Atom} (y : ℕ) {d : Atom → Term Sym}
    (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n)
    (hdinj : ∀ a ∈ F.leaves, ∀ b ∈ F.leaves, d (atom a) = d (atom b) → atom a = atom b)
    {b : Term Sym} (hb : b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α) (hn : n ≠ m)
    (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hfree : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}))))
    (hspare : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (spareInterpretation m o (fun α => Set.range (markShape (d α) (.symbol n))) b))) :
    ∃ L : Finset (Sym × Sym), IsProofNet atom s F L ∧ u = linkingSeries L := by
  have hu : u ∈ uniformPoints (RecAccepts m) o atom s
      {shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}),
        spareInterpretation m o (fun α => Set.range (markShape (d α) (.symbol n))) b} F := by
    refine ⟨Formula.liesOn_of_mem_points hfree, fun I hI => ?_⟩
    rcases hI with rfl | rfl
    · exact hfree
    · exact hspare
  rw [points_spareInterpretation] at hspare
  obtain ⟨L, hL, rfl⟩ := linkingSeries_uniform y (Set.mem_insert _ _) hd hdinj hb
    (Set.mem_insert_of_mem _ rfl) hn s hF hu (countPoint_spare hn s hd hb atom hF hspare)
  exact ⟨L, isProofNet_freePoint y hn s hF hL hfree, rfl⟩

/-- **Step (g) for the tight interpretations: `u` is the series of a proof net** (the theorem
"Tight types at F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6): a uniform point
of `F` in the tight interpretations is the series of a proof net. -/
theorem isProofNet_tight {atom : Sym → Atom} (hn : n ≠ m) (s : Sym → Sign)
    (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F) :
    ∃ L : Finset (Sym × Sym), IsProofNet atom s F L ∧ u = linkingSeries L := by
  obtain ⟨L, hL, rfl⟩ := linkingSeries_tight hn s hF hu
  exact ⟨L, isProofNet_freePoint 0 hn s hF hL (hu.2 _ (shapeInterpretation_mem m o _ _)), rfl⟩

end Free

/-! ## Proofs give proof nets -/

section Proofs

variable {m n : Sym} {F : Formula Sym} {Atom : Type v}

/-- The series of a linking weighs the wire of a pair `1` if the pair is in the linking, and `0`
otherwise. -/
theorem linkingSeries_pairWire (L : Finset (Sym × Sym)) (q : Sym × Sym) :
    linkingSeries L (pairWire q) = if q ∈ L then 1 else 0 := by
  rw [linkingSeries, Finset.sum_apply, Finset.sum_congr rfl fun p _ =>
    show Series.single (pairWire p) 1 (pairWire q) = if q = p then 1 else 0 by
      split_ifs with h
      · subst h
        exact Series.single_apply_self _ _
      · exact Series.single_apply_of_ne _ fun e => h (pairWire_injective e)]
  exact Finset.sum_ite_eq L q fun _ => 1

omit [DecidableEq Sym] in
/-- **A linking is determined by its series.** -/
theorem linkingSeries_injective : Function.Injective (linkingSeries (Sym := Sym)) := by
  classical
  intro L L' h
  ext q
  have e := congrFun h (pairWire q)
  rw [linkingSeries_pairWire, linkingSeries_pairWire] at e
  by_cases hq : q ∈ L <;> by_cases hq' : q ∈ L' <;> simp_all

/-- **The linking of a proof is not empty**: an axiom gives one pair, the par and exchange rules
keep the linking, and the tensor and mix rules take unions. -/
theorem _root_.TranscendentalSyntax.ProofNets.ProofLinking.nonempty {atom : Sym → Atom}
    {s : Sym → Sign} {mix : Bool} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix Γ L) : L.Nonempty := by
  induction h with
  | axiomRule => exact Finset.singleton_nonempty _
  | par _ ih => exact ih
  | tensor _ _ ih _ => exact ih.mono Finset.subset_union_left
  | exchange _ _ ih => exact ih
  | mix _ _ _ ih _ => exact ih.mono Finset.subset_union_left

/-- **The linking of a proof without mix is a proof net, given two symbols `n ≠ m`**, the record
symbol `m` and the counting symbol `n`; the base symbol is taken to be `m`. The series of `L` is
a uniform point of `F` in the tight interpretations at `F_rec` (`linkingSeries_mem_uniformPoints`,
by induction on the proof), so it is the series of a proof net (`isProofNet_tight`), which is
`L`, as a linking is determined by its series (`linkingSeries_injective`). -/
theorem isProofNet_of_proofLinking_of_ne (hn : n ≠ m) {atom : Sym → Atom} (s : Sym → Sign)
    (hF : F.DistinctLeaves) {L : Finset (Sym × Sym)} (hL : ProofLinking atom s false [F] L) :
    IsProofNet atom s F L := by
  have hu := linkingSeries_mem_uniformPoints (q := RecAccepts m) (o := m)
    (C := tightInterpretations m) (fun h => absurd h Bool.false_ne_true) subset_rfl hF hL
  obtain ⟨L', hL', e⟩ := isProofNet_tight hn s hF hu
  rw [linkingSeries_injective e]
  exact hL'

/-- **The linking of a proof without mix is a proof net** (the lemma "Proof nets are uniform"
(label `lem:nets-uniform`) and the theorem "Tight types at F_rec" (LOG-154), Paper III (Logic)
Section 5): for a formula `F` with distinct leaves and the linking `L` of a proof of `F` without
the mix rule, `L` is a proof net, at every switching of `F`. This is the soundness half of Danos
and Regnier's theorem, obtained from the semantics (`isProofNet_of_proofLinking_of_ne`). Any two
distinct symbols serve there, and the leaves of a pair of `L` are two such symbols: the linking of
a proof is not empty (`ProofLinking.nonempty`), and the two leaves of a pair have the signs `+`
and `-` (`ProofLinking.mem_leaves`). A direct proof, by induction on the proof, with no
interpretation and no series, is `ProofLinking.isProofNet` in `ProofNets/NetsOfProofs.lean`. -/
theorem isProofNet_of_proofLinking {atom : Sym → Atom} (s : Sym → Sign) (hF : F.DistinctLeaves)
    {L : Finset (Sym × Sym)} (hL : ProofLinking atom s false [F] L) : IsProofNet atom s F L := by
  obtain ⟨p, hp⟩ := hL.nonempty
  obtain ⟨-, -, h1, h2, -⟩ := hL.mem_leaves p hp
  refine isProofNet_of_proofLinking_of_ne (m := p.1) (n := p.2) (fun e => ?_) s hF hL
  rw [e, h1] at h2
  cases h2

end Proofs

end Contraction.AtOne
