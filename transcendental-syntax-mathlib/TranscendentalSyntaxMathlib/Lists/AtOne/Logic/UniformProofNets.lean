import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.UniformNets
import TranscendentalSyntaxMathlib.ProofNets.MixNets
import TranscendentalSyntaxMathlib.ProofNets.ParInversion
import TranscendentalSyntaxMathlib.ProofNets.Sequentialization

/-!
# Proof nets and uniform points

The consequences of sequentialization (`IsProofNet.proofLinking` in `Sequentialization`) for the
semantics of Paper III (Logic) at main 5b57eef5. With the soundness half in `UniformNets`
(`isProofNet_of_proofLinking`), the proof nets of a formula with distinct leaves are the linkings of
its proofs without mix, and the results of `UniformProofs` and `UniformNets` on the linkings of
proofs hold for all proof nets. With Fleury and Retoré's theorem (`IsMixNet.proofLinking` in
`MixNets`), Lemma 5.3 holds for mix nets too.

* **Danos and Regnier's theorem without mix** (`isProofNet_iff_proofLinking`,
  `proofLinking_and_not_isProofNet`), which the paper cites in Section 5, the paragraph
  "Formulas and proofs", for a formula with distinct leaves: its proof nets are the linkings of
  its proofs without mix. The leaves must be
  distinct: two copies of one axiom, joined by a tensor and then by two pars, give a proof of
  `((j ⊗ j) ⅋ i) ⅋ i` whose linking `{(i, j)}` is not a proof net.
* **Proof nets and mix nets are uniform** (`IsProofNet.linkingSeries_mem_uniformPoints`,
  `IsMixNet.linkingSeries_mem_uniformPoints`): Lemma 5.3 (LOG-048) for proof nets, at every focus
  and for every class of interpretations by tight types; `UniformProofs` proves it for the linkings
  of proofs. The lemma's clause for mix nets (Paper III (Logic) at main 1bc4e5e9), at every focus
  that accepts sums, follows from Fleury and Retoré's theorem (`IsMixNet.proofLinking` in
  `MixNets`), for tight types as well. `Foci` applies it at `F_fin`, `F_GoI` and `F_set`, which
  accept sums.
* **Tight types at F_rec, for a formula** (`uniformPoints_tight_eq`): the theorem (LOG-154, being
  placed in Paper III (Logic) Section 5.6) for a formula with distinct leaves, with `c_0 = n` other
  than the record mark `m`: its uniform points at `F_rec` in the tight interpretations are exactly
  the series of its proof nets.
* **Tight types at F_rec, for a sequent** (`isProofNet_sequentPar_iff`,
  `uniformPoints_tight_eq_sequent`, `uniformPoints_tight_sequentPar_perm`): the theorem's "and so
  of every sequent". A sequent `G :: Γ` with distinct leaves stands for the par of its formulas
  (`Sequent.par`, in `ParInversion`). By par inversion, the proof nets of that par are the
  linkings of the proofs of the sequent without mix, so its uniform points are exactly their
  series, and they do not depend on the order of the formulas.
* **Two interpretations** (`IsProofNet.mem_points_twoInterpretations`,
  `mem_points_twoInterpretations_iff`, `exists_marks_spare`): the first sentence of the corollary
  "Two interpretations" (label `proofs:cor:rec-count`, being placed in Paper III (Logic) Section
  5.6), as an equivalence. The series of a proof net is a point of `F` in the free interpretation
  and in `A_#^d` with the spare clause, for any marks and spare term, as both interpretations are by
  tight types. Conversely, under the hypotheses of `isProofNet_twoInterpretations` (distinct leaves,
  `n ≠ m`, marks `d` without variables, with `d α ≠ c_0`, that tell the atoms of the leaves apart,
  and a spare term `b` without variables, with `b ≠ c_0` and `b ≠ d α` for every atom `α`), these
  points are series of proof nets. Marks of the paper's form `d_m = (c_0, t_m)` and a spare term
  that meet these hypotheses exist for every formula.
* **One interpretation is not enough** (`not_isProofNet_leaf`, `CharacterisesProofs`,
  `points_leaf_nonempty`, `not_characterisesProofs_leaf_and_leaf`,
  `not_forall_characterisesProofs`): the corollary's last sentence, at every focus. A formula with
  one leaf has no proof net, and in every interpretation by tight types `α` or `α*` has a point: a
  generator of the type of the atom, relabelled, or, if it has none, the zero series, as every
  series on the interface is then a test of the type. So no single interpretation characterises
  the proofs of every formula, in the sense of the paragraph "One interpretation" (being placed in
  Paper III (Logic) Section 5.6).

Core declarations used: `Sign` (from `Interactions.Sign`); `Term` (from `Terms.Term`); `Term.vars`
(from `Interactions.Renaming`). Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves` (from `Switchings`); `IsProofNet`, `ProofLinking`,
`ProofLinking.axiomRule`, `ProofLinking.tensor`, `ProofLinking.par`, `Sequent.DistinctLeaves`,
`Sequent.DistinctLeaves.perm`, `IsLinking`, `IsMixNet` (from `Linkings`); `Sequent.par`,
`Sequent.distinctLeaves_par`, `ProofLinking.sequentPar_iff`, `ProofLinking.exchange_iff` (from
`ParInversion`); `AcceptsSums`, `linkingSeries`, `linkingSeries_mem_uniformPoints` (from
`UniformProofs`); `IsProofNet.proofLinking` (from `Sequentialization`); `IsMixNet.proofLinking`
(from `MixNets`); `isProofNet_of_proofLinking`, `isProofNet_tight`, `isProofNet_twoInterpretations`
(from `UniformNets`); `Interpretation`, `leafGenerators`, `tightInterpretations`, `uniformPoints`,
`points_leaf_pos`, `points_leaf_neg` (from `Interpretations`); `subset_closureOn`,
`Series.liesOn_zero` (from `InterfacePolars`); `Series.relabel` (from `AtOne.Relabelling`);
`Formula.points` (from `BlockTests`); `RecAccepts` (from `AtomTests`); `shapeInterpretation`,
`shapeInterpretation_mem` (from `UniformRecords`); `spareInterpretation`, `spareInterpretation_mem`
(from `SpareClauses`); `markShape` (from `LeafFacts`); `exists_marks_injOn` (from `Wires`); `Series`
(from `AtOne.Series`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type v}

/-! ## Proof nets and proofs -/

/-- **Danos and Regnier's theorem without mix** (cited by Paper III (Logic) at main 5b57eef5,
Section 5, the paragraph "Formulas and proofs"), for a formula with distinct leaves: its proof
nets are the linkings of its proofs without mix. Sequentialization gives one direction
(`IsProofNet.proofLinking`) and the semantics the other (`isProofNet_of_proofLinking`). -/
theorem isProofNet_iff_proofLinking {atom : Sym → Atom} {s : Sym → Sign} {F : Formula Sym}
    (hF : F.DistinctLeaves) {L : Finset (Sym × Sym)} :
    IsProofNet atom s F L ↔ ProofLinking atom s false [F] L :=
  ⟨IsProofNet.proofLinking, isProofNet_of_proofLinking s hF⟩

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

/-! ## Proof nets and mix nets are uniform points -/

/-- **Proof nets are uniform** (Paper III (Logic) at main 5b57eef5, Lemma 5.3 (LOG-048)), for
proof nets, tight types and every focus: the series of a proof net of `F` is a uniform point of
`F` for every class of interpretations by tight types. `linkingSeries_mem_uniformPoints` proves
it for the linking of a proof; sequentialization gives the proof. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsProofNet.linkingSeries_mem_uniformPoints
    {q : Series Sym → Prop} {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {C : Set (Interpretation Atom Sym)} (hC : C ⊆ tightInterpretations o) {F : Formula Sym}
    {L : Finset (Sym × Sym)} (h : IsProofNet atom s F L) :
    linkingSeries L ∈ uniformPoints q o atom s C F :=
  Contraction.AtOne.linkingSeries_mem_uniformPoints (mix := false) (fun h => nomatch h) hC h.1
    h.proofLinking

/-- **Mix nets are uniform** (Paper III (Logic) at main 1bc4e5e9, Lemma 5.3 (LOG-048), its second
sentence: Section 5, the paragraph "Uniform points", before Section 5.1), for tight types and every
focus that accepts sums: the series of a mix net of `F` is a uniform point of `F` for every class
of interpretations by tight types. Fleury and Retoré's theorem (`IsMixNet.proofLinking`) gives a
proof with mix, to which `linkingSeries_mem_uniformPoints` applies. As for proof nets, the lemma
is stated here for tight types, where the paper states it for interval types, hence for tight
types. That `F_fin`, `F_GoI` and `F_set` accept sums, as the paper notes, is proved in `Foci`
(`finAccepts_acceptsSums`, `goiAccepts_acceptsSums`, `setAccepts_acceptsSums`), with this lemma
at each of them. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsMixNet.linkingSeries_mem_uniformPoints
    {q : Series Sym → Prop} {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {C : Set (Interpretation Atom Sym)} (hq : AcceptsSums q) (hC : C ⊆ tightInterpretations o)
    {F : Formula Sym} {L : Finset (Sym × Sym)} (h : IsMixNet atom s F L) :
    linkingSeries L ∈ uniformPoints q o atom s C F :=
  Contraction.AtOne.linkingSeries_mem_uniformPoints (mix := true) (fun _ => hq) hC h.1
    h.proofLinking

/-- **The uniform points at `F_rec` with tight types are the series of the proof nets**: for a
formula with distinct leaves, the result "Tight types at F_rec" (LOG-154, being placed in Paper
III (Logic) Section 5.6). With `c_0 = n` other than the record mark `m`, the uniform points of
`F` in the tight interpretations are exactly the series of its proof nets. -/
theorem uniformPoints_tight_eq {m n o : Sym} (hn : n ≠ m) {atom : Sym → Atom} (s : Sym → Sign)
    {F : Formula Sym} (hF : F.DistinctLeaves) :
    uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F =
      {u | ∃ L : Finset (Sym × Sym), IsProofNet atom s F L ∧ u = linkingSeries L} := by
  ext u
  constructor
  · exact isProofNet_tight (n := n) hn s hF
  · rintro ⟨L, hL, rfl⟩
    exact hL.linkingSeries_mem_uniformPoints subset_rfl

/-! ## Sequents -/

/-- **Danos and Regnier's theorem without mix, for a sequent** with distinct leaves: the proof
nets of the par of its formulas are the linkings of the proofs of the sequent without mix. -/
theorem isProofNet_sequentPar_iff {atom : Sym → Atom} {s : Sym → Sign} {G : Formula Sym}
    {Γ : List (Formula Sym)} (hΓ : Sequent.DistinctLeaves (G :: Γ)) {L : Finset (Sym × Sym)} :
    IsProofNet atom s (Sequent.par G Γ) L ↔ ProofLinking atom s false (G :: Γ) L :=
  (isProofNet_iff_proofLinking ((Sequent.distinctLeaves_par G Γ).2 hΓ)).trans
    ProofLinking.sequentPar_iff

/-- **The uniform points of a sequent at `F_rec` with tight types are the series of its proofs**:
the result "Tight types at F_rec" (LOG-154, being placed in Paper III (Logic) Section 5.6), its
words "and so of every sequent". A sequent `G :: Γ` with distinct leaves stands for the par of
its formulas; with `c_0 = n` other than the record mark `m`, its uniform points in the tight
interpretations are exactly the series of the linkings of its proofs without mix, which are the
proof nets of that par (`isProofNet_sequentPar_iff`). -/
theorem uniformPoints_tight_eq_sequent {m n o : Sym} (hn : n ≠ m) {atom : Sym → Atom}
    (s : Sym → Sign) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hΓ : Sequent.DistinctLeaves (G :: Γ)) :
    uniformPoints (RecAccepts m) o atom s (tightInterpretations o) (Sequent.par G Γ) =
      {u | ∃ L : Finset (Sym × Sym), ProofLinking atom s false (G :: Γ) L ∧
        u = linkingSeries L} := by
  rw [uniformPoints_tight_eq hn s ((Sequent.distinctLeaves_par G Γ).2 hΓ)]
  ext u
  simp only [Set.mem_ofPred_eq, isProofNet_sequentPar_iff hΓ]

/-- **The uniform points of a sequent do not depend on the order of its formulas**, at `F_rec`
with tight types: a sequent is a list of formulas "taken up to order" (Paper III (Logic) at main
5b57eef5, Section 5, the paragraph "Formulas and proofs"), and its par in any order has the same
uniform points. -/
theorem uniformPoints_tight_sequentPar_perm {m n o : Sym} (hn : n ≠ m) {atom : Sym → Atom}
    (s : Sym → Sign) {G G' : Formula Sym} {Γ Γ' : List (Formula Sym)}
    (hΓ : Sequent.DistinctLeaves (G :: Γ)) (hp : (G :: Γ).Perm (G' :: Γ')) :
    uniformPoints (RecAccepts m) o atom s (tightInterpretations o) (Sequent.par G Γ) =
      uniformPoints (RecAccepts m) o atom s (tightInterpretations o) (Sequent.par G' Γ') := by
  rw [uniformPoints_tight_eq_sequent hn s hΓ, uniformPoints_tight_eq_sequent hn s (hΓ.perm hp)]
  ext u
  simp only [Set.mem_ofPred_eq, ProofLinking.exchange_iff hp]

/-! ## The two interpretations -/

/-- **The series of a proof net is a point in the two interpretations** (the corollary "Two
interpretations", label `proofs:cor:rec-count`, being placed in Paper III (Logic) Section 5.6,
the direction that sequentialization gives): the series of a proof net of `F` is a point of `F`
at `F_rec` in the free interpretation, by `A_y` at every atom, and in `A_#^d` with the spare
clause, as both interpretations are by tight types. No hypothesis on `d` and `b` is needed. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsProofNet.mem_points_twoInterpretations
    {m n o : Sym} {atom : Sym → Atom} {s : Sym → Sign} {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsProofNet atom s F L) (y : ℕ) (d : Atom → Term Sym) (b : Term Sym) :
    linkingSeries L ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
        (shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}))) ∧
      linkingSeries L ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
        (spareInterpretation m o (fun α => Set.range (markShape (d α) (.symbol n))) b)) := by
  have hu := h.linkingSeries_mem_uniformPoints (q := RecAccepts m)
    (C := {shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}),
      spareInterpretation m o (fun α => Set.range (markShape (d α) (.symbol n))) b}) (o := o)
    (by
      rintro I (rfl | rfl)
      · exact shapeInterpretation_mem m o _ _
      · exact spareInterpretation_mem m o _ _)
  exact ⟨hu.2 _ (Set.mem_insert _ _), hu.2 _ (Set.mem_insert_of_mem _ rfl)⟩

/-- **The corollary "Two interpretations"** (label `proofs:cor:rec-count`, being placed in Paper III
(Logic) Section 5.6), its first sentence: with marks `d` that tell the atoms of the leaves apart,
terms without variables with `d α ≠ c_0 = n`, and a term `b` without variables with `b ≠ c_0` and
`b ≠ d α` for every atom `α`, a series is the series of a proof net of `F` exactly when it is a
point of `F` at `F_rec` in the free interpretation and in `A_#^d` with the spare clause. -/
theorem mem_points_twoInterpretations_iff {m n o : Sym} {atom : Sym → Atom} (y : ℕ)
    {F : Formula Sym} {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n)
    (hdinj : ∀ a ∈ F.leaves, ∀ b ∈ F.leaves, d (atom a) = d (atom b) → atom a = atom b)
    {b : Term Sym} (hb : b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α) (hn : n ≠ m)
    (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym} :
    (u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
        (shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}))) ∧
      u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
        (spareInterpretation m o (fun α => Set.range (markShape (d α) (.symbol n))) b))) ↔
      ∃ L : Finset (Sym × Sym), IsProofNet atom s F L ∧ u = linkingSeries L := by
  constructor
  · rintro ⟨hfree, hspare⟩
    exact isProofNet_twoInterpretations y hd hdinj hb hn s hF hfree hspare
  · rintro ⟨L, hL, rfl⟩
    exact hL.mem_points_twoInterpretations y d b

/-- **Marks and a spare term for every formula**, the marks of the paper's form `d_m = (c_0, t_m)`:
from marks `t` that tell the atoms of the leaves of `F` apart (`exists_marks_injOn`), the marks
`d α = (c_0, t α)` and the spare term `b = (c_0, c_0)` meet the hypotheses of
`mem_points_twoInterpretations_iff`. The term `b` differs from every mark, at every atom, as
`t α ≠ c_0`. -/
theorem exists_marks_spare (n : Sym) (atom : Sym → Atom) (F : Formula Sym) :
    ∃ (d : Atom → Term Sym) (b : Term Sym), (∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) ∧
      (∀ a ∈ F.leaves, ∀ a' ∈ F.leaves, d (atom a) = d (atom a') → atom a = atom a') ∧
      (b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α) := by
  classical
  obtain ⟨t, ht, htinj⟩ := exists_marks_injOn n (F.leaves.image atom)
  refine ⟨fun α => .pair (.symbol n) (t α), .pair (.symbol n) (.symbol n),
    fun α => ⟨by simp [Term.vars, (ht α).1], by simp⟩, fun a ha a' ha' h => ?_,
    by simp [Term.vars], by simp, fun α h => ?_⟩
  · exact htinj _ (Finset.mem_image_of_mem atom ha) _ (Finset.mem_image_of_mem atom ha')
      (Term.pair.inj h).2
  · exact (ht α).2 (Term.pair.inj h).2.symm

/-! ## One interpretation is not enough -/

/-- **A formula with one leaf has no linking**, so no proof net: its leaf would be both ends of a
pair, of the sign `+` and of the sign `-`. -/
theorem not_isProofNet_leaf {atom : Sym → Atom} {s : Sym → Sign} (a : Sym)
    (L : Finset (Sym × Sym)) : ¬ IsProofNet atom s (.leaf a) L := by
  rintro ⟨-, hL, -⟩
  obtain ⟨p, ⟨hp, -⟩, -⟩ := hL.existsUnique a (Finset.mem_singleton_self a)
  have h₁ : p.1 = a := Finset.mem_singleton.1 (hL.fst_mem p hp)
  have h₂ : p.2 = a := Finset.mem_singleton.1 (hL.snd_mem p hp)
  have h := hL.sign_fst p hp
  rw [h₁, ← h₂, hL.sign_snd p hp] at h
  cases h

/-- **An interpretation characterises the proofs of a formula** (Paper III (Logic), the paragraph
"One interpretation", being placed in Section 5.6): the points of `F` in `I` are exactly the
series of the proof nets of `F`, and so there are none if `F` has no proof net. -/
def CharacterisesProofs (q : Series Sym → Prop) (o : Sym) (atom : Sym → Atom) (s : Sym → Sign)
    (I : Interpretation Atom Sym) (F : Formula Sym) : Prop :=
  F.points q s (leafGenerators q o atom s I) =
    {u | ∃ L : Finset (Sym × Sym), IsProofNet atom s F L ∧ u = linkingSeries L}

/-- **In an interpretation by tight types, `α` or `α*` has a point** (the corollary "Two
interpretations", label `proofs:cor:rec-count`, its last sentence, being placed in Paper III
(Logic) Section 5.6), at every focus. Let `a` and `b` be leaves of one atom, of the signs `+`
and `-`. If the type of the atom has a generator `g`, then `g`, relabelled from `o` to `a`, is a
point of the leaf `a`; if it has none, every series on the interface `o` is a test of the type,
so the zero series is a point of the leaf `b`. -/
theorem points_leaf_nonempty {q : Series Sym → Prop} {o : Sym} {atom : Sym → Atom}
    {s : Sym → Sign} {I : Interpretation Atom Sym} (hI : I ∈ tightInterpretations o) {a b : Sym}
    (ha : s a = .pos) (hb : s b = .neg) (hab : atom a = atom b) :
    ((Formula.leaf a).points q s (leafGenerators q o atom s I)).Nonempty ∨
      ((Formula.leaf b).points q s (leafGenerators q o atom s I)).Nonempty := by
  rcases (I (atom a)).eq_empty_or_nonempty with hG | ⟨g, hg⟩
  · refine .inr ⟨Series.relabel (Equiv.swap o b) 0, ?_⟩
    rw [points_leaf_neg hI hb, ← hab, hG]
    exact Set.mem_image_of_mem _ ⟨Series.liesOn_zero _, fun _ h => absurd h (Set.notMem_empty _)⟩
  · refine .inl ⟨Series.relabel (Equiv.swap o a) g, ?_⟩
    rw [points_leaf_pos hI ha]
    exact Set.mem_image_of_mem _ (subset_closureOn (hI (atom a)) hg)

/-- **No single interpretation by tight types characterises the proofs of `α` and of `α*`**
(the corollary "Two interpretations", its last sentence), at every focus, so at `F_rec`: neither
formula has a proof net, and one of them has a point. -/
theorem not_characterisesProofs_leaf_and_leaf {q : Series Sym → Prop} {o : Sym}
    {atom : Sym → Atom} {s : Sym → Sign} {I : Interpretation Atom Sym}
    (hI : I ∈ tightInterpretations o) {a b : Sym} (ha : s a = .pos) (hb : s b = .neg)
    (hab : atom a = atom b) :
    ¬ (CharacterisesProofs q o atom s I (.leaf a) ∧
      CharacterisesProofs q o atom s I (.leaf b)) := by
  rintro ⟨hca, hcb⟩
  rcases points_leaf_nonempty hI ha hb hab with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [hca] at hu
    obtain ⟨L, hL, -⟩ := hu
    exact not_isProofNet_leaf a L hL
  · rw [hcb] at hu
    obtain ⟨L, hL, -⟩ := hu
    exact not_isProofNet_leaf b L hL

/-- **No single interpretation by tight types characterises the proofs of every formula** (the
corollary "Two interpretations", its last sentence), at every focus, when the atom of a leaf `a`
of the sign `+` has a leaf `b` of the sign `-`. With the corollary's first sentence
(`mem_points_twoInterpretations_iff`, for a formula with distinct leaves), two interpretations
together characterise the proofs of a formula at `F_rec`, while no single one characterises those of
every formula. -/
theorem not_forall_characterisesProofs {q : Series Sym → Prop} {o : Sym} {atom : Sym → Atom}
    {s : Sym → Sign} {I : Interpretation Atom Sym} (hI : I ∈ tightInterpretations o) {a b : Sym}
    (ha : s a = .pos) (hb : s b = .neg) (hab : atom a = atom b) :
    ¬ ∀ F : Formula Sym, CharacterisesProofs q o atom s I F :=
  fun h => not_characterisesProofs_leaf_and_leaf hI ha hb hab ⟨h _, h _⟩

end Contraction.AtOne
