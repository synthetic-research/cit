import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.ParInversion
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Sequentialization
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.UniformNets

/-!
# Proof nets and uniform points

The consequences of sequentialization (`IsProofNet.proofLinking` in `Sequentialization`) for the
semantics of Paper III (Logic) at main 5b57eef5. With the soundness half in `UniformNets`
(`isProofNet_of_proofLinking`), the proof nets of a formula with distinct leaves are the linkings of
its proofs without mix, and the results of `ProofNets` and `UniformNets` on the linkings of proofs
hold for all proof nets.

* **Danos and Regnier's theorem without mix** (`isProofNet_iff_proofLinking`,
  `proofLinking_and_not_isProofNet`), which the paper cites in Section 5, the paragraph
  "Formulas and proofs", for a formula with distinct leaves: its proof nets are the linkings of
  its proofs without mix. The leaves must be
  distinct: two copies of one axiom, joined by a tensor and then by two pars, give a proof of
  `((j ⊗ j) ⅋ i) ⅋ i` whose linking `{(i, j)}` is not a proof net.
* **Proof nets are uniform** (`IsProofNet.linkingSeries_mem_uniformPoints`): Lemma 5.3 (LOG-048) for
  proof nets, at every focus and for every class of interpretations by tight types; `ProofNets`
  proves it for the linkings of proofs. The lemma's clause for mix nets needs Fleury and Retoré's
  theorem, which is not formalised.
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
  that meet these hypotheses exist for every formula. The corollary's last sentence, that no single
  interpretation by tight types does this for every formula, is not formalised.

Core declarations used: `Sign` (from `Interactions.Sign`); `Term` (from `Terms.Term`); `Term.vars`
(from `Interactions.Renaming`). Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves` (from `Switchings`); `IsProofNet`, `ProofLinking`,
`ProofLinking.axiomRule`, `ProofLinking.tensor`, `ProofLinking.par`, `Sequent.DistinctLeaves`,
`Sequent.DistinctLeaves.perm` (from `Linkings`); `Sequent.par`, `Sequent.distinctLeaves_par`,
`ProofLinking.sequentPar_iff`, `ProofLinking.exchange_iff` (from `ParInversion`);
`linkingSeries`, `linkingSeries_mem_uniformPoints` (from `ProofNets`); `IsProofNet.proofLinking`
(from `Sequentialization`); `isProofNet_of_proofLinking`, `isProofNet_tight`,
`isProofNet_twoInterpretations` (from `UniformNets`); `Interpretation`, `leafGenerators`,
`tightInterpretations`, `uniformPoints` (from `Interpretations`); `Formula.points`
(from `BlockTests`); `RecAccepts` (from `AtomTests`); `shapeInterpretation`,
`shapeInterpretation_mem` (from `UniformRecords`); `spareInterpretation`, `spareInterpretation_mem`
(from `SpareClauses`); `markShape` (from `LeafFacts`); `exists_marks_injOn` (from `Wires`); `Series`
(from `AtOne.Series`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax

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

/-! ## Proof nets are uniform points -/

/-- **Proof nets are uniform** (Paper III (Logic) at main 5b57eef5, Lemma 5.3 (LOG-048)), for
proof nets, tight types and every focus: the series of a proof net of `F` is a uniform point of
`F` for every class of interpretations by tight types. `linkingSeries_mem_uniformPoints` proves
it for the linking of a proof; sequentialization gives the proof. -/
theorem IsProofNet.linkingSeries_mem_uniformPoints {q : Series Sym → Prop} {o : Sym}
    {atom : Sym → Atom} {s : Sym → Sign} {C : Set (Interpretation Atom Sym)}
    (hC : C ⊆ tightInterpretations o) {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsProofNet atom s F L) : linkingSeries L ∈ uniformPoints q o atom s C F :=
  Contraction.AtOne.linkingSeries_mem_uniformPoints (mix := false) (fun h => nomatch h) hC h.1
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
theorem IsProofNet.mem_points_twoInterpretations {m n o : Sym} {atom : Sym → Atom}
    {s : Sym → Sign} {F : Formula Sym} {L : Finset (Sym × Sym)} (h : IsProofNet atom s F L)
    (y : ℕ) (d : Atom → Term Sym) (b : Term Sym) :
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

end Contraction.AtOne
