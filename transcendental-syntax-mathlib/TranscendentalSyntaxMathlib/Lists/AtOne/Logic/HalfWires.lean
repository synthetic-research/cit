import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.SpareClauses
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Wires

/-!
# No half wire: step (g), first part

Step (g) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6 (label `proofs:thm:rec-tight`), begins: "Suppose that `u` has a half wire
`E = [a_j^-(y)] P`, at a leaf `α*` of `α_m`, and let `θ` and `θ'` be the sums of the recorded
block tests with `aux^j = 0` and with the spare clause `[a_j^+(b)]` as `aux^j`, the other leaf
parts being the same; so `θ' = θ + [a_j^+(b)]`. [...] `F_rec` accepts both (Lemma rec-blocks
(1)), which exactness forbids. So, by (f), each set `J` of the partition is a pair, of a leaf
`α` and a leaf `α*` of one atom, and every clause of `u` with literals is the wire
`w_J := [a_i^+(z), a_j^-(z)]` of its pair `J = {i, j}`, times record-free plain terms, with
`ω_J = 1`." This module proves this first part of step (g), with the facts of the module
`SpareClauses`. The rest of step (g), `n_J ∈ {1, 2}`, `lf(u) = 0` and `u = Σ_J w_J`, is in the
module `WireSums`.

* **No half wire** (`not_isHalfWire_spare`): at a point `u` of `F` in `A_#^d` with the spare
  clause, a half wire `E` at a leaf `j` gives two tests, `θ` without the spare clause and `θ'`
  with the spare clause at `j` (`spareBlockTests_mem_tests`, with the counts `0` and the shifts
  `∅`, at the leftmost switching), with `θ' = θ + [a_j^+(b)]` (`blockTests_spareAux_singleton`);
  then `(u + θ')_F = (u + θ)_F + c` with `c ≠ 0` (`exists_execution_add_spare`), and `F_rec`
  accepts both, against exactness (`RecAccepts.eq_zero_of_add`).
* **Uniform points** (`not_isHalfWire_uniform`, `not_isHalfWire_tight`, `isWire_uniform`,
  `isWire_tight`): with step (f) (`wires_uniform`, `wires_tight`), every clause of a uniform point
  with literals is a wire of one atom, times record-free plain terms, and the clauses with its set
  of leaves weigh `ω_J = 1`. For the tight interpretations the marks are `(n, n)` and the spare
  argument is `(n, (n, n))` (numerals over `n`), as the spare clause needs no marks that tell the
  atoms apart.

The uniform version asks for the free interpretation for steps (b) to (d), a count point
(`CountPoint`) for steps (e) and (f), as in `wires_uniform`, and `A_#^d` with the spare clause
for step (g). The points of `A_#^d` are count points (`countPoint_of_points`), and so are those of
`A_#^d` with the spare clause (`countPoint_spare`), whose leaf parts without spare clauses are
those of `A_#^d` (`leafPart_spare`, `spareAux_empty`), although neither set of points contains the
other (by hand): at a leaf with the sign `-`, `[a^-(y)]` is a point of `A_#^d`, as it passes every
`q_k^d M + rec(M)`, but it meets `q_1^d + [a^+(b)]` in `2 δ_∅`; at a leaf with the sign `+`,
`q_1^d + [a^+(b)]` is a point of `A_#^d` with the spare clause but fails the test `[a^-(y)]` of
`A_#^d`. So two interpretations suffice, `A_y` and `A_#^{d_m}` with the spare clause, as in the
corollary "Two interpretations" (label `proofs:cor:rec-count`; `isProofNet_twoInterpretations`,
module `UniformNets`). The tight interpretations contain all three.

Core declarations used: `Literal`, `Item.literal` (from `Interactions.Literals`); `Sign` (from
`Interactions.Sign`); `Term` (from `Terms.Term`); `Term.vars` (from `Interactions.Renaming`).
Package declarations used: `spareInterpretation`, `spareInterpretation_mem`, `spareLeafGenerators`,
`points_spareInterpretation`, `spareAux_empty`, `spareBlockTests_mem_tests`,
`blockTests_spareAux_singleton`, `exists_execution_add_spare`, `RecAccepts.eq_zero_of_add` (from
`SpareClauses`); `IsWire`, `IsHalfWire`, `numeral`, `vars_numeral`, `numeral_injective`,
`wires_uniform`, `wires_tight` (from `Wires`); `partWeight` (from `Choices`);
`Configuration.leafSet` (from `LeafPartition`); `Configuration.head_mem_heads`
(from `LeafLinks`); `countKind`, `CountPoint` (from `NegativeLeaves`); `shapeInterpretation`
(from `UniformRecords`); `recordShifts`, `kindMain`, `kindAux` (from `RecordedBlockTests`);
`markShape` (from `LeafFacts`); `Interpretation`, `uniformPoints`, `tightInterpretations` (from
`Interpretations`); `blockTests`, `Formula.points`, `Formula.liesOn_of_mem_points`,
`Formula.points_eq_polarOn` (from `BlockTests`); `Formula`, `Formula.leaves`, `Switching.leftmost`,
`Formula.DistinctLeaves`, `Switching.blocks` (from `Switchings`); `RecAccepts` (from `AtomTests`);
`Configuration.RecordFree`, `Configuration.recordFree_one` (from `Records`);
`Configuration.free_one` (from `ConfigurationAlgebra.Algebra`); `AtOne.Term.Within` (from
`Prog/Symbols`); `Series`, `Configuration.out` (from `AtOne.Series`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open scoped ENNReal

universe u v

variable {Sym : Type u} [DecidableEq Sym]

/-! ## Step (g), first part: no half wire -/

section NoHalfWire

variable {m n : Sym} {F : Formula Sym} {Atom : Type v} {o : Sym}

/-- **No half wire at a point of `A_#^d` with the spare clause**: step (g) of the proof of the
theorem "Tight types at F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6, first
part. If a point `u` of `F` had a half wire `E = [j^-(y)] P`, the recorded block tests `θ`
without the spare clause and `θ'` with the spare clause `[j^+(b)]` as `aux^j` would both be tests
(`spareBlockTests_mem_tests`), with `θ' = θ + [j^+(b)]` (`blockTests_spareAux_singleton`); the
execution of `u + θ'` is that of `u + θ` plus a series `c ≠ 0`, from the class of `E` and the
spare clause linked at `j` (`exists_execution_add_spare`), and `F_rec` accepts both, which
exactness forbids (`RecAccepts.eq_zero_of_add`). -/
theorem not_isHalfWire_spare (hn : n ≠ m) (s : Sym → Sign) {d : Atom → Term Sym}
    (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) {b : Term Sym}
    (hb : b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α) (atom : Sym → Atom)
    (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s
      (spareLeafGenerators m s (fun a => Set.range (markShape (d (atom a)) (.symbol n))) b))
    {E : Configuration Sym} (hE : u E ≠ 0) : ¬ IsHalfWire s E := by
  rintro ⟨j, y, hsj, hcount, hlit⟩
  have hjF : j ∈ F.leaves := by
    have hx : Item.literal (⟨.neg, j, .var y⟩ : Literal Sym) ∈ Configuration.out E :=
      (hlit _).2 rfl
    exact (Formula.liesOn_of_mem_points hu E hE (Configuration.head_mem_heads hx)).1
  have hM : ∀ c ∈ (Switching.leftmost F).blocks,
      ((fun _ => (1 : Configuration Sym)) c).Free Set.univ ∧
        ((fun _ => (1 : Configuration Sym)) c).RecordFree m :=
    fun _ _ => ⟨Configuration.free_one _, Configuration.recordFree_one m⟩
  have hθ := spareBlockTests_mem_tests hn s hd hb atom (fun _ => 0) (S := ∅)
    (fun a h => absurd h (Finset.notMem_empty a)) (Switching.leftmost F) hF hM
  have hθ' := spareBlockTests_mem_tests hn s hd hb atom (fun _ => 0) (S := {j})
    (fun a h => by rw [Finset.mem_singleton.1 h]; exact hsj) (Switching.leftmost F) hF hM
  rw [spareAux_empty] at hθ
  rw [blockTests_spareAux_singleton _ hF hjF] at hθ'
  rw [Formula.points_eq_polarOn] at hu
  have h1 := hu.2 _ hθ
  have h2 := hu.2 _ hθ'
  have hσE : (blockTests (recordShifts m) (kindMain s (countKind s d atom n fun _ => 0))
      (kindAux s (countKind s d atom n fun _ => 0)) (fun _ => 1) (Switching.leftmost F).blocks +
        u) E ≠ 0 := by
    rw [Pi.add_apply]
    exact fun h => hE (add_eq_zero.1 h).2
  obtain ⟨c, hc, hexec⟩ := exists_execution_add_spare hσE hjF hcount hlit b
  rw [add_right_comm, hsj, hexec] at h2
  exact hc (RecAccepts.eq_zero_of_add h1 h2)

/-- **No half wire at a uniform point** (step (g) of the proof of the theorem "Tight types at
F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6, first part), for a class of
interpretations that contains `A_#^d` with the spare clause. -/
theorem not_isHalfWire_uniform {Cl : Set (Interpretation Atom Sym)} {atom : Sym → Atom}
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) {b : Term Sym}
    (hb : b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α)
    (hspare : spareInterpretation m o (fun α => Set.range (markShape (d α) (.symbol n))) b ∈ Cl)
    (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s Cl F) :
    ∀ E, u E ≠ 0 → ¬ IsHalfWire s E := by
  intro E hE
  have h := hu.2 _ hspare
  rw [points_spareInterpretation] at h
  exact not_isHalfWire_spare hn s hd hb atom hF h hE

/-- **No half wire at a uniform point for the tight interpretations**, with the marks `(n, n)`
and the spare argument `(n, (n, n))`. -/
theorem not_isHalfWire_tight {atom : Sym → Atom} (hn : n ≠ m) (s : Sym → Sign)
    (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F) :
    ∀ E, u E ≠ 0 → ¬ IsHalfWire s E :=
  not_isHalfWire_uniform (d := fun _ => numeral n 1) (b := numeral n 2)
    (fun _ => ⟨vars_numeral n 1, fun h => by cases h⟩)
    ⟨vars_numeral n 2, (fun h => by cases h),
      fun _ h => absurd (numeral_injective n h) (by decide)⟩
    (spareInterpretation_mem m o _ _) hn s hF hu

/-- **Step (g), first part, for uniform points** (the theorem "Tight types at F_rec" (LOG-154),
being placed in Paper III (Logic) Section 5.6): for a uniform point `u` of `F` for a class of
interpretations that contains the free interpretation and `A_#^d` with the spare clause, when
`u` is a count point, as it is when the class contains `A_#^d` with or without the spare clause
(`countPoint_of_points`, `countPoint_spare`), with marks `d` that tell the atoms of the
leaves apart, every clause of `u` with literals is a wire of one atom, times record-free plain
terms, and the clauses with its set of leaves weigh `ω_J = 1`. -/
theorem isWire_uniform {Cl : Set (Interpretation Atom Sym)} {atom : Sym → Atom} (y : ℕ)
    (hfree : shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}) ∈ Cl)
    {d : Atom → Term Sym} (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n)
    (hdinj : ∀ a ∈ F.leaves, ∀ b ∈ F.leaves, d (atom a) = d (atom b) → atom a = atom b)
    {b : Term Sym} (hb : b.vars = [] ∧ b ≠ .symbol n ∧ ∀ α, b ≠ d α)
    (hspare : spareInterpretation m o (fun α => Set.range (markShape (d α) (.symbol n))) b ∈ Cl)
    (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s Cl F) (hcount : CountPoint m n s d atom F u) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty →
      IsWire s atom E ∧
        (∀ t, Item.term t ∈ Configuration.out E → AtOne.Term.Within (· ≠ m) t) ∧
        partWeight u E.leafSet = 1 := fun E hE hne =>
  have h := wires_uniform y hfree hd hdinj hn s hF hu hcount E hE hne
  ⟨h.1.resolve_right (not_isHalfWire_uniform hd hb hspare hn s hF hu E hE), h.2⟩

/-- **Step (g), first part, for the tight interpretations** (the theorem "Tight types at F_rec"
(LOG-154), being placed in Paper III (Logic) Section 5.6): every clause of a uniform point `u`
with literals is a wire of one atom, times record-free plain terms, and the clauses with its set
of leaves weigh `ω_J = 1`. -/
theorem isWire_tight {atom : Sym → Atom} (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {u : Series Sym} (hu : u ∈ uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty →
      IsWire s atom E ∧
        (∀ t, Item.term t ∈ Configuration.out E → AtOne.Term.Within (· ≠ m) t) ∧
        partWeight u E.leafSet = 1 := fun E hE hne =>
  have h := wires_tight hn s hF hu E hE hne
  ⟨h.1.resolve_right (not_isHalfWire_tight hn s hF hu E hE), h.2⟩

end NoHalfWire

end Contraction.AtOne
