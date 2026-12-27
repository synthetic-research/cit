import TranscendentalSyntax.Execution.Caps
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.LeafArguments

/-!
# One leaf with the sign `-` in each set of leaves: step (e)

Step (e) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6: "Each set `J` of the partition has exactly one leaf `α*`. From now on each
atom `α_m` stands for `A_#^{d_m}`, with the leaf parts of Section proofs:sec:rec: at a leaf `α` of
`α_m`, `μ^i = [a_i^-(d_m)]` and `aux^i = [a_i^-(c_0)]`; at a leaf `α*` of `α_m`, a shape
`q_n^{d_m}`, and `aux^j = zs` unless we say otherwise; and the shifts are `∅`. If the leaves of a
clause `E` of `u` with literals are all leaves `α`, an instance of `E` with an instance of `aux^i`
at each of its literals is complete, connected and solvable, as the arguments of `E` are
variables, by (d): an accepted interaction without a main clause, whose residual, the plain terms
of `E` with `c_0` put for its variables, is record-free, by (c). This contradicts (a). Suppose
that `J` has two leaves `α*`, `j` and `j'`, and put a shape with two literals at `j` and one with
one literal at `j'`. An accepted interaction with a main clause exists, by (a), and it has one
instance of each main clause. The two literals of the shape at `j` are linked to two instances of
clauses of `u` with the set of leaves `J`, as these clauses have one literal at `j`; these
instances have two literals at `j'`, which can be linked only to the one literal of the shape at
`j'`. This contradiction proves (e)."

One phrase of the quoted proof is corrected here: in the residual, only the variables of the
literals of `E` receive `c_0`; a variable that occurs only in plain terms stays a variable. For a
literal with the sign `+` and argument `x` and a plain term `(x, y)`, with `y` nowhere else, the
cap gives `(nil, y)` up to renaming. The residual is record-free all the same, by principality of
the unifier (`exists_negativeLeaf_countPoint`), without making every variable ground.

The leaves `α` are those with the sign `+` (`s a = .pos`) and the leaves `α*` those with the sign
`-`. As in `LeafArguments`, `c_0 = nil` is the symbol `n` of the shifts `[nil]` (`n ≠ m`).

* **Literals and leaf parts**: a list with two literals at a symbol has them at two positions
  (`exists_two_of_two_le_countAt`); the list of one literal without variables is that literal
  (`Configuration.out_mk_ground`); a leaf part has its literals at its leaf with the opposite
  sign, so the main clause of a block has them at the leaves of the block, and the shape
  `q_{k+1}` has `k + 1` (`heads_kindMain_subset`, `heads_mainBlock`, `literalCount_mainBlock`,
  `mem_of_literalCount_mainBlock_pos`, `literalCount_kindMain_polarCount`).
* **The leaf parts of `A_#^d`** (`countKind`, `countKind_facts`, `points_countKind`): at a leaf
  with the sign `+`, the leaf part `[a^-(d)]` and the auxiliary clause `[a^-(n)]` (the kind
  `count`); at a leaf with the sign `-`, the shape `q_{k+1}^d = [a^+(d), a^+(n), …]` (the kind
  `polarCount`), with `k` chosen at each leaf. The marks `d α` are terms without variables
  with `d α ≠ n`.
* **Count points** (`CountPoint`, `countPoint_of_points`): steps (e) and (f), and the second
  part of step (g), use a point of `A_#^d` only to pass the recorded block tests of these leaf
  parts, for all counts and at every switching (`PassesBlockTests`); a series that does is a
  count point. The points of `A_#^d` are count points, and so are the points of `A_#^d` with the
  spare clause (`countPoint_spare`, module `SpareClauses`), as the corollary "Two
  interpretations" (label `proofs:cor:rec-count`) needs.
* **The clauses of `u` with the auxiliary clauses** (`pointAndAux_ne_zero`,
  `pointAndAux_ne_zero_of_point`, `pointAndAux_ne_zero_of_aux`): a clause with a weight is a
  clause of `u` or an auxiliary clause, and both have weights; a literal at a leaf with the sign
  `-` of a clause of the series is a literal of a clause of `u`, with the sign `-`
  (`pointClause_of_neg`).
* **Every clause with literals has a leaf with the sign `-`** (`exists_negativeLeaf_countPoint`):
  otherwise the clause, capped at each literal by its auxiliary clause (`Interaction.capped`, a
  core construction), is an accepted interaction without a main clause whose residual is
  record-free, against step (a).
* **At most one** (`negativeLeaf_unique_countPoint`): with `q_2` at `j` and `q_1` at the other
  leaves with the sign `-`, the two literals of the main clause at `j` are linked to literals of
  two different instances of clauses of `u` with the leaves of `E`; their literals at `j'` are
  both linked to the one literal of the main clauses at `j'` (`Linked.eq_of_linked`).
* **Step (e) for uniform points** (`negativeLeaf_uniform`, `negativeLeaf_tight`): steps (b), (c)
  and (d) from the free interpretation, then both parts for a count point; with the tight
  interpretations, the marks `d α = (n, n)`.

Package declarations used: `countAt_signedShape`, `literalCount_kindMain_of_ne`,
`leafArguments_freePoint` (from `LeafArguments`); `choices_freePoint`,
`Switching.nonempty_blocks` (from `UniformChoices`);
`leafPartition_freePoint`, `countProgramme_clause_inl`, `Configuration.leafSet` (from
`LeafPartition`); `exists_getElem?_of_countAt_pos`, `countAt_pos_of_getElem?`,
`eq_of_countAt_le_one`, `Configuration.head_mem_heads`, `exists_index_of_labelCount_pos`,
`eq_of_labelCount_le_one`, `countProgramme_clause`, `indexConfiguration`,
`indexConfiguration_of_none`, `indexConfiguration_of_some`, `literal_of_label_some`,
`Switching.exists_mem_blocks` (from `LeafLinks`); `countAt`, `literalAt`, `literalAt_eq_true`,
`Configuration.literalCount_mk`, `Configuration.literalCount_eq_countAt_out`,
`Configuration.literalCount_prod` (from `AtOne.Series`); `PassesBlockTests`,
`recAccepts_blockTests`,
`exists_accepted_of_recAccepts`,
`points_shapeInterpretation`, `shapeInterpretation`, `shapeInterpretation_mem`, `pointAndAux`,
`mainClause`, `LeafKind.shapes`, `LeafKind.IsGenerated` (from `UniformRecords`); `kindMain`,
`kindAux`, `kindGenerators`, `LeafKind`, `LeafKind.Valid` (from `RecordedBlockTests`);
`recordsCount`, `countLabel`, `countProgramme`, `CountIndex` (from `RecordsCount`); `labelCount`,
`Series.single_apply_self`, `Series.single_apply_of_ne` (from `LabelledClasses`); `markShape`
(from `LeafFacts`); `signedShape` (from `ShapeTests`); `Switching.leftmost`, `Switching.wellFormed`,
`Switching.WellFormed` (from `Switchings`); `Configuration.heads_prod_subset`, `signedOn`,
`flipSigns` (from `InterfacePolars`); `leafGenerators`, `uniformPoints`, `tightInterpretations`
(from `Interpretations`); `RecAccepts` (from `AtomTests`); `Formula.points` (from `BlockTests`);
`within_of_principal`, `AtOne.Term.Within`, `AtOne.Term.Within.subst` (from `Prog.Symbols`);
`Configuration.recordFree_mk` (from `Records`); `mem_heads_mk_literal` (from `Identity`);
`Configuration.heads_mk`, `Configuration.out`, `Configuration.mk_out`, `Configuration.mk_eq_mk`,
`Series.LiesOn`, `Series.single`. Core declarations used: `Interaction.capped`,
`Interaction.capped_accepted`, `Interaction.mem_capped_instances`,
`Interaction.mem_equations_capped`, `Interaction.mem_resolvent_capped`,
`Interaction.exists_linked_literal` (from `Caps`); `Interaction.Linked.eq_of_linked`,
`Interaction.Linked.symm`, `Interaction.unifier_principal`, `Interaction.solvable_iff_unifier`,
`Interaction.literal_eq_some`, `Interaction.item_eq_some`, `Clause.FreshLiterals`, `Sign.flip_ne`,
`Sign.flip_flip`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u} [DecidableEq Sym]

/-- **Two literals at one symbol**: a list with at least two literals at `a` has literals at `a`
at two different positions. -/
theorem exists_two_of_two_le_countAt {a : Sym} :
    ∀ {L : Clause Sym}, 2 ≤ countAt a L → ∃ (p₁ p₂ : ℕ) (x₁ x₂ : Literal Sym), p₁ ≠ p₂ ∧
      L[p₁]? = some (.literal x₁) ∧ x₁.symbol = a ∧ L[p₂]? = some (.literal x₂) ∧ x₂.symbol = a
  | [], h => by simp [countAt] at h
  | y :: L, h => by
    by_cases hy : literalAt a y = true
    · have hL : 0 < countAt a L := by
        unfold countAt at h ⊢
        rw [List.countP_cons, ite_eq_left hy] at h
        omega
      obtain ⟨q, x, hq, hx⟩ := exists_getElem?_of_countAt_pos hL
      obtain ⟨z, rfl, hz⟩ := literalAt_eq_true.1 hy
      exact ⟨0, q + 1, z, x, by omega, rfl, hz, hq, hx⟩
    · have hL : 2 ≤ countAt a L := by
        unfold countAt at h ⊢
        rw [List.countP_cons, ite_eq_right hy] at h
        omega
      obtain ⟨p₁, p₂, x₁, x₂, hne, h₁, hx₁, h₂, hx₂⟩ := exists_two_of_two_le_countAt hL
      exact ⟨p₁ + 1, p₂ + 1, x₁, x₂, by omega, h₁, hx₁, h₂, hx₂⟩

namespace Configuration

omit [DecidableEq Sym] in
/-- **The list of one literal without variables** is that literal. -/
theorem out_mk_ground {x : Literal Sym} (hx : ∀ θ : ℕ → Term Sym, x.arg.subst θ = x.arg) :
    out (mk [Item.literal x]) = [Item.literal x] := by
  obtain ⟨σ, hσ⟩ := (mk_eq_mk.1 (mk_out (mk [Item.literal x]))).symm
  have hx' : (Item.literal x).rename σ = Item.literal x := by
    show Item.literal { x with arg := x.arg.subst _ } = Item.literal x
    rw [hx]
  rw [List.map_cons, List.map_nil, hx'] at hσ
  exact (List.singleton_perm.1 hσ).symm

end Configuration

namespace AtOne

/-! ## The clauses of a point with the auxiliary clauses -/

section Auxiliary

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym} {u : Series Sym}

omit [DecidableEq Sym] in
/-- **A clause of the point and the auxiliary clauses** is a clause of `u` or the auxiliary clause
`[a^{(s a).flip}(t₁)]` of a generated leaf of a counting atom. -/
theorem pointAndAux_ne_zero {B : Finset (Finset Sym)} {E : Configuration Sym}
    (h : pointAndAux u (kindAux s κ) B E ≠ 0) :
    u E ≠ 0 ∨ ∃ (a : Sym) (t₀ t₁ : Term Sym), κ a = .count t₀ t₁ ∧
      E = Configuration.mk [.literal ⟨(s a).flip, a, t₁⟩] := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hu, haux⟩ := hcon
  apply h
  unfold pointAndAux
  rw [Pi.add_apply, hu, zero_add, Finset.sum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  unfold kindAux
  cases hκ : κ a with
  | count t₀ t₁ => exact Series.single_apply_of_ne _ (haux a t₀ t₁ hκ)
  | single t t' => rfl
  | polarSingle t => rfl
  | polarCount c₀ c₁ k => rfl

omit [DecidableEq Sym] in
theorem pointAndAux_ne_zero_of_point {aux : Sym → Series Sym} {B : Finset (Finset Sym)}
    {E : Configuration Sym} (hE : u E ≠ 0) : pointAndAux u aux B E ≠ 0 := by
  unfold pointAndAux
  rw [Pi.add_apply]
  exact fun h => hE (add_eq_zero.1 h).1

omit [DecidableEq Sym] in
theorem pointAndAux_ne_zero_of_aux {aux : Sym → Series Sym} {B : Finset (Finset Sym)}
    {b : Finset Sym} (hb : b ∈ B) {a : Sym} (ha : a ∈ b) {E : Configuration Sym}
    (hE : aux a E ≠ 0) : pointAndAux u aux B E ≠ 0 := by
  unfold pointAndAux
  rw [Pi.add_apply, Finset.sum_apply]
  intro h
  have h₂ := (add_eq_zero.1 h).2
  rw [Finset.sum_eq_zero_iff] at h₂
  have h₃ := h₂ b hb
  rw [Finset.sum_apply, Finset.sum_eq_zero_iff] at h₃
  exact hE (h₃ a ha)

end Auxiliary

/-! ## The leaf parts of `A_#^d` -/

/-- **The leaf parts of `A_#^d`** at the record focus, for the marks `d`, terms without
variables, and the counts `k`: at a leaf with the sign `+`, the leaf part `[a^-(d)]` with the
auxiliary clause `[a^-(n)]`; at a leaf with the sign `-`, the shape
`q_{k a + 1}^d = [a^+(d), a^+(n), …]`, with `k a` literals `a^+(n)`. -/
def countKind {Atom : Type v} (s : Sym → Sign) (d : Atom → Term Sym) (atom : Sym → Atom)
    (n : Sym) (k : Sym → ℕ) (a : Sym) : LeafKind Sym :=
  if s a = .pos then .count (d (atom a)) (.symbol n)
  else .polarCount (d (atom a)) (.symbol n) (k a)

section CountKind

variable {Atom : Type v} {s : Sym → Sign} {d : Atom → Term Sym} {atom : Sym → Atom} {n : Sym}
  {k : Sym → ℕ} {a : Sym}

omit [DecidableEq Sym] in
theorem countKind_of_pos (hs : s a = .pos) :
    countKind s d atom n k a = .count (d (atom a)) (.symbol n) := by
  unfold countKind
  rw [ite_eq_left hs]

omit [DecidableEq Sym] in
theorem countKind_of_neg (hs : s a = .neg) :
    countKind s d atom n k a = .polarCount (d (atom a)) (.symbol n) (k a) := by
  unfold countKind
  rw [ite_eq_right fun h => by rw [hs] at h; cases h]

omit [DecidableEq Sym] in
/-- The kind `count` is at the leaves with the sign `+`, with the auxiliary constant `n`. -/
theorem countKind_eq_count {t₀ t₁ : Term Sym} (h : countKind s d atom n k a = .count t₀ t₁) :
    s a = .pos ∧ t₁ = .symbol n := by
  unfold countKind at h
  split_ifs at h with hs
  · cases h
    exact ⟨hs, rfl⟩

omit [DecidableEq Sym] in
theorem kindAux_countKind_of_pos (hs : s a = .pos) :
    kindAux s (countKind s d atom n k) a =
      Series.single (Configuration.mk [.literal ⟨(s a).flip, a, .symbol n⟩]) 1 := by
  unfold kindAux
  rw [countKind_of_pos hs]

/-- The leaf parts of `A_#^d` are valid when the marks are without variables and differ from
`n`, and they match the interpretation `A_#^d` with the shapes `q_{k+1}^d`. -/
theorem countKind_facts {F : Formula Sym} (s : Sym → Sign)
    (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) (k : Sym → ℕ) :
    (∀ a ∈ F.leaves, (countKind s d atom n k a).Valid) ∧
      (∀ a ∈ F.leaves, (countKind s d atom n k a).shapes =
        Set.range (markShape (d (atom a)) (.symbol n))) ∧
      ∀ a ∈ F.leaves, ((countKind s d atom n k a).IsGenerated ↔ s a = .pos) := by
  refine ⟨fun a _ => ?_, fun a _ => ?_, fun a _ => ?_⟩ <;> unfold countKind <;> split_ifs with h
  · exact ⟨(hd _).1, rfl, (hd _).2⟩
  · trivial
  · rfl
  · rfl
  · exact ⟨fun _ => h, fun _ => trivial⟩
  · exact ⟨fun h' => False.elim h', fun h' => absurd h' h⟩

/-- A point of the type of `F` in the interpretation `A_#^d` is a point for the leaf parts of
`A_#^d`, with any counts. -/
theorem points_countKind {m o : Sym} {F : Formula Sym} (s : Sym → Sign)
    (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) (k : Sym → ℕ) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n))))) :
    u ∈ F.points (RecAccepts m) s (kindGenerators m s (countKind s d atom n k)) := by
  obtain ⟨-, hshape, hgen⟩ := countKind_facts (F := F) (atom := atom) s hd k
  rw [← points_shapeInterpretation (m := m) (o := o) (atom := atom) (s := s)
    (σ := fun _ : Atom => Sign.pos)
    (𝒬 := fun α : Atom => Set.range (markShape (d α) (.symbol n)))
    (κ := countKind s d atom n k) (F := F) hshape hgen]
  exact hu

/-- **A count point** of `F`: a series that passes the recorded block tests of the leaf parts of
`A_#^d` (`countKind`) for all counts `k` (`PassesBlockTests`), at every switching and for all
the shifts `∅` and `[nil]` at the blocks. Steps (e) and (f), and the second part of step (g),
use only this of a point of `A_#^d`. The points of `A_#^d` are count points
(`countPoint_of_points`), and so are the points of `A_#^d` with the spare clause
(`countPoint_spare`, module `SpareClauses`), which need not be points of `A_#^d`. -/
def CountPoint (m n : Sym) (s : Sym → Sign) (d : Atom → Term Sym) (atom : Sym → Atom)
    (F : Formula Sym) (u : Series Sym) : Prop :=
  ∀ k : Sym → ℕ, PassesBlockTests m n s (countKind s d atom n k) F u

/-- **The points of `A_#^d` are count points**: part (1) of the lemma "Recorded block tests"
(LOG-153), being placed in Paper III (Logic) Section 5.6, for the leaf parts of `A_#^d`, with any
counts (`recAccepts_blockTests`, `points_countKind`). -/
theorem countPoint_of_points {m o : Sym} {F : Formula Sym} (hn : n ≠ m) (s : Sym → Sign)
    (hF : F.DistinctLeaves) (hd : ∀ α, (d α).vars = [] ∧ d α ≠ .symbol n) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos)
        fun α => Set.range (markShape (d α) (.symbol n))))) :
    CountPoint m n s d atom F u := fun k w =>
  recAccepts_blockTests hn s w hF (countKind_facts (F := F) (atom := atom) s hd k).1
    (points_countKind s hd k hu)

end CountKind

/-! ## The leaf parts and the main clauses -/

section MainClauses

variable {s : Sym → Sign} {κ : Sym → LeafKind Sym}

omit [DecidableEq Sym] in
/-- **The heads of a leaf part**: its literals are at its leaf, with the opposite sign. -/
theorem heads_kindMain_subset (b : Sym) : (kindMain s κ b).heads ⊆ {((s b).flip, b)} := by
  unfold kindMain
  cases κ b with
  | single t t' =>
    intro p hp
    exact (mem_heads_mk_literal.1 hp)
  | count c₀ c₁ =>
    intro p hp
    exact (mem_heads_mk_literal.1 hp)
  | polarSingle t =>
    rintro p ⟨x, hx, hp⟩
    obtain ⟨t', -, rfl⟩ := List.mem_map.1 hx
    exact (Option.some.inj hp).symm
  | polarCount c₀ c₁ k =>
    rintro p ⟨x, hx, hp⟩
    obtain ⟨t', -, rfl⟩ := List.mem_map.1 hx
    exact (Option.some.inj hp).symm

/-- The heads of the main clauses of the blocks of a switching are on the leaves of `F`, with the
opposite signs. -/
theorem heads_mainBlock {F : Formula Sym} (w : Switching F) (hF : F.DistinctLeaves)
    (b : w.blocks) : (∏ i ∈ b.1, kindMain s κ i).heads ⊆ signedOn (flipSigns s) ↑F.leaves :=
  Configuration.heads_prod_subset _ _ fun i hi => (heads_kindMain_subset i).trans (by
    rw [Set.singleton_subset_iff]
    exact ⟨Finset.mem_coe.2 ((w.wellFormed hF).subset _ b.2 hi), rfl⟩)

/-- The main clause of a block has at a leaf of the block the literals of its leaf part. -/
theorem literalCount_mainBlock {b : Finset Sym} {a : Sym} (ha : a ∈ b) :
    (∏ i ∈ b, kindMain s κ i).literalCount a = (kindMain s κ a).literalCount a := by
  rw [Configuration.literalCount_prod]
  exact Finset.sum_eq_single a (fun i _ hi => literalCount_kindMain_of_ne hi)
    (fun h => absurd ha h)

/-- The main clause of a block has literals only at the leaves of the block. -/
theorem mem_of_literalCount_mainBlock_pos {b : Finset Sym} {a : Sym}
    (h : 0 < (∏ i ∈ b, kindMain s κ i).literalCount a) : a ∈ b := by
  by_contra ha
  have h0 : ∑ i ∈ b, (kindMain s κ i).literalCount a = 0 :=
    Finset.sum_eq_zero fun i hi => literalCount_kindMain_of_ne fun hia => ha (hia ▸ hi)
  rw [Configuration.literalCount_prod, h0] at h
  exact lt_irrefl 0 h

/-- The shape `q_{k+1}` has `k + 1` literals at its leaf. -/
theorem literalCount_kindMain_polarCount {a : Sym} {t₀ t₁ : Term Sym} {k : ℕ}
    (h : κ a = .polarCount t₀ t₁ k) : (kindMain s κ a).literalCount a = k + 1 := by
  unfold kindMain
  rw [h, Configuration.literalCount_mk, countAt_signedShape]
  simp [markShape]

end MainClauses

/-! ## Step (e) -/

section RecordFocus

variable {m n : Sym} {F : Formula Sym} {Atom : Type v} {atom : Sym → Atom} {o : Sym}

/-- A literal at a leaf with the sign `-` of a clause of `u` with the auxiliary clauses of
`A_#^d` is a literal of a clause of `u`, with the sign `-`. -/
theorem pointClause_of_neg {s : Sym → Sign} {d : Atom → Term Sym} {k : Sym → ℕ} {u : Series Sym}
    (hlies : u.LiesOn (signedOn s ↑F.leaves)) {B : Finset (Finset Sym)} {E : Configuration Sym}
    (hE : pointAndAux u (kindAux s (countKind s d atom n k)) B E ≠ 0) {x : Literal Sym}
    (hx : Item.literal x ∈ Configuration.out E) (hneg : s x.symbol = .neg) :
    u E ≠ 0 ∧ x.sign = .neg := by
  rcases pointAndAux_ne_zero hE with hu | ⟨a, t₀, t₁, hκ, rfl⟩
  · exact ⟨hu, ((hlies _ hu (Configuration.head_mem_heads hx)).2).trans hneg⟩
  · exfalso
    obtain ⟨hsa, rfl⟩ := countKind_eq_count hκ
    rw [Configuration.out_mk_ground (fun _ => rfl), List.mem_singleton, Item.literal.injEq] at hx
    subst hx
    change s a = .neg at hneg
    rw [hsa] at hneg
    cases hneg

/-- **Every clause of `u` with literals has a leaf with the sign `-`** (step (e), first part):
for a count point `u` of `F` (`CountPoint`), such as a point of `F` in the interpretation
`A_#^d`, with the arguments of its clauses at the leaves with the sign `+` different variables
(step (d)) and its plain terms record-free (step (c)). -/
theorem exists_negativeLeaf_countPoint (hn : n ≠ m) (s : Sym → Sign) {d : Atom → Term Sym}
    {u : Series Sym} (hu : CountPoint m n s d atom F u)
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hplain : ∀ E, u E ≠ 0 → E.leafSet.Nonempty → ∀ t, Item.term t ∈ Configuration.out E →
      AtOne.Term.Within (· ≠ m) t)
    (hargs : ∀ E, u E ≠ 0 → ∀ (q : ℕ) (x : Literal Sym),
      (Configuration.out E)[q]? = some (.literal x) → s x.symbol = .pos → (∃ z, x.arg = .var z) ∧
        ∀ (q' : ℕ) (x' : Literal Sym), (Configuration.out E)[q']? = some (.literal x') →
          s x'.symbol = .pos → q' ≠ q → x'.arg ≠ x.arg)
    {E : Configuration Sym} (hE : u E ≠ 0) (hne : E.leafSet.Nonempty) :
    ∃ a ∈ E.leafSet, s a = .neg := by
  classical
  by_contra hall
  push Not at hall
  have hpos : ∀ a ∈ E.leafSet, s a = .pos := fun a ha => by
    cases h : s a with
    | pos => rfl
    | neg => exact absurd h (hall a ha)
  have := Switching.nonempty_blocks (Switching.leftmost F)
  obtain ⟨-, -, -, -, h2, -⟩ := recordsCount hn _ _ _ (hu (fun _ => 0) (Switching.leftmost F))
  set w := Switching.leftmost F
  set ρ := pointAndAux u (kindAux s (countKind s d atom n fun _ => 0)) w.blocks with hρ
  set τ := fun j : w.blocks => mainClause (kindMain s (countKind s d atom n fun _ => 0)) j.1
    with hτ
  set P := (countProgramme ρ τ).clause with hP
  have hρE : ρ E ≠ 0 := pointAndAux_ne_zero_of_point hE
  -- the clause `E`, and the auxiliary clause at each of its literals
  let e : CountIndex ρ τ := .inl ⟨E, hρE⟩
  let aux : Sym → Configuration Sym := fun a =>
    Configuration.mk [.literal ⟨(s a).flip, a, .symbol n⟩]
  let capOf : Sym → CountIndex ρ τ := fun a =>
    if h : ρ (aux a) ≠ 0 then .inl ⟨aux a, h⟩ else e
  let cap : ℕ → CountIndex ρ τ := fun q =>
    Option.elim ((Configuration.out E)[q]?.bind Item.literal?) e fun x => capOf x.symbol
  have hPe : P e = Configuration.out E := countProgramme_clause_inl E hρE
  have hleaf : ∀ (q : ℕ) (x : Literal Sym), (Configuration.out E)[q]? = some (.literal x) →
      x.symbol ∈ E.leafSet ∧ x.symbol ∈ (↑F.leaves : Set Sym) ∧ x.sign = s x.symbol := by
    intro q x hq
    have h := hlies _ hE (Configuration.head_mem_heads (List.mem_of_getElem? hq))
    refine ⟨?_, h.1, h.2⟩
    show 0 < E.literalCount x.symbol
    rw [Configuration.literalCount_eq_countAt_out]
    exact countAt_pos_of_getElem? hq rfl
  have hcapEq : ∀ (q : ℕ) (x : Literal Sym), (Configuration.out E)[q]? = some (.literal x) →
      P (cap q) = [.literal ⟨(s x.symbol).flip, x.symbol, .symbol n⟩] := by
    intro q x hq
    obtain ⟨hxE, hxF, -⟩ := hleaf q x hq
    have hs := hpos _ hxE
    obtain ⟨b, hb, hxb⟩ := Switching.exists_mem_blocks w (Finset.mem_coe.1 hxF)
    have hρa : ρ (aux x.symbol) ≠ 0 := pointAndAux_ne_zero_of_aux hb hxb (by
      rw [kindAux_countKind_of_pos hs, Series.single_apply_self]
      exact one_ne_zero)
    have hcapq : cap q = .inl ⟨aux x.symbol, hρa⟩ := by
      show Option.elim ((Configuration.out E)[q]?.bind Item.literal?) e
        (fun x => capOf x.symbol) = _
      rw [hq]
      show capOf x.symbol = _
      exact dite_eq_left hρa
    rw [hcapq, hP, countProgramme_clause_inl]
    exact Configuration.out_mk_ground fun _ => rfl
  have hcap : ∀ (q : ℕ) (a : Literal Sym), (P e)[q]? = some (.literal a) →
      ∃ b : Literal Sym, P (cap q) = [.literal b] ∧ a.sign ≠ b.sign ∧ a.symbol = b.symbol := by
    intro q a hq
    rw [hPe] at hq
    refine ⟨_, hcapEq q a hq, ?_, rfl⟩
    rw [(hleaf q a hq).2.2]
    exact (Sign.flip_ne _).symm
  have hfresh : (P e).FreshLiterals := by
    intro q a hq
    rw [hPe] at hq
    obtain ⟨⟨z, hz⟩, hdiff⟩ := hargs E hE q a hq (hpos _ (hleaf q a hq).1)
    refine ⟨z, hz, fun q' b hq' hqq => ?_⟩
    rw [hPe] at hq'
    obtain ⟨⟨z', hz'⟩, -⟩ := hargs E hE q' b hq' (hpos _ (hleaf q' b hq').1)
    have hba := hdiff q' b hq' (hpos _ (hleaf q' b hq').1) hqq
    rw [hz', hz] at hba
    rw [hz']
    exact fun h => hba (by rw [h])
  have hA : ∀ (q : ℕ) (a : Literal Sym), (P e)[q]? = some (.literal a) →
      a.symbol ∈ (↑F.leaves : Set Sym) := by
    intro q a hq
    rw [hPe] at hq
    exact (hleaf q a hq).2.1
  -- the capped clause is accepted, without a main clause
  have hδ := Interaction.capped_accepted (P := P) (e := e) (cap := cap)
    (A := (· ∈ (↑F.leaves : Set Sym))) .closed hfresh hcap hA
  have hinl : ∀ i ∈ (Interaction.capped P e cap).instances, ∃ E' h, i = .inl ⟨E', h⟩ := by
    intro i hi
    rcases Interaction.mem_capped_instances hi with rfl | ⟨q, -, rfl⟩
    · exact ⟨E, hρE, rfl⟩
    · show ∃ E' h, Option.elim ((Configuration.out E)[q]?.bind Item.literal?) e
        (fun x => capOf x.symbol) = _
      cases (Configuration.out E)[q]?.bind Item.literal? with
      | none => exact ⟨E, hρE, rfl⟩
      | some x =>
        show ∃ E' h, capOf x.symbol = _
        by_cases h : ρ (aux x.symbol) ≠ 0
        · exact ⟨_, h, dite_eq_left h⟩
        · exact ⟨E, hρE, dite_eq_right h⟩
  have h0 : ∀ j, labelCount (countLabel ρ τ) j (Interaction.capped P e cap) = 0 := by
    intro j
    refine List.countP_eq_zero.2 fun i hi => ?_
    obtain ⟨E', h, rfl⟩ := hinl i hi
    simp [countLabel]
  -- its residual is record-free, against step (a)
  refine h2 _ hδ h0 ((Configuration.recordFree_mk m _).2 fun x hx => ?_)
  obtain ⟨t, ht, rfl⟩ := Interaction.mem_resolvent_capped hcap hx
  rw [hPe] at ht
  have htw := hplain E hE hne t ht
  obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.1 hδ.solvable
  show AtOne.Term.Within (· ≠ m) ((t.rename (slot 0)).subst
    (((Interaction.capped P e cap).unifier P).getD Term.var))
  rw [hμ, Option.getD_some]
  refine AtOne.Term.Within.subst (AtOne.Term.Within.subst htw fun _ => trivial)
    (within_of_principal (Interaction.unifier_principal hμ) fun eq heq => ?_)
  obtain ⟨q, k, a, b, hq, hb, rfl⟩ := Interaction.mem_equations_capped hcap heq
  rw [hPe] at hq
  obtain ⟨⟨z, hz⟩, -⟩ := hargs E hE q a hq (hpos _ (hleaf q a hq).1)
  rw [hcapEq q a hq, List.cons.injEq, Item.literal.injEq] at hb
  refine ⟨?_, ?_⟩
  · show AtOne.Term.Within (· ≠ m) (a.arg.rename (slot 0))
    rw [hz]
    trivial
  · show AtOne.Term.Within (· ≠ m) (b.arg.rename (slot (k + 1)))
    rw [← hb.1]
    exact hn

/-- **A clause of `u` has at most one leaf with the sign `-`** (step (e), second part): for a
count point `u` of `F` (`CountPoint`), such as a point of `F` in the interpretation `A_#^d`, with
one literal at each leaf of a clause and sets of leaves equal or disjoint (step (b)). -/
theorem negativeLeaf_unique_countPoint (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {d : Atom → Term Sym} {u : Series Sym} (hu : CountPoint m n s d atom F u)
    (hlies : u.LiesOn (signedOn s ↑F.leaves))
    (hb₁ : ∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1)
    (hb₂ : ∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet)
    {E : Configuration Sym} (hE : u E ≠ 0) {j j' : Sym} (hj : j ∈ E.leafSet)
    (hj' : j' ∈ E.leafSet) (hsj : s j = .neg) (hsj' : s j' = .neg) : j = j' := by
  classical
  by_contra hjj
  -- `q_2` at `j`, `q_1` at the other leaves with the sign `-`
  set k : Sym → ℕ := fun a => if a = j then 1 else 0 with hk
  set w := Switching.leftmost F with hw
  have hwf := w.wellFormed hF
  set κ := countKind s d atom n k with hκdef
  set ρ := pointAndAux u (kindAux s κ) w.blocks with hρ
  set M : w.blocks → Configuration Sym := fun b => ∏ i ∈ b.1, kindMain s κ i with hM
  set τ := fun b : w.blocks => mainClause (kindMain s κ) b.1 with hτdef
  set P := (countProgramme ρ τ).clause with hP
  have := Switching.nonempty_blocks w
  obtain ⟨-, -, -, Γ, hΓ, -, hΓ1, -⟩ := exists_accepted_of_recAccepts hn ρ τ _ (hu k w)
  have hτ : ∀ b, τ b = Series.single (M b) 1 := fun _ => rfl
  have hC : ∀ b, (M b).heads ⊆ signedOn (flipSigns s) ↑F.leaves := heads_mainBlock w hF
  have hleaf : ∀ E', u E' ≠ 0 → ∀ a ∈ E'.leafSet, a ∈ F.leaves := by
    intro E' hu' a ha
    obtain ⟨q, x, hq, rfl⟩ := exists_getElem?_of_countAt_pos (a := a)
      (L := Configuration.out E') (by rw [← Configuration.literalCount_eq_countAt_out]; exact ha)
    exact Finset.mem_coe.1 (hlies _ hu' (Configuration.head_mem_heads (List.mem_of_getElem? hq))).1
  -- a literal at a leaf with the sign `-` of an instance of a clause of the series
  have hpoint : ∀ (o' : Occurrence) (x : Literal Sym) (i : CountIndex ρ τ),
      Γ.literal P o' = some x → Γ.instances[o'.inst]? = some i → countLabel ρ τ i = none →
      s x.symbol = .neg → u (indexConfiguration i) ≠ 0 ∧ x.sign = .neg ∧
        (Configuration.out (indexConfiguration i))[o'.pos]? = some (.literal x) := by
    intro o' x i hx hi hl hneg
    obtain ⟨i', hi', hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
    rw [hi, Option.some.injEq] at hi'
    subst hi'
    rw [hP, countProgramme_clause] at hq
    obtain ⟨hu', hs'⟩ := pointClause_of_neg hlies (indexConfiguration_of_none hl)
      (List.mem_of_getElem? hq) hneg
    exact ⟨hu', hs', hq⟩
  -- the one literal of the main clauses at `j'`
  obtain ⟨b₂, hb₂B, hj'b₂⟩ := Switching.exists_mem_blocks w (hleaf E hE j' hj')
  obtain ⟨n₂, i₂, hn₂, hl₂⟩ := exists_index_of_labelCount_pos (lab := countLabel ρ τ)
    (j := (⟨b₂, hb₂B⟩ : w.blocks)) (δ := Γ) (Nat.lt_of_lt_of_eq Nat.one_pos (hΓ1 _).symm)
  have hM₂ : (M ⟨b₂, hb₂B⟩).literalCount j' = 1 := by
    show (∏ i ∈ b₂, kindMain s κ i).literalCount j' = 1
    rw [literalCount_mainBlock hj'b₂,
      literalCount_kindMain_polarCount (countKind_of_neg (k := k) (d := d) (atom := atom)
        (n := n) hsj'), hk]
    simp [Ne.symm hjj]
  obtain ⟨p₂, x₂, hp₂, hx₂⟩ := exists_getElem?_of_countAt_pos (a := j')
    (L := Configuration.out (M ⟨b₂, hb₂B⟩))
    (by rw [← Configuration.literalCount_eq_countAt_out, hM₂]; exact one_pos)
  -- every literal at `j'` of an instance of a clause of the series is linked to it
  have hstar : ∀ (k' r : ℕ) (i : CountIndex ρ τ) (z : Literal Sym), Γ.instances[k']? = some i →
      countLabel ρ τ i = none → Γ.literal P ⟨k', r⟩ = some z → z.symbol = j' →
      Γ.Linked ⟨k', r⟩ ⟨n₂, p₂⟩ := by
    intro k' r i z hk' hl hz hzj
    obtain ⟨-, hzs, -⟩ := hpoint ⟨k', r⟩ z i hz hk' hl (by rw [hzj]; exact hsj')
    have hend := hΓ.complete ⟨k', r⟩ z hz
      (show z.symbol ∈ (↑F.leaves : Set Sym) by rw [hzj]; exact hleaf E hE j' hj')
    obtain ⟨o', y, hlink, hy, hys, hysign⟩ :=
      Interaction.exists_linked_literal hΓ.admissible hend hz
    obtain ⟨i', hi', -⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hy)
    cases hl' : countLabel ρ τ i' with
    | none =>
      obtain ⟨-, hy', -⟩ := hpoint o' y i' hy hi' hl' (by rw [hys, hzj]; exact hsj')
      rw [hysign, hzs] at hy'
      cases hy'
    | some b =>
      obtain ⟨-, -, hpos, hq⟩ := literal_of_label_some hτ hC hy hi' hl'
      have hjb : j' ∈ b.1 := by
        rw [hys, hzj] at hpos
        exact mem_of_literalCount_mainBlock_pos hpos
      have hb : b = ⟨b₂, hb₂B⟩ := by
        refine Subtype.ext ?_
        by_contra hne
        exact Finset.disjoint_left.1 (hwf.disjoint _ b.2 _ hb₂B hne) hjb hj'b₂
      subst hb
      have hinst : o'.inst = n₂ := eq_of_labelCount_le_one (hΓ1 _).le hi' hl' hn₂ hl₂
      have hpos' : o'.pos = p₂ := eq_of_countAt_le_one
        (by rw [← Configuration.literalCount_eq_countAt_out, hM₂]) hq (hys.trans hzj) hp₂ hx₂
      have ho' : o' = ⟨n₂, p₂⟩ := by
        rcases o' with ⟨oi, op⟩
        simp only at hinst hpos'
        rw [hinst, hpos']
      rw [← ho']
      exact hlink
  -- the two literals of the main clauses at `j`
  obtain ⟨b₁, hb₁B, hjb₁⟩ := Switching.exists_mem_blocks w (hleaf E hE j hj)
  obtain ⟨n₁, i₁, hn₁, hl₁⟩ := exists_index_of_labelCount_pos (lab := countLabel ρ τ)
    (j := (⟨b₁, hb₁B⟩ : w.blocks)) (δ := Γ) (Nat.lt_of_lt_of_eq Nat.one_pos (hΓ1 _).symm)
  have hM₁ : (M ⟨b₁, hb₁B⟩).literalCount j = 2 := by
    show (∏ i ∈ b₁, kindMain s κ i).literalCount j = 2
    rw [literalCount_mainBlock hjb₁,
      literalCount_kindMain_polarCount (countKind_of_neg (k := k) (d := d) (atom := atom)
        (n := n) hsj), hk]
    simp
  obtain ⟨p, p', x, x', hpp, hp, hx, hp', hx'⟩ := exists_two_of_two_le_countAt (a := j)
    (L := Configuration.out (M ⟨b₁, hb₁B⟩))
    (by rw [← Configuration.literalCount_eq_countAt_out, hM₁])
  have hlitM : ∀ (q : ℕ) (y : Literal Sym),
      (Configuration.out (M ⟨b₁, hb₁B⟩))[q]? = some (.literal y) → Γ.literal P ⟨n₁, q⟩ = some y :=
    fun q y hq => Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨i₁, hn₁, by
      rw [hP, countProgramme_clause, indexConfiguration_of_some hτ hl₁]
      exact hq⟩)
  -- each is linked to a literal of a clause of `u` with the leaves of `E`, whose literal at `j'`
  -- is linked to the literal of the main clauses at `j'`
  have hpartner : ∀ (q : ℕ) (y : Literal Sym),
      (Configuration.out (M ⟨b₁, hb₁B⟩))[q]? = some (.literal y) → y.symbol = j →
      ∃ (o' : Occurrence) (i : CountIndex ρ τ), Γ.Linked ⟨n₁, q⟩ o' ∧
        Γ.instances[o'.inst]? = some i ∧ u (indexConfiguration i) ≠ 0 ∧
        (∃ y' : Literal Sym, (Configuration.out (indexConfiguration i))[o'.pos]? =
          some (.literal y') ∧ y'.symbol = j) ∧
        ∃ r, Γ.Linked ⟨o'.inst, r⟩ ⟨n₂, p₂⟩ := by
    intro q y hq hyj
    have hy := hlitM q y hq
    have hend := hΓ.complete ⟨n₁, q⟩ y hy
      (show y.symbol ∈ (↑F.leaves : Set Sym) by rw [hyj]; exact hleaf E hE j hj)
    obtain ⟨o', y', hlink, hy', hy's, hy'sign⟩ :=
      Interaction.exists_linked_literal hΓ.admissible hend hy
    obtain ⟨-, hysign, -, -⟩ := literal_of_label_some hτ hC hy hn₁ hl₁
    obtain ⟨i', hi', -⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hy')
    cases hl' : countLabel ρ τ i' with
    | some b =>
      exfalso
      obtain ⟨-, hs', -, -⟩ := literal_of_label_some hτ hC hy' hi' hl'
      rw [hy'sign, hysign, hy's, Sign.flip_flip] at hs'
      exact Sign.flip_ne _ hs'.symm
    | none =>
      obtain ⟨hu', -, hq'⟩ := hpoint o' y' i' hy' hi' hl' (by rw [hy's, hyj]; exact hsj)
      have hjE' : j ∈ (indexConfiguration i').leafSet := by
        show 0 < (indexConfiguration i').literalCount j
        rw [Configuration.literalCount_eq_countAt_out]
        exact countAt_pos_of_getElem? hq' (hy's.trans hyj)
      have hleaves : (indexConfiguration i').leafSet = E.leafSet :=
        (hb₂ _ E hu' hE).resolve_right fun h => Set.disjoint_left.1 h hjE' hj
      have hj'E' : j' ∈ (indexConfiguration i').leafSet := hleaves ▸ hj'
      obtain ⟨r, z, hr, hz⟩ := exists_getElem?_of_countAt_pos (a := j')
        (L := Configuration.out (indexConfiguration i'))
        (by rw [← Configuration.literalCount_eq_countAt_out]; exact hj'E')
      have hzΓ : Γ.literal P ⟨o'.inst, r⟩ = some z :=
        Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨i', hi', by
          rw [hP, countProgramme_clause]
          exact hr⟩)
      exact ⟨o', i', hlink, hi', hu', ⟨y', hq', hy's.trans hyj⟩, r,
        hstar o'.inst r i' z hi' hl' hzΓ hz⟩
  obtain ⟨o₁, i₁', hlink₁, hi₁, -, ⟨y₁, hy₁, hy₁j⟩, r₁, hstar₁⟩ := hpartner p x hp hx
  obtain ⟨o₂, i₂', hlink₂, hi₂, hu₂, ⟨y₂, hy₂, hy₂j⟩, r₂, hstar₂⟩ := hpartner p' x' hp' hx'
  have hnd := hΓ.admissible.disjoint
  -- the two instances are the same, as their literals at `j'` are linked to one literal
  have hstar := Interaction.Linked.eq_of_linked hnd hstar₁.symm hstar₂.symm
  have hinst : o₁.inst = o₂.inst := (Occurrence.mk.inj hstar).1
  rw [hinst, hi₂, Option.some.injEq] at hi₁
  subst hi₁
  -- so the two literals at `j` of that clause are the same, and so are the two literals of the
  -- main clause at `j`
  have hpos : o₁.pos = o₂.pos := eq_of_countAt_le_one
    (by rw [← Configuration.literalCount_eq_countAt_out, hb₁ _ hu₂ j (by
      show 0 < (indexConfiguration i₂').literalCount j
      rw [Configuration.literalCount_eq_countAt_out]
      exact countAt_pos_of_getElem? hy₂ hy₂j)]) hy₁ hy₁j hy₂ hy₂j
  have ho : o₁ = o₂ := by
    rcases o₁ with ⟨a₁, c₁⟩
    rcases o₂ with ⟨a₂, c₂⟩
    simp only at hinst hpos
    rw [hinst, hpos]
  rw [ho] at hlink₁
  have := Interaction.Linked.eq_of_linked hnd hlink₁.symm hlink₂.symm
  simp only [Occurrence.mk.injEq] at this
  exact hpp this.2

/-- **Step (e) for uniform points** (the theorem "Tight types at F_rec" (LOG-154), being placed in
Paper III (Logic) Section 5.6, step (e) of its proof): for a uniform point `u` of `F` for a class
of interpretations that contains the free interpretation, when `u` is a count point, as it is
when the class contains `A_#^d` (`countPoint_of_points`) or `A_#^d` with the spare clause
(`countPoint_spare`, module `SpareClauses`), every clause of `u` with literals has exactly one
leaf with the sign `-`. -/
theorem negativeLeaf_uniform {Cl : Set (Interpretation Atom Sym)} (y : ℕ)
    (hfree : shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}) ∈ Cl)
    {d : Atom → Term Sym} (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s Cl F) (hcount : CountPoint m n s d atom F u) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty →
      ∃ a ∈ E.leafSet, s a = .neg ∧ ∀ b ∈ E.leafSet, s b = .neg → b = a := by
  intro E hE hne
  have hfreePts := hu.2 _ hfree
  obtain ⟨hb₁, -, hb₂, -⟩ := leafPartition_freePoint y hn s hF hfreePts
  obtain ⟨a, ha, hsa⟩ := exists_negativeLeaf_countPoint hn s hcount hu.1
    (choices_freePoint y hn s hF hfreePts).2 (leafArguments_freePoint y hn s hF hfreePts) hE hne
  exact ⟨a, ha, hsa, fun b hb hsb =>
    negativeLeaf_unique_countPoint hn s hF hcount hu.1 hb₁ hb₂ hE hb ha hsb hsa⟩

/-- **Step (e) for the uniform points of the theorem "Tight types at F_rec"** (LOG-154), being
placed in Paper III (Logic) Section 5.6, with the tight interpretations: the marks
`d α = (c₀, c₀)`, with `c₀ = n`. -/
theorem negativeLeaf_tight (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {u : Series Sym} (hu : u ∈ uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F) :
    ∀ E, u E ≠ 0 → E.leafSet.Nonempty →
      ∃ a ∈ E.leafSet, s a = .neg ∧ ∀ b ∈ E.leafSet, s b = .neg → b = a :=
  negativeLeaf_uniform 0 (shapeInterpretation_mem m o _ _) hn s hF hu
    (countPoint_of_points (d := fun _ => .pair (.symbol n) (.symbol n)) hn s hF
      (fun _ => ⟨rfl, fun h => by cases h⟩) (hu.2 _ (shapeInterpretation_mem m o _ _)))

end RecordFocus

end AtOne

end Contraction
