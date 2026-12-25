import Mathlib.Tactic.Abel
import TranscendentalSyntaxMathlib.ProofNets.MixCounts
import TranscendentalSyntaxMathlib.ProofNets.ParInversion
import TranscendentalSyntaxMathlib.UniformPoints.Slack
import TranscendentalSyntaxMathlib.UniformPoints.Soundness

/-!
# Proofs give points of slack types

Paper III (Logic) at main 556a49f3, Section 8: Theorem 8.20 (LOG-460, soundness over `Kar(Cfg)`),
items (1) and (3), and Proposition 8.15 (LOG-455), item (3), for unit-free multiplicative linear
logic with the binary mix rule, read in one set of symbols over any model of the rules of
`Execution.lean`, at any focus `q`, in the slack types of `Slack.lean`; and the soundness of the
cut rule. For a proof with linking `π` and `m` binary mix rules, the series `m · d + λ_π` is a
point of its conclusion in every interpretation with the snake property, where `d` is a mix
scalar of the focus (`0` when `m = 0`).

* **The axiom** (`SlackInterpretation.Snake`, `SlackInterpretation.wire_mem_seqPoints`,
  `SlackInterpretation.snake_iff`). In slack types the points and the tests of a leaf need not
  determine each other, so the identity law is asked both ways: for a leaf `i` of the sign `+`
  and a leaf `j` of the sign `-` of the same atom, the wire `[i^+(y), j^-(y)]` carries the tests
  of `j` to points of `i`, and the tests of `i` to points of `j`. Then, and only then, it is a
  point of `α* ⅋ α`.
* **The par rule** (`SlackInterpretation.mem_seqPoints_par`): the same series, by staging.
  Conversely a point of `Γ, G ⅋ H` is a point of `Γ, G, H`
  (`SlackInterpretation.mem_seqPoints_of_mem_par`), so that the points of a sequent with
  distinct leaves are the points of the par of its formulas, `Sequent.par`
  (`SlackInterpretation.seqPoints_eq_points_par`).
* **The tensor rule** (`SlackInterpretation.add_mem_seqPoints_tensor`): the sum, by
  independent parts at the tensor; at another formula, a test of `G ⊗ H`, a map, carries the
  point of `H` that the second premise gives to a test of `G`, by staging.
* **The binary mix rule** (`IsMixScalar`, `add_mem_mapsOn_of_isMixScalar`,
  `add_mem_mapsOn_tests_of_isMixScalar`, `SlackInterpretation.mix_mem_seqPoints`): Proposition
  8.15(3). A *mix scalar* `d` of the focus is a scalar with `d + c = 0` for every accepted scalar
  `c`; in Paper III a map `⊥ → 1`, which over `Kar(Cfg)` at the focus `=λ[ ]` is `λ⁻¹[ ]`.
  Adding it carries the points of `A ⊗ B` to points of `A ⅋ B` and the tests of `A ⅋ B` to tests
  of `A ⊗ B`, and the series `d + λ₁ + λ₂` of the premises to a point of the conclusion.
* **Proofs** (`SlackInterpretation.mixSeries_mem_seqPoints`,
  `SlackInterpretation.linkSeries_mem_seqPoints`, `IsProofNet.linkSeries_mem_slackUniformPoints`,
  `IsMixNet.mixSeries_mem_slackUniformPoints`): by induction on the proof with its mix rules
  counted, for sequents with distinct leaves; for proof nets through sequentialization; and for
  mix nets through Fleury and Retoré's theorem, with the count of mix rules read off the linking
  (`CountedProofLinking.card_eq`): `|π| - t - 1` for a formula with `t` tensors.
* **The cut rule** (`flipSignsOn`, `SlackInterpretation.flipOn`,
  `SlackInterpretation.points_dual`, `SlackInterpretation.cut_mem_seqPoints`). In Paper III a cut
  first renames the symbols of the cut formula in one premise to those in the other; read in one
  set of symbols, the cut formula `A*` of the second premise has the leaves of `A` with their
  signs flipped, and its leaves have the duals of the types of the leaves of `A`
  (`SlackInterpretation.flipOn`). Then the points of `A*` are the tests of `A`, and the execution
  on the leaves of `A` of a point of `Γ, A` and a point of `A*, Δ` is a point of `Γ, Δ`, by
  staging. No cut elimination is used.

Core declarations used: `Sign`, `Sign.flip`, `Sign.flip_flip`. Package declarations used:
`Formula`, `Formula.leaves`, `Formula.DistinctLeaves`, `Formula.dual`, `Formula.leaves_dual`,
`Formula.tensors`, `Sequent.leaves`,
`Sequent.leaves_cons`, `Sequent.leaves_nil`, `Sequent.leaves_append`, `Sequent.leaves_perm`,
`Sequent.DistinctLeaves`, `Sequent.DistinctLeaves.perm`, `Sequent.distinctLeaves_cons`,
`Sequent.distinctLeaves_append`, `Sequent.par`, `Sequent.par_cons`,
`Sequent.distinctLeaves_par_cons`, `Sequent.distinctLeaves_cons_cons_of_par`,
`Sequent.distinctLeaves_of_tensor`,
`Sequent.tensors`, `ProofLinking`, `ProofLinking.exists_counted`,
`ProofLinking.disjoint_of_disjoint_leaves`, `CountedProofLinking`,
`CountedProofLinking.proofLinking`, `CountedProofLinking.card_eq`, `IsProofNet`, `IsMixNet`,
`IsProofNet.countedProofLinking`, `IsMixNet.exists_countedProofLinking` (from `ProofNets/`);
`linkSeries`, `linkSeries_union`, `linkSeries_singleton` (from `Formulas.lean`);
`distinctLeaves_singleton` (from `Soundness.lean`); and the declarations of `Execution.lean`
and `Slack.lean`.
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open TranscendentalSyntax.ProofNets
open OneSetExecution
open scoped Pointwise

universe u v w

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

/-! ## Mix scalars -/

/-- **A mix scalar** of the focus `q` (Paper III at main 556a49f3, Proposition 8.15 (LOG-455),
item (3)): a scalar `d` with `d + c = 0` for every scalar `c` that `q` accepts. In Paper III a
map `⊥ → 1` of slack types; over `Kar(Cfg)`, at the focus `=λ[ ]` with `0 < λ < ∞`, it is
`λ⁻¹[ ]`. -/
def IsMixScalar (q : Ser → Prop) (d : Ser) : Prop :=
  IsScalar d ∧ ∀ c : Ser, IsScalar c → q c → d + c = 0

/-- **The binary mix rule on slack types** (Paper III at main 556a49f3, Proposition 8.15
(LOG-455), item (3), "`c⁻¹ · id` is a map `A ⊗ B → A ⅋ B`"), read in one set of symbols: for
slack types `(U, X)` on `P` and `(V, Y)` on `Q`, with `P` and `Q` disjoint, and a mix scalar `d`,
the series `d + (u + v)` is a map from `(X, U)` to `(V, Y)`, a point of `A ⅋ B`, for every point
`u` of the first and `v` of the second: a test `x` of the first meets `u` in an accepted scalar,
which `d` cancels. -/
theorem add_mem_mapsOn_of_isMixScalar {q : Ser → Prop} {d : Ser} (hd : IsMixScalar q d)
    {t : Sym → Sign} {P Q : Set Sym} (hPQ : Disjoint P Q) {U X V Y : Set Ser}
    (hU : ∀ u ∈ U, LiesOn u t P) (hX : ∀ x ∈ X, LiesOn x (flipSigns t) P)
    (hUX : ∀ u ∈ U, ∀ x ∈ X, q (execute P (u + x)))
    (hV : ∀ v ∈ V, LiesOn v t Q) (hY : ∀ y ∈ Y, LiesOn y (flipSigns t) Q)
    (hVY : ∀ v ∈ V, ∀ y ∈ Y, q (execute Q (v + y))) {u v : Ser} (hu : u ∈ U) (hv : v ∈ V) :
    d + (u + v) ∈ mapsOn t P Q X V Y U := by
  refine ⟨(hd.1.liesOn t _).add (((hU u hu).mono Set.subset_union_left).add
      ((hV v hv).mono Set.subset_union_right)), fun x hx => ?_, fun y hy => ?_⟩
  · have hc := isScalar_execute_add (hU u hu) (hX x hx)
    rw [show x + (d + (u + v)) = d + ((u + x) + v) by abel,
      execute_add_of_noLiteralOn P _ (hd.1.noLiteralOn P),
      execute_add_of_noLiteralOn' P _ ((hV v hv).noLiteralOn hPQ.symm), ← add_assoc,
      hd.2 _ hc (hUX u hu x hx), zero_add]
    exact hv
  · have hc := isScalar_execute_add (hV v hv) (hY y hy)
    rw [show y + (d + (u + v)) = d + (u + (v + y)) by abel,
      execute_add_of_noLiteralOn Q _ (hd.1.noLiteralOn Q),
      execute_add_of_noLiteralOn Q _ ((hU u hu).noLiteralOn hPQ), add_left_comm,
      hd.2 _ hc (hVY v hv y hy), add_zero]
    exact hu

/-- **The binary mix rule on slack types, the tests** (Paper III at main 556a49f3, Proposition
8.15 (LOG-455), item (3), the tests of "`c⁻¹ · id` is a map `A ⊗ B → A ⅋ B`"), read in one set of
symbols: for slack types `(U, X)` on `P` and `(V, Y)` on `Q`, with `P` and `Q` disjoint, and a
mix scalar `d`, the series `d + (x + y)` is a map from `(U, X)` to `(Y, V)`, a test of `A ⊗ B`,
for every test `x` of the first and `y` of the second. This is `add_mem_mapsOn_of_isMixScalar`
for the duals `(X, U)` and `(Y, V)`, with the signs flipped. -/
theorem add_mem_mapsOn_tests_of_isMixScalar {q : Ser → Prop} {d : Ser} (hd : IsMixScalar q d)
    {t : Sym → Sign} {P Q : Set Sym} (hPQ : Disjoint P Q) {U X V Y : Set Ser}
    (hU : ∀ u ∈ U, LiesOn u t P) (hX : ∀ x ∈ X, LiesOn x (flipSigns t) P)
    (hUX : ∀ u ∈ U, ∀ x ∈ X, q (execute P (u + x)))
    (hV : ∀ v ∈ V, LiesOn v t Q) (hY : ∀ y ∈ Y, LiesOn y (flipSigns t) Q)
    (hVY : ∀ v ∈ V, ∀ y ∈ Y, q (execute Q (v + y))) {x y : Ser} (hx : x ∈ X) (hy : y ∈ Y) :
    d + (x + y) ∈ mapsOn (flipSigns t) P Q U Y V X := by
  refine add_mem_mapsOn_of_isMixScalar hd hPQ hX (fun u hu => ?_)
    (fun x hx u hu => by rw [add_comm]; exact hUX u hu x hx) hY (fun v hv => ?_)
    (fun y hy v hv => by rw [add_comm]; exact hVY v hv y hy) hx hy
  · rw [flipSigns_flipSigns]
    exact hU u hu
  · rw [flipSigns_flipSigns]
    exact hV v hv

variable [DecidableEq Sym] {q : Ser → Prop} {s : Sym → Sign} {Atom : Type w}
  {atom : Sym → Atom}

namespace SlackInterpretation

variable (T : SlackInterpretation q s)

/-- **Proposition 8.15(3) on the types of formulas**: for formulas `G` and `H` with distinct and
disjoint leaves and a mix scalar `d`, adding `d` carries the points of `G ⊗ H` to points of
`G ⅋ H`. -/
theorem add_mem_points_par_of_tensor {d : Ser} (hd : IsMixScalar q d) {G H : Formula Sym}
    (hG : G.DistinctLeaves) (hH : H.DistinctLeaves) (hGH : Disjoint G.leaves H.leaves) {p : Ser}
    (hp : p ∈ T.points (.tensor G H)) : d + p ∈ T.points (.par G H) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hp
  exact add_mem_mapsOn_of_isMixScalar hd (Finset.disjoint_coe.2 hGH)
    (fun _ h => T.liesOn_of_mem_points h) (fun _ h => T.liesOn_of_mem_tests h) (T.meet hG)
    (fun _ h => T.liesOn_of_mem_points h) (fun _ h => T.liesOn_of_mem_tests h) (T.meet hH) hu hv

/-- **Proposition 8.15(3) on the types of formulas, the tests**: adding a mix scalar carries the
tests of `G ⅋ H` to tests of `G ⊗ H`. -/
theorem add_mem_tests_tensor_of_par {d : Ser} (hd : IsMixScalar q d) {G H : Formula Sym}
    (hG : G.DistinctLeaves) (hH : H.DistinctLeaves) (hGH : Disjoint G.leaves H.leaves) {x : Ser}
    (hx : x ∈ T.tests (.par G H)) : d + x ∈ T.tests (.tensor G H) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hx
  exact add_mem_mapsOn_tests_of_isMixScalar hd (Finset.disjoint_coe.2 hGH)
    (fun _ h => T.liesOn_of_mem_points h) (fun _ h => T.liesOn_of_mem_tests h) (T.meet hG)
    (fun _ h => T.liesOn_of_mem_points h) (fun _ h => T.liesOn_of_mem_tests h) (T.meet hH) hx hy

/-- The leaves of a formula taken out of a sequent, and of the rest, are inside the leaves of
the sequent. -/
theorem disjoint_of_perm_cons {X : Finset Sym} {Γ k : List (Formula Sym)} {F : Formula Sym}
    (hk : Γ.Perm (F :: k)) (h : Disjoint X (Sequent.leaves Γ)) :
    Disjoint X F.leaves ∧ Disjoint X (Sequent.leaves k) := by
  rwa [Sequent.leaves_perm hk, Sequent.leaves_cons, Finset.disjoint_union_right] at h

/-! ## The axiom -/

/-- **The snake property** of an interpretation by slack types, for the atoms `atom` of the
leaves: for a leaf `i` of the sign `+` and a leaf `j` of the sign `-` of the same atom, the wire
`[i^+(y), j^-(y)]` carries each test of `j`, executed on `j`, to a point of `i`, and each test of
`i`, executed on `i`, to a point of `j`. In Paper III the leaf `j` stands for the dual of the type
of the atom, relabelled, and this is the identity law: executing a wire relabels. -/
def Snake (atom : Sym → Atom) : Prop :=
  ∀ i j, s i = .pos → s j = .neg → atom i = atom j → i ≠ j →
    (∀ x ∈ T.leafTests j, execute {j} (x + wire i j) ∈ T.leafPoints i) ∧
      ∀ y ∈ T.leafTests i, execute {i} (y + wire i j) ∈ T.leafPoints j

theorem leaves_pair (i j : Sym) :
    (↑(Sequent.leaves [Formula.leaf j, Formula.leaf i]) : Set Sym) = {j} ∪ {i} := by
  rw [Sequent.leaves_cons, Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty,
    Finset.coe_union, Formula.leaves, Formula.leaves, Finset.coe_singleton, Finset.coe_singleton]

theorem leaves_singleton_leaf (i : Sym) :
    (↑(Sequent.leaves [Formula.leaf i]) : Set Sym) = {i} := by
  rw [Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty, Formula.leaves,
    Finset.coe_singleton]

theorem mem_seqTests_singleton {F : Formula Sym} {x : Ser} :
    x ∈ T.seqTests [F] ↔ x ∈ T.tests F := by
  rw [seqTests_cons, seqTests_nil, add_zero]

/-- **An axiom gives a point** (Paper III at main 556a49f3, Theorem 8.20 (LOG-460), the axiom
case of its proof): in an interpretation with the snake property, the wire `[i^+(y), j^-(y)]` of a
leaf `i` of the sign `+` and a leaf `j` of the sign `-` of the same atom is a point of
`α* ⅋ α`. -/
theorem wire_mem_seqPoints {T : SlackInterpretation q s} (hT : T.Snake atom) {i j : Sym}
    (hi : s i = .pos) (hj : s j = .neg) (hij : atom i = atom j) (hne : i ≠ j) :
    (linkSeries {(i, j)} : Ser) ∈ T.seqPoints [.leaf j, .leaf i] := by
  rw [linkSeries_singleton]
  refine ⟨?_, fun h => absurd h (List.cons_ne_nil _ _), fun F Δ hp x hx => ?_⟩
  · rw [leaves_pair]
    exact liesOn_wire (Or.inr rfl) (Or.inl rfl) hi hj
  · rcases perm_pair_cases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [T.mem_seqTests_singleton, tests_leaf] at hx
      rw [leaves_singleton_leaf, points_leaf]
      exact (hT i j hi hj hij hne).2 x hx
    · rw [T.mem_seqTests_singleton, tests_leaf] at hx
      rw [leaves_singleton_leaf, points_leaf]
      exact (hT i j hi hj hij hne).1 x hx

/-- **The axioms give points exactly under the snake property**: an interpretation by slack types
has the snake property for `atom` if and only if, for every leaf `i` of the sign `+` and leaf `j`
of the sign `-` of the same atom, the wire `[i^+(y), j^-(y)]` is a point of `α* ⅋ α`. -/
theorem snake_iff : T.Snake atom ↔ ∀ i j, s i = .pos → s j = .neg → atom i = atom j → i ≠ j →
    (linkSeries {(i, j)} : Ser) ∈ T.seqPoints [.leaf j, .leaf i] := by
  refine ⟨fun hT i j hi hj hij hne => wire_mem_seqPoints hT hi hj hij hne,
    fun h i j hi hj hij hne => ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
  · have hw := (h i j hi hj hij hne).2.2 (.leaf i) [.leaf j] (List.Perm.swap _ _ _) x
      ((T.mem_seqTests_singleton).2 hx)
    rwa [leaves_singleton_leaf, linkSeries_singleton, points_leaf] at hw
  · have hw := (h i j hi hj hij hne).2.2 (.leaf j) [.leaf i] (List.Perm.refl _) y
      ((T.mem_seqTests_singleton).2 hy)
    rwa [leaves_singleton_leaf, linkSeries_singleton, points_leaf] at hw

/-! ## The par and tensor rules -/

/-- **The par rule** (Paper III at main 556a49f3, Theorem 8.20 (LOG-460), the par case of its
proof): a point of `Γ, G, H` is a point of `Γ, G ⅋ H`. Executing the other formulas gives a map
from `G*` to `H` and from `H*` to `G`, by staging. -/
theorem mem_seqPoints_par {G H : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (.par G H :: Γ)) {z : Ser}
    (hz : z ∈ T.seqPoints (G :: H :: Γ)) : z ∈ T.seqPoints (.par G H :: Γ) := by
  obtain ⟨-, hdisj, -⟩ := Sequent.distinctLeaves_cons.1 hd
  rw [Formula.leaves, Finset.disjoint_union_left] at hdisj
  have hleaves : Sequent.leaves (.par G H :: Γ) = Sequent.leaves (G :: H :: Γ) := by
    simp only [Sequent.leaves_cons, Formula.leaves, Finset.union_assoc]
  refine ⟨by rw [hleaves]; exact hz.1, fun h => absurd h (List.cons_ne_nil _ _),
    fun F Δ hp x hx => ?_⟩
  rcases perm_cons_cases hp with ⟨rfl, hp'⟩ | ⟨k, hk, hΔ⟩
  · rw [← T.seqTests_perm hp'] at hx
    rw [← Sequent.leaves_perm hp']
    have hz' : LiesOn z s ((↑G.leaves ∪ ↑H.leaves) ∪ ↑(Sequent.leaves Γ)) := by
      have h := hz.1
      rwa [Sequent.leaves_cons, Sequent.leaves_cons, Finset.coe_union, Finset.coe_union,
        ← Set.union_assoc] at h
    refine ⟨liesOn_execute_add_union hz' fun a s' ha => T.mem_of_hasLiteral_seqTests hx ha,
      fun y hy => ?_, fun y hy => ?_⟩
    · have hy' : NoLiteralOn y ↑(Sequent.leaves Γ) := T.noLiteralOn_of_mem_tests hy hdisj.1
      have h := hz.2.2 H (G :: Γ) (List.Perm.swap _ _ _) (y + x) ⟨y, hy, x, hx, rfl⟩
      rwa [add_comm y, execute_add_execute _ _ _ _ hy', show x + z + y = y + x + z by abel,
        Set.union_comm, ← Finset.coe_union, ← Sequent.leaves_cons]
    · have hy' : NoLiteralOn y ↑(Sequent.leaves Γ) := T.noLiteralOn_of_mem_tests hy hdisj.2
      have h := hz.2.2 G (H :: Γ) (List.Perm.refl _) (y + x) ⟨y, hy, x, hx, rfl⟩
      rwa [add_comm y, execute_add_execute _ _ _ _ hy', show x + z + y = y + x + z by abel,
        Set.union_comm, ← Finset.coe_union, ← Sequent.leaves_cons]
  · rw [T.seqTests_perm hΔ] at hx
    rw [Sequent.leaves_perm hΔ]
    have hx' : x ∈ T.seqTests (G :: H :: k) := by
      rw [seqTests_cons, seqTests_cons, ← add_assoc]
      exact hx
    have hl : Sequent.leaves (.par G H :: k) = Sequent.leaves (G :: H :: k) := by
      simp only [Sequent.leaves_cons, Formula.leaves, Finset.union_assoc]
    rw [hl]
    exact hz.2.2 F (G :: H :: k) (((hk.cons H).cons G).trans (List.perm_middle (l₁ := [G, H])))
      x hx'

/-- **The par rule, inverted**: a point of `Γ, G ⅋ H` is a point of `Γ, G, H`. Executing the
other formulas and then `H` (or `G`) is executing all the formulas but `G` (or `H`), by
staging. -/
theorem mem_seqPoints_of_mem_par {G H : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (.par G H :: Γ)) {z : Ser}
    (hz : z ∈ T.seqPoints (.par G H :: Γ)) : z ∈ T.seqPoints (G :: H :: Γ) := by
  obtain ⟨-, hdisj, -⟩ := Sequent.distinctLeaves_cons.1 hd
  rw [Formula.leaves, Finset.disjoint_union_left] at hdisj
  have hleaves : Sequent.leaves (.par G H :: Γ) = Sequent.leaves (G :: H :: Γ) := by
    simp only [Sequent.leaves_cons, Formula.leaves, Finset.union_assoc]
  have hpar := hz.2.2 (.par G H) Γ (List.Perm.refl _)
  refine ⟨by rw [← hleaves]; exact hz.1, fun h => absurd h (List.cons_ne_nil _ _),
    fun F Δ hp x hx => ?_⟩
  rcases perm_cons_cases hp with ⟨rfl, hp'⟩ | ⟨k, hk, hΔ⟩
  · rw [← T.seqTests_perm hp', seqTests_cons] at hx
    rw [← Sequent.leaves_perm hp']
    obtain ⟨y, hy, w, hw, rfl⟩ := hx
    have hy' : NoLiteralOn y ↑(Sequent.leaves Γ) := T.noLiteralOn_of_mem_tests hy hdisj.2
    have h := (hpar w hw).2.2 y hy
    rwa [add_comm y, execute_add_execute _ _ _ _ hy', show w + z + y = y + w + z by abel,
      Set.union_comm, ← Finset.coe_union, ← Sequent.leaves_cons] at h
  · rcases perm_cons_cases hk with ⟨rfl, hk'⟩ | ⟨k', hk', hk''⟩
    · have hΔ' : Δ.Perm (G :: Γ) := hΔ.trans (hk'.symm.cons G)
      rw [T.seqTests_perm hΔ', seqTests_cons] at hx
      rw [Sequent.leaves_perm hΔ']
      obtain ⟨y, hy, w, hw, rfl⟩ := hx
      have hy' : NoLiteralOn y ↑(Sequent.leaves Γ) := T.noLiteralOn_of_mem_tests hy hdisj.1
      have h := (hpar w hw).2.1 y hy
      rwa [add_comm y, execute_add_execute _ _ _ _ hy', show w + z + y = y + w + z by abel,
        Set.union_comm, ← Finset.coe_union, ← Sequent.leaves_cons] at h
    · have hΔ' : Δ.Perm (G :: H :: k') := hΔ.trans (hk''.cons G)
      rw [T.seqTests_perm hΔ'] at hx
      rw [Sequent.leaves_perm hΔ']
      have hx' : x ∈ T.seqTests (.par G H :: k') := by
        rw [seqTests_cons, tests_par, add_assoc]
        exact hx
      have hl : Sequent.leaves (.par G H :: k') = Sequent.leaves (G :: H :: k') := by
        simp only [Sequent.leaves_cons, Formula.leaves, Finset.union_assoc]
      rw [← hl]
      exact hz.2.2 F (.par G H :: k') ((hk'.cons _).trans (List.Perm.swap _ _ _)) x hx'

/-- **The par of the first formulas of a sequent**: for a sequent `G, Γ, Ξ` with distinct leaves,
the points of `G, Γ, Ξ` are those of `Sequent.par G Γ, Ξ`, by the par rule and its inverse. -/
theorem seqPoints_par_append : ∀ {G : Formula Sym} {Γ Ξ : List (Formula Sym)},
    Sequent.DistinctLeaves (G :: (Γ ++ Ξ)) →
      T.seqPoints (G :: (Γ ++ Ξ)) = T.seqPoints (Sequent.par G Γ :: Ξ)
  | _, [], _, _ => rfl
  | G, H :: Γ, Ξ, hd => by
    have hp : (G :: (H :: Γ ++ Ξ)).Perm (H :: (Γ ++ G :: Ξ)) :=
      (List.Perm.swap H G _).trans ((List.perm_middle (a := G) (l₁ := Γ) (l₂ := Ξ)).symm.cons H)
    have hd' : Sequent.DistinctLeaves (.par G (Sequent.par H Γ) :: Ξ) :=
      Sequent.distinctLeaves_par_cons (Γ := H :: Γ) hd
    rw [T.seqPoints_perm hp, seqPoints_par_append (hd.perm hp),
      T.seqPoints_perm (List.Perm.swap G (Sequent.par H Γ) Ξ), Sequent.par_cons]
    exact Set.Subset.antisymm (fun _ hz => T.mem_seqPoints_par hd' hz)
      fun _ hz => T.mem_seqPoints_of_mem_par hd' hz

/-- **The points of a sequent are those of the par of its formulas** (Paper III at main
556a49f3, Section 5, the paragraph "Formulas and proofs": a sequent "is the par of its
formulas"): for a sequent `G, Γ` with distinct leaves, the points that `seqPoints` gives it, as
in the proof of Theorem 8.29 (LOG-468), are the points of the type of `Sequent.par G Γ`. -/
theorem seqPoints_eq_points_par {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) :
    T.seqPoints (G :: Γ) = T.points (Sequent.par G Γ) := by
  have h := T.seqPoints_par_append (G := G) (Γ := Γ) (Ξ := []) (by rwa [List.append_nil])
  rw [List.append_nil] at h
  rw [h, T.seqPoints_singleton]

/-- **The tensor rule** (Paper III at main 556a49f3, Theorem 8.20 (LOG-460), the tensor case of
its proof): if `z` is a point of `Γ, G` and `w` one of `Δ, H`, then `z + w` is a point of
`Γ, Δ, G ⊗ H`. At the tensor, by independent parts, the outcome is a sum of a point of `G` and a
point of `H`. At a formula of `Γ`, a test of `G ⊗ H` carries the point of `H` that `w` gives to a
test of `G`, which `z` takes to a point of the formula, by staging; and symmetrically at a
formula of `Δ`. -/
theorem add_mem_seqPoints_tensor {G H : Formula Sym} {Γ Δ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (.tensor G H :: (Γ ++ Δ))) {z w : Ser}
    (hz : z ∈ T.seqPoints (G :: Γ)) (hw : w ∈ T.seqPoints (H :: Δ)) :
    z + w ∈ T.seqPoints (.tensor G H :: (Γ ++ Δ)) := by
  obtain ⟨⟨-, -, hGH⟩, hdisj, hΓΔ⟩ := Sequent.distinctLeaves_cons.1 hd
  obtain ⟨-, -, hΓΔ'⟩ := Sequent.distinctLeaves_append.1 hΓΔ
  simp only [Formula.leaves, Sequent.leaves_append, Finset.disjoint_union_left,
    Finset.disjoint_union_right] at hdisj
  obtain ⟨⟨hGΓ, hHΓ⟩, hGΔ, hHΔ⟩ := hdisj
  refine ⟨?_, fun h => absurd h (List.cons_ne_nil _ _), fun F Δ' hp x hx => ?_⟩
  · have h1 := hz.1
    have h2 := hw.1
    rw [Sequent.leaves_cons, Finset.coe_union] at h1 h2
    rw [Sequent.leaves_cons, Sequent.leaves_append, Formula.leaves, Finset.coe_union,
      Finset.coe_union, Finset.coe_union]
    exact (h1.mono (Set.union_subset_union Set.subset_union_left Set.subset_union_left)).add
      (h2.mono (Set.union_subset_union Set.subset_union_right Set.subset_union_right))
  rcases perm_cons_cases hp with ⟨rfl, hp'⟩ | ⟨k, hk, hΔ'⟩
  · rw [← T.seqTests_perm hp', T.seqTests_append] at hx
    rw [← Sequent.leaves_perm hp', Sequent.leaves_append, Finset.coe_union]
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    have h₁ : NoLiteralOn (x₁ + z) ↑(Sequent.leaves Δ) :=
      (T.noLiteralOn_of_mem_seqTests hx₁ hΓΔ').add
        (T.noLiteralOn_of_mem_seqPoints hz (Finset.disjoint_union_left.2 ⟨hGΔ, hΓΔ'⟩))
    have h₂ : NoLiteralOn (x₂ + w) ↑(Sequent.leaves Γ) :=
      (T.noLiteralOn_of_mem_seqTests hx₂ hΓΔ'.symm).add
        (T.noLiteralOn_of_mem_seqPoints hw (Finset.disjoint_union_left.2 ⟨hHΓ, hΓΔ'.symm⟩))
    rw [show x₁ + x₂ + (z + w) = (x₁ + z) + (x₂ + w) by abel,
      execute_union _ _ _ _ (Finset.disjoint_coe.2 hΓΔ') h₁ h₂]
    exact ⟨_, T.seqPoints_cons_cond hz x₁ hx₁, _, T.seqPoints_cons_cond hw x₂ hx₂, rfl⟩
  · rw [T.seqTests_perm hΔ', seqTests_cons] at hx
    rw [Sequent.leaves_perm hΔ']
    obtain ⟨y, hy, x', hx', rfl⟩ := Set.mem_add.1 hx
    have hyl : LiesOn y (flipSigns s) (↑G.leaves ∪ ↑H.leaves) := hy.1
    rcases perm_append_cons_cases hk with ⟨k₁, hk₁, hk'⟩ | ⟨k₂, hk₂, hk'⟩
    · rw [T.seqTests_perm hk', T.seqTests_append] at hx'
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_add.1 hx'
      rw [Sequent.leaves_cons, Sequent.leaves_perm hk']
      have hk₁H : Disjoint (Sequent.leaves k₁) H.leaves :=
        (disjoint_of_perm_cons hk₁ hHΓ).2.symm
      have hk₁Δ : Disjoint (Sequent.leaves k₁) (Sequent.leaves Δ) :=
        (disjoint_of_perm_cons hk₁ hΓΔ'.symm).2.symm
      have ht := hy.2.2 _ (T.seqPoints_cons_cond hw x₂ hx₂)
      have hF := hz.2.2 F (G :: k₁) ((hk₁.cons G).trans (List.Perm.swap _ _ _)) _
        ⟨_, ht, x₁, hx₁, rfl⟩
      have e₁ : NoLiteralOn (x₁ + z) ↑H.leaves :=
        (T.noLiteralOn_of_mem_seqTests hx₁ hk₁H).add
          (T.noLiteralOn_of_mem_seqPoints hz (Finset.disjoint_union_left.2 ⟨hGH, hHΓ.symm⟩))
      have e₂ : NoLiteralOn (y + (x₁ + z)) ↑(Sequent.leaves Δ) :=
        (hyl.noLiteralOn (by
          rw [← Finset.coe_union]
          exact Finset.disjoint_coe.2 (Finset.disjoint_union_left.2 ⟨hGΔ, hHΔ⟩))).add
          ((T.noLiteralOn_of_mem_seqTests hx₁ hk₁Δ).add
            (T.noLiteralOn_of_mem_seqPoints hz (Finset.disjoint_union_left.2 ⟨hGΔ, hΓΔ'⟩)))
      rw [add_assoc, execute_add_execute _ _ _ _ e₁, add_assoc,
        execute_add_execute _ _ _ _ e₂] at hF
      convert hF using 2
      · ext a
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Formula.leaves,
          Sequent.leaves_append, Sequent.leaves_cons]
        tauto
      · abel
    · rw [T.seqTests_perm hk', T.seqTests_append] at hx'
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_add.1 hx'
      rw [Sequent.leaves_cons, Sequent.leaves_perm hk']
      have hk₂G : Disjoint (Sequent.leaves k₂) G.leaves :=
        (disjoint_of_perm_cons hk₂ hGΔ).2.symm
      have hk₂Γ : Disjoint (Sequent.leaves k₂) (Sequent.leaves Γ) :=
        (disjoint_of_perm_cons hk₂ hΓΔ').2.symm
      have ht := hy.2.1 _ (T.seqPoints_cons_cond hz x₁ hx₁)
      have hF := hw.2.2 F (H :: k₂) ((hk₂.cons H).trans (List.Perm.swap _ _ _)) _
        ⟨_, ht, x₂, hx₂, rfl⟩
      have e₁ : NoLiteralOn (x₂ + w) ↑G.leaves :=
        (T.noLiteralOn_of_mem_seqTests hx₂ hk₂G).add
          (T.noLiteralOn_of_mem_seqPoints hw (Finset.disjoint_union_left.2 ⟨hGH.symm, hGΔ.symm⟩))
      have e₂ : NoLiteralOn (y + (x₂ + w)) ↑(Sequent.leaves Γ) :=
        (hyl.noLiteralOn (by
          rw [← Finset.coe_union]
          exact Finset.disjoint_coe.2 (Finset.disjoint_union_left.2 ⟨hGΓ, hHΓ⟩))).add
          ((T.noLiteralOn_of_mem_seqTests hx₂ hk₂Γ).add
            (T.noLiteralOn_of_mem_seqPoints hw
              (Finset.disjoint_union_left.2 ⟨hHΓ, hΓΔ'.symm⟩)))
      rw [add_assoc, execute_add_execute _ _ _ _ e₁, add_assoc,
        execute_add_execute _ _ _ _ e₂] at hF
      convert hF using 2
      · ext a
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Formula.leaves,
          Sequent.leaves_append, Sequent.leaves_cons]
        tauto
      · abel

/-! ## The binary mix rule -/

/-- **The binary mix rule** (Paper III at main 556a49f3, Theorem 8.20 (LOG-460), item (3), and
Proposition 8.15 (LOG-455), item (3)): for a mix scalar `d`, if `z` is a point of `Γ` and `w` one
of `Δ`, then `d + (z + w)` is a point of `Γ, Δ`. At a formula of `Γ`, by independent parts, the
outcome is the point that `z` gives plus `d` plus an accepted scalar, which `d` cancels. -/
theorem mix_mem_seqPoints {d : Ser} (hd : IsMixScalar q d) {Γ Δ : List (Formula Sym)}
    (hΓΔ : Sequent.DistinctLeaves (Γ ++ Δ)) {z w : Ser} (hz : z ∈ T.seqPoints Γ)
    (hw : w ∈ T.seqPoints Δ) : d + (z + w) ∈ T.seqPoints (Γ ++ Δ) := by
  obtain ⟨hΓ, hΔ, hdisj⟩ := Sequent.distinctLeaves_append.1 hΓΔ
  refine ⟨?_, fun h => ?_, fun F Δ' hp x hx => ?_⟩
  · rw [Sequent.leaves_append, Finset.coe_union]
    exact (hd.1.liesOn _ _).add ((hz.1.mono Set.subset_union_left).add
      (hw.1.mono Set.subset_union_right))
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
    rw [← add_assoc, hd.2 z (T.isScalar_of_mem_seqPoints_nil hz) (hz.2.1 rfl), zero_add]
    exact hw.2.1 rfl
  rcases perm_append_cons_cases hp with ⟨k₁, hk₁, hk'⟩ | ⟨k₂, hk₂, hk'⟩
  · rw [T.seqTests_perm hk', T.seqTests_append] at hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    rw [Sequent.leaves_perm hk', Sequent.leaves_append, Finset.coe_union]
    have hk₁Δ : Disjoint (Sequent.leaves k₁) (Sequent.leaves Δ) :=
      (disjoint_of_perm_cons hk₁ hdisj.symm).2.symm
    have h₁ : NoLiteralOn (x₁ + z) ↑(Sequent.leaves Δ) :=
      (T.noLiteralOn_of_mem_seqTests hx₁ hk₁Δ).add (T.noLiteralOn_of_mem_seqPoints hz hdisj)
    have h₂ : NoLiteralOn (x₂ + w) ↑(Sequent.leaves k₁) :=
      (T.noLiteralOn_of_mem_seqTests hx₂ hk₁Δ.symm).add
        (T.noLiteralOn_of_mem_seqPoints hw hk₁Δ.symm)
    have hc := isScalar_execute_add (T.liesOn_of_mem_seqTests hx₂) hw.1
    rw [show x₁ + x₂ + (d + (z + w)) = d + ((x₁ + z) + (x₂ + w)) by abel,
      execute_add_of_noLiteralOn _ _ (hd.1.noLiteralOn _),
      execute_union _ _ _ _ (Finset.disjoint_coe.2 hk₁Δ) h₁ h₂, add_left_comm,
      hd.2 _ hc (T.meet_seqTests hΔ w hw x₂ hx₂), add_zero]
    exact hz.2.2 F k₁ hk₁ x₁ hx₁
  · rw [T.seqTests_perm hk', T.seqTests_append] at hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    rw [Sequent.leaves_perm hk', Sequent.leaves_append, Finset.coe_union]
    have hΓk₂ : Disjoint (Sequent.leaves Γ) (Sequent.leaves k₂) :=
      (disjoint_of_perm_cons hk₂ hdisj).2
    have h₁ : NoLiteralOn (x₁ + z) ↑(Sequent.leaves k₂) :=
      (T.noLiteralOn_of_mem_seqTests hx₁ hΓk₂).add (T.noLiteralOn_of_mem_seqPoints hz hΓk₂)
    have h₂ : NoLiteralOn (x₂ + w) ↑(Sequent.leaves Γ) :=
      (T.noLiteralOn_of_mem_seqTests hx₂ hΓk₂.symm).add
        (T.noLiteralOn_of_mem_seqPoints hw hdisj.symm)
    have hc := isScalar_execute_add (T.liesOn_of_mem_seqTests hx₁) hz.1
    rw [show x₁ + x₂ + (d + (z + w)) = d + ((x₁ + z) + (x₂ + w)) by abel,
      execute_add_of_noLiteralOn _ _ (hd.1.noLiteralOn _),
      execute_union _ _ _ _ (Finset.disjoint_coe.2 hΓk₂) h₁ h₂, ← add_assoc,
      hd.2 _ hc (T.meet_seqTests hΓ z hz x₁ hx₁), zero_add]
    exact hw.2.2 F k₂ hk₂ x₂ hx₂

/-! ## Proofs give points -/

/-- **The series of a proof is a point of its conclusion** (Paper III at main 556a49f3, Theorem
8.20 (LOG-460), items (1) and (3), for unit-free multiplicative linear logic with the binary mix
rule), in every interpretation by slack types with the snake property: for a proof with linking
`π` and `m` binary mix rules, of a sequent with distinct leaves, the series `m · d + λ_π`, where
`d` is a mix scalar of the focus when `m > 0`. Over `Kar(Cfg)` this is `λ^{-m} e^π`. -/
theorem mixSeries_mem_seqPoints {T : SlackInterpretation q s} (hT : T.Snake atom) {d : Ser}
    {m : ℕ} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : CountedProofLinking atom s m Γ L) (hd : 0 < m → IsMixScalar q d)
    (hΓ : Sequent.DistinctLeaves Γ) : m • d + (linkSeries L : Ser) ∈ T.seqPoints Γ := by
  induction h with
  | @axiomRule i j hi hj hij =>
    rw [zero_nsmul, zero_add]
    refine wire_mem_seqPoints hT hi hj hij fun hij' => ?_
    obtain ⟨-, hd', -⟩ := Sequent.distinctLeaves_cons.1 hΓ
    simp only [Formula.leaves, Sequent.leaves_cons, Sequent.leaves_nil, Finset.union_empty,
      Finset.disjoint_singleton] at hd'
    exact hd' hij'.symm
  | par _ ih => exact T.mem_seqPoints_par hΓ (ih hd (Sequent.distinctLeaves_cons_cons_of_par hΓ))
  | @tensor m m' G H Γ Δ L L' h₁ h₂ ih ih' =>
    obtain ⟨hD₁, hD₂, hdisj⟩ := Sequent.distinctLeaves_of_tensor hΓ
    rw [linkSeries_union (h₁.proofLinking.disjoint_of_disjoint_leaves h₂.proofLinking hdisj),
      add_nsmul, show m • d + m' • d + (linkSeries L + linkSeries L') =
        (m • d + linkSeries L) + (m' • d + linkSeries L') by abel]
    exact T.add_mem_seqPoints_tensor hΓ (ih (fun _ => hd (by omega)) hD₁)
      (ih' (fun _ => hd (by omega)) hD₂)
  | exchange hp _ ih =>
    rw [← T.seqPoints_perm hp]
    exact ih hd (hΓ.perm hp.symm)
  | @mix m m' Γ Δ L L' h₁ h₂ ih ih' =>
    obtain ⟨hΓ', hΔ', hdisj⟩ := Sequent.distinctLeaves_append.1 hΓ
    have hd' := hd (by omega)
    rw [linkSeries_union (h₁.proofLinking.disjoint_of_disjoint_leaves h₂.proofLinking hdisj),
      add_nsmul, add_nsmul, one_nsmul, show m • d + m' • d + d + (linkSeries L + linkSeries L') =
        d + ((m • d + linkSeries L) + (m' • d + linkSeries L')) by abel]
    exact T.mix_mem_seqPoints hd' hΓ (ih (fun _ => hd') hΓ') (ih' (fun _ => hd') hΔ')

/-- **The series of a proof without mix is a point of its conclusion** (Paper III at main
556a49f3, Theorem 8.20 (LOG-460), item (1), for unit-free multiplicative linear logic), at every
focus, in every interpretation by slack types with the snake property. -/
theorem linkSeries_mem_seqPoints {T : SlackInterpretation q s} (hT : T.Snake atom)
    {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)} (h : ProofLinking atom s false Γ L)
    (hΓ : Sequent.DistinctLeaves Γ) : (linkSeries L : Ser) ∈ T.seqPoints Γ := by
  obtain ⟨m, hm, h0⟩ := h.exists_counted
  obtain rfl := h0 rfl
  have h' := mixSeries_mem_seqPoints hT (d := 0) hm (fun h => absurd h (lt_irrefl 0)) hΓ
  rwa [zero_nsmul, zero_add] at h'

end SlackInterpretation

/-- **Proof nets are uniform in slack types** (Paper III at main 556a49f3, Theorem 8.29
(LOG-468), the inclusion "the series of the proof nets are uniform points" of items (1) and (2),
through Theorem 8.20(1) (LOG-460) and sequentialization, `IsProofNet.countedProofLinking`): at
every focus, the empty one included, for a class of interpretations with the snake property. -/
theorem IsProofNet.linkSeries_mem_slackUniformPoints {I : Set (SlackInterpretation q s)}
    (hI : ∀ T ∈ I, T.Snake atom) {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsProofNet atom s F L) : (linkSeries L : Ser) ∈ slackUniformPoints I [F] := fun T hT => by
  have h' := SlackInterpretation.mixSeries_mem_seqPoints (hI T hT) (d := 0)
    h.countedProofLinking (fun h => absurd h (lt_irrefl 0)) (distinctLeaves_singleton h.1)
  rwa [zero_nsmul, zero_add] at h'

/-- **Mix nets are uniform in slack types, scaled** (Paper III at main 556a49f3, Theorem 8.29
(LOG-468), the inclusion "the series `λ^{1 - χ} e^π` of the mix nets are uniform points" of item
(3), through Theorem 8.20(3) (LOG-460) and Fleury and Retoré's theorem,
`IsMixNet.exists_countedProofLinking`): for a mix scalar `d` and a mix net `π` of a formula with
`t` tensors, `(|π| - t - 1) · d + λ_π` is a uniform point, for a class of interpretations with
the snake property. Its proofs use `|π| - t - 1 = χ - 1` binary mix rules
(`CountedProofLinking.card_eq`), where `χ = |π| - t`. -/
theorem IsMixNet.mixSeries_mem_slackUniformPoints {I : Set (SlackInterpretation q s)}
    (hI : ∀ T ∈ I, T.Snake atom) {d : Ser} (hd : IsMixScalar q d) {F : Formula Sym}
    {L : Finset (Sym × Sym)} (h : IsMixNet atom s F L) :
    (L.card - F.tensors - 1) • d + (linkSeries L : Ser) ∈ slackUniformPoints I [F] :=
  fun T hT => by
  obtain ⟨m, hm⟩ := h.exists_countedProofLinking
  have hcard := hm.card_eq (distinctLeaves_singleton h.1)
  have hm' : L.card - F.tensors - 1 = m := by
    simp only [Sequent.tensors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hcard
    omega
  rw [hm']
  exact SlackInterpretation.mixSeries_mem_seqPoints (hI T hT) hm (fun _ => hd)
    (distinctLeaves_singleton h.1)

/-! ## The cut rule -/

/-- The signs `s` with those on `X` flipped. -/
def flipSignsOn (s : Sym → Sign) (X : Finset Sym) : Sym → Sign :=
  fun a => if a ∈ X then (s a).flip else s a

theorem flipSignsOn_of_mem {s : Sym → Sign} {X : Finset Sym} {a : Sym} (ha : a ∈ X) :
    flipSignsOn s X a = flipSigns s a :=
  ite_eq_left ha

theorem flipSignsOn_of_not_mem {s : Sym → Sign} {X : Finset Sym} {a : Sym} (ha : a ∉ X) :
    flipSignsOn s X a = s a :=
  ite_eq_right ha

omit [DecidableEq Sym] in
/-- The maps between two interfaces depend on the signs only there. -/
theorem mapsOn_congr {t t' : Sym → Sign} {P Q : Set Sym} (h : ∀ a ∈ P ∪ Q, t a = t' a)
    (U V' V U' : Set Ser) : mapsOn t P Q U V' V U' = mapsOn t' P Q U V' V U' := by
  ext z
  exact and_congr (liesOn_congr h) Iff.rfl

namespace SlackInterpretation

variable (T : SlackInterpretation q s)

/-- **The interpretation seen from the other premise of a cut**: on the symbols of `X`, the
signs flipped and each leaf given the dual of its type, its tests as points and its points as
tests (in Paper III, a leaf `α` of the cut formula `A` becomes the leaf `α*` of `A*`, whose type
is the dual of that of `α`). -/
def flipOn (X : Finset Sym) : SlackInterpretation q (flipSignsOn s X) where
  leafPoints a := if a ∈ X then T.leafTests a else T.leafPoints a
  leafTests a := if a ∈ X then T.leafPoints a else T.leafTests a
  liesOn_leafPoints a u hu := by
    by_cases ha : a ∈ X
    · rw [ite_eq_left ha] at hu
      refine (liesOn_congr fun b hb => ?_).1 (T.liesOn_leafTests a u hu)
      rw [Set.mem_singleton_iff.1 hb, flipSignsOn_of_mem ha]
    · rw [ite_eq_right ha] at hu
      refine (liesOn_congr fun b hb => ?_).1 (T.liesOn_leafPoints a u hu)
      rw [Set.mem_singleton_iff.1 hb, flipSignsOn_of_not_mem ha]
  liesOn_leafTests a x hx := by
    by_cases ha : a ∈ X
    · rw [ite_eq_left ha] at hx
      refine (liesOn_congr fun b hb => ?_).1 (T.liesOn_leafPoints a x hx)
      rw [Set.mem_singleton_iff.1 hb, flipSigns, flipSignsOn_of_mem ha, flipSigns,
        Sign.flip_flip]
    · rw [ite_eq_right ha] at hx
      refine (liesOn_congr fun b hb => ?_).1 (T.liesOn_leafTests a x hx)
      rw [Set.mem_singleton_iff.1 hb, flipSigns, flipSigns, flipSignsOn_of_not_mem ha]
  meet_leaf a u hu x hx := by
    by_cases ha : a ∈ X
    · rw [ite_eq_left ha] at hu hx
      rw [add_comm]
      exact T.meet_leaf a x hx u hu
    · rw [ite_eq_right ha] at hu hx
      exact T.meet_leaf a u hu x hx

/-- **Off the flipped symbols the types are unchanged.** -/
theorem flipOn_type_of_disjoint (X : Finset Sym) :
    ∀ F : Formula Sym, Disjoint F.leaves X → (T.flipOn X).type F = T.type F
  | .leaf a, h => by
    have ha : a ∉ X := Finset.disjoint_singleton_left.1 h
    simp only [type, flipOn, ite_eq_right ha]
  | .tensor G H, h => by
    rw [Formula.leaves, Finset.disjoint_union_left] at h
    have hG := flipOn_type_of_disjoint X G h.1
    have hH := flipOn_type_of_disjoint X H h.2
    simp only [type, hG, hH]
    refine Prod.ext rfl (mapsOn_congr (fun a ha => ?_) _ _ _ _)
    have ha' : a ∉ X := by
      rcases ha with ha | ha
      · exact Finset.disjoint_left.1 h.1 (Finset.mem_coe.1 ha)
      · exact Finset.disjoint_left.1 h.2 (Finset.mem_coe.1 ha)
    simp only [flipSigns, flipSignsOn_of_not_mem ha']
  | .par G H, h => by
    rw [Formula.leaves, Finset.disjoint_union_left] at h
    have hG := flipOn_type_of_disjoint X G h.1
    have hH := flipOn_type_of_disjoint X H h.2
    simp only [type, hG, hH]
    refine Prod.ext (mapsOn_congr (fun a ha => ?_) _ _ _ _) rfl
    have ha' : a ∉ X := by
      rcases ha with ha | ha
      · exact Finset.disjoint_left.1 h.1 (Finset.mem_coe.1 ha)
      · exact Finset.disjoint_left.1 h.2 (Finset.mem_coe.1 ha)
    exact flipSignsOn_of_not_mem ha'

theorem flipOn_points_of_disjoint (X : Finset Sym) {F : Formula Sym}
    (h : Disjoint F.leaves X) : (T.flipOn X).points F = T.points F := by
  rw [points, points, T.flipOn_type_of_disjoint X F h]

theorem flipOn_tests_of_disjoint (X : Finset Sym) {F : Formula Sym}
    (h : Disjoint F.leaves X) : (T.flipOn X).tests F = T.tests F := by
  rw [tests, tests, T.flipOn_type_of_disjoint X F h]

theorem flipOn_seqTests_of_disjoint (X : Finset Sym) :
    ∀ {Γ : List (Formula Sym)}, Disjoint (Sequent.leaves Γ) X →
      (T.flipOn X).seqTests Γ = T.seqTests Γ
  | [], _ => rfl
  | G :: Γ, h => by
    rw [Sequent.leaves_cons, Finset.disjoint_union_left] at h
    rw [seqTests_cons, seqTests_cons, T.flipOn_tests_of_disjoint X h.1,
      flipOn_seqTests_of_disjoint X h.2]

/-- **The points of the dual are the tests** (Paper III at main 556a49f3, Definition 8.13
(LOG-453), `A ⅋ B := (A* ⊗ B*)*`): with the signs of the leaves of a formula `F` flipped and its
leaves given the dual types, the points of `F*` are the tests of `F`, and its tests the points of
`F`. -/
theorem type_dual (X : Finset Sym) :
    ∀ F : Formula Sym, F.leaves ⊆ X →
      (T.flipOn X).type (Formula.dual F) = ((T.type F).2, (T.type F).1)
  | .leaf a, h => by
    have ha : a ∈ X := h (Finset.mem_singleton_self a)
    simp only [Formula.dual, type, flipOn, ite_eq_left ha]
  | .tensor G H, h => by
    rw [Formula.leaves, Finset.union_subset_iff] at h
    have hG := type_dual X G h.1
    have hH := type_dual X H h.2
    simp only [Formula.dual, type, hG, hH, Formula.leaves_dual]
    refine Prod.ext (mapsOn_congr (fun a ha => ?_) _ _ _ _) rfl
    have ha' : a ∈ X := by
      rcases ha with ha | ha
      · exact h.1 (Finset.mem_coe.1 ha)
      · exact h.2 (Finset.mem_coe.1 ha)
    exact flipSignsOn_of_mem ha'
  | .par G H, h => by
    rw [Formula.leaves, Finset.union_subset_iff] at h
    have hG := type_dual X G h.1
    have hH := type_dual X H h.2
    simp only [Formula.dual, type, hG, hH, Formula.leaves_dual]
    refine Prod.ext rfl (mapsOn_congr (fun a ha => ?_) _ _ _ _)
    have ha' : a ∈ X := by
      rcases ha with ha | ha
      · exact h.1 (Finset.mem_coe.1 ha)
      · exact h.2 (Finset.mem_coe.1 ha)
    simp only [flipSigns, flipSignsOn_of_mem ha', Sign.flip_flip]

/-- The points of the dual of a formula, with the signs of its leaves flipped and their types
dualised, are the tests of the formula. -/
theorem points_dual (F : Formula Sym) :
    (T.flipOn F.leaves).points (Formula.dual F) = T.tests F := by
  rw [points, T.type_dual F.leaves F subset_rfl]
  rfl

/-- The tests of the dual of a formula, with the signs of its leaves flipped and their types
dualised, are the points of the formula. -/
theorem tests_dual (F : Formula Sym) :
    (T.flipOn F.leaves).tests (Formula.dual F) = T.points F := by
  rw [tests, T.type_dual F.leaves F subset_rfl]
  rfl

/-- **The cut rule** (Paper III at main 556a49f3, Theorem 8.20 (LOG-460): "No cut elimination is
used"): if `z` is a point of `A, Γ`, and `w` a point of `A*, Δ` in the interpretation seen from
the other premise (`flipOn`), then executing the leaves of `A` gives a point `(z + w)_A` of
`Γ, Δ`. At a formula of `Γ`, the tests of `Δ` and `w` give a point of `A*`, a test of `A`, which
`z` takes to a point of the formula, by staging; symmetrically at a formula of `Δ`; and for the
empty sequent a point meets a test of `A` in an accepted scalar. -/
theorem cut_mem_seqPoints {A : Formula Sym} {Γ Δ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (A :: (Γ ++ Δ))) {z w : Ser} (hz : z ∈ T.seqPoints (A :: Γ))
    (hw : w ∈ (T.flipOn A.leaves).seqPoints (Formula.dual A :: Δ)) :
    execute ↑A.leaves (z + w) ∈ T.seqPoints (Γ ++ Δ) := by
  obtain ⟨hA, hdisj, hΓΔ⟩ := Sequent.distinctLeaves_cons.1 hd
  obtain ⟨-, -, hΓΔ'⟩ := Sequent.distinctLeaves_append.1 hΓΔ
  rw [Sequent.leaves_append, Finset.disjoint_union_right] at hdisj
  obtain ⟨hAΓ, hAΔ⟩ := hdisj
  have hT := T.flipOn_seqTests_of_disjoint A.leaves hAΔ.symm
  refine ⟨fun a s' ha => ?_, fun h => ?_, fun F Δ' hp x hx => ?_⟩
  · obtain ⟨haA, ha⟩ := hasLiteral_execute ha
    rcases hasLiteral_add ha with ha | ha
    · obtain ⟨hm, hs⟩ := hz.1 a s' ha
      rw [Sequent.leaves_cons, Finset.coe_union] at hm
      refine ⟨?_, hs⟩
      rw [Sequent.leaves_append, Finset.coe_union]
      exact Or.inl (hm.resolve_left haA)
    · obtain ⟨hm, hs⟩ := hw.1 a s' ha
      rw [Sequent.leaves_cons, Finset.coe_union, Formula.leaves_dual] at hm
      refine ⟨?_, hs.trans (flipSignsOn_of_not_mem haA)⟩
      rw [Sequent.leaves_append, Finset.coe_union]
      exact Or.inr (hm.resolve_left haA)
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
    rw [T.seqPoints_singleton] at hz
    rw [(T.flipOn A.leaves).seqPoints_singleton, points_dual] at hw
    exact T.meet hA z hz w hw
  rcases perm_append_cons_cases hp with ⟨k₁, hk₁, hk'⟩ | ⟨k₂, hk₂, hk'⟩
  · rw [T.seqTests_perm hk', T.seqTests_append] at hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    rw [Sequent.leaves_perm hk']
    have hk₁A : Disjoint (Sequent.leaves k₁) A.leaves :=
      (disjoint_of_perm_cons hk₁ hAΓ).2.symm
    have hk₁Δ : Disjoint (Sequent.leaves k₁) (Sequent.leaves Δ) :=
      (disjoint_of_perm_cons hk₁ hΓΔ'.symm).2.symm
    have ht := (T.flipOn A.leaves).seqPoints_cons_cond hw x₂ (by rw [hT]; exact hx₂)
    rw [T.points_dual A] at ht
    have hF := hz.2.2 F (A :: k₁) ((hk₁.cons A).trans (List.Perm.swap _ _ _)) _
      ⟨_, ht, x₁, hx₁, rfl⟩
    have e₁ : NoLiteralOn (x₁ + x₂) ↑A.leaves :=
      (T.noLiteralOn_of_mem_seqTests hx₁ hk₁A).add
        (T.noLiteralOn_of_mem_seqTests hx₂ hAΔ.symm)
    have e₂ : NoLiteralOn (x₁ + z) ↑(Sequent.leaves Δ) :=
      (T.noLiteralOn_of_mem_seqTests hx₁ hk₁Δ).add
        (T.noLiteralOn_of_mem_seqPoints hz (Finset.disjoint_union_left.2 ⟨hAΔ, hΓΔ'⟩))
    rw [add_comm (x₁ + x₂), execute_add_execute _ _ _ _ e₁]
    rw [add_assoc, execute_add_execute _ _ _ _ e₂] at hF
    convert hF using 2
    · ext a
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Sequent.leaves_append,
        Sequent.leaves_cons]
      tauto
    · abel
  · rw [T.seqTests_perm hk', T.seqTests_append] at hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    rw [Sequent.leaves_perm hk']
    have hk₂A : Disjoint (Sequent.leaves k₂) A.leaves :=
      (disjoint_of_perm_cons hk₂ hAΔ).2.symm
    have hk₂Γ : Disjoint (Sequent.leaves k₂) (Sequent.leaves Γ) :=
      (disjoint_of_perm_cons hk₂ hΓΔ').2.symm
    have hFA : Disjoint F.leaves A.leaves :=
      (disjoint_of_perm_cons hk₂ hAΔ).1.symm
    have ht := T.seqPoints_cons_cond hz x₁ hx₁
    rw [← T.tests_dual A] at ht
    have hT₂ := T.flipOn_seqTests_of_disjoint A.leaves hk₂A
    have hF := hw.2.2 F (Formula.dual A :: k₂) ((hk₂.cons _).trans (List.Perm.swap _ _ _)) _
      ⟨_, ht, x₂, (by rw [hT₂]; exact hx₂ : x₂ ∈ (T.flipOn A.leaves).seqTests k₂), rfl⟩
    rw [T.flipOn_points_of_disjoint A.leaves hFA] at hF
    have e₁ : NoLiteralOn (x₁ + x₂) ↑A.leaves :=
      (T.noLiteralOn_of_mem_seqTests hx₁ hAΓ.symm).add
        (T.noLiteralOn_of_mem_seqTests hx₂ hk₂A)
    have e₂ : NoLiteralOn (x₂ + w) ↑(Sequent.leaves Γ) :=
      (T.noLiteralOn_of_mem_seqTests hx₂ hk₂Γ).add
        ((T.flipOn A.leaves).noLiteralOn_of_mem_seqPoints hw (by
          rw [Sequent.leaves_cons, Formula.leaves_dual]
          exact Finset.disjoint_union_left.2 ⟨hAΓ, hΓΔ'.symm⟩))
    rw [add_comm (x₁ + x₂), execute_add_execute _ _ _ _ e₁]
    rw [add_assoc, execute_add_execute _ _ _ _ e₂] at hF
    convert hF using 2
    · ext a
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Sequent.leaves_append,
        Sequent.leaves_cons, Formula.leaves_dual]
      tauto
    · abel

end SlackInterpretation

end Contraction.UniformPoints
