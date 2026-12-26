import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.GroundTests
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.FreeLiteralTypes

/-!
# Ground types of atoms over `Kar(Cfg)`, and step (S2) of the converse of Theorem 8.29(3)

Paper III (Logic) at main 67ceca11, the proof of Theorem 8.29 (LOG-468), item (3) at `=[ ]`,
`app-proofs-configurations.tex`, in one set of symbols, in the model of `ProductModel.lean`:
"`P_0 := ({e^{[a^+(c_0)]}}, {T})`, `P_1 := ({P}, {e^{-1} e^{[a^-(c_0)]}})`" and step (S2): "Read
one atom `γ` as `P_0` and the others as `P_f`. The tests `e^{[a^+(c_0)]}` at the negative leaves of
`γ` outside `b` bind their variables to `c_0`, all matchings stay solvable, and the target of (B2)
has `c_0` exactly at the positive leaves of `γ` in `b`; so (a) every positive literal of `γ` in `b`
shares its variable with a negative literal of `γ` outside `b`, and (b) no other literal in `b`
does. `P_1` gives the duals (a') and (b')."

* **Ground types** (`groundSide`, `groundType`, `side_groundType`): the type `Gr_t(U)` on `o`
  whose series of the sign `t` are `w_t e^{[o^t(u)]}` for the arguments `u ∈ U` (`typeSeries`,
  from `FreeLiteralTypes.lean`), and whose series of the other sign are the free series. For a
  closed term `c`, `Gr_+({c})` is the paper's `P_0` and `Gr_-({c})` its `P_1`; with `U = {c, y}`,
  each leaf of the other sign may be tested by the ground or by the free series. Each meets the
  free series of the other sign in `[ ]` (`expect_typeSeries_mul_freeSeries_flip`, from
  `FreeLiteralTypes.lean`), so these are types at every focus that accepts `[ ]`.
* **The ground interpretation** (`groundInterpretation`, `Allowed`,
  `mem_leafPoints_groundInterpretation`, `mem_leafTests_groundInterpretation`): the atom `γ` read
  as `Gr_t(U)`, the others as `P_f`; the series of a leaf are those of its allowed arguments.
* **Normal families** (`NormalFamily`, `exists_normalFamily`, `NormalFamily.injOn_of_mem_blocks`):
  by (S1) (`FreeLiteralTypes.lean`), every configuration of nonzero weight of a uniform point is
  the configuration of lone literals `(a k)^{s (a k)}(y_{x k})` at leaves, and the literals at the
  leaves of one block of a switching have distinct variables. A literal is *wired* to a set of
  leaves when it shares its variable with a literal there (`NormalFamily.Wired`).
* **The composite at a block** (`expect_ofFamily_mul_prod_tests`, `exists_wired_iff`): testing
  the leaves outside a block `b` by ground series on a set `Q` and by free series elsewhere deletes
  their literals and binds the variables of those on `Q` to `c`
  (`CfgSeries.expect_ofFamily_mul_prod_exp_ground`), when these have distinct variables; by (B2)
  of Lemma BT the result is a product of leaf points of `b`, one choice of arguments for all
  configurations. So, in each configuration whose literals at the leaves of `Q` have distinct
  variables, a literal in `b` is wired to `Q` exactly when the argument chosen at its leaf is
  `c`. The tests are chosen at the leaves of the sequent only, as in the paper.
* **(S2), one leaf** (`NormalFamily.injOn_leaf`, `exists_wired_leaf_iff`,
  `atom_eq_and_sign_eq_of_wired`): the atom of a leaf `q₀` outside `b` read as `Gr_t({c, y})`,
  `t` the other sign, `q₀` tested by the ground series and the other leaves by the free ones; by
  (S1) the literals at `q₀` have distinct variables. A literal in `b` that shares its variable
  with a literal at `q₀` is of the atom of `q₀` with the other sign: the paper's (b) and (b').
* **One sign, distinct variables** (`NormalFamily.eq_of_sign_eq`): two literals of one sign that
  share their variable are one literal, by (S1) in a block of the leftmost switching, and by the
  one-leaf step across blocks.
* **(S2), all leaves** (`NormalFamily.exists_partner`, `NormalFamily.eq_or_eq_of_x_eq`,
  `NormalFamily.exists_partner_unique`): the atom of a literal in `b` read as `Gr_t({c})`, `t` its
  sign, its leaves of the other sign outside `b` tested by the ground series, whose literals have
  distinct variables by the previous step: the literal shares its variable with a literal of its
  atom and the other sign outside `b`, the paper's (a) and (a'). So each variable occurs in
  exactly two literals, of one atom and dual signs.
* **(S2), the end** (`NormalFamily.notMem_of_x_eq`, `NormalFamily.exists_eq_prod_wires`,
  `exists_eq_prod_wires`): by (S1), the two literals of a variable lie at leaves in different
  blocks of every switching; so every configuration of nonzero weight of a uniform point is a
  product of wires `[a⁺(y), b⁻(y)]` (`CfgWires.wireConfiguration`), one for each variable, between
  leaves of one atom in different blocks of every switching: for each normal family, the wires of
  its positive literals and their partners, by the products of families of pairs of
  `Cfg/GroundTests.lean` (`Configuration.ofFamily_eq_prod_pairs`, `CfgWires.mk_wire_var`).
* **Toward step (S3)** (`exists_wiredLeaves`): for a block `b` of a switching and a leaf `q₀`
  outside it, the leaves of `b` whose literals are wired to `q₀` form one set, the same in every
  configuration: all literals at such a leaf are wired to `q₀`, in every configuration, or none
  is. With `NormalFamily.exists_partner` and `NormalFamily.eq_or_eq_of_x_eq`, all literals at a
  leaf of `b` go to one leaf, the first step of the paper's (S3), which `WireLinkings.lean`
  proves.

The paper tests all leaves of `γ` of one sign outside `b` at once, by `P_0` or `P_1`, and counts
the matchings of the ground tests without asking for distinct variables. Here the composite of
the ground tests is computed for distinct variables at the tested leaves only
(`CfgSeries.expect_ofFamily_mul_prod_exp_ground`), so (b) and (b') come first, from one tested
leaf, whose variables are distinct by (S1), with `γ` read as `Gr_t({c, y})` so that the other
leaves may keep the free tests; distinct variables of one sign follow, and then (a) and (a') with
all leaves tested. The one-leaf step also gives the all-or-none choice with which the paper's
step (S3) begins (`exists_wiredLeaves`), with one constant instead of the labels `κ` of `P_2` and
`P_2'`. The constant is any closed term in the sequent's own symbols, `.symbol o` here; no new
symbol is needed. The declarations are in the namespace `CfgMixNets` of the converse of
Theorem 8.29(3).

Package declarations used: `CfgSeries.AtomType`, `CfgSeries.AtomType.side`,
`CfgSeries.AtomType.leaf`, `CfgSeries.slackInterpretation`, `CfgSeries.slackInterpretations` (from
`SlackInterpretations.lean`); `CfgSeries.execute_eq` (from `ProductModel.lean`);
`UniformPoints.SlackInterpretation.execute_sum_add_mem_sum_leafPoints_of_mem_seqPoints` (from
`UniformPoints/SlackBlockTests.lean`); `UniformPoints.SlackInterpretation.seqPoints`,
`UniformPoints.slackUniformPoints` (from `UniformPoints/Slack.lean`);
`UniformPoints.OneSetExecution.execute` (from `UniformPoints/Execution.lean`); `freeWeight`,
`freeWeight_ne_zero`, `typeSeries`, `freeSeries`, `typeSeries_var`, `hasLiteral_typeSeries`,
`expect_typeSeries_mul_freeSeries_flip`, `relabel_swap_typeSeries`, `freeType`,
`mem_leaf_freeType`, `freeInterpretation`, `mem_seqPoints_freeInterpretation`,
`exists_deleteOn_eq_prod_pow`, `deleteOn_univ_eq_one`, `exists_mem_blocks_leftmost` (from
`Lists/AtOne/Cfg/Logic/FreeLiteralTypes.lean`); `groundSubst`, `groundSubst_of_mem`,
`groundSubst_of_not_mem`, `CfgLiterals.items_of_ofFamily_eq_prod_literalOf`,
`Configuration.deleteOn_ofFamily`, `CfgSeries.expect_ofFamily_mul_prod_exp_ground`,
`CfgSeries.expect_mul_apply_ne_zero`, `Configuration.ofFamily_eq_prod_pairs`, `CfgWires.mk_wire_var`
(from `Lists/AtOne/Cfg/GroundTests.lean`); `CfgWires.wireConfiguration` (from
`Lists/AtOne/Cfg/Wires.lean`); `CfgLiterals.literalOf`, `CfgLiterals.literalOf_var`,
`CfgLiterals.literalConfiguration`, `CfgSeries.expect_single_mul_prod_exp_literal`,
`CfgSeries.supportedOn_exp_literal`, `CfgSeries.supportedOn_prod_exp_single` (from
`Lists/AtOne/Cfg/LiteralTests.lean`); `Configuration.mk`, `Configuration.ofFamily`,
`Configuration.ofFamily_eq_of_equiv`, `Configuration.exists_ofFamily`, `Configuration.MVarOf`,
`Configuration.Free`, `Configuration.free_iff_heads`, `Configuration.free_mul`,
`Configuration.free_one`, `Term.subst_eq_self` (from `Lists/ConfigurationAlgebra/` and
`Lists/AtOne/`); `CfgSeries.exp`, `CfgSeries.single`, `CfgSeries.smul_apply`, `CfgSeries.smul_mul'`,
`CfgSeries.SupportedOn`, `CfgSeries.SupportedOn.prod` (from `Lists/AtOne/Cfg/Product.lean`);
`Configuration.heads_ofFamily`, `CfgSeries.expect`, `CfgSeries.expect_expect`,
`CfgSeries.expect_smul`, `CfgSeries.expect_mul_of_supportedOn` (from
`Lists/AtOne/Cfg/Expectation.lean`); `Sequent.leaves`, `Sequent.DistinctLeaves` (from
`ProofNets/Linkings.lean`); `Sequent.par`, `Sequent.leaves_par` (from
`ProofNets/ParInversion.lean`). Core declarations used: `Sign`, `Sign.flip`, `Sign.flip_flip`,
`Sign.flip_ne`, `Sign.ne_iff_eq_flip`, `Term`, `Term.vars`, `Term.subst_var`, `Literal`, `Item`,
`Item.vars`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open UniformPoints (SlackInterpretation slackUniformPoints)
open scoped ENNReal Pointwise

universe u w

namespace CfgMixNets

variable {Sym : Type u}

/-! ## Ground types -/

/-- The series of the sign `t'` of the ground type `Gr_t(U)` on `o`: those of the arguments of
`U` for `t' = t`, and the free series for the other sign. -/
def groundSide (o : Sym) (t : Sign) (U : Set (Term Sym)) (t' : Sign) : Set (CfgSeries Sym) :=
  {σ | ∃ u, σ = typeSeries o t' u ∧ (t' = t → u ∈ U) ∧ (t' ≠ t → u = .var 0)}

/-- **The ground type** `Gr_t(U)` on `o`, at a focus `q` that accepts `[ ]`: the series of the
sign `t` are `w_t e^{[o^t(u)]}` for `u ∈ U`, those of the other sign the free series. -/
noncomputable def groundType (q : CfgSeries Sym → Prop) (hq : q 1) (o : Sym) (t : Sign)
    (U : Set (Term Sym)) : CfgSeries.AtomType q o where
  points := groundSide o t U .pos
  tests := groundSide o t U .neg
  hasLiteral_points σ hσ _ _ h := by
    obtain ⟨u, rfl, -⟩ := hσ
    exact hasLiteral_typeSeries h
  hasLiteral_tests σ hσ _ _ h := by
    obtain ⟨u, rfl, -⟩ := hσ
    exact hasLiteral_typeSeries h
  meet σ hσ τ hτ := by
    obtain ⟨u, rfl, -, hu⟩ := hσ
    obtain ⟨u', rfl, -, hu'⟩ := hτ
    cases t with
    | pos =>
      rw [hu' (by decide)]
      show q (CfgSeries.expect {o} (typeSeries o .pos u * freeSeries o Sign.pos.flip))
      rw [expect_typeSeries_mul_freeSeries_flip]
      exact hq
    | neg =>
      rw [hu (by decide), mul_comm]
      show q (CfgSeries.expect {o} (typeSeries o .neg u' * freeSeries o Sign.neg.flip))
      rw [expect_typeSeries_mul_freeSeries_flip]
      exact hq

/-- The series of the sign `t'` of the ground type are those of `groundSide`. -/
theorem side_groundType (q : CfgSeries Sym → Prop) (hq : q 1) (o : Sym) (t : Sign)
    (U : Set (Term Sym)) (t' : Sign) :
    (groundType q hq o t U).side t' = groundSide o t U t' := by
  cases t' <;> rfl

/-! ## Normal families -/

/-- **A normal family** of a configuration `K` on the leaves `X`: `K` is the configuration of the
lone literals `(a k)^{s (a k)}(y_{x k})` at leaves `a k ∈ X`, with the signs of the leaves. -/
structure NormalFamily (s : Sym → Sign) (X : Finset Sym) (K : Configuration Sym) where
  /-- The number of literals. -/
  n : ℕ
  /-- The leaf of each literal. -/
  a : Fin n → Sym
  /-- The variable of each literal. -/
  x : Fin n → ℕ
  mem : ∀ k, a k ∈ X
  ofFamily_eq : Configuration.ofFamily (fun k => Item.literal ⟨s (a k), a k, .var (x k)⟩) = K

/-- The literal `k` of a normal family is *wired* to the set of leaves `Q` when it shares its
variable with a literal at a leaf of `Q`. -/
def NormalFamily.Wired {s : Sym → Sign} {X : Finset Sym} {K : Configuration Sym}
    (N : NormalFamily s X K) (k : Fin N.n) (Q : Set Sym) : Prop :=
  ∃ k', N.a k' ∈ Q ∧ N.x k' = N.x k

/-! ## The ground interpretation -/

variable [DecidableEq Sym] {Atom : Type w}

/-- The leaf `l` with the sign `t'` may carry the argument `u` in the ground interpretation of `γ`
by `Gr_t(U)`: an argument of `U` at the leaves of `γ` for `t' = t`, and `y` elsewhere. -/
def Allowed (atom : Sym → Atom) (γ : Atom) (t : Sign) (U : Set (Term Sym)) (l : Sym)
    (t' : Sign) (u : Term Sym) : Prop :=
  (atom l = γ ∧ t' = t → u ∈ U) ∧ (¬(atom l = γ ∧ t' = t) → u = .var 0)

open Classical in
/-- **The ground interpretation**: the atom `γ` read as the ground type `Gr_t(U)`, the other atoms
as `P_f`. -/
noncomputable def groundInterpretation (q : CfgSeries Sym → Prop) (hq : q 1) (s : Sym → Sign)
    (o : Sym) (atom : Sym → Atom) (γ : Atom) (t : Sign) (U : Set (Term Sym)) :
    SlackInterpretation (fun σ : Additive (CfgSeries Sym) => q (Additive.toMul σ)) s :=
  CfgSeries.slackInterpretation q s o atom fun α =>
    if α = γ then groundType q hq o t U else freeType q hq o

variable {q : CfgSeries Sym → Prop} {hq : q 1} {s : Sym → Sign} {o : Sym} {atom : Sym → Atom}
  {γ : Atom} {t : Sign} {U : Set (Term Sym)}

/-- The ground interpretation is one of the interpretations of Definition 8.17. -/
theorem groundInterpretation_mem :
    groundInterpretation q hq s o atom γ t U ∈ CfgSeries.slackInterpretations q s o atom :=
  ⟨_, rfl⟩

/-- The series of the ground type at the leaf `l` with the sign `t'`: those at `l` of the
arguments of `U` for `t' = t`, and the free series for the other sign. -/
theorem mem_leaf_groundType {l : Sym} {t' : Sign} {v : Additive (CfgSeries Sym)} :
    v ∈ (groundType q hq o t U).leaf l t' ↔
      ∃ u, v = Additive.ofMul (typeSeries l t' u) ∧ (t' = t → u ∈ U) ∧ (t' ≠ t → u = .var 0) := by
  rw [CfgSeries.AtomType.leaf, side_groundType]
  constructor
  · rintro ⟨σ, ⟨u, rfl, hu⟩, rfl⟩
    exact ⟨u, congrArg Additive.ofMul (relabel_swap_typeSeries o l t' u), hu⟩
  · rintro ⟨u, rfl, hu⟩
    exact ⟨typeSeries o t' u, ⟨u, rfl, hu⟩,
      congrArg Additive.ofMul (relabel_swap_typeSeries o l t' u)⟩

open Classical in
/-- The series at the leaf `l` with the sign `t'` of the type of its atom in the ground
interpretation: those at `l` of its allowed arguments. -/
theorem mem_leaf_ground {l : Sym} {t' : Sign} {v : Additive (CfgSeries Sym)} :
    v ∈ (if atom l = γ then groundType q hq o t U else freeType q hq o).leaf l t' ↔
      ∃ u, v = Additive.ofMul (typeSeries l t' u) ∧ Allowed atom γ t U l t' u := by
  by_cases h : atom l = γ
  · rw [ite_eq_left h, mem_leaf_groundType]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun h' => h₁ h'.2, fun h' => h₂ fun h'' => h' ⟨h, h''⟩⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun h' => h₁ ⟨h, h'⟩, fun h' => h₂ fun h'' => h' h''.2⟩
  · rw [ite_eq_right h, mem_leaf_freeType]
    constructor
    · rintro rfl
      exact ⟨.var 0, rfl, fun h' => absurd h'.1 h, fun _ => rfl⟩
    · rintro ⟨u, rfl, -, hu⟩
      rw [hu fun h' => h h'.1, typeSeries_var]

/-- The points of the leaf `l` in the ground interpretation: the series of its allowed
arguments. -/
theorem mem_leafPoints_groundInterpretation {l : Sym} {v : Additive (CfgSeries Sym)} :
    v ∈ (groundInterpretation q hq s o atom γ t U).leafPoints l ↔
      ∃ u, v = Additive.ofMul (typeSeries l (s l) u) ∧ Allowed atom γ t U l (s l) u :=
  mem_leaf_ground

/-- The tests of the leaf `l` in the ground interpretation: the series of its allowed arguments,
of the other sign. -/
theorem mem_leafTests_groundInterpretation {l : Sym} {v : Additive (CfgSeries Sym)} :
    v ∈ (groundInterpretation q hq s o atom γ t U).leafTests l ↔
      ∃ u, v = Additive.ofMul (typeSeries l (s l).flip u) ∧
        Allowed atom γ t U l (s l).flip u :=
  mem_leaf_ground

omit [DecidableEq Sym] in
/-- A point and a test of one leaf in the ground interpretation meet in `[ ]`: at most one of the
two is ground. -/
theorem expect_typeSeries_mul_typeSeries_flip {l : Sym} {u u' : Term Sym}
    (hu : Allowed atom γ t U l (s l) u) (hu' : Allowed atom γ t U l (s l).flip u') :
    CfgSeries.expect {l} (typeSeries l (s l) u * typeSeries l (s l).flip u') = 1 := by
  by_cases h : atom l = γ ∧ s l = t
  · have h' : ¬(atom l = γ ∧ (s l).flip = t) := fun h' =>
      Sign.flip_ne (s l) (h'.2.trans h.2.symm)
    rw [hu'.2 h', typeSeries_var, expect_typeSeries_mul_freeSeries_flip]
  · rw [hu.2 h, typeSeries_var, mul_comm]
    have h' := expect_typeSeries_mul_freeSeries_flip l (s l).flip u'
    rwa [Sign.flip_flip] at h'

/-! ## Normal families of uniform points -/

/-- A literal at a leaf of `b` does not lie on the leaves outside `b`. -/
theorem not_isLiteralOn_sdiff {X b : Finset Sym} {t' : Sign} {l : Sym} {u : Term Sym}
    (hl : l ∈ b) : ¬IsLiteralOn (↑(X \ b) : Set Sym) (Item.literal ⟨t', l, u⟩) := fun h => by
  have h' : l ∈ (↑(X \ b) : Set Sym) := h
  rw [Finset.mem_coe, Finset.mem_sdiff] at h'
  exact h'.2 hl

/-- **Normal families exist**: by (S1), every configuration of nonzero weight of a point of
`G, Γ` in the interpretation by free types is the configuration of lone literals at leaves, with
the signs of the leaves. -/
theorem exists_normalFamily {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈ (freeInterpretation q hq s o atom).seqPoints (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) :
    Nonempty (NormalFamily s (Sequent.leaves (G :: Γ)) K) := by
  classical
  obtain ⟨n, e, he⟩ := Configuration.exists_ofFamily K
  have hlit : ∀ k, ∃ l y, l ∈ Sequent.leaves (G :: Γ) ∧ e k = .literal ⟨s l, l, .var y⟩ := by
    intro k
    have h1 := deleteOn_univ_eq_one hd hf hK
    rw [← he, Configuration.deleteOn_ofFamily] at h1
    have hk : IsLiteralOn Set.univ (e k) := by
      by_contra hk
      obtain ⟨l, hl, -⟩ := (CfgLiterals.items_of_ofFamily_eq_prod_literalOf (sg := s)
        (u := fun _ => .var 0) (n := fun _ => 0) (B := ∅) (fun _ _ => Or.inl rfl)
        (h1.trans Finset.prod_empty.symm)).1 ⟨k, hk⟩
      exact Finset.notMem_empty l hl
    obtain ⟨t', l, arg, hkl⟩ : ∃ t' l arg, e k = .literal ⟨t', l, arg⟩ := by
      cases hek : e k with
      | term _ =>
        rw [hek] at hk
        exact False.elim hk
      | literal lit => exact ⟨lit.sign, lit.symbol, lit.arg, rfl⟩
    have hhead : (t', l) ∈ K.heads := by
      rw [← he, Configuration.heads_ofFamily]
      exact ⟨k, by rw [hkl]; rfl⟩
    obtain ⟨hl, rfl⟩ := hf.1 l t' ⟨K, hK, hhead⟩
    have hl' : l ∈ (Sequent.par G Γ).leaves := by
      rw [Sequent.leaves_par]
      exact Finset.mem_coe.1 hl
    obtain ⟨b, hb, hlb⟩ := exists_mem_blocks_leftmost hl'
    obtain ⟨m, hm⟩ := exists_deleteOn_eq_prod_pow hd _ hb hf hK
    rw [← he, Configuration.deleteOn_ofFamily] at hm
    have hk' : ¬IsLiteralOn ↑(Sequent.leaves (G :: Γ) \ b) (e k) := by
      rw [hkl]
      exact not_isLiteralOn_sdiff hlb
    obtain ⟨l', -, y, hy⟩ := (CfgLiterals.items_of_ofFamily_eq_prod_literalOf (sg := s)
      (u := fun _ => .var 0) (n := m) (B := b) (fun _ _ => Or.inl rfl) hm).1 ⟨k, hk'⟩
    obtain ⟨-, -, harg⟩ := Literal.mk.inj (Item.literal.inj (hkl.symm.trans hy))
    rw [harg] at hkl
    exact ⟨l, y, Finset.mem_coe.1 hl, hkl⟩
  choose a x ha hax using hlit
  exact ⟨⟨n, a, x, ha, by rw [← he]; congr 1; funext k; exact (hax k).symm⟩⟩

/-- **(S1): distinct variables in a block**: in a normal family of a configuration of nonzero
weight of a point in the interpretation by free types, the literals at the leaves of one block of
a switching have distinct variables. -/
theorem NormalFamily.injOn_of_mem_blocks {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈ (freeInterpretation q hq s o atom).seqPoints (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) (N : NormalFamily s (Sequent.leaves (G :: Γ)) K)
    (w : Switching (Sequent.par G Γ)) {b : Finset Sym} (hb : b ∈ w.blocks) :
    Set.InjOn N.x {k | N.a k ∈ b} := by
  classical
  intro k hk k' hk' hxx
  obtain ⟨m, hm⟩ := exists_deleteOn_eq_prod_pow hd w hb hf hK
  rw [← N.ofFamily_eq, Configuration.deleteOn_ofFamily] at hm
  have hnot : ∀ j, N.a j ∈ b → ¬IsLiteralOn ↑(Sequent.leaves (G :: Γ) \ b)
      (Item.literal ⟨s (N.a j), N.a j, .var (N.x j)⟩ : Item Sym) :=
    fun _ hj => not_isLiteralOn_sdiff hj
  have h := (CfgLiterals.items_of_ofFamily_eq_prod_literalOf (sg := s) (u := fun _ => .var 0)
    (n := m) (B := b) (fun _ _ => Or.inl rfl) hm).2 ⟨k, hnot k hk⟩ ⟨k', hnot k' hk'⟩ (N.x k)
    (by simp [TranscendentalSyntax.Item.vars, Term.vars])
    (by simp [TranscendentalSyntax.Item.vars, Term.vars, hxx])
  exact congrArg Subtype.val h

/-! ## Testing the leaves outside a block -/

omit [DecidableEq Sym] in
/-- A closed term is no variable. -/
theorem ne_var_of_vars_eq_nil {c : Term Sym} (hc : c.vars = []) (y : ℕ) : c ≠ .var y := by
  rintro rfl
  simp [Term.vars] at hc

omit [DecidableEq Sym] in
/-- A literal whose symbol is not in `A` does not lie on `A`. -/
theorem not_isLiteralOn_of_not_mem {A : Set Sym} {t' : Sign} {l : Sym} {u : Term Sym}
    (hl : l ∉ A) : ¬IsLiteralOn A (Item.literal ⟨t', l, u⟩) :=
  hl

omit [DecidableEq Sym] in
/-- The literals of a family of literals at leaves, with the signs of the leaves, have the signs
of their leaves. -/
theorem sign_eq_of_mem_heads_ofFamily {ι : Type*} [Fintype ι] {e : ι → Sym} {v : ι → Term Sym}
    {s' : Sign} {l : Sym}
    (h : (s', l) ∈ (Configuration.ofFamily fun k => Item.literal ⟨s (e k), e k, v k⟩).heads) :
    s' = s l := by
  rw [Configuration.heads_ofFamily] at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
  rfl

/-- **Testing the leaves outside a block**, for one configuration: for lone literals at the leaves
of `X`, with distinct variables at the leaves of `Q ⊆ X \ b`, testing the leaves of `X \ b` by the
ground literals of the closed term `c` on `Q` and by the free literals elsewhere leaves the
literals at the leaves of `b`, with the variables that they share with the literals at `Q` bound
to `c`. -/
theorem expect_ofFamily_mul_prod_tests {X b Q : Finset Sym} (hQ : Q ⊆ X \ b) {c : Term Sym}
    (hc : c.vars = []) {n : ℕ} (a : Fin n → Sym) (x : Fin n → ℕ) (ha : ∀ k, a k ∈ X)
    (hx : Set.InjOn x {k | a k ∈ Q}) {u' : Sym → Term Sym}
    (hu' : ∀ l ∈ X \ b, u' l = if l ∈ Q then c else .var 0) :
    CfgSeries.expect ↑(X \ b)
        (CfgSeries.single (Configuration.ofFamily fun k =>
            Item.literal ⟨s (a k), a k, .var (x k)⟩) 1 *
          ∏ l ∈ X \ b,
            CfgSeries.exp (CfgSeries.single (CfgLiterals.literalOf (s l).flip l (u' l)) 1)) =
      CfgSeries.single (Configuration.ofFamily fun k : {k // a k ∈ b} =>
        Item.literal ⟨s (a k), a k, groundSubst c (x '' {k | a k ∈ Q}) (x k)⟩) 1 := by
  have hprod : ∏ l ∈ X \ b,
        CfgSeries.exp (CfgSeries.single (CfgLiterals.literalOf (s l).flip l (u' l)) 1) =
      (∏ l ∈ (X \ b) \ Q,
        CfgSeries.exp (CfgSeries.single (CfgLiterals.literalConfiguration (s l).flip l) 1)) *
      ∏ l ∈ Q, CfgSeries.exp (CfgSeries.single (CfgLiterals.literalOf (s l).flip l c) 1) := by
    rw [← Finset.prod_sdiff hQ]
    congr 1
    · refine Finset.prod_congr rfl fun l hl => ?_
      rw [hu' l (Finset.mem_sdiff.1 hl).1, ite_eq_right (Finset.mem_sdiff.1 hl).2,
        CfgLiterals.literalOf_var]
    · refine Finset.prod_congr rfl fun l hl => ?_
      rw [hu' l (hQ hl), ite_eq_left hl]
  have hcoe : (↑(X \ b) : Set Sym) = ↑Q ∪ ↑((X \ b) \ Q) := by
    rw [← Finset.coe_union, Finset.union_sdiff_of_subset hQ]
  have hfree : (∏ l ∈ (X \ b) \ Q, CfgSeries.exp (CfgSeries.single
      (CfgLiterals.literalConfiguration (s l).flip l) 1)).SupportedOn
        (Configuration.Free ↑Q) := by
    refine CfgSeries.SupportedOn.prod (fun K K' hK hK' => Configuration.free_mul.2 ⟨hK, hK'⟩)
      (Configuration.free_one _) _ fun l hl => ?_
    refine (CfgSeries.supportedOn_exp_literal _ l).mono fun E hE => ?_
    rw [Configuration.free_iff_heads]
    intro p hp hpQ
    rw [Set.mem_singleton_iff.1 (hE hp)] at hpQ
    exact (Finset.mem_sdiff.1 hl).2 hpQ
  have hR := CfgSeries.expect_single_mul_prod_exp_literal s ((X \ b) \ Q)
    (Configuration.ofFamily fun k : {k // a k ∉ Q} => Item.literal
      ⟨s (a k), a k, (Term.var (x k)).subst (groundSubst c (x '' {k | a k ∈ Q}))⟩)
    fun _ _ _ h => sign_eq_of_mem_heads_ofFamily h
  rw [hprod, hcoe, ← CfgSeries.expect_expect, mul_left_comm,
    CfgSeries.expect_mul_of_supportedOn hfree,
    CfgSeries.expect_ofFamily_mul_prod_exp_ground s hc Q a (fun k => .var (x k)) x
      (fun _ _ => rfl) hx,
    mul_comm (∏ l ∈ (X \ b) \ Q,
      CfgSeries.exp (CfgSeries.single (CfgLiterals.literalConfiguration (s l).flip l) 1)),
    hR, Configuration.deleteOn_ofFamily]
  congr 1
  classical
  exact Configuration.ofFamily_eq_of_equiv
    { toFun := fun k' => ⟨k'.1.1, by
        by_contra hb'
        exact k'.2 (Finset.mem_coe.2 (Finset.mem_sdiff.2
          ⟨Finset.mem_sdiff.2 ⟨ha _, hb'⟩, k'.1.2⟩))⟩
      invFun := fun k => ⟨⟨k.1, fun hQk => (Finset.mem_sdiff.1 (hQ hQk)).2 k.2⟩,
        not_isLiteralOn_of_not_mem fun h =>
          (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (Finset.mem_coe.1 h)).1).2 k.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } fun _ => rfl

/-- **The composite at a block** (the computation of step (S2)): for a uniform point `f` of
`G, Γ`, a block `b` of a switching, and tests at the leaves of `G, Γ` that the ground
interpretation of `γ` by `Gr_t(U)` allows, by the ground literals of a closed term `c` on `Q`
and the free literals elsewhere outside `b`, (B2) chooses arguments `u` at the leaves of `b`,
allowed and the same for all configurations, such that in each configuration of `f` whose
literals at the leaves of `Q` have distinct variables, a literal at a leaf of `b` shares its
variable with a literal at `Q` exactly when the argument at its leaf is `c`. -/
theorem exists_wired_iff (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {c : Term Sym} (hc : c.vars = []) (hU : ∀ u ∈ U, u = c ∨ u = .var 0)
    (w : Switching (Sequent.par G Γ)) {b : Finset Sym} (hb : b ∈ w.blocks) {Q : Finset Sym}
    (hQ : Q ⊆ Sequent.leaves (G :: Γ) \ b) {u' : Sym → Term Sym}
    (hτ : ∀ l ∈ Sequent.leaves (G :: Γ), Allowed atom γ t U l (s l).flip (u' l))
    (hu' : ∀ l ∈ Sequent.leaves (G :: Γ) \ b, u' l = if l ∈ Q then c else .var 0) :
    ∃ u : Sym → Term Sym, (∀ l ∈ b, Allowed atom γ t U l (s l) (u l)) ∧
      ∀ K, f K ≠ 0 → ∀ N : NormalFamily s (Sequent.leaves (G :: Γ)) K,
        Set.InjOn N.x {k | N.a k ∈ Q} → ∀ k, N.a k ∈ b → (N.Wired k ↑Q ↔ u (N.a k) = c) := by
  have hG := hf _ (groundInterpretation_mem (hq := hq) (γ := γ) (t := t) (U := U))
  have hτ' : ∀ l ∈ Sequent.leaves (G :: Γ), Additive.ofMul (typeSeries l (s l).flip (u' l)) ∈
      (groundInterpretation q hq s o atom γ t U).leafTests l := fun l hl =>
    mem_leafTests_groundInterpretation.2 ⟨u' l, rfl, hτ l hl⟩
  have h0 : ∀ l ∈ Sequent.leaves (G :: Γ),
      ∀ v ∈ (groundInterpretation q hq s o atom γ t U).leafPoints l,
      UniformPoints.OneSetExecution.execute {l}
        (v + Additive.ofMul (typeSeries l (s l).flip (u' l))) = 0 := by
    intro l hl v hv
    obtain ⟨u, rfl, hu⟩ := mem_leafPoints_groundInterpretation.1 hv
    exact congrArg Additive.ofMul (expect_typeSeries_mul_typeSeries_flip hu (hτ l hl))
  have h := UniformPoints.SlackInterpretation.execute_sum_add_mem_sum_leafPoints_of_mem_seqPoints
    hτ' h0 hd w hb hG
  rw [Set.mem_finsetSum] at h
  obtain ⟨g, hg, hgsum⟩ := h
  have hu : ∀ l, ∃ u, l ∈ b → g l = Additive.ofMul (typeSeries l (s l) u) ∧
      Allowed atom γ t U l (s l) u := by
    intro l
    by_cases hl : l ∈ b
    · obtain ⟨u, h1, h2⟩ := mem_leafPoints_groundInterpretation.1 (hg hl)
      exact ⟨u, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨.var 0, fun h => absurd h hl⟩
  choose u hu using hu
  refine ⟨u, fun l hl => (hu l hl).2, ?_⟩
  intro K hK N hx k hk
  -- the series identity of (B2)
  have h' := congrArg Additive.toMul hgsum
  simp only [CfgSeries.execute_eq, toMul_ofMul, toMul_add, toMul_sum] at h'
  have hgb : ∏ l ∈ b, Additive.toMul (g l) = ∏ l ∈ b, typeSeries l (s l) (u l) :=
    Finset.prod_congr rfl fun l hl => by rw [(hu l hl).1, toMul_ofMul]
  have hL : ∏ l ∈ Sequent.leaves (G :: Γ) \ b, typeSeries l (s l).flip (u' l) =
      (∏ l ∈ Sequent.leaves (G :: Γ) \ b, freeWeight (s l).flip) •
        ∏ l ∈ Sequent.leaves (G :: Γ) \ b,
          CfgSeries.exp (CfgSeries.single (CfgLiterals.literalOf (s l).flip l (u' l)) 1) :=
    Finset.prod_smul _ _ _
  have hRb : ∏ l ∈ b, typeSeries l (s l) (u l) = (∏ l ∈ b, freeWeight (s l)) •
      ∏ l ∈ b, CfgSeries.exp (CfgSeries.single (CfgLiterals.literalOf (s l) l (u l)) 1) :=
    Finset.prod_smul _ _ _
  rw [hgb, hRb, hL, CfgSeries.smul_mul', CfgSeries.expect_smul, mul_comm _ f,
    ← Finset.coe_sdiff] at h'
  -- the configuration that `K` leaves
  have hsingle := expect_ofFamily_mul_prod_tests (s := s) hQ hc N.a N.x N.mem hx hu'
  rw [N.ofFamily_eq] at hsingle
  have hne := CfgSeries.expect_mul_apply_ne_zero hK hsingle
  have hne' : (∏ l ∈ b, CfgSeries.exp (CfgSeries.single
      (CfgLiterals.literalOf (s l) l (u l)) 1)) (Configuration.ofFamily fun k : {k // N.a k ∈ b} =>
        Item.literal ⟨s (N.a k), N.a k, groundSubst c (N.x '' {k | N.a k ∈ Q}) (N.x k)⟩) ≠ 0 := by
    intro h0
    have h2 := congrArg (fun σ : CfgSeries Sym => σ (Configuration.ofFamily
      fun k : {k // N.a k ∈ b} => Item.literal
        ⟨s (N.a k), N.a k, groundSubst c (N.x '' {k | N.a k ∈ Q}) (N.x k)⟩)) h'
    simp only [CfgSeries.smul_apply] at h2
    rw [h0, mul_zero] at h2
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => freeWeight_ne_zero _) hne h2.symm
  obtain ⟨m, hm⟩ := CfgSeries.supportedOn_prod_exp_single _ b _ hne'
  have hub : ∀ l ∈ b, u l = .var 0 ∨ (u l).vars = [] := by
    intro l hl
    have hA := (hu l hl).2
    by_cases h : atom l = γ ∧ s l = t
    · rcases hU _ (hA.1 h) with h' | h'
      · exact Or.inr (by rw [h', hc])
      · exact Or.inl h'
    · exact Or.inl (hA.2 h)
  obtain ⟨l, -, y, hy⟩ := (CfgLiterals.items_of_ofFamily_eq_prod_literalOf hub hm).1 ⟨k, hk⟩
  obtain ⟨-, rfl, hθ⟩ := Literal.mk.inj (Item.literal.inj hy)
  have hθ' : groundSubst c (N.x '' {k | N.a k ∈ Q}) (N.x k) =
      (u (N.a k)).subst fun _ => .var y := hθ
  have hW : N.Wired k ↑Q ↔ N.x k ∈ N.x '' {k | N.a k ∈ Q} :=
    ⟨fun ⟨k', hk', hxk⟩ => ⟨k', hk', hxk⟩, fun ⟨k', hk', hxk⟩ => ⟨k', hk', hxk⟩⟩
  have hcases : u (N.a k) = c ∨ u (N.a k) = .var 0 := by
    have hA := (hu (N.a k) hk).2
    by_cases h : atom (N.a k) = γ ∧ s (N.a k) = t
    · exact hU _ (hA.1 h)
    · exact Or.inr (hA.2 h)
  rw [hW]
  by_cases hmem : N.x k ∈ N.x '' {k | N.a k ∈ Q}
  · rw [groundSubst_of_mem hmem] at hθ'
    refine ⟨fun _ => ?_, fun _ => hmem⟩
    rcases hcases with h | h
    · exact h
    · rw [h, Term.subst_var] at hθ'
      exact absurd hθ' (ne_var_of_vars_eq_nil hc y)
  · rw [groundSubst_of_not_mem hmem] at hθ'
    refine ⟨fun h => absurd h hmem, fun h => ?_⟩
    rw [h, Contraction.Term.subst_eq_self fun z hz => by simp [hc] at hz] at hθ'
    exact absurd hθ'.symm (ne_var_of_vars_eq_nil hc _)

/-! ## Step (S2) -/

/-- **(S1) at one leaf**: in a normal family of a configuration of nonzero weight of a point in
the interpretation by free types, the literals at one leaf have distinct variables. -/
theorem NormalFamily.injOn_leaf {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈ (freeInterpretation q hq s o atom).seqPoints (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) (N : NormalFamily s (Sequent.leaves (G :: Γ)) K)
    {l : Sym} (hl : l ∈ Sequent.leaves (G :: Γ)) : Set.InjOn N.x {k | N.a k = l} := by
  have hl' : l ∈ (Sequent.par G Γ).leaves := by
    rw [Sequent.leaves_par]
    exact hl
  obtain ⟨b, hb, hlb⟩ := exists_mem_blocks_leftmost hl'
  exact (N.injOn_of_mem_blocks hd hf hK _ hb).mono fun k (hk : N.a k = l) =>
    show N.a k ∈ b by rw [hk]; exact hlb

/-- **The composite at one leaf**: the atom of a leaf `q₀` outside a block `b` read as
`Gr_t({c, y})`, `t` the other sign than that of `q₀`, with `c` the closed term `o`, `q₀` tested by
the ground literal and the other leaves by the free ones. By `exists_wired_iff`, there are allowed
arguments `u` at the leaves of `b`, the same for all configurations, such that in every
configuration of a uniform point a literal at a leaf of `b` shares its variable with a literal at
`q₀` exactly when the argument at its leaf is `o`; the literals at `q₀` have distinct variables
by (S1). -/
theorem exists_wired_leaf_iff (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    (w : Switching (Sequent.par G Γ)) {b : Finset Sym} (hb : b ∈ w.blocks) {q₀ : Sym}
    (hq₀ : q₀ ∈ Sequent.leaves (G :: Γ) \ b) :
    ∃ u : Sym → Term Sym,
      (∀ l ∈ b, Allowed atom (atom q₀) (s q₀).flip {Term.symbol o, .var 0} l (s l) (u l)) ∧
      ∀ K, f K ≠ 0 → ∀ N : NormalFamily s (Sequent.leaves (G :: Γ)) K, ∀ k, N.a k ∈ b →
        (N.Wired k {q₀} ↔ u (N.a k) = .symbol o) := by
  have hτ : ∀ l ∈ Sequent.leaves (G :: Γ), Allowed atom (atom q₀) (s q₀).flip
      {Term.symbol o, .var 0} l (s l).flip
      (if l ∈ ({q₀} : Finset Sym) then .symbol o else .var 0) := by
    intro l _
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · split_ifs
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rw [ite_eq_right]
      intro hl
      rw [Finset.mem_singleton.1 hl] at h
      exact h ⟨rfl, rfl⟩
  obtain ⟨u, hA, hiff⟩ := exists_wired_iff (γ := atom q₀) (t := (s q₀).flip)
    (U := {Term.symbol o, .var 0}) hq hd hf (c := .symbol o) rfl (fun v hv => hv) w hb
    (Q := {q₀}) (Finset.singleton_subset_iff.2 hq₀)
    (u' := fun l => if l ∈ ({q₀} : Finset Sym) then .symbol o else .var 0) hτ fun _ _ => rfl
  refine ⟨u, hA, fun K hK N k hk => ?_⟩
  have hx : Set.InjOn N.x {j | N.a j ∈ ({q₀} : Finset Sym)} :=
    (N.injOn_leaf hd (mem_seqPoints_freeInterpretation (hq := hq) hf) hK
      (Finset.mem_sdiff.1 hq₀).1).mono fun j hj => Finset.mem_singleton.1 hj
  exact (by rw [Finset.coe_singleton] : N.Wired k ({q₀} : Set Sym) ↔
    N.Wired k ↑({q₀} : Finset Sym)).trans (hiff K hK N hx k hk)

/-- **(S2), one leaf** (the paper's (b) and (b')): in a configuration of a uniform point, a
literal at a leaf of a block `b` that shares its variable with a literal at a leaf `q₀` outside
`b` is of the atom of `q₀`, with the other sign. The ground interpretation reads the atom of `q₀`
as `Gr_t({c, y})`, `t` the other sign than that of `q₀`, with `c` the closed term `o`, and tests
`q₀` by the ground literal and the other leaves by the free ones (`exists_wired_leaf_iff`). -/
theorem atom_eq_and_sign_eq_of_wired (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    (w : Switching (Sequent.par G Γ)) {b : Finset Sym} (hb : b ∈ w.blocks) {q₀ : Sym}
    (hq₀ : q₀ ∈ Sequent.leaves (G :: Γ) \ b) {K : Configuration Sym} (hK : f K ≠ 0)
    (N : NormalFamily s (Sequent.leaves (G :: Γ)) K) {k k' : Fin N.n} (hk : N.a k ∈ b)
    (hk' : N.a k' = q₀) (hxx : N.x k' = N.x k) :
    atom (N.a k) = atom q₀ ∧ s (N.a k) = (s q₀).flip := by
  obtain ⟨u, hA, hiff⟩ := exists_wired_leaf_iff hq hd hf w hb hq₀
  have hc := (hiff K hK N k hk).1 ⟨k', Set.mem_singleton_iff.2 hk', hxx⟩
  by_contra hne
  exact ne_var_of_vars_eq_nil (c := .symbol o) rfl 0 (hc.symm.trans ((hA (N.a k) hk).2 hne))

/-- **Literals of one sign have distinct variables**: in a configuration of a uniform point, two
literals with the same sign that share their variable are one literal. By (S1) when their leaves
are in one block of the leftmost switching, and by (S2) at one leaf otherwise. -/
theorem NormalFamily.eq_of_sign_eq (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) (N : NormalFamily s (Sequent.leaves (G :: Γ)) K)
    {k k' : Fin N.n} (hs : s (N.a k) = s (N.a k')) (hxx : N.x k = N.x k') : k = k' := by
  have hl' : N.a k ∈ (Sequent.par G Γ).leaves := by
    rw [Sequent.leaves_par]
    exact N.mem k
  obtain ⟨b, hb, hkb⟩ := exists_mem_blocks_leftmost hl'
  by_cases hk'b : N.a k' ∈ b
  · exact N.injOn_of_mem_blocks hd (mem_seqPoints_freeInterpretation (hq := hq) hf) hK _ hb
      hkb hk'b hxx
  · have h := (atom_eq_and_sign_eq_of_wired hq hd hf _ hb
      (Finset.mem_sdiff.2 ⟨N.mem k', hk'b⟩) hK N hkb rfl hxx.symm).2
    rw [hs] at h
    exact absurd h.symm (Sign.flip_ne _)

/-- **At most two literals per variable**: in a configuration of a uniform point, if a literal
`k'` of the other sign shares the variable of `k`, every literal with that variable is `k` or
`k'`. With `NormalFamily.exists_partner`, the variable of each literal occurs in exactly one other
literal, of the same atom and the other sign (`NormalFamily.exists_partner_unique`); by (S1), the
two leaves are in different blocks of every switching (`NormalFamily.notMem_of_x_eq`). -/
theorem NormalFamily.eq_or_eq_of_x_eq (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) (N : NormalFamily s (Sequent.leaves (G :: Γ)) K)
    {k k' j : Fin N.n} (hs : s (N.a k') = (s (N.a k)).flip) (hk' : N.x k' = N.x k)
    (hj : N.x j = N.x k) : j = k ∨ j = k' := by
  by_cases h : s (N.a j) = s (N.a k)
  · exact Or.inl (N.eq_of_sign_eq hq hd hf hK h hj)
  · refine Or.inr (N.eq_of_sign_eq hq hd hf hK ?_ (hj.trans hk'.symm))
    rw [hs, Sign.ne_iff_eq_flip.1 h, Sign.flip_flip]

/-- **(S2), all leaves** (the paper's (a) and (a')): in a configuration of a uniform point, every
literal at a leaf of a block `b` shares its variable with a literal of the same atom and the other
sign at a leaf outside `b`. The ground interpretation reads the atom of the literal as
`Gr_t({c})`, `t` its sign, with `c` the closed term `o`, and tests the leaves of that atom and
the other sign outside `b` by the ground literal, the others by the free ones; the variables at
those leaves are distinct as the literals there have one sign. -/
theorem NormalFamily.exists_partner (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    (w : Switching (Sequent.par G Γ)) {b : Finset Sym} (hb : b ∈ w.blocks)
    {K : Configuration Sym} (hK : f K ≠ 0) (N : NormalFamily s (Sequent.leaves (G :: Γ)) K)
    {k : Fin N.n} (hk : N.a k ∈ b) :
    ∃ k', N.a k' ∉ b ∧ atom (N.a k') = atom (N.a k) ∧ s (N.a k') = (s (N.a k)).flip ∧
      N.x k' = N.x k := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset Sym, Q = (Sequent.leaves (G :: Γ) \ b).filter
      fun l => atom l = atom (N.a k) ∧ (s l).flip = s (N.a k) := ⟨_, rfl⟩
  have hmemQ : ∀ l, l ∈ Q ↔ l ∈ Sequent.leaves (G :: Γ) \ b ∧
      (atom l = atom (N.a k) ∧ (s l).flip = s (N.a k)) := fun l => by
    rw [hQ, Finset.mem_filter]
  have hτ : ∀ l ∈ Sequent.leaves (G :: Γ), Allowed atom (atom (N.a k)) (s (N.a k))
      {Term.symbol o} l (s l).flip
      (if atom l = atom (N.a k) ∧ (s l).flip = s (N.a k) then .symbol o else .var 0) :=
    fun l _ => ⟨fun h => by rw [ite_eq_left h]; exact Set.mem_singleton _,
      fun h => by rw [ite_eq_right h]⟩
  have hu' : ∀ l ∈ Sequent.leaves (G :: Γ) \ b,
      (if atom l = atom (N.a k) ∧ (s l).flip = s (N.a k) then Term.symbol o else .var 0) =
        if l ∈ Q then .symbol o else .var 0 := by
    intro l hl
    by_cases h : atom l = atom (N.a k) ∧ (s l).flip = s (N.a k)
    · rw [ite_eq_left h, ite_eq_left ((hmemQ l).2 ⟨hl, h⟩)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((hmemQ l).1 h').2]
  obtain ⟨u, hA, hiff⟩ := exists_wired_iff (γ := atom (N.a k)) (t := s (N.a k))
    (U := {Term.symbol o}) hq hd hf (c := .symbol o) rfl (fun v hv => Or.inl hv) w hb
    (Q := Q) (fun l hl => ((hmemQ l).1 hl).1)
    (u' := fun l => if atom l = atom (N.a k) ∧ (s l).flip = s (N.a k) then .symbol o
      else .var 0) hτ hu'
  have hx : Set.InjOn N.x {j | N.a j ∈ Q} := fun j hj j' hj' hxx => by
    have h := ((hmemQ _).1 hj).2.2.trans ((hmemQ _).1 hj').2.2.symm
    refine N.eq_of_sign_eq hq hd hf hK ?_ hxx
    rw [← Sign.flip_flip (s (N.a j)), h, Sign.flip_flip]
  have hc : u (N.a k) = .symbol o := (hA (N.a k) hk).1 ⟨rfl, rfl⟩
  obtain ⟨k', hk', hxk⟩ := (hiff K hK N hx k hk).2 hc
  obtain ⟨hk'X, hk'a, hk's⟩ := (hmemQ _).1 (Finset.mem_coe.1 hk')
  refine ⟨k', (Finset.mem_sdiff.1 hk'X).2, hk'a, ?_, hxk⟩
  rw [← hk's, Sign.flip_flip]

/-- **Each variable occurs in exactly two literals** (step (S2)): in a configuration of a uniform
point, the variable of a literal occurs in exactly one other literal, of the same atom and the
other sign: `NormalFamily.exists_partner` at the block of the leftmost switching that holds the
leaf of the literal, and `NormalFamily.eq_or_eq_of_x_eq`. -/
theorem NormalFamily.exists_partner_unique (hq : q 1) {G : Formula Sym}
    {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) (N : NormalFamily s (Sequent.leaves (G :: Γ)) K)
    (k : Fin N.n) :
    ∃ k', k' ≠ k ∧ atom (N.a k') = atom (N.a k) ∧ s (N.a k') = (s (N.a k)).flip ∧
      N.x k' = N.x k ∧ ∀ j, N.x j = N.x k → j = k ∨ j = k' := by
  have hl : N.a k ∈ (Sequent.par G Γ).leaves := by
    rw [Sequent.leaves_par]
    exact N.mem k
  obtain ⟨b, hb, hkb⟩ := exists_mem_blocks_leftmost hl
  obtain ⟨k', hk'b, hk'a, hk's, hk'x⟩ := N.exists_partner hq hd hf _ hb hK hkb
  exact ⟨k', fun h => hk'b (h ▸ hkb), hk'a, hk's, hk'x,
    fun j hj => N.eq_or_eq_of_x_eq hq hd hf hK hk's hk'x hj⟩

/-! ## The end of step (S2): a product of wires -/

/-- **Partners in different blocks** (the end of step (S2), by (S1)): two literals of a
configuration of nonzero weight of a point in the interpretation by free types that share their
variable lie at leaves in different blocks of every switching. -/
theorem NormalFamily.notMem_of_x_eq {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈ (freeInterpretation q hq s o atom).seqPoints (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) (N : NormalFamily s (Sequent.leaves (G :: Γ)) K)
    {k k' : Fin N.n} (hne : k' ≠ k) (hxx : N.x k' = N.x k) (w : Switching (Sequent.par G Γ))
    {b : Finset Sym} (hb : b ∈ w.blocks) (hk : N.a k ∈ b) : N.a k' ∉ b := fun hk' =>
  hne (N.injOn_of_mem_blocks hd hf hK w hb hk' hk hxx)

/-- **A product of wires, for one normal family** (the end of step (S2)): in a configuration of
nonzero weight of a uniform point, each literal `k` shares its variable with another literal
`P k`, of its atom and the other sign (the only one, by `NormalFamily.exists_partner_unique`),
and the configuration is the product of the wires `[a⁺(y), b⁻(y)]`
(`CfgWires.wireConfiguration`) of its positive literals and their partners, by the products of
families of pairs of `Cfg/GroundTests.lean` (`Configuration.ofFamily_eq_prod_pairs`,
`CfgWires.mk_wire_var`). -/
theorem NormalFamily.exists_eq_prod_wires (hq : q 1) {G : Formula Sym}
    {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) (N : NormalFamily s (Sequent.leaves (G :: Γ)) K) :
    ∃ P : Fin N.n → Fin N.n, (∀ k, P k ≠ k ∧ atom (N.a (P k)) = atom (N.a k) ∧
      s (N.a (P k)) = (s (N.a k)).flip ∧ N.x (P k) = N.x k) ∧
      K = ∏ k ∈ Finset.univ.filter (fun k => s (N.a k) = .pos),
        CfgWires.wireConfiguration .neg (N.a k) (N.a (P k)) := by
  classical
  choose P hPk hPa hPs hPx hPu using N.exists_partner_unique hq hd hf hK
  have hPP : ∀ k, P (P k) = k := fun k =>
    (hPu k (P (P k)) ((hPx (P k)).trans (hPx k))).resolve_right (hPk (P k))
  set A := Finset.univ.filter fun k => s (N.a k) = .pos with hA
  have hmemA : ∀ k, k ∈ A ↔ s (N.a k) = .pos := fun k => by
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
  have hPA : ∀ k ∈ A, P k ∉ A := fun k hk hPk' => by
    rw [hmemA, hPs, (hmemA k).1 hk] at hPk'
    exact absurd hPk' (by decide)
  have hPinj : Set.InjOn P ↑A := fun k _ k' _ h => by
    rw [← hPP k, h, hPP k']
  have hcover : ∀ j, j ∉ A → ∃ k ∈ A, P k = j := fun j hj => by
    refine ⟨P j, ?_, hPP j⟩
    rw [hmemA, hPs]
    rw [hmemA] at hj
    cases hsj : s (N.a j) with
    | pos => exact absurd hsj hj
    | neg => rfl
  have hvars : ∀ k x, Configuration.MVarOf x
      (↑[Item.literal ⟨s (N.a k), N.a k, .var (N.x k)⟩,
        Item.literal ⟨s (N.a (P k)), N.a (P k), .var (N.x (P k))⟩] : Multiset (Item Sym)) →
      x = N.x k := by
    intro k x hx
    obtain ⟨e, he, hxe⟩ := hx
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simpa [TranscendentalSyntax.Item.vars, Term.vars] using hxe
    · simpa [TranscendentalSyntax.Item.vars, Term.vars, hPx k] using hxe
  have hapart : ∀ k ∈ A, ∀ k' ∈ A, k ≠ k' → ∀ x,
      Configuration.MVarOf x (↑[Item.literal ⟨s (N.a k), N.a k, .var (N.x k)⟩,
        Item.literal ⟨s (N.a (P k)), N.a (P k), .var (N.x (P k))⟩] : Multiset (Item Sym)) →
      ¬Configuration.MVarOf x (↑[Item.literal ⟨s (N.a k'), N.a k', .var (N.x k')⟩,
        Item.literal ⟨s (N.a (P k')), N.a (P k'), .var (N.x (P k'))⟩] : Multiset (Item Sym)) :=
    fun k hk k' hk' hkk' x hx hx' => hkk' (N.eq_of_sign_eq hq hd hf hK
      (((hmemA k).1 hk).trans ((hmemA k').1 hk').symm)
      ((hvars k x hx).symm.trans (hvars k' x hx')))
  have hK' := Configuration.ofFamily_eq_prod_pairs
    (fun k => Item.literal ⟨s (N.a k), N.a k, .var (N.x k)⟩) A P hPA hPinj hcover hapart
  rw [N.ofFamily_eq] at hK'
  have hwire : ∀ k ∈ A, Configuration.mk [Item.literal ⟨s (N.a k), N.a k, .var (N.x k)⟩,
      Item.literal ⟨s (N.a (P k)), N.a (P k), .var (N.x (P k))⟩] =
        CfgWires.wireConfiguration .neg (N.a k) (N.a (P k)) := fun k hk => by
    have hsk := (hmemA k).1 hk
    have hsPk : s (N.a (P k)) = .neg := by
      rw [hPs, hsk]
      rfl
    rw [hsk, hsPk, hPx k]
    exact CfgWires.mk_wire_var .neg _ _ _
  exact ⟨P, fun k => ⟨hPk k, hPa k, hPs k, hPx k⟩, hK'.trans (Finset.prod_congr rfl hwire)⟩

/-- **A product of wires** (the end of step (S2): "So each variable occurs in exactly two
literals, at dual leaves of one atom in different blocks of every switching: `K` is a product of
wires"): every configuration of nonzero weight of a uniform point is the product of the wires
`[a⁺(y), b⁻(y)]` (`CfgWires.wireConfiguration`) of a multiset of pairs `(a, b)` of leaves of one
atom, `a` positive and `b` negative, in different blocks of every switching, from
`NormalFamily.exists_eq_prod_wires`. -/
theorem exists_eq_prod_wires (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    {K : Configuration Sym} (hK : f K ≠ 0) :
    ∃ M : Multiset (Sym × Sym), (∀ p ∈ M, p.1 ∈ Sequent.leaves (G :: Γ) ∧
      p.2 ∈ Sequent.leaves (G :: Γ) ∧ atom p.1 = atom p.2 ∧ s p.1 = .pos ∧ s p.2 = .neg ∧
      ∀ w : Switching (Sequent.par G Γ), ∀ b ∈ w.blocks, p.1 ∈ b → p.2 ∉ b) ∧
      K = (M.map fun p => CfgWires.wireConfiguration .neg p.1 p.2).prod := by
  have hfree := mem_seqPoints_freeInterpretation (hq := hq) hf
  obtain ⟨N⟩ := exists_normalFamily hd hfree hK
  obtain ⟨P, hP, hKP⟩ := N.exists_eq_prod_wires hq hd hf hK
  refine ⟨(Finset.univ.filter fun k => s (N.a k) = .pos).val.map fun k => (N.a k, N.a (P k)),
    fun p hp => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨hPk, hPa, hPs, hPx⟩ := hP k
    have hsk : s (N.a k) = .pos := (Finset.mem_filter.1
      (show k ∈ Finset.univ.filter (fun j => s (N.a j) = .pos) from hk)).2
    have hsPk : s (N.a (P k)) = .neg := by
      rw [hPs, hsk]
      rfl
    exact ⟨N.mem k, N.mem (P k), hPa.symm, hsk, hsPk, fun w b hb hkb =>
      N.notMem_of_x_eq hd hfree hK hPk hPx w hb hkb⟩
  · rw [Multiset.map_map, Finset.prod_map_val]
    exact hKP

/-! ## Toward step (S3) -/

/-- **All or none at one leaf** (toward the paper's step (S3): with `NormalFamily.exists_partner`
and `NormalFamily.eq_or_eq_of_x_eq`, all literals at a leaf of `b` go to one leaf): for a block
`b` of a switching and a leaf `q₀` outside it, there is a set `W` of leaves such that in every
configuration of a uniform point, a literal at a leaf of `b` shares its variable with a literal
at `q₀` exactly when its leaf is in `W` (`exists_wired_leaf_iff`). -/
theorem exists_wiredLeaves (hq : q 1) {G : Formula Sym} {Γ : List (Formula Sym)}
    (hd : Sequent.DistinctLeaves (G :: Γ)) {f : CfgSeries Sym}
    (hf : Additive.ofMul f ∈
      slackUniformPoints (CfgSeries.slackInterpretations q s o atom) (G :: Γ))
    (w : Switching (Sequent.par G Γ)) {b : Finset Sym} (hb : b ∈ w.blocks) {q₀ : Sym}
    (hq₀ : q₀ ∈ Sequent.leaves (G :: Γ) \ b) :
    ∃ W : Set Sym, ∀ K, f K ≠ 0 → ∀ N : NormalFamily s (Sequent.leaves (G :: Γ)) K,
      ∀ k, N.a k ∈ b → (N.Wired k {q₀} ↔ N.a k ∈ W) := by
  obtain ⟨u, -, hiff⟩ := exists_wired_leaf_iff hq hd hf w hb hq₀
  exact ⟨{l | u l = .symbol o}, hiff⟩

end CfgMixNets

end Contraction.AtOne
