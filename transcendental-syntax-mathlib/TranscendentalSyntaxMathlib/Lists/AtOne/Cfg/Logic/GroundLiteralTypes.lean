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

* **Ground types** (`typeSeries`, `groundSide`, `groundType`): the type `Gr_t(U)` on `o` whose
  series of the sign `t` are `w_t e^{[o^t(u)]}` for the arguments `u ∈ U`, and whose series of the
  other sign are the free series. For a closed term `c`, `Gr_+({c})` is the paper's `P_0` and
  `Gr_-({c})` its `P_1`; with `U = {c, y}`, each leaf of the other sign may be tested by the ground
  or by the free series. Each meets the free series of the other sign in `[ ]`
  (`expect_typeSeries_mul_freeSeries_flip`), so these are types at every focus that accepts `[ ]`.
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
  configurations. So a literal in `b` is wired to `Q` exactly when the argument chosen at its leaf
  is `c`.
* **(S2), one leaf** (`exists_wired_iff_of_not_mem`): with `U = {c, y}` and the ground test at one
  leaf `q₀` outside `b` only, the literals in `b` wired to `q₀` are those at a set of leaves of the
  atom of `q₀` with the other sign, the same set for all configurations: all literals at such a
  leaf are wired to `q₀`, in every configuration, or none is.
* **(S2), all leaves** (`exists_wired_dual`): with `U = {c}`, every literal in `b` is wired to a
  literal of the same atom and the other sign outside `b`; the paper's (a) and (a'). The
  hypothesis of distinct variables at the tested leaves holds by the one-leaf step.

The paper reads `γ` as `P_0` and `P_1` only; the one-leaf step reads it as `Gr_t({c, y})`, which
gives both the paper's (b) and (b') and, at once, the assignment of step (S3), with one constant.
The constant is any closed term in the sequent's own symbols, `.symbol o` for instance; no new
symbol is needed. The declarations are in the namespace `CfgMixNets` of the converse of
Theorem 8.29(3).

Package declarations used: `CfgSeries.AtomType`, `CfgSeries.AtomType.side`,
`CfgSeries.AtomType.leaf`, `CfgSeries.slackInterpretation`, `CfgSeries.slackInterpretations`
(from `SlackInterpretations.lean`); `CfgSeries.execute_eq` (from `ProductModel.lean`);
`UniformPoints.SlackInterpretation.execute_sum_add_mem_sum_leafPoints_of_mem_seqPoints` (from
`UniformPoints/SlackBlockTests.lean`); `UniformPoints.SlackInterpretation.seqPoints` (from
`UniformPoints/Slack.lean`); `freeWeight`, `freeWeight_ne_zero`, `typeSeries`, `freeSeries`,
`typeSeries_var`, `hasLiteral_typeSeries`, `expect_typeSeries_mul_freeSeries_flip`,
`relabel_swap_typeSeries`, `freeType`, `side_freeType`, `freeInterpretation`,
`mem_seqPoints_freeInterpretation`, `exists_deleteOn_eq_prod_pow`, `deleteOn_univ_eq_one`,
`exists_mem_blocks_leftmost` (from `Cfg/Logic/FreeLiteralTypes.lean`); `groundSubst`,
`groundSubst_of_mem`, `groundSubst_of_not_mem`, `CfgLiterals.items_of_ofFamily_eq_prod_literalOf`,
`Configuration.deleteOn_ofFamily`, `CfgSeries.expect_ofFamily_mul_prod_exp_ground`,
`CfgSeries.expect_mul_apply_ne_zero` (from `Lists/AtOne/Cfg/GroundTests.lean`);
`CfgLiterals.literalOf`, `CfgSeries.expect_single_mul_prod_exp_literal`,
`CfgSeries.supportedOn_exp_literal`, `CfgSeries.supportedOn_prod_exp_single` (from
`Lists/AtOne/Cfg/LiteralTests.lean`); `Configuration.ofFamily`, `Configuration.ofFamily_comp_equiv`,
`Configuration.exists_ofFamily`, `Configuration.heads_ofFamily`, `Configuration.Free`,
`Configuration.free_iff_heads`, `Configuration.free_mul`, `Configuration.free_one` (from
`Lists/ConfigurationAlgebra/` and `Lists/AtOne/`); `CfgSeries.relabel`, `CfgSeries.exp`,
`CfgSeries.single`, `CfgSeries.smul_apply`, `CfgSeries.smul_mul'`, `CfgSeries.mul_smul'`,
`CfgSeries.SupportedOn.prod` (from `Lists/AtOne/Cfg/`); `CfgSeries.expect_expect`,
`CfgSeries.expect_smul`, `CfgSeries.expect_mul_of_supportedOn` (from
`Lists/AtOne/Cfg/Expectation.lean`); `Switching.biUnion_blocks` (from
`ProofNets/Switchings.lean`); `Sequent.leaves_par` (from `ProofNets/ParInversion.lean`). Core
declarations used: `Sign`, `Sign.flip`, `Term`, `Term.vars`, `Item`, `Item.vars`.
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

theorem mem_leaf_freeType {l : Sym} {t' : Sign} {v : Additive (CfgSeries Sym)} :
    v ∈ (freeType q hq o).leaf l t' ↔ v = Additive.ofMul (freeSeries l t') := by
  rw [CfgSeries.AtomType.leaf, side_freeType, Set.image_singleton, relabel_swap_freeSeries,
    Set.mem_singleton_iff]

open Classical in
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
  · have hne : ∀ r : Sign, r.flip ≠ r := fun r => by cases r <;> decide
    have h' : ¬(atom l = γ ∧ (s l).flip = t) := fun h' => hne (s l) (h'.2.trans h.2.symm)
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

end CfgMixNets

end Contraction.AtOne
