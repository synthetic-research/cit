import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.ProductModel
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Relabelling
import TranscendentalSyntaxMathlib.UniformPoints.SlackSoundness

/-!
# The interpretations by slack types over `Kar(Cfg)`, and proofs give their points

Paper III (Logic) at main 556a49f3, Section 8, for unit-free multiplicative linear logic read in
one set of symbols `Sym`, in the model of `ProductModel.lean`, where the sum of the rules is the
product of series and the execution is the expectation. The general results are those of
`UniformPoints/Slack.lean` and `UniformPoints/SlackSoundness.lean`; this module gives Paper III's
interpretations over `Kar(Cfg)` and states its theorems for them.

* **The types of the atoms** (`CfgSeries.AtomType`): Definition 8.17 (LOG-457) puts each atom on
  `({a}, e^{w_a})`, the interface `{a}` with the sign `+` and its identity, where a slack type of
  Definition 8.13 (LOG-453) is a pair of predicates, on the series with the literals `a⁺` (the
  points) and on those with the literals `a⁻` (the tests), each test meeting each point in a
  scalar `E_a[u · x]` that the focus accepts. Here every atom is on the one symbol `o`: the
  renaming to the leaf below makes the symbol of the atom immaterial.
* **The interpretation** (`CfgSeries.slackInterpretation`): "at an occurrence ..., the type is
  the image ... under the renaming". The leaf `l` of the atom `atom l` gets the type of its atom
  renamed `o ↦ l` when its sign is `+`, and the dual type, the tests as points and the points as
  tests, renamed, when it is `-`. The renaming is the relabelling along `swap o l`
  (`CfgSeries.relabel`), which on these series fixes all symbols but `o`
  (`CfgSeries.relabel_congr`). It meets as the type of the atom does
  (`CfgSeries.expect_relabel_swap_mul`), and it has the snake property
  (`CfgSeries.snake_slackInterpretation`): by the identity law on series
  (`CfgSeries.expect_mul_exp_wire`), executing a leaf beside the wire relabels it to the other
  leaf, in either direction. The interpretation seen from the other premise of a cut is the
  interpretation for the flipped signs (`CfgSeries.flipOn_slackInterpretation`).
* **The mix scalar** (`CfgSeries.isMixScalar_inv_smul_one`,
  `CfgSeries.eq_inv_smul_one_of_isMixScalar`): Proposition 8.15 (LOG-455), item (3): at the focus
  `=λ[ ]`, `0 < λ < ∞`, `λ⁻¹[ ]` is a mix scalar, and the only one.
* **Proofs give points** (`CfgSeries.prod_wire_mem_seqPoints`,
  `CfgSeries.smul_prod_wire_mem_seqPoints`): Theorem 8.20 (LOG-460), items (1) and (3), for
  unit-free multiplicative linear logic: the series `e^π` of a proof with the linking `π`, the
  product of the identities `e^{[i⁺(y), j⁻(y)]}` of its pairs (`CfgSeries.linkSeries_eq`,
  `CfgSeries.prod_wire_eq_exp`), is a point of its conclusion in every interpretation, at every
  focus; at the focus `=λ[ ]`, with `m` binary mix rules each read as `λ⁻¹` times the product of
  the series of its premises, `λ^{-m} e^π` is (`CfgSeries.mixSeries_eq`).
* **Nets** (`CfgSeries.prod_wire_mem_slackUniformPoints`,
  `CfgSeries.smul_prod_wire_mem_slackUniformPoints`): Theorem 8.29 (LOG-468), the inclusions of
  items (1) to (3) that the series of the nets are uniform points: `e^π` for a proof net, at every
  focus, the empty one included, and `λ^{1 - χ} e^π` for a mix net at the focus `=λ[ ]`, where
  `χ` is the number of axiom links minus the number of tensors.
* **The cut rule** (`CfgSeries.expect_mem_seqPoints_cut`): a point `z` of `C, Γ` and a point `w`
  of `C*, Δ` give the point `E_C[z · w]` of `Γ, Δ`.

Package declarations used: `CfgSeries.HasLiteral`, `CfgSeries.HasLiteral.of_mul`,
`CfgSeries.hasLiteral_expect`, `CfgSeries.supportedOn_free_of_not_hasLiteral`,
`CfgSeries.wire`, `CfgSeries.instOneSetExecution` (from `ProductModel.lean`);
`CfgSeries.relabel`, `CfgSeries.relabel_mul`, `CfgSeries.relabel_relabel`,
`CfgSeries.relabel_congr`, `CfgSeries.relabel_of_supportedOn_free`,
`CfgSeries.exists_of_relabel_ne_zero`, `CfgSeries.relabel_expect`,
`CfgSeries.expect_mul_exp_wire` (from `Lists/AtOne/Cfg/Relabelling.lean`);
`Configuration.heads_relabel`, `Configuration.heads_one`, `Configuration.mk_perm`;
`CfgSeries.smul_apply`, `CfgSeries.one_apply_of_ne`, `CfgSeries.smul_mul'`,
`CfgSeries.mul_smul'`, `CfgSeries.single`, `CfgSeries.exp_sum` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgWires.wireConfiguration` (from
`Lists/AtOne/Cfg/Wires.lean`); `Formula`, `Formula.leaves`, `Formula.dual`, `Formula.tensors`,
`Sequent.DistinctLeaves`, `ProofLinking`, `CountedProofLinking`, `IsProofNet`, `IsMixNet` (from
`ProofNets/`); `UniformPoints.SlackInterpretation`, `UniformPoints.slackUniformPoints`,
`UniformPoints.SlackInterpretation.seqPoints`, `UniformPoints.SlackInterpretation.Snake`,
`UniformPoints.SlackInterpretation.flipOn`, `UniformPoints.flipSignsOn`,
`UniformPoints.flipSignsOn_of_mem`, `UniformPoints.flipSignsOn_of_not_mem` (from
`UniformPoints/Slack.lean` and `UniformPoints/SlackSoundness.lean`), with the theorems cited
below; `UniformPoints.IsMixScalar`, `UniformPoints.IsScalar`, `UniformPoints.linkSeries`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open UniformPoints (SlackInterpretation IsMixScalar slackUniformPoints flipSignsOn)
open scoped ENNReal

universe u w

namespace CfgSeries

variable {Sym : Type u}

/-! ## Literals of relabelled series -/

/-- The literals of a relabelled series are those of the series, with their symbols relabelled
and their signs kept. -/
theorem hasLiteral_relabel {ρ : Sym → Sym} {σ : CfgSeries Sym} {a : Sym} {s : Sign}
    (h : HasLiteral (relabel ρ σ) a s) : ∃ b, ρ b = a ∧ HasLiteral σ b s := by
  obtain ⟨D, hD, hp⟩ := h
  obtain ⟨E, rfl, hE⟩ := exists_of_relabel_ne_zero hD
  rw [Configuration.heads_relabel] at hp
  obtain ⟨⟨s', b⟩, hb, hpe⟩ := hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
  exact ⟨b, rfl, E, hE, hb⟩

/-- Relabelling along `swap o l` takes the literals on `o` of a series to `l`, with their
signs. -/
theorem hasLiteral_relabel_swap [DecidableEq Sym] {o l : Sym} {σ : CfgSeries Sym} {t : Sign}
    (hσ : ∀ a s, HasLiteral σ a s → a = o ∧ s = t) {a : Sym} {s : Sign}
    (h : HasLiteral (relabel (Equiv.swap o l) σ) a s) : a = l ∧ s = t := by
  obtain ⟨b, rfl, hb⟩ := hasLiteral_relabel h
  obtain ⟨rfl, rfl⟩ := hσ b s hb
  exact ⟨Equiv.swap_apply_left _ _, rfl⟩

/-- **Renamed series meet as the series do**: for series `u` and `x` whose literals are on `o`,
`E_l[u' · x'] = E_o[u · x]`, where `u'` and `x'` are `u` and `x` renamed `o ↦ l`; the scalar
`E_o[u · x]` has no literal, so the renaming fixes it. -/
theorem expect_relabel_swap_mul [DecidableEq Sym] {o l : Sym} {u x : CfgSeries Sym}
    (hu : ∀ a s, HasLiteral u a s → a = o) (hx : ∀ a s, HasLiteral x a s → a = o) :
    expect {l} (relabel (Equiv.swap o l) u * relabel (Equiv.swap o l) x) = expect {o} (u * x) := by
  have hux : ∀ a s, HasLiteral (u * x) a s → a = o := fun a s h =>
    (HasLiteral.of_mul h).elim (hu a s) (hx a s)
  have himg : ({l} : Set Sym) = Equiv.swap o l '' {o} := by
    rw [Set.image_singleton, Equiv.swap_apply_left]
  rw [← relabel_mul, himg, ← relabel_expect (Equiv.swap o l).injective]
  refine relabel_of_supportedOn_free (supportedOn_free_of_not_hasLiteral fun a _ s h => ?_) _
  obtain ⟨ha, h'⟩ := hasLiteral_expect h
  exact ha (Set.mem_singleton_iff.2 (hux a s h'))

/-! ## Mix scalars -/

/-- The multiples of `[ ]` have no literal. -/
theorem not_hasLiteral_smul_one (c : ℝ≥0∞) (a : Sym) (s : Sign) :
    ¬HasLiteral (c • (1 : CfgSeries Sym)) a s := by
  rintro ⟨E, hE, hp⟩
  by_cases h : E = 1
  · subst h
    rw [Configuration.heads_one] at hp
    exact hp
  · exact hE (by rw [smul_apply, one_apply_of_ne h, mul_zero])

/-- The multiples of `[ ]` are scalars of the model. -/
theorem isScalar_smul_one (c : ℝ≥0∞) :
    UniformPoints.IsScalar (Additive.ofMul (c • (1 : CfgSeries Sym))) :=
  not_hasLiteral_smul_one c

/-- **The mix scalar at the focus `=λ[ ]`** (Paper III at main 556a49f3, Proposition 8.15
(LOG-455), item (3): "`c⁻¹ := λ⁻¹[ ]` is ... a map `⊥ → 1`"): for `0 < λ < ∞`, `λ⁻¹[ ]` is a mix
scalar of the focus that accepts `λ[ ]` alone, as `λ⁻¹[ ] · λ[ ] = [ ]`. -/
theorem isMixScalar_inv_smul_one {r : ℝ≥0∞} (h0 : r ≠ 0) (htop : r ≠ ⊤) :
    IsMixScalar (fun σ : Additive (CfgSeries Sym) => Additive.toMul σ = r • 1)
      (Additive.ofMul (r⁻¹ • (1 : CfgSeries Sym))) := by
  refine ⟨isScalar_smul_one _, fun c _ hc => ?_⟩
  have hc' : Additive.toMul c = r • 1 := hc
  show Additive.ofMul (r⁻¹ • (1 : CfgSeries Sym) * Additive.toMul c) = Additive.ofMul 1
  rw [hc', smul_mul', one_mul, smul_smul, ENNReal.inv_mul_cancel h0 htop, one_smul]

/-- **The only mix scalar at the focus `=λ[ ]`** (Paper III at main 556a49f3, Proposition 8.15
(LOG-455), item (3): "`c⁻¹` is the only map `⊥ → 1`"): for `0 < λ < ∞`, a mix scalar of the
focus that accepts `λ[ ]` alone is `λ⁻¹[ ]`, as it cancels `λ[ ]`. -/
theorem eq_inv_smul_one_of_isMixScalar {r : ℝ≥0∞} (h0 : r ≠ 0) (htop : r ≠ ⊤)
    {d : Additive (CfgSeries Sym)}
    (hd : IsMixScalar (fun σ : Additive (CfgSeries Sym) => Additive.toMul σ = r • 1) d) :
    Additive.toMul d = r⁻¹ • 1 := by
  have h := congrArg Additive.toMul (hd.2 _ (isScalar_smul_one r) rfl)
  change Additive.toMul d * (r • 1) = 1 at h
  rw [mul_smul', mul_one] at h
  calc Additive.toMul d = (r⁻¹ * r) • Additive.toMul d := by
        rw [ENNReal.inv_mul_cancel h0 htop, one_smul]
    _ = r⁻¹ • 1 := by rw [← smul_smul, h]

/-! ## The series of a linking -/

/-- The wire of the model is the exponential of Paper III's wire `[a⁺(y), b⁻(y)]`. -/
theorem wire_eq_exp_neg (a b : Sym) :
    wire a b = exp (single (CfgWires.wireConfiguration .neg a b) 1) :=
  rfl

/-- The same wire, `[b⁻(y), a⁺(y)]`, read from its other end. -/
theorem wire_eq_exp_pos (a b : Sym) :
    wire a b = exp (single (CfgWires.wireConfiguration .pos b a) 1) := by
  rw [wire_eq_exp_neg]
  congr 2
  exact Configuration.mk_perm (List.Perm.swap _ _ [])

/-- **The series of a linking** in the model is `e^π`, the product of the identities
`e^{[i⁺(y), j⁻(y)]}` of its pairs. -/
theorem linkSeries_eq (L : Finset (Sym × Sym)) :
    (UniformPoints.linkSeries L : Additive (CfgSeries Sym)) =
      Additive.ofMul (∏ p ∈ L, wire p.1 p.2) :=
  (ofMul_prod L fun p => wire p.1 p.2).symm

/-- `e^π` is the exponential of the series `∑_{(i, j) ∈ π} [i⁺(y), j⁻(y)]` of the linking. -/
theorem prod_wire_eq_exp (L : Finset (Sym × Sym)) :
    ∏ p ∈ L, wire p.1 p.2 = exp (∑ p ∈ L, single (CfgWires.wireConfiguration .neg p.1 p.2) 1) := by
  rw [exp_sum]
  exact Finset.prod_congr rfl fun p _ => wire_eq_exp_neg p.1 p.2

/-- With `m` mix rules, each read as `λ⁻¹` times the product, the series of a proof with the
linking `π` is `λ^{-m} e^π`. -/
theorem mixSeries_eq (r : ℝ≥0∞) (m : ℕ) (L : Finset (Sym × Sym)) :
    m • Additive.ofMul (r⁻¹ • (1 : CfgSeries Sym)) +
        (UniformPoints.linkSeries L : Additive (CfgSeries Sym)) =
      Additive.ofMul ((r⁻¹) ^ m • ∏ p ∈ L, wire p.1 p.2) := by
  rw [linkSeries_eq, ← ofMul_pow, ← ofMul_mul, smul_pow, one_pow, smul_mul', one_mul]

/-! ## The types of the atoms -/

/-- **A slack type of an atom over `Kar(Cfg)`** (Paper III at main 556a49f3, Definition 8.13
(LOG-453) and Definition 8.17 (LOG-457): "each atom on `({a}, e^{w_a})`"), read in one set of
symbols, on the symbol `o`: its points are series whose literals are `o⁺`, the morphisms from the
unit to the interface `{o}` with the sign `+`, and its tests series whose literals are `o⁻`, and
each test meets each point in an outcome `E_o[u · x]` that the focus `q` accepts. -/
structure AtomType (q : CfgSeries Sym → Prop) (o : Sym) where
  /-- The points. -/
  points : Set (CfgSeries Sym)
  /-- The tests. -/
  tests : Set (CfgSeries Sym)
  /-- The literals of the points are `o⁺`. -/
  hasLiteral_points : ∀ u ∈ points, ∀ a s, HasLiteral u a s → a = o ∧ s = .pos
  /-- The literals of the tests are `o⁻`. -/
  hasLiteral_tests : ∀ x ∈ tests, ∀ a s, HasLiteral x a s → a = o ∧ s = .neg
  /-- Each point meets each test in an outcome `E_o[u · x]` that the focus accepts. -/
  meet : ∀ u ∈ points, ∀ x ∈ tests, q (expect {o} (u * x))

namespace AtomType

variable {q : CfgSeries Sym → Prop} {o : Sym}

/-- The series of the sign `t` of a type of an atom: its points for `+`, its tests for `-`. -/
def side (A : AtomType q o) : Sign → Set (CfgSeries Sym)
  | .pos => A.points
  | .neg => A.tests

theorem hasLiteral_side (A : AtomType q o) {t : Sign} {σ : CfgSeries Sym} (hσ : σ ∈ A.side t)
    {a : Sym} {s : Sign} (h : HasLiteral σ a s) : a = o ∧ s = t := by
  cases t
  · exact A.hasLiteral_points σ hσ a s h
  · exact A.hasLiteral_tests σ hσ a s h

theorem meet_side (A : AtomType q o) {t : Sign} {u x : CfgSeries Sym} (hu : u ∈ A.side t)
    (hx : x ∈ A.side t.flip) : q (expect {o} (u * x)) := by
  cases t
  · exact A.meet u hu x hx
  · rw [mul_comm]
    exact A.meet x hx u hu

variable [DecidableEq Sym]

/-- The series of a leaf `l` of the sign `t`: those of the sign `t` of the type, renamed
`o ↦ l`, in the model. -/
noncomputable def leaf (A : AtomType q o) (l : Sym) (t : Sign) :
    Set (Additive (CfgSeries Sym)) :=
  (fun σ => Additive.ofMul (relabel (Equiv.swap o l) σ)) '' A.side t

end AtomType

/-! ## The interpretations -/

variable [DecidableEq Sym] {Atom : Type w}

/-- **The interpretation by slack types over `Kar(Cfg)` of Definition 8.17** (Paper III at main
556a49f3, Definition 8.17 (LOG-457)), read in one set of symbols, for the signs `s` of the
leaves, their atoms `atom`, and the types `A` of the atoms on `o`: the leaf `l` gets the type of
its atom renamed `o ↦ l` when `s l = +`, and its dual renamed when `s l = -`, the tests as
points and the points as tests. Its focus is `q`, on the series under the product. -/
noncomputable def slackInterpretation (q : CfgSeries Sym → Prop) (s : Sym → Sign) (o : Sym)
    (atom : Sym → Atom) (A : Atom → AtomType q o) :
    SlackInterpretation (fun σ : Additive (CfgSeries Sym) => q (Additive.toMul σ)) s where
  leafPoints l := (A (atom l)).leaf l (s l)
  leafTests l := (A (atom l)).leaf l (s l).flip
  liesOn_leafPoints l u hu a s' h := by
    obtain ⟨σ, hσ, rfl⟩ := hu
    obtain ⟨rfl, rfl⟩ :=
      hasLiteral_relabel_swap (fun _ _ hb => (A (atom l)).hasLiteral_side hσ hb) h
    exact ⟨Set.mem_singleton _, rfl⟩
  liesOn_leafTests l x hx a s' h := by
    obtain ⟨σ, hσ, rfl⟩ := hx
    obtain ⟨rfl, rfl⟩ :=
      hasLiteral_relabel_swap (fun _ _ hb => (A (atom l)).hasLiteral_side hσ hb) h
    exact ⟨Set.mem_singleton _, rfl⟩
  meet_leaf l u hu x hx := by
    obtain ⟨σ, hσ, rfl⟩ := hu
    obtain ⟨τ, hτ, rfl⟩ := hx
    show q (expect {l} (relabel (Equiv.swap o l) σ * relabel (Equiv.swap o l) τ))
    rw [expect_relabel_swap_mul (fun _ _ h => ((A (atom l)).hasLiteral_side hσ h).1)
      (fun _ _ h => ((A (atom l)).hasLiteral_side hτ h).1)]
    exact (A (atom l)).meet_side hσ hτ

/-- The interpretations of Definition 8.17 over `Kar(Cfg)` at the focus `q`, for the signs `s`
and the atoms `atom` of the leaves: one for each choice of the types of the atoms. -/
noncomputable def slackInterpretations (q : CfgSeries Sym → Prop) (s : Sym → Sign) (o : Sym)
    (atom : Sym → Atom) :
    Set (SlackInterpretation (fun σ : Additive (CfgSeries Sym) => q (Additive.toMul σ)) s) :=
  Set.range (slackInterpretation q s o atom)

variable {q : CfgSeries Sym → Prop} {s : Sym → Sign} {o : Sym} {atom : Sym → Atom}

/-- Executing a renamed series beside a wire renames it again: for a series `u` with the literals
on `o` of the sign `t`, `E_a[u' · e^{[a^{-t}(y), b^t(y)]}]` is `u` renamed `o ↦ b`, where `u'` is
`u` renamed `o ↦ a` and `b ≠ a`; by the identity law on series. -/
theorem expect_relabel_swap_mul_exp_wire {a b : Sym} (hab : b ≠ a) (t : Sign) {u : CfgSeries Sym}
    (hu : ∀ c s', HasLiteral u c s' → c = o ∧ s' = t) :
    expect {a} (relabel (Equiv.swap o a) u *
        exp (single (CfgWires.wireConfiguration t a b) 1)) =
      relabel (Equiv.swap o b) u := by
  rw [expect_mul_exp_wire hab t (relabel (Equiv.swap o a) u) fun K hK s' hs' =>
    (hasLiteral_relabel_swap hu ⟨K, hK, hs'⟩).2, relabel_relabel]
  refine relabel_congr fun E hE p hp => ?_
  rw [(hu p.2 p.1 ⟨E, hE, hp⟩).1, Function.comp_apply, Equiv.swap_apply_left,
    Function.update_self, Equiv.swap_apply_left]

/-- **The interpretations of Definition 8.17 have the snake property** (Paper III at main
556a49f3, the identity law of the proof of Theorem 8.3 (LOG-127)): for a leaf `i` of the sign `+`
and a leaf `j` of the sign `-` of the same atom, executing `j` beside the wire `e^{[i⁺(y),
j⁻(y)]}` renames a test of `j`, a point of the type of the atom renamed `o ↦ j`, to the point
renamed `o ↦ i`; and executing `i` renames a test of `i` to a point of `j`. -/
theorem snake_slackInterpretation (A : Atom → AtomType q o) :
    (slackInterpretation q s o atom A).Snake atom := by
  intro i j hi hj hij hne
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hx
    rw [hj] at hu
    show Additive.ofMul (expect {j} (relabel (Equiv.swap o j) u * wire i j)) ∈
      (A (atom i)).leaf i (s i)
    rw [wire_eq_exp_pos, expect_relabel_swap_mul_exp_wire hne .pos
      fun _ _ h => (A (atom j)).hasLiteral_side hu h]
    exact ⟨u, by rw [hi, hij]; exact hu, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := hy
    rw [hi] at hu
    show Additive.ofMul (expect {i} (relabel (Equiv.swap o i) u * wire i j)) ∈
      (A (atom j)).leaf j (s j)
    rw [wire_eq_exp_neg, expect_relabel_swap_mul_exp_wire (Ne.symm hne) .neg
      fun _ _ h => (A (atom i)).hasLiteral_side hu h]
    exact ⟨u, by rw [hj, ← hij]; exact hu, rfl⟩

/-- **Every interpretation of Definition 8.17 has the snake property**, by the identity law
(`snake_slackInterpretation`). -/
theorem snake_of_mem_slackInterpretations {T : SlackInterpretation
    (fun σ : Additive (CfgSeries Sym) => q (Additive.toMul σ)) s}
    (hT : T ∈ slackInterpretations q s o atom) : T.Snake atom := by
  obtain ⟨A, rfl⟩ := hT
  exact snake_slackInterpretation A

/-- **The interpretation seen from the other premise of a cut** (Paper III at main 556a49f3,
Definition 8.17 (LOG-457): "A cut first renames the packed symbols of the cut formula in one
premise to those in the other"): with the signs on `X` flipped, the interpretation of Definition
8.17 gives each leaf of `X` the dual of its type. -/
theorem flipOn_slackInterpretation (A : Atom → AtomType q o) (X : Finset Sym) :
    (slackInterpretation q s o atom A).flipOn X =
      slackInterpretation q (flipSignsOn s X) o atom A := by
  refine UniformPoints.SlackInterpretation.ext (funext fun a => ?_) (funext fun a => ?_)
  · by_cases ha : a ∈ X
    · show (if a ∈ X then _ else _) = (A (atom a)).leaf a (flipSignsOn s X a)
      rw [ite_eq_left ha, UniformPoints.flipSignsOn_of_mem ha]
      rfl
    · show (if a ∈ X then _ else _) = (A (atom a)).leaf a (flipSignsOn s X a)
      rw [ite_eq_right ha, UniformPoints.flipSignsOn_of_not_mem ha]
      rfl
  · by_cases ha : a ∈ X
    · show (if a ∈ X then _ else _) = (A (atom a)).leaf a (flipSignsOn s X a).flip
      rw [ite_eq_left ha, UniformPoints.flipSignsOn_of_mem ha]
      exact congrArg ((A (atom a)).leaf a) (Sign.flip_flip (s a)).symm
    · show (if a ∈ X then _ else _) = (A (atom a)).leaf a (flipSignsOn s X a).flip
      rw [ite_eq_right ha, UniformPoints.flipSignsOn_of_not_mem ha]
      rfl

/-! ## Proofs give points -/

/-- **The series of a proof is a point of its conclusion over `Kar(Cfg)`** (Paper III at main
556a49f3, Theorem 8.20 (LOG-460), item (1), for unit-free multiplicative linear logic): for a
proof with the linking `π` of a sequent with distinct leaves, `e^π` is a point of the sequent in
every interpretation of Definition 8.17, at every focus. Through
`UniformPoints.SlackInterpretation.linkSeries_mem_seqPoints`. -/
theorem prod_wire_mem_seqPoints (A : Atom → AtomType q o) {Γ : List (Formula Sym)}
    {L : Finset (Sym × Sym)} (h : ProofLinking atom s false Γ L)
    (hΓ : Sequent.DistinctLeaves Γ) :
    Additive.ofMul (∏ p ∈ L, wire p.1 p.2) ∈ (slackInterpretation q s o atom A).seqPoints Γ := by
  rw [← linkSeries_eq]
  exact UniformPoints.SlackInterpretation.linkSeries_mem_seqPoints
    (snake_slackInterpretation A) h hΓ

/-- **The series of a proof with mix rules at the focus `=λ[ ]`** (Paper III at main 556a49f3,
Theorem 8.20 (LOG-460), item (3), for unit-free multiplicative linear logic with the binary mix
rule): for `0 < λ < ∞`, reading each binary mix rule as `λ⁻¹` times the product of the series of
its premises, a proof with the linking `π` and `m` binary mix rules has the series `λ^{-m} e^π`,
a point of its conclusion in every interpretation of Definition 8.17. Through
`UniformPoints.SlackInterpretation.mixSeries_mem_seqPoints` and the mix scalar
`isMixScalar_inv_smul_one`. -/
theorem smul_prod_wire_mem_seqPoints {r : ℝ≥0∞} (h0 : r ≠ 0) (htop : r ≠ ⊤)
    (A : Atom → AtomType (· = r • 1) o) {m : ℕ} {Γ : List (Formula Sym)}
    {L : Finset (Sym × Sym)} (h : CountedProofLinking atom s m Γ L)
    (hΓ : Sequent.DistinctLeaves Γ) :
    Additive.ofMul ((r⁻¹) ^ m • ∏ p ∈ L, wire p.1 p.2) ∈
      (slackInterpretation (· = r • 1) s o atom A).seqPoints Γ := by
  rw [← mixSeries_eq]
  exact UniformPoints.SlackInterpretation.mixSeries_mem_seqPoints (snake_slackInterpretation A)
    h (fun _ => isMixScalar_inv_smul_one h0 htop) hΓ

/-- **Proof nets give uniform points over `Kar(Cfg)`** (Paper III at main 556a49f3, Theorem
8.29 (LOG-468), the inclusion "the series of its proof nets are uniform points" of items (1) and
(2)): for a proof net `π` of `F`, `e^π` is a uniform point of `⊢ F` for the interpretations of
Definition 8.17, at every focus, the empty one included. Through
`UniformPoints.IsProofNet.linkSeries_mem_slackUniformPoints`, which uses sequentialization. -/
theorem prod_wire_mem_slackUniformPoints {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsProofNet atom s F L) :
    Additive.ofMul (∏ p ∈ L, wire p.1 p.2) ∈
      slackUniformPoints (slackInterpretations q s o atom) [F] := by
  rw [← linkSeries_eq]
  exact UniformPoints.IsProofNet.linkSeries_mem_slackUniformPoints
    (fun _ hT => snake_of_mem_slackInterpretations hT) h

/-- **Mix nets give uniform points at the focus `=λ[ ]`** (Paper III at main 556a49f3, Theorem
8.29 (LOG-468), the inclusion "the series `λ^{1 - χ} e^π`, for `π` a mix net, are uniform points"
of item (3)): for `0 < λ < ∞` and a mix net `π` of a formula `F` with `t` tensors,
`λ^{-(|π| - t - 1)} e^π = λ^{1 - χ} e^π`, where `χ = |π| - t`, is a uniform point of `⊢ F` for
the interpretations of Definition 8.17. Through
`UniformPoints.IsMixNet.mixSeries_mem_slackUniformPoints`, which uses Fleury and Retoré's
theorem. -/
theorem smul_prod_wire_mem_slackUniformPoints {r : ℝ≥0∞} (h0 : r ≠ 0) (htop : r ≠ ⊤)
    {F : Formula Sym} {L : Finset (Sym × Sym)} (h : IsMixNet atom s F L) :
    Additive.ofMul ((r⁻¹) ^ (L.card - F.tensors - 1) • ∏ p ∈ L, wire p.1 p.2) ∈
      slackUniformPoints (slackInterpretations (· = r • 1) s o atom) [F] := by
  rw [← mixSeries_eq]
  exact UniformPoints.IsMixNet.mixSeries_mem_slackUniformPoints
    (fun _ hT => snake_of_mem_slackInterpretations hT) (isMixScalar_inv_smul_one h0 htop) h

/-- **The cut rule over `Kar(Cfg)`** (Paper III at main 556a49f3, Theorem 8.20 (LOG-460): "No
cut elimination is used"), read in one set of symbols: the cut formula `C*` of the second premise
has the leaves of `C` with their signs flipped. If `z` is a point of `C, Γ` in an interpretation
of Definition 8.17, and `w` a point of `C*, Δ` in the interpretation for the flipped signs, then
`E_C[z · w]` is a point of `Γ, Δ`. Through `UniformPoints.SlackInterpretation.cut_mem_seqPoints`
and `flipOn_slackInterpretation`. -/
theorem expect_mem_seqPoints_cut (A : Atom → AtomType q o) {C : Formula Sym}
    {Γ Δ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (C :: (Γ ++ Δ)))
    {z w : CfgSeries Sym}
    (hz : Additive.ofMul z ∈ (slackInterpretation q s o atom A).seqPoints (C :: Γ))
    (hw : Additive.ofMul w ∈
      (slackInterpretation q (flipSignsOn s C.leaves) o atom A).seqPoints (C.dual :: Δ)) :
    Additive.ofMul (expect ↑C.leaves (z * w)) ∈
      (slackInterpretation q s o atom A).seqPoints (Γ ++ Δ) := by
  rw [← flipOn_slackInterpretation] at hw
  exact (slackInterpretation q s o atom A).cut_mem_seqPoints hd hz hw

end CfgSeries

end Contraction.AtOne
