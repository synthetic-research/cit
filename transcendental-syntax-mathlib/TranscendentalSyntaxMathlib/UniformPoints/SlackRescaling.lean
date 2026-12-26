import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Tactic.Ring
import TranscendentalSyntaxMathlib.ProofNets.LinkingCounts
import TranscendentalSyntaxMathlib.UniformPoints.SlackSoundness

/-!
# Rescaling the interpretations by slack types

Paper III (Logic) at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (3) at `=λ[ ]`,
`app-proofs-configurations.tex`: "Send an interpretation `I` at `=λ[ ]` to the interpretation `I'`
at `=[ ]` with the same points and the tests divided by `λ`. By induction, the points of a formula
`F` in `I` are `λ^{c(F)}` times those in `I'`, and its tests `λ^{1 - c(F)}` times, with
`c(α) = 0`, `c(α*) = 1`, `c(G ⊗ H) = c(G) + c(H)`, `c(G ⅋ H) = c(G) + c(H) - 1` [...] For a
sequent `c = 1 - χ`, by counting leaves, tensors and pars. So the uniform points at `=λ[ ]` are
`λ^{1 - χ}` times those at `=[ ]`." Read over every model of the rules of `Execution.lean`, with
an invertible scalar `v`, an additive unit of the model whose value and inverse have no literal,
in place of `λ[ ]`, and the sum of the model in place of the product.

* **The exponent** (`scaleExponent`, `scaleExponent_eq`, `scaleExponent_eq_of_isLinking`): the
  paper's `c`: `0` at a leaf of the sign `+`, an atom `α`, `1` at a leaf of the sign `-`, a dual
  `α*`, the sum at a tensor and the sum minus one at a par. For distinct leaves it is one plus the
  number of tensors minus the number of positive leaves; a linking of the leaves has one pair per
  positive leaf (`IsLinking.card_filter_pos`), so `c = 1 - χ`.
* **Invertible scalars** (`isScalar_zsmul`, `execute_vadd`, `liesOn_vadd_iff`, `vadd_add_vadd`,
  `vadd_set_add_vadd_set`, `forall_mem_vadd_set_execute`, `mapsOn_vadd`): the multiples `n v`,
  `n ∈ ℤ`, of an invertible scalar are scalars; adding one commutes with execution and keeps every
  interface; so the maps between two interfaces move by `e` when the four sets that define them
  move by amounts that match, `a + e = b` and `c + e = d`.
* **Rescalings** (`SlackInterpretation.IsRescaling`,
  `SlackInterpretation.IsRescaling.points_tests_eq`,
  `SlackInterpretation.IsRescaling.seqPoints_eq`): `T` rescales `T'` by `v` when at each leaf `a`
  its points are those of `T'` moved by `c(a) v` and its tests moved by `(1 - c(a)) v`: the
  paper's "the same points and the tests divided by `λ`", read at the leaves, where a leaf of the
  sign `-` has the dual type, its points the tests of the atom. Then, by induction, the points of
  every formula `F` move by `c(F) v` and its tests by `(1 - c(F)) v`, the four checks at a tensor
  and a par being the paper's "the exponents [...] match"; and for a sequent `G, Γ` with distinct
  leaves, through the par of the sequent (`SlackInterpretation.seqPoints_eq_points_par`), the
  points move by `c v`, `c` the exponent of the par.
* **Uniform points** (`slackUniformPoints_eq_vadd`): when every interpretation of each of two
  classes rescales or is rescaled by one of the other, the uniform points of `G, Γ` with distinct
  leaves in the first class are those in the second moved by `c v`. This is the paper's "So the
  uniform points at `=λ[ ]` are `λ^{1 - χ}` times those at `=[ ]`", and it needs both directions
  of the paper's map.

The interpretations over `Kar(Cfg)` and the converse of Theorem 8.29(3) at `=λ[ ]` that use these
are in `Lists/AtOne/Cfg/Logic/Rescaling.lean`.

Core declarations used: `Sign`, `Sign.pos`, `Sign.neg`. Package declarations used: `Formula`,
`Formula.leaf`, `Formula.tensor`, `Formula.par`, `Formula.leaves`, `Formula.DistinctLeaves`,
`Formula.tensors`, `Sequent.par`, `Sequent.DistinctLeaves`, `IsLinking`,
`IsLinking.card_filter_pos` (from `ProofNets/`); `OneSetExecution`, `OneSetExecution.execute`,
`IsScalar`, `IsScalar.add`, `IsScalar.liesOn`, `IsScalar.noLiteralOn`, `isScalar_zero`, `LiesOn`,
`LiesOn.add`, `execute_add_of_noLiteralOn` (from `Execution.lean`); `mapsOn`,
`SlackInterpretation`, `SlackInterpretation.leafPoints`, `SlackInterpretation.leafTests`,
`SlackInterpretation.points`, `SlackInterpretation.tests`, `SlackInterpretation.points_tensor`,
`SlackInterpretation.tests_tensor`, `SlackInterpretation.points_par`,
`SlackInterpretation.tests_par`, `SlackInterpretation.seqPoints`, `slackUniformPoints` (from
`Slack.lean`); `SlackInterpretation.seqPoints_eq_points_par` (from `SlackSoundness.lean`).
-/

namespace Contraction.UniformPoints

open TranscendentalSyntax (Sign)
open TranscendentalSyntax.ProofNets
open OneSetExecution
open scoped Pointwise

universe u v w

variable {Sym : Type u} {Ser : Type v} [AddCommMonoid Ser] [OneSetExecution Sym Ser]

/-! ## The exponent -/

/-- **The exponent of the rescaling** (Paper III at main 53df42cb, the proof of Theorem 8.29
(LOG-468), item (3) at `=λ[ ]`: "`c(α) = 0`, `c(α*) = 1`, `c(G ⊗ H) = c(G) + c(H)`,
`c(G ⅋ H) = c(G) + c(H) - 1`"): `0` at a leaf of the sign `+`, `1` at a leaf of the sign `-`, the
sum at a tensor and the sum minus one at a par. -/
def scaleExponent (s : Sym → Sign) : Formula Sym → ℤ
  | .leaf a => match s a with
    | .pos => 0
    | .neg => 1
  | .tensor G H => scaleExponent s G + scaleExponent s H
  | .par G H => scaleExponent s G + scaleExponent s H - 1

/-- **The exponent by counting** (Paper III at main 53df42cb, the proof of Theorem 8.29
(LOG-468), item (3) at `=λ[ ]`: "by counting leaves, tensors and pars"): for distinct leaves, the
exponent is one plus the number of tensors minus the number of positive leaves. -/
theorem scaleExponent_eq [DecidableEq Sym] (s : Sym → Sign) :
    ∀ {F : Formula Sym}, F.DistinctLeaves →
      scaleExponent s F = 1 + F.tensors - (F.leaves.filter fun a => s a = .pos).card
  | .leaf a, _ => by
    cases h : s a <;>
      simp [scaleExponent, Formula.tensors, Formula.leaves, Finset.filter_singleton, h]
  | .tensor G H, ⟨hG, hH, hGH⟩ => by
    rw [scaleExponent, scaleExponent_eq s hG, scaleExponent_eq s hH, Formula.tensors,
      Formula.leaves, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hGH)]
    push_cast
    ring
  | .par G H, ⟨hG, hH, hGH⟩ => by
    rw [scaleExponent, scaleExponent_eq s hG, scaleExponent_eq s hH, Formula.tensors,
      Formula.leaves, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hGH)]
    push_cast
    ring

/-- **`c = 1 - χ`** (Paper III at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (3) at
`=λ[ ]`: "For a sequent `c = 1 - χ`"): for a formula with distinct leaves and a linking `L` of
its leaves, the exponent is one plus the number of tensors minus the number of pairs, as `L` has
one pair per positive leaf. -/
theorem scaleExponent_eq_of_isLinking [DecidableEq Sym] {Atom : Type w} {atom : Sym → Atom}
    {s : Sym → Sign} {F : Formula Sym} (hF : F.DistinctLeaves) {L : Finset (Sym × Sym)}
    (hL : IsLinking atom s F.leaves L) : scaleExponent s F = 1 + F.tensors - L.card := by
  rw [scaleExponent_eq s hF, hL.card_filter_pos]

/-! ## Invertible scalars -/

/-- The multiples `n v`, `n ∈ ℤ`, of an additive unit `v` whose value and inverse are scalars are
scalars. -/
theorem isScalar_zsmul {v : AddUnits Ser} (hv : IsScalar (v : Ser))
    (hv' : IsScalar ((-v : AddUnits Ser) : Ser)) (n : ℤ) :
    IsScalar ((n • v : AddUnits Ser) : Ser) := by
  induction n using Int.induction_on with
  | zero => rw [zero_zsmul, AddUnits.val_zero]; exact isScalar_zero
  | succ k ih => rw [add_zsmul, one_zsmul, AddUnits.val_add]; exact ih.add hv
  | pred k ih => rw [sub_zsmul, one_zsmul, AddUnits.val_add]; exact ih.add hv'

/-- **A scalar passes through execution**: executing `R` on a series moved by a unit whose value
is a scalar moves the execution by the unit. -/
theorem execute_vadd {w : AddUnits Ser} (hw : IsScalar (w : Ser)) (R : Set Sym) (σ : Ser) :
    execute R (w +ᵥ σ) = w +ᵥ execute R σ := by
  simp only [AddUnits.vadd_def, vadd_eq_add]
  exact execute_add_of_noLiteralOn R σ (hw.noLiteralOn R)

/-- **An invertible scalar keeps every interface**: a series moved by a unit whose value and
inverse are scalars lies on an interface exactly when the series does. -/
theorem liesOn_vadd_iff {w : AddUnits Ser} (hw : IsScalar (w : Ser))
    (hw' : IsScalar ((-w : AddUnits Ser) : Ser)) {σ : Ser} {t : Sym → Sign} {R : Set Sym} :
    LiesOn (w +ᵥ σ) t R ↔ LiesOn σ t R := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← neg_vadd_vadd w σ]
    simp only [AddUnits.vadd_def, vadd_eq_add] at h ⊢
    exact (hw'.liesOn t R).add h
  · simp only [AddUnits.vadd_def, vadd_eq_add]
    exact (hw.liesOn t R).add h

/-- The sum of two moved series is their sum moved by the sum of the units. -/
theorem vadd_add_vadd (a b : AddUnits Ser) (x y : Ser) :
    (a +ᵥ x) + (b +ᵥ y) = (a + b) +ᵥ (x + y) := by
  simp only [AddUnits.vadd_def, vadd_eq_add, AddUnits.val_add]
  abel

/-- The sums of the members of two moved sets are the sums moved by the sum of the units. -/
theorem vadd_set_add_vadd_set (a b : AddUnits Ser) (S S' : Set Ser) :
    (a +ᵥ S) + (b +ᵥ S') = (a + b) +ᵥ (S + S') := by
  ext z
  simp only [Set.mem_add, Set.mem_vadd_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, (vadd_add_vadd a b x y).symm⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, vadd_add_vadd a b x y⟩

/-- **The condition of a map, moved**: with `a + e = b` and `b` a scalar, the members of `U`
moved by `a`, executed beside `z` moved by `e`, give members of `V` moved by `b` exactly when the
members of `U` executed beside `z` give members of `V`. -/
theorem forall_mem_vadd_set_execute {a b e : AddUnits Ser} (hb : IsScalar (b : Ser))
    (hab : a + e = b) (R : Set Sym) (U V : Set Ser) (z : Ser) :
    (∀ u ∈ a +ᵥ U, execute R (u + (e +ᵥ z)) ∈ b +ᵥ V) ↔ ∀ u ∈ U, execute R (u + z) ∈ V := by
  rw [← Set.image_vadd, Set.forall_mem_image]
  refine forall₂_congr fun u _ => ?_
  rw [vadd_add_vadd, hab, execute_vadd hb, Set.vadd_mem_vadd_set_iff]

/-- **Maps move with their sets**: if the four sets that define the maps between two interfaces
move by `a`, `b`, `c` and `d`, with `a + e = b` and `c + e = d`, the maps move by `e`. -/
theorem mapsOn_vadd {t : Sym → Sign} {P Q : Set Sym} {U V' V U' : Set Ser}
    {a b c d e : AddUnits Ser} (ha : IsScalar (a : Ser)) (hc : IsScalar (c : Ser))
    (he : IsScalar (e : Ser)) (he' : IsScalar ((-e : AddUnits Ser) : Ser)) (hab : a + e = b)
    (hcd : c + e = d) :
    mapsOn t P Q (a +ᵥ U) (b +ᵥ V') (c +ᵥ V) (d +ᵥ U') = e +ᵥ mapsOn t P Q U V' V U' := by
  have hb : IsScalar (b : Ser) := by rw [← hab, AddUnits.val_add]; exact ha.add he
  have hd : IsScalar (d : Ser) := by rw [← hcd, AddUnits.val_add]; exact hc.add he
  ext z
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  obtain ⟨z', rfl⟩ : ∃ z', z = e +ᵥ z' := ⟨-e +ᵥ z, (vadd_neg_vadd e z).symm⟩
  rw [neg_vadd_vadd]
  simp only [mapsOn, Set.mem_ofPred_eq]
  rw [liesOn_vadd_iff he he', forall_mem_vadd_set_execute hb hab,
    forall_mem_vadd_set_execute hd hcd]

/-! ## Rescalings -/

namespace SlackInterpretation

variable [DecidableEq Sym] {q q' : Ser → Prop} {s : Sym → Sign}

/-- **A rescaling** (Paper III at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (3) at
`=λ[ ]`: "Send an interpretation `I` at `=λ[ ]` to the interpretation `I'` at `=[ ]` with the same
points and the tests divided by `λ`"): `T` rescales `T'` by the invertible scalar `v` when, at
each leaf `a`, its points are those of `T'` moved by `c(a) v` and its tests by `(1 - c(a)) v`: at
a leaf of the sign `+` the points agree and the tests move by `v`; at a leaf of the sign `-`,
whose points are the tests of the atom, the points move by `v` and the tests agree. The foci do
not enter. -/
structure IsRescaling (T : SlackInterpretation q s) (T' : SlackInterpretation q' s)
    (v : AddUnits Ser) : Prop where
  /-- The value of `v` is a scalar. -/
  isScalar : IsScalar (v : Ser)
  /-- The inverse of `v` is a scalar. -/
  isScalar_neg : IsScalar ((-v : AddUnits Ser) : Ser)
  /-- The points at each leaf move by `c(a) v`. -/
  leafPoints_eq : ∀ a, T.leafPoints a = scaleExponent s (.leaf a) • v +ᵥ T'.leafPoints a
  /-- The tests at each leaf move by `(1 - c(a)) v`. -/
  leafTests_eq : ∀ a, T.leafTests a = (1 - scaleExponent s (.leaf a)) • v +ᵥ T'.leafTests a

variable {T : SlackInterpretation q s} {T' : SlackInterpretation q' s} {v : AddUnits Ser}

/-- **The types of the formulas move** (Paper III at main 53df42cb, the proof of Theorem 8.29
(LOG-468), item (3) at `=λ[ ]`: "By induction, the points of a formula `F` in `I` are `λ^{c(F)}`
times those in `I'`, and its tests `λ^{1 - c(F)}` times"): under a rescaling by `v`, the points of
every formula `F` move by `c(F) v` and its tests by `(1 - c(F)) v`. At a tensor the points are
sums and the tests maps, at a par the tests are sums and the points maps, and the amounts match
(`mapsOn_vadd`). -/
theorem IsRescaling.points_tests_eq (h : T.IsRescaling T' v) : ∀ F : Formula Sym,
    T.points F = scaleExponent s F • v +ᵥ T'.points F ∧
      T.tests F = (1 - scaleExponent s F) • v +ᵥ T'.tests F
  | .leaf a => ⟨h.leafPoints_eq a, h.leafTests_eq a⟩
  | .tensor G H => by
    obtain ⟨hpG, htG⟩ := h.points_tests_eq G
    obtain ⟨hpH, htH⟩ := h.points_tests_eq H
    have hs := isScalar_zsmul h.isScalar h.isScalar_neg
    refine ⟨?_, ?_⟩
    · rw [points_tensor, points_tensor, hpG, hpH, vadd_set_add_vadd_set, ← add_zsmul]
      rfl
    · rw [tests_tensor, tests_tensor, hpG, htH, hpH, htG]
      refine mapsOn_vadd (hs _) (hs _) (hs _) (by rw [← neg_zsmul]; exact hs _) ?_ ?_
      · rw [← add_zsmul]
        congr 1
        simp only [scaleExponent]
        ring
      · rw [← add_zsmul]
        congr 1
        simp only [scaleExponent]
        ring
  | .par G H => by
    obtain ⟨hpG, htG⟩ := h.points_tests_eq G
    obtain ⟨hpH, htH⟩ := h.points_tests_eq H
    have hs := isScalar_zsmul h.isScalar h.isScalar_neg
    refine ⟨?_, ?_⟩
    · rw [points_par, points_par, htG, hpH, htH, hpG]
      refine mapsOn_vadd (hs _) (hs _) (hs _) (by rw [← neg_zsmul]; exact hs _) ?_ ?_
      · rw [← add_zsmul]
        congr 1
        simp only [scaleExponent]
        ring
      · rw [← add_zsmul]
        congr 1
        simp only [scaleExponent]
        ring
    · rw [tests_par, tests_par, htG, htH, vadd_set_add_vadd_set, ← add_zsmul]
      congr 2
      simp only [scaleExponent]
      ring

/-- **The points of a sequent move**: under a rescaling by `v`, the points of a sequent `G, Γ`
with distinct leaves, those of the par of the sequent, move by `c v`, `c` the exponent of the
par. -/
theorem IsRescaling.seqPoints_eq (h : T.IsRescaling T' v) {G : Formula Sym}
    {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) :
    T.seqPoints (G :: Γ) = scaleExponent s (Sequent.par G Γ) • v +ᵥ T'.seqPoints (G :: Γ) := by
  rw [T.seqPoints_eq_points_par hd, T'.seqPoints_eq_points_par hd]
  exact (h.points_tests_eq _).1

end SlackInterpretation

/-- **The uniform points move** (Paper III at main 53df42cb, the proof of Theorem 8.29 (LOG-468),
item (3) at `=λ[ ]`: "So the uniform points at `=λ[ ]` are `λ^{1 - χ}` times those at `=[ ]`"):
if every interpretation of the class `I` rescales one of `I'` by `v`, and every interpretation of
`I'` is rescaled by one of `I`, the uniform points of a sequent `G, Γ` with distinct leaves in `I`
are those in `I'` moved by `c v`, `c` the exponent of the par of the sequent. -/
theorem slackUniformPoints_eq_vadd [DecidableEq Sym] {q q' : Ser → Prop} {s : Sym → Sign}
    {I : Set (SlackInterpretation q s)} {I' : Set (SlackInterpretation q' s)} {v : AddUnits Ser}
    (hI : ∀ T ∈ I, ∃ T' ∈ I', T.IsRescaling T' v) (hI' : ∀ T' ∈ I', ∃ T ∈ I, T.IsRescaling T' v)
    {G : Formula Sym} {Γ : List (Formula Sym)} (hd : Sequent.DistinctLeaves (G :: Γ)) :
    slackUniformPoints I (G :: Γ) =
      scaleExponent s (Sequent.par G Γ) • v +ᵥ slackUniformPoints I' (G :: Γ) := by
  ext z
  rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  constructor
  · intro hz T' hT'
    obtain ⟨T, hT, hTT'⟩ := hI' T' hT'
    have hzT := hz T hT
    rwa [hTT'.seqPoints_eq hd, Set.mem_vadd_set_iff_neg_vadd_mem] at hzT
  · intro hz T hT
    obtain ⟨T', hT', hTT'⟩ := hI T hT
    rw [hTT'.seqPoints_eq hd, Set.mem_vadd_set_iff_neg_vadd_mem]
    exact hz T' hT'

end Contraction.UniformPoints
