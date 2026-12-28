import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic
import TranscendentalSyntaxMathlib.Algebra.Characters
import TranscendentalSyntaxMathlib.Algebra.GroupoidPolynomials

/-!
# Cycles and holonomy

Paper I (Structure) at main c21fa109, Section "What a context can see", subsection "Counts": the
cycles of an automorphism of a shape, their lengths and their holonomies, defined before Theorem
"Counts compose" (STR-127), with the paper's remark that starting a cycle at its next leaf
conjugates the holonomy, so that the value of a character at it does not depend on the starting
leaf. Everything holds for every polynomial `F` from `I` to `J` and every groupoid `X` over `I`.

* `homPow β n`: the power `βⁿ` of an endomorphism `β`, read in Mathlib's monoid `End b`, with
  `homPow_succ`, `homPow_succ'` and `homPow_comm`.
* `GroupoidPolynomial.leaves_map_homPow`: `(βⁿ)_* = (β_*)ⁿ` on the leaves of a shape.
* `GroupoidPolynomial.cycleLength β s`: the **length** `|c|` of the cycle `c` of `β` through the
  leaf `s`, Mathlib's minimal period of `s` under `β_*`. `cycleLength_pos`: it is at least `1`;
  `leaves_map_homPow_cycleLength`: `(βˡ)_*` fixes `s`; `cycleLength_leaves_map` and
  `cycleLength_of_sameCycle`: the leaves of one cycle give one length.
* `GroupoidPolynomial.holonomy β s`: the **holonomy** `hol_c(β) ∈ Aut(polin(s))` of `β` around
  its cycle `c` through `s`, starting at `s`. `inputPath β n s`: the composite
  `polin(β_{u_n}) ⋯ polin(β_{u_1})` along the leaves `u_1 = s` and `u_{i+1} = β_* u_i`;
  `input_map_liftTo_homPow` and `holonomy_hom_eq_inputPath`: the holonomy is that composite for
  `n = |c|`, the paper's definition.
* `GroupoidPolynomial.holonomy_leaves_map`: **starting from `u_2 = β_* u_1` conjugates the
  holonomy by `polin(β_{u_1})`**. So the character of `X` takes one value at the holonomies of the
  leaves of one cycle (`character_holonomy_leaves_map`, `characterSeries_holonomy_leaves_map`,
  `character_holonomy_of_sameCycle` and `characterSeries_holonomy_of_sameCycle`).
* `GroupoidPolynomial.Cycles β`: the **cycles** of `β`, the classes of the leaves under Mathlib's
  `Equiv.Perm.SameCycle` for `β_*`. `Cycles.length` and `Cycles.characterSeries X`: the length of
  a cycle `c`, and the series `χ_X(polin(u_c); hol_c(β))` for any leaf `u_c` of `c`.

Readings of the paper's text:
* Paper I's polynomials from `ℛ` to `ℛ` are read as polynomials from any groupoid `I` to any
  groupoid `J`, and an automorphism `β ∈ Aut(b)` as a morphism `β : b ⟶ b` of shapes.
* A cycle `c = (u_1, …, u_l)` of the permutation `β_*` is read as its set of leaves, a class of
  `Equiv.Perm.SameCycle`, whose leaves come in the order `u_{i+1} = β_* u_i`; a leaf that `β_*`
  fixes is a cycle of length `1`. The holonomy is a function of the starting leaf `u_1`.
* The composite `polin(β_{u_l}) ⋯ polin(β_{u_2}) polin(β_{u_1})` applies `polin(β_{u_1})` first;
  in Lean's diagrammatic order it is `polin(β_{u_1}) ≫ ⋯ ≫ polin(β_{u_l})`, from `polin(u_1)` to
  `polin((β_*)ˡ u_1)`, a leaf equal to `u_1`. The holonomy is defined as the input of the lift at
  `u_1` of `βˡ`, an element of Mathlib's group `Aut (polin(u_1))`, and `holonomy_hom_eq_inputPath`
  shows that it is that composite.
* "Starting from `u_2` instead conjugates it by `polin(β_{u_1})`" is read with Mathlib's
  `Aut.autMulEquivOfIso` of the isomorphism `polin(β_{u_1}) : polin(u_1) ≅ polin(u_2)`:
  `hol_{u_2}(β) = polin(β_{u_1}) hol_{u_1}(β) polin(β_{u_1})⁻¹`. "The value of a character at it"
  is read as the numbers `χ_X(n, polin(u); hol(β))`, for every `n`, and the series
  `χ_X(polin(u); hol(β))`.

The package declarations used are `GroupoidPolynomial` with `leaf`, `liftTo` and `leavesEquiv`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`); `GroupoidOver.character`,
`GroupoidOver.characterSeries`, `GroupoidOver.character_autMulEquivOfIso` and
`GroupoidOver.characterSeries_autMulEquivOfIso`
(`TranscendentalSyntaxMathlib/Algebra/Characters.lean`); and `GroupoidOver`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂ u' v' w' u'' v''

/-! ### Powers of an endomorphism -/

section Powers

variable {C : Type u''} [Category.{v''} C] {b : C}

/-- The power `βⁿ = β ≫ ⋯ ≫ β` of an endomorphism `β`, read in Mathlib's monoid `End b`. -/
def homPow (β : b ⟶ b) (n : ℕ) : b ⟶ b :=
  (End.of β ^ n).asHom

/-- `β⁰` is the identity. -/
@[simp] theorem homPow_zero (β : b ⟶ b) : homPow β 0 = 𝟙 b := by
  simp [homPow]

/-- `βⁿ⁺¹ = β ≫ βⁿ`. -/
theorem homPow_succ (β : b ⟶ b) (n : ℕ) : homPow β (n + 1) = β ≫ homPow β n := by
  simp [homPow, pow_succ]

/-- `βⁿ⁺¹ = βⁿ ≫ β`. -/
theorem homPow_succ' (β : b ⟶ b) (n : ℕ) : homPow β (n + 1) = homPow β n ≫ β := by
  simp [homPow, pow_succ']

/-- `β` commutes with its powers. -/
theorem homPow_comm (β : b ⟶ b) (n : ℕ) : β ≫ homPow β n = homPow β n ≫ β := by
  rw [← homPow_succ, homPow_succ']

end Powers

namespace GroupoidPolynomial

variable {I : Type u₁} [Groupoid.{v₁} I] {J : Type u₂} [Groupoid.{v₂} J]
  (F : GroupoidPolynomial.{u, v, w} I J) {b : F.Shape}

/-! ### Cycles and their lengths -/

/-- `(βⁿ)_* = (β_*)ⁿ`: the bijection of the leaves of a power is the power of the bijection. -/
theorem leaves_map_homPow (β : b ⟶ b) (n : ℕ) (s : F.leaves.obj b) :
    F.leaves.map (homPow β n) s = (F.leavesEquiv β)^[n] s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [homPow_succ, Functor.map_comp_apply, ih, Function.iterate_succ_apply]
    rfl

/-- Every leaf lies on a cycle of `β_*`: the leaves are finite and `β_*` is a bijection. -/
theorem mem_periodicPts (β : b ⟶ b) (s : F.leaves.obj b) :
    s ∈ Function.periodicPts (F.leavesEquiv β) :=
  (F.leavesEquiv β).injective.mem_periodicPts s

/-- The **length** `|c|` of the cycle `c` of `β` through the leaf `s`: the least `l ≥ 1` with
`(β_*)ˡ s = s`, Mathlib's minimal period of `s` under `β_*`. -/
noncomputable def cycleLength (β : b ⟶ b) (s : F.leaves.obj b) : ℕ :=
  Function.minimalPeriod (F.leavesEquiv β) s

/-- Cycles have length at least `1`. -/
theorem cycleLength_pos (β : b ⟶ b) (s : F.leaves.obj b) : 0 < F.cycleLength β s :=
  Function.minimalPeriod_pos_of_mem_periodicPts (F.mem_periodicPts β s)

/-- Going once around the cycle of `s` returns to `s`: `(βˡ)_* s = s` for `l = |c|`. -/
theorem leaves_map_homPow_cycleLength (β : b ⟶ b) (s : F.leaves.obj b) :
    F.leaves.map (homPow β (F.cycleLength β s)) s = s := by
  rw [leaves_map_homPow]
  exact Function.iterate_minimalPeriod

/-- The cycle through `β_* s` is the cycle through `s`, with the same length. -/
theorem cycleLength_leaves_map (β : b ⟶ b) (s : F.leaves.obj b) :
    F.cycleLength β (F.leaves.map β s) = F.cycleLength β s :=
  Function.minimalPeriod_apply (F.mem_periodicPts β s)

/-- The leaves of one cycle give one length. -/
theorem cycleLength_of_sameCycle (β : b ⟶ b) {s t : F.leaves.obj b}
    (h : Equiv.Perm.SameCycle (F.leavesEquiv β) s t) : F.cycleLength β t = F.cycleLength β s := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => rw [pow_zero, Equiv.Perm.one_apply]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (F.cycleLength_leaves_map β _).trans ih

/-! ### Holonomy -/

/-- The composite `polin(β_{u_n}) ⋯ polin(β_{u_1})` of the inputs of the lifts of `β` along the
leaves `u_1 = s` and `u_{i+1} = β_* u_i`, from `polin(s)` to `polin((β_*)ⁿ s)`; in diagrammatic
order, `polin(β_{u_1}) ≫ ⋯ ≫ polin(β_{u_n})`. -/
def inputPath (β : b ⟶ b) : (n : ℕ) → (s : F.leaves.obj b) →
    (F.input.obj (F.leaf b s) ⟶ F.input.obj (F.leaf b ((F.leavesEquiv β)^[n] s)))
  | 0, _ => 𝟙 _
  | n + 1, s => F.input.map (F.liftTo β (s := s) rfl) ≫ inputPath β n (F.leaves.map β s)

/-- The lift of `βⁿ⁺¹` at `s` is the lift of `β` at `s` followed by that of `βⁿ` at `β_* s`. -/
theorem liftTo_homPow_succ (β : b ⟶ b) (n : ℕ) {s t : F.leaves.obj b}
    (h : F.leaves.map (homPow β (n + 1)) s = t) :
    F.liftTo (homPow β (n + 1)) h = F.liftTo β (s := s) rfl ≫
      F.liftTo (homPow β n) (by rw [← h, homPow_succ, Functor.map_comp_apply]) :=
  Functor.Elements.hom_ext (homPow_succ β n)

/-- **The input of the lift of `βⁿ` is the composite along the cycle**:
`polin((βⁿ)_s) = polin(β_{u_n}) ⋯ polin(β_{u_1})`, followed by the identification of
`(β_*)ⁿ s` with the leaf `t` that the lift reaches. -/
theorem input_map_liftTo_homPow (β : b ⟶ b) (n : ℕ) {s t : F.leaves.obj b}
    (h : F.leaves.map (homPow β n) s = t) :
    F.input.map (F.liftTo (homPow β n) h) = F.inputPath β n s ≫
      eqToHom (congrArg (fun r => F.input.obj (F.leaf b r))
        ((F.leaves_map_homPow β n s).symm.trans h)) := by
  induction n generalizing s t with
  | zero =>
    subst h
    have h0 : F.liftTo (homPow β 0) (s := s) rfl =
        eqToHom (congrArg (F.leaf b) (by simp)) :=
      Functor.Elements.hom_ext (by simp)
    rw [h0, eqToHom_map]
    exact (Category.id_comp _).symm
  | succ n ih =>
    rw [F.liftTo_homPow_succ, F.input.map_comp, ih]
    exact (Category.assoc _ _ _).symm

/-- The **holonomy** `hol_c(β) ∈ Aut(polin(s))` of `β` around its cycle `c` through `s`,
starting at `s`: the input of the lift at `s` of `βˡ`, for `l = |c|`, which is the composite
`polin(β_{u_l}) ⋯ polin(β_{u_1})` (`holonomy_hom_eq_inputPath`). -/
noncomputable def holonomy (β : b ⟶ b) (s : F.leaves.obj b) : Aut (F.input.obj (F.leaf b s)) :=
  Aut.of (asIso (F.input.map (F.liftTo (homPow β (F.cycleLength β s))
    (F.leaves_map_homPow_cycleLength β s))))

/-- The morphism of the holonomy, computed with any number equal to the length of the cycle. -/
theorem holonomy_hom_eq (β : b ⟶ b) {s : F.leaves.obj b} {n : ℕ} (hn : F.cycleLength β s = n)
    (h : F.leaves.map (homPow β n) s = s) :
    (F.holonomy β s).asIso.hom = F.input.map (F.liftTo (homPow β n) h) := by
  subst hn
  rfl

/-- **The holonomy is the composite around the cycle** (the paper's definition):
`hol_c(β) = polin(β_{u_l}) ⋯ polin(β_{u_1})`, for `l = |c|`, `u_1 = s` and `u_{i+1} = β_* u_i`,
followed by the identification of `(β_*)ˡ s` with `s`. -/
theorem holonomy_hom_eq_inputPath (β : b ⟶ b) (s : F.leaves.obj b) :
    (F.holonomy β s).asIso.hom = F.inputPath β (F.cycleLength β s) s ≫
      eqToHom (congrArg (fun r => F.input.obj (F.leaf b r))
        ((F.leaves_map_homPow β _ s).symm.trans (F.leaves_map_homPow_cycleLength β s))) :=
  F.input_map_liftTo_homPow β _ _

/-- **Starting from the next leaf conjugates the holonomy**: `hol_{β_* s}(β)` is
`polin(β_s) hol_s(β) polin(β_s)⁻¹`, the image of `hol_s(β)` under Mathlib's
`Aut.autMulEquivOfIso` of the isomorphism `polin(β_s) : polin(s) ≅ polin(β_* s)`. -/
theorem holonomy_leaves_map (β : b ⟶ b) (s : F.leaves.obj b) :
    F.holonomy β (F.leaves.map β s) =
      Aut.autMulEquivOfIso (asIso (F.input.map (F.liftTo β (s := s) rfl))) (F.holonomy β s) := by
  have hl := F.cycleLength_leaves_map β s
  have h' : F.leaves.map (homPow β (F.cycleLength β s)) (F.leaves.map β s) = F.leaves.map β s := by
    rw [← hl]
    exact F.leaves_map_homPow_cycleLength β _
  have key : F.liftTo β (s := s) rfl ≫ F.liftTo (homPow β (F.cycleLength β s)) h' =
      F.liftTo (homPow β (F.cycleLength β s)) (F.leaves_map_homPow_cycleLength β s) ≫
        F.liftTo β rfl :=
    Functor.Elements.hom_ext (homPow_comm β _)
  refine Aut.ext (Iso.ext ?_)
  rw [F.holonomy_hom_eq β hl h', Aut.autMulEquivOfIso_apply_asIso, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, asIso_hom, asIso_inv, IsIso.eq_inv_comp, holonomy, ← F.input.map_comp]
  simp only [asIso_hom]
  rw [← F.input.map_comp, key]

variable {W : Type w'} {Y : Type u'} [Groupoid.{v'} Y] (X : GroupoidOver I W Y)

/-- The character of `X` takes one value at the holonomies of `β` starting at `s` and at
`β_* s`, the holonomies being conjugate. -/
theorem character_holonomy_leaves_map (n : ℕ) (β : b ⟶ b) (s : F.leaves.obj b) :
    X.character n _ (F.holonomy β (F.leaves.map β s)) = X.character n _ (F.holonomy β s) := by
  rw [holonomy_leaves_map]
  exact X.character_autMulEquivOfIso _ _

/-- The series `χ_X` takes one value at the holonomies of `β` starting at `s` and at `β_* s`. -/
theorem characterSeries_holonomy_leaves_map (β : b ⟶ b) (s : F.leaves.obj b) :
    X.characterSeries _ (F.holonomy β (F.leaves.map β s)) =
      X.characterSeries _ (F.holonomy β s) := by
  rw [holonomy_leaves_map]
  exact X.characterSeries_autMulEquivOfIso _ _

/-- **The character at the holonomy does not depend on the starting leaf**: the leaves of one
cycle of `β` give one value of `χ_X(n, polin(u); hol(β))`. -/
theorem character_holonomy_of_sameCycle (n : ℕ) (β : b ⟶ b) {s t : F.leaves.obj b}
    (h : Equiv.Perm.SameCycle (F.leavesEquiv β) s t) :
    X.character n _ (F.holonomy β t) = X.character n _ (F.holonomy β s) := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => rw [pow_zero, Equiv.Perm.one_apply]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (F.character_holonomy_leaves_map X n β _).trans ih

/-- **The series at the holonomy does not depend on the starting leaf**: the leaves of one cycle
of `β` give one series `χ_X(polin(u); hol(β))`. -/
theorem characterSeries_holonomy_of_sameCycle (β : b ⟶ b) {s t : F.leaves.obj b}
    (h : Equiv.Perm.SameCycle (F.leavesEquiv β) s t) :
    X.characterSeries _ (F.holonomy β t) = X.characterSeries _ (F.holonomy β s) := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => rw [pow_zero, Equiv.Perm.one_apply]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (F.characterSeries_holonomy_leaves_map X β _).trans ih

/-! ### The cycles of an automorphism of a shape -/

/-- The **cycles** of `β`: the classes of the leaves of `b` under Mathlib's
`Equiv.Perm.SameCycle` for the permutation `β_*`; a leaf that `β_*` fixes is a cycle of
length `1`. -/
abbrev Cycles (β : b ⟶ b) : Type w :=
  Quotient (Equiv.Perm.SameCycle.setoid (F.leavesEquiv β))

variable {F}

/-- The length `|c|` of a cycle `c`, that of any of its leaves. -/
noncomputable def Cycles.length {β : b ⟶ b} (c : F.Cycles β) : ℕ :=
  Quotient.lift (F.cycleLength β) (fun _ _ h => (F.cycleLength_of_sameCycle β h).symm) c

/-- The length of the cycle of a leaf. -/
theorem Cycles.length_mk {β : b ⟶ b} (s : F.leaves.obj b) :
    Cycles.length (⟦s⟧ : F.Cycles β) = F.cycleLength β s :=
  rfl

/-- The series `χ_X(polin(u_c); hol_c(β))` at a cycle `c`, for any leaf `u_c` of `c` at which
its holonomy starts. -/
noncomputable def Cycles.characterSeries {β : b ⟶ b} (c : F.Cycles β) : PowerSeries ℕ :=
  Quotient.lift (fun s => X.characterSeries _ (F.holonomy β s))
    (fun _ _ h => (F.characterSeries_holonomy_of_sameCycle X β h).symm) c

/-- The series at the cycle of a leaf `s` is that at the holonomy starting at `s`. -/
theorem Cycles.characterSeries_mk {β : b ⟶ b} (s : F.leaves.obj b) :
    Cycles.characterSeries X (⟦s⟧ : F.Cycles β) = X.characterSeries _ (F.holonomy β s) :=
  rfl

end GroupoidPolynomial

end Contraction
