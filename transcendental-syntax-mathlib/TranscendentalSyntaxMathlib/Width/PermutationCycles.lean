import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Values along the cycles of a permutation

For the proof of Theorem 7.20 "Two clauses suffice" (RES-131) of Paper IV (Resources), Section
7.9, the step "these equations split along the cycles of `j ↦ j - e`", for any permutation `π` of
a finite type and any relations `S a`, one at each point `a`: values `x a` with
`S a (x a) (x (π a))` at every point exist exactly when, at every point `a`, the relations met
along the cycle of `a`, composed, relate some value to itself (`exists_values_iff`). Nothing here
is stated in the paper as such.

* **The relations met along a cycle** (`AlongCycle`): `S a`, `S (π a)`, …, `S (π^(n-1) a)`,
  composed. Values with `S a (x a) (x (π a))` relate `x a` to `x (π^n a)` through them
  (`alongCycle_of_values`), so to itself when `n` is the least period of `a` (Mathlib's
  `Function.minimalPeriod`).
* **Values from the cycles**: each cycle has a representative `c`, through Mathlib's
  `Equiv.Perm.SameCycle.setoid`, and a chain of values through the relations met along it, from
  a value back to itself (`exists_chain_of_alongCycle`); the value at `π^j c`, for `j` less than
  the least period of `c`, is the `j`-th value of the chain.

Uses, from Mathlib: `Equiv.Perm` with `SameCycle`, `SameCycle.setoid`, `SameCycle.refl`,
`SameCycle.exists_nat_pow_eq`, `sameCycle_apply_left` and `coe_pow`; `Equiv.injective`;
`Function.minimalPeriod` with `minimalPeriod_pos_of_mem_periodicPts`,
`Injective.mem_periodicPts`, `iterate_minimalPeriod`, `iterate_mod_minimalPeriod_eq` and
`iterate_injOn_Iio_minimalPeriod`; `Function.iterate_succ_apply` and `iterate_succ_apply'`;
`Set.mem_Iio`; `Quotient.out` and `Quotient.mk_out`; `Nat.find`, `Nat.find_spec` and
`Nat.find_min'`. From Lean's library, besides the rules of equality and of the connectives:
`Quotient.mk` and `Quotient.sound`, `Nat.casesOn`, `Nat.not_lt_zero`, `Nat.lt_of_succ_lt_succ`,
`Nat.lt_of_le_of_lt`, `Nat.mod_lt`, `Nat.lt_or_ge`, `Nat.le_antisymm` and `Nat.le_zero`.
-/

namespace Contraction
namespace Matchings

universe u v
variable {α : Type u} {β : Type v}

/-- **The relations met along `n` steps of `π` from `a`, composed**: `x` is related to `y`
through `S a`, `S (π a)`, …, `S (π^(n-1) a)`; for `n = 0`, `x = y`. -/
def AlongCycle (π : Equiv.Perm α) (S : α → β → β → Prop) : α → Nat → β → β → Prop
  | _, 0, x, y => x = y
  | a, n + 1, x, y => ∃ z, S a x z ∧ AlongCycle π S (π a) n z y

variable {π : Equiv.Perm α} {S : α → β → β → Prop}

/-- Values with `S a (x a) (x (π a))` at every point relate `x a` to `x (π^n a)` through the
relations met along `n` steps from `a`. -/
theorem alongCycle_of_values {x : α → β} (hx : ∀ a, S a (x a) (x (π a))) :
    ∀ (a : α) (n : Nat), AlongCycle π S a n (x a) (x ((⇑π)^[n] a))
  | _, 0 => rfl
  | a, n + 1 => ⟨x (π a), hx a, by
      rw [Function.iterate_succ_apply]
      exact alongCycle_of_values hx (π a) n⟩

/-- **A chain of values** through the relations met along `n` steps of `π` from `a`: its `j`-th
value is related to the next by the relation at `π^j a`. -/
theorem exists_chain_of_alongCycle :
    ∀ {a : α} {n : Nat} {x y : β}, AlongCycle π S a n x y →
      ∃ w : Nat → β, w 0 = x ∧ w n = y ∧ ∀ j < n, S ((⇑π)^[j] a) (w j) (w (j + 1))
  | _, 0, x, _, h => ⟨fun _ => x, rfl, h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | a, n + 1, x, _, ⟨z, hxz, h⟩ => by
    obtain ⟨w, hw0, hwn, hw⟩ := exists_chain_of_alongCycle h
    refine ⟨fun j => Nat.casesOn j x w, rfl, hwn, fun j hj => ?_⟩
    cases j with
    | zero =>
      show S a x (w 0)
      rw [hw0]
      exact hxz
    | succ j =>
      show S ((⇑π)^[j + 1] a) (w j) (w (j + 1))
      rw [Function.iterate_succ_apply]
      exact hw j (Nat.lt_of_succ_lt_succ hj)

/-- **Values along the cycles of a permutation**: for a permutation `π` of a finite type, values
`x a` with `S a (x a) (x (π a))` at every point exist exactly when, at every point `a`, the
relations met along the cycle of `a`, through its least period, relate some value to itself. -/
theorem exists_values_iff [Finite α] (π : Equiv.Perm α) (S : α → β → β → Prop) :
    (∃ x : α → β, ∀ a, S a (x a) (x (π a))) ↔
      ∀ a, ∃ z, AlongCycle π S a (Function.minimalPeriod π a) z z := by
  constructor
  · rintro ⟨x, hx⟩ a
    have h := alongCycle_of_values hx a (Function.minimalPeriod π a)
    rw [Function.iterate_minimalPeriod] at h
    exact ⟨x a, h⟩
  · intro h
    choose z hz using h
    choose w hw0 hwm hws using fun c => exists_chain_of_alongCycle (hz c)
    -- a representative of each cycle
    obtain ⟨r, hr, hrπ⟩ : ∃ r : α → α, (∀ a, π.SameCycle (r a) a) ∧ ∀ a, r (π a) = r a :=
      ⟨fun a => (Quotient.mk (Equiv.Perm.SameCycle.setoid π) a).out,
        fun a => Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid π) a,
        fun a => congrArg Quotient.out (Quotient.sound
          (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl π a)))⟩
    -- the place of each point along the cycle of its representative
    have hex : ∀ a, ∃ j, (⇑π)^[j] (r a) = a := fun a => by
      obtain ⟨j, hj⟩ := (hr a).exists_nat_pow_eq
      exact ⟨j, by rw [← Equiv.Perm.coe_pow]; exact hj⟩
    classical
    obtain ⟨idx, hidx, hmin⟩ : ∃ idx : α → Nat, (∀ a, (⇑π)^[idx a] (r a) = a) ∧
        ∀ a j, (⇑π)^[j] (r a) = a → idx a ≤ j :=
      ⟨fun a => Nat.find (hex a), fun a => Nat.find_spec (hex a),
        fun a _ hj => Nat.find_min' (hex a) hj⟩
    refine ⟨fun a => w (r a) (idx a), fun a => ?_⟩
    show S a (w (r a) (idx a)) (w (r (π a)) (idx (π a)))
    rw [hrπ a]
    have hm : 0 < Function.minimalPeriod π (r a) :=
      Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)
    have hlt : idx a < Function.minimalPeriod π (r a) := by
      refine Nat.lt_of_le_of_lt (hmin a (idx a % Function.minimalPeriod π (r a)) ?_)
        (Nat.mod_lt (idx a) hm)
      rw [Function.iterate_mod_minimalPeriod_eq]
      exact hidx a
    have hstep := hws (r a) (idx a) hlt
    rw [hidx a] at hstep
    have hnext : (⇑π)^[idx a + 1] (r a) = π a := by
      rw [Function.iterate_succ_apply', hidx a]
    have hidx' : (⇑π)^[idx (π a)] (r a) = π a := by
      have h' := hidx (π a)
      rwa [hrπ a] at h'
    have hmin' : ∀ j, (⇑π)^[j] (r a) = π a → idx (π a) ≤ j := fun j hj =>
      hmin (π a) j (by rw [hrπ a]; exact hj)
    rcases Nat.lt_or_ge (idx a + 1) (Function.minimalPeriod π (r a)) with hlt' | hge
    · -- the next point is the next one of the chain
      have he : idx (π a) = idx a + 1 :=
        Function.iterate_injOn_Iio_minimalPeriod
          (Set.mem_Iio.mpr (Nat.lt_of_le_of_lt (hmin' _ hnext) hlt')) (Set.mem_Iio.mpr hlt')
          (hidx'.trans hnext.symm)
      rw [he]
      exact hstep
    · -- the next point is the representative, where the chain closes
      have hend : idx a + 1 = Function.minimalPeriod π (r a) := Nat.le_antisymm hlt hge
      have hzero : idx (π a) = 0 := by
        refine Nat.le_zero.mp (hmin' 0 ?_)
        rw [← hnext, hend, Function.iterate_minimalPeriod]
        rfl
      rw [hzero, hw0, ← hwm, ← hend]
      exact hstep

end Matchings
end Contraction
