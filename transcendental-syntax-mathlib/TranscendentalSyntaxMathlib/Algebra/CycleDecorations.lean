import TranscendentalSyntaxMathlib.Algebra.CardinalityProducts
import TranscendentalSyntaxMathlib.Algebra.Holonomy
import TranscendentalSyntaxMathlib.Algebra.TwistedInertia

/-!
# Decorations of an automorphism of a shape, cycle by cycle

Paper I (Structure) at main c21fa109: Step 3 of the proof of Theorem "Counts compose" (STR-127),
in the appendix "Counts compose" of the proofs for Section "What a context can see", for a
polynomial `F` from `I` to `J`, a groupoid `X` over `I` and an automorphism `β` of a shape `b`.

* `Cycles.index`: the position of a leaf on its cycle, counted from the leaf `γ.out` at which
  the holonomy of the cycle `γ` starts; `Cycles.finEquiv`: a cycle has as many leaves as its
  length; `Cycles.sum_leaves`: a sum over the leaves of a function of their cycles.
* `Decoration`: the data `(x_u, ω_u, ξ_u)_u` of an object of the fibre over `(b, ψ, β)` in Step
  3, with the morphisms `ζ`, a groupoid with the degree `∑_u n(x_u)`; `Decoration.path`: the
  composites `ξ_{u_n} ⋯ ξ_{u_1}` along a cycle.
* `Decoration.toCycles`: the functor to the product, over the cycles `γ` of `β`, of the twisted
  inertia groupoids `Λ_{polin(u_γ), hol_γ(β)}(X)`, `(x_u, ω_u, ξ_u)_u ↦ (x_{u_γ}, ω_{u_γ}, g_γ)`
  with `g_γ = ξ_{u_l} ⋯ ξ_{u_1}`; it is fully faithful (`Decoration.fullyFaithful_toCycles`)
  and essentially surjective (`Decoration.essSurj_toCycles`).
* `cyclesSeries`: the series `∏_c χ_X(polin(u_c); hol_c(β))(z^{|c|})`.
* `cardinality_decoration`: **the cardinality of the decorations of `β` is `cyclesSeries X β`**.
* `Decoration.eqToHom_comp_xi`, `Decoration.xi_app_of_eq`: `ξ` and the condition on the morphisms
  read along equalities of leaves.

Readings of the paper's text:
* The fibre over `(b, ψ, β)` of Step 3 has the families `(x_u, ω_u, ξ_u)_u` as objects and the
  families `ζ` as morphisms; `Decoration` is that groupoid, over the shape `b` itself. Its
  identification with the fibre is in `TranscendentalSyntaxMathlib/Algebra/CountsCompose.lean`.
* The groupoids `𝔉_c` of the cycles are not formed separately: `Decoration.toCycles` goes from the
  decorations to the product over the cycles `c` of the groupoids
  `Λ_{polin(u_c), hol_c(β)}(X)`, by the paper's functor on each factor,
  `(x_{u_i}, ω_{u_i}, ξ_{u_i})_i ↦ (x_{u_1}, ω_{u_1}, g)` and `ζ ↦ ζ_{u_1}`. The morphism over a
  family `(h_c)_c` is given by the paper's formulas `ζ_{u_{i+1}} = ξ'_{u_i} ζ_{u_i} ξ_{u_i}^{-1}`,
  and the preimage of an object by the paper's family, with `ξ_{u_i} = id` for `i < l`.
* A cycle is a class of Mathlib's `Equiv.Perm.SameCycle` for `β_*`, as in
  `TranscendentalSyntaxMathlib/Algebra/Holonomy.lean`; its first leaf `u_1` is the leaf `γ.out`
  that Lean chooses, and `u_{i+1} = (β_*)^i u_1`, at the position `i` (`Cycles.index`).
* The product of the groupoids is Mathlib's product groupoid over the finite type of the cycles,
  with the degrees added; the degrees of the factor of a cycle `c` are those of
  `Λ_{polin(u_c), hol_c(β)}(X)` multiplied by `|c|`, since the objects `x_{u_i}` of a decoration
  are isomorphic (`Decoration.degree_obj_eq`).

The package declarations used are `homPow`, `homPow_zero`, `homPow_succ`, `homPow_succ'`,
`GroupoidPolynomial.leaves_map_homPow`, `GroupoidPolynomial.liftTo_homPow_succ`,
`GroupoidPolynomial.cycleLength`, `GroupoidPolynomial.cycleLength_pos`,
`GroupoidPolynomial.leaves_map_homPow_cycleLength`, `GroupoidPolynomial.holonomy`,
`GroupoidPolynomial.holonomy_hom_eq`, `GroupoidPolynomial.Cycles`,
`GroupoidPolynomial.Cycles.length` and `GroupoidPolynomial.Cycles.characterSeries`
(`TranscendentalSyntaxMathlib/Algebra/Holonomy.lean`); `GroupoidPolynomial` with its fields
`Shape`, `leaves` and `input`, `GroupoidPolynomial.leaf`, `GroupoidPolynomial.liftTo` and
`GroupoidPolynomial.leavesEquiv` (`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`);
`GroupoidOver.characterSeries` (`TranscendentalSyntaxMathlib/Algebra/Characters.lean`);
`GroupoidOver.TwistedInertia` with its fields `obj`, `frame`, `aut` and `comm`,
`GroupoidOver.TwistedInertia.Hom` with its fields `hom`, `frame_comp` and `aut_comp`,
`GroupoidOver.TwistedInertia.hom_ext`, `GroupoidOver.TwistedInertia.degree`,
`GroupoidOver.TwistedInertia.degree_eq_of_hom`, `GroupoidOver.TwistedInertia.finite_setOf_degree`
and `GroupoidOver.twistedInertia` (`TranscendentalSyntaxMathlib/Algebra/TwistedInertia.lean`);
`GroupoidOver` with its fields `proj`, `degree` and `degree_eq_of_hom`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `cardinality`
(`TranscendentalSyntaxMathlib/Algebra/FibredCardinality.lean`); `cardinality_eq_of_fullyFaithful`,
`cardinality_pi` and `cardinality_mul_degree`
(`TranscendentalSyntaxMathlib/Algebra/CardinalityProducts.lean`); `IsoClasses` and `isoClass_out`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂ u' v' w'

namespace GroupoidPolynomial

variable {I : Type u₁} [Groupoid.{v₁} I] {J : Type u₂} [Groupoid.{v₂} J]
  {F : GroupoidPolynomial.{u, v, w} I J} {b : F.Shape}

/-! ### Positions on a cycle -/

section Positions

variable {β : b ⟶ b}

/-- The leaves `(β_*)ⁿ s` lie on the cycle of `s`. -/
theorem mk_iterate (s : F.leaves.obj b) (n : ℕ) :
    (⟦(F.leavesEquiv β)^[n] s⟧ : F.Cycles β) = ⟦s⟧ :=
  Quotient.sound (Equiv.Perm.SameCycle.symm ⟨n, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩)

/-- The leaf `β_* s` lies on the cycle of `s`. -/
theorem mk_leaves_map (s : F.leaves.obj b) :
    (⟦F.leaves.map β s⟧ : F.Cycles β) = ⟦s⟧ :=
  mk_iterate s 1

namespace Cycles

/-- A cycle `γ` is the cycle of its leaf `γ.out`. -/
theorem mk_out (γ : F.Cycles β) : (⟦γ.out⟧ : F.Cycles β) = γ :=
  Quotient.out_eq γ

/-- Cycles have length at least `1`. -/
theorem length_pos (γ : F.Cycles β) : 0 < γ.length :=
  Quotient.inductionOn γ fun s => F.cycleLength_pos β s

/-- The length of a cycle `γ` is that of the cycle of its leaf `γ.out`. -/
theorem length_eq (γ : F.Cycles β) : γ.length = F.cycleLength β γ.out := by
  conv_lhs => rw [← mk_out γ]
  rfl

/-- A leaf of a cycle `γ` is reached from `γ.out` by a power of `β_*`. -/
theorem exists_iterate {γ : F.Cycles β} {s : F.leaves.obj b} (hs : (⟦s⟧ : F.Cycles β) = γ) :
    ∃ n, (F.leavesEquiv β)^[n] γ.out = s := by
  have h : Equiv.Perm.SameCycle (F.leavesEquiv β) γ.out s :=
    Quotient.exact ((mk_out γ).trans hs.symm)
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  exact ⟨n, by rw [Equiv.Perm.iterate_eq_pow]; exact hn⟩

/-- The **position** of a leaf `s` on a cycle `γ`: the least `n` with `(β_*)ⁿ γ.out = s`, and `0`
when `s` is not a leaf of `γ`. -/
noncomputable def index (γ : F.Cycles β) (s : F.leaves.obj b) : ℕ := by
  classical
  exact if h : ∃ n, (F.leavesEquiv β)^[n] γ.out = s then Nat.find h else 0

/-- The position is at most every number of steps that reaches the leaf. -/
theorem index_le {γ : F.Cycles β} {s : F.leaves.obj b} {n : ℕ}
    (hn : (F.leavesEquiv β)^[n] γ.out = s) : γ.index s ≤ n := by
  classical
  rw [index, dite_eq_left ⟨n, hn⟩]
  exact Nat.find_min' _ hn

/-- The position of a leaf of `γ` reaches it from `γ.out`. -/
theorem iterate_index {γ : F.Cycles β} {s : F.leaves.obj b} (hs : (⟦s⟧ : F.Cycles β) = γ) :
    (F.leavesEquiv β)^[γ.index s] γ.out = s := by
  classical
  have h := exists_iterate hs
  rw [index, dite_eq_left h]
  exact Nat.find_spec h

/-- The position of a leaf of `γ`, read with the lifts of the powers of `β`. -/
theorem leaves_map_index {γ : F.Cycles β} {s : F.leaves.obj b} (hs : (⟦s⟧ : F.Cycles β) = γ) :
    F.leaves.map (homPow β (γ.index s)) γ.out = s := by
  rw [leaves_map_homPow]
  exact iterate_index hs

/-- The position of a leaf of `γ` is less than the length of `γ`. -/
theorem index_lt {γ : F.Cycles β} {s : F.leaves.obj b} (hs : (⟦s⟧ : F.Cycles β) = γ) :
    γ.index s < F.cycleLength β γ.out := by
  have h : (F.leavesEquiv β)^[γ.index s % F.cycleLength β γ.out] γ.out = s := by
    rw [cycleLength, Function.iterate_mod_minimalPeriod_eq]
    exact iterate_index hs
  exact (index_le h).trans_lt (Nat.mod_lt _ (F.cycleLength_pos β γ.out))

/-- A number of steps less than the length of `γ` that reaches `s` from `γ.out` is its position. -/
theorem index_eq {γ : F.Cycles β} {s : F.leaves.obj b} {n : ℕ}
    (hn : (F.leavesEquiv β)^[n] γ.out = s) (hnl : n < F.cycleLength β γ.out) : γ.index s = n := by
  have hs : (⟦s⟧ : F.Cycles β) = γ := by rw [← hn, mk_iterate, mk_out]
  exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 (index_lt hs))
    (Set.mem_Iio.2 hnl) ((iterate_index hs).trans hn.symm)

/-- The leaf `γ.out` has the position `0`. -/
theorem index_out (γ : F.Cycles β) : γ.index γ.out = 0 :=
  index_eq (n := 0) rfl (F.cycleLength_pos β γ.out)

/-- **A cycle has as many leaves as its length**: `i ↦ (β_*)ⁱ γ.out` is a bijection from
`{0, …, l − 1}` onto the leaves of `γ`, `l = |γ|`. -/
noncomputable def finEquiv (γ : F.Cycles β) :
    Fin (F.cycleLength β γ.out) ≃ {s : F.leaves.obj b // (⟦s⟧ : F.Cycles β) = γ} where
  toFun i := ⟨(F.leavesEquiv β)^[i] γ.out, (mk_iterate _ _).trans (mk_out γ)⟩
  invFun s := ⟨γ.index s.1, index_lt s.2⟩
  left_inv i := Fin.ext (index_eq rfl i.2)
  right_inv s := Subtype.ext (iterate_index s.2)

/-- A sum over the leaves of a function of their cycles is the sum over the cycles, each counted
with its length. -/
theorem sum_leaves {M : Type*} [AddCommMonoid M] [Fintype (F.Cycles β)] (g : F.Cycles β → M) :
    ∑ s, g ⟦s⟧ = ∑ γ : F.Cycles β, F.cycleLength β γ.out • g γ := by
  classical
  rw [← Fintype.sum_fiberwise' (fun s : F.leaves.obj b => (⟦s⟧ : F.Cycles β)) g]
  refine Fintype.sum_congr _ _ fun γ => ?_
  rw [Finset.sum_const, Finset.card_univ, ← Fintype.card_congr (finEquiv γ), Fintype.card_fin]

end Cycles

end Positions

/-! ### The series of an automorphism of a shape -/

section Series

variable {W : Type w'} {Y : Type u'} [Groupoid.{v'} Y] (X : GroupoidOver I W Y) {β : b ⟶ b}

/-- The series at a cycle `γ` is that at the holonomy starting at its leaf `γ.out`. -/
theorem Cycles.characterSeries_eq (γ : F.Cycles β) :
    Cycles.characterSeries X γ = X.characterSeries _ (F.holonomy β γ.out) := by
  conv_lhs => rw [← Cycles.mk_out γ]
  rfl

variable (β) in
/-- **The series of an automorphism `β` of a shape**: `∏_c χ_X(polin(u_c); hol_c(β))(z^{|c|})`,
the product running over the cycles `c` of `β`, `f(z^l)` read as Mathlib's
`PowerSeries.expand l f`, which needs a ring: the series is read in `ℚ`. -/
noncomputable def cyclesSeries : PowerSeries ℚ :=
  ∏ᶠ γ : F.Cycles β, PowerSeries.expand γ.length γ.length_pos.ne'
    (PowerSeries.map (Nat.castRingHom ℚ) (Cycles.characterSeries X γ))

/-- `expand` with equal exponents. -/
theorem expand_congr {R : Type*} [CommRing R] {p q : ℕ} (e : p = q) (hp : p ≠ 0) (hq : q ≠ 0)
    (f : PowerSeries R) : PowerSeries.expand p hp f = PowerSeries.expand q hq f := by
  subst e
  rfl

/-- `cyclesSeries`, read at the leaves `γ.out`. -/
theorem cyclesSeries_eq [Fintype (F.Cycles β)] :
    cyclesSeries X β = ∏ γ : F.Cycles β, PowerSeries.expand (F.cycleLength β γ.out)
      (F.cycleLength_pos β γ.out).ne'
        (PowerSeries.map (Nat.castRingHom ℚ) (X.characterSeries _ (F.holonomy β γ.out))) := by
  rw [cyclesSeries, finprod_eq_prod_of_fintype]
  refine Fintype.prod_congr _ _ fun γ => ?_
  rw [Cycles.characterSeries_eq]
  exact expand_congr (Cycles.length_eq γ) _ _ _

end Series

/-! ### Decorations -/

section Decorations

variable {W : Type w'} {Y : Type u'} [Groupoid.{v'} Y] (X : GroupoidOver I W Y) {β : b ⟶ b}

variable (β) in
/-- A **decoration** of an automorphism `β` of a shape `b` (the proof of Theorem "Counts compose",
Step 3): at each leaf `u` an object `x_u` of `X` with a frame `ω_u : polin(u) ⟶ p(x_u)`, and a
morphism `ξ_u : x_u ⟶ x_t`, `t = β_* u`, with `p(ξ_u) ω_u = ω_t polin(β_u)` (condition `(†)`).
These are the objects of the fibre over `(b, ψ, β)`. -/
structure Decoration where
  /-- The objects `x_u`. -/
  obj : F.leaves.obj b → Y
  /-- The frames `ω_u : polin(u) ⟶ p(x_u)`. -/
  frame : ∀ s, F.input.obj (F.leaf b s) ⟶ X.proj.obj (obj s)
  /-- The morphisms `ξ_u : x_u ⟶ x_t`, for `t = β_* u`. -/
  xi : ∀ s t, F.leaves.map β s = t → (obj s ⟶ obj t)
  /-- Condition `(†)`: `p(ξ_u) ω_u = ω_t polin(β_u)`. -/
  frame_xi : ∀ s t (h : F.leaves.map β s = t),
    frame s ≫ X.proj.map (xi s t h) = F.input.map (F.liftTo β h) ≫ frame t

namespace Decoration

variable {X}

/-- A morphism `ζ : (x_u, ω_u, ξ_u)_u ⟶ (x'_u, ω'_u, ξ'_u)_u` of decorations: morphisms
`ζ_u : x_u ⟶ x'_u` with `p(ζ_u) ω_u = ω'_u` and `ζ_t ξ_u = ξ'_u ζ_u`. -/
@[ext] structure Hom (d d' : Decoration X β) where
  /-- The morphisms `ζ_u`. -/
  app : ∀ s, d.obj s ⟶ d'.obj s
  /-- `p(ζ_u) ω_u = ω'_u`. -/
  frame_app : ∀ s, d.frame s ≫ X.proj.map (app s) = d'.frame s
  /-- `ζ_t ξ_u = ξ'_u ζ_u`. -/
  xi_app : ∀ s t (h : F.leaves.map β s = t), d.xi s t h ≫ app t = app s ≫ d'.xi s t h

/-- The decorations of `β` form a groupoid, with the identities, composites and inverses of `X`
at each leaf. -/
noncomputable instance groupoid : Groupoid (Decoration X β) where
  Hom := Hom
  id d := ⟨fun s => 𝟙 _, fun s => by simp, fun s t h => by simp⟩
  comp f g := ⟨fun s => f.app s ≫ g.app s,
    fun s => by rw [X.proj.map_comp, ← Category.assoc, f.frame_app, g.frame_app],
    fun s t h => by rw [← Category.assoc, f.xi_app, Category.assoc, g.xi_app, Category.assoc]⟩
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g k := Hom.ext (funext fun _ => Category.assoc _ _ _)
  inv f := ⟨fun s => inv (f.app s), fun s => by rw [← f.frame_app]; simp,
    fun s t h => by rw [IsIso.comp_inv_eq, Category.assoc, f.xi_app, IsIso.inv_hom_id_assoc]⟩
  inv_comp f := Hom.ext (funext fun _ => IsIso.inv_hom_id _)
  comp_inv f := Hom.ext (funext fun _ => IsIso.hom_inv_id _)

/-- Morphisms of decorations are equal when they agree at every leaf. -/
@[ext] theorem hom_ext {d d' : Decoration X β} {f g : d ⟶ d'} (h : ∀ s, f.app s = g.app s) :
    f = g :=
  Hom.ext (funext h)

/-- The identity at a leaf. -/
@[simp] theorem id_app (d : Decoration X β) (s : F.leaves.obj b) : (𝟙 d : d ⟶ d).app s = 𝟙 _ :=
  rfl

/-- A composite at a leaf. -/
@[simp] theorem comp_app {d d' d'' : Decoration X β} (f : d ⟶ d') (g : d' ⟶ d'')
    (s : F.leaves.obj b) : (f ≫ g).app s = f.app s ≫ g.app s :=
  rfl

/-- The degree `∑_u n(x_u)` of a decoration. -/
def degree (d : Decoration X β) : ℕ :=
  ∑ s, X.degree (d.obj s)

/-! #### Paths along a cycle -/

/-- The composite `ξ_{u_n} ⋯ ξ_{u_1} : x_s ⟶ x_t` along the leaves `u_1 = s` and
`u_{i+1} = β_* u_i`, for `t = (βⁿ)_* s`. -/
def path (d : Decoration X β) : (n : ℕ) → (s t : F.leaves.obj b) →
    F.leaves.map (homPow β n) s = t → (d.obj s ⟶ d.obj t)
  | 0, s, t, h => eqToHom (congrArg d.obj (by simpa using h))
  | n + 1, s, t, h => d.xi s _ rfl ≫
      d.path n (F.leaves.map β s) t (by rw [← h, homPow_succ, Functor.map_comp_apply])

/-- One step and then `n` steps. -/
theorem path_succ (d : Decoration X β) (n : ℕ) (s t : F.leaves.obj b)
    (h : F.leaves.map (homPow β (n + 1)) s = t) :
    d.path (n + 1) s t h = d.xi s _ rfl ≫
      d.path n (F.leaves.map β s) t (by rw [← h, homPow_succ, Functor.map_comp_apply]) :=
  rfl

/-- Paths of equal lengths are equal. -/
theorem path_congr (d : Decoration X β) {n n' : ℕ} (e : n = n') (s t : F.leaves.obj b)
    (h : F.leaves.map (homPow β n) s = t) (h' : F.leaves.map (homPow β n') s = t) :
    d.path n s t h = d.path n' s t h' := by
  subst e
  rfl

/-- The path of length `0` is the identity. -/
theorem path_zero (d : Decoration X β) (s : F.leaves.obj b)
    (h : F.leaves.map (homPow β 0) s = s) : d.path 0 s s h = 𝟙 _ :=
  eqToHom_refl _ _

/-- `n` steps and then one step. -/
theorem path_succ' (d : Decoration X β) (n : ℕ) {s r t : F.leaves.obj b}
    (hr : F.leaves.map (homPow β n) s = r) (ht : F.leaves.map β r = t)
    (h : F.leaves.map (homPow β (n + 1)) s = t) :
    d.path (n + 1) s t h = d.path n s r hr ≫ d.xi r t ht := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = r := by simpa using hr
    subst ht
    rw [path_succ, path_zero, path_zero, Category.comp_id, Category.id_comp]
  | succ n ih =>
    rw [path_succ, ih (by rw [← hr, homPow_succ, Functor.map_comp_apply]), path_succ,
      Category.assoc]

/-- `m` steps and then `n` steps. -/
theorem path_add (d : Decoration X β) (m n : ℕ) {s r t : F.leaves.obj b}
    (hr : F.leaves.map (homPow β m) s = r) (ht : F.leaves.map (homPow β n) r = t)
    (h : F.leaves.map (homPow β (m + n)) s = t) :
    d.path (m + n) s t h = d.path m s r hr ≫ d.path n r t ht := by
  induction m generalizing s with
  | zero =>
    obtain rfl : s = r := by simpa using hr
    rw [d.path_congr (Nat.zero_add n) s t h ht, path_zero, Category.id_comp]
  | succ m ih =>
    have h' : F.leaves.map (homPow β (m + n + 1)) s = t := by rwa [Nat.add_right_comm] at h
    rw [d.path_congr (Nat.add_right_comm m 1 n) s t h h', path_succ, path_succ, Category.assoc,
      ih (by rw [← hr, homPow_succ, Functor.map_comp_apply])]

/-- **Condition `(†)` along a path**: `p(ξ_{u_n} ⋯ ξ_{u_1}) ω_s = ω_t polin((βⁿ)_s)`. -/
theorem frame_path (d : Decoration X β) (n : ℕ) {s t : F.leaves.obj b}
    (h : F.leaves.map (homPow β n) s = t) :
    d.frame s ≫ X.proj.map (d.path n s t h) =
      F.input.map (F.liftTo (homPow β n) h) ≫ d.frame t := by
  induction n generalizing s t with
  | zero =>
    obtain rfl : s = t := by simpa using h
    have h0 : F.liftTo (homPow β 0) h = 𝟙 _ := Functor.Elements.hom_ext (homPow_zero β)
    rw [path_zero, h0]
    simp
  | succ n ih =>
    rw [path_succ, X.proj.map_comp, ← Category.assoc, d.frame_xi, Category.assoc, ih,
      ← Category.assoc, ← F.input.map_comp, F.liftTo_homPow_succ β n h]

/-- **Morphisms commute with paths**: `ζ_t ξ_{u_n} ⋯ ξ_{u_1} = ξ'_{u_n} ⋯ ξ'_{u_1} ζ_s`. -/
theorem path_app {d d' : Decoration X β} (f : d ⟶ d') (n : ℕ) {s t : F.leaves.obj b}
    (h : F.leaves.map (homPow β n) s = t) :
    d.path n s t h ≫ f.app t = f.app s ≫ d'.path n s t h := by
  induction n generalizing s t with
  | zero =>
    obtain rfl : s = t := by simpa using h
    rw [path_zero, path_zero, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [path_succ, path_succ, Category.assoc, ih, ← Category.assoc, f.xi_app, Category.assoc]

/-- A morphism of decorations is determined at the leaf `t` by its value at a leaf `s` from which
`t` is reached. -/
theorem app_eq {d d' : Decoration X β} (f : d ⟶ d') (n : ℕ) {s t : F.leaves.obj b}
    (h : F.leaves.map (homPow β n) s = t) :
    f.app t = inv (d.path n s t h) ≫ f.app s ≫ d'.path n s t h := by
  rw [← path_app, IsIso.inv_hom_id_assoc]

/-- `ξ` read along an equality of leaves. -/
theorem eqToHom_comp_xi (d : Decoration X β) {s s' t : F.leaves.obj b} (hs : s = s')
    (h : F.leaves.map β s' = t) :
    eqToHom (congrArg d.obj hs) ≫ d.xi s' t h = d.xi s t (hs ▸ h) := by
  subst hs
  rw [eqToHom_refl, Category.id_comp]

/-- `ζ_t ξ_s = ξ'_s ζ_s`, read along equalities of leaves. -/
theorem xi_app_of_eq {d d' : Decoration X β} (f : d ⟶ d') {s s₁ t t₁ : F.leaves.obj b}
    (hs : s = s₁) (h : F.leaves.map β s = t) (ht : t = t₁) (h₁ : F.leaves.map β s₁ = t₁) :
    d.xi s t h ≫ eqToHom (congrArg d.obj ht) ≫ f.app t₁ =
      (eqToHom (congrArg d.obj hs) ≫ f.app s₁) ≫ d'.xi s₁ t₁ h₁ := by
  subst hs h ht
  simp only [eqToHom_refl, Category.id_comp]
  exact f.xi_app s _ rfl

/-- Isomorphic objects at the leaves of a cycle: a decoration has one degree at the leaves of one
cycle. -/
theorem degree_obj_eq (d : Decoration X β) (s : F.leaves.obj b) :
    X.degree (d.obj s) = X.degree (d.obj (⟦s⟧ : F.Cycles β).out) :=
  X.degree_eq_of_hom (d.path _ _ s (Cycles.leaves_map_index rfl))

/-! #### The functor to the cycles -/

/-- The automorphism `g = ξ_{u_l} ⋯ ξ_{u_1}` of `x_s` around the cycle through `s`, `l` its
length. -/
noncomputable def cycleAut (d : Decoration X β) (s : F.leaves.obj b) : d.obj s ⟶ d.obj s :=
  d.path (F.cycleLength β s) s s (F.leaves_map_homPow_cycleLength β s)

/-- `p(g) ω_s = ω_s hol_s(β)`, in diagrammatic order `hol_s(β) ≫ ω_s = ω_s ≫ p(g)`. -/
theorem holonomy_comp_frame (d : Decoration X β) (s : F.leaves.obj b) :
    (F.holonomy β s).asIso.hom ≫ d.frame s = d.frame s ≫ X.proj.map (d.cycleAut s) :=
  (d.frame_path _ _).symm

/-- The object `(x_s, ω_s, g)` of `Λ_{polin(s), hol_s(β)}(X)` of a decoration at a leaf `s`. -/
@[simps] noncomputable def toInertia (d : Decoration X β) (s : F.leaves.obj b) :
    X.TwistedInertia (F.holonomy β s) :=
  ⟨d.obj s, d.frame s, d.cycleAut s, d.holonomy_comp_frame s⟩

variable (X β) in
/-- **The decorations, cycle by cycle** (the proof of Theorem "Counts compose", Step 3): the
functor from the decorations of `β` to the product, over the cycles `γ` of `β`, of the twisted
inertia groupoids `Λ_{polin(u_γ), hol_γ(β)}(X)` at the leaves `u_γ = γ.out`; it sends a decoration
to `(x_u, ω_u, ξ_{u_l} ⋯ ξ_{u_1})` at each `u = u_γ`, and a morphism `ζ` to `ζ_u`. -/
@[simps] noncomputable def toCycles :
    Decoration X β ⥤ ∀ γ : F.Cycles β, X.TwistedInertia (F.holonomy β γ.out) where
  obj d γ := d.toInertia γ.out
  map f γ := ⟨f.app γ.out, f.frame_app _, path_app f _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `toCycles` is faithful: a morphism of decorations is determined by its values at the leaves
`u_γ`. -/
instance faithful_toCycles : (toCycles X β).Faithful where
  map_injective {d d'} {f g} hfg := by
    ext s
    have hn := Cycles.leaves_map_index (rfl : (⟦s⟧ : F.Cycles β) = ⟦s⟧)
    have h : f.app (⟦s⟧ : F.Cycles β).out = g.app (⟦s⟧ : F.Cycles β).out :=
      congrArg (fun φ => (φ ⟦s⟧).hom) hfg
    rw [app_eq f _ hn, app_eq g _ hn, h]

section Full

variable {d d' : Decoration X β} (φ : (toCycles X β).obj d ⟶ (toCycles X β).obj d')

/-- The value `φ_γ : x_{u_γ} ⟶ x'_{u_γ}` of `φ` at a cycle `γ`. -/
noncomputable def phiAt (γ : F.Cycles β) : d.obj γ.out ⟶ d'.obj γ.out :=
  (φ γ).hom

/-- `φ_γ` commutes with the automorphisms around the cycle. -/
theorem cycleAut_phiAt (γ : F.Cycles β) :
    d.cycleAut γ.out ≫ phiAt φ γ = phiAt φ γ ≫ d'.cycleAut γ.out :=
  (φ γ).aut_comp

/-- `p(φ_γ) ω_{u_γ} = ω'_{u_γ}`. -/
theorem frame_phiAt (γ : F.Cycles β) :
    d.frame γ.out ≫ X.proj.map (phiAt φ γ) = d'.frame γ.out :=
  (φ γ).frame_comp

/-- The morphism at a leaf `s` of `γ` of the preimage of `φ`: the inverse of
`ξ_{u_n} ⋯ ξ_{u_1}`, then `φ_γ`, then `ξ'_{u_n} ⋯ ξ'_{u_1}`, along `n` steps from `γ.out` to
`s`. -/
noncomputable def preimageAt (γ : F.Cycles β) (n : ℕ) (s : F.leaves.obj b)
    (h : F.leaves.map (homPow β n) γ.out = s) : d.obj s ⟶ d'.obj s :=
  Groupoid.inv (d.path n γ.out s h) ≫ phiAt φ γ ≫ d'.path n γ.out s h

/-- `preimageAt` along equal numbers of steps. -/
theorem preimageAt_congr (γ : F.Cycles β) {m n : ℕ} (e : m = n) (s : F.leaves.obj b)
    (hm : F.leaves.map (homPow β m) γ.out = s) (hn : F.leaves.map (homPow β n) γ.out = s) :
    preimageAt φ γ m s hm = preimageAt φ γ n s hn := by
  subst e
  rfl

/-- Going once more around the cycle does not change `preimageAt`, since `φ_γ` commutes with the
automorphisms around the cycle. -/
theorem preimageAt_add (γ : F.Cycles β) (n : ℕ) (s : F.leaves.obj b)
    (h : F.leaves.map (homPow β n) γ.out = s)
    (h' : F.leaves.map (homPow β (F.cycleLength β γ.out + n)) γ.out = s) :
    preimageAt φ γ (F.cycleLength β γ.out + n) s h' = preimageAt φ γ n s h := by
  have hl := F.leaves_map_homPow_cycleLength β γ.out
  have hc : d.path _ γ.out γ.out hl ≫ phiAt φ γ = phiAt φ γ ≫ d'.path _ γ.out γ.out hl :=
    cycleAut_phiAt φ γ
  simp only [preimageAt]
  rw [d.path_add _ n hl h h', d'.path_add _ n hl h h', Groupoid.inv_eq_inv, Groupoid.inv_eq_inv,
    IsIso.inv_comp, Category.assoc, ← Category.assoc (phiAt φ γ), ← hc]
  simp

/-- `preimageAt` after `l q + n` steps is that after `n` steps. -/
theorem preimageAt_mul_add (γ : F.Cycles β) (q n : ℕ) (s : F.leaves.obj b)
    (h : F.leaves.map (homPow β n) γ.out = s)
    (h' : F.leaves.map (homPow β (F.cycleLength β γ.out * q + n)) γ.out = s) :
    preimageAt φ γ (F.cycleLength β γ.out * q + n) s h' = preimageAt φ γ n s h := by
  induction q with
  | zero => exact preimageAt_congr φ γ (by simp) s _ _
  | succ q ih =>
    have hfix : (F.leavesEquiv β)^[F.cycleLength β γ.out * q] γ.out = γ.out := by
      rw [Function.iterate_mul]
      refine Function.iterate_fixed ?_ q
      rw [← leaves_map_homPow]
      exact F.leaves_map_homPow_cycleLength β γ.out
    have h'' : F.leaves.map (homPow β (F.cycleLength β γ.out * q + n)) γ.out = s := by
      rw [leaves_map_homPow, Nat.add_comm, Function.iterate_add_apply, hfix, ← leaves_map_homPow]
      exact h
    have e : F.cycleLength β γ.out * (q + 1) + n =
        F.cycleLength β γ.out + (F.cycleLength β γ.out * q + n) := by ring
    rw [preimageAt_congr φ γ e s h' (by rwa [← e]), preimageAt_add φ γ _ s h'', ih h'']

/-- `preimageAt` does not depend on the number of steps. -/
theorem preimageAt_eq (γ : F.Cycles β) {m n : ℕ} (s : F.leaves.obj b)
    (hm : F.leaves.map (homPow β m) γ.out = s) (hn : F.leaves.map (homPow β n) γ.out = s) :
    preimageAt φ γ m s hm = preimageAt φ γ n s hn := by
  have hpos := F.cycleLength_pos β γ.out
  have hmod (k : ℕ) (hk : F.leaves.map (homPow β k) γ.out = s) :
      F.leaves.map (homPow β (k % F.cycleLength β γ.out)) γ.out = s := by
    rw [leaves_map_homPow, cycleLength, Function.iterate_mod_minimalPeriod_eq, ← leaves_map_homPow]
    exact hk
  have e1 : (F.leavesEquiv β)^[m % F.cycleLength β γ.out] γ.out = s := by
    rw [← leaves_map_homPow]
    exact hmod m hm
  have e2 : (F.leavesEquiv β)^[n % F.cycleLength β γ.out] γ.out = s := by
    rw [← leaves_map_homPow]
    exact hmod n hn
  have hmn : m % F.cycleLength β γ.out = n % F.cycleLength β γ.out :=
    Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 (Nat.mod_lt _ hpos))
      (Set.mem_Iio.2 (Nat.mod_lt _ hpos)) (e1.trans e2.symm)
  have hm' : F.leaves.map (homPow β (F.cycleLength β γ.out * (m / F.cycleLength β γ.out) +
      m % F.cycleLength β γ.out)) γ.out = s := by rwa [Nat.div_add_mod]
  have hn' : F.leaves.map (homPow β (F.cycleLength β γ.out * (n / F.cycleLength β γ.out) +
      n % F.cycleLength β γ.out)) γ.out = s := by rwa [Nat.div_add_mod]
  rw [preimageAt_congr φ γ (Nat.div_add_mod m (F.cycleLength β γ.out)).symm s hm hm',
    preimageAt_mul_add φ γ _ _ s (hmod m hm), preimageAt_congr φ γ hmn s (hmod m hm) (hmod n hn),
    ← preimageAt_mul_add φ γ (n / F.cycleLength β γ.out) _ s (hmod n hn) hn',
    preimageAt_congr φ γ (Nat.div_add_mod n (F.cycleLength β γ.out)) s hn' hn]

/-- `p(preimageAt) ω_s = ω'_s`. -/
theorem frame_preimageAt (γ : F.Cycles β) (n : ℕ) (s : F.leaves.obj b)
    (h : F.leaves.map (homPow β n) γ.out = s) :
    d.frame s ≫ X.proj.map (preimageAt φ γ n s h) = d'.frame s := by
  have e1 : d.frame s ≫ inv (X.proj.map (d.path n γ.out s h)) =
      inv (F.input.map (F.liftTo (homPow β n) h)) ≫ d.frame γ.out := by
    rw [IsIso.comp_inv_eq, Category.assoc, d.frame_path, IsIso.inv_hom_id_assoc]
  rw [preimageAt, Groupoid.inv_eq_inv, X.proj.map_comp, X.proj.map_comp, X.proj.map_inv,
    ← Category.assoc, e1, Category.assoc, reassoc_of% (frame_phiAt φ γ), d'.frame_path,
    IsIso.inv_hom_id_assoc]

/-- **The preimage of `φ`**: at a leaf `s`, `preimageAt` along the position of `s` on its
cycle. -/
noncomputable def preimage : d ⟶ d' where
  app s := preimageAt φ ⟦s⟧ _ s (Cycles.leaves_map_index rfl)
  frame_app s := frame_preimageAt φ _ _ s _
  xi_app s t h := by
    subst h
    have hn := Cycles.leaves_map_index (rfl : (⟦s⟧ : F.Cycles β) = ⟦s⟧)
    have hn1 : F.leaves.map (homPow β (Cycles.index (⟦s⟧ : F.Cycles β) s + 1))
        (⟦s⟧ : F.Cycles β).out = F.leaves.map β s := by
      rw [homPow_succ', Functor.map_comp_apply, hn]
    have key : ∀ (γ : F.Cycles β) (e : (⟦F.leaves.map β s⟧ : F.Cycles β) = γ) (k : ℕ)
        (hk : F.leaves.map (homPow β k) γ.out = F.leaves.map β s),
        preimageAt φ ⟦F.leaves.map β s⟧ _ (F.leaves.map β s) (Cycles.leaves_map_index rfl) =
          preimageAt φ γ k (F.leaves.map β s) hk := by
      rintro γ rfl k hk
      exact preimageAt_eq φ _ _ _ _
    change d.xi s _ rfl ≫ preimageAt φ ⟦F.leaves.map β s⟧ _ (F.leaves.map β s)
        (Cycles.leaves_map_index rfl) = preimageAt φ ⟦s⟧ _ s hn ≫ d'.xi s _ rfl
    rw [key _ (mk_leaves_map s) _ hn1, preimageAt, preimageAt, d.path_succ' _ hn rfl hn1,
      d'.path_succ' _ hn rfl hn1, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_comp]
    simp

/-- `preimage φ` at a leaf `s` of `γ` is `preimageAt` along any number of steps. -/
theorem preimage_app (γ : F.Cycles β) (n : ℕ) (s : F.leaves.obj b)
    (hs : (⟦s⟧ : F.Cycles β) = γ) (h : F.leaves.map (homPow β n) γ.out = s) :
    (preimage φ).app s = preimageAt φ γ n s h := by
  subst hs
  exact preimageAt_eq φ _ _ _ _

end Full

/-- **`toCycles` is fully faithful**. -/
noncomputable def fullyFaithful_toCycles : (toCycles X β).FullyFaithful where
  preimage φ := preimage φ
  map_preimage φ := by
    funext γ
    refine GroupoidOver.TwistedInertia.hom_ext ?_
    change (preimage φ).app γ.out = phiAt φ γ
    rw [preimage_app φ γ 0 γ.out (Cycles.mk_out γ) (by simp), preimageAt, path_zero, path_zero,
      Groupoid.inv_eq_inv]
    simp
  preimage_map f := by
    ext s
    rw [preimage_app _ _ _ s rfl (Cycles.leaves_map_index rfl), preimageAt, Groupoid.inv_eq_inv]
    exact (app_eq f _ _).symm

/-! #### Essential surjectivity -/

/-- The inputs of two morphisms of leaves with the same morphism of shapes are equal. -/
theorem input_map_eq {x x' : F.leaves.Elements} (f g : x ⟶ x') (h : f.hom = g.hom) :
    F.input.map f = F.input.map g := by
  rw [Functor.Elements.hom_ext h]

section Standard

variable (t : ∀ γ : F.Cycles β, X.TwistedInertia (F.holonomy β γ.out))

/-- The frame at a leaf `s` of `γ` of the standard decoration of `t`: the frame of `t γ`
composed with the inverse of the input of the lift of `βⁿ` from `γ.out` to `s`, `n` the position
of `s`. -/
noncomputable def stdFrame (γ : F.Cycles β) (s : F.leaves.obj b)
    (hs : (⟦s⟧ : F.Cycles β) = γ) : F.input.obj (F.leaf b s) ⟶ X.proj.obj (t γ).obj :=
  Groupoid.inv (F.input.map (F.liftTo (homPow β (γ.index s)) (Cycles.leaves_map_index hs))) ≫
    (t γ).frame

/-- The automorphism of `t γ` at the last leaf of `γ`, before `γ.out`, and the identity at the
other leaves. -/
noncomputable def stdAut (γ : F.Cycles β) (s : F.leaves.obj b) : (t γ).obj ⟶ (t γ).obj :=
  if γ.index s + 1 = F.cycleLength β γ.out then (t γ).aut else 𝟙 _

/-- Condition `(†)` for the standard decoration, on one cycle. -/
theorem stdFrame_comp (γ : F.Cycles β) (s : F.leaves.obj b) (hs : (⟦s⟧ : F.Cycles β) = γ)
    (hs' : (⟦F.leaves.map β s⟧ : F.Cycles β) = γ) :
    stdFrame t γ s hs ≫ X.proj.map (stdAut t γ s) =
      F.input.map (F.liftTo β (s := s) rfl) ≫ stdFrame t γ (F.leaves.map β s) hs' := by
  have hk := Cycles.leaves_map_index hs
  have hlt := Cycles.index_lt hs
  have hk1 : F.leaves.map (homPow β (γ.index s + 1)) γ.out = F.leaves.map β s := by
    rw [homPow_succ', Functor.map_comp_apply, hk]
  simp only [stdFrame, stdAut, Groupoid.inv_eq_inv]
  split_ifs with hw
  · -- the last leaf of the cycle: `β_* s = γ.out`
    have hout : F.leaves.map β s = γ.out := by
      rw [← hk1, hw]
      exact F.leaves_map_homPow_cycleLength β γ.out
    have hi : γ.index (F.leaves.map β s) = 0 := by
      rw [hout]
      exact Cycles.index_out γ
    rw [Category.assoc, ← (t γ).comm, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv,
      F.holonomy_hom_eq β rfl (F.leaves_map_homPow_cycleLength β γ.out), ← F.input.map_comp,
      ← F.input.map_comp]
    exact input_map_eq _ _ (by
      change homPow β (F.cycleLength β γ.out) ≫ homPow β (γ.index (F.leaves.map β s)) =
        homPow β (γ.index s) ≫ β
      rw [hi, homPow_zero, Category.comp_id, ← hw, homPow_succ'])
  · -- another leaf: the position goes up by one
    have hi : γ.index (F.leaves.map β s) = γ.index s + 1 :=
      Cycles.index_eq (by rw [← leaves_map_homPow]; exact hk1) (by omega)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc]
    congr 1
    rw [IsIso.eq_comp_inv, IsIso.inv_comp_eq, ← F.input.map_comp]
    exact input_map_eq _ _ (by
      change homPow β (γ.index (F.leaves.map β s)) = homPow β (γ.index s) ≫ β
      rw [hi, homPow_succ'])

/-- `stdFrame` along an equality of cycles. -/
theorem stdFrame_congr {γ γ' : F.Cycles β} (e : γ = γ') (s : F.leaves.obj b)
    (hs : (⟦s⟧ : F.Cycles β) = γ) (hs' : (⟦s⟧ : F.Cycles β) = γ') :
    stdFrame t γ' s hs' =
      stdFrame t γ s hs ≫ X.proj.map (eqToHom (congrArg (fun γ => (t γ).obj) e)) := by
  subst e
  simp

/-- At the leaf `γ.out`, `stdFrame` is the frame of `t γ`. -/
theorem stdFrame_out (γ : F.Cycles β) (h : (⟦γ.out⟧ : F.Cycles β) = γ) :
    stdFrame t γ γ.out h = (t γ).frame := by
  rw [stdFrame, input_map_eq _ (𝟙 _) (by
    change homPow β (γ.index γ.out) = 𝟙 b
    rw [Cycles.index_out, homPow_zero]), CategoryTheory.Functor.map_id, Groupoid.inv_eq_inv,
    IsIso.inv_id, Category.id_comp]

/-- **The standard decoration** of a family `t` of objects of the twisted inertia groupoids at
the cycles: at a leaf `s` of `γ`, the object of `t γ` and its frame transported to `s`, and the
identity, or, at the last leaf of `γ`, the automorphism of `t γ`. -/
noncomputable def std : Decoration X β where
  obj s := (t ⟦s⟧).obj
  frame s := stdFrame t ⟦s⟧ s rfl
  xi s r h := stdAut t ⟦s⟧ s ≫ eqToHom (congrArg (fun γ => (t γ).obj)
    ((mk_leaves_map s).symm.trans (congrArg _ h)))
  frame_xi s r h := by
    subst h
    rw [stdFrame_congr t (mk_leaves_map s).symm _ (mk_leaves_map s) rfl, X.proj.map_comp,
      ← Category.assoc, stdFrame_comp t _ s rfl (mk_leaves_map s), Category.assoc]

/-- The paths of the standard decoration from `γ.out` are identities before the last leaf. -/
theorem std_path (γ : F.Cycles β) (n : ℕ) (hn : n < F.cycleLength β γ.out)
    (s : F.leaves.obj b) (h : F.leaves.map (homPow β n) γ.out = s) :
    (std t).path n γ.out s h = eqToHom (congrArg (fun γ => (t γ).obj)
      (show (⟦γ.out⟧ : F.Cycles β) = ⟦s⟧ by rw [← h, leaves_map_homPow, mk_iterate])) := by
  induction n generalizing s with
  | zero =>
    obtain rfl : γ.out = s := by simpa using h
    rw [path_zero, eqToHom_refl]
    rfl
  | succ n ih =>
    have hr : F.leaves.map (homPow β n) γ.out = F.leaves.map (homPow β n) γ.out := rfl
    have hrs : F.leaves.map β (F.leaves.map (homPow β n) γ.out) = s := by
      rw [← h, homPow_succ', Functor.map_comp_apply]
    rw [path_succ' _ n hr hrs, ih (by omega) _ hr]
    have hγ : (⟦F.leaves.map (homPow β n) γ.out⟧ : F.Cycles β) = γ := by
      rw [leaves_map_homPow, mk_iterate, Cycles.mk_out]
    have hidx : Cycles.index (⟦F.leaves.map (homPow β n) γ.out⟧ : F.Cycles β)
        (F.leaves.map (homPow β n) γ.out) + 1 ≠
        F.cycleLength β (⟦F.leaves.map (homPow β n) γ.out⟧ : F.Cycles β).out := by
      rw [hγ, Cycles.index_eq (n := n) (by rw [← leaves_map_homPow]) (by omega)]
      omega
    simp only [std, stdAut, ite_eq_right hidx, Category.id_comp, eqToHom_trans]

/-- The automorphism around the cycle of the standard decoration at `γ.out` is that of
`t γ`. -/
theorem std_cycleAut (γ : F.Cycles β) :
    (std t).cycleAut γ.out ≫ eqToHom (congrArg (fun γ => (t γ).obj) (Cycles.mk_out γ)) =
      eqToHom (congrArg (fun γ => (t γ).obj) (Cycles.mk_out γ)) ≫ (t γ).aut := by
  have hpos := F.cycleLength_pos β γ.out
  obtain ⟨r, hr⟩ : ∃ r, F.leaves.map (homPow β (F.cycleLength β γ.out - 1)) γ.out = r :=
    ⟨_, rfl⟩
  have hl : F.leaves.map (homPow β (F.cycleLength β γ.out - 1 + 1)) γ.out = γ.out := by
    rw [Nat.sub_add_cancel hpos]
    exact F.leaves_map_homPow_cycleLength β γ.out
  have hrs : F.leaves.map β r = γ.out := by
    rw [← hr, ← Functor.map_comp_apply, ← homPow_succ']
    exact hl
  have hγ : (⟦r⟧ : F.Cycles β) = γ := by rw [← hr, leaves_map_homPow, mk_iterate, Cycles.mk_out]
  have hidx : Cycles.index (⟦r⟧ : F.Cycles β) r + 1 =
      F.cycleLength β (⟦r⟧ : F.Cycles β).out := by
    rw [hγ, Cycles.index_eq (n := F.cycleLength β γ.out - 1) (by rw [← hr, leaves_map_homPow])
      (by omega)]
    omega
  have haut : ∀ (γ₁ : F.Cycles β) (e : γ₁ = γ), (t γ₁).aut =
      eqToHom (congrArg (fun γ => (t γ).obj) e) ≫ (t γ).aut ≫
        eqToHom (congrArg (fun γ => (t γ).obj) e.symm) := by
    rintro γ₁ rfl
    simp
  rw [cycleAut, (std t).path_congr (Nat.sub_add_cancel hpos).symm _ _ _ hl,
    path_succ' _ _ hr hrs hl, std_path t γ _ (by omega) r hr]
  simp only [std, stdAut, ite_eq_left hidx, haut _ hγ, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  simp

/-- **`toCycles` is essentially surjective**: every family `t` is isomorphic to the image of its
standard decoration. -/
instance essSurj_toCycles : (toCycles X β).EssSurj where
  mem_essImage t := ⟨std t, ⟨asIso (fun γ => (⟨eqToHom (congrArg (fun γ => (t γ).obj)
    (Cycles.mk_out γ)), (stdFrame_congr t (Cycles.mk_out γ) γ.out rfl (Cycles.mk_out γ)).symm.trans
      (stdFrame_out t γ _), std_cycleAut t γ⟩ : ((toCycles X β).obj (std t) γ ⟶ t γ)))⟩⟩

end Standard

end Decoration

/-! ### The cardinality of the decorations -/

/-- **The cardinality of the decorations of `β`** (the proof of Theorem "Counts compose", Step 3):
when `I` has finite hom-sets and `X` has finitely many automorphisms of each object, finitely
many classes of each degree and degrees at least `1`,
`|D(β)| = ∏_c χ_X(polin(u_c); hol_c(β))(z^{|c|})`. -/
theorem cardinality_decoration [∀ K K' : I, Finite (K ⟶ K')] [∀ x : Y, Finite (x ⟶ x)]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (h1 : ∀ x, 1 ≤ X.degree x) :
    cardinality (Decoration.degree (X := X) (β := β)) = cyclesSeries X β := by
  classical
  have := Fintype.ofFinite (F.Cycles β)
  have hn : ∀ (γ : F.Cycles β) {a a' : X.TwistedInertia (F.holonomy β γ.out)}, (a ⟶ a') →
      F.cycleLength β γ.out * GroupoidOver.TwistedInertia.degree a' =
        F.cycleLength β γ.out * GroupoidOver.TwistedInertia.degree a :=
    fun γ _ _ f => congrArg (F.cycleLength β γ.out * ·)
      (GroupoidOver.TwistedInertia.degree_eq_of_hom f)
  have hfin : ∀ (γ : F.Cycles β) (e : ℕ),
      {κ : IsoClasses (X.TwistedInertia (F.holonomy β γ.out)) |
        F.cycleLength β γ.out * GroupoidOver.TwistedInertia.degree κ.out = e}.Finite :=
    fun γ e =>
      (GroupoidOver.TwistedInertia.finite_setOf_degree (hX (e / F.cycleLength β γ.out))).subset
        fun κ (hκ : F.cycleLength β γ.out * _ = e) => by
          change GroupoidOver.TwistedInertia.degree κ.out = e / F.cycleLength β γ.out
          rw [← hκ, Nat.mul_div_cancel_left _ (F.cycleLength_pos β γ.out)]
  rw [← cardinality_eq_of_fullyFaithful Decoration.fullyFaithful_toCycles
      (n' := fun a => ∑ γ, F.cycleLength β γ.out * GroupoidOver.TwistedInertia.degree (a γ))
      (fun f => Finset.sum_congr rfl fun γ _ => hn γ (f γ)) fun d => ?_,
    cardinality_pi (G := fun γ : F.Cycles β => X.TwistedInertia (F.holonomy β γ.out))
      (fun γ a => F.cycleLength β γ.out * GroupoidOver.TwistedInertia.degree a) hn hfin,
    cyclesSeries_eq]
  · refine Fintype.prod_congr _ _ fun γ => ?_
    rw [cardinality_mul_degree _ _ (F.cycleLength_pos β γ.out).ne',
      (GroupoidOver.twistedInertia X hX h1 (F.holonomy β γ.out) (fun κ => κ.out)
        isoClass_out).2.2]
  · change ∑ γ : F.Cycles β, F.cycleLength β γ.out * X.degree (d.obj γ.out) =
      ∑ s, X.degree (d.obj s)
    rw [Finset.sum_congr rfl fun s _ => d.degree_obj_eq s,
      Cycles.sum_leaves fun γ : F.Cycles β => X.degree (d.obj γ.out)]
    rfl

end Decorations

end GroupoidPolynomial

end Contraction
