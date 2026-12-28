import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TranscendentalSyntaxMathlib.Algebra.GroupoidSeries

/-!
# Fibred cardinality

Paper I (Structure) at main c21fa109, Section "Execution is a polynomial functor", subsection
"Fibred cardinality": the cardinality of a groupoid with degrees and its weighted cardinality, and
Lemma "Fibred cardinality" (STR-100) in its three forms, with the steps of its proof (the appendix
"Fibred cardinality" of the proofs of Section "Execution is a polynomial functor").

A functor of groupoids `π : A ⥤ C` *lifts every morphism to every object over its source*
(`LiftsMorphisms`) when for every object `a` of `A` and every morphism `γ : π(a) ⟶ c` some morphism
`α : a ⟶ a'` lies over `γ`. The fibre `π⁻¹(c)` is Mathlib's `Functor.Fiber π c`, a groupoid here
(`fiberGroupoid`); `π.Fiber c` has the objects `a` with `π(a) = c` and the morphisms over `𝟙 c`.

* `liftAction`: lifting makes `Aut(c)` act on the classes of the fibre over `c`;
  `smul_isoClass_eq_iff`: `γ [a] = [b]` exactly when some morphism from `a` to `b` lies over `γ`.
* `isoClass_mem_orbit_iff`: orbits are classes of `A`; `stabilizer_isoClass`: the stabiliser of
  `[a]` is the image of `Aut_A(a)` (`autOver`), whose kernel is `Aut_F(a)` (`autOverKerEquiv`);
  `ncard_orbit_mul_natCard_hom`: `|Aut(c) [a]| |Aut_A(a)| = |Aut(c)| |Aut_F(a)|`.
* `exists_isoClass_eq`: every class of `A` over the class of `c` meets the fibre over `c`;
  `fiberClassMap_preimage`: the classes of the fibre in one class of `A` form one orbit.
* `tsum_div_natCard_eq_tsum`: for every function `f` on the objects of `A` with values in `[0, ∞]`,
  equal on isomorphic objects,
  `∑_{[a]} f(a)/|Aut a| = ∑_{[c]} (∑_{[a] in π⁻¹(c)} f(a)/|Aut_F a|)/|Aut c|`.
* `cardinality`: `|G| = ∑_{[a]} z^{n(a)}/|Aut a|` in `ℚ[[z]]`; `weightedCardinality`:
  `|G|_w = ∑_{[a]} w(a) z^{n(a)}/|Aut a|` in `[0, ∞][[z]]`.
* `fibredCardinality`, `fibredCardinality_weighted`, `fibredCardinality_weighted_tsum`: the three
  forms of the lemma. `finite_setOf_degree_of_fiber`: finiteness of the classes of `A` of one
  degree from that of the fibres, for Lemma `lem:inertia`.

Readings of the paper's statements:
* "A morphism `α : a → a'` with `π(α) = γ`" is Mathlib's `IsHomLift γ α`: `π(a') = c`, and
  `π(α) = γ` along that equality.
* Degrees lie in `ℕ` (the paper's are at least `1`; nothing here uses that), and weights in
  `[0, ∞]` (`ℝ≥0∞`), both equal on isomorphic objects. The paper defines the weighted cardinality
  for weights `w(a) ∈ [0, ∞]` and says that it "has its coefficients in `[0, ∞]`".
* "Finite in each degree" is read as finitely many classes of each degree and finitely many
  automorphisms of each object (the paper's words; in a groupoid this gives finite hom-sets,
  `finite_hom_of_finite_aut`). The conclusion that every fibre is finite in each degree states
  both, with the hom-sets.
* The identities of power series are read in each degree `d`. The unweighted one is read in `ℚ`,
  with finite sums (`finsum`). The weighted one for `A` finite in each degree is read in `[0, ∞]`
  with finite sums; without the finiteness of classes the paper reads it "with its coefficients
  read in `[0, ∞]`", here with unordered sums (`tsum`), which need no finiteness.
* "The sum running over one object `c` in each class of `C`" is read for every choice `b` of these
  objects.

The package declarations used are `IsoClasses`, `isoClass`, `isoClass_eq_iff`, `isoClass_out`,
`nonempty_hom_out`, `natCard_hom_out`, `natCard_hom_self_eq`, `ValuedGroupoid.classMap` and
`ValuedGroupoid.classMap_isoClass` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`). No
core declaration is used.
-/

namespace Contraction

open CategoryTheory MulAction

open scoped ENNReal

universe u v u' v' w

/-! ## Groupoids with degrees and weights -/

section Cardinality

variable {G : Type u} [Groupoid.{v} G]

/-- In a groupoid the automorphisms of an object are as many as its endomorphisms. -/
theorem natCard_aut (x : G) : Nat.card (Aut x) = Nat.card (x ⟶ x) :=
  Nat.card_congr (Aut.isoEquiv.trans (Groupoid.isoEquivHom x x))

/-- An object with finitely many endomorphisms has at least one. -/
theorem natCard_hom_self_pos (x : G) [Finite (x ⟶ x)] : 0 < Nat.card (x ⟶ x) :=
  Nat.card_pos_iff.2 ⟨⟨𝟙 x⟩, inferInstance⟩

/-- In a groupoid, finitely many automorphisms of each object give finite hom-sets. -/
theorem finite_hom_of_finite_aut [∀ x : G, Finite (x ⟶ x)] (x y : G) : Finite (x ⟶ y) := by
  by_cases h : Nonempty (x ⟶ y)
  · obtain ⟨f⟩ := h
    exact Finite.of_equiv _ (Iso.homCongr (Iso.refl x) ((Groupoid.isoEquivHom x y).symm f))
  · have := not_nonempty_iff.1 h
    infer_instance

/-- **The cardinality** `|G| = ∑_{[a]} z^{n(a)}/|Aut a|` of a groupoid with degrees `n`, a power
series over `ℚ`: in degree `d`, the sum of `1/|Aut a|` over the classes of degree `d`, one object
`a` in each. The sum is a `finsum`, which is the paper's sum when `G` has finitely many classes of
degree `d`. -/
noncomputable def cardinality (n : G → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun d => ∑ᶠ (κ : IsoClasses G) (_ : κ ∈ {κ : IsoClasses G | n κ.out = d}),
    (Nat.card (κ.out ⟶ κ.out) : ℚ)⁻¹

/-- The coefficient of `|G|` in degree `d`. -/
theorem coeff_cardinality (n : G → ℕ) (d : ℕ) :
    PowerSeries.coeff d (cardinality n) =
      ∑ᶠ (κ : IsoClasses G) (_ : κ ∈ {κ : IsoClasses G | n κ.out = d}),
        (Nat.card (κ.out ⟶ κ.out) : ℚ)⁻¹ :=
  PowerSeries.coeff_mk _ _

/-- The coefficients of `|G|` are not negative. -/
theorem coeff_cardinality_nonneg (n : G → ℕ) (d : ℕ) : 0 ≤ PowerSeries.coeff d (cardinality n) := by
  rw [coeff_cardinality]
  exact finsum_nonneg fun _ => finsum_nonneg fun _ => inv_nonneg.2 (Nat.cast_nonneg _)

/-- Without classes of degree `d`, the coefficient of `|G|` in degree `d` is `0`. -/
theorem coeff_cardinality_eq_zero {n : G → ℕ} {d : ℕ} (h : ∀ κ : IsoClasses G, n κ.out ≠ d) :
    PowerSeries.coeff d (cardinality n) = 0 := by
  rw [coeff_cardinality,
    Set.eq_empty_of_forall_notMem (s := {κ : IsoClasses G | n κ.out = d}) fun κ hκ => h κ hκ,
    finsum_mem_empty]

/-- **The weighted cardinality** `|G|_w = ∑_{[a]} w(a) z^{n(a)}/|Aut a|` of a groupoid with degrees
`n` and weights `w` in `[0, ∞]`, a power series over `[0, ∞]`: in degree `d`, the sum over the
classes of `w(a)/|Aut a|` for the classes of degree `d` and `0` for the others. The sum is an
unordered sum in `[0, ∞]` (`tsum`), which needs no finiteness; with finitely many classes of degree
`d` it is the finite sum. An object with infinitely many automorphisms has `Nat.card (a ⟶ a) = 0`,
and its term is `∞` unless it is `0`; the results below exclude such objects. -/
noncomputable def weightedCardinality (n : G → ℕ) (w : G → ℝ≥0∞) : PowerSeries ℝ≥0∞ :=
  PowerSeries.mk fun d => ∑' κ : IsoClasses G,
    (if n κ.out = d then w κ.out else 0) / Nat.card (κ.out ⟶ κ.out)

/-- The coefficient of `|G|_w` in degree `d`. -/
theorem coeff_weightedCardinality (n : G → ℕ) (w : G → ℝ≥0∞) (d : ℕ) :
    PowerSeries.coeff d (weightedCardinality n w) =
      ∑' κ : IsoClasses G, (if n κ.out = d then w κ.out else 0) / Nat.card (κ.out ⟶ κ.out) :=
  PowerSeries.coeff_mk _ _

/-- Without classes of degree `d`, the coefficient of `|G|_w` in degree `d` is `0`. -/
theorem coeff_weightedCardinality_eq_zero {n : G → ℕ} {w : G → ℝ≥0∞} {d : ℕ}
    (h : ∀ κ : IsoClasses G, n κ.out ≠ d) : PowerSeries.coeff d (weightedCardinality n w) = 0 := by
  rw [coeff_weightedCardinality, tsum_eq_zero_iff]
  intro κ
  rw [ite_eq_right (h κ), ENNReal.zero_div]

/-- A finite sum of rationals that are not negative, read in `[0, ∞]`. -/
theorem ofReal_finsum_of_nonneg {ι : Type w} {q : ι → ℚ} (hq : ∀ i, 0 ≤ q i)
    (hfin : (Function.support q).Finite) :
    ENNReal.ofReal ((∑ᶠ i, q i : ℚ) : ℝ) = ∑' i, ENNReal.ofReal (q i : ℝ) := by
  rw [finsum_eq_sum_of_support_subset q hfin.coe_toFinset.ge, Rat.cast_sum,
    ENNReal.ofReal_sum_of_nonneg fun i _ => Rat.cast_nonneg.2 (hq i)]
  refine (tsum_eq_sum fun i hi => ?_).symm
  rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hi
  rw [hi, Rat.cast_zero, ENNReal.ofReal_zero]

/-- With finitely many automorphisms and finitely many classes of degree `d`, the coefficient of
`|G|` in degree `d`, read in `[0, ∞]`, is that of the weighted cardinality with the weight `1`. -/
theorem ofReal_coeff_cardinality [∀ x : G, Finite (x ⟶ x)] (n : G → ℕ) {d : ℕ}
    (hd : {κ : IsoClasses G | n κ.out = d}.Finite) :
    ENNReal.ofReal ((PowerSeries.coeff d (cardinality n) : ℚ) : ℝ) =
      ∑' κ : IsoClasses G, (if n κ.out = d then (1 : ℝ≥0∞) else 0) / Nat.card (κ.out ⟶ κ.out) := by
  rw [coeff_cardinality, finsum_mem_eq_finite_toFinset_sum _ hd, Rat.cast_sum,
    ENNReal.ofReal_sum_of_nonneg fun κ _ => Rat.cast_nonneg.2 (inv_nonneg.2 (Nat.cast_nonneg _))]
  have h0 : ∀ κ ∉ hd.toFinset,
      (if n κ.out = d then (1 : ℝ≥0∞) else 0) / Nat.card (κ.out ⟶ κ.out) = 0 := by
    intro κ hκ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hκ
    rw [ite_eq_right hκ, ENNReal.zero_div]
  rw [tsum_eq_sum h0]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hκ
  rw [ite_eq_left hκ, Rat.cast_inv, Rat.cast_natCast,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (natCard_hom_self_pos _)), ENNReal.ofReal_natCast,
    one_div]

end Cardinality

section Lifting

variable {A : Type u} [Groupoid.{v} A] {C : Type u'} [Groupoid.{v'} C] (π : A ⥤ C)

/-- `π` **lifts every morphism to every object over its source**: for every object `a` of `A`
and every morphism `γ : π(a) ⟶ c` of `C`, some morphism `α : a ⟶ a'` of `A` lies over `γ`
(Mathlib's `Functor.IsHomLift`). -/
class LiftsMorphisms : Prop where
  /-- Every morphism out of the image of an object lifts to a morphism out of that object. -/
  exists_lift : ∀ (a : A) {c : C} (γ : π.obj a ⟶ c), ∃ (a' : A) (α : a ⟶ a'), π.IsHomLift γ α

/-- The fibre `π⁻¹(c)` of a functor of groupoids (Mathlib's `Functor.Fiber`: the objects over `c`
and the morphisms over `𝟙 c`) is a groupoid. -/
instance fiberGroupoid (c : C) : Groupoid (π.Fiber c) :=
  { Functor.Fiber.fiberCategory with
    inv := fun φ => ⟨Groupoid.inv φ.1, by
      rw [Groupoid.inv_eq_inv]
      have := φ.2
      infer_instance⟩
    inv_comp := fun φ => Functor.Fiber.hom_ext (by exact Groupoid.inv_comp φ.1)
    comp_inv := fun φ => Functor.Fiber.hom_ext (by exact Groupoid.comp_inv φ.1) }

variable {π}

/-- The endomorphism of `c` that a morphism `α : a ⟶ b` of `A` between objects over `c` lies over:
`π(α)`, read at `c`. -/
def overHom {c : C} {a b : π.Fiber c} (α : a.1 ⟶ b.1) : c ⟶ c :=
  eqToHom a.2.symm ≫ π.map α ≫ eqToHom b.2

/-- A morphism between objects over `c` lies over `γ` exactly when `overHom` gives `γ`. -/
theorem isHomLift_iff_overHom {c : C} {a b : π.Fiber c} (α : a.1 ⟶ b.1) (γ : c ⟶ c) :
    π.IsHomLift γ α ↔ overHom α = γ := by
  constructor
  · intro h
    exact (IsHomLift.fac π γ α).symm
  · intro h
    exact IsHomLift.of_fac π γ α a.2 b.2 h.symm

/-- The identity lies over the identity. -/
@[simp] theorem overHom_id {c : C} (a : π.Fiber c) : overHom (𝟙 a.1) = 𝟙 c := by
  simp [overHom]

/-- `overHom` sends composites to composites. -/
theorem overHom_comp {c : C} {a b e : π.Fiber c} (α : a.1 ⟶ b.1) (β : b.1 ⟶ e.1) :
    overHom (α ≫ β) = overHom α ≫ overHom β := by
  simp [overHom]

/-- `overHom` sends inverses to inverses. -/
theorem overHom_inv {c : C} {a b : π.Fiber c} (α : a.1 ⟶ b.1) :
    overHom (Groupoid.inv α) = Groupoid.inv (overHom α) := by
  rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv]
  exact (IsIso.inv_eq_of_hom_inv_id (by rw [← overHom_comp, IsIso.hom_inv_id, overHom_id])).symm

/-- A morphism of the fibre lies over the identity. -/
theorem overHom_fiberHom {c : C} {a b : π.Fiber c} (φ : a ⟶ b) : overHom φ.1 = 𝟙 c :=
  (isHomLift_iff_overHom φ.1 (𝟙 c)).1 φ.2

/-- The morphism of the fibre given by a morphism of `A` over the identity. -/
def fiberHomOfOverHom {c : C} {a b : π.Fiber c} (α : a.1 ⟶ b.1) (h : overHom α = 𝟙 c) : a ⟶ b :=
  ⟨α, (isHomLift_iff_overHom α (𝟙 c)).2 h⟩

/-- The homomorphism `Aut_A(a) → Aut(c)` of an object `a` over `c`: `g ↦ π(g)`, read at `c`. -/
def autOver {c : C} (a : π.Fiber c) : Aut a.1 →* Aut c :=
  (Aut.autMulEquivOfIso (eqToIso a.2)).toMonoidHom.comp (π.mapAut a.1)

/-- `autOver` is `overHom` on the underlying morphisms. -/
theorem autOver_asIso_hom {c : C} (a : π.Fiber c) (g : Aut a.1) :
    (autOver a g).asIso.hom = overHom g.asIso.hom := by
  simp [autOver, overHom]

/-- The automorphisms of `a` in the fibre are the kernel of `autOver a`. -/
def autOverKerEquiv {c : C} (a : π.Fiber c) : (autOver a).ker ≃ (a ⟶ a) where
  toFun g := fiberHomOfOverHom g.1.asIso.hom (by
    rw [← autOver_asIso_hom, (autOver a).mem_ker.1 g.2]
    rfl)
  invFun φ := ⟨.of ((Groupoid.isoEquivHom _ _).symm φ.1), (autOver a).mem_ker.2
    (Aut.ext (Iso.ext (by rw [autOver_asIso_hom]; exact overHom_fiberHom φ)))⟩
  left_inv g := Subtype.ext (Aut.ext (Iso.ext rfl))
  right_inv φ := Functor.Fiber.hom_ext rfl

/-- `b` is reached from `a` over `γ`: some morphism of `A` from `a` to `b` lies over `γ`. -/
def LiftsTo {c : C} (γ : Aut c) (a b : π.Fiber c) : Prop :=
  ∃ α : a.1 ⟶ b.1, overHom α = γ.asIso.hom

/-- Every object is reached from itself over the identity. -/
theorem liftsTo_one {c : C} (a : π.Fiber c) : LiftsTo 1 a a :=
  ⟨𝟙 a.1, by simp⟩

/-- Reaching over `δ` and then over `γ` reaches over `γ * δ`. -/
theorem LiftsTo.mul {c : C} {γ δ : Aut c} {a b e : π.Fiber c} (h : LiftsTo δ a b)
    (h' : LiftsTo γ b e) : LiftsTo (γ * δ) a e := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨β, hβ⟩ := h'
  exact ⟨α ≫ β, by rw [overHom_comp, hα, hβ]; rfl⟩

/-- Reaching is compatible with the morphisms of the fibre at the target. -/
theorem LiftsTo.comp_fiberHom {c : C} {γ : Aut c} {a b b' : π.Fiber c} (h : LiftsTo γ a b)
    (φ : b ⟶ b') : LiftsTo γ a b' := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α ≫ φ.1, by rw [overHom_comp, hα, overHom_fiberHom, Category.comp_id]⟩

/-- Reaching is compatible with the morphisms of the fibre at the source. -/
theorem LiftsTo.fiberHom_comp {c : C} {γ : Aut c} {a a' b : π.Fiber c} (φ : a' ⟶ a)
    (h : LiftsTo γ a b) : LiftsTo γ a' b := by
  obtain ⟨α, hα⟩ := h
  exact ⟨φ.1 ≫ α, by rw [overHom_comp, hα, overHom_fiberHom, Category.id_comp]⟩

/-- Two objects reached from `a` over one `γ` are isomorphic in the fibre. -/
theorem LiftsTo.nonempty_hom {c : C} {γ : Aut c} {a b b' : π.Fiber c} (h : LiftsTo γ a b)
    (h' : LiftsTo γ a b') : Nonempty (b ⟶ b') := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨α', hα'⟩ := h'
  refine ⟨fiberHomOfOverHom (Groupoid.inv α ≫ α') ?_⟩
  rw [overHom_comp, overHom_inv, hα, hα', Groupoid.inv_eq_inv]
  exact IsIso.inv_hom_id _

/-- Lifting reaches, from every object over `c` and over every `γ ∈ Aut(c)`, an object over `c`. -/
theorem exists_liftsTo [LiftsMorphisms π] {c : C} (γ : Aut c) (a : π.Fiber c) :
    ∃ b : π.Fiber c, LiftsTo γ a b := by
  obtain ⟨a', α, hα⟩ := LiftsMorphisms.exists_lift (π := π) a.1 (eqToHom a.2 ≫ γ.asIso.hom)
  refine ⟨⟨a', IsHomLift.codomain_eq π (eqToHom a.2 ≫ γ.asIso.hom) α⟩, α, ?_⟩
  have h := IsHomLift.fac π (eqToHom a.2 ≫ γ.asIso.hom) α
  rw [eqToHom_refl, Category.id_comp] at h
  change eqToHom a.2.symm ≫ π.map α ≫ eqToHom _ = _
  rw [← h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

variable [LiftsMorphisms π]

/-- An object reached over `γ` from the chosen object of a class, chosen by `Classical.choice`. -/
noncomputable def liftOut {c : C} (γ : Aut c) (μ : IsoClasses (π.Fiber c)) : π.Fiber c :=
  (exists_liftsTo γ μ.out).choose

/-- `liftOut γ μ` is reached from the chosen object of `μ` over `γ`. -/
theorem liftsTo_liftOut {c : C} (γ : Aut c) (μ : IsoClasses (π.Fiber c)) :
    LiftsTo γ μ.out (liftOut γ μ) :=
  (exists_liftsTo γ μ.out).choose_spec

/-- The class of `liftOut γ [a]` is the class of every object reached from `a` over `γ`. -/
theorem isoClass_liftOut_eq_iff {c : C} (γ : Aut c) (a b : π.Fiber c) :
    isoClass (liftOut γ (isoClass a)) = isoClass b ↔ LiftsTo γ a b := by
  obtain ⟨φ⟩ := nonempty_hom_out a
  rw [isoClass_eq_iff]
  constructor
  · rintro ⟨ψ⟩
    exact ((liftsTo_liftOut γ (isoClass a)).comp_fiberHom ψ).fiberHom_comp (Groupoid.inv φ)
  · intro h
    exact (liftsTo_liftOut γ (isoClass a)).nonempty_hom (h.fiberHom_comp φ)

/-- **The action of `Aut(c)` on the classes of the fibre**, by lifting: `γ` sends the class of `a`
to the class of an object reached from `a` over `γ`. -/
noncomputable instance liftAction (c : C) : MulAction (Aut c) (IsoClasses (π.Fiber c)) where
  smul γ μ := isoClass (liftOut γ μ)
  one_smul μ := by
    obtain ⟨a, rfl⟩ : ∃ a, isoClass a = μ := ⟨μ.out, isoClass_out μ⟩
    exact (isoClass_liftOut_eq_iff 1 a a).2 (liftsTo_one a)
  mul_smul γ δ μ := by
    obtain ⟨a, rfl⟩ : ∃ a, isoClass a = μ := ⟨μ.out, isoClass_out μ⟩
    have hδ := (isoClass_liftOut_eq_iff δ a (liftOut δ (isoClass a))).1 rfl
    have hγ := (isoClass_liftOut_eq_iff γ (liftOut δ (isoClass a))
      (liftOut γ (isoClass (liftOut δ (isoClass a))))).1 rfl
    exact (isoClass_liftOut_eq_iff (γ * δ) a _).2 (hδ.mul hγ)

/-- `γ` sends the class of `a` to the class of `b` exactly when `b` is reached from `a` over `γ`. -/
theorem smul_isoClass_eq_iff {c : C} (γ : Aut c) (a b : π.Fiber c) :
    γ • isoClass a = isoClass b ↔ LiftsTo γ a b :=
  isoClass_liftOut_eq_iff γ a b

/-- **Orbits are classes of `A`**: two objects over `c` have classes in one orbit of `Aut(c)`
exactly when they are isomorphic in `A`. -/
theorem isoClass_mem_orbit_iff {c : C} (a b : π.Fiber c) :
    isoClass b ∈ orbit (Aut c) (isoClass a) ↔ Nonempty (a.1 ⟶ b.1) := by
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨α, -⟩ := (smul_isoClass_eq_iff γ a b).1 hγ
    exact ⟨α⟩
  · rintro ⟨α⟩
    exact ⟨Aut.of ((Groupoid.isoEquivHom c c).symm (overHom α)),
      (smul_isoClass_eq_iff _ a b).2 ⟨α, rfl⟩⟩

/-- **Stabilisers**: the stabiliser of the class of `a` is the image of `Aut_A(a)` in `Aut(c)`. -/
theorem stabilizer_isoClass {c : C} (a : π.Fiber c) :
    stabilizer (Aut c) (isoClass a) = (autOver a).range := by
  ext γ
  rw [mem_stabilizer_iff, smul_isoClass_eq_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨Aut.of (asIso α), Aut.ext (Iso.ext (by rw [autOver_asIso_hom]; exact hα))⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.asIso.hom, (autOver_asIso_hom a g).symm⟩

end Lifting

/-! ## Counting the classes over one class -/

section Counting

variable {A : Type u} [Groupoid.{v} A] {C : Type u'} [Groupoid.{v'} C] {π : A ⥤ C}

/-- The morphisms of a fibre are morphisms of `A`, so they are finite when those of `A` are. -/
instance instFiniteFiberHom {c : C} (a a' : π.Fiber c) [Finite (a.1 ⟶ a'.1)] :
    Finite (a ⟶ a') :=
  Finite.of_injective (fun φ : a ⟶ a' => φ.1) fun _ _ h => Functor.Fiber.hom_ext h

variable [LiftsMorphisms π]

/-- `|Aut_A(a)| = |Aut_F(a)| |Aut(c)_[a]|`: the automorphisms of `a` in `A` map onto the stabiliser
of its class in the fibre, with the automorphisms of `a` in the fibre as kernel. -/
theorem natCard_hom_eq_mul_natCard_stabilizer {c : C} (a : π.Fiber c) :
    Nat.card (a.1 ⟶ a.1) = Nat.card (a ⟶ a) * Nat.card (stabilizer (Aut c) (isoClass a)) := by
  rw [stabilizer_isoClass, ← Nat.card_congr (autOverKerEquiv a), Subgroup.card_ker_mul_card_range,
    natCard_aut]

/-- **Orbit and stabiliser** for the action by lifting:
`|Aut(c) [a]| |Aut_A(a)| = |Aut(c)| |Aut_F(a)|`. -/
theorem ncard_orbit_mul_natCard_hom {c : C} (a : π.Fiber c) :
    (orbit (Aut c) (isoClass a)).ncard * Nat.card (a.1 ⟶ a.1) =
      Nat.card (c ⟶ c) * Nat.card (a ⟶ a) := by
  rw [natCard_hom_eq_mul_natCard_stabilizer a, ← natCard_aut c, ← index_stabilizer,
    ← (stabilizer (Aut c) (isoClass a)).card_mul_index]
  ring

/-- The objects over `c` whose classes lie in one orbit have automorphism groups of one order in
the fibre. -/
theorem natCard_hom_eq_of_mem_orbit {c : C} [Finite (c ⟶ c)] {a a' : π.Fiber c}
    (h : isoClass a' ∈ orbit (Aut c) (isoClass a)) : Nat.card (a' ⟶ a') = Nat.card (a ⟶ a) := by
  obtain ⟨α⟩ := (isoClass_mem_orbit_iff a a').1 h
  have h1 := ncard_orbit_mul_natCard_hom a
  have h2 := ncard_orbit_mul_natCard_hom a'
  rw [orbit_eq_iff.2 h, ← natCard_hom_self_eq α, h1] at h2
  exact (Nat.eq_of_mul_eq_mul_left (natCard_hom_self_pos c) h2).symm

/-- **Every class of `A` over the class of `c` meets the fibre over `c`.** -/
theorem exists_isoClass_eq {c : C} (κ : IsoClasses A)
    (hκ : ValuedGroupoid.classMap π κ = isoClass c) : ∃ a : π.Fiber c, isoClass a.1 = κ := by
  obtain ⟨γ⟩ := isoClass_eq_iff.1 hκ
  obtain ⟨a', α, hα⟩ := LiftsMorphisms.exists_lift (π := π) κ.out γ
  exact ⟨⟨a', IsHomLift.codomain_eq π γ α⟩, (isoClass_eq_iff.2 ⟨α⟩).symm.trans (isoClass_out κ)⟩

variable (π) in
/-- The class in `A` of the chosen object of a class of the fibre over `c`: a class over `[c]`. -/
noncomputable def fiberClassMap (c : C) (μ : IsoClasses (π.Fiber c)) :
    ValuedGroupoid.classMap π ⁻¹' {isoClass c} :=
  ⟨isoClass μ.out.1, by
    rw [Set.mem_preimage, Set.mem_singleton_iff, ValuedGroupoid.classMap_isoClass, μ.out.2]⟩

/-- **Orbits are classes of `A`**: the classes of the fibre that `fiberClassMap` sends to the class
of `a` form the orbit of `[a]`. -/
theorem fiberClassMap_preimage {c : C} (a : π.Fiber c)
    (κ : ValuedGroupoid.classMap π ⁻¹' {isoClass c}) (hκ : isoClass a.1 = κ.1) :
    fiberClassMap π c ⁻¹' {κ} = orbit (Aut c) (isoClass a) := by
  ext μ
  rw [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, ← hκ]
  change isoClass μ.out.1 = isoClass a.1 ↔ _
  rw [eq_comm, isoClass_eq_iff, ← isoClass_mem_orbit_iff, isoClass_out]

variable [∀ a : A, Finite (a ⟶ a)] [∀ c : C, Finite (c ⟶ c)]

/-- **The classes over one class of `C`.** The classes of `A` over the class of `c`, each counted
with `f(a)/|Aut a|`, add up to the sum over the classes of the fibre over `c` of `f(a)/|Aut_F a|`,
divided by `|Aut c|`: the classes of the fibre in one class of `A` form one orbit of `Aut(c)`, and
orbit and stabiliser give their total. -/
theorem tsum_preimage_classMap (f : A → ℝ≥0∞) (hf : ∀ {a a' : A}, (a ⟶ a') → f a' = f a)
    (c : C) :
    ∑' κ : ValuedGroupoid.classMap π ⁻¹' {isoClass c}, f κ.1.out / Nat.card (κ.1.out ⟶ κ.1.out) =
      (∑' μ : IsoClasses (π.Fiber c), f μ.out.1 / Nat.card (μ.out ⟶ μ.out)) /
        Nat.card (c ⟶ c) := by
  have hc : (Nat.card (c ⟶ c) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (natCard_hom_self_pos c).ne'
  have : Finite (Aut c) := Finite.of_equiv _ (Aut.isoEquiv.trans (Groupoid.isoEquivHom c c)).symm
  rw [ENNReal.eq_div_iff hc (ENNReal.natCast_ne_top _), ← ENNReal.tsum_mul_left,
    ← tsum_fiberwise _ (fiberClassMap π c)]
  refine tsum_congr fun κ => ?_
  obtain ⟨a, ha⟩ := exists_isoClass_eq κ.1 κ.2
  have hfin : (orbit (Aut c) (isoClass a)).Finite := Set.finite_range _
  have hconst : ∀ μ : orbit (Aut c) (isoClass a),
      f μ.1.out.1 / Nat.card (μ.1.out ⟶ μ.1.out) = f a.1 / Nat.card (a ⟶ a) := by
    intro μ
    have hμ : isoClass μ.1.out ∈ orbit (Aut c) (isoClass a) := by
      rw [isoClass_out]
      exact μ.2
    obtain ⟨α⟩ := (isoClass_mem_orbit_iff a μ.1.out).1 hμ
    rw [hf α, natCard_hom_eq_of_mem_orbit hμ]
  rw [fiberClassMap_preimage a κ ha, tsum_congr hconst, ENNReal.tsum_set_const,
    ← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ha, natCard_hom_out,
    ← hf (nonempty_hom_out a.1).some, ← mul_div_assoc, ← mul_div_assoc,
    ENNReal.div_eq_div_iff (Nat.cast_ne_zero.2 (natCard_hom_self_pos a).ne')
      (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.2 (natCard_hom_self_pos a.1).ne')
      (ENNReal.natCast_ne_top _)]
  have key : ((orbit (Aut c) (isoClass a)).ncard : ℝ≥0∞) * Nat.card (a.1 ⟶ a.1) =
      Nat.card (c ⟶ c) * Nat.card (a ⟶ a) := by
    exact_mod_cast ncard_orbit_mul_natCard_hom a
  rw [show (Nat.card (a ⟶ a) : ℝ≥0∞) * (Nat.card (c ⟶ c) * f a.1) =
    (Nat.card (c ⟶ c) * Nat.card (a ⟶ a)) * f a.1 by ring, ← key]
  ring

/-- **Fibred cardinality for a function with values in `[0, ∞]`.** For every function `f` on the
objects of `A`, equal on isomorphic objects,
`∑_{[a]} f(a)/|Aut a| = ∑_{[c]} (∑_{[a] in π⁻¹(c)} f(a)/|Aut_F a|)/|Aut c|`, the classes of `C`
represented by any objects `b(ℓ)`. The sums are unordered sums in `[0, ∞]`. -/
theorem tsum_div_natCard_eq_tsum (f : A → ℝ≥0∞) (hf : ∀ {a a' : A}, (a ⟶ a') → f a' = f a)
    (b : IsoClasses C → C) (hb : ∀ l, isoClass (b l) = l) :
    ∑' κ : IsoClasses A, f κ.out / Nat.card (κ.out ⟶ κ.out) =
      ∑' l : IsoClasses C, (∑' μ : IsoClasses (π.Fiber (b l)),
        f μ.out.1 / Nat.card (μ.out ⟶ μ.out)) / Nat.card (b l ⟶ b l) := by
  rw [← tsum_fiberwise _ (ValuedGroupoid.classMap π)]
  refine tsum_congr fun l => ?_
  have h := tsum_preimage_classMap (π := π) f hf (b l)
  rw [hb l] at h
  exact h

end Counting

/-! ## Fibred cardinality -/

section FibredCardinality

variable {A : Type u} [Groupoid.{v} A] {C : Type u'} [Groupoid.{v'} C] {π : A ⥤ C}

variable (π) in
/-- Only finitely many classes of `C` have objects of degree `d` in their fibres. -/
theorem finite_setOf_exists_degree (n : A → ℕ) (hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a)
    {d : ℕ} (hA : {κ : IsoClasses A | n κ.out = d}.Finite) (b : IsoClasses C → C)
    (hb : ∀ l, isoClass (b l) = l) :
    {l : IsoClasses C | ∃ μ : IsoClasses (π.Fiber (b l)), n μ.out.1 = d}.Finite := by
  refine (hA.image (ValuedGroupoid.classMap π)).subset fun l ⟨μ, hμ⟩ =>
    ⟨isoClass μ.out.1, ?_, ?_⟩
  · exact (hn (nonempty_hom_out μ.out.1).some).symm.trans hμ
  · rw [ValuedGroupoid.classMap_isoClass, μ.out.2, hb]

/-- The terms of the unweighted formula: finitely many are not zero in each degree. -/
theorem finite_support_coeff_cardinality (n : A → ℕ) (hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a)
    {d : ℕ} (hA : {κ : IsoClasses A | n κ.out = d}.Finite) (b : IsoClasses C → C)
    (hb : ∀ l, isoClass (b l) = l) :
    (Function.support fun l : IsoClasses C =>
      PowerSeries.coeff d (cardinality fun a : π.Fiber (b l) => n a.1) /
        (Nat.card (b l ⟶ b l) : ℚ)).Finite := by
  refine (finite_setOf_exists_degree π n hn hA b hb).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_ofPred_eq, not_exists] at h
  exact hl (show PowerSeries.coeff d (cardinality fun a : π.Fiber (b l) => n a.1) /
      (Nat.card (b l ⟶ b l) : ℚ) = 0 by
    rw [coeff_cardinality_eq_zero (n := fun a : π.Fiber (b l) => n a.1) h, zero_div])

/-- The terms of the weighted formula: finitely many are not zero in each degree. -/
theorem finite_support_coeff_weightedCardinality (n : A → ℕ)
    (hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a) (w : A → ℝ≥0∞) {d : ℕ}
    (hA : {κ : IsoClasses A | n κ.out = d}.Finite) (b : IsoClasses C → C)
    (hb : ∀ l, isoClass (b l) = l) :
    (Function.support fun l : IsoClasses C =>
      PowerSeries.coeff d (weightedCardinality (fun a : π.Fiber (b l) => n a.1) fun a => w a.1) /
        (Nat.card (b l ⟶ b l) : ℝ≥0∞)).Finite := by
  refine (finite_setOf_exists_degree π n hn hA b hb).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_ofPred_eq, not_exists] at h
  exact hl (show PowerSeries.coeff d (weightedCardinality (fun a : π.Fiber (b l) => n a.1)
      fun a => w a.1) / (Nat.card (b l ⟶ b l) : ℝ≥0∞) = 0 by
    rw [coeff_weightedCardinality_eq_zero (n := fun a : π.Fiber (b l) => n a.1) h,
      ENNReal.zero_div])

variable [LiftsMorphisms π] [∀ a : A, Finite (a ⟶ a)] [∀ c : C, Finite (c ⟶ c)]

omit [∀ a : A, Finite (a ⟶ a)] in
variable (π) in
/-- **Every fibre is finite in each degree**: with finitely many classes of degree `d` in `A`, the
fibre over `c`, with the degrees of `A`, has finitely many classes of degree `d`. -/
theorem finite_setOf_degree_fiber (n : A → ℕ) (hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a)
    {d : ℕ} (hA : {κ : IsoClasses A | n κ.out = d}.Finite) (c : C) :
    {μ : IsoClasses (π.Fiber c) | n μ.out.1 = d}.Finite := by
  have : Finite (Aut c) := Finite.of_equiv _ (Aut.isoEquiv.trans (Groupoid.isoEquivHom c c)).symm
  let Ψ : IsoClasses (π.Fiber c) → IsoClasses A := fun μ => isoClass μ.out.1
  refine (hA.preimage' (f := Ψ) fun κ _ => ?_).subset fun μ (hμ : n μ.out.1 = d) => ?_
  · rcases (Ψ ⁻¹' {κ}).eq_empty_or_nonempty with h | ⟨μ₀, hμ₀⟩
    · rw [h]
      exact Set.finite_empty
    · refine (Set.finite_range fun γ : Aut c => γ • μ₀).subset fun μ hμ => ?_
      have h' : isoClass μ₀.out.1 = isoClass μ.out.1 :=
        (show Ψ μ₀ = κ from hμ₀).trans (show Ψ μ = κ from hμ).symm
      have := (isoClass_mem_orbit_iff μ₀.out μ.out).2 (isoClass_eq_iff.1 h')
      rw [isoClass_out, isoClass_out] at this
      exact this
  · show n (isoClass μ.out.1).out = d
    exact (hn (nonempty_hom_out μ.out.1).some).symm.trans hμ

omit [∀ a : A, Finite (a ⟶ a)] [∀ c : C, Finite (c ⟶ c)] in
variable (π) in
/-- **Finiteness from the fibres**: if only finitely many classes `ℓ` of `C` have objects of degree
`d` in the fibre over `b(ℓ)`, and each of these fibres has finitely many classes of degree `d`,
then `A` has finitely many classes of degree `d`. -/
theorem finite_setOf_degree_of_fiber (n : A → ℕ) (hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a)
    {d : ℕ} (b : IsoClasses C → C) (hb : ∀ l, isoClass (b l) = l)
    (hC : {l : IsoClasses C | ∃ μ : IsoClasses (π.Fiber (b l)), n μ.out.1 = d}.Finite)
    (hF : ∀ l, {μ : IsoClasses (π.Fiber (b l)) | n μ.out.1 = d}.Finite) :
    {κ : IsoClasses A | n κ.out = d}.Finite := by
  refine (hC.biUnion fun l _ => (hF l).image fun μ => isoClass μ.out.1).subset
    fun κ (hκ : n κ.out = d) => ?_
  obtain ⟨a, ha⟩ := exists_isoClass_eq (c := b (ValuedGroupoid.classMap π κ)) κ (hb _).symm
  obtain ⟨φ⟩ := nonempty_hom_out a
  obtain ⟨e⟩ := isoClass_eq_iff.1 (ha.trans (isoClass_out κ).symm)
  have hdeg : n (isoClass a).out.1 = d := by
    rw [← hn φ.1, ← hκ, hn e]
  exact Set.mem_biUnion (x := ValuedGroupoid.classMap π κ) ⟨isoClass a, hdeg⟩
    ⟨isoClass a, hdeg, (isoClass_eq_iff.2 ⟨φ.1⟩).trans ha⟩

/-- The unweighted identity in degree `d`, read in `ℚ`. -/
theorem coeff_cardinality_eq_finsum (n : A → ℕ) (hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a)
    {d : ℕ} (hA : {κ : IsoClasses A | n κ.out = d}.Finite) (b : IsoClasses C → C)
    (hb : ∀ l, isoClass (b l) = l) :
    PowerSeries.coeff d (cardinality n) = ∑ᶠ l : IsoClasses C,
      PowerSeries.coeff d (cardinality fun a : π.Fiber (b l) => n a.1) /
        (Nat.card (b l ⟶ b l) : ℚ) := by
  have hq : ∀ l : IsoClasses C,
      0 ≤ PowerSeries.coeff d (cardinality fun a : π.Fiber (b l) => n a.1) /
        (Nat.card (b l ⟶ b l) : ℚ) :=
    fun l => div_nonneg (coeff_cardinality_nonneg _ _) (Nat.cast_nonneg _)
  refine Rat.cast_injective (α := ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.2 (coeff_cardinality_nonneg _ _)) (Rat.cast_nonneg.2 (finsum_nonneg hq))).1 ?_)
  rw [ofReal_coeff_cardinality n hA,
    ofReal_finsum_of_nonneg hq (finite_support_coeff_cardinality (π := π) n hn hA b hb)]
  have hm := tsum_div_natCard_eq_tsum (π := π) (fun a => if n a = d then (1 : ℝ≥0∞) else 0)
    (fun α => by simp only [hn α]) b hb
  beta_reduce at hm
  rw [hm]
  refine tsum_congr fun l => ?_
  rw [← ofReal_coeff_cardinality (fun a : π.Fiber (b l) => n a.1)
      (finite_setOf_degree_fiber π n hn hA (b l)), Rat.cast_div, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (natCard_hom_self_pos _)), ENNReal.ofReal_natCast]

/-- **Fibred cardinality** (Paper I, Lemma "Fibred cardinality", STR-100), unweighted. Let
`π : A ⥤ C` lift every morphism to every object over its source, let `A` have degrees `n` and be
finite in each degree, and let every object of `C` have finitely many automorphisms. Then every
fibre, with the degrees of `A`, is finite in each degree, and in each degree `d`
`|A|_d = ∑_{[c]} |π⁻¹(c)|_d/|Aut c|`, the sum running over the objects `b(ℓ)` chosen in the classes
`ℓ` of `C`, with finitely many nonzero terms; the identity is read in `ℚ`. -/
theorem fibredCardinality (n : A → ℕ) (hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a)
    (hA : ∀ d, {κ : IsoClasses A | n κ.out = d}.Finite) (b : IsoClasses C → C)
    (hb : ∀ l, isoClass (b l) = l) :
    (∀ c : C, (∀ a a' : π.Fiber c, Finite (a ⟶ a')) ∧
      ∀ d, {μ : IsoClasses (π.Fiber c) | n μ.out.1 = d}.Finite) ∧
    ∀ d, (Function.support fun l : IsoClasses C =>
        PowerSeries.coeff d (cardinality fun a : π.Fiber (b l) => n a.1) /
          (Nat.card (b l ⟶ b l) : ℚ)).Finite ∧
      PowerSeries.coeff d (cardinality n) = ∑ᶠ l : IsoClasses C,
        PowerSeries.coeff d (cardinality fun a : π.Fiber (b l) => n a.1) /
          (Nat.card (b l ⟶ b l) : ℚ) :=
  ⟨fun c => ⟨finite_hom_of_finite_aut, fun d => finite_setOf_degree_fiber π n hn (hA d) c⟩,
    fun d => ⟨finite_support_coeff_cardinality n hn (hA d) b hb,
      coeff_cardinality_eq_finsum n hn (hA d) b hb⟩⟩

/-- **Fibred cardinality** (Paper I, Lemma "Fibred cardinality", STR-100), weighted, without the
finiteness of classes. Let `π : A ⥤ C` lift every morphism to every object over its source, let
`A` have degrees `n` and weights `w` in `[0, ∞]`, and let every object of `A` and of `C` have
finitely many automorphisms. Then in each degree `d`
`|A|_{w,d} = ∑_{[c]} |π⁻¹(c)|_{w,d}/|Aut c|`, the fibres having the degrees and weights of `A`
and the sum running over the objects `b(ℓ)` chosen in the classes `ℓ` of `C`; the identity is read
in `[0, ∞]`, with unordered sums. -/
theorem fibredCardinality_weighted_tsum (n : A → ℕ) (hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a)
    (w : A → ℝ≥0∞) (hw : ∀ {a a' : A}, (a ⟶ a') → w a' = w a) (b : IsoClasses C → C)
    (hb : ∀ l, isoClass (b l) = l) (d : ℕ) :
    PowerSeries.coeff d (weightedCardinality n w) = ∑' l : IsoClasses C,
      PowerSeries.coeff d (weightedCardinality (fun a : π.Fiber (b l) => n a.1) fun a => w a.1) /
        Nat.card (b l ⟶ b l) := by
  simp only [coeff_weightedCardinality]
  exact tsum_div_natCard_eq_tsum (π := π) (fun a => if n a = d then w a else 0)
    (fun α => by simp only [hn α, hw α]) b hb

/-- **Fibred cardinality** (Paper I, Lemma "Fibred cardinality", STR-100), weighted, for `A` finite
in each degree. With the hypotheses of `fibredCardinality` and weights `w` in `[0, ∞]`, every fibre
is finite in each degree, and in each degree `d` `|A|_{w,d} = ∑_{[c]} |π⁻¹(c)|_{w,d}/|Aut c|`, with
finitely many nonzero terms; the identity is read in `[0, ∞]`. -/
theorem fibredCardinality_weighted (n : A → ℕ) (hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a)
    (w : A → ℝ≥0∞) (hw : ∀ {a a' : A}, (a ⟶ a') → w a' = w a)
    (hA : ∀ d, {κ : IsoClasses A | n κ.out = d}.Finite) (b : IsoClasses C → C)
    (hb : ∀ l, isoClass (b l) = l) :
    (∀ c : C, (∀ a a' : π.Fiber c, Finite (a ⟶ a')) ∧
      ∀ d, {μ : IsoClasses (π.Fiber c) | n μ.out.1 = d}.Finite) ∧
    ∀ d, (Function.support fun l : IsoClasses C =>
        PowerSeries.coeff d (weightedCardinality (fun a : π.Fiber (b l) => n a.1) fun a => w a.1) /
          (Nat.card (b l ⟶ b l) : ℝ≥0∞)).Finite ∧
      PowerSeries.coeff d (weightedCardinality n w) = ∑ᶠ l : IsoClasses C,
        PowerSeries.coeff d (weightedCardinality (fun a : π.Fiber (b l) => n a.1) fun a => w a.1) /
          (Nat.card (b l ⟶ b l) : ℝ≥0∞) :=
  ⟨fun c => ⟨finite_hom_of_finite_aut, fun d => finite_setOf_degree_fiber π n hn (hA d) c⟩,
    fun d => ⟨finite_support_coeff_weightedCardinality n hn w (hA d) b hb, by
      rw [fibredCardinality_weighted_tsum (π := π) n hn w hw b hb d,
        tsum_eq_finsum (finite_support_coeff_weightedCardinality (π := π) n hn w (hA d) b hb)]⟩⟩

end FibredCardinality

end Contraction
