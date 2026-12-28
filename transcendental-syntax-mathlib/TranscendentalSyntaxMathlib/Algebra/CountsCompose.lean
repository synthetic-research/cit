import TranscendentalSyntaxMathlib.Algebra.CycleDecorations
import TranscendentalSyntaxMathlib.Algebra.ExtensionInertia

/-!
# Counts compose

Paper I (Structure) at main c21fa109, Section "What a context can see", subsection "Counts":
Theorem "Counts compose" (STR-127), with Steps 2 to 4 of its proof (the appendix "Counts compose"
of the proofs for that section), for every locally finite polynomial `F` from `I` to `J`, both
with finite hom-sets, and every groupoid `X` over `I` with degrees at least `1`, finitely many
automorphisms of each object and finitely many classes of each degree.

* `coeff_cardinality_fiber_eq_of_hom`: for a functor `π` that lifts every morphism to every object
  over its source, **the fibres over isomorphic objects have the same cardinality**, in each
  degree in which the source has finitely many classes.
* `finsum_div_natCard_eq_finsum`: **a sum over the classes, fibre by fibre**: Lemma "Fibred
  cardinality" for a function `f ≥ 0` in place of `z^{n(a)}`, with finitely many classes where
  `f ≠ 0`, read in `ℚ`.
* `GroupoidPolynomial.Decoration.toExt`, `extAut` and `extHom`: a decoration `(x_u, ω_u, ξ_u)_u`
  of `β` as the object `(b, (x_u, ω_u)_u)` of `Ext_F(X)` with its automorphism `(β, ξ)`, and a
  morphism `ζ` of decorations as `(id_b, ζ)`.
* `GroupoidPolynomial.Decoration.toFiber`: **the decorations of `β` as the fibre of `π` over
  `c = (b, ψ, β)`** (Step 3), a fully faithful (`Decoration.fullyFaithful_toFiber`) and
  essentially surjective (`Decoration.essSurj_toFiber`) functor; so
  `GroupoidPolynomial.cardinality_inertiaToShapes_fiber`: **the cardinality of that fibre is
  `∏_c χ_X(polin(u_c); hol_c(β))(z^{|c|})`**.
* `GroupoidPolynomial.countsCompose`: **Counts compose**, both claims of the theorem.

Readings of the paper's text, besides those of `ExtensionShapes.lean`, `ExtensionInertia.lean`,
`Holonomy.lean` and `CycleDecorations.lean` in this folder:
* Paper I's polynomials from `ℛ` to `ℛ` are read as polynomials from any groupoid `I` to any
  groupoid `J` with finite hom-sets; the theorem at `ℛ` is
  `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledCountsCompose.lean`.
* The identity of series is read coefficientwise, in each degree `d`, in `ℚ`: the characters, with
  coefficients in `ℕ`, are mapped to `ℚ[[z]]`, where Mathlib's `PowerSeries.expand` is defined.
* "`b` runs over one shape in each class of shapes with `polout(b) ∼ K`": the sum runs over the
  classes `κ` of shapes, the class counting when there is a morphism `K ⟶ polout(B κ)`, for a
  chosen shape `B κ` in each class; the identity holds for every choice of these shapes. The sum
  is a `finsum` with finitely many nonzero terms in each degree, which is proved; the sums over
  `β` and the products over the cycles are finite.
* The leaf `u_c` at which the holonomy of a cycle `c` starts is the leaf `γ.out` that Lean chooses
  in the cycle `γ`; the character at the holonomy does not depend on it
  (`characterSeries_holonomy_of_sameCycle`).

The proof differs from the paper's in Step 4, for the same statement. The paper shows that the
cardinality of the fibre is constant on the orbits of `Aut(b)` through the cycles and holonomies
of `αβα⁻¹`, and sums by the orbit-stabiliser theorem. Lean shows the constancy for every functor
that lifts morphisms (`coeff_cardinality_fiber_eq_of_hom`), with no computation of cycles, and
sums by `finsum_div_natCard_eq_finsum` for the functor `(b, ψ, β) ↦ b`, whose fibres are
discrete, with the pairs `(ψ, β)` of `Θ_y(b)` as classes; the number `N(β)` is
`natCard_frames`. The finiteness of the sum over the classes of shapes follows from that of
`Λ_{K,y}(Ext_F(X))` in each degree.

The package declarations used are `cardinality`, `coeff_cardinality_eq_finsum`,
`coeff_cardinality_eq_zero`, `coeff_cardinality_nonneg`, `finite_setOf_degree_fiber`,
`finite_setOf_exists_degree`, `LiftsMorphisms`, `natCard_hom_self_pos`,
`ofReal_coeff_cardinality`, `ofReal_finsum_of_nonneg`, `overHom_fiberHom`,
`tsum_div_natCard_eq_tsum` and `tsum_preimage_classMap`
(`TranscendentalSyntaxMathlib/Algebra/FibredCardinality.lean`); `IsoClasses`, `isoClass`,
`isoClass_eq_iff`, `isoClass_out`, `natCard_hom_self_eq`, `nonempty_hom_out` and
`ValuedGroupoid.classMap` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`);
`cardinality_eq_of_fullyFaithful` (`TranscendentalSyntaxMathlib/Algebra/CardinalityProducts.lean`);
`GroupoidPolynomial.Decoration` with its fields `obj`, `frame`, `xi` and `frame_xi`, its morphisms
with their fields `app` and `frame_app`, `Decoration.hom_ext`, `Decoration.comp_app`,
`Decoration.degree`, `Decoration.xi_app_of_eq`, `GroupoidPolynomial.cyclesSeries` and
`GroupoidPolynomial.cardinality_decoration`
(`TranscendentalSyntaxMathlib/Algebra/CycleDecorations.lean`); `GroupoidPolynomial.Extension`
with its morphisms and their fields `shape`, `obj` and `frame_comp`, `Extension.Hom.ext`,
`Extension.Hom.congr_obj`, `Extension.Hom.comp_obj_congr`, `Extension.Hom.eqToHom_comp_obj` and
`Extension.over` (`TranscendentalSyntaxMathlib/Algebra/PolynomialExtensions.lean`);
`GroupoidPolynomial` with its fields `Shape`, `leaves`, `input` and `output`,
`GroupoidPolynomial.eq_of_map_id`, `GroupoidPolynomial.input_map_liftTo_id_comp` and
`GroupoidPolynomial.liftTo` (`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`);
`GroupoidPolynomial.LocallyFinite` with its field `finite_aut`,
`GroupoidPolynomial.LocallyFinite.finiteInEachDegree` and
`GroupoidPolynomial.input_map_liftTo_of_eq_id`
(`TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean`); `GroupoidPolynomial.shapesOver`,
`GroupoidPolynomial.inertiaToShapes`, `GroupoidPolynomial.LiesOver` and
`GroupoidPolynomial.natCard_frames` (`TranscendentalSyntaxMathlib/Algebra/ExtensionInertia.lean`);
`GroupoidOver.TwistedInertia` with its fields `obj`, `frame`, `aut` and `comm`, its morphisms with
their fields `hom` and `aut_comp`, `GroupoidOver.TwistedInertia.hom_ext`,
`GroupoidOver.TwistedInertia.degree`, `GroupoidOver.TwistedInertia.degree_eq_of_hom`,
`GroupoidOver.TwistedInertia.finite_setOf_degree`, `GroupoidOver.TwistedInertia.forget`,
`GroupoidOver.TwistedInertia.fiberOfPair`, `GroupoidOver.TwistedInertia.fiberClassesEquiv`,
`GroupoidOver.TwistedPair` and `GroupoidOver.twistedInertia`
(`TranscendentalSyntaxMathlib/Algebra/TwistedInertia.lean`); `GroupoidOver.characterSeries`
(`TranscendentalSyntaxMathlib/Algebra/Characters.lean`); and `GroupoidOver` with its fields `proj`
and `degree` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`). No core declaration is
used.
-/

namespace Contraction

open CategoryTheory

open scoped ENNReal

universe u v w u₁ v₁ u₂ v₂ u' v' w'

/-! ### Sums over the classes of a groupoid, fibre by fibre -/

section FibredSums

variable {A : Type u} [Groupoid.{v} A] {C : Type u'} [Groupoid.{v'} C] {π : A ⥤ C}
  [LiftsMorphisms π] [∀ a : A, Finite (a ⟶ a)] [∀ c : C, Finite (c ⟶ c)]

/-- **Fibres over isomorphic objects have the same cardinality** in each degree `d` in which `A`
has finitely many classes: for `γ : c ⟶ c'`, `|π⁻¹(c')|_d = |π⁻¹(c)|_d`, the fibres having the
degrees of `A`. -/
theorem coeff_cardinality_fiber_eq_of_hom (n : A → ℕ) (hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a)
    {d : ℕ} (hA : {κ : IsoClasses A | n κ.out = d}.Finite) {c c' : C} (γ : c ⟶ c') :
    PowerSeries.coeff d (cardinality fun a : π.Fiber c' => n a.1) =
      PowerSeries.coeff d (cardinality fun a : π.Fiber c => n a.1) := by
  have key (c : C) : ENNReal.ofReal
      ((PowerSeries.coeff d (cardinality fun a : π.Fiber c => n a.1) : ℚ) : ℝ) =
      (∑' κ : ValuedGroupoid.classMap π ⁻¹' {isoClass c},
        (if n κ.1.out = d then (1 : ℝ≥0∞) else 0) / Nat.card (κ.1.out ⟶ κ.1.out)) *
        Nat.card (c ⟶ c) := by
    rw [ofReal_coeff_cardinality (fun a : π.Fiber c => n a.1)
        (finite_setOf_degree_fiber π n hn hA c),
      tsum_preimage_classMap (π := π) (fun a => if n a = d then (1 : ℝ≥0∞) else 0)
        (fun α => by simp only [hn α]) c,
      ENNReal.div_mul_cancel (Nat.cast_ne_zero.2 (natCard_hom_self_pos c).ne')
        (ENNReal.natCast_ne_top _)]
  refine Rat.cast_injective (α := ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.2 (coeff_cardinality_nonneg _ _))
    (Rat.cast_nonneg.2 (coeff_cardinality_nonneg _ _))).1 ?_)
  rw [key c, key c', isoClass_eq_iff.2 ⟨γ⟩, natCard_hom_self_eq γ]

/-- **Sums fibre by fibre**: for a function `f ≥ 0` on the objects of `A`, equal on isomorphic
objects and not zero on finitely many classes only,
`∑_{[a]} f(a)/|Aut a| = ∑_{[c]} (∑_{[a] in π⁻¹(c)} f(a)/|Aut_F a|)/|Aut c|`, the sum running over
the objects `b(ℓ)` chosen in the classes `ℓ` of `C`, with finitely many nonzero terms; the
identity is read in `ℚ`. -/
theorem finsum_div_natCard_eq_finsum (f : A → ℚ) (hf0 : ∀ a, 0 ≤ f a)
    (hf : ∀ {a a' : A}, (a ⟶ a') → f a' = f a) (hfin : {κ : IsoClasses A | f κ.out ≠ 0}.Finite)
    (b : IsoClasses C → C) (hb : ∀ l, isoClass (b l) = l) :
    (Function.support fun l : IsoClasses C => (∑ᶠ μ : IsoClasses (π.Fiber (b l)),
        f μ.out.1 / (Nat.card (μ.out ⟶ μ.out) : ℚ)) / (Nat.card (b l ⟶ b l) : ℚ)).Finite ∧
    ∑ᶠ κ : IsoClasses A, f κ.out / (Nat.card (κ.out ⟶ κ.out) : ℚ) =
      ∑ᶠ l : IsoClasses C, (∑ᶠ μ : IsoClasses (π.Fiber (b l)),
        f μ.out.1 / (Nat.card (μ.out ⟶ μ.out) : ℚ)) / (Nat.card (b l ⟶ b l) : ℚ) := by
  classical
  let n : A → ℕ := fun a => if f a = 0 then 0 else 1
  have hn : ∀ {a a' : A}, (a ⟶ a') → n a' = n a := fun α => by simp only [n, hf α]
  have hn1 (a : A) : n a = 1 ↔ f a ≠ 0 := by
    by_cases h : f a = 0 <;> simp [n, h]
  have hA : {κ : IsoClasses A | n κ.out = 1}.Finite :=
    hfin.subset fun κ (hκ : n κ.out = 1) => (hn1 _).1 hκ
  have hdiv (q : ℚ) (k : ℕ) (h : q / k ≠ 0) : q ≠ 0 := fun h0 => h (by rw [h0, zero_div])
  have hfib (c : C) : (Function.support fun μ : IsoClasses (π.Fiber c) =>
      f μ.out.1 / (Nat.card (μ.out ⟶ μ.out) : ℚ)).Finite :=
    (finite_setOf_degree_fiber π n hn hA c).subset fun μ hμ => (hn1 _).2 (hdiv _ _ hμ)
  have hsupp : (Function.support fun l : IsoClasses C => (∑ᶠ μ : IsoClasses (π.Fiber (b l)),
      f μ.out.1 / (Nat.card (μ.out ⟶ μ.out) : ℚ)) / (Nat.card (b l ⟶ b l) : ℚ)).Finite := by
    refine (finite_setOf_exists_degree π n hn hA b hb).subset fun l hl => ?_
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists] at h
    have h0 (μ : IsoClasses (π.Fiber (b l))) :
        f μ.out.1 / (Nat.card (μ.out ⟶ μ.out) : ℚ) = 0 := by
      by_contra hμ
      exact h μ ((hn1 _).2 (hdiv _ _ hμ))
    refine Function.mem_support.1 hl ?_
    rw [finsum_eq_zero_of_forall_eq_zero h0, zero_div]
  have hsuppA : (Function.support fun κ : IsoClasses A =>
      f κ.out / (Nat.card (κ.out ⟶ κ.out) : ℚ)).Finite :=
    hfin.subset fun κ hκ => hdiv _ _ hκ
  have hpos (κ : IsoClasses A) : 0 ≤ f κ.out / (Nat.card (κ.out ⟶ κ.out) : ℚ) :=
    div_nonneg (hf0 _) (Nat.cast_nonneg _)
  have hposF (c : C) (μ : IsoClasses (π.Fiber c)) :
      0 ≤ f μ.out.1 / (Nat.card (μ.out ⟶ μ.out) : ℚ) :=
    div_nonneg (hf0 _) (Nat.cast_nonneg _)
  have hq (l : IsoClasses C) : 0 ≤ (∑ᶠ μ : IsoClasses (π.Fiber (b l)),
      f μ.out.1 / (Nat.card (μ.out ⟶ μ.out) : ℚ)) / (Nat.card (b l ⟶ b l) : ℚ) :=
    div_nonneg (finsum_nonneg (hposF _)) (Nat.cast_nonneg _)
  have hconv (q : ℚ) (k : ℕ) (hk : 0 < k) :
      ENNReal.ofReal ((q / k : ℚ) : ℝ) = ENNReal.ofReal (q : ℝ) / k := by
    rw [Rat.cast_div, Rat.cast_natCast, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hk),
      ENNReal.ofReal_natCast]
  have eA : ∑' κ : IsoClasses A,
      ENNReal.ofReal ((f κ.out / (Nat.card (κ.out ⟶ κ.out) : ℚ) : ℚ) : ℝ) =
      ∑' κ : IsoClasses A, ENNReal.ofReal (f κ.out : ℝ) / Nat.card (κ.out ⟶ κ.out) :=
    tsum_congr fun κ => hconv (f κ.out) _ (natCard_hom_self_pos κ.out)
  have hm := tsum_div_natCard_eq_tsum (π := π) (fun a => ENNReal.ofReal (f a : ℝ))
    (fun α => by simp only [hf α]) b hb
  beta_reduce at hm
  refine ⟨hsupp, Rat.cast_injective (α := ℝ) ((ENNReal.ofReal_eq_ofReal_iff
    (Rat.cast_nonneg.2 (finsum_nonneg hpos)) (Rat.cast_nonneg.2 (finsum_nonneg hq))).1 ?_)⟩
  rw [ofReal_finsum_of_nonneg hpos hsuppA, ofReal_finsum_of_nonneg hq hsupp, eA, hm]
  refine tsum_congr fun l => ?_
  rw [hconv _ _ (natCard_hom_self_pos (b l)), ofReal_finsum_of_nonneg (hposF _) (hfib _),
    tsum_congr fun μ : IsoClasses (π.Fiber (b l)) =>
      hconv (f μ.out.1) _ (natCard_hom_self_pos μ.out)]

end FibredSums

namespace GroupoidPolynomial

variable {I : Type u₁} [Groupoid.{v₁} I] {J : Type u₂} [Groupoid.{v₂} J]
  {F : GroupoidPolynomial.{u, v, w} I J} {W : Type w'} {Y : Type u'} [Groupoid.{v'} Y]

/-! ### Decorations as objects of the extension -/

namespace Decoration

section Extension

variable {X : GroupoidOver I W Y} {b : F.Shape} {β : b ⟶ b}

/-- The object `(b, (x_u, ω_u)_u)` of `Ext_F(X)` of a decoration `(x_u, ω_u, ξ_u)_u`. -/
abbrev toExt (d : Decoration X β) : F.Extension X.proj :=
  ⟨b, d.obj, d.frame⟩

/-- The automorphism `(β, ξ)` of `(b, (x_u, ω_u)_u)` given by a decoration. -/
def extAut (d : Decoration X β) : d.toExt ⟶ d.toExt :=
  Extension.Hom.mk β d.xi d.frame_xi

/-- The shape of `(β, ξ)` is `β`. -/
@[simp] theorem extAut_shape (d : Decoration X β) : d.extAut.shape = β :=
  rfl

/-- The morphism `(id_b, ζ)` of `Ext_F(X)` of a morphism `ζ` of decorations. -/
def extHom {d d' : Decoration X β} (f : d ⟶ d') : d.toExt ⟶ d'.toExt :=
  Extension.Hom.mk (𝟙 b) (fun s t h => eqToHom (congrArg d.obj (F.eq_of_map_id h)) ≫ f.app t)
    fun s t h => by
      obtain rfl := F.eq_of_map_id h
      change d.frame s ≫ X.proj.map (eqToHom (congrArg d.obj (F.eq_of_map_id h)) ≫ f.app s) =
        F.input.map (F.liftTo (𝟙 b) h) ≫ d'.frame s
      rw [F.input_map_liftTo_id_comp h, eqToHom_refl, Category.id_comp, f.frame_app]

/-- The shape of `(id_b, ζ)` is `id_b`. -/
@[simp] theorem extHom_shape {d d' : Decoration X β} (f : d ⟶ d') : (extHom f).shape = 𝟙 b :=
  rfl

/-- `(β, ξ) (id_b, ζ) = (id_b, ζ) (β, ξ')` for a morphism `ζ` of decorations. -/
theorem extAut_comp_extHom {d d' : Decoration X β} (f : d ⟶ d') :
    d.extAut ≫ extHom f = extHom f ≫ d'.extAut :=
  Extension.Hom.ext (by simp) fun _ =>
    xi_app_of_eq f (F.eq_of_map_id rfl) rfl (by simp) (by simp)

/-- `(id_b, ζ)` keeps identities. -/
theorem extHom_id (d : Decoration X β) : extHom (𝟙 d) = 𝟙 d.toExt :=
  Extension.Hom.ext rfl fun _ => Category.comp_id _

/-- The composite of `(id_b, ζ)` and `(id_b, ζ')` at a leaf. -/
theorem extHom_comp_aux {d d' d'' : Decoration X β} (f : d ⟶ d') (g : d' ⟶ d'')
    (s : F.leaves.obj b) (h₀ : s = F.leaves.map (𝟙 b) s)
    (h₁ : F.leaves.map (𝟙 b) s = F.leaves.map (𝟙 b) s) :
    eqToHom (congrArg d.obj h₀) ≫ (f ≫ g).app (F.leaves.map (𝟙 b) s) =
      (eqToHom (congrArg d.obj h₀) ≫ f.app (F.leaves.map (𝟙 b) s)) ≫
        eqToHom (congrArg d'.obj h₁) ≫ g.app (F.leaves.map (𝟙 b) s) := by
  rw [eqToHom_refl, Category.id_comp, Decoration.comp_app, Category.assoc]

/-- `(id_b, ζ)` keeps composites. -/
theorem extHom_comp {d d' d'' : Decoration X β} (f : d ⟶ d') (g : d' ⟶ d'') :
    extHom (f ≫ g) = extHom f ≫ extHom g :=
  Extension.Hom.ext (Category.comp_id (𝟙 b)).symm fun s =>
    extHom_comp_aux f g s (F.eq_of_map_id rfl) rfl

end Extension

/-! ### The fibres of `π` -/

section Fibres

variable [CommMonoid W] (X : GroupoidOver I W Y) {K : J} (y : Aut K)

/-- The object `((b, (x_u, ω_u)_u), ψ, (β, ξ))` of the fibre of `π` over `c = (b, ψ, β)` of a
decoration `(x_u, ω_u, ξ_u)_u` of `β`. -/
def toFiberObj (c : F.shapesOver.TwistedInertia y) (d : Decoration X c.aut) :
    (inertiaToShapes F X y).Fiber c :=
  ⟨⟨d.toExt, c.frame, d.extAut, c.comm⟩, rfl⟩

/-- The morphism `(id_b, ζ)` of `Λ_{K,y}(Ext_F(X))` of a morphism `ζ` of decorations. -/
def toInertiaHom {c : F.shapesOver.TwistedInertia y} {d d' : Decoration X c.aut} (f : d ⟶ d') :
    (toFiberObj X y c d).1 ⟶ (toFiberObj X y c d').1 :=
  GroupoidOver.TwistedInertia.Hom.mk (extHom f)
    (by
      change c.frame ≫ F.shapesOver.proj.map (𝟙 c.obj) = c.frame
      rw [F.shapesOver.proj.map_id, Category.comp_id])
    (extAut_comp_extHom f)

/-- The morphism `(id_b, ζ)` of the fibre of `π` over `c` of a morphism `ζ` of decorations. -/
def toFiberHom {c : F.shapesOver.TwistedInertia y} {d d' : Decoration X c.aut} (f : d ⟶ d') :
    toFiberObj X y c d ⟶ toFiberObj X y c d' :=
  ⟨toInertiaHom X y f, IsHomLift.map (inertiaToShapes F X y) (toInertiaHom X y f)⟩

/-- **The decorations of `β` as the fibre of `π` over `c = (b, ψ, β)`** (the proof of Theorem
"Counts compose", Step 3): the functor sending a decoration `(x_u, ω_u, ξ_u)_u` to
`((b, (x_u, ω_u)_u), ψ, (β, ξ))` and a morphism `ζ` to `(id_b, ζ)`. -/
def toFiber (c : F.shapesOver.TwistedInertia y) :
    Decoration X c.aut ⥤ (inertiaToShapes F X y).Fiber c where
  obj := toFiberObj X y c
  map := toFiberHom X y
  map_id d := Functor.Fiber.hom_ext (GroupoidOver.TwistedInertia.hom_ext (extHom_id d))
  map_comp f g := Functor.Fiber.hom_ext (GroupoidOver.TwistedInertia.hom_ext (extHom_comp f g))

section Morphisms

variable {X y} {c : F.shapesOver.TwistedInertia y} {d d' : Decoration X c.aut}

/-- The morphism of `Ext_F(X)` of a morphism of the fibre of `π` over `c`. -/
def fiberExtHom (φ : toFiberObj X y c d ⟶ toFiberObj X y c d') : d.toExt ⟶ d'.toExt :=
  φ.1.hom

/-- A morphism of the fibre of `π` over `c` lies over the identity of the shape of `c`. -/
theorem fiberExtHom_shape (φ : toFiberObj X y c d ⟶ toFiberObj X y c d') :
    (fiberExtHom φ).shape = 𝟙 c.obj := by
  have h0 := overHom_fiberHom φ
  change eqToHom rfl ≫ (inertiaToShapes F X y).map φ.1 ≫ eqToHom rfl = 𝟙 c at h0
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h0
  exact congrArg GroupoidOver.TwistedInertia.Hom.hom h0

/-- A morphism of the fibre of `π` over `c` fixes the leaves. -/
theorem leaves_map_fiberExtHom (φ : toFiberObj X y c d ⟶ toFiberObj X y c d')
    (s : F.leaves.obj c.obj) : F.leaves.map (fiberExtHom φ).shape s = s := by
  rw [fiberExtHom_shape φ]
  exact (F.eq_of_map_id rfl).symm

/-- The morphism of decorations of a morphism of the fibre of `π` over `c`: its morphisms at the
leaves. -/
def ofFiberHom (φ : toFiberObj X y c d ⟶ toFiberObj X y c d') : d ⟶ d' where
  app s := (fiberExtHom φ).obj s s (leaves_map_fiberExtHom φ s)
  frame_app s := by
    have h := (fiberExtHom φ).frame_comp s s (leaves_map_fiberExtHom φ s)
    rwa [F.input_map_liftTo_of_eq_id (fiberExtHom_shape φ) _ rfl, eqToHom_refl,
      Category.id_comp] at h
  xi_app s t h := by
    subst h
    have key : d.extAut ≫ fiberExtHom φ = fiberExtHom φ ≫ d'.extAut := φ.1.aut_comp
    exact (Extension.Hom.congr_obj key s _ (by simp [fiberExtHom_shape φ])
      (by simp [fiberExtHom_shape φ])).trans
      (Extension.Hom.comp_obj_congr (fiberExtHom φ) d'.extAut (leaves_map_fiberExtHom φ s) rfl
        (by rw [leaves_map_fiberExtHom φ s, extAut_shape]) (leaves_map_fiberExtHom φ s) rfl)

end Morphisms

variable (c : F.shapesOver.TwistedInertia y)

/-- **`toFiber` is fully faithful**. -/
def fullyFaithful_toFiber : (toFiber X y c).FullyFaithful where
  preimage φ := ofFiberHom φ
  map_preimage φ := Functor.Fiber.hom_ext (GroupoidOver.TwistedInertia.hom_ext
    (Extension.Hom.ext (fiberExtHom_shape φ).symm fun _ =>
      Extension.Hom.eqToHom_comp_obj (fiberExtHom φ) (F.eq_of_map_id rfl)
        (leaves_map_fiberExtHom φ _)))
  preimage_map f := hom_ext fun s => by
    change eqToHom _ ≫ f.app s = f.app s
    rw [eqToHom_refl, Category.id_comp]

/-- **`toFiber` is essentially surjective**: an object of the fibre of `π` over `c` is the image
of the decoration of its objects, frames and morphisms at the leaves. -/
instance essSurj_toFiber : (toFiber X y c).EssSurj where
  mem_essImage a := by
    obtain ⟨a, rfl⟩ := a
    exact ⟨⟨a.obj.obj, a.obj.frame, a.aut.obj, a.aut.frame_comp⟩, ⟨Iso.refl _⟩⟩

end Fibres

end Decoration

section Fibres

variable [CommMonoid W] (X : GroupoidOver I W Y) {K : J} (y : Aut K)

/-- **The cardinality of the fibre of `π` over `c = (b, ψ, β)`** (the proof of Theorem "Counts
compose", Step 3): with the degrees of `Λ_{K,y}(Ext_F(X))`, it is
`∏_c χ_X(polin(u_c); hol_c(β))(z^{|c|})`, when `I` has finite hom-sets and `X` has finitely many
automorphisms of each object, finitely many classes of each degree and degrees at least `1`. -/
theorem cardinality_inertiaToShapes_fiber [∀ K K' : I, Finite (K ⟶ K')]
    [∀ x : Y, Finite (x ⟶ x)] (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.degree x) (c : F.shapesOver.TwistedInertia y) :
    cardinality (fun a : (inertiaToShapes F X y).Fiber c =>
      GroupoidOver.TwistedInertia.degree a.1) = cyclesSeries X c.aut := by
  rw [cardinality_eq_of_fullyFaithful (Decoration.fullyFaithful_toFiber X y c)
    (n := Decoration.degree) (fun f => GroupoidOver.TwistedInertia.degree_eq_of_hom f.1)
    fun _ => rfl]
  exact cardinality_decoration X hX h1

end Fibres

/-! ### Counts compose -/

variable [CommMonoid W] (F) (X : GroupoidOver I W Y)

/-- **Counts compose** (Paper I, Theorem "Counts compose", STR-127). For a locally finite
polynomial `F` from `I` to `J`, both with finite hom-sets, and a groupoid `X` over `I` with
degrees at least `1`, finitely many automorphisms of each object and finitely many classes of each
degree: `Ext_F(X)` is finite in each degree, and, for every `K`, every `y ∈ Aut(K)` and every
degree `d`, read in `ℚ`, the coefficient of `z^d` in `χ_{Ext_F(X)}(K; y)` is
`|C(y)| ∑_b |Aut(b)|⁻¹ ∑_β ∏_c χ_X(polin(u_c); hol_c(β))(z^{|c|})`, where `b = B κ` runs over the
shape chosen in each class `κ` of shapes with a morphism `K ⟶ polout(b)`, `β` over the
automorphisms of `b` that lie over the class of `y` and `c` over the cycles of `β`; the sum over
the classes has finitely many nonzero terms. -/
theorem countsCompose (hF : F.LocallyFinite) [∀ K K' : I, Finite (K ⟶ K')]
    [∀ K K' : J, Finite (K ⟶ K')] [∀ x : Y, Finite (x ⟶ x)]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (h1 : ∀ x, 1 ≤ X.degree x)
    (B : IsoClasses F.Shape → F.Shape) (hB : ∀ κ, isoClass (B κ) = κ) :
    ((∀ e e' : F.Extension X.proj, Finite (e ⟶ e')) ∧
      (∀ d, {κ : IsoClasses (F.Extension X.proj) |
        (Extension.over F X).degree κ.out = d}.Finite) ∧
      ∀ e, 1 ≤ (Extension.over F X).degree e) ∧
    ∀ (K : J) (y : Aut K) (d : ℕ),
      (Function.support fun κ : IsoClasses F.Shape => (Nat.card (B κ ⟶ B κ) : ℚ)⁻¹ *
        ∑ᶠ (β : B κ ⟶ B κ) (_ : LiesOver β y), PowerSeries.coeff d (cyclesSeries X β)).Finite ∧
      ((PowerSeries.coeff d ((Extension.over F X).characterSeries K y) : ℕ) : ℚ) =
        Nat.card (Subgroup.centralizer {y}) * ∑ᶠ (κ : IsoClasses F.Shape)
          (_ : Nonempty (K ⟶ F.output.obj (B κ))), (Nat.card (B κ ⟶ B κ) : ℚ)⁻¹ *
            ∑ᶠ (β : B κ ⟶ B κ) (_ : LiesOver β y), PowerSeries.coeff d (cyclesSeries X β) := by
  classical
  have hfin := hF.finiteInEachDegree X hX h1
  refine ⟨hfin, fun K y d => ?_⟩
  obtain ⟨hZhom, hZcls, hZ1⟩ := hfin
  have : ∀ e : F.Extension X.proj, Finite (e ⟶ e) := fun e => hZhom e e
  have := hF.finite_aut
  have hdeg : ∀ {a a' : (Extension.over F X).TwistedInertia y}, (a ⟶ a') →
      GroupoidOver.TwistedInertia.degree a' = GroupoidOver.TwistedInertia.degree a :=
    fun f => GroupoidOver.TwistedInertia.degree_eq_of_hom f
  have hA (e : ℕ) : {κ : IsoClasses ((Extension.over F X).TwistedInertia y) |
      GroupoidOver.TwistedInertia.degree κ.out = e}.Finite :=
    GroupoidOver.TwistedInertia.finite_setOf_degree (hZcls e)
  have hgfib (c : F.shapesOver.TwistedInertia y) : PowerSeries.coeff d (cyclesSeries X c.aut) =
      PowerSeries.coeff d (cardinality fun a : (inertiaToShapes F X y).Fiber c =>
        GroupoidOver.TwistedInertia.degree a.1) := by
    rw [cardinality_inertiaToShapes_fiber X y hX h1 c]
  have hg0 (c : F.shapesOver.TwistedInertia y) :
      0 ≤ PowerSeries.coeff d (cyclesSeries X c.aut) := by
    rw [hgfib]
    exact coeff_cardinality_nonneg _ _
  have hg : ∀ {c c' : F.shapesOver.TwistedInertia y}, (c ⟶ c') →
      PowerSeries.coeff d (cyclesSeries X c'.aut) = PowerSeries.coeff d (cyclesSeries X c.aut) :=
    fun φ => by
      rw [hgfib, hgfib]
      exact coeff_cardinality_fiber_eq_of_hom (π := inertiaToShapes F X y) _ hdeg (hA d) φ
  have hgfin : {l : IsoClasses (F.shapesOver.TwistedInertia y) |
      PowerSeries.coeff d (cyclesSeries X l.out.aut) ≠ 0}.Finite := by
    refine (finite_setOf_exists_degree (inertiaToShapes F X y) _ hdeg (hA d) (fun l => l.out)
      isoClass_out).subset fun l hl => ?_
    by_contra h
    simp only [Set.mem_ofPred_eq, not_exists] at h
    exact hl ((hgfib _).trans (coeff_cardinality_eq_zero h))
  obtain ⟨hsupp, hsum⟩ := finsum_div_natCard_eq_finsum
    (π := GroupoidOver.TwistedInertia.forget F.shapesOver y)
    (fun c => PowerSeries.coeff d (cyclesSeries X c.aut)) hg0 hg hgfin B hB
  have e1 : ((PowerSeries.coeff d ((Extension.over F X).characterSeries K y) : ℕ) : ℚ) =
      ∑ᶠ l : IsoClasses (F.shapesOver.TwistedInertia y),
        PowerSeries.coeff d (cyclesSeries X l.out.aut) / (Nat.card (l.out ⟶ l.out) : ℚ) := by
    have h := congrArg (PowerSeries.coeff d)
      ((Extension.over F X).twistedInertia hZcls hZ1 y (fun κ => κ.out) isoClass_out).2.2
    rw [PowerSeries.coeff_map, Nat.coe_castRingHom, coeff_cardinality_eq_finsum
      (π := inertiaToShapes F X y) _ hdeg (hA d) (fun l => l.out) isoClass_out] at h
    refine h.symm.trans (finsum_congr fun l => ?_)
    rw [hgfib]
  have hinner (b : F.Shape) :
      ∑ᶠ μ : IsoClasses ((GroupoidOver.TwistedInertia.forget F.shapesOver y).Fiber b),
        PowerSeries.coeff d (cyclesSeries X μ.out.1.aut) / (Nat.card (μ.out ⟶ μ.out) : ℚ) =
      Nat.card (Subgroup.centralizer {y}) *
        ∑ᶠ (β : b ⟶ b) (_ : LiesOver β y), PowerSeries.coeff d (cyclesSeries X β) := by
    have hone (μ : IsoClasses ((GroupoidOver.TwistedInertia.forget F.shapesOver y).Fiber b)) :
        Nat.card (μ.out ⟶ μ.out) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨𝟙 _⟩⟩
    have hpair (q : F.shapesOver.TwistedPair y b) : PowerSeries.coeff d
        (cyclesSeries X (GroupoidOver.TwistedInertia.fiberClassesEquiv b q).out.1.aut) =
          PowerSeries.coeff d (cyclesSeries X q.1.2) := by
      obtain ⟨φ⟩ := nonempty_hom_out (GroupoidOver.TwistedInertia.fiberOfPair F.shapesOver y b q)
      exact (hg φ.1).symm
    have hcard (β : b ⟶ b) : Nat.card {q : F.shapesOver.TwistedPair y b // q.1.2 = β} =
        Nat.card {ψ : K ⟶ F.output.obj b // y.asIso.hom ≫ ψ = ψ ≫ F.output.map β} :=
      Nat.card_congr
        { toFun := fun q => ⟨q.1.1.1, (congrArg (fun β' : b ⟶ b =>
            y.asIso.hom ≫ q.1.1.1 = q.1.1.1 ≫ F.output.map β') q.2).mp q.1.2⟩
          invFun := fun ψ => ⟨⟨(ψ.1, β), ψ.2⟩, rfl⟩
          left_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext rfl q.2.symm))
          right_inv := fun _ => rfl }
    have := Fintype.ofFinite (F.shapesOver.TwistedPair y b)
    have := Fintype.ofFinite (b ⟶ b)
    simp only [hone, Nat.cast_one, div_one]
    rw [← finsum_comp_equiv (GroupoidOver.TwistedInertia.fiberClassesEquiv b)]
    simp only [hpair]
    rw [finsum_eq_sum_of_fintype, ← Fintype.sum_fiberwise'
      (fun q : F.shapesOver.TwistedPair y b => q.1.2)
      (fun β => PowerSeries.coeff d (cyclesSeries X β))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul, hcard,
      natCard_frames, finsum_eq_if]
    rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp
  have hC : (Nat.card (Subgroup.centralizer {y}) : ℚ) ≠ 0 := by
    have : Finite (Aut K) :=
      Finite.of_equiv _ (Aut.isoEquiv.trans (Groupoid.isoEquivHom K K)).symm
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hS0 (b : F.Shape) (hb : IsEmpty (K ⟶ F.output.obj b)) :
      ∑ᶠ (β : b ⟶ b) (_ : LiesOver β y), PowerSeries.coeff d (cyclesSeries X β) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun β => ?_
    rw [finsum_eq_if, ite_eq_right_iff]
    exact fun h => (hb.false h.choose).elim
  refine ⟨hsupp.subset fun κ hκ => ?_, e1.trans (hsum.trans ?_)⟩
  · rw [Function.mem_support] at hκ ⊢
    rw [hinner, mul_div_assoc, div_eq_inv_mul]
    exact mul_ne_zero hC hκ
  · rw [mul_finsum]
    refine finsum_congr fun κ => ?_
    rw [hinner, finsum_eq_if]
    split_ifs with h
    · ring
    · rw [hS0 _ (not_nonempty_iff.1 h)]
      simp

end GroupoidPolynomial

end Contraction
