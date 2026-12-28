import TranscendentalSyntaxMathlib.Algebra.ExtensionShapes
import TranscendentalSyntaxMathlib.Algebra.TwistedInertia

/-!
# The twisted inertia of an extension over that of its shapes

Paper I (Structure) at main c21fa109: from Section "What a context can see", subsection "Counts",
the automorphisms of a shape that lie over the class of `y`, defined before Theorem "Counts
compose" (STR-127); and, from the proof of that theorem (the appendix "Counts compose" of the
proofs for that section), its Step 1, the functor `π` from the twisted inertia groupoid of an
extension to that of its shapes, which lifts every morphism to every object over its source, and
the number `N(β)` of its Step 4. Everything holds for every polynomial `F` from `I` to `J` and
every groupoid `X` over `I`.

* `GroupoidPolynomial.shapesOver F`: the shapes as a groupoid over `J` by `polout`, with no
  weights and the degree `0`.
* `GroupoidPolynomial.framedAut ψ β`: `ψ⁻¹ polout(β) ψ ∈ Aut(K)` for a frame `ψ : K ⟶ polout(b)`;
  `framedAut_eq_iff`: it is `y` exactly when `polout(β) ψ = ψ y`; `framingHom_shapesOver`: it is
  the framing homomorphism `GroupoidOver.framingHom` of `shapesOver F` at `b`, applied to `β`.
* `GroupoidPolynomial.LiesOver β y`: **`β` lies over the class of `y`**, `ψ⁻¹ polout(β) ψ` being
  conjugate to `y` for some frame `ψ`. `isConj_framedAut` and `liesOver_iff_forall`: **for one,
  equivalently every, frame**; `liesOver_iff_exists`: exactly when some frame `ψ` gives
  `ψ⁻¹ polout(β) ψ = y`.
* `GroupoidPolynomial.framesEquivCentralizer` and `natCard_frames`: **the number `N(β)`** of the
  frames `ψ` with `ψ⁻¹ polout(β) ψ = y` is the order `|C(y)|` of the centraliser of `y` when `β`
  lies over the class of `y`, and `0` otherwise; for one such frame `ψ₀`, the others are the
  `ψ₀ a` with `a ∈ C(y)`.
* `GroupoidPolynomial.inertiaToShapes F X y`: **the functor
  `π : Λ_{K,y}(Ext_F(X)) ⥤ Λ_{K,y}(Sh)`** of Step 1, `((b, x), ψ, (β, ξ)) ↦ (b, ψ, β)` and
  `(α, ζ) ↦ α`. `liftsMorphisms_inertiaToShapes`: **`π` lifts every
  morphism to every object over its source**. The objects of `Λ_{K,y}(Sh)` have finitely many
  automorphisms when shapes do, by `GroupoidOver.TwistedInertia.instFiniteHom`.

Readings of the paper's text:
* Paper I's polynomials from `ℛ` to `ℛ` are read as polynomials from any groupoid `I` to any
  groupoid `J`, and the labelled list `K` with `y ∈ Aut(K)` as an object of `J` with an
  automorphism.
* "`Sh` read as a groupoid over `ℛ` by `polout`" is `shapesOver F`, with the weights in `Unit` and
  the degree `0` ("without degrees"), so that `Λ_{K,y}(Sh)` is its twisted inertia groupoid, as
  defined in `TranscendentalSyntaxMathlib/Algebra/TwistedInertia.lean`.
* A frame `ψ : K ⟶ polout(b)` exists exactly when `polout(b) ∼ K`, variants being related by a
  morphism (Definition "The groupoid `ℛ`"). `LiesOver` asks for one, and `liesOver_iff_forall`
  assumes one; so "`N(β)` is `0` unless `polout(b) ∼ K` and `β` lies over the class of `y`" is
  the second case of `natCard_frames`.
* `ψ⁻¹ polout(β) ψ = y` is read in diagrammatic order as `y ≫ ψ = ψ ≫ polout(β)`, the condition
  on the objects `(b, ψ, β)` of `Λ_{K,y}(Sh)`.
* In Step 1, the lift `a' = ((b', x'), ψ', (β', ξ'))` of the paper, with `x'_{α_* u} := x_u`,
  `ω'_{α_* u} := ω_u polin(α_u)⁻¹` and `ξ'_{α_* u} := ξ_u`, is built from the transport
  `(b', x')` of `(b, x)` along `α` and the morphism `τ = (α, (id_{x_u})_u)` to it
  (`Extension.transport`, `Extension.transportHom`), as the triple `((b', x'), polout(α) ψ,
  τ (β, ξ) τ⁻¹)`; its image under `π` is `(b', ψ', β')`, since `polout(α) ψ = ψ'` and
  `α β α⁻¹ = β'`, and `τ` lies over `α` in the sense of Mathlib's `Functor.IsHomLift`.

The package declarations used are `LiftsMorphisms`
(`TranscendentalSyntaxMathlib/Algebra/FibredCardinality.lean`); `GroupoidOver.TwistedInertia`
with its fields `obj`, `frame`, `aut` and `comm`, `GroupoidOver.TwistedInertia.Hom` with its
fields `hom`, `frame_comp` and `aut_comp`, `GroupoidOver.TwistedInertia.hom_ext`,
`GroupoidOver.TwistedInertia.comp_hom`, `GroupoidOver.TwistedInertia.eqToHom_hom` and
`GroupoidOver.TwistedInertia.mk_eq_mk`, and `GroupoidOver.framingHom` with
`GroupoidOver.framingHom_eq_iff` (`TranscendentalSyntaxMathlib/Algebra/TwistedInertia.lean`);
`GroupoidPolynomial.Extension.transport` and `GroupoidPolynomial.Extension.transportHom`
(`TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean`); `GroupoidPolynomial.Extension` with
its field `shape`, `GroupoidPolynomial.Extension.Hom` with its field `shape`, and
`GroupoidPolynomial.Extension.over`
(`TranscendentalSyntaxMathlib/Algebra/PolynomialExtensions.lean`); `GroupoidPolynomial`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`); and `GroupoidOver` with its
fields `proj`, `weight`, `degree`, `weight_eq_of_hom` and `degree_eq_of_hom`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂ u' v' w'

namespace GroupoidPolynomial

variable {I : Type u₁} [Groupoid.{v₁} I] {J : Type u₂} [Groupoid.{v₂} J]
  (F : GroupoidPolynomial.{u, v, w} I J)

/-! ### The shapes as a groupoid over `J` -/

/-- The shapes of `F` as a groupoid over `J` by `polout`, with no weights and the degree `0`. -/
@[simps] def shapesOver : GroupoidOver J Unit F.Shape where
  proj := F.output
  weight _ := ()
  degree _ := 0
  weight_eq_of_hom _ := rfl
  degree_eq_of_hom _ := rfl

variable {F} {K : J} {b : F.Shape}

/-! ### Automorphisms of a shape over the class of `y` -/

/-- `ψ⁻¹ polout(β) ψ ∈ Aut(K)`, for a frame `ψ : K ⟶ polout(b)` and `β : b ⟶ b`; in diagrammatic
order `ψ ≫ polout(β) ≫ ψ⁻¹`. -/
noncomputable def framedAut (ψ : K ⟶ F.output.obj b) (β : b ⟶ b) : Aut K :=
  Aut.of (asIso (ψ ≫ F.output.map β ≫ inv ψ))

/-- `ψ⁻¹ polout(β) ψ = y` exactly when `polout(β) ψ = ψ y`, in diagrammatic order
`y ≫ ψ = ψ ≫ polout(β)`. -/
theorem framedAut_eq_iff {ψ : K ⟶ F.output.obj b} {β : b ⟶ b} {y : Aut K} :
    framedAut ψ β = y ↔ y.asIso.hom ≫ ψ = ψ ≫ F.output.map β := by
  constructor
  · rintro rfl
    simp [framedAut]
  · intro h
    ext
    simp only [framedAut, asIso_hom]
    rw [← reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]

/-- `framedAut ψ β` is the framing homomorphism of the shapes over `J` at `b`, applied to `β`. -/
theorem framingHom_shapesOver (ψ : K ⟶ F.output.obj b) (β : b ⟶ b) :
    F.shapesOver.framingHom b ψ (Aut.of (asIso β)) = framedAut ψ β :=
  (F.shapesOver.framingHom_eq_iff).2 (framedAut_eq_iff.1 rfl)

/-- An automorphism `β` of a shape `b` **lies over the class of** `y ∈ Aut(K)` when, for some
frame `ψ : K ⟶ polout(b)`, `ψ⁻¹ polout(β) ψ` is conjugate to `y` in `Aut(K)`. -/
def LiesOver (β : b ⟶ b) (y : Aut K) : Prop :=
  ∃ ψ : K ⟶ F.output.obj b, IsConj (framedAut ψ β) y

/-- The automorphisms `ψ⁻¹ polout(β) ψ` and `ψ'⁻¹ polout(β) ψ'` of two frames are conjugate, by
`ψ'⁻¹ ψ`. -/
theorem isConj_framedAut (β : b ⟶ b) (ψ ψ' : K ⟶ F.output.obj b) :
    IsConj (framedAut ψ β) (framedAut ψ' β) := by
  refine isConj_iff.2 ⟨Aut.of (asIso (ψ ≫ inv ψ')), ?_⟩
  ext
  simp [framedAut]

/-- **One frame, equivalently every frame**: when `polout(b)` has a frame by `K`, `β` lies over
the class of `y` exactly when `ψ⁻¹ polout(β) ψ` is conjugate to `y` for every frame `ψ`. -/
theorem liesOver_iff_forall {β : b ⟶ b} {y : Aut K} (hK : Nonempty (K ⟶ F.output.obj b)) :
    LiesOver β y ↔ ∀ ψ : K ⟶ F.output.obj b, IsConj (framedAut ψ β) y :=
  ⟨fun ⟨ψ, h⟩ ψ' => (isConj_framedAut β ψ' ψ).trans h, fun h => ⟨hK.some, h _⟩⟩

/-- `β` lies over the class of `y` exactly when some frame `ψ` turns `polout(β)` into `y`
itself: `ψ⁻¹ polout(β) ψ = y`, in diagrammatic order `y ≫ ψ = ψ ≫ polout(β)`. -/
theorem liesOver_iff_exists {β : b ⟶ b} {y : Aut K} :
    LiesOver β y ↔ ∃ ψ : K ⟶ F.output.obj b, y.asIso.hom ≫ ψ = ψ ≫ F.output.map β := by
  constructor
  · rintro ⟨ψ, h⟩
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    refine ⟨c.asIso.inv ≫ ψ, ?_⟩
    simp [framedAut]
  · rintro ⟨ψ, h⟩
    exact ⟨ψ, (framedAut_eq_iff.2 h).symm ▸ IsConj.refl y⟩

/-- For a frame `ψ₀` with `ψ₀⁻¹ polout(β) ψ₀ = y`, the frames `ψ` with `ψ⁻¹ polout(β) ψ = y` are
the `ψ₀ a` with `a` in the centraliser `C(y)`: `ψ ↦ ψ₀⁻¹ ψ` is a bijection onto `C(y)`. -/
noncomputable def framesEquivCentralizer {β : b ⟶ b} {y : Aut K} (ψ₀ : K ⟶ F.output.obj b)
    (h₀ : y.asIso.hom ≫ ψ₀ = ψ₀ ≫ F.output.map β) :
    {ψ : K ⟶ F.output.obj b // y.asIso.hom ≫ ψ = ψ ≫ F.output.map β} ≃
      Subgroup.centralizer {y} :=
  have h₀' : F.output.map β ≫ inv ψ₀ = inv ψ₀ ≫ y.asIso.hom := by
    rw [IsIso.comp_inv_eq, Category.assoc, h₀, IsIso.inv_hom_id_assoc]
  { toFun := fun ψ => ⟨Aut.of (asIso (ψ.1 ≫ inv ψ₀)), by
      rw [Subgroup.mem_centralizer_singleton_iff]
      ext
      simp only [Aut.mul_asIso, Iso.trans_hom, asIso_hom]
      rw [← Category.assoc, ψ.2, Category.assoc, h₀', Category.assoc]⟩
    invFun := fun a => ⟨a.1.asIso.hom ≫ ψ₀, by
      have ha := congrArg (fun g : Aut K => g.asIso.hom)
        (Subgroup.mem_centralizer_singleton_iff.1 a.2)
      simp only [Aut.mul_asIso, Iso.trans_hom] at ha
      rw [← Category.assoc, ha, Category.assoc, h₀, Category.assoc]⟩
    left_inv := fun ψ => Subtype.ext (by simp)
    right_inv := fun a => Subtype.ext (by ext; simp) }

/-- **The number `N(β)`** of the frames `ψ : K ⟶ polout(b)` with `ψ⁻¹ polout(β) ψ = y`, in
diagrammatic order `y ≫ ψ = ψ ≫ polout(β)`: it is `|C(y)|`, the order of the centraliser of `y`
in `Aut(K)`, when `β` lies over the class of `y`, and `0` otherwise. -/
theorem natCard_frames (β : b ⟶ b) (y : Aut K) [Decidable (LiesOver β y)] :
    Nat.card {ψ : K ⟶ F.output.obj b // y.asIso.hom ≫ ψ = ψ ≫ F.output.map β} =
      if LiesOver β y then Nat.card (Subgroup.centralizer {y}) else 0 := by
  split_ifs with h
  · obtain ⟨ψ₀, h₀⟩ := liesOver_iff_exists.1 h
    exact Nat.card_congr (framesEquivCentralizer ψ₀ h₀)
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun ψ => h (liesOver_iff_exists.2 ⟨ψ.1, ψ.2⟩)⟩)

/-! ### The twisted inertia of the extension over that of the shapes -/

section Inertia

variable (F) {W : Type w'} [CommMonoid W] {Y : Type u'} [Groupoid.{v'} Y]
  (X : GroupoidOver I W Y) (y : Aut K)

/-- **The functor `π : Λ_{K,y}(Ext_F(X)) ⥤ Λ_{K,y}(Sh)`**, `((b, x), ψ, (β, ξ)) ↦ (b, ψ, β)` and
`(α, ζ) ↦ α`. -/
@[simps] def inertiaToShapes :
    (Extension.over F X).TwistedInertia y ⥤ F.shapesOver.TwistedInertia y where
  obj a := ⟨a.obj.shape, a.frame, a.aut.shape, a.comm⟩
  map f := ⟨f.hom.shape, f.frame_comp, congrArg Extension.Hom.shape f.aut_comp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **`π` lifts every morphism to every object over its source**: a morphism
`α : (b, ψ, β) ⟶ (b', ψ', β')` lifts at `((b, x), ψ, (β, ξ))` to the morphism `(α, (id_{x_u})_u)`
to `((b', x'), ψ', (β', ξ'))`, with `(b', x')` the transport of `(b, x)` along `α`
(`Extension.transport`) and `(β', ξ')` the conjugate of `(β, ξ)` by `(α, id)`. -/
instance liftsMorphisms_inertiaToShapes : LiftsMorphisms (inertiaToShapes F X y) where
  exists_lift a {c} γ := by
    let τ := Extension.transportHom a.obj γ.hom
    let a' : (Extension.over F X).TwistedInertia y :=
      ⟨a.obj.transport γ.hom, a.frame ≫ (Extension.over F X).proj.map τ,
        Groupoid.inv τ ≫ a.aut ≫ τ, by simp [Groupoid.inv_eq_inv, reassoc_of% a.comm]⟩
    let α : a ⟶ a' := GroupoidOver.TwistedInertia.Hom.mk τ rfl (by simp [a'])
    have hb : (inertiaToShapes F X y).obj a' = c :=
      GroupoidOver.TwistedInertia.mk_eq_mk γ.frame_comp (by
        change Groupoid.inv γ.hom ≫ a.aut.shape ≫ γ.hom = c.aut
        rw [Groupoid.inv_eq_inv, IsIso.inv_comp_eq]
        exact γ.aut_comp) _ _
    refine ⟨a', α, IsHomLift.of_fac _ γ α rfl hb (GroupoidOver.TwistedInertia.hom_ext ?_)⟩
    simp only [GroupoidOver.TwistedInertia.comp_hom, GroupoidOver.TwistedInertia.eqToHom_hom]
    change γ.hom = 𝟙 _ ≫ γ.hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

end Inertia

end GroupoidPolynomial

end Contraction
