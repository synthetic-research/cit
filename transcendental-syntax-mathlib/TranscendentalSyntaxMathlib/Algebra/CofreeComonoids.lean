import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.CommComon_
import Mathlib.CategoryTheory.Retract

/-!
# Cofree commutative comonoids

Paper III (Logic) at main 53df42cb, Section 8.2, for every braided monoidal category `C`, in
particular every symmetric one, with Mathlib's comonoids (`ComonObj`, `IsComonHom`) and
commutative comonoids (`IsCommComonObj`). The paper states these facts in `Kar(Cfg)` or "in a
symmetric monoidal category"; their proofs use only the universal property, and so does this
module, which has no model.

* **Iterated comultiplications** (`Comonoids.comulPow`): "For a commutative comonoid
  `(Φ, ω, δ)` let `δ^{(0)} := ω` and `δ^{(n + 1)} := (δ^{(n)} ⊗ id_Φ) ∘ δ`" (before
  Theorem 8.7), into the tensor powers `Φ^{⊗n}`, nested to the left from `Φ^{⊗0} = I`
  (`Comonoids.tensorPow`, `Comonoids.tensorPowMap`). A morphism of comonoids `g` satisfies
  `δ^{(n)} ∘ g = g^{⊗n} ∘ δ^{(n)}` (`Comonoids.comp_comulPow`), as the proof of Theorem 8.7 (1)
  uses, and the counit of a comonoid is a morphism of comonoids into `(I, id_I, λ⁻¹)`
  (`Comonoids.isComonHom_counit`, (F2) of the proof of Corollary 8.8).
* **Cofree commutative comonoids** (`CofreeCommComon`), as Section 7.5 defines them: a
  commutative comonoid `(!Y, w, Δ)` with `d : !Y → Y` such that for every commutative comonoid
  `(Φ, ω, δ)` and every `f : Φ → Y`, the only morphism of comonoids `g : Φ → !Y` with
  `d ∘ g = f` is `f^♯` (`CofreeCommComon.lift`, `CofreeCommComon.eq_lift`). So two morphisms of
  comonoids into `!Y` that agree after `d` are equal (`CofreeCommComon.hom_ext`, "(UP)" in the
  proof of Corollary 8.8).
* **Facts on cofree extensions** (Appendix, "Facts on cofree extensions"): (C1), `f^♯` is a
  morphism of comonoids, `w ∘ f^♯ = ω`, `Δ ∘ f^♯ = (f^♯ ⊗ f^♯) ∘ δ` and `d ∘ f^♯ = f`
  (`CofreeCommComon.lift_counit`, `CofreeCommComon.lift_comul`, `CofreeCommComon.lift_der`);
  (C6), `d^♯ = id`, and `(d ∘ h)^♯ = h` for a morphism of comonoids `h` into `!Y`
  (`CofreeCommComon.lift_der_self`, `CofreeCommComon.lift_comp_der`); and `f^♯ ∘ η = (f ∘ η)^♯`
  for a morphism of comonoids `η` (`CofreeCommComon.comp_lift`), the argument of (C2).
* **Retracts**, the first sentence of Theorem 8.7 (3): "In a symmetric monoidal category in
  which idempotents split, a retract of an object with a cofree commutative comonoid has one"
  (`CofreeCommComon.nonempty_of_retract`), by Step 8 of its proof. For a retract `X` of `Y`
  (Mathlib's `Retract`, whose `i` and `r` are the paper's `s` and `r`), `q := (s ∘ r ∘ d)^♯` is
  idempotent (`CofreeCommComon.lift_idem`). A splitting `q = i ∘ p` with `p ∘ i = id` carries
  the comonoid `ω_X := ω_D ∘ i`, `δ_X := (p ⊗ p) ∘ δ_D ∘ i` (`Comonoids.splitComonObj`), for
  which `i` and `p` are morphisms of comonoids, commutative when `D` is; with
  `d_X := r ∘ d ∘ i` and `h^♯ := p ∘ (s ∘ h)^♯`, it is cofree on `X`
  (`CofreeCommComon.ofRetract`).

No package declaration is used.
-/

namespace Contraction

open CategoryTheory MonoidalCategory ComonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Comonoids

/-- The tensor power `X^{⊗n}`, nested to the left: `X^{⊗0} := I` and
`X^{⊗(n + 1)} := X^{⊗n} ⊗ X`. -/
def tensorPow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => tensorPow X n ⊗ X

/-- The tensor power `f^{⊗n} : X^{⊗n} → Y^{⊗n}` of a morphism `f : X → Y`. -/
def tensorPowMap {X Y : C} (f : X ⟶ Y) : (n : ℕ) → (tensorPow X n ⟶ tensorPow Y n)
  | 0 => 𝟙 (𝟙_ C)
  | n + 1 => tensorPowMap f n ⊗ₘ f

/-- `f^{⊗0} = id_I`. -/
@[simp]
theorem tensorPowMap_zero {X Y : C} (f : X ⟶ Y) : tensorPowMap f 0 = 𝟙 (𝟙_ C) :=
  rfl

/-- `f^{⊗(n + 1)} = f^{⊗n} ⊗ f`. -/
theorem tensorPowMap_succ {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    tensorPowMap f (n + 1) = tensorPowMap f n ⊗ₘ f :=
  rfl

/-- `id^{⊗n} = id`. -/
@[simp]
theorem tensorPowMap_id (X : C) (n : ℕ) : tensorPowMap (𝟙 X) n = 𝟙 (tensorPow X n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tensorPowMap (𝟙 X) n ⊗ₘ 𝟙 X = 𝟙 (tensorPow X n ⊗ X)
    rw [ih, id_tensorHom_id]

/-- `(g ∘ f)^{⊗n} = g^{⊗n} ∘ f^{⊗n}`. -/
theorem tensorPowMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    tensorPowMap (f ≫ g) n = tensorPowMap f n ≫ tensorPowMap g n := by
  induction n with
  | zero =>
    change 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)
    simp
  | succ n ih =>
    change tensorPowMap (f ≫ g) n ⊗ₘ (f ≫ g) =
      (tensorPowMap f n ⊗ₘ f) ≫ (tensorPowMap g n ⊗ₘ g)
    rw [ih, tensorHom_comp_tensorHom]

/-- The iterated comultiplication `δ^{(n)} : X → X^{⊗n}` of a comonoid `(X, ω, δ)` (Paper III,
before Theorem 8.7): `δ^{(0)} := ω` and `δ^{(n + 1)} := (δ^{(n)} ⊗ id_X) ∘ δ`. -/
def comulPow (X : C) [ComonObj X] : (n : ℕ) → (X ⟶ tensorPow X n)
  | 0 => ε[X]
  | n + 1 => Δ[X] ≫ comulPow X n ▷ X

/-- `δ^{(0)} = ω`. -/
@[simp]
theorem comulPow_zero (X : C) [ComonObj X] : comulPow X 0 = ε[X] :=
  rfl

/-- `δ^{(n + 1)} = (δ^{(n)} ⊗ id_X) ∘ δ`. -/
theorem comulPow_succ (X : C) [ComonObj X] (n : ℕ) :
    comulPow X (n + 1) = Δ[X] ≫ comulPow X n ▷ X :=
  rfl

/-- `δ^{(1)} = λ⁻¹ : X → I ⊗ X`, by the counit law. -/
theorem comulPow_one (X : C) [ComonObj X] : comulPow X 1 = (λ_ X).inv := by
  change Δ[X] ≫ ε[X] ▷ X = (λ_ X).inv
  exact ComonObj.counit_comul X

/-- **Morphisms of comonoids commute with the iterated comultiplications**:
`δ^{(n)} ∘ g = g^{⊗n} ∘ δ^{(n)}` (the proof of Theorem 8.7 (1)). -/
theorem comp_comulPow {X Y : C} [ComonObj X] [ComonObj Y] (g : X ⟶ Y) [IsComonHom g] (n : ℕ) :
    g ≫ comulPow Y n = comulPow X n ≫ tensorPowMap g n := by
  induction n with
  | zero =>
    change g ≫ ε[Y] = ε[X] ≫ 𝟙 (𝟙_ C)
    simp
  | succ n ih =>
    change g ≫ Δ[Y] ≫ comulPow Y n ▷ Y =
      (Δ[X] ≫ comulPow X n ▷ X) ≫ (tensorPowMap g n ⊗ₘ g)
    have e : (g ⊗ₘ g) ≫ comulPow Y n ▷ Y = comulPow X n ▷ X ≫ (tensorPowMap g n ⊗ₘ g) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        ih, Category.comp_id, Category.id_comp]
    rw [IsComonHom.hom_comul_assoc, e, Category.assoc]

attribute [local instance] ComonObj.instTensorUnit in
/-- **The counit is a morphism of comonoids** into `(I, id_I, λ⁻¹)` ((F2) of the proof of
Corollary 8.8, for the counit): "for `w_C` this is the counit law". -/
theorem isComonHom_counit (X : C) [ComonObj X] : IsComonHom ε[X] := by
  constructor
  · exact Category.comp_id _
  · change ε[X] ≫ (λ_ (𝟙_ C)).inv = Δ[X] ≫ (ε[X] ⊗ₘ ε[X])
    rw [counit_comul_hom]

section Split

variable {M E : C} [ComonObj M] (i : E ⟶ M) (p : M ⟶ E) (hip : i ≫ p = 𝟙 E)
  [IsComonHom (p ≫ i)]

/-- **The comonoid split out by an idempotent morphism of comonoids** `q = i ∘ p`, with
`p ∘ i = id` (the proof of Theorem 8.7 (3), Step 8): the counit `ω ∘ i` and the
comultiplication `(p ⊗ p) ∘ δ ∘ i`. -/
@[instance_reducible]
def splitComonObj : ComonObj E where
  counit := i ≫ ε[M]
  comul := i ≫ Δ[M] ≫ (p ⊗ₘ p)
  counit_comul := by
    have hq : p ≫ i ≫ ε[M] = ε[M] := by rw [← Category.assoc, IsComonHom.hom_counit]
    rw [Category.assoc, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.comp_id, hq, counit_comul_hom, ← Category.assoc, hip, Category.id_comp]
  comul_counit := by
    have hq : p ≫ i ≫ ε[M] = ε[M] := by rw [← Category.assoc, IsComonHom.hom_counit]
    rw [Category.assoc, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, hq, comul_counit_hom, ← Category.assoc, hip, Category.id_comp]
  comul_assoc := by
    have hq : p ≫ i ≫ Δ[M] ≫ (p ⊗ₘ p) = Δ[M] ≫ (p ⊗ₘ p) := by
      rw [← Category.assoc, IsComonHom.hom_comul_assoc, tensorHom_comp_tensorHom,
        Category.assoc, hip, Category.comp_id]
    have h1 : (p ⊗ₘ p) ≫ E ◁ (i ≫ Δ[M] ≫ (p ⊗ₘ p)) = p ⊗ₘ (Δ[M] ≫ (p ⊗ₘ p)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hq]
    have h2 : (p ⊗ₘ p) ≫ (i ≫ Δ[M] ≫ (p ⊗ₘ p)) ▷ E = (Δ[M] ≫ (p ⊗ₘ p)) ⊗ₘ p := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hq]
    have h3 : Δ[M] ≫ (p ⊗ₘ (Δ[M] ≫ (p ⊗ₘ p))) =
        Δ[M] ≫ ((Δ[M] ≫ (p ⊗ₘ p)) ⊗ₘ p) ≫ (α_ E E E).hom := by
      have e1 : p ⊗ₘ (Δ[M] ≫ (p ⊗ₘ p)) = M ◁ Δ[M] ≫ (p ⊗ₘ (p ⊗ₘ p)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      have e2 : (Δ[M] ≫ (p ⊗ₘ p)) ⊗ₘ p = Δ[M] ▷ M ≫ ((p ⊗ₘ p) ⊗ₘ p) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      rw [e1, e2, Category.assoc, associator_naturality, ComonObj.comul_assoc_assoc]
    simp only [Category.assoc]
    rw [h1, reassoc_of% h2, h3]

/-- The inclusion `i` of the split comonoid is a morphism of comonoids (Step 8:
"`δ_D ∘ i = δ_D ∘ q ∘ i = (q ⊗ q) ∘ δ_D ∘ i = (i ⊗ i) ∘ δ_X`"). -/
theorem isComonHom_splitInclusion : letI := splitComonObj i p hip; IsComonHom i := by
  let _ : ComonObj E := splitComonObj i p hip
  constructor
  · rfl
  · change i ≫ Δ[M] = (i ≫ Δ[M] ≫ (p ⊗ₘ p)) ≫ (i ⊗ₘ i)
    rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom,
      ← IsComonHom.hom_comul (p ≫ i), Category.assoc, reassoc_of% hip]

/-- The projection `p` onto the split comonoid is a morphism of comonoids (Step 8:
"`δ_X ∘ p = (p ∘ q ⊗ p ∘ q) ∘ δ_D = (p ⊗ p) ∘ δ_D`"). -/
theorem isComonHom_splitProjection : letI := splitComonObj i p hip; IsComonHom p := by
  let _ : ComonObj E := splitComonObj i p hip
  constructor
  · change p ≫ i ≫ ε[M] = ε[M]
    rw [← Category.assoc, IsComonHom.hom_counit]
  · change p ≫ i ≫ Δ[M] ≫ (p ⊗ₘ p) = Δ[M] ≫ (p ⊗ₘ p)
    rw [← Category.assoc, IsComonHom.hom_comul_assoc, tensorHom_comp_tensorHom, Category.assoc,
      hip, Category.comp_id]

/-- The split comonoid is commutative when the comonoid it is split out of is (Step 8:
"cocommutativity passes from `D` to `D_X`"). -/
theorem splitIsCommComonObj [BraidedCategory C] [IsCommComonObj M] :
    letI := splitComonObj i p hip; IsCommComonObj E := by
  let _ : ComonObj E := splitComonObj i p hip
  constructor
  change (i ≫ Δ[M] ≫ (p ⊗ₘ p)) ≫ (β_ E E).hom = i ≫ Δ[M] ≫ (p ⊗ₘ p)
  rw [Category.assoc, Category.assoc, BraidedCategory.braiding_naturality,
    IsCommComonObj.comul_comm_assoc]

end Split

end Comonoids

variable [BraidedCategory C]

/-- **A cofree commutative comonoid** on an object `Y` (Paper III, Section 7.5, as Theorem 8.7 (1)
uses it): "A commutative comonoid `(Φ, ω, δ)` with a morphism `f : Φ → Ψ` is *cofree on `Ψ`*
when, for every commutative comonoid `(Φ', ω', δ')` and every morphism `h : Φ' → Ψ`, exactly one
morphism of comonoids `g : (Φ', ω', δ') → (Φ, ω, δ)` has `f ∘ g = h`"; here the comonoid is
`(!Y, w, Δ)` with `d : !Y → Y`, and `g` is given as `h^♯` (`lift`). -/
structure CofreeCommComon (Y : C) where
  /-- The object `!Y`. -/
  X : C
  /-- The comonoid structure of `!Y`: its counit `w` and its comultiplication `Δ`. -/
  [comonObj : ComonObj X]
  /-- The comonoid `!Y` is commutative. -/
  [isCommComonObj : IsCommComonObj X]
  /-- The morphism `d : !Y → Y`. -/
  der : X ⟶ Y
  /-- The cofree extension `f^♯ : Φ → !Y` of a morphism `f : Φ → Y` out of a commutative
  comonoid. -/
  lift {Φ : C} [ComonObj Φ] [IsCommComonObj Φ] (f : Φ ⟶ Y) : Φ ⟶ X
  /-- `f^♯` is a morphism of comonoids. -/
  isComonHom_lift {Φ : C} [ComonObj Φ] [IsCommComonObj Φ] (f : Φ ⟶ Y) : IsComonHom (lift f)
  /-- `d ∘ f^♯ = f`. -/
  lift_der {Φ : C} [ComonObj Φ] [IsCommComonObj Φ] (f : Φ ⟶ Y) : lift f ≫ der = f
  /-- `f^♯` is the only morphism of comonoids `g` with `d ∘ g = f`. -/
  eq_lift {Φ : C} [ComonObj Φ] [IsCommComonObj Φ] (f : Φ ⟶ Y) (g : Φ ⟶ X) [IsComonHom g]
    (hg : g ≫ der = f) : g = lift f

namespace CofreeCommComon

attribute [instance] comonObj isCommComonObj isComonHom_lift

attribute [reassoc (attr := simp)] lift_der

variable {X Y : C} (D : CofreeCommComon Y) {Φ Φ' : C} [ComonObj Φ] [IsCommComonObj Φ]
  [ComonObj Φ'] [IsCommComonObj Φ']

/-- **Uniqueness of cofree extensions** ("(UP)" in the proof of Corollary 8.8): two morphisms of
comonoids from a commutative comonoid into `!Y` are equal when they agree after `d`. -/
theorem hom_ext {g h : Φ ⟶ D.X} [IsComonHom g] [IsComonHom h] (w : g ≫ D.der = h ≫ D.der) :
    g = h :=
  (D.eq_lift _ g rfl).trans (D.eq_lift _ h w.symm).symm

/-- **(C1)**, the counit: `w ∘ f^♯ = ω`. -/
@[reassoc (attr := simp)]
theorem lift_counit (f : Φ ⟶ Y) : D.lift f ≫ ε[D.X] = ε[Φ] :=
  IsComonHom.hom_counit _

/-- **(C1)**, the comultiplication: `Δ ∘ f^♯ = (f^♯ ⊗ f^♯) ∘ δ`. -/
@[reassoc]
theorem lift_comul (f : Φ ⟶ Y) : D.lift f ≫ Δ[D.X] = Δ[Φ] ≫ (D.lift f ⊗ₘ D.lift f) :=
  IsComonHom.hom_comul _

/-- **(C6)**: the cofree extension of `d ∘ h` is `h`, for a morphism of comonoids `h` into
`!Y`. -/
theorem lift_comp_der (h : Φ ⟶ D.X) [IsComonHom h] : D.lift (h ≫ D.der) = h :=
  (D.eq_lift _ h rfl).symm

/-- **(C6)**: `d^♯ = id`. -/
@[simp]
theorem lift_der_self : D.lift D.der = 𝟙 D.X :=
  (D.eq_lift D.der (𝟙 D.X) (Category.id_comp _)).symm

/-- **Cofree extensions after morphisms of comonoids** (the argument of (C2)):
`f^♯ ∘ η = (f ∘ η)^♯` for a morphism of comonoids `η`. -/
theorem comp_lift (η : Φ' ⟶ Φ) [IsComonHom η] (f : Φ ⟶ Y) : η ≫ D.lift f = D.lift (η ≫ f) :=
  D.eq_lift _ _ (by rw [Category.assoc, lift_der])

/-- For a retract `X` of `Y` (`s := h.i`, `r := h.r`), `q := (s ∘ r ∘ d)^♯` is idempotent (the
proof of Theorem 8.7 (3), Step 8: "uniqueness gives `q ∘ q = q`"). -/
theorem lift_idem (h : Retract X Y) :
    D.lift (D.der ≫ h.r ≫ h.i) ≫ D.lift (D.der ≫ h.r ≫ h.i) = D.lift (D.der ≫ h.r ≫ h.i) :=
  D.hom_ext (by simp)

/-- **The cofree commutative comonoid on a retract** (the proof of Theorem 8.7 (3), Step 8): for
a retract `X` of `Y` (`s := h.i`, `r := h.r`) and a splitting `q = i ∘ p`, `p ∘ i = id_E`, of
`q := (s ∘ r ∘ d)^♯`, the comonoid split out by `q` (`Comonoids.splitComonObj`), with
`d_X := r ∘ d ∘ i` and `f^♯ := p ∘ (s ∘ f)^♯`. -/
def ofRetract (h : Retract X Y) {E : C} (i : E ⟶ D.X) (p : D.X ⟶ E) (hip : i ≫ p = 𝟙 E)
    (hpi : p ≫ i = D.lift (D.der ≫ h.r ≫ h.i)) : CofreeCommComon X :=
  haveI : IsComonHom (p ≫ i) := by rw [hpi]; infer_instance
  letI : ComonObj E := Comonoids.splitComonObj i p hip
  letI : IsCommComonObj E := Comonoids.splitIsCommComonObj i p hip
  haveI : IsComonHom i := Comonoids.isComonHom_splitInclusion i p hip
  haveI : IsComonHom p := Comonoids.isComonHom_splitProjection i p hip
  { X := E
    der := i ≫ D.der ≫ h.r
    lift := fun f => D.lift (f ≫ h.i) ≫ p
    isComonHom_lift := fun _ => inferInstance
    lift_der := fun f => by
      simp only [Category.assoc]
      rw [reassoc_of% hpi]
      simp
    eq_lift := fun f g _ hg => by
      have hd : i ≫ D.der = i ≫ D.der ≫ h.r ≫ h.i := by
        calc i ≫ D.der = (i ≫ p) ≫ i ≫ D.der := by rw [hip, Category.id_comp]
          _ = i ≫ (p ≫ i) ≫ D.der := by simp only [Category.assoc]
          _ = i ≫ D.der ≫ h.r ≫ h.i := by rw [hpi, D.lift_der]
      have h1 : g ≫ i = D.lift (f ≫ h.i) :=
        D.eq_lift _ _ (by rw [Category.assoc, hd, ← hg]; simp only [Category.assoc])
      calc g = g ≫ i ≫ p := by rw [hip, Category.comp_id]
        _ = D.lift (f ≫ h.i) ≫ p := by rw [← h1, Category.assoc] }

section OfRetract

variable (h : Retract X Y) {E : C} (i : E ⟶ D.X) (p : D.X ⟶ E) (hip : i ≫ p = 𝟙 E)
  (hpi : p ≫ i = D.lift (D.der ≫ h.r ≫ h.i))

/-- The object of the cofree commutative comonoid on a retract is the split object `E`. -/
@[simp]
theorem ofRetract_X : (D.ofRetract h i p hip hpi).X = E :=
  rfl

/-- Its morphism to `X` is `d_X = r ∘ d ∘ i`. -/
@[simp]
theorem ofRetract_der : (D.ofRetract h i p hip hpi).der = i ≫ D.der ≫ h.r :=
  rfl

/-- Its cofree extensions are `f^♯ = p ∘ (s ∘ f)^♯`. -/
theorem ofRetract_lift (f : Φ ⟶ X) : (D.ofRetract h i p hip hpi).lift f = D.lift (f ≫ h.i) ≫ p :=
  rfl

/-- Its counit is `ω_X = ω_D ∘ i`. -/
theorem ofRetract_counit : ε[(D.ofRetract h i p hip hpi).X] = i ≫ ε[D.X] :=
  rfl

/-- Its comultiplication is `δ_X = (p ⊗ p) ∘ δ_D ∘ i`. -/
theorem ofRetract_comul : Δ[(D.ofRetract h i p hip hpi).X] = i ≫ Δ[D.X] ≫ (p ⊗ₘ p) :=
  rfl

end OfRetract

include D in
/-- **Retracts** (Paper III, Theorem 8.7 (3), first sentence): "In a symmetric monoidal category
in which idempotents split, a retract of an object with a cofree commutative comonoid has one",
for every braided monoidal category in which idempotents split. -/
theorem nonempty_of_retract [IsIdempotentComplete C] (h : Retract X Y) :
    Nonempty (CofreeCommComon X) := by
  obtain ⟨E, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split D.X _ (D.lift_idem h)
  exact ⟨D.ofRetract h i p hip hpi⟩

end CofreeCommComon

end Contraction
