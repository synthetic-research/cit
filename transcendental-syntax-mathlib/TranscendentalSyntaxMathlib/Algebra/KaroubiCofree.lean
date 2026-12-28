import TranscendentalSyntaxMathlib.Algebra.CofreeComonoids
import TranscendentalSyntaxMathlib.Algebra.KaroubiMonoidal

/-!
# Cofree commutative comonoids on retracts in a Karoubi envelope

Paper III (Logic) at main 63647c06, the proof of Theorem 8.7 (LOG-132), Step 8, in the Karoubi
envelope of a braided monoidal category, where idempotents split canonically.

* **The canonical splitting** (`KaroubiCofree.splitObj`, `KaroubiCofree.splitIncl`,
  `KaroubiCofree.splitProj`): an idempotent `e` of an object `P` of `Karoubi C` splits through
  `(P.X, e)`, with the morphism `e` both ways (`KaroubiCofree.splitIncl_splitProj`,
  `KaroubiCofree.splitProj_splitIncl`).
* **Isomorphisms that commute with the idempotents** (`KaroubiCofree.isoOfComm`): an isomorphism
  `w : P.X ≅ Q.X` with `P.p ≫ w = w ≫ Q.p` gives the isomorphism `P ≅ Q` of `Karoubi C` through
  `P.p ≫ w` and `Q.p ≫ w⁻¹`.
* **The chosen cofree comonoid on a retract** (`CofreeCommComon.ofRetractKaroubi`): Step 8 with
  that splitting of `q := (s ∘ r ∘ d)^♯`, so `!X = (D.X.X, q)` and `d_X = r ∘ d ∘ q`
  (`CofreeCommComon.ofRetractKaroubi_X`, `CofreeCommComon.ofRetractKaroubi_der_f`).

Package declarations used: `CofreeCommComon`, `CofreeCommComon.X`, `CofreeCommComon.der`,
`CofreeCommComon.lift`, `CofreeCommComon.lift_idem`, `CofreeCommComon.ofRetract` (from
`Algebra/CofreeComonoids.lean`).

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open CategoryTheory MonoidalCategory Idempotents

universe v u

variable {C : Type u} [Category.{v} C]

namespace KaroubiCofree

variable {P : Karoubi C} (e : P ⟶ P) (he : e ≫ e = e)

/-- **The object split out of `P` by an idempotent `e`**: `(P.X, e)`. -/
abbrev splitObj : Karoubi C :=
  ⟨P.X, e.f, congrArg Karoubi.Hom.f he⟩

/-- The inclusion `(P.X, e) → P`, the morphism `e`. -/
@[simps]
def splitIncl : splitObj e he ⟶ P :=
  ⟨e.f, by
    show e.f ≫ e.f ≫ P.p = e.f
    rw [Karoubi.comp_p]
    exact congrArg Karoubi.Hom.f he⟩

/-- The projection `P → (P.X, e)`, the morphism `e`. -/
@[simps]
def splitProj : P ⟶ splitObj e he :=
  ⟨e.f, by
    show P.p ≫ e.f ≫ e.f = e.f
    rw [show e.f ≫ e.f = e.f from congrArg Karoubi.Hom.f he, Karoubi.p_comp]⟩

/-- The inclusion followed by the projection is the identity of `(P.X, e)`. -/
theorem splitIncl_splitProj : splitIncl e he ≫ splitProj e he = 𝟙 (splitObj e he) :=
  Karoubi.hom_ext _ _ (show e.f ≫ e.f = e.f from congrArg Karoubi.Hom.f he)

/-- The projection followed by the inclusion is `e`. -/
theorem splitProj_splitIncl : splitProj e he ≫ splitIncl e he = e :=
  Karoubi.hom_ext _ _ (show e.f ≫ e.f = e.f from congrArg Karoubi.Hom.f he)

/-- **An isomorphism that commutes with the idempotents is one of `Karoubi C`**: for
`w : P.X ≅ Q.X` with `P.p ≫ w = w ≫ Q.p`, the morphisms `P.p ≫ w` and `Q.p ≫ w⁻¹`. -/
def isoOfComm {P Q : Karoubi C} (w : P.X ≅ Q.X) (h : P.p ≫ w.hom = w.hom ≫ Q.p) : P ≅ Q :=
  have h' : Q.p ≫ w.inv = w.inv ≫ P.p := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h]
  { hom := ⟨P.p ≫ w.hom, by rw [Category.assoc, ← h, Karoubi.idem_assoc, Karoubi.idem_assoc]⟩
    inv := ⟨Q.p ≫ w.inv, by rw [Category.assoc, ← h', Karoubi.idem_assoc, Karoubi.idem_assoc]⟩
    hom_inv_id := Karoubi.hom_ext _ _ (show (P.p ≫ w.hom) ≫ Q.p ≫ w.inv = P.p by
      rw [← Category.assoc, Category.assoc P.p, ← h, ← Category.assoc, Karoubi.idem,
        Category.assoc, w.hom_inv_id, Category.comp_id])
    inv_hom_id := Karoubi.hom_ext _ _ (show (Q.p ≫ w.inv) ≫ P.p ≫ w.hom = Q.p by
      rw [← Category.assoc, Category.assoc Q.p, ← h', ← Category.assoc, Karoubi.idem,
        Category.assoc, w.inv_hom_id, Category.comp_id]) }

end KaroubiCofree

variable [MonoidalCategory C] [BraidedCategory C]

namespace CofreeCommComon

variable {X Y : Karoubi C} (D : CofreeCommComon Y) (h : Retract X Y)

/-- **The cofree commutative comonoid on a retract, in a Karoubi envelope** (Paper III,
Theorem 8.7 (3), Step 8 of the proof): `CofreeCommComon.ofRetract` with the canonical splitting
`(D.X.X, q)` of the idempotent `q := (s ∘ r ∘ d)^♯`. -/
def ofRetractKaroubi : CofreeCommComon X :=
  D.ofRetract h (KaroubiCofree.splitIncl _ (D.lift_idem h))
    (KaroubiCofree.splitProj _ (D.lift_idem h)) (KaroubiCofree.splitIncl_splitProj _ _)
    (KaroubiCofree.splitProj_splitIncl _ _)

/-- The object of the cofree comonoid on a retract: `(D.X.X, q)`. -/
theorem ofRetractKaroubi_X :
    (D.ofRetractKaroubi h).X = KaroubiCofree.splitObj _ (D.lift_idem h) :=
  rfl

/-- Its morphism `d_X = r ∘ d ∘ q`, from `(D.X.X, q)`. -/
theorem ofRetractKaroubi_der_f :
    (D.ofRetractKaroubi h).der.f = (D.lift (D.der ≫ h.r ≫ h.i)).f ≫ D.der.f ≫ h.r.f :=
  rfl

end CofreeCommComon

end Contraction
