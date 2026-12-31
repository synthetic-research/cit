import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian
import Mathlib.CategoryTheory.Monad.Adjunction
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.OneOutputCartesian
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.PackingAdjunction

/-!
# An exponential after splitting: the comonad `! := JN`, its monoidal structure and comonoids

Paper III (Logic) at main e351704d: the formulas of Theorem 7.11 (2) (LOG-097), from the
adjunction `J ⊣ N` of Theorem 7.11 (1) (`PackingAdjunction.lean`). `J : Kar(Kc) → Kar(Prog)` is
strict monoidal (`KaroubiCartesian.karoubiInclusionCoreMonoidal`), so Kelly's doctrinal
adjunction, Mathlib's `Adjunction.rightAdjointLaxMonoidal`, makes `N` lax monoidal and `J ⊣ N`
a monoidal adjunction; `J` is also braided (`KaroubiCartesian.karoubiInclusionBraided`), which
makes the comonoids below commutative.
`{b}` is the interface with the one symbol `b` and the sign `+`, `nil` is the symbol of the empty
list, and `Sym` is infinite, as Paper III assumes (Definition 2.7, LOG-007). Composition is in
diagrammatic order: `f ≫ g` is `g ∘ f`, so `φ ∘ dec(R)` is `decProg nil b R (e R) ≫ φ`. That `!`
is a linear exponential comonad in the sense of Hyland and Schalk (Definition 2) is not stated
here.

* **The unit.** Along every placement, `id_I` and the morphism `0 : I → R` read as the empty
  series (`CfgPacking.toSym_id_unit`, `CfgPacking.toSym_zeroPoint_at`), so `pk_I(id_I) = 0`
  (`CfgPacking.packProg_id_unit`).
* **The monoidal adjunction.** `N` is lax monoidal (`CfgPacking.rightAdjointLaxMonoidal`), with
  the unit `pk_I(id_I) = 0` and the multiplication `pk_{R ⊗ S}(der_{(R, φ)} ⊗ der_{(S, ψ)})`,
  Mathlib's `homEquiv (δ ≫ (ε ⊗ ε))` read through the bijection `f ↦ pk_S(f)` of the adjunction
  (`CfgPacking.rightAdjoint_ε_f`, `CfgPacking.rightAdjoint_μ_f`), and `J ⊣ N` is monoidal
  (`CfgPacking.adjunction_isMonoidal`). The structure morphisms of `J` are identities
  (`CfgPacking.ε_karoubiInclusion_comp_f`, `CfgPacking.μ_karoubiInclusion_comp_f`,
  `CfgPacking.δ_karoubiInclusion_comp_f`), and `J` commutes with the braiding
  (`CfgPacking.δ_karoubiInclusion_braiding`).
* **Theorem 7.11 (2), the comonad.** `! := JN` (`CfgPacking.comonad`), with the counit
  `der_{(R, φ)} = φ ∘ dec(R)` (`CfgPacking.comonad_counit_app_f`) and the comultiplication
  `dig_{(R, φ)} = pk_{{b}}(φ̂)` (`CfgPacking.comonad_comul_app_f`).
* **Theorem 7.11 (2), the monoidal structure.** `!` is lax monoidal
  (`CfgPacking.comonadLaxMonoidal`), with `m_I = 0` (`CfgPacking.comonad_mI_f`) and
  `m_{(R, φ), (S, ψ)} = pk_{R ⊗ S}(φ ∘ dec(R) ⊗ ψ ∘ dec(S))` (`CfgPacking.comonad_m_f`), where the
  tensor product of morphisms is their sum, `dec(S)` read on the relabelled copy of `b` in
  `{b} ⊗ {b}` (`InterfaceProg.toSym_tensorHom`, Theorem 2.8). For a point `u : I → (R, φ)`,
  `!u ∘ m_I = pk_R(u)` (`CfgPacking.comonad_mI_comp_map_f`).
* **Theorem 7.11 (2), the comonoids.** `!(R, φ)` carries the image under `J` of the cartesian
  comonoid of `N(R, φ)` in `Kar(Kc)` (`CfgPacking.comonObj`), with `weak_{(R, φ)} = 0`
  (`CfgPacking.comonObj_counit_f`) and `dup_{(R, φ)} = φ̂' + φ̂''`, the pairing of `φ̂` with itself
  (`CfgPacking.comonObj_comul_f`, Lemma 7.7 (1)), and this comonoid is commutative
  (`CfgPacking.isCommComonObj`).

Package declarations used: `KaroubiCartesian.karoubiInclusion` (from
`Algebra/KaroubiCartesian.lean`); `KaroubiMonoidal.tensorHom_f'` (from
`Algebra/KaroubiMonoidal.lean`); `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`);
`InterfaceCfg.positive`, `InterfaceProg.of` (from `Lists/AtOne/Cfg/Interfaces.lean`);
`InterfaceProg.oneOutputHoms`, `OneOutputProg` (from `Lists/AtOne/Cfg/OneOutput.lean`);
`InterfaceProg.pair` (from `Lists/AtOne/Cfg/OneOutputCartesian.lean`); `CfgPacking.adjunction`,
`CfgPacking.adjunction_counit_app_f`, `CfgPacking.adjunction_homEquiv_f`,
`CfgPacking.adjunction_unit_app_f`, `CfgPacking.hatIdem`, `CfgPacking.rightAdjoint` (from
`Lists/AtOne/Cfg/PackingAdjunction.lean`); `CfgPacking.decProg`, `CfgPacking.exists_perm_comp_eq`,
`CfgPacking.packPlaceB`, `CfgPacking.packPlaceS`, `CfgPacking.packPlaceS_ne_packPlaceB`,
`CfgPacking.packProg`, `CfgPacking.toSym_packProg` (from
`Lists/AtOne/Cfg/PackingInterfaceMorphisms.lean`); `CfgPacking.packSeries` (from
`Lists/AtOne/Cfg/PackingSizeLists.lean`); `Series.map`, `Series.map_zero` (from
`Lists/AtOne/Identity.lean`); `InterfaceProg.toSym_zeroPoint`, `InterfaceProg.zeroPoint`,
`InterfaceProg.zeroTest` (from `Lists/AtOne/Prog/InterfaceScalars.lean`); `Interface`,
`Interface.disjoint_empty_left`, `Interface.empty`, `Interface.place`, `Interface.symbols`,
`InterfaceProg`, `InterfaceProg.empty`, `InterfaceProg.toSym`, `InterfaceProg.toSym_id` (from
`Lists/AtOne/Prog/Interfaces.lean`); `InterfaceProg.hom_ext_at`, `InterfaceProg.toSym_trans` (from
`Lists/AtOne/Prog/Placements.lean`); `Series` (from `Lists/AtOne/Series.lean`).

No core declarations are used.
-/

universe u

namespace Contraction.AtOne

open CategoryTheory Idempotents MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Contraction.Logic (sumElimEmbedding)

namespace CfgPacking

section Unit

variable {Sym : Type u}

/-- Along every placement, not only the one that defines it, the morphism `0 : I → R` reads as
the empty series. -/
theorem toSym_zeroPoint_at (R : InterfaceProg Sym)
    (i : (InterfaceProg.empty : InterfaceProg Sym).symbols ⊕ R.symbols ↪ Sym) :
    InterfaceProg.toSym i (InterfaceProg.zeroPoint R) = 0 := by
  obtain ⟨π, hπ⟩ := exists_perm_comp_eq
    (Interface.place InterfaceProg.empty R (Interface.disjoint_empty_left R)) i
  have hi : i = (Interface.place InterfaceProg.empty R (Interface.disjoint_empty_left R)).trans
      π.toEmbedding :=
    DFunLike.ext _ _ fun x => (hπ x).symm
  rw [hi, InterfaceProg.toSym_trans, InterfaceProg.toSym_zeroPoint, Series.map_zero]

variable [Infinite Sym]

/-- Read along any placement, the identity of the unit `I`, which has no symbol, is the empty
series. -/
theorem toSym_id_unit
    (i : (𝟙_ (InterfaceProg Sym)).symbols ⊕ (𝟙_ (InterfaceProg Sym)).symbols ↪ Sym) :
    InterfaceProg.toSym i (𝟙 (𝟙_ (InterfaceProg Sym))) = 0 := by
  have hE : IsEmpty (𝟙_ (InterfaceProg Sym)).symbols :=
    inferInstanceAs (IsEmpty (Interface.empty : Interface Sym).symbols)
  have hi : i = sumElimEmbedding (Function.Embedding.subtype _) (Function.Embedding.subtype _)
      (fun a => isEmptyElim a) :=
    DFunLike.ext _ _ fun x => x.elim isEmptyElim isEmptyElim
  rw [hi, InterfaceProg.toSym_id]
  exact Finset.sum_eq_zero fun a _ => isEmptyElim a

variable (nil : Sym) (b : Sym) {κ : Type u} [Fintype κ] [DecidableEq κ]

/-- **The packing of the identity of `I` is the empty series** (Paper III at main e351704d,
Theorem 7.11 (2), the formula `m_I = 0`): `pk_I(id_I) = 0 : I → {b}`, for the enumeration of the
symbols of `I`, of which there are none. -/
theorem packProg_id_unit (e' : κ ≃ (𝟙_ (InterfaceProg Sym)).symbols) :
    packProg nil b e' (𝟙 (𝟙_ (InterfaceProg Sym))) =
      InterfaceProg.zeroPoint (InterfaceProg.of (InterfaceCfg.positive b)) := by
  apply InterfaceProg.hom_ext_at (sumElimEmbedding (packPlaceS (𝟙_ (InterfaceProg Sym))
    (𝟙_ (InterfaceProg Sym)) b) (packPlaceB (𝟙_ (InterfaceProg Sym)) (𝟙_ (InterfaceProg Sym)) b)
    (packPlaceS_ne_packPlaceB _ _ b))
  rw [toSym_packProg, toSym_id_unit, toSym_zeroPoint_at]
  funext D
  simp [packSeries]

end Unit

section Comonad

variable {Sym : Type u} (nil : Sym) [Infinite Sym] (b : Sym) {ι : InterfaceProg Sym → Type u}
  [∀ R, Fintype (ι R)] [∀ R, DecidableEq (ι R)] (e : ∀ R : InterfaceProg Sym, ι R ≃ R.symbols)

/-- Composing with the unit of the monoidal structure of `J`, an identity, changes nothing. -/
theorem ε_karoubiInclusion_comp_f {Y : Karoubi (InterfaceProg Sym)}
    (g : (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).obj
      (𝟙_ _) ⟶ Y) :
    (ε (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))) ≫ g).f =
      g.f := by
  rw [Karoubi.comp_f]
  exact Category.id_comp g.f

/-- Composing with the multiplication of the monoidal structure of `J`, an identity, changes
nothing. -/
theorem μ_karoubiInclusion_comp_f (X Y : Karoubi (OneOutputProg Sym))
    {Z : Karoubi (InterfaceProg Sym)}
    (g : (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).obj
      (X ⊗ Y) ⟶ Z) :
    (μ (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))) X Y ≫
      g).f = g.f := by
  rw [Karoubi.comp_f]
  exact Karoubi.p_comp g

/-- Composing with the comultiplication of the monoidal structure of `J`, an identity, changes
nothing. -/
theorem δ_karoubiInclusion_comp_f (X Y : Karoubi (OneOutputProg Sym))
    {Z : Karoubi (InterfaceProg Sym)}
    (g : (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).obj X ⊗
      (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).obj Y ⟶ Z) :
    (δ (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))) X Y ≫
      g).f = g.f := by
  rw [Karoubi.comp_f]
  exact Karoubi.p_comp g

/-- **`N` is lax monoidal** (Paper III at main e351704d, the proof of Theorem 7.11 (2), LOG-097):
the structure that Kelly's doctrinal adjunction gives the right adjoint of the strong monoidal
functor `J`, Mathlib's `Adjunction.rightAdjointLaxMonoidal`. -/
noncomputable instance rightAdjointLaxMonoidal : (rightAdjoint nil b e).LaxMonoidal :=
  (adjunction nil b e).rightAdjointLaxMonoidal

/-- **`J ⊣ N` is a monoidal adjunction**: its unit and counit are compatible with the strong
monoidal structure of `J` and the lax monoidal structure of `N`. -/
instance adjunction_isMonoidal : (adjunction nil b e).IsMonoidal :=
  inferInstanceAs (letI := (adjunction nil b e).rightAdjointLaxMonoidal;
    (adjunction nil b e).IsMonoidal)

/-- The unit of the lax monoidal structure of `N` is the empty series `0 : I → {b}`. -/
theorem rightAdjoint_ε_f :
    (ε (rightAdjoint nil b e)).f.hom =
      InterfaceProg.zeroPoint (InterfaceProg.of (InterfaceCfg.positive b)) := by
  rw [show ε (rightAdjoint nil b e) = (adjunction nil b e).homEquiv _ _
      (η (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym)))) from rfl,
    adjunction_homEquiv_f]
  exact packProg_id_unit nil b _

/-- The multiplication of the lax monoidal structure of `N` on `(R, φ)` and `(S, ψ)` is
`pk_{R ⊗ S}(φ ∘ dec(R) ⊗ ψ ∘ dec(S))`. -/
theorem rightAdjoint_μ_f (X Y : Karoubi (InterfaceProg Sym)) :
    (μ (rightAdjoint nil b e) X Y).f.hom =
      packProg nil b (e (X.X ⊗ Y.X))
        ((decProg nil b X.X (e X.X) ≫ X.p) ⊗ₘ (decProg nil b Y.X (e Y.X) ≫ Y.p)) := by
  rw [show μ (rightAdjoint nil b e) X Y = (adjunction nil b e).homEquiv _ _
      (δ (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))) _ _ ≫
        ((adjunction nil b e).counit.app X ⊗ₘ (adjunction nil b e).counit.app Y)) from rfl,
    adjunction_homEquiv_f, Karoubi.comp_f]
  refine congrArg (packProg nil b (e (X.X ⊗ Y.X))) ((δ_karoubiInclusion_comp_f _ _ _).trans ?_)
  rw [KaroubiMonoidal.tensorHom_f', adjunction_counit_app_f, adjunction_counit_app_f]
  rfl

/-- **The comonad `! := JN`** (Paper III at main e351704d, Theorem 7.11 (2), LOG-097): the comonad
of the adjunction `J ⊣ N` on `Kar(Prog)`, with the counit `der` and the comultiplication
`dig = J η N`. -/
noncomputable def comonad : Comonad (Karoubi (InterfaceProg Sym)) :=
  (adjunction nil b e).toComonad

/-- **The counit of `!` is `der`**: `der_{(R, φ)} = φ ∘ dec(R)`. -/
theorem comonad_counit_app_f (Y : Karoubi (InterfaceProg Sym)) :
    ((comonad nil b e).ε.app Y).f = decProg nil b Y.X (e Y.X) ≫ Y.p :=
  adjunction_counit_app_f nil b e Y

/-- **The comultiplication of `!` is `dig`** (Paper III at main e351704d, Theorem 7.11 (2)):
`dig_{(R, φ)} = pk_{{b}}(φ̂)`. -/
theorem comonad_comul_app_f (Y : Karoubi (InterfaceProg Sym)) :
    ((comonad nil b e).δ.app Y).f =
      packProg nil b (e (InterfaceProg.of (InterfaceCfg.positive b))) (hatIdem nil b e Y) :=
  adjunction_unit_app_f nil b e ((rightAdjoint nil b e).obj Y)

/-- The lax monoidal structure of `! = JN`: that of `N`, followed by the identities of `J`. -/
noncomputable instance comonadLaxMonoidal : (comonad nil b e).toFunctor.LaxMonoidal :=
  inferInstanceAs ((rightAdjoint nil b e ⋙
    KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).LaxMonoidal)

/-- **`m_I = 0`** (Paper III at main e351704d, Theorem 7.11 (2)): the unit of the lax monoidal
structure of `!` is the empty series `0 : I → {b}`. -/
theorem comonad_mI_f :
    (ε (comonad nil b e).toFunctor).f =
      InterfaceProg.zeroPoint (InterfaceProg.of (InterfaceCfg.positive b)) :=
  (ε_karoubiInclusion_comp_f _).trans (rightAdjoint_ε_f nil b e)

/-- **`m = pk_{R ⊗ S}(φ ∘ dec(R) + ψ ∘ dec(S))`** (Paper III at main e351704d, Theorem 7.11 (2)):
the multiplication of the lax monoidal structure of `!` on `(R, φ)` and `(S, ψ)` packs the tensor
product of `φ ∘ dec(R)` and `ψ ∘ dec(S)`, which, read along placements, is their sum on copies of
`b` (`InterfaceProg.toSym_tensorHom`). -/
theorem comonad_m_f (X Y : Karoubi (InterfaceProg Sym)) :
    (μ (comonad nil b e).toFunctor X Y).f =
      packProg nil b (e (X.X ⊗ Y.X))
        ((decProg nil b X.X (e X.X) ≫ X.p) ⊗ₘ (decProg nil b Y.X (e Y.X) ≫ Y.p)) :=
  (μ_karoubiInclusion_comp_f _ _ _).trans (rightAdjoint_μ_f nil b e X Y)

/-- **The points of `!`** (Paper III at main e351704d, Theorem 7.11 (2)): for a point
`u : I → (R, φ)`, `!u ∘ m_I = pk_R(u)`. -/
theorem comonad_mI_comp_map_f {Y : Karoubi (InterfaceProg Sym)}
    (u : 𝟙_ (Karoubi (InterfaceProg Sym)) ⟶ Y) :
    (ε (comonad nil b e).toFunctor ≫ (comonad nil b e).map u).f = packProg nil b (e Y.X) u.f := by
  show ((ε (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))) ≫
    (KaroubiCartesian.karoubiInclusion _).map (ε (rightAdjoint nil b e))) ≫
      (KaroubiCartesian.karoubiInclusion _).map ((rightAdjoint nil b e).map u)).f = _
  rw [Category.assoc, ε_karoubiInclusion_comp_f, ← Functor.map_comp,
    show ε (rightAdjoint nil b e) = (adjunction nil b e).homEquiv _ _
      (η (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym)))) from rfl,
    ← Adjunction.homEquiv_naturality_right]
  show ((adjunction nil b e).homEquiv _ _ _).f.hom = _
  rw [adjunction_homEquiv_f, Karoubi.comp_f]
  exact congrArg (packProg nil b (e Y.X)) (Karoubi.p_comp u)

/-- **`!(R, φ)` carries a comonoid** (Paper III at main e351704d, Theorem 7.11 (2)): the image
under `J`, which is strong monoidal, of the cartesian comonoid of `N(R, φ)` in `Kar(Kc)`, with
`weak = J(ω)` and `dup = J(Δ)`. -/
noncomputable instance comonObj (Y : Karoubi (InterfaceProg Sym)) :
    ComonObj ((comonad nil b e).obj Y) :=
  letI := CartesianCopyDiscard.instComonObjOfCartesian ((rightAdjoint nil b e).obj Y)
  Functor.obj.instComonObj ((rightAdjoint nil b e).obj Y)
    (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym)))

/-- **`weak = 0`** (Paper III at main e351704d, Theorem 7.11 (2)): the counit of the comonoid of
`!(R, φ)` is the empty series `0 : {b} → I`. -/
theorem comonObj_counit_f (Y : Karoubi (InterfaceProg Sym)) :
    (ComonObj.counit (X := (comonad nil b e).obj Y)).f =
      InterfaceProg.zeroTest (InterfaceProg.of (InterfaceCfg.positive b)) := by
  show ((KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).map
    (CartesianMonoidalCategory.toUnit ((rightAdjoint nil b e).obj Y)) ≫
      η (KaroubiCartesian.karoubiInclusion _)).f = _
  rw [Karoubi.comp_f]
  exact Category.comp_id _

/-- **`dup = φ̂' + φ̂''`** (Paper III at main e351704d, Theorem 7.11 (2)): the comultiplication of
the comonoid of `!(R, φ)` is the pairing of `φ̂` with itself, the sum of `φ̂` and of `φ̂` with its
target relabelled (`InterfaceProg.pair`, Lemma 7.7 (1)). -/
theorem comonObj_comul_f (Y : Karoubi (InterfaceProg Sym)) :
    (ComonObj.comul (X := (comonad nil b e).obj Y)).f =
      InterfaceProg.pair (hatIdem nil b e Y) (hatIdem nil b e Y) := by
  show ((KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).map
    (CartesianMonoidalCategory.lift (𝟙 ((rightAdjoint nil b e).obj Y)) (𝟙 _)) ≫
      δ (KaroubiCartesian.karoubiInclusion _) _ _).f = _
  rw [Karoubi.comp_f]
  exact congrArg InducedWideCategory.Hom.hom
    (Karoubi.comp_p (CartesianMonoidalCategory.lift (𝟙 ((rightAdjoint nil b e).obj Y)) (𝟙 _)))

/-- `J` commutes with the braiding: `β ∘ δ = δ ∘ J(β)`. -/
theorem δ_karoubiInclusion_braiding (X Y : Karoubi (OneOutputProg Sym)) :
    δ (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))) X Y ≫
        (β_ _ _).hom =
      (KaroubiCartesian.karoubiInclusion _).map (β_ X Y).hom ≫
        δ (KaroubiCartesian.karoubiInclusion _) Y X := by
  rw [Functor.map_braiding, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
    Category.comp_id]

/-- **The comonoid of `!(R, φ)` is commutative** (Paper III at main e351704d, Theorem 7.11 (2)):
`J` preserves the braiding, and the cartesian comonoid of `N(R, φ)` is commutative. -/
instance isCommComonObj (Y : Karoubi (InterfaceProg Sym)) :
    IsCommComonObj ((comonad nil b e).obj Y) where
  comul_comm := by
    let := CartesianCopyDiscard.instComonObjOfCartesian ((rightAdjoint nil b e).obj Y)
    show ((KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).map
      ComonObj.comul ≫ δ (KaroubiCartesian.karoubiInclusion _) _ _) ≫ (β_ _ _).hom =
        (KaroubiCartesian.karoubiInclusion _).map ComonObj.comul ≫
          δ (KaroubiCartesian.karoubiInclusion _) _ _
    rw [Category.assoc, δ_karoubiInclusion_braiding, ← Category.assoc, ← Functor.map_comp,
      IsCommComonObj.comul_comm]

end Comonad

end CfgPacking

end Contraction.AtOne
