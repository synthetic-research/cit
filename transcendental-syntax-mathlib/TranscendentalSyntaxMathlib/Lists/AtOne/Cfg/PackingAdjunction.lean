import TranscendentalSyntaxMathlib.Algebra.KaroubiCartesian
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.PackingInterfaceMorphisms

/-!
# An exponential after splitting: the right adjoint of `J : Kar(Kc) → Kar(Prog)`

Paper III (Logic) at main e351704d: Theorem 7.11 (1) (LOG-097). The inclusion
`J : Kar(Kc) → Kar(Prog)` of the Karoubi envelope of `Kc`, the morphisms of `Prog` with one output
(Definition 7.6, LOG-092), in the Karoubi envelope of `Prog` has a right adjoint `N`, built from
the packing and the decoder of Definition 7.9 (LOG-095) by Lemma 7.10 (LOG-096). Every interface
`R` comes with an enumeration of its symbols, `e R : ι R ≃ R.symbols`, which the packing `pk_R`
and the decoder `dec(R)` use, and everything below holds for every choice of the enumerations.
`{b}` is the interface with the one symbol `b` and the sign `+`, `nil` is the symbol of the empty
list, and `Sym` is infinite, as Paper III assumes (Definition 2.7, LOG-007). An object `(R, φ)` of
a Karoubi envelope is an object `R` with an idempotent `φ`, and a morphism `g : (R, φ) → (S, ψ)` is
a morphism `g : R → S` with `ψ ∘ g ∘ φ = g`; the identity of `(R, φ)` is `φ`. Composition is in
diagrammatic order: `f ≫ g` is `g ∘ f`, so `φ ∘ dec(R)` is `decProg nil b R (e R) ≫ φ`.

* **Idempotents.** For a morphism `h` of the envelope of a wide subcategory, `h ∘ p = h` and
  `p ∘ h = h` hold for its underlying morphism (`CfgPacking.p_hom_comp_f_hom`,
  `CfgPacking.f_hom_comp_p_hom`), and, for `g ≫ h = h`, the idempotent `p` absorbs a
  repeated last factor, `g ≫ (h ≫ d ≫ p) ≫ p = h ≫ d ≫ p` (`CfgPacking.comp_comp_p_comp_p`).
* **The idempotent `φ̂ := pk_R(φ ∘ dec(R))`** of an object `(R, φ)` of `Kar(Prog)`
  (`CfgPacking.hatIdem`) has one output and is idempotent, with `dec(R) ∘ φ̂ = φ ∘ dec(R)`
  (`CfgPacking.oneOutput_hatIdem`, `CfgPacking.hatIdem_idem`, `CfgPacking.hatIdem_comp_decProg`).
  The identities of the bijection below hold in `Prog` (`CfgPacking.comp_packProg_comp_hatIdem`,
  `CfgPacking.packProg_comp_decProg_comp`, `CfgPacking.packProg_comp_decProg_comp_of_comp`).
* **`N(R, φ) := ({b}, φ̂)`** (`CfgPacking.rightAdjointObj`), and the bijection between the
  morphisms `f : J(R, φ) → (S, ψ)` of `Kar(Prog)` and the morphisms `(R, φ) → N(S, ψ)` of
  `Kar(Kc)`, `f ↦ pk_S(f)`, with the inverse `h ↦ ψ ∘ dec(S) ∘ h` (`CfgPacking.homEquiv`); it is
  natural in `(R, φ)` by Lemma 7.10 (4) (`CfgPacking.homEquiv_naturality`).
* **Theorem 7.11 (1).** `N` is a functor (`CfgPacking.rightAdjoint`) and `J ⊣ N`
  (`CfgPacking.adjunction`), with `N(R, φ) = ({b}, φ̂)` (`CfgPacking.rightAdjoint_obj_X`,
  `CfgPacking.rightAdjoint_obj_p`), `N(g) = pk_S(g ∘ dec(R))` (`CfgPacking.rightAdjoint_map_f`),
  the counit `der_{(R, φ)} = φ ∘ dec(R)` (`CfgPacking.adjunction_counit_app_f`) and the unit
  `η_{(R, φ)} = pk_R(φ)` for `(R, φ)` in `Kar(Kc)` (`CfgPacking.adjunction_unit_app_f`). The
  adjunction sends `f : J(R, φ) → (S, ψ)` to `pk_S(f)` (`CfgPacking.adjunction_homEquiv`,
  `CfgPacking.adjunction_homEquiv_f`), and its inverse sends `h` to `ψ ∘ dec(S) ∘ h`
  (`CfgPacking.adjunction_homEquiv_symm_f`).

Package declarations used: `KaroubiCartesian.karoubiInclusion` (from
`Algebra/KaroubiCartesian.lean`); `InterfaceCfg.positive`, `InterfaceProg.of` (from
`Lists/AtOne/Cfg/Interfaces.lean`); `InterfaceProg.oneOutputHoms`, `OneOutputProg` (from
`Lists/AtOne/Cfg/OneOutput.lean`); `CfgPacking.decProg`, `CfgPacking.oneOutput_packProg`,
`CfgPacking.packProg`, `CfgPacking.packProg_comp`, `CfgPacking.packProg_comp_decProg` (from
`Lists/AtOne/Cfg/PackingInterfaceMorphisms.lean`); `Interface.symbols`, `InterfaceProg` (from
`Lists/AtOne/Prog/Interfaces.lean`).

No core declarations are used.
-/

universe u

namespace Contraction.AtOne

open CategoryTheory Idempotents

namespace CfgPacking

section Idempotents

variable {C : Type*} [Category C]

/-- An idempotent absorbs a repeated last factor: `g ≫ (h ≫ d ≫ p) ≫ p = h ≫ d ≫ p` for the
idempotent `p` of an object of `Karoubi C` and `g ≫ h = h`. -/
theorem comp_comp_p_comp_p (Y : Karoubi C) {R B : C} {g : R ⟶ R} {h : R ⟶ B} (d : B ⟶ Y.X)
    (hgh : g ≫ h = h) : g ≫ (h ≫ d ≫ Y.p) ≫ Y.p = h ≫ d ≫ Y.p := by
  rw [Category.assoc, Category.assoc, Y.idem, reassoc_of% hgh]

variable {P : MorphismProperty C} [P.IsMultiplicative]

/-- For a morphism `h : X → Y` of the envelope of a wide subcategory, `h ∘ p_X = h` holds for the
underlying morphisms. -/
theorem p_hom_comp_f_hom {X Y : Karoubi (WideSubcategory P)} (h : X ⟶ Y) :
    X.p.hom ≫ h.f.hom = h.f.hom :=
  congrArg InducedWideCategory.Hom.hom (Karoubi.p_comp h)

/-- For a morphism `h : X → Y` of the envelope of a wide subcategory, `p_Y ∘ h = h` holds for the
underlying morphisms. -/
theorem f_hom_comp_p_hom {X Y : Karoubi (WideSubcategory P)} (h : X ⟶ Y) :
    h.f.hom ≫ Y.p.hom = h.f.hom :=
  congrArg InducedWideCategory.Hom.hom (Karoubi.comp_p h)

end Idempotents

section Adjunction

variable {Sym : Type u} (nil : Sym) [Infinite Sym] (b : Sym) {ι : InterfaceProg Sym → Type u}
  [∀ R, Fintype (ι R)] [∀ R, DecidableEq (ι R)] (e : ∀ R : InterfaceProg Sym, ι R ≃ R.symbols)

/-- **`φ̂ := pk_R(φ ∘ dec(R))`** (Paper III at main e351704d, Theorem 7.11 (1), LOG-097): for an
object `(R, φ)` of `Kar(Prog)`, the packing of `φ ∘ dec(R)`, an endomorphism of `{b}` in
`Prog`. -/
noncomputable def hatIdem (Y : Karoubi (InterfaceProg Sym)) :
    InterfaceProg.of (InterfaceCfg.positive b) ⟶ InterfaceProg.of (InterfaceCfg.positive b) :=
  packProg nil b (e Y.X) (decProg nil b Y.X (e Y.X) ≫ Y.p)

/-- `φ̂` has one output (Lemma 7.10 (3)). -/
theorem oneOutput_hatIdem (Y : Karoubi (InterfaceProg Sym)) :
    InterfaceProg.oneOutputHoms (hatIdem nil b e Y) :=
  oneOutput_packProg nil b _ _

/-- `dec(R) ∘ φ̂ = φ ∘ dec(R)` (Lemma 7.10 (1)). -/
theorem hatIdem_comp_decProg (Y : Karoubi (InterfaceProg Sym)) :
    hatIdem nil b e Y ≫ decProg nil b Y.X (e Y.X) = decProg nil b Y.X (e Y.X) ≫ Y.p :=
  packProg_comp_decProg nil b _ _

/-- `φ̂` is an idempotent (Lemma 7.10 (1) and (4)). -/
theorem hatIdem_idem (Y : Karoubi (InterfaceProg Sym)) :
    hatIdem nil b e Y ≫ hatIdem nil b e Y = hatIdem nil b e Y :=
  calc hatIdem nil b e Y ≫ hatIdem nil b e Y
      = packProg nil b (e Y.X) (hatIdem nil b e Y ≫ decProg nil b Y.X (e Y.X) ≫ Y.p) :=
        (packProg_comp nil b (e Y.X) (oneOutput_hatIdem nil b e Y) _).symm
    _ = packProg nil b (e Y.X) (decProg nil b Y.X (e Y.X) ≫ Y.p) := by
        rw [reassoc_of% (hatIdem_comp_decProg nil b e Y), Y.idem]

/-- **`N(R, φ) := ({b}, φ̂)`** (Paper III at main e351704d, Theorem 7.11 (1), LOG-097): the
object of `Kar(Kc)` on `{b}` with the idempotent `φ̂`. -/
noncomputable def rightAdjointObj (Y : Karoubi (InterfaceProg Sym)) :
    Karoubi (OneOutputProg Sym) where
  X := ⟨InterfaceProg.of (InterfaceCfg.positive b)⟩
  p := ⟨hatIdem nil b e Y, oneOutput_hatIdem nil b e Y⟩
  idem := WideSubcategory.hom_ext _ (hatIdem_idem nil b e Y)

/-- For `g` with one output, `f ∘ g = f` and `ψ ∘ f = f`, `ψ̂ ∘ pk_S(f) ∘ g = pk_S(f)` (Lemma 7.10
(1) and (4)): the packing of a morphism `J(R, φ) → (S, ψ)` is a morphism `(R, φ) → N(S, ψ)`. -/
theorem comp_packProg_comp_hatIdem (Y : Karoubi (InterfaceProg Sym)) {R : InterfaceProg Sym}
    {g : R ⟶ R} (hg : InterfaceProg.oneOutputHoms g) (f : R ⟶ Y.X) (hgf : g ≫ f = f)
    (hfY : f ≫ Y.p = f) :
    g ≫ packProg nil b (e Y.X) f ≫ hatIdem nil b e Y = packProg nil b (e Y.X) f := by
  rw [hatIdem, ← packProg_comp nil b (e Y.X) (oneOutput_packProg nil b (e Y.X) f),
    reassoc_of% (packProg_comp_decProg nil b (e Y.X) f), hfY, ← packProg_comp nil b (e Y.X) hg,
    hgf]

/-- For `ψ ∘ f = f`, `ψ ∘ dec(S) ∘ pk_S(f) = f` (Lemma 7.10 (1)). -/
theorem packProg_comp_decProg_comp (Y : Karoubi (InterfaceProg Sym)) {R : InterfaceProg Sym}
    (f : R ⟶ Y.X) (hfY : f ≫ Y.p = f) :
    packProg nil b (e Y.X) f ≫ decProg nil b Y.X (e Y.X) ≫ Y.p = f := by
  rw [reassoc_of% (packProg_comp_decProg nil b (e Y.X) f), hfY]

/-- For `h` with one output and `ψ̂ ∘ h = h`, `pk_S(ψ ∘ dec(S) ∘ h) = h` (Lemma 7.10 (4)). -/
theorem packProg_comp_decProg_comp_of_comp (Y : Karoubi (InterfaceProg Sym))
    {R : InterfaceProg Sym} {h : R ⟶ InterfaceProg.of (InterfaceCfg.positive b)}
    (hh : InterfaceProg.oneOutputHoms h) (hY : h ≫ hatIdem nil b e Y = h) :
    packProg nil b (e Y.X) (h ≫ decProg nil b Y.X (e Y.X) ≫ Y.p) = h := by
  rw [packProg_comp nil b (e Y.X) hh]
  exact hY

/-- **The adjunction on morphisms** (Paper III at main e351704d, Theorem 7.11 (1), LOG-097): a
morphism `f : J(R, φ) → (S, ψ)` of `Kar(Prog)` goes to its packing `pk_S(f) : (R, φ) → N(S, ψ)` in
`Kar(Kc)`, with the inverse `h ↦ ψ ∘ dec(S) ∘ h`, by Lemma 7.10 (1) and (4). -/
noncomputable def homEquiv (X : Karoubi (OneOutputProg Sym)) (Y : Karoubi (InterfaceProg Sym)) :
    ((KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).obj X ⟶
      Y) ≃ (X ⟶ rightAdjointObj nil b e Y) where
  toFun f := ⟨⟨packProg nil b (e Y.X) f.f, oneOutput_packProg nil b _ _⟩,
    WideSubcategory.hom_ext _ (comp_packProg_comp_hatIdem nil b e Y X.p.property f.f
      (Karoubi.p_comp f) (Karoubi.comp_p f))⟩
  invFun h := ⟨h.f.hom ≫ decProg nil b Y.X (e Y.X) ≫ Y.p,
    comp_comp_p_comp_p Y (decProg nil b Y.X (e Y.X)) (p_hom_comp_f_hom h)⟩
  left_inv f := Karoubi.hom_ext _ _
    (packProg_comp_decProg_comp nil b e Y f.f (Karoubi.comp_p f))
  right_inv h := Karoubi.hom_ext _ _ (WideSubcategory.hom_ext _
    (packProg_comp_decProg_comp_of_comp nil b e Y h.f.property (f_hom_comp_p_hom h)))

/-- **The bijection is natural** in `(R, φ)` (Lemma 7.10 (4)): `pk_S(f ∘ J(g)) = pk_S(f) ∘ g` for
`g : (Q, χ) → (R, φ)` in `Kar(Kc)`. -/
theorem homEquiv_naturality (X' X : Karoubi (OneOutputProg Sym))
    (Y : Karoubi (InterfaceProg Sym)) (g : X' ⟶ X)
    (f : (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).obj X ⟶
      Y) :
    homEquiv nil b e X' Y
        ((KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).map g ≫
          f) =
      g ≫ homEquiv nil b e X Y f :=
  Karoubi.hom_ext _ _ (WideSubcategory.hom_ext _ (packProg_comp nil b (e Y.X) g.f.property f.f))

/-- **`N`** (Paper III at main e351704d, Theorem 7.11 (1), LOG-097): the functor
`Kar(Prog) → Kar(Kc)` with `N(R, φ) = ({b}, φ̂)` and `N(g) = pk_S(g ∘ dec(R))`, right adjoint to
`J`. -/
noncomputable def rightAdjoint : Karoubi (InterfaceProg Sym) ⥤ Karoubi (OneOutputProg Sym) :=
  Adjunction.rightAdjointOfEquiv (homEquiv nil b e) (homEquiv_naturality nil b e)

/-- **Theorem 7.11 (1)** (Paper III at main e351704d, LOG-097): the inclusion
`J : Kar(Kc) → Kar(Prog)` has the right adjoint `N`, for every enumeration of the symbols of each
interface. -/
noncomputable def adjunction :
    KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym)) ⊣
      rightAdjoint nil b e :=
  Adjunction.adjunctionOfEquivRight (homEquiv nil b e) (homEquiv_naturality nil b e)

/-- `N(R, φ)` lies on `{b}`. -/
theorem rightAdjoint_obj_X (Y : Karoubi (InterfaceProg Sym)) :
    ((rightAdjoint nil b e).obj Y).X.obj = InterfaceProg.of (InterfaceCfg.positive b) :=
  rfl

/-- The idempotent of `N(R, φ)` is `φ̂ = pk_R(φ ∘ dec(R))`. -/
theorem rightAdjoint_obj_p (Y : Karoubi (InterfaceProg Sym)) :
    ((rightAdjoint nil b e).obj Y).p.hom =
      packProg nil b (e Y.X) (decProg nil b Y.X (e Y.X) ≫ Y.p) :=
  rfl

/-- **`N(g) = pk_S(g ∘ dec(R))`** for `g : (R, φ) → (S, ψ)` in `Kar(Prog)`. -/
theorem rightAdjoint_map_f {Y Y' : Karoubi (InterfaceProg Sym)} (g : Y ⟶ Y') :
    ((rightAdjoint nil b e).map g).f.hom =
      packProg nil b (e Y'.X) (decProg nil b Y.X (e Y.X) ≫ g.f) := by
  show packProg nil b (e Y'.X)
      ((hatIdem nil b e Y ≫ decProg nil b Y.X (e Y.X) ≫ Y.p) ≫ g.f) = _
  simp only [Category.assoc, reassoc_of% (hatIdem_comp_decProg nil b e Y),
    Karoubi.p_comp]

/-- **The counit `der_{(R, φ)} = φ ∘ dec(R)`**. -/
theorem adjunction_counit_app_f (Y : Karoubi (InterfaceProg Sym)) :
    ((adjunction nil b e).counit.app Y).f = decProg nil b Y.X (e Y.X) ≫ Y.p := by
  show hatIdem nil b e Y ≫ decProg nil b Y.X (e Y.X) ≫ Y.p = _
  rw [reassoc_of% (hatIdem_comp_decProg nil b e Y), Y.idem]

/-- **The unit `η_{(R, φ)} = pk_R(φ)`**, for `(R, φ)` in `Kar(Kc)`. -/
theorem adjunction_unit_app_f (X : Karoubi (OneOutputProg Sym)) :
    ((adjunction nil b e).unit.app X).f.hom = packProg nil b (e X.X.obj) X.p.hom :=
  rfl

/-- The bijection of the adjunction is `homEquiv`. -/
theorem adjunction_homEquiv (X : Karoubi (OneOutputProg Sym)) (Y : Karoubi (InterfaceProg Sym)) :
    (adjunction nil b e).homEquiv X Y = homEquiv nil b e X Y :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) X) Y

/-- **The adjunction sends `f : J(R, φ) → (S, ψ)` to `pk_S(f)`**. -/
theorem adjunction_homEquiv_f (X : Karoubi (OneOutputProg Sym)) (Y : Karoubi (InterfaceProg Sym))
    (f : (KaroubiCartesian.karoubiInclusion (InterfaceProg.oneOutputHoms (Sym := Sym))).obj X ⟶
      Y) :
    ((adjunction nil b e).homEquiv X Y f).f.hom = packProg nil b (e Y.X) f.f := by
  rw [adjunction_homEquiv]
  rfl

/-- The inverse of the bijection of the adjunction sends `h : (R, φ) → N(S, ψ)` to
`ψ ∘ dec(S) ∘ h`. -/
theorem adjunction_homEquiv_symm_f (X : Karoubi (OneOutputProg Sym))
    (Y : Karoubi (InterfaceProg Sym)) (h : X ⟶ (rightAdjoint nil b e).obj Y) :
    (((adjunction nil b e).homEquiv X Y).symm h).f =
      h.f.hom ≫ decProg nil b Y.X (e Y.X) ≫ Y.p := by
  rw [adjunction_homEquiv]
  rfl

end Adjunction

end CfgPacking

end Contraction.AtOne
