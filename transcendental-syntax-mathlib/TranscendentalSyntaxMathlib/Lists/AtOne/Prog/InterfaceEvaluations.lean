import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Evaluations

/-!
# Sums and partial evaluations in the paper's own `Prog`

Paper III (Logic) at main 34894def, Definition 4.9 (LOG-036), for the paper's own `Prog`
(`InterfaceProg Sym`, the interfaces in an infinite set `Sym` of symbols), read along placements
of the symbols of `R` and `S` in any type of symbols in which they go to disjoint symbols: the sums
of points and of tests are the sums of their series (`InterfaceProg.relabel_sumOfPoints`,
`InterfaceProg.relabel_sumOfTests`), and the four partial evaluations are executions
(`InterfaceProg.relabel_evalLeft`, `InterfaceProg.relabel_evalRight`,
`InterfaceProg.relabel_coevalLeft`, `InterfaceProg.relabel_coevalRight`).

They come from the theorems of `Lists/AtOne/Prog/Evaluations.lean` for Prog of the calculus,
through the monoidal functor `InterfaceProg.toCalculus`:

* a monoidal functor carries sums and partial evaluations to sums and partial evaluations of the
  images, through its unit and tensor maps (`Logic.ε_comp_map_sumOfPoints`,
  `Logic.μ_comp_map_sumOfTests`, `Logic.map_evalLeft_comp_η`, `Logic.map_evalRight_comp_η`,
  `Logic.ε_comp_map_coevalLeft`, `Logic.ε_comp_map_coevalRight`, for any monoidal functor);
* the unit and tensor maps of `InterfaceProg.toCalculus` are wires, which keep the series read
  along placements (`InterfaceProg.relabel_εIso_comp`, `InterfaceProg.relabel_comp_εIso`,
  `InterfaceProg.relabel_comp_μIso`, `InterfaceProg.relabel_μIso_comp`).

A test of `R` and the point of `R*` with the same series are read along the same placement
(`InterfaceProg.relabel_pointAt_testPoint`, `InterfaceProg.relabel_testAt_pointTest`), and an
identity between two interfaces with the same symbols keeps series
(`InterfaceProg.eqToHom_comp_hom_series'`, `InterfaceProg.comp_eqToHom_hom_series'`).
`Lists/AtOne/Logic/ProgPars.lean` uses them for the par of Definition 4.9, Proposition 4.10
(LOG-037) and Theorem 4.11 (LOG-038).

Package declarations used: `Logic.Prog`, `Logic.Prog.Hom.series`, `Logic.Prog.Relabelling.symm`,
`Logic.Prog.comp_wires_series`, `Logic.Prog.ports`, `Logic.Prog.wires_comp_series` (from
`ExecutionRules/Category.lean`); `Logic.Prog.wiresIso_hom`, `Logic.Prog.wiresIso_inv` (from
`ExecutionRules/Monoidal.lean`); `Logic.ExecutionRules`, `Logic.ExecutionRules.execute`,
`Logic.ExecutionRules.relabel`, `Logic.ExecutionRules.relabel_congr`,
`Logic.ExecutionRules.relabel_injective`, `Logic.ExecutionRules.relabel_relabel`,
`Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`); `CalculusProg`, `sortSeries` (from
`Lists/AtOne/Prog/Calculus.lean`); `Logic.Prog.pointIn`, `Logic.Prog.relabel_coevalLeft`,
`Logic.Prog.relabel_coevalRight`, `Logic.Prog.relabel_evalLeft`, `Logic.Prog.relabel_evalRight`,
`Logic.Prog.relabel_sumOfPoints`, `Logic.Prog.relabel_sumOfTests`, `Logic.Prog.tensorIn`,
`Logic.Prog.testIn` (from `Lists/AtOne/Prog/Evaluations.lean`); `InterfaceProg.pointTest`,
`InterfaceProg.testPoint`, `InterfaceProg.toSym_pointTest`, `InterfaceProg.toSym_testPoint` (from
`Lists/AtOne/Prog/InterfaceDuals.lean`); `Interface`, `Interface.disjoint_empty_left`,
`Interface.disjoint_empty_right`, `Interface.empty`, `Interface.place`, `Interface.symbols`,
`Interface.tensorRelabelling`, `InterfaceProg`, `InterfaceProg.dual`, `InterfaceProg.empty`,
`InterfaceProg.toCalculus`, `InterfaceProg.εIso`, `InterfaceProg.μIso` (from
`Lists/AtOne/Prog/Interfaces.lean`).

Core declarations used: `Sign`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-! ## Sums and partial evaluations through a monoidal functor -/

variable {A : Type*} [Category A] [MonoidalCategory A] {B : Type*} [Category B]
  [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal]

/-- A monoidal functor carries the sum `u + v = λ⁻¹ ≫ (u ⊗ v)` of two points to the sum of
their images, through its unit and tensor maps. -/
theorem ε_comp_map_sumOfPoints {R S : A} (u : 𝟙_ A ⟶ R) (v : 𝟙_ A ⟶ S) :
    ε F ≫ F.map ((λ_ (𝟙_ A)).inv ≫ (u ⊗ₘ v)) ≫ δ F R S =
      (λ_ (𝟙_ B)).inv ≫ ((ε F ≫ F.map u) ⊗ₘ (ε F ≫ F.map v)) := by
  rw [F.map_comp, Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_tensor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [leftUnitor_inv_naturality_assoc, whiskerRight_comp_tensorHom, whiskerLeft_comp_tensorHom]

/-- A monoidal functor carries the sum `x + y = (x ⊗ y) ≫ λ` of two tests to the sum of
their images, through its unit and tensor maps. -/
theorem μ_comp_map_sumOfTests {R S : A} (x : R ⟶ 𝟙_ A) (y : S ⟶ 𝟙_ A) :
    μ F R S ≫ F.map ((x ⊗ₘ y) ≫ (λ_ (𝟙_ A)).hom) ≫ η F =
      ((F.map x ≫ η F) ⊗ₘ (F.map y ≫ η F)) ≫ (λ_ (𝟙_ B)).hom := by
  rw [F.map_comp, Functor.Monoidal.map_tensor, Functor.Monoidal.map_leftUnitor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← leftUnitor_naturality, ← tensorHom_comp_tensorHom, tensorHom_def (η F) (η F)]
  simp only [Category.assoc]

/-- A monoidal functor carries the partial evaluation `z ∘ u` of a test `z` of `R ⊗ S` at a
point `u` of `R` to the partial evaluation of the image of `z` at the image of `u`. -/
theorem map_evalLeft_comp_η {R S : A} (z : R ⊗ S ⟶ 𝟙_ A) (u : 𝟙_ A ⟶ R) :
    F.map ((λ_ S).inv ≫ u ▷ S ≫ z) ≫ η F =
      (λ_ (F.obj S)).inv ≫ (ε F ≫ F.map u) ▷ F.obj S ≫ μ F R S ≫ F.map z ≫ η F := by
  simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv,
    Functor.Monoidal.map_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    comp_whiskerRight]

/-- A monoidal functor carries the partial evaluation `v ∘ z` of a test `z` of `R ⊗ S` at a
point `v` of `S` to the partial evaluation of the image of `z` at the image of `v`. -/
theorem map_evalRight_comp_η {R S : A} (z : R ⊗ S ⟶ 𝟙_ A) (v : 𝟙_ A ⟶ S) :
    F.map ((ρ_ R).inv ≫ R ◁ v ≫ z) ≫ η F =
      (ρ_ (F.obj R)).inv ≫ F.obj R ◁ (ε F ≫ F.map v) ≫ μ F R S ≫ F.map z ≫ η F := by
  simp only [Functor.map_comp, Functor.Monoidal.map_rightUnitor_inv,
    Functor.Monoidal.map_whiskerLeft, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    whiskerLeft_comp]

/-- A monoidal functor carries the point `x ∘ p` of `S`, for a point `p` of `R ⊗ S` and a
test `x` of `R`, to the point that the images of `p` and `x` give. -/
theorem ε_comp_map_coevalLeft {R S : A} (p : 𝟙_ A ⟶ R ⊗ S) (x : R ⟶ 𝟙_ A) :
    ε F ≫ F.map (p ≫ x ▷ S ≫ (λ_ S).hom) =
      (ε F ≫ F.map p ≫ δ F R S) ≫ (F.map x ≫ η F) ▷ F.obj S ≫ (λ_ (F.obj S)).hom := by
  simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    comp_whiskerRight]

/-- A monoidal functor carries the point `y ∘ p` of `R`, for a point `p` of `R ⊗ S` and a
test `y` of `S`, to the point that the images of `p` and `y` give. -/
theorem ε_comp_map_coevalRight {R S : A} (p : 𝟙_ A ⟶ R ⊗ S) (y : S ⟶ 𝟙_ A) :
    ε F ≫ F.map (p ≫ R ◁ y ≫ (ρ_ R).hom) =
      (ε F ≫ F.map p ≫ δ F R S) ≫ F.obj R ◁ (F.map y ≫ η F) ≫ (ρ_ (F.obj R)).hom := by
  simp only [Functor.map_comp, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.map_whiskerLeft, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    whiskerLeft_comp]

end Contraction.Logic

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory Function Contraction.Logic
open TranscendentalSyntax (Sign)

universe u

namespace InterfaceProg

open ExecutionRules

variable {Sym : Type u} {Ω : Type u}

/-! ## Placements -/

/-- The symbols of the empty interface, none, placed in `Ω`. -/
def emptyAt : (Interface.empty : Interface Sym).symbols ↪ Ω :=
  ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩

/-- The ports of the points `I ⟶ R`, along a placement `j` of the symbols `T` of `R`. -/
def pointAt {T : Finset Sym} (j : T ↪ Ω) :
    (Interface.empty : Interface Sym).symbols ⊕ T ↪ Ω :=
  sumElimEmbedding emptyAt j fun a => isEmptyElim a

/-- The ports of the tests `R ⟶ I`, along a placement `j` of the symbols `T` of `R`. -/
def testAt {T : Finset Sym} (j : T ↪ Ω) :
    T ⊕ (Interface.empty : Interface Sym).symbols ↪ Ω :=
  sumElimEmbedding j emptyAt fun _ b => isEmptyElim b

/-- No symbol lies in the empty interface. -/
theorem elim_empty {p : Prop} (a : (Interface.empty : Interface Sym).symbols) : p :=
  isEmptyElim a

/-- Equal morphisms of Prog of the calculus have equal series, along any placement. -/
theorem relabel_series_of_eq {P Q : CalculusProg Sym} {e : P.ports ⊕ Q.ports ↪ Ω} {f g : P ⟶ Q}
    (h : f = g) : relabel e f.series = relabel e g.series := by
  rw [h]

/-! ## A test of `R` and the point of `R*`: the same series -/

/-- The point `testPoint R x` of `R*` has the series of the test `x` of `R`, with its two
sets of ports swapped. -/
theorem testPoint_hom_series (R : InterfaceProg Sym) (x : R ⟶ empty) :
    (testPoint R x).hom.series =
      relabel (Equiv.sumComm R.symbols (Interface.empty : Interface Sym).symbols).toEmbedding
        x.hom.series := by
  have h := sortSeries.symm.injective (toSym_testPoint R x)
  apply relabel_injective (Interface.place empty R.dual (Interface.disjoint_empty_left _))
  refine h.trans ?_
  exact ((relabel_relabel _ _ _).trans
    (relabel_congr (fun w => by rcases w with a | b <;> rfl) _)).symm

/-- The test `pointTest R u` of `R*` has the series of the point `u` of `R`, with its two
sets of ports swapped. -/
theorem pointTest_hom_series (R : InterfaceProg Sym) (u : empty ⟶ R) :
    (pointTest R u).hom.series =
      relabel (Equiv.sumComm (Interface.empty : Interface Sym).symbols R.symbols).toEmbedding
        u.hom.series := by
  have h := sortSeries.symm.injective (toSym_pointTest R u)
  apply relabel_injective (Interface.place R.dual empty (Interface.disjoint_empty_right _))
  refine h.trans ?_
  exact ((relabel_relabel _ _ _).trans
    (relabel_congr (fun w => by rcases w with a | b <;> rfl) _)).symm

/-- Along a placement `j` of the symbols of `R`, the point `testPoint R x` of `R*` and the
test `x` of `R` have the same series. -/
theorem relabel_pointAt_testPoint {R : InterfaceProg Sym} (j : R.symbols ↪ Ω) (x : R ⟶ empty) :
    relabel (pointAt j) (testPoint R x).hom.series = relabel (testAt j) x.hom.series :=
  (congrArg (fun σ => relabel (pointAt j) σ) (testPoint_hom_series R x)).trans
    ((relabel_relabel _ _ _).trans
      (relabel_congr (fun w => by rcases w with a | b; exacts [rfl, elim_empty b]) _))

/-- Along a placement `j` of the symbols of `R`, the test `pointTest R u` of `R*` and the
point `u` of `R` have the same series. -/
theorem relabel_testAt_pointTest {R : InterfaceProg Sym} (j : R.symbols ↪ Ω) (u : empty ⟶ R) :
    relabel (testAt j) (pointTest R u).hom.series = relabel (pointAt j) u.hom.series :=
  (congrArg (fun σ => relabel (testAt j) σ) (pointTest_hom_series R u)).trans
    ((relabel_relabel _ _ _).trans
      (relabel_congr (fun w => by rcases w with a | b; exacts [elim_empty a, rfl]) _))

/-! ## Identities between interfaces with the same symbols -/

/-- The identity between two interfaces with the same symbols keeps the series of a
morphism out of the second. -/
theorem eqToHom_comp_hom_series' {T : Finset Sym} {s s' : T → Sign} (hs : s = s')
    (h : @Eq (InterfaceProg Sym) (⟨T, s⟩ : Interface Sym) (⟨T, s'⟩ : Interface Sym))
    {S : InterfaceProg Sym}
    (g : @Quiver.Hom (InterfaceProg Sym) _ (⟨T, s'⟩ : Interface Sym) S) :
    (eqToHom h ≫ g).hom.series = g.hom.series := by
  subst hs
  rw [eqToHom_refl, Category.id_comp]

/-- The identity between two interfaces with the same symbols keeps the series of a
morphism into the first. -/
theorem comp_eqToHom_hom_series' {T : Finset Sym} {s s' : T → Sign} (hs : s = s')
    (h : @Eq (InterfaceProg Sym) (⟨T, s⟩ : Interface Sym) (⟨T, s'⟩ : Interface Sym))
    {R : InterfaceProg Sym}
    (g : @Quiver.Hom (InterfaceProg Sym) _ R (⟨T, s⟩ : Interface Sym)) :
    (g ≫ eqToHom h).hom.series = g.hom.series := by
  subst hs
  rw [eqToHom_refl, Category.comp_id]

/-! ## Sums and partial evaluations through a monoidal functor -/

variable [Infinite Sym]

/-- The symbols of `R ⊗ S`, along placements of those of `R` and `S` in disjoint symbols. -/
noncomputable def tensorAt {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω) (j' : S.symbols ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) : (R ⊗ S).symbols ↪ Ω :=
  (Interface.tensorRelabelling R S).toEquiv.toEmbedding.trans (sumElimEmbedding j j' h)

/-! ## From the unit of Prog of the calculus and the sum of the ports -/

/-- A point `u` of `R` and the point of Prog of the calculus that `toCalculus` gives, after
the wires from its unit, have the same series along a placement of the symbols of `R`. -/
theorem relabel_εIso_comp {R : InterfaceProg Sym} (j : R.symbols ↪ Ω)
    (u : 𝟙_ (InterfaceProg Sym) ⟶ R) :
    relabel (Prog.pointIn (P := toCalculus.obj R) j) (εIso.hom ≫ u.hom).series =
      relabel (pointAt j) u.hom.series := by
  rw [εIso, Prog.wiresIso_hom, Prog.wires_comp_series, relabel_relabel]
  exact relabel_congr (by rintro (a | b); exacts [elim_empty a, rfl]) _

/-- A test `x` of `R` and the test of Prog of the calculus that `toCalculus` gives, before
the wires to its unit, have the same series along a placement of the symbols of `R`. -/
theorem relabel_comp_εIso {R : InterfaceProg Sym} (j : R.symbols ↪ Ω)
    (x : R ⟶ 𝟙_ (InterfaceProg Sym)) :
    relabel (Prog.testIn (P := toCalculus.obj R) j) (x.hom ≫ εIso.inv).series =
      relabel (testAt j) x.hom.series := by
  rw [εIso, Prog.wiresIso_inv, Prog.comp_wires_series, relabel_relabel]
  exact relabel_congr (by rintro (a | b); exacts [rfl, elim_empty b]) _

/-- A point `p` of `R ⊗ S` and the point of the tensor of `R` and `S` in Prog of the
calculus that `toCalculus` gives, after the wires of its unit and tensor maps, have the same
series along placements of the symbols of `R` and `S` in disjoint symbols. -/
theorem relabel_comp_μIso {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω) (j' : S.symbols ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (p : 𝟙_ (InterfaceProg Sym) ⟶ R ⊗ S) :
    relabel (Prog.pointIn (Prog.tensorIn (P := toCalculus.obj R) (P' := toCalculus.obj S) j j' h))
        (εIso.hom ≫ p.hom ≫ (μIso R S).inv).series =
      relabel (pointAt (tensorAt j j' h)) p.hom.series := by
  rw [μIso, Prog.wiresIso_inv, ← Category.assoc, Prog.comp_wires_series, εIso, Prog.wiresIso_hom,
    Prog.wires_comp_series, relabel_relabel, relabel_relabel]
  exact relabel_congr (by rintro (a | b); exacts [elim_empty a, rfl]) _

/-- A test `z` of `R ⊗ S` and the test of the tensor of `R` and `S` in Prog of the calculus
that `toCalculus` gives, before the wires of its tensor and unit maps, have the same series
along placements of the symbols of `R` and `S` in disjoint symbols. -/
theorem relabel_μIso_comp {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω) (j' : S.symbols ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (z : R ⊗ S ⟶ 𝟙_ (InterfaceProg Sym)) :
    relabel (Prog.testIn (Prog.tensorIn (P := toCalculus.obj R) (P' := toCalculus.obj S) j j' h))
        ((μIso R S).hom ≫ z.hom ≫ εIso.inv).series =
      relabel (testAt (tensorAt j j' h)) z.hom.series := by
  rw [μIso, Prog.wiresIso_hom, Prog.wires_comp_series, εIso, Prog.wiresIso_inv,
    Prog.comp_wires_series, relabel_relabel, relabel_relabel]
  exact relabel_congr (by rintro (a | b); exacts [rfl, elim_empty b]) _

/-! ## Sums and partial evaluations, read along placements -/

/-- **The sum of two points is the sum of their series** (Paper III at main 34894def,
Definition 4.9, LOG-036), for the paper's own `Prog`: along placements `j` and `j'` of the
symbols of `R` and `S` in disjoint symbols, the point `u + v` of `R ⊗ S` has the series
`u + v`. -/
theorem relabel_sumOfPoints {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω) (j' : S.symbols ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (u : 𝟙_ (InterfaceProg Sym) ⟶ R) (v : 𝟙_ (InterfaceProg Sym) ⟶ S) :
    relabel (pointAt (tensorAt j j' h)) ((λ_ (𝟙_ (InterfaceProg Sym))).inv ≫ (u ⊗ₘ v)).hom.series =
      relabel (pointAt j) u.hom.series + relabel (pointAt j') v.hom.series := by
  have e : εIso.hom ≫ ((λ_ (𝟙_ (InterfaceProg Sym))).inv ≫ (u ⊗ₘ v)).hom ≫ (μIso R S).inv =
      (λ_ (𝟙_ (CalculusProg Sym))).inv ≫ ((εIso.hom ≫ u.hom) ⊗ₘ (εIso.hom ≫ v.hom)) :=
    ε_comp_map_sumOfPoints toCalculus u v
  calc _ = relabel (Prog.pointIn (Prog.tensorIn (P := toCalculus.obj R)
          (P' := toCalculus.obj S) j j' h))
          (εIso.hom ≫ ((λ_ (𝟙_ (InterfaceProg Sym))).inv ≫ (u ⊗ₘ v)).hom ≫
            (μIso R S).inv).series :=
        (relabel_comp_μIso j j' h _).symm
    _ = relabel (Prog.pointIn (Prog.tensorIn (P := toCalculus.obj R)
          (P' := toCalculus.obj S) j j' h))
          ((λ_ (𝟙_ (CalculusProg Sym))).inv ≫
            ((εIso.hom ≫ u.hom) ⊗ₘ (εIso.hom ≫ v.hom))).series :=
        relabel_series_of_eq e
    _ = relabel (Prog.pointIn (P := toCalculus.obj R) j) (εIso.hom ≫ u.hom).series +
          relabel (Prog.pointIn (P := toCalculus.obj S) j') (εIso.hom ≫ v.hom).series :=
        Prog.relabel_sumOfPoints (P := toCalculus.obj R) (P' := toCalculus.obj S) j j' h
          (εIso.hom ≫ u.hom) (εIso.hom ≫ v.hom)
    _ = _ := congrArg₂ (· + ·) (relabel_εIso_comp j u) (relabel_εIso_comp j' v)

/-- **The sum of two tests is the sum of their series** (Paper III at main 34894def,
Definition 4.9, LOG-036), for the paper's own `Prog`: along placements `j` and `j'` of the
symbols of `R` and `S` in disjoint symbols, the test `x + y` of `R ⊗ S` has the series
`x + y`. -/
theorem relabel_sumOfTests {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω) (j' : S.symbols ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (x : R ⟶ 𝟙_ (InterfaceProg Sym)) (y : S ⟶ 𝟙_ (InterfaceProg Sym)) :
    relabel (testAt (tensorAt j j' h)) ((x ⊗ₘ y) ≫ (λ_ (𝟙_ (InterfaceProg Sym))).hom).hom.series =
      relabel (testAt j) x.hom.series + relabel (testAt j') y.hom.series := by
  have e : (μIso R S).hom ≫ ((x ⊗ₘ y) ≫ (λ_ (𝟙_ (InterfaceProg Sym))).hom).hom ≫ εIso.inv =
      ((x.hom ≫ εIso.inv) ⊗ₘ (y.hom ≫ εIso.inv)) ≫ (λ_ (𝟙_ (CalculusProg Sym))).hom :=
    μ_comp_map_sumOfTests toCalculus x y
  calc _ = relabel (Prog.testIn (Prog.tensorIn (P := toCalculus.obj R)
          (P' := toCalculus.obj S) j j' h))
          ((μIso R S).hom ≫ ((x ⊗ₘ y) ≫ (λ_ (𝟙_ (InterfaceProg Sym))).hom).hom ≫
            εIso.inv).series :=
        (relabel_μIso_comp j j' h _).symm
    _ = relabel (Prog.testIn (Prog.tensorIn (P := toCalculus.obj R)
          (P' := toCalculus.obj S) j j' h))
          (((x.hom ≫ εIso.inv) ⊗ₘ (y.hom ≫ εIso.inv)) ≫
            (λ_ (𝟙_ (CalculusProg Sym))).hom).series :=
        relabel_series_of_eq e
    _ = relabel (Prog.testIn (P := toCalculus.obj R) j) (x.hom ≫ εIso.inv).series +
          relabel (Prog.testIn (P := toCalculus.obj S) j') (y.hom ≫ εIso.inv).series :=
        Prog.relabel_sumOfTests (P := toCalculus.obj R) (P' := toCalculus.obj S) j j' h
          (x.hom ≫ εIso.inv) (y.hom ≫ εIso.inv)
    _ = _ := congrArg₂ (· + ·) (relabel_comp_εIso j x) (relabel_comp_εIso j' y)

/-- **The partial evaluation `z ∘ u` is an execution** (Paper III at main 34894def,
Definition 4.9, LOG-036), for the paper's own `Prog`: along placements in disjoint symbols,
the test `z ∘ u` of `S`, for a test `z` of `R ⊗ S` and a point `u` of `R`, has the series
`(u + z)_R`. -/
theorem relabel_evalLeft {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω) (j' : S.symbols ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (z : R ⊗ S ⟶ 𝟙_ (InterfaceProg Sym))
    (u : 𝟙_ (InterfaceProg Sym) ⟶ R) :
    relabel (testAt j') ((λ_ S).inv ≫ u ▷ S ≫ z).hom.series =
      execute (Set.range j)
        (relabel (pointAt j) u.hom.series + relabel (testAt (tensorAt j j' h)) z.hom.series) := by
  have e : ((λ_ S).inv ≫ u ▷ S ≫ z).hom ≫ εIso.inv =
      (λ_ (toCalculus.obj S)).inv ≫ (εIso.hom ≫ u.hom) ▷ toCalculus.obj S ≫
        (μIso R S).hom ≫ z.hom ≫ εIso.inv :=
    map_evalLeft_comp_η toCalculus z u
  calc _ = relabel (Prog.testIn (P := toCalculus.obj S) j')
          (((λ_ S).inv ≫ u ▷ S ≫ z).hom ≫ εIso.inv).series :=
        (relabel_comp_εIso j' _).symm
    _ = relabel (Prog.testIn (P := toCalculus.obj S) j')
          ((λ_ (toCalculus.obj S)).inv ≫ (εIso.hom ≫ u.hom) ▷ toCalculus.obj S ≫
            (μIso R S).hom ≫ z.hom ≫ εIso.inv).series :=
        relabel_series_of_eq e
    _ = execute (Set.range j)
          (relabel (Prog.pointIn (P := toCalculus.obj R) j) (εIso.hom ≫ u.hom).series +
            relabel (Prog.testIn (Prog.tensorIn (P := toCalculus.obj R)
              (P' := toCalculus.obj S) j j' h)) ((μIso R S).hom ≫ z.hom ≫ εIso.inv).series) :=
        Prog.relabel_evalLeft (R := toCalculus.obj R) (S := toCalculus.obj S) j j' h
          ((μIso R S).hom ≫ z.hom ≫ εIso.inv) (εIso.hom ≫ u.hom)
    _ = _ := congrArg (execute (Set.range j))
          (congrArg₂ (· + ·) (relabel_εIso_comp j u) (relabel_μIso_comp j j' h z))

/-- **The partial evaluation `v ∘ z` is an execution** (Definition 4.9, LOG-036), for the
paper's own `Prog`: the test `v ∘ z` of `R`, for a test `z` of `R ⊗ S` and a point `v` of
`S`, has the series `(v + z)_S`. -/
theorem relabel_evalRight {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω) (j' : S.symbols ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (z : R ⊗ S ⟶ 𝟙_ (InterfaceProg Sym))
    (v : 𝟙_ (InterfaceProg Sym) ⟶ S) :
    relabel (testAt j) ((ρ_ R).inv ≫ R ◁ v ≫ z).hom.series =
      execute (Set.range j')
        (relabel (pointAt j') v.hom.series + relabel (testAt (tensorAt j j' h)) z.hom.series) := by
  have e : ((ρ_ R).inv ≫ R ◁ v ≫ z).hom ≫ εIso.inv =
      (ρ_ (toCalculus.obj R)).inv ≫ toCalculus.obj R ◁ (εIso.hom ≫ v.hom) ≫
        (μIso R S).hom ≫ z.hom ≫ εIso.inv :=
    map_evalRight_comp_η toCalculus z v
  calc _ = relabel (Prog.testIn (P := toCalculus.obj R) j)
          (((ρ_ R).inv ≫ R ◁ v ≫ z).hom ≫ εIso.inv).series :=
        (relabel_comp_εIso j _).symm
    _ = relabel (Prog.testIn (P := toCalculus.obj R) j)
          ((ρ_ (toCalculus.obj R)).inv ≫ toCalculus.obj R ◁ (εIso.hom ≫ v.hom) ≫
            (μIso R S).hom ≫ z.hom ≫ εIso.inv).series :=
        relabel_series_of_eq e
    _ = execute (Set.range j')
          (relabel (Prog.pointIn (P := toCalculus.obj S) j') (εIso.hom ≫ v.hom).series +
            relabel (Prog.testIn (Prog.tensorIn (P := toCalculus.obj R)
              (P' := toCalculus.obj S) j j' h)) ((μIso R S).hom ≫ z.hom ≫ εIso.inv).series) :=
        Prog.relabel_evalRight (R := toCalculus.obj R) (S := toCalculus.obj S) j j' h
          ((μIso R S).hom ≫ z.hom ≫ εIso.inv) (εIso.hom ≫ v.hom)
    _ = _ := congrArg (execute (Set.range j'))
          (congrArg₂ (· + ·) (relabel_εIso_comp j' v) (relabel_μIso_comp j j' h z))

/-- **The point `x ∘ p` is an execution** (Definition 4.9, LOG-036), for the paper's own
`Prog`: the point `x ∘ p` of `S`, for a point `p` of `R ⊗ S` and a test `x` of `R`, has the
series `(x + p)_R`. -/
theorem relabel_coevalLeft {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω) (j' : S.symbols ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (p : 𝟙_ (InterfaceProg Sym) ⟶ R ⊗ S)
    (x : R ⟶ 𝟙_ (InterfaceProg Sym)) :
    relabel (pointAt j') (p ≫ x ▷ S ≫ (λ_ S).hom).hom.series =
      execute (Set.range j)
        (relabel (testAt j) x.hom.series + relabel (pointAt (tensorAt j j' h)) p.hom.series) := by
  have e : εIso.hom ≫ (p ≫ x ▷ S ≫ (λ_ S).hom).hom =
      (εIso.hom ≫ p.hom ≫ (μIso R S).inv) ≫ (x.hom ≫ εIso.inv) ▷ toCalculus.obj S ≫
        (λ_ (toCalculus.obj S)).hom :=
    ε_comp_map_coevalLeft toCalculus p x
  calc _ = relabel (Prog.pointIn (P := toCalculus.obj S) j')
          (εIso.hom ≫ (p ≫ x ▷ S ≫ (λ_ S).hom).hom).series :=
        (relabel_εIso_comp j' _).symm
    _ = relabel (Prog.pointIn (P := toCalculus.obj S) j')
          ((εIso.hom ≫ p.hom ≫ (μIso R S).inv) ≫ (x.hom ≫ εIso.inv) ▷ toCalculus.obj S ≫
            (λ_ (toCalculus.obj S)).hom).series :=
        relabel_series_of_eq e
    _ = execute (Set.range j)
          (relabel (Prog.testIn (P := toCalculus.obj R) j) (x.hom ≫ εIso.inv).series +
            relabel (Prog.pointIn (Prog.tensorIn (P := toCalculus.obj R)
              (P' := toCalculus.obj S) j j' h)) (εIso.hom ≫ p.hom ≫ (μIso R S).inv).series) :=
        Prog.relabel_coevalLeft (R := toCalculus.obj R) (S := toCalculus.obj S) j j' h
          (εIso.hom ≫ p.hom ≫ (μIso R S).inv) (x.hom ≫ εIso.inv)
    _ = _ := congrArg (execute (Set.range j))
          (congrArg₂ (· + ·) (relabel_comp_εIso j x) (relabel_comp_μIso j j' h p))

/-- **The point `y ∘ p` is an execution** (Definition 4.9, LOG-036), for the paper's own
`Prog`: the point `y ∘ p` of `R`, for a point `p` of `R ⊗ S` and a test `y` of `S`, has the
series `(y + p)_S`. -/
theorem relabel_coevalRight {R S : InterfaceProg Sym} (j : R.symbols ↪ Ω) (j' : S.symbols ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (p : 𝟙_ (InterfaceProg Sym) ⟶ R ⊗ S)
    (y : S ⟶ 𝟙_ (InterfaceProg Sym)) :
    relabel (pointAt j) (p ≫ R ◁ y ≫ (ρ_ R).hom).hom.series =
      execute (Set.range j')
        (relabel (testAt j') y.hom.series + relabel (pointAt (tensorAt j j' h)) p.hom.series) := by
  have e : εIso.hom ≫ (p ≫ R ◁ y ≫ (ρ_ R).hom).hom =
      (εIso.hom ≫ p.hom ≫ (μIso R S).inv) ≫ toCalculus.obj R ◁ (y.hom ≫ εIso.inv) ≫
        (ρ_ (toCalculus.obj R)).hom :=
    ε_comp_map_coevalRight toCalculus p y
  calc _ = relabel (Prog.pointIn (P := toCalculus.obj R) j)
          (εIso.hom ≫ (p ≫ R ◁ y ≫ (ρ_ R).hom).hom).series :=
        (relabel_εIso_comp j _).symm
    _ = relabel (Prog.pointIn (P := toCalculus.obj R) j)
          ((εIso.hom ≫ p.hom ≫ (μIso R S).inv) ≫ toCalculus.obj R ◁ (y.hom ≫ εIso.inv) ≫
            (ρ_ (toCalculus.obj R)).hom).series :=
        relabel_series_of_eq e
    _ = execute (Set.range j')
          (relabel (Prog.testIn (P := toCalculus.obj S) j') (y.hom ≫ εIso.inv).series +
            relabel (Prog.pointIn (Prog.tensorIn (P := toCalculus.obj R)
              (P' := toCalculus.obj S) j j' h)) (εIso.hom ≫ p.hom ≫ (μIso R S).inv).series) :=
        Prog.relabel_coevalRight (R := toCalculus.obj R) (S := toCalculus.obj S) j j' h
          (εIso.hom ≫ p.hom ≫ (μIso R S).inv) (y.hom ≫ εIso.inv)
    _ = _ := congrArg (execute (Set.range j'))
          (congrArg₂ (· + ·) (relabel_comp_εIso j' y) (relabel_comp_μIso j j' h p))

end InterfaceProg

end Contraction.AtOne
