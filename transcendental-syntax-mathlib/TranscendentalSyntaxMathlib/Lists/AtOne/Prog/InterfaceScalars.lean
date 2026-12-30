import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Dimension
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Interfaces

/-!
# The scalars of Paper III's Prog

Paper III (Logic) at main 0e8f3800, Lemma 2.14 (LOG-013), for the paper's own `Prog` on
interfaces (`InterfaceProg`, `Lists/AtOne/Prog/Interfaces.lean`), with its scalars and morphisms
read in `Sym` as series, through `InterfaceProg.scalarEquiv`, `InterfaceProg.homEquiv` and
`InterfaceProg.toSym_comp`:

* (1) the scalars commute and form the monoid `(Sc, +, 0)` under composition
  (`InterfaceProg.comp_comm`, with `InterfaceProg.scalarEquiv_comp` and
  `InterfaceProg.scalarEquiv_id`); it is zero-sum-free (`InterfaceProg.comp_eq_id_iff`) and
  nontrivial (`InterfaceProg.scalar_emptyConfiguration_ne_id`);
* (2) `s_∞` is absorbing (`InterfaceProg.comp_scalarInfinity`), on both sides by (1)
  (`InterfaceProg.scalarInfinity_comp`);
* (3) the action `f ↦ f + s` on every hom-set (`InterfaceProg.addScalar`) is an action of the
  monoid of scalars, `f + 0 = f` and `(f + s) + t = f + (s + t)` (`InterfaceProg.addScalar_id`,
  `InterfaceProg.addScalar_addScalar`); it adds the series of `s` to that of `f`, read in `Sym`
  along any placement of the two interfaces, on copies when they have a common symbol
  (`InterfaceProg.toSym_addScalar`), and commutes with composition
  (`InterfaceProg.addScalar_comp`, `InterfaceProg.comp_addScalar`): it is the action of Prog of
  the calculus (`Contraction.Logic.Prog.Hom.addScalar`), whose morphisms are placed on disjoint
  copies of their interfaces, with the scalar carried by the wires between the unit and the
  empty interface (`InterfaceProg.calculusScalar`);
* (4) the vacuum `x ∘ 0 = lfree(x)` and `0 ∘ u = lfree(u)`
  (`InterfaceProg.scalarEquiv_zeroPoint_comp`, `InterfaceProg.scalarEquiv_comp_zeroTest`), by
  `Series.execution_eq_literalFree_of_liesOn`, and `x ∘ (0 + s) = lfree(x) + s`
  (`InterfaceProg.scalarEquiv_addScalar_zeroPoint_comp`);
* (5) the dimension `dim R := cap_R ∘ swap ∘ cup_R` (`InterfaceProg.dim`) is `∞ · ∅` for an
  interface with a symbol, that is for `R ≠ I` (`InterfaceProg.scalarEquiv_dim_of_nonempty`,
  `InterfaceProg.scalarEquiv_dim_of_ne_empty`), and `0` for `I`
  (`InterfaceProg.scalarEquiv_dim_empty`). The cup, the symmetry and the cap of `Prog` are those
  of the category of the series at 1 read through wires, so `dim R` is the dimension there
  (`InterfaceProg.dim_hom`), computed in `Lists/AtOne/Prog/Dimension.lean`.

The combined statement is `InterfaceProg.scalars`.
-/

namespace Contraction.AtOne.InterfaceProg

open CategoryTheory MonoidalCategory Contraction.Logic
open scoped ENNReal

universe u

variable {Sym : Type u}

/-- The scalar of Paper III's `Prog` with a given series without literals. -/
noncomputable def scalar (σ : Series Sym) (hσ : σ.IsScalar) :
    (empty : InterfaceProg Sym) ⟶ empty :=
  scalarEquiv.symm ⟨σ, hσ⟩

theorem scalarEquiv_scalar (σ : Series Sym) (hσ : σ.IsScalar) :
    (scalarEquiv (scalar σ hσ)).1 = σ := by
  rw [scalar, Equiv.apply_symm_apply]

/-- Scalars are equal when their series are. -/
theorem scalar_ext {s t : (empty : InterfaceProg Sym) ⟶ empty}
    (h : (scalarEquiv s).1 = (scalarEquiv t).1) : s = t :=
  scalarEquiv.injective (Subtype.ext h)

/-- **The scalars commute** (Paper III at main 0e8f3800, Lemma 2.14(1), LOG-013). -/
theorem comp_comm (s t : (empty : InterfaceProg Sym) ⟶ empty) : s ≫ t = t ≫ s :=
  scalar_ext (by rw [scalarEquiv_comp, scalarEquiv_comp, add_comm])

/-- **The monoid of scalars is zero-sum-free** (Paper III at main 0e8f3800, Lemma 2.14(1),
LOG-013): `s + t = 0` only if `s = t = 0`. -/
theorem comp_eq_id_iff (s t : (empty : InterfaceProg Sym) ⟶ empty) :
    s ≫ t = 𝟙 empty ↔ s = 𝟙 empty ∧ t = 𝟙 empty := by
  constructor
  · intro h
    have h' := congrArg (fun x => (scalarEquiv x).1) h
    simp only [scalarEquiv_comp, scalarEquiv_id] at h'
    obtain ⟨hs, ht⟩ := Series.add_eq_zero_iff.1 h'
    exact ⟨scalar_ext (hs.trans scalarEquiv_id.symm), scalar_ext (ht.trans scalarEquiv_id.symm)⟩
  · rintro ⟨rfl, rfl⟩
    exact Category.id_comp _

/-- **The monoid of scalars is nontrivial** (Paper III at main 0e8f3800, Lemma 2.14(1),
LOG-013): `[ ] ≠ 0`. -/
theorem scalar_emptyConfiguration_ne_id :
    scalar Series.emptyConfiguration Series.emptyConfiguration_isScalar ≠
      𝟙 (empty : InterfaceProg Sym) := by
  intro h
  have h' := congrArg (fun x => (scalarEquiv x).1) h
  simp only [scalarEquiv_scalar, scalarEquiv_id] at h'
  exact Series.emptyConfiguration_ne_zero h'

/-- The scalar `s_∞` of Paper III's `Prog`, with the weight `∞` at every configuration without
literals. -/
noncomputable abbrev scalarInfinity : (empty : InterfaceProg Sym) ⟶ empty :=
  scalar Series.infinity Series.infinity_isScalar

/-- **`s_∞` is absorbing** (Paper III at main 0e8f3800, Lemma 2.14(2), LOG-013):
`s + s_∞ = s_∞`. -/
theorem comp_scalarInfinity (s : (empty : InterfaceProg Sym) ⟶ empty) :
    s ≫ scalarInfinity = scalarInfinity :=
  scalar_ext (by
    rw [scalarEquiv_comp, scalarEquiv_scalar, Series.add_infinity (scalarEquiv s).2])

/-- **`s_∞` absorbs on the left** (Paper III at main 34894def, Lemma 2.14(1) and (2), LOG-013):
`s_∞ + s = s_∞`, as the scalars commute. -/
theorem scalarInfinity_comp (s : (empty : InterfaceProg Sym) ⟶ empty) :
    scalarInfinity ≫ s = scalarInfinity :=
  (comp_comm _ _).trans (comp_scalarInfinity s)

/-! ## The action of the scalars and the vacuum -/

/-- A scalar of Paper III's `Prog` as a scalar of Prog of the calculus, through the wires between
the unit and the empty interface. -/
noncomputable def calculusScalar (s : (empty : InterfaceProg Sym) ⟶ empty) :
    (Prog.unit : CalculusProg Sym) ⟶ Prog.unit :=
  Prog.wires Interface.emptyRelabelling ≫ s.hom ≫ Prog.wires Interface.emptyRelabelling.symm

/-- The scalar `0 = id_I` is the identity scalar of Prog of the calculus. -/
theorem calculusScalar_id : calculusScalar (𝟙 (empty : InterfaceProg Sym)) = 𝟙 Prog.unit := by
  rw [calculusScalar, InducedCategory.id_hom, Category.id_comp]
  exact (Prog.wiresIso Interface.emptyRelabelling).hom_inv_id

/-- The sum `s + t` of two scalars, their composite `s ≫ t`, is their composite in Prog of the
calculus. -/
theorem calculusScalar_comp (s t : (empty : InterfaceProg Sym) ⟶ empty) :
    calculusScalar (s ≫ t) = calculusScalar s ≫ calculusScalar t := by
  have h : ∀ g : (Interface.empty : Interface Sym).toProg ⟶ Prog.unit,
      Prog.wires Interface.emptyRelabelling.symm ≫ Prog.wires Interface.emptyRelabelling ≫ g =
        g :=
    fun g => (Prog.wiresIso Interface.emptyRelabelling).inv_hom_id_assoc g
  simp only [calculusScalar, InducedCategory.comp_hom, Category.assoc, h]

/-- **The action of the scalars on a hom-set** (Paper III at main 0e8f3800, Lemma 2.14(3),
LOG-013): `f ↦ f + s`, for any interfaces `R` and `S`, the action of Prog of the calculus. -/
noncomputable def addScalar {R S : InterfaceProg Sym} (f : R ⟶ S)
    (s : (empty : InterfaceProg Sym) ⟶ empty) : R ⟶ S :=
  InducedCategory.homMk (f.hom.addScalar (calculusScalar s))

/-- **`f + s` read in `Sym`** (Paper III at main 0e8f3800, Lemma 2.14(3), LOG-013): along any
placement of `R` and `S` in `Sym`, on copies when they have a common symbol, the series of
`f + s` is that of `f` plus that of `s`. -/
theorem toSym_addScalar {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (f : R ⟶ S) (s : (empty : InterfaceProg Sym) ⟶ empty) :
    toSym i (addScalar f s) = toSym i f + (scalarEquiv s).1 := by
  rw [scalarEquiv_apply]
  unfold toSym CalculusProg.toSym
  refine (congrArg sortSeries.symm (map_add (ExecutionRules.relabel i) _ _)).trans ?_
  refine (map_add sortSeries.symm _ _).trans (congrArg _ (congrArg sortSeries.symm ?_))
  refine (congrArg (ExecutionRules.relabel i) (congrArg (ExecutionRules.relabel _)
    ((Prog.wires_comp_series _ _).trans (congrArg (ExecutionRules.relabel _)
      (Prog.comp_wires_series _ _))))).trans ?_
  refine (congrArg (ExecutionRules.relabel i) ((congrArg (ExecutionRules.relabel _)
    (ExecutionRules.relabel_relabel _ _ _)).trans (ExecutionRules.relabel_relabel _ _ _))).trans ?_
  refine (ExecutionRules.relabel_relabel _ _ _).trans
    (ExecutionRules.relabel_congr (fun a => ?_) _)
  rcases a with a | a <;> exact (Finset.notMem_empty _ a.2).elim

/-- **The scalar `0` acts trivially** (Paper III at main 0e8f3800, Lemma 2.14(3), LOG-013):
`f + 0 = f`, with `0 = id_I` the scalar of the empty series (`scalarEquiv_id`). -/
theorem addScalar_id {R S : InterfaceProg Sym} (f : R ⟶ S) :
    addScalar f (𝟙 (empty : InterfaceProg Sym)) = f :=
  InducedCategory.hom_ext
    ((congrArg f.hom.addScalar calculusScalar_id).trans (Prog.Hom.addScalar_id f.hom))

/-- **The action is an action** (Paper III at main 0e8f3800, Lemma 2.14(3), LOG-013):
`(f + s) + t = f + (s + t)`, with `s + t = s ≫ t` the sum of the scalars
(`scalarEquiv_comp`). -/
theorem addScalar_addScalar {R S : InterfaceProg Sym} (f : R ⟶ S)
    (s t : (empty : InterfaceProg Sym) ⟶ empty) :
    addScalar (addScalar f s) t = addScalar f (s ≫ t) :=
  InducedCategory.hom_ext ((Prog.Hom.addScalar_addScalar f.hom _ _).trans
    (congrArg f.hom.addScalar (calculusScalar_comp s t).symm))

/-- **Composition commutes with the action, on the left** (Paper III at main 0e8f3800, Lemma
2.14(3), LOG-013): `g ∘ (f + s) = (g ∘ f) + s`, for any interfaces. -/
theorem addScalar_comp {R S Q : InterfaceProg Sym} (f : R ⟶ S)
    (s : (empty : InterfaceProg Sym) ⟶ empty) (g : S ⟶ Q) :
    addScalar f s ≫ g = addScalar (f ≫ g) s :=
  InducedCategory.hom_ext (Prog.addScalar_comp f.hom (calculusScalar s) g.hom)

/-- **Composition commutes with the action, on the right** (Paper III at main 0e8f3800, Lemma
2.14(3), LOG-013): `(g + s) ∘ f = (g ∘ f) + s`, for any interfaces. -/
theorem comp_addScalar {R S Q : InterfaceProg Sym} (f : R ⟶ S) (g : S ⟶ Q)
    (s : (empty : InterfaceProg Sym) ⟶ empty) :
    f ≫ addScalar g s = addScalar (f ≫ g) s :=
  InducedCategory.hom_ext (Prog.comp_addScalar f.hom g.hom (calculusScalar s))

theorem _root_.Contraction.AtOne.Interface.signed_eq_empty {T : Interface Sym}
    (h : T.symbols = ∅) : T.signed = ∅ := by
  ext ⟨s, a⟩
  constructor
  · rintro ⟨ha, -⟩
    exact Finset.notMem_empty a (h ▸ ha)
  · intro h'
    exact absurd h' (Set.notMem_empty _)

theorem _root_.Contraction.AtOne.Interface.oneSignEach_signed (T : Interface Sym) :
    Series.OneSignEach T.signed := by
  rintro ⟨s, a⟩ ⟨ha, hs⟩ ⟨s', a'⟩ ⟨ha', hs'⟩ (h : a = a')
  subst h
  exact hs.trans hs'.symm

theorem _root_.Contraction.AtOne.Interface.image_snd_signed (T : Interface Sym) :
    Prod.snd '' T.signed = (T.symbols : Set Sym) := by
  ext a
  constructor
  · rintro ⟨⟨s, b⟩, ⟨hb, -⟩, rfl⟩
    exact hb
  · intro ha
    exact ⟨(T.sign ⟨a, ha⟩, a), ⟨ha, rfl⟩, rfl⟩

/-- The empty series, as the morphism `0 : I → R`. -/
noncomputable def zeroPoint (R : InterfaceProg Sym) : (empty : InterfaceProg Sym) ⟶ R :=
  (homEquiv empty R (Interface.disjoint_empty_left R)).symm ⟨0, Series.liesOn_zero _⟩

/-- The empty series, as the morphism `0 : R → I`. -/
noncomputable def zeroTest (R : InterfaceProg Sym) : R ⟶ (empty : InterfaceProg Sym) :=
  (homEquiv R empty (Interface.disjoint_empty_right R)).symm ⟨0, Series.liesOn_zero _⟩

theorem toSym_zeroPoint (R : InterfaceProg Sym) :
    toSym (Interface.place empty R (Interface.disjoint_empty_left R)) (zeroPoint R) = 0 := by
  show (homEquiv empty R _ (zeroPoint R)).1 = 0
  rw [zeroPoint, Equiv.apply_symm_apply]

theorem toSym_zeroTest (R : InterfaceProg Sym) :
    toSym (R.place empty (Interface.disjoint_empty_right R)) (zeroTest R) = 0 := by
  show (homEquiv R empty _ (zeroTest R)).1 = 0
  rw [zeroTest, Equiv.apply_symm_apply]

/-- **The vacuum, for a test** (Paper III at main 0e8f3800, Lemma 2.14(4), LOG-013): for
`x : R → I`, `x ∘ 0 = lfree(x)`. -/
theorem scalarEquiv_zeroPoint_comp (R : InterfaceProg Sym) (x : R ⟶ empty) :
    (scalarEquiv (zeroPoint R ≫ x)).1 =
      Series.literalFree (toSym (R.place empty (Interface.disjoint_empty_right R)) x) := by
  classical
  have hx : (toSym (R.place empty (Interface.disjoint_empty_right R)) x).LiesOn
      ((Interface.dual R).signed ∪ (Interface.empty : Interface Sym).signed) :=
    (homEquiv R empty (Interface.disjoint_empty_right R) x).2
  rw [Interface.signed_eq_empty (T := Interface.empty) rfl, Set.union_empty] at hx
  rw [scalarEquiv_apply, toSym_comp (Interface.disjoint_empty_left R) disjoint_empty_empty
    (Interface.disjoint_empty_right R), toSym_zeroPoint, zero_add]
  have := Series.execution_eq_literalFree_of_liesOn hx (Interface.oneSignEach_signed _)
  rw [Interface.image_snd_signed] at this
  exact this

/-- **The vacuum, for a point** (Paper III at main 0e8f3800, Lemma 2.14(4), LOG-013): for
`u : I → R`, `0 ∘ u = lfree(u)`. -/
theorem scalarEquiv_comp_zeroTest (R : InterfaceProg Sym) (u : empty ⟶ R) :
    (scalarEquiv (u ≫ zeroTest R)).1 =
      Series.literalFree (toSym (Interface.place empty R (Interface.disjoint_empty_left R)) u) := by
  classical
  have hu : (toSym (Interface.place empty R (Interface.disjoint_empty_left R)) u).LiesOn
      ((Interface.dual (Interface.empty : Interface Sym)).signed ∪ Interface.signed R) :=
    (homEquiv empty R (Interface.disjoint_empty_left R) u).2
  rw [Interface.signed_eq_empty (T := Interface.dual Interface.empty) rfl, Set.empty_union] at hu
  rw [scalarEquiv_apply, toSym_comp (Interface.disjoint_empty_left R) disjoint_empty_empty
    (Interface.disjoint_empty_right R), toSym_zeroTest, add_zero]
  have := Series.execution_eq_literalFree_of_liesOn hu (Interface.oneSignEach_signed _)
  rw [Interface.image_snd_signed] at this
  exact this

/-- **The vacuum with a scalar** (Paper III at main 0e8f3800, Lemma 2.14(4), last sentence,
LOG-013): a scalar `s`, read as the point `0 + s` of `R`, meets `x : R → I` in
`x ∘ (0 + s) = lfree(x) + s`. -/
theorem scalarEquiv_addScalar_zeroPoint_comp (R : InterfaceProg Sym) (x : R ⟶ empty)
    (s : (empty : InterfaceProg Sym) ⟶ empty) :
    (scalarEquiv (addScalar (zeroPoint R) s ≫ x)).1 =
      Series.literalFree (toSym (R.place empty (Interface.disjoint_empty_right R)) x) +
        (scalarEquiv s).1 := by
  rw [addScalar_comp, scalarEquiv_apply, toSym_addScalar, ← scalarEquiv_apply,
    scalarEquiv_zeroPoint_comp]

/-- An interface other than `I` has a symbol. -/
theorem _root_.Contraction.AtOne.Interface.symbols_nonempty_of_ne_empty {R : Interface Sym}
    (hR : R ≠ Interface.empty) : R.symbols.Nonempty := by
  rcases R with ⟨symbols, sign⟩
  refine Finset.ne_empty_iff_nonempty.1 fun h => hR ?_
  subst h
  show Interface.mk ∅ sign = Interface.mk ∅ _
  congr 1
  funext a
  exact absurd a.2 (Finset.notMem_empty _)

section Dimension

variable [Infinite Sym]

/-- **The dimension** `dim R := cap_R ∘ swap ∘ cup_R` of an interface (Paper III at main
0e8f3800, Example 2.9, LOG-009), with `swap : R* ⊗ R → R ⊗ R*` the symmetry. -/
noncomputable def dim (R : InterfaceProg Sym) : (empty : InterfaceProg Sym) ⟶ empty :=
  η_ R.dual R ≫ (β_ R.dual R).hom ≫ ε_ R.dual R

/-- The dimension of an interface is that of its finite type of symbols in the category of the
series at 1, read through the wires `εIso`. -/
theorem dim_hom (R : InterfaceProg Sym) :
    (dim R).hom = εIso.inv ≫ Prog.dim (Interface.toProg R) ≫ εIso.hom := by
  have hη : (η_ R.dual R).hom = εIso.inv ≫
      Prog.coevaluation (Prog.Pairing.ofDual (Interface.toProg R)) ≫ (μIso R.dual R).hom :=
    toCalculus.map_preimage _
  have hε : (ε_ R.dual R).hom = (μIso R R.dual).inv ≫
      Prog.evaluation (Prog.Pairing.ofDual (Interface.toProg R)) ≫ εIso.hom :=
    toCalculus.map_preimage _
  have hβ : (β_ R.dual R).hom.hom = (μIso R.dual R).inv ≫
      (β_ (toCalculus.obj R.dual) (toCalculus.obj R)).hom ≫ (μIso R R.dual).hom :=
    toCalculus.map_preimage _
  simp only [dim, InducedCategory.comp_hom, hη, hε, hβ, Category.assoc, Iso.hom_inv_id_assoc]
  congr 1
  erw [Category.assoc, Iso.hom_inv_id_assoc]
  simp only [Prog.dim, Category.assoc]
  rfl

omit [Infinite Sym] in
/-- `∞ · ∅` as a sorted series is `∞ · ∅` in `Sym`. -/
theorem sortSeries_symm_infiniteEmpty :
    sortSeries.symm (SortedSeries.infiniteEmpty Sym Sym) =
      (⊤ : ℝ≥0∞) • Series.emptyConfiguration := by
  funext E
  show (SortedSeries.infiniteEmpty Sym Sym).1 E.sort = _
  rw [SortedSeries.infiniteEmpty_val]
  by_cases hE : E = 1
  · subst hE
    rw [Configuration.sort_one]
    simp [Series.emptyConfiguration, Series.single]
  · have h : E.sort ≠ 1 := fun h =>
      hE (Configuration.sort_injective (h.trans Configuration.sort_one.symm))
    simp [Series.emptyConfiguration, Series.single, hE, h]

/-- **The dimension of an interface with a symbol** (Paper III at main 0e8f3800, Lemma 2.14(5),
LOG-013, and Example 2.9, LOG-009): `dim R = ∞ · ∅`. -/
theorem scalarEquiv_dim_of_nonempty (R : InterfaceProg Sym) (hR : R.symbols.Nonempty) :
    (scalarEquiv (dim R)).1 = (⊤ : ℝ≥0∞) • Series.emptyConfiguration := by
  have : Nonempty (Interface.toProg R).ports := hR.to_subtype
  have hdim : (Prog.dim (Interface.toProg R)).series = SortedSeries.infiniteEmpty Sym _ :=
    Subtype.ext ((CalculusProg.dim_series_of_nonempty _).trans
      (SortedSeries.infiniteEmpty_val _).symm)
  rw [scalarEquiv_apply]
  unfold toSym
  refine (congrArg (CalculusProg.toSym _) (dim_hom R)).trans ?_
  refine (CalculusProg.toSym_wires_comp _ _ _).trans ?_
  refine (CalculusProg.toSym_comp_wires _ _ _).trans ?_
  unfold CalculusProg.toSym
  rw [hdim]
  exact (congrArg sortSeries.symm (SortedSeries.mapHeads_infiniteEmpty _)).trans
    sortSeries_symm_infiniteEmpty

/-- **The dimension of an interface other than `I`** (Paper III at main 0e8f3800, Lemma 2.14(5),
LOG-013): `dim R = ∞ · ∅` for `R ≠ I`. -/
theorem scalarEquiv_dim_of_ne_empty (R : InterfaceProg Sym) (hR : R ≠ empty) :
    (scalarEquiv (dim R)).1 = (⊤ : ℝ≥0∞) • Series.emptyConfiguration :=
  scalarEquiv_dim_of_nonempty R (Interface.symbols_nonempty_of_ne_empty hR)

/-- **The dimension of `I`** (Paper III at main 0e8f3800, Lemma 2.14(5), LOG-013):
`dim I = 0`. -/
theorem scalarEquiv_dim_empty : (scalarEquiv (dim (empty : InterfaceProg Sym))).1 = 0 := by
  have : IsEmpty (Interface.toProg (Interface.empty : Interface Sym)).ports :=
    inferInstanceAs (IsEmpty (Interface.empty : Interface Sym).symbols)
  rw [scalarEquiv_apply]
  unfold toSym
  refine (congrArg (CalculusProg.toSym _) (dim_hom _)).trans ?_
  refine (CalculusProg.toSym_wires_comp _ _ _).trans ?_
  refine (CalculusProg.toSym_comp_wires _ _ _).trans ?_
  unfold CalculusProg.toSym
  rw [CalculusProg.dim_series_of_isEmpty]
  exact (congrArg sortSeries.symm (map_zero _)).trans (map_zero _)

/-- **Lemma 2.14 for Paper III's own `Prog`** (Paper III at main 0e8f3800, LOG-013), with its
scalars and morphisms read in `Sym` as series: (1) the scalars compose by addition, with
`id_I = 0`, they commute, and their monoid is zero-sum-free and nontrivial; (2) `s_∞` is
absorbing; (3) on every hom-set, the action `f ↦ f + s` is an action of the monoid of scalars,
`f + 0 = f` and `(f + s) + t = f + (s + t)`, it adds the series of `s`, read along any placement
of the two interfaces, on copies when they have a common symbol, and it commutes with
composition on both sides; (4) the vacuum, `x ∘ 0 = lfree(x)` and
`0 ∘ u = lfree(u)`, with `0` the empty series, and `x ∘ (0 + s) = lfree(x) + s`; (5)
`dim R = ∞ · ∅` for `R ≠ I`, and `dim I = 0`. -/
theorem scalars :
    ((∀ s t : (empty : InterfaceProg Sym) ⟶ empty,
        (scalarEquiv (s ≫ t)).1 = (scalarEquiv s).1 + (scalarEquiv t).1) ∧
      (scalarEquiv (𝟙 (empty : InterfaceProg Sym))).1 = 0 ∧
      (∀ s t : (empty : InterfaceProg Sym) ⟶ empty, s ≫ t = t ≫ s) ∧
      (∀ s t : (empty : InterfaceProg Sym) ⟶ empty,
        s ≫ t = 𝟙 empty ↔ s = 𝟙 empty ∧ t = 𝟙 empty) ∧
      scalar Series.emptyConfiguration Series.emptyConfiguration_isScalar ≠
        𝟙 (empty : InterfaceProg Sym)) ∧
    (∀ s : (empty : InterfaceProg Sym) ⟶ empty, s ≫ scalarInfinity = scalarInfinity) ∧
    (∀ (R S Q : InterfaceProg Sym) (i : R.symbols ⊕ S.symbols ↪ Sym)
        (f : R ⟶ S) (g : S ⟶ Q) (s t : (empty : InterfaceProg Sym) ⟶ empty),
        toSym i (addScalar f s) = toSym i f + (scalarEquiv s).1 ∧
        addScalar f (𝟙 empty) = f ∧
        addScalar (addScalar f s) t = addScalar f (s ≫ t) ∧
        addScalar f s ≫ g = addScalar (f ≫ g) s ∧
        f ≫ addScalar g s = addScalar (f ≫ g) s) ∧
    (∀ (R : InterfaceProg Sym) (x : R ⟶ empty) (u : empty ⟶ R),
        toSym (Interface.place empty R (Interface.disjoint_empty_left R)) (zeroPoint R) = 0 ∧
        toSym (R.place empty (Interface.disjoint_empty_right R)) (zeroTest R) = 0 ∧
        (scalarEquiv (zeroPoint R ≫ x)).1 =
          Series.literalFree (toSym (R.place empty (Interface.disjoint_empty_right R)) x) ∧
        (scalarEquiv (u ≫ zeroTest R)).1 = Series.literalFree
          (toSym (Interface.place empty R (Interface.disjoint_empty_left R)) u) ∧
        ∀ s : (empty : InterfaceProg Sym) ⟶ empty,
          (scalarEquiv (addScalar (zeroPoint R) s ≫ x)).1 =
            Series.literalFree (toSym (R.place empty (Interface.disjoint_empty_right R)) x) +
              (scalarEquiv s).1) ∧
    (∀ R : InterfaceProg Sym, R ≠ empty →
        (scalarEquiv (dim R)).1 = (⊤ : ℝ≥0∞) • Series.emptyConfiguration) ∧
    (scalarEquiv (dim (empty : InterfaceProg Sym))).1 = 0 :=
  ⟨⟨scalarEquiv_comp, scalarEquiv_id, comp_comm, comp_eq_id_iff,
      scalar_emptyConfiguration_ne_id⟩,
    comp_scalarInfinity,
    fun _ _ _ i f g s t => ⟨toSym_addScalar i f s, addScalar_id f, addScalar_addScalar f s t,
      addScalar_comp f s g, comp_addScalar f g s⟩,
    fun R x u => ⟨toSym_zeroPoint R, toSym_zeroTest R, scalarEquiv_zeroPoint_comp R x,
      scalarEquiv_comp_zeroTest R u, scalarEquiv_addScalar_zeroPoint_comp R x⟩,
    scalarEquiv_dim_of_ne_empty, scalarEquiv_dim_empty⟩

end Dimension

end Contraction.AtOne.InterfaceProg
