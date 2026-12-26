import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceDuals

/-!
# Partial evaluations in Prog are executions

Paper III (Logic) at main 556a49f3, Definition 4.9 (LOG-036), as Definition 8.13 (LOG-453) uses
it: the sums of points and of tests, the outcome of a point against a test, and the partial
evaluations of a test of `R ⊗ S` at a point of one factor and of a point of `R ⊗ S` at a test of
one factor, computed in `Prog` over any model `Series` of the rules of execution
(`ExecutionRules`). Read along placements of the ports in any type `Ω` of symbols, in which the
ports of `R` and those of `S` go to disjoint symbols, each is a sum or an execution of the
series of its arguments.

* Placements in `Ω`: `Prog.unitIn` (no ports), `Prog.pointIn j` and `Prog.testIn j` (the ports of
  the points `I ⟶ P` and of the tests `P ⟶ I` along a placement `j` of the ports of `P`),
  `Prog.scalarIn` and `Prog.tensorIn j j'` (the ports of `P ⊗ P'`, with `Prog.range_tensorIn` and
  `Prog.tensorIn_sign`). `Lists/AtOne/Logic/ProgPolars.lean` uses them for Prog of the calculus.
* `Prog.relabel_sumOfPoints` and `Prog.relabel_sumOfTests`: the sums of points and of tests,
  `I ≅ I ⊗ I → P ⊗ P'` and `P ⊗ P' → I ⊗ I ≅ I`, are the sums of the series.
* `Prog.relabel_comp_scalar`: the outcome of a point `u` against a test `x` of `P` is
  `(u + x)_P`, the composite of `Prog` (`Prog.relabel_comp`).
* `Prog.relabel_evalRight`: for a test `z` of `R ⊗ S` and a point `v` of `S`, the test
  `R ≅ R ⊗ I → R ⊗ S → I` of `R` is `(v + z)_S`. The wires of the identity of `R` move the ports
  of `R` of `z` back to the domain, by the identity law
  (`ExecutionRules.execute_relabel_add_wires_of_embedding`), and staging executes `S` after.
* `Prog.relabel_coevalLeft`: for a point `p` of `R ⊗ S` and a test `x` of `R`, the point
  `I → R ⊗ S → I ⊗ S ≅ S` of `S` is `(x + p)_R`, in the same way.

* `Prog.relabel_evalLeft` and `Prog.relabel_coevalRight`: the evaluations at the other factor,
  through the symmetry, which is made of wires (`Prog.relabel_braiding_comp`,
  `Prog.relabel_comp_braiding`).

It uses, of this package, `Prog`, `Prog.comp_def`, `Prog.relabel_inl_comp`, `Prog.compSeries`,
`Prog.leftIn`, `Prog.rightIn`, `Prog.relabel_comp`, `Prog.wires_comp_series`,
`Prog.comp_wires_series`, `Prog.tensorHom_def'`, `Prog.tensorHom_series`,
`Prog.whiskerRight_def`, `Prog.id_eq_wires`, `Prog.leftUnitor_inv_def`,
`Prog.leftUnitor_hom_def`, `Prog.braiding_def`, `ExecutionRules.execute_add_execute`
(`ExecutionRules/`);
`Prog.rightUnitor_inv_whiskerLeft_series` and `Prog.placePoint`
(`Lists/AtOne/Prog/InterfaceDuals.lean`); and
`ExecutionRules.execute_relabel_add_wires_of_embedding` (`Lists/AtOne/Prog/Trace.lean`).
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Function
open TranscendentalSyntax (Sign)

universe u v

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]

open ExecutionRules

variable {Ω : Type u}

/-! ## Placements -/

/-- The ports of the unit `I`, none, placed in `Ω`. -/
def unitIn : (unit : Prog Series).ports ↪ Ω :=
  ⟨fun a => PEmpty.elim a, fun a => PEmpty.elim a⟩

/-- The ports of the points `I ⟶ P`, along a placement `j` of the ports of `P`. -/
def pointIn {P : Prog Series} (j : P.ports ↪ Ω) : (unit : Prog Series).ports ⊕ P.ports ↪ Ω :=
  sumElimEmbedding unitIn j fun a => PEmpty.elim a

/-- The ports of the tests `P ⟶ I`, along a placement `j` of the ports of `P`. -/
def testIn {P : Prog Series} (j : P.ports ↪ Ω) : P.ports ⊕ (unit : Prog Series).ports ↪ Ω :=
  sumElimEmbedding j unitIn fun _ b => PEmpty.elim b

/-- The ports of the scalars `I ⟶ I`, none. -/
def scalarIn : (unit : Prog Series).ports ⊕ (unit : Prog Series).ports ↪ Ω :=
  sumElimEmbedding unitIn unitIn fun a => PEmpty.elim a

/-- The placement of `P ⊗ P'` along placements of `P` and of `P'` in disjoint symbols. -/
def tensorIn {P P' : Prog Series} (j : P.ports ↪ Ω) (j' : P'.ports ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) : (P ⊗ P').ports ↪ Ω :=
  sumElimEmbedding j j' h

theorem range_tensorIn {P P' : Prog Series} (j : P.ports ↪ Ω) (j' : P'.ports ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) : Set.range (tensorIn j j' h) = Set.range j ∪ Set.range j' :=
  Set.Sum.elim_range j j'

/-- The placement of `P ⊗ P'` carries the signs `t` when those of `P` and `P'` do. -/
theorem tensorIn_sign {P P' : Prog Series} {j : P.ports ↪ Ω} {j' : P'.ports ↪ Ω}
    {t : Ω → Sign} (hj : ∀ a, P.sign a = t (j a)) (hj' : ∀ a, P'.sign a = t (j' a))
    (h : ∀ a b, j a ≠ j' b) : ∀ a, (P ⊗ P').sign a = t (tensorIn j j' h a) := by
  rintro (a | a)
  exacts [hj a, hj' a]

/-! ## Sums and outcomes -/

/-- **The sum of points is the sum of their series** (Section 3.3): `I ≅ I ⊗ I → P ⊗ P'`, read
along the placement of `P ⊗ P'`, is `u + v`. -/
theorem relabel_sumOfPoints {P P' : Prog Series} (j : P.ports ↪ Ω) (j' : P'.ports ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (u : 𝟙_ (Prog Series) ⟶ P) (v : 𝟙_ (Prog Series) ⟶ P') :
    relabel (pointIn (tensorIn j j' h)) ((λ_ (𝟙_ (Prog Series))).inv ≫ (u ⊗ₘ v)).series =
      relabel (pointIn j) u.series + relabel (pointIn j') v.series := by
  rw [leftUnitor_inv_def, wires_comp_series, tensorHom_def', tensorHom_series]
  simp only [map_add, relabel_relabel]
  congr 1 <;> refine relabel_congr (fun w => ?_) _ <;> rcases w with e | a
  all_goals first | exact PEmpty.elim e | rfl

/-- **The sum of tests is the sum of their series** (Section 3.3): `P ⊗ P' → I ⊗ I ≅ I`, read
along the placement of `P ⊗ P'`, is `x + y`. -/
theorem relabel_sumOfTests {P P' : Prog Series} (j : P.ports ↪ Ω) (j' : P'.ports ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (x : P ⟶ 𝟙_ (Prog Series)) (y : P' ⟶ 𝟙_ (Prog Series)) :
    relabel (testIn (tensorIn j j' h)) ((x ⊗ₘ y) ≫ (λ_ (𝟙_ (Prog Series))).hom).series =
      relabel (testIn j) x.series + relabel (testIn j') y.series := by
  rw [leftUnitor_hom_def, comp_wires_series, tensorHom_def', tensorHom_series]
  simp only [map_add, relabel_relabel]
  congr 1 <;> refine relabel_congr (fun w => ?_) _ <;> rcases w with a | e
  all_goals first | exact PEmpty.elim e | rfl

/-- **The outcome is an execution** (Definition 2.7, LOG-007): the outcome of a point `u` against
a test `x` of `P` placed along `j` is `(u + x)_P`. -/
theorem relabel_comp_scalar {P : Prog Series} (j : P.ports ↪ Ω) (u : 𝟙_ (Prog Series) ⟶ P)
    (x : P ⟶ 𝟙_ (Prog Series)) :
    relabel scalarIn (u ≫ x).series =
      execute (Set.range j) (relabel (pointIn j) u.series + relabel (testIn j) x.series) :=
  relabel_comp unitIn j unitIn (fun a => PEmpty.elim a) (fun a => PEmpty.elim a)
    (fun _ b => PEmpty.elim b) u x

/-! ## Partial evaluations -/

/-- **The evaluation of a test at a point of the right factor is an execution** (Definition 4.9,
LOG-036): for a test `z` of `R ⊗ S` and a point `v` of `S`, the test `R ≅ R ⊗ I → R ⊗ S → I` of
`R`, read along `j`, is `(v + z)_S`. -/
theorem relabel_evalRight {R S : Prog Series} (j : R.ports ↪ Ω) (j' : S.ports ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (z : R ⊗ S ⟶ 𝟙_ (Prog Series)) (v : 𝟙_ (Prog Series) ⟶ S) :
    relabel (testIn j) ((ρ_ R).inv ≫ R ◁ v ≫ z).series =
      execute (Set.range j')
        (relabel (pointIn j') v.series + relabel (testIn (tensorIn j j' h)) z.series) := by
  let K := R.ports ⊕ S.ports
  let iR : R.ports ↪ K := Embedding.inl
  let iS : S.ports ↪ K := Embedding.inr
  let iK : (R ⊗ S).ports ↪ K := Embedding.refl K
  -- The statement in the ports of `R ⊗ S`, from which the one in `Ω` follows by relabelling.
  suffices hK : relabel (testIn iR) ((ρ_ R).inv ≫ R ◁ v ≫ z).series =
      execute (Set.range iS) (relabel (pointIn iS) v.series + relabel (testIn iK) z.series) by
    have hc := congrArg (relabel (tensorIn j j' h)) hK
    rw [relabel_relabel, relabel_execute, map_add, relabel_relabel, relabel_relabel,
      ← Set.range_comp] at hc
    have hl : ∀ w, testIn j w = ((testIn iR).trans (tensorIn j j' h)) w := by
      rintro (a | e) <;> first | rfl | exact PEmpty.elim e
    rw [relabel_congr hl, hc]
    congr 2
    · exact relabel_congr (by rintro (e | b) <;> first | rfl | exact PEmpty.elim e) _
    · exact relabel_congr (by rintro ((a | b) | e) <;> first | rfl | exact PEmpty.elim e) _
  -- The composite, in the ports `(R ⊕ I) ⊕ (R ⊗ S)` of `Prog.compSeries`.
  let W := (R.ports ⊕ (unit : Prog Series).ports) ⊕ (R ⊗ S).ports
  let dR : R.ports ↪ W := ⟨fun a => Sum.inl (Sum.inl a), fun _ _ h =>
    Sum.inl_injective (Sum.inl_injective h)⟩
  let mR : R.ports ↪ W := ⟨fun a => Sum.inr (Sum.inl a), fun _ _ h =>
    Sum.inl_injective (Sum.inr_injective h)⟩
  let mS : S.ports ↪ W := ⟨fun b => Sum.inr (Sum.inr b), fun _ _ h =>
    Sum.inr_injective (Sum.inr_injective h)⟩
  let ι : K ↪ W := sumElimEmbedding dR mS fun _ _ h => by cases h
  let J : R.ports ↪ (R ⊗ S).ports ⊕ (unit : Prog Series).ports :=
    ⟨fun a => Sum.inl (Sum.inl a), fun _ _ h => Sum.inl_injective (Sum.inl_injective h)⟩
  let k := rightIn R (R ⊗ S) (unit : Prog Series)
  let E : (R ⊗ S).ports ⊕ (unit : Prog Series).ports ↪ W := (testIn iK).trans ι
  have hs : ∀ t s', HasLiteral z.series (J t) s' → s' = (R.sign t).flip :=
    fun t s' hl => z.liesOn _ _ hl
  have hk : ∀ y t, k y ≠ dR t := by
    rintro ((a | b) | e) t hy
    · cases hy
    · cases hy
    · exact PEmpty.elim e
  have hlaw := execute_relabel_add_wires_of_embedding z.series (fun t => (R.sign t).flip) J hs k
    dR hk E (fun _ => rfl) (by
      rintro ((a | b) | e) hy
      · exact absurd ⟨a, rfl⟩ hy
      · rfl
      · exact PEmpty.elim e)
  have hwires : (∑ y, signedWire wire (R.sign y) (leftIn R (R ⊗ S) (unit : Prog Series) (.inl y))
        (leftIn R (R ⊗ S) (unit : Prog Series) (.inr (.inl y))) : Series W) =
      ∑ t, signedWire wire (R.sign t).flip (k (J t)) (dR t) :=
    Finset.sum_congr rfl fun t _ => (signedWire_flip wire (R.sign t) _ _).symm
  have hr : (Set.range Sum.inr : Set W) = Set.range mR ∪ Set.range mS := by
    ext w
    constructor
    · rintro ⟨a | b, rfl⟩
      exacts [.inl ⟨a, rfl⟩, .inr ⟨b, rfl⟩]
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  let V := relabel ((placePoint S R).trans (leftIn R (R ⊗ S) (unit : Prog Series))) v.series
  have hV : ∀ w ∈ Set.range mR, ∀ s, ¬HasLiteral V w s := by
    rintro _ ⟨a, rfl⟩ s hw
    obtain ⟨y, hy, -⟩ := (hasLiteral_relabel _).1 hw
    rcases y with e | b
    · exact PEmpty.elim e
    · cases hy
  apply relabel_injective ι
  have hι : ∀ w, ((testIn iR).trans ι) w =
      (Embedding.inl : R.ports ⊕ (unit : Prog Series).ports ↪ W) w := by
    rintro (a | e) <;> first | rfl | exact PEmpty.elim e
  rw [relabel_relabel, relabel_congr hι, ← Category.assoc, comp_def, relabel_inl_comp,
    compSeries, rightUnitor_inv_whiskerLeft_series]
  simp only [map_add, map_sum, relabel_signedWire, relabel_relabel]
  rw [hwires, hr, relabel_execute, ← Set.range_comp]
  rw [show ∀ A B C : Series W, (A + B) + C = (C + A) + B from fun A B C => by abel]
  rw [← execute_add_execute _ _ _ _ hV]
  change execute (Set.range mS) (execute (Set.range fun t => k (J t)) (relabel k z.series +
    ∑ t, signedWire wire (R.sign t).flip (k (J t)) (dR t)) + V) = _
  rw [hlaw, map_add, relabel_relabel, relabel_relabel, add_comm]
  congr 2
  · exact relabel_congr (by rintro (e | b) <;> first | rfl | exact PEmpty.elim e) _

/-- **The evaluation of a point at a test of the left factor is an execution** (Definition 4.9,
LOG-036): for a point `p` of `R ⊗ S` and a test `x` of `R`, the point `I → R ⊗ S → I ⊗ S ≅ S` of
`S`, read along `j'`, is `(x + p)_R`. -/
theorem relabel_coevalLeft {R S : Prog Series} (j : R.ports ↪ Ω) (j' : S.ports ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (p : 𝟙_ (Prog Series) ⟶ R ⊗ S) (x : R ⟶ 𝟙_ (Prog Series)) :
    relabel (pointIn j') (p ≫ x ▷ S ≫ (λ_ S).hom).series =
      execute (Set.range j)
        (relabel (testIn j) x.series + relabel (pointIn (tensorIn j j' h)) p.series) := by
  let K := R.ports ⊕ S.ports
  let iR : R.ports ↪ K := Embedding.inl
  let iS : S.ports ↪ K := Embedding.inr
  let iK : (R ⊗ S).ports ↪ K := Embedding.refl K
  suffices hK : relabel (pointIn iS) (p ≫ x ▷ S ≫ (λ_ S).hom).series =
      execute (Set.range iR) (relabel (testIn iR) x.series + relabel (pointIn iK) p.series) by
    have hc := congrArg (relabel (tensorIn j j' h)) hK
    rw [relabel_relabel, relabel_execute, map_add, relabel_relabel, relabel_relabel,
      ← Set.range_comp] at hc
    have hl : ∀ w, pointIn j' w = ((pointIn iS).trans (tensorIn j j' h)) w := by
      rintro (e | b) <;> first | rfl | exact PEmpty.elim e
    rw [relabel_congr hl, hc]
    congr 2
    · exact relabel_congr (by rintro (a | e) <;> first | rfl | exact PEmpty.elim e) _
    · exact relabel_congr (by rintro (e | a | b) <;> first | rfl | exact PEmpty.elim e) _
  -- The composite, in the ports `(I ⊕ S) ⊕ (R ⊗ S)` of `Prog.compSeries`.
  let W := ((unit : Prog Series).ports ⊕ S.ports) ⊕ (R ⊗ S).ports
  let cS : S.ports ↪ W := ⟨fun b => Sum.inl (Sum.inr b), fun _ _ h =>
    Sum.inr_injective (Sum.inl_injective h)⟩
  let mR : R.ports ↪ W := ⟨fun a => Sum.inr (Sum.inl a), fun _ _ h =>
    Sum.inl_injective (Sum.inr_injective h)⟩
  let mS : S.ports ↪ W := ⟨fun b => Sum.inr (Sum.inr b), fun _ _ h =>
    Sum.inr_injective (Sum.inr_injective h)⟩
  let ι : K ↪ W := sumElimEmbedding mR cS fun _ _ h => by cases h
  let J : S.ports ↪ (unit : Prog Series).ports ⊕ (R ⊗ S).ports :=
    ⟨fun b => Sum.inr (Sum.inr b), fun _ _ h => Sum.inr_injective (Sum.inr_injective h)⟩
  let k := leftIn (unit : Prog Series) (R ⊗ S) S
  let E : (unit : Prog Series).ports ⊕ (R ⊗ S).ports ↪ W := (pointIn iK).trans ι
  have hs : ∀ t s', HasLiteral p.series (J t) s' → s' = S.sign t :=
    fun t s' hl => p.liesOn _ _ hl
  have hk : ∀ y t, k y ≠ cS t := by
    rintro (e | m) t hy
    · exact PEmpty.elim e
    · cases hy
  have hlaw := execute_relabel_add_wires_of_embedding p.series S.sign J hs k cS hk E
    (fun _ => rfl) (by
      rintro (e | a | b) hy
      · exact PEmpty.elim e
      · rfl
      · exact absurd ⟨b, rfl⟩ hy)
  have hr : (Set.range Sum.inr : Set W) = Set.range mS ∪ Set.range mR := by
    ext w
    constructor
    · rintro ⟨a | b, rfl⟩
      exacts [.inr ⟨a, rfl⟩, .inl ⟨b, rfl⟩]
    · rintro (⟨b, rfl⟩ | ⟨a, rfl⟩)
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  let X := relabel ((testIn iR).trans ι) x.series
  have hX : ∀ w ∈ Set.range mS, ∀ s, ¬HasLiteral X w s := by
    rintro _ ⟨b, rfl⟩ s hw
    obtain ⟨y, hy, -⟩ := (hasLiteral_relabel _).1 hw
    rcases y with a | e
    · cases hy
    · exact PEmpty.elim e
  have hg : relabel (rightIn (unit : Prog Series) (R ⊗ S) S) (x ▷ S ≫ (λ_ S).hom).series =
      X + ∑ t, signedWire wire (S.sign t) (k (J t)) (cS t) := by
    rw [leftUnitor_hom_def, comp_wires_series, whiskerRight_def, tensorHom_series, id_eq_wires]
    simp only [wires, wireSeries, map_add, map_sum, relabel_signedWire, relabel_relabel]
    congr 1
    exact relabel_congr (by rintro (a | e) <;> first | rfl | exact PEmpty.elim e) _
  apply relabel_injective ι
  have hι : ∀ w, ((pointIn iS).trans ι) w =
      (Embedding.inl : (unit : Prog Series).ports ⊕ S.ports ↪ W) w := by
    rintro (e | b) <;> first | rfl | exact PEmpty.elim e
  rw [relabel_relabel, relabel_congr hι, comp_def, relabel_inl_comp, compSeries, hg, hr,
    relabel_execute, ← Set.range_comp]
  rw [show ∀ A B C : Series W, A + (B + C) = (A + C) + B from fun A B C => by abel]
  rw [← execute_add_execute _ _ _ _ hX]
  change execute (Set.range mR) (execute (Set.range fun t => k (J t)) (relabel k p.series +
    ∑ t, signedWire wire (S.sign t) (k (J t)) (cS t)) + X) = _
  rw [hlaw, map_add, relabel_relabel, relabel_relabel, add_comm]
  rfl

/-! ## Through the symmetry -/

/-- The symmetry `S ⊗ R → R ⊗ S` before a test of `R ⊗ S` exchanges the placements of the two
factors: the symmetry is made of wires, and composing with wires relabels. -/
theorem relabel_braiding_comp {R S : Prog Series} (j : R.ports ↪ Ω) (j' : S.ports ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (z : R ⊗ S ⟶ 𝟙_ (Prog Series)) :
    relabel (testIn (tensorIn j' j fun b a hb => h a b hb.symm)) ((β_ S R).hom ≫ z).series =
      relabel (testIn (tensorIn j j' h)) z.series := by
  rw [braiding_def, wiresIso_hom, wires_comp_series, relabel_relabel]
  exact relabel_congr (by rintro ((a | b) | e) <;> rfl) _

/-- The symmetry `R ⊗ S → S ⊗ R` after a point of `R ⊗ S` exchanges the placements of the two
factors. -/
theorem relabel_comp_braiding {R S : Prog Series} (j : R.ports ↪ Ω) (j' : S.ports ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (p : 𝟙_ (Prog Series) ⟶ R ⊗ S) :
    relabel (pointIn (tensorIn j' j fun b a hb => h a b hb.symm)) (p ≫ (β_ R S).hom).series =
      relabel (pointIn (tensorIn j j' h)) p.series := by
  rw [braiding_def, wiresIso_hom, comp_wires_series, relabel_relabel]
  exact relabel_congr (by rintro (e | a | b) <;> rfl) _

/-- **The evaluation of a test at a point of the left factor is an execution** (Definition 4.9,
LOG-036): for a test `z` of `R ⊗ S` and a point `u` of `R`, the test `S ≅ I ⊗ S → R ⊗ S → I` of
`S`, read along `j'`, is `(u + z)_R`. It is the evaluation at the right factor after the
symmetry (`relabel_evalRight`, `relabel_braiding_comp`). -/
theorem relabel_evalLeft {R S : Prog Series} (j : R.ports ↪ Ω) (j' : S.ports ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (z : R ⊗ S ⟶ 𝟙_ (Prog Series)) (u : 𝟙_ (Prog Series) ⟶ R) :
    relabel (testIn j') ((λ_ S).inv ≫ u ▷ S ≫ z).series =
      execute (Set.range j)
        (relabel (pointIn j) u.series + relabel (testIn (tensorIn j j' h)) z.series) := by
  have e : (λ_ S).inv ≫ u ▷ S ≫ z = (ρ_ S).inv ≫ S ◁ u ≫ (β_ S R).hom ≫ z := by
    rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
    simp
  rw [e, relabel_evalRight j' j (fun b a hb => h a b hb.symm), relabel_braiding_comp j j' h]

/-- **The evaluation of a point at a test of the right factor is an execution** (Definition 4.9,
LOG-036): for a point `p` of `R ⊗ S` and a test `y` of `S`, the point `I → R ⊗ S → R ⊗ I ≅ R` of
`R`, read along `j`, is `(y + p)_S`. It is the evaluation at the left factor after the symmetry
(`relabel_coevalLeft`, `relabel_comp_braiding`). -/
theorem relabel_coevalRight {R S : Prog Series} (j : R.ports ↪ Ω) (j' : S.ports ↪ Ω)
    (h : ∀ a b, j a ≠ j' b) (p : 𝟙_ (Prog Series) ⟶ R ⊗ S) (y : S ⟶ 𝟙_ (Prog Series)) :
    relabel (pointIn j) (p ≫ R ◁ y ≫ (ρ_ R).hom).series =
      execute (Set.range j')
        (relabel (testIn j') y.series + relabel (pointIn (tensorIn j j' h)) p.series) := by
  have e : p ≫ R ◁ y ≫ (ρ_ R).hom = (p ≫ (β_ R S).hom) ≫ y ▷ R ≫ (λ_ R).hom := by
    rw [Category.assoc, ← BraidedCategory.braiding_naturality_right_assoc,
      braiding_tensorUnit_right]
    simp
  rw [e, relabel_coevalLeft j' j (fun b a hb => h a b hb.symm), relabel_comp_braiding j j' h]

end Prog

end Contraction.Logic
