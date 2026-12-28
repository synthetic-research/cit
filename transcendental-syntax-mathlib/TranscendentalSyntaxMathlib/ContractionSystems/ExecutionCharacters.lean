import TranscendentalSyntaxMathlib.Algebra.CharacterInvariance
import TranscendentalSyntaxMathlib.Algebra.CountsCompose
import TranscendentalSyntaxMathlib.ContractionSystems.ExecutionPolynomial

/-!
# Characters of executions

Paper I (Structure) at main c21fa109, the appendix of the proofs for Section "What a context can
see": Corollary "Characters of executions" (STR-191), in the form of the contraction systems in
which `TranscendentalSyntaxMathlib/ContractionSystems/ExecutionPolynomial.lean` states Theorem
"Execution is a polynomial functor" (STR-095): for every contraction system that satisfies (C2),
every selection `σ` and every groupoid `X` over `R_k` with degrees at least `1` and finitely many
classes of each degree.

* `IndexedFamily.Hom.pathAlong` and `IndexedFamily.Hom.aroundCycle`: for an endomorphism `(φ, g)`
  of a family, the composite `g_{v_n} ⋯ g_{v_1}` along `v_1 = v` and `v_{i+1} = φ(v_i)`, and the
  automorphism `g_{v_l} ⋯ g_{v_1}` of `x_v` around the cycle `(v_1 ⋯ v_l)` of `φ` through `v`.
* `finite_classes_executionPolynomial` and `locallyFinite_executionPolynomial`: **the polynomial
  of execution `P_σ` is locally finite**. A shape has finitely many automorphisms, since
  `Int_σ(R_k)` has finite hom-sets, and at least one instance, since its instances are connected.
  For a family `(L_1, …, L_n)` of configurations, a shape whose instances carry, through a
  bijection with `{1, …, n}`, configurations with a morphism to the `L_i` has its pairs and marks
  moved along these morphisms to the family `(L_i)_i` (`Marked.transport`, where the paper
  uses Lemma "Transport"). There they are a set of pairs of finitely many positions and marks
  bounded by those of `σ`, so finitely many; and two shapes with the same moved pairs and marks
  are isomorphic (`Marked.homOfTransport`). So these shapes lie in finitely many classes.
* `leavesEquiv_executionPolynomial`, `input_map_liftTo_executionPolynomial`,
  `inputPath_executionPolynomial` and `holonomy_executionPolynomial`: the leaves of a shape are its
  instances, `(φ, g)_* = φ` and the input of the lift `(φ, g)_v` is `g_v`, so **the holonomy of
  `(φ, g)` around a cycle `(v_1 ⋯ v_l)` of `φ` is `g_{v_l} ⋯ g_{v_1}`**.
* `cycleCharacterSeries` and `cyclesSeries_executionPolynomial`: the series
  `χ_X(K_{v_1}; g_{v_l} ⋯ g_{v_1})(z^l)` of a cycle, and the product of Theorem "Counts compose"
  over the cycles of an automorphism of a shape, read with `φ` and `g`.
* `charactersOfExecutions`: **Characters of executions**. `Int_σ(X)` has finitely many classes of
  each degree and degrees at least `1`, and for every configuration `L`, every `y ∈ Aut(L)` and
  every degree `d`, read in `ℚ`, the coefficient of `z^d` in `χ_{Int_σ(X)}(L; y)` is
  `|C(y)| ∑_Γ |Aut(Γ)|⁻¹ ∑_{(φ, g)} ∏_{(v_1 ⋯ v_l)} χ_X(K_{v_1}; g_{v_l} ⋯ g_{v_1})(z^l)`.

Readings of the paper's text, besides those of `ExecutionPolynomial.lean` in this folder and of
`TranscendentalSyntaxMathlib/Algebra/CountsCompose.lean`:
* `R_c` is read as `R_k` of a contraction system that satisfies (C2), and the selection `(A, R)`
  as any selection `σ`; at `σ = symbolSelection R A` the theorem is the corollary for
  `Int_{A,R}(X)`. The groupoids over `R_k` have finite hom-sets.
* The configuration `K` of the corollary is named `L`, since `K` names the contraction system;
  `K_{v_1}`, the labelled list of the instance `v_1`, is the configuration at `v_1`.
* "With degrees, finite in each degree" is read as in Theorem "Counts compose": degrees at least
  `1` and finitely many classes of each degree, the finitely many automorphisms of each object
  coming with the finite hom-sets. "`Int_{A,R}(X)` is finite in each degree" is read the same way,
  its hom-sets being finite.
* "`Γ` runs over one interaction in each class of `Sh_{A,R}` with `res(Γ) ∼ K`": the sum runs over
  the classes `κ` of shapes, the class counting when there is a morphism from `L` to the residual
  of a chosen shape `B κ`; the identity holds for every choice of these shapes, and the sum has
  finitely many nonzero terms, which is proved. "`(φ, g)` over the automorphisms of `Γ` that lie
  over the class of `y`" is `GroupoidPolynomial.LiesOver` for `P_σ`, as in Theorem "Counts
  compose". The cycles of `φ` are the cycles of `(φ, g)_* = φ` (`GroupoidPolynomial.Cycles`), each
  written from the instance `γ.out` that Lean chooses in it, the series of a cycle not depending on
  that choice (`GroupoidPolynomial.characterSeries_holonomy_of_sameCycle`). The identity is read
  coefficientwise, in `ℚ`.
* By hand remain the stellar form, for `R_c` and the executions of Paper I's programmes, through
  Lemma "The stellar reading", and the last sentence of the corollary, on `X_A` and `X^cp_A` for a
  programme `X`, as for Corollary "Executions as values".

The proof is the paper's, except in one step of local finiteness (see the end of this paragraph).
It goes through local finiteness, the holonomy around a cycle, Theorem "Counts compose"
(`GroupoidPolynomial.countsCompose`) for `P_σ(X)`, and Theorem "Execution is a polynomial functor"
(`polyExtToInt_isEquivalence`, `polyExtToInt_keeps`) with Lemma `lem:character-invariance`(1)
(STR-190, `GroupoidOver.characterSeries_eq_of_isEquivalence`), which carry the identity to
`Int_σ(X)`. The classes of `P_σ(X)` of each degree go onto those of `Int_σ(X)`, since `Φ_X` is
surjective on objects and keeps degrees (`polyExtToInt_surjective`). For local finiteness, where
the paper forms, by Lemma "Transport", the shape with the instances `1, …, m` carrying the
`L_i`, determined by its links, Lean counts the moved pairs and marks, as above.

The package declarations used are `IndexedFamily` with its fields `Index` and `member`, and its
morphisms with their fields `perm` and `map`
(`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`); `IndexedFamily.FamConnected`
(`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`); `GroupoidPolynomial` with its
fields `Shape`, `leaves` and `input`, `GroupoidPolynomial.leaf`, `GroupoidPolynomial.liftTo` and
`GroupoidPolynomial.leavesEquiv` (`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`);
`GroupoidPolynomial.Extension.over`
(`TranscendentalSyntaxMathlib/Algebra/PolynomialExtensions.lean`);
`GroupoidPolynomial.LocallyFinite` with its fields `finite_aut`, `nonempty_leaves` and
`finite_classes` (`TranscendentalSyntaxMathlib/Algebra/ExtensionShapes.lean`);
`GroupoidPolynomial.LiesOver` (`TranscendentalSyntaxMathlib/Algebra/ExtensionInertia.lean`);
`GroupoidPolynomial.inputPath`, `GroupoidPolynomial.holonomy`,
`GroupoidPolynomial.holonomy_hom_eq_inputPath` and `GroupoidPolynomial.Cycles`
(`TranscendentalSyntaxMathlib/Algebra/Holonomy.lean`); `GroupoidPolynomial.cyclesSeries`,
`GroupoidPolynomial.Cycles.characterSeries_eq` and `GroupoidPolynomial.Cycles.length_eq`
(`TranscendentalSyntaxMathlib/Algebra/CycleDecorations.lean`); `expand_congr`
(`TranscendentalSyntaxMathlib/Algebra/CardinalityProducts.lean`);
`GroupoidPolynomial.countsCompose` (`TranscendentalSyntaxMathlib/Algebra/CountsCompose.lean`);
`GroupoidOver.characterSeries_eq_of_isEquivalence`
(`TranscendentalSyntaxMathlib/Algebra/CharacterInvariance.lean`); `GroupoidOver.characterSeries`
(`TranscendentalSyntaxMathlib/Algebra/Characters.lean`); `IsoClasses`, `isoClass`,
`isoClass_eq_iff`, `isoClass_out` and `nonempty_hom_out`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); `GroupoidOver` with its fields `proj`
and `degree` and `degree_eq_of_hom`, `GroupoidOver.Bundled` with its fields `Obj`, `finiteHom` and
`over`, `MapOver` with its field `functor` and `MapOver.Keeps` with its field `degree`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `Selection` with its field `marks`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `ContractionSystem`,
`ContractionSystem.Natural`, `ContractionSystem.GroupoidOver`, `Configurations`,
`ConfigurationHom.toEquiv`, `id_toEquiv` and `comp_toEquiv`
(`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`); `Marked`
with its fields `y`, `N`, `c`, `le_marks` and `eq_zero`, `Marked.ext`, its morphisms with their
field `base`, and `pairTypes`
(`TranscendentalSyntaxMathlib/ContractionSystems/MarkedMatchings.lean`);
`Family`, `fam`, `Execution` with its fields `toMarked` and `connected`, and `int`
(`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`); `configurationsOver`
(`TranscendentalSyntaxMathlib/ContractionSystems/Multiplicities.lean`); and
`IndexedFamily.Hom.mapTo_self`, `Marked.transport`, `Marked.homOfTransport`, `executionPolynomial`,
`polyExtToInt`, `polyExtToInt_surjective`, `polyExtToInt_isEquivalence` and `polyExtToInt_keeps`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExecutionPolynomial.lean`). No core declaration is
used.
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace IndexedFamily

namespace Hom

variable {Y : Type*} [Groupoid Y] {F : IndexedFamily Y}

/-- The composite `g_{v_n} ⋯ g_{v_1} : x_v → x_{φⁿ(v)}` of the morphisms of an endomorphism
`(φ, g)` of a family along the indices `v_1 = v` and `v_{i+1} = φ(v_i)`; in diagrammatic order,
`g_{v_1} ≫ ⋯ ≫ g_{v_n}`. -/
def pathAlong (f : F ⟶ F) : (n : ℕ) → (v : F.Index) → (F.member v ⟶ F.member (f.perm^[n] v))
  | 0, _ => 𝟙 _
  | n + 1, v => f.map v ≫ pathAlong f n (f.perm v)

/-- The automorphism `g_{v_l} ⋯ g_{v_1}` of `x_v` of an endomorphism `(φ, g)` of a family, around
the cycle `(v_1 ⋯ v_l)` of `φ` through `v_1 = v`, with `φ(v_i) = v_{i+1}`: the composite of the
morphisms along the cycle, whose length `l` is Mathlib's least period of `v` under `φ`. -/
noncomputable def aroundCycle (f : F ⟶ F) (v : F.Index) : Aut (F.member v) :=
  Aut.of (asIso (pathAlong f (Function.minimalPeriod f.perm v) v ≫
    eqToHom (congrArg F.member Function.iterate_minimalPeriod)))

end Hom

end IndexedFamily

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

/-- The morphism of `Y` of an `eqToHom` of `E_σ(Y)`. -/
theorem Marked.eqToHom_base {σ : Selection ℕ Ty} {Y : GroupoidOver.{u, v, w, w', x, x'} K}
    {z z' : K.Marked σ Y} (h : z = z') : (eqToHom h).base = eqToHom (congrArg Marked.y h) := by
  subst h
  rfl

/-! ## The polynomial of execution is locally finite -/

section LocallyFinite

variable (h2 : K.Natural) (σ : Selection ℕ Ty)

/-- For a family `(L_1, …, L_n)` of configurations, the shapes of `P_σ` whose instances carry,
through a bijection with `{1, …, n}`, configurations with a morphism to the `L_i` lie in finitely
many classes: the pairs and marks of such a shape, moved along these morphisms to the family
`(L_i)_i`, are finitely many, and two shapes with the same moved pairs and marks are isomorphic.
-/
theorem finite_classes_executionPolynomial (n : ℕ) (L : Fin n → K.Configurations) :
    {κ : IsoClasses (executionPolynomial h2 σ).Shape | ∃ b, isoClass b = κ ∧
      ∃ e : (executionPolynomial h2 σ).leaves.obj b ≃ Fin n, ∀ s,
        Nonempty ((executionPolynomial h2 σ).input.obj ((executionPolynomial h2 σ).leaf b s) ⟶
          L (e s))}.Finite := by
  classical
  -- the family `(L_i)_i`, indexed in the universe of the positions
  let FL : Family (configurationsOver K) := ⟨ULift.{u} (Fin n), fun i => L i.down⟩
  set S := {κ : IsoClasses (executionPolynomial h2 σ).Shape | ∃ b, isoClass b = κ ∧
      ∃ e : (executionPolynomial h2 σ).leaves.obj b ≃ Fin n, ∀ s,
        Nonempty ((executionPolynomial h2 σ).input.obj ((executionPolynomial h2 σ).leaf b s) ⟶
          L (e s))} with hS
  -- a shape in each class of `S`, with a morphism of families to `(L_i)_i`
  have hex : ∀ κ : S, ∃ b : Execution σ (configurationsOver K), isoClass b = κ.1 ∧
      Nonempty (b.toMarked.y ⟶ FL) := by
    rintro ⟨κ, b, hb, e, f⟩
    exact ⟨b, hb, ⟨⟨e.trans Equiv.ulift.symm, fun s => (f s).some⟩⟩⟩
  choose B hB hφ using hex
  -- its pairs and marks, moved along that morphism to `(L_i)_i`
  let z : S → K.Marked σ (fam (configurationsOver K)) := fun κ =>
    Marked.transport (Y' := fam (configurationsOver K)) h2 (B κ).toMarked FL
      ((fam (configurationsOver K)).over.proj.map (hφ κ).some)
  let M : Sym2 ((fam (configurationsOver K)).over.proj.obj FL).S → ℕ := fun t =>
    σ.marks (K.pairTypes ((fam (configurationsOver K)).over.proj.obj FL).C t)
  have hM : ∀ κ t, (z κ).c t ≤ M t := fun κ t => by
    by_cases ht : t ∈ (z κ).N
    · exact (z κ).le_marks t ht
    · rw [(z κ).eq_zero t ht]
      exact Nat.zero_le _
  -- the marks bounded by `M` are finitely many
  let T := {c : Sym2 ((fam (configurationsOver K)).over.proj.obj FL).S → ℕ // ∀ t, c t ≤ M t}
  have : Finite T :=
    Finite.of_injective (fun c t => (⟨c.1 t, Nat.lt_succ_of_le (c.2 t)⟩ : Fin (M t + 1)))
      fun c c' h => Subtype.ext (funext fun t => congrArg Fin.val (congrFun h t))
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (β := Finset (Sym2 ((fam (configurationsOver K)).over.proj.obj FL).S) × T)
    (fun κ : S => ((z κ).N, ⟨(z κ).c, hM κ⟩)) ?_)
  intro κ₁ κ₂ h
  obtain ⟨hN, hc⟩ := Prod.mk.inj h
  have hz : z κ₁ = z κ₂ :=
    Marked.ext rfl (heq_of_eq hN) (heq_of_eq (congrArg Subtype.val hc))
  have hk : (eqToHom hz).base = 𝟙 FL := (Marked.eqToHom_base hz).trans (eqToHom_refl _ _)
  have k : B κ₁ ⟶ B κ₂ :=
    Marked.homOfTransport h2 ((fam (configurationsOver K)).over.proj.map (hφ κ₁).some)
      ((fam (configurationsOver K)).over.proj.map (hφ κ₂).some)
      ((hφ κ₁).some ≫ Groupoid.inv (hφ κ₂).some) (eqToHom hz) fun r => by
        rw [hk, (fam (configurationsOver K)).over.proj.map_id, id_toEquiv, Equiv.refl_apply,
          ← Equiv.trans_apply, ← comp_toEquiv, ← (fam (configurationsOver K)).over.proj.map_comp,
          Category.assoc, Groupoid.inv_comp, Category.comp_id]
  exact Subtype.ext ((hB κ₁).symm.trans ((isoClass_eq_iff.2 ⟨k⟩).trans (hB κ₂)))

/-- **The polynomial of execution `P_σ` is locally finite** (the proof of Corollary "Characters
of executions"): a shape has finitely many automorphisms, since `Int_σ(R_k)` has finite hom-sets,
and at least one instance, since its instances are connected, and the shapes whose instances
carry configurations isomorphic to those of a family `(L_1, …, L_n)` lie in finitely many classes
(`finite_classes_executionPolynomial`). -/
theorem locallyFinite_executionPolynomial : (executionPolynomial h2 σ).LocallyFinite where
  finite_aut b := (int h2 σ (configurationsOver K)).finiteHom b b
  nonempty_leaves b := b.connected.1
  finite_classes := finite_classes_executionPolynomial h2 σ

end LocallyFinite

/-! ## The holonomy of an automorphism of a shape -/

section Holonomy

variable {h2 : K.Natural} {σ : Selection ℕ Ty} {b : Execution σ (configurationsOver K)}

/-- The leaves of a shape are its instances, and `(φ, g)` moves them by `φ`: `(φ, g)_* = φ`. -/
theorem leavesEquiv_executionPolynomial (β : b ⟶ b) :
    ⇑((executionPolynomial h2 σ).leavesEquiv β) = ⇑(Marked.Hom.base β).perm :=
  rfl

/-- The input of the lift `(φ, g)_v` of `(φ, g)` at the instance `v` is `g_v`. -/
theorem input_map_liftTo_executionPolynomial (β : b ⟶ b) (v : b.toMarked.y.Index) :
    (executionPolynomial h2 σ).input.map ((executionPolynomial h2 σ).liftTo β (s := v) rfl) =
      (Marked.Hom.base β).map v :=
  IndexedFamily.Hom.mapTo_self _ _ rfl

/-- The composite of the inputs of the lifts of `(φ, g)` along `v_1 = v`, `v_{i+1} = φ(v_i)` is
`g_{v_n} ⋯ g_{v_1}`. -/
theorem inputPath_executionPolynomial (β : b ⟶ b) :
    ∀ (n : ℕ) (v : b.toMarked.y.Index),
      (executionPolynomial h2 σ).inputPath β n v = (Marked.Hom.base β).pathAlong n v
  | 0, _ => rfl
  | n + 1, v => by
    rw [GroupoidPolynomial.inputPath, input_map_liftTo_executionPolynomial,
      inputPath_executionPolynomial β n]
    rfl

/-- **The holonomy of `(φ, g)` around a cycle `(v_1 ⋯ v_l)` of `φ` is `g_{v_l} ⋯ g_{v_1}`** (the
proof of Corollary "Characters of executions"), starting at `v_1 = v`. -/
theorem holonomy_executionPolynomial (β : b ⟶ b) (v : b.toMarked.y.Index) :
    (executionPolynomial h2 σ).holonomy β v = (Marked.Hom.base β).aroundCycle v :=
  Aut.ext (Iso.ext (by
    rw [GroupoidPolynomial.holonomy_hom_eq_inputPath, inputPath_executionPolynomial]
    rfl))

variable (X : GroupoidOver.{u, v, w, w', x, x'} K)

/-- The series `χ_X(K_v; g_{v_l} ⋯ g_{v_1})(z^l)` of the cycle `(v_1 ⋯ v_l)` of `φ` through
`v_1 = v`, for an endomorphism `(φ, g)` of a family of configurations: `K_v` is the configuration
at `v`, `l` the length of the cycle, and `f(z^l)` is Mathlib's `PowerSeries.expand l f`, which
needs a ring: the series is read in `ℚ`. -/
noncomputable def cycleCharacterSeries {F : Family (configurationsOver K)} (f : F ⟶ F)
    (v : F.Index) : PowerSeries ℚ :=
  PowerSeries.expand (Function.minimalPeriod f.perm v)
    (Function.minimalPeriod_pos_of_mem_periodicPts (f.perm.injective.mem_periodicPts v)).ne'
    (PowerSeries.map (Nat.castRingHom ℚ) (X.over.characterSeries (F.member v) (f.aroundCycle v)))

/-- The product of Theorem "Counts compose" over the cycles of an automorphism `(φ, g)` of a
shape, read with `φ` and `g`: `∏_{(v_1 ⋯ v_l)} χ_X(K_{v_1}; g_{v_l} ⋯ g_{v_1})(z^l)`, each cycle
written from its instance `γ.out`. -/
theorem cyclesSeries_executionPolynomial (β : b ⟶ b) :
    GroupoidPolynomial.cyclesSeries (F := executionPolynomial h2 σ) X.over β =
      ∏ᶠ γ : (executionPolynomial h2 σ).Cycles β,
        cycleCharacterSeries X (Marked.Hom.base β) γ.out := by
  unfold GroupoidPolynomial.cyclesSeries
  refine finprod_congr fun γ => ?_
  rw [GroupoidPolynomial.Cycles.characterSeries_eq, holonomy_executionPolynomial]
  exact expand_congr (GroupoidPolynomial.Cycles.length_eq γ) _ _ _

end Holonomy

/-! ## Characters of executions -/

variable (h2 : K.Natural) (σ : Selection ℕ Ty) (X : GroupoidOver.{u, v, w, w', x, x'} K)

/-- **Characters of executions** (Paper I, Corollary "Characters of executions", STR-191), in the
form of the contraction systems: for a contraction system with (C2), a selection `σ` and a
groupoid `X` over `R_k` with degrees at least `1` and finitely many classes of each degree,
`Int_σ(X)` has finitely many classes of each degree and degrees at least `1`, and, for every
configuration `L`, every `y ∈ Aut(L)` and every degree `d`, read in `ℚ`, the coefficient of `z^d`
in `χ_{Int_σ(X)}(L; y)` is
`|C(y)| ∑_Γ |Aut(Γ)|⁻¹ ∑_{(φ, g)} ∏_{(v_1 ⋯ v_l)} χ_X(K_{v_1}; g_{v_l} ⋯ g_{v_1})(z^l)`, where
`Γ = B κ` runs over the shape chosen in each class `κ` of shapes with a morphism from `L` to its
residual, `(φ, g)` over the automorphisms of `Γ` that lie over the class of `y` and
`(v_1 ⋯ v_l)` over the cycles of `φ`; the sum over the classes has finitely many nonzero terms.
At `σ = symbolSelection R A` this is the corollary for `Int_{A,R}(X)`. -/
theorem charactersOfExecutions
    (hX : ∀ n, {κ : IsoClasses X.Obj | X.over.degree κ.out = n}.Finite)
    (h1 : ∀ x, 1 ≤ X.over.degree x)
    (B : IsoClasses (Execution σ (configurationsOver K)) → Execution σ (configurationsOver K))
    (hB : ∀ κ, isoClass (B κ) = κ) :
    ((∀ d, {κ : IsoClasses (Execution σ X) | (int h2 σ X).over.degree κ.out = d}.Finite) ∧
      ∀ Γ : Execution σ X, 1 ≤ (int h2 σ X).over.degree Γ) ∧
    ∀ (L : K.Configurations) (y : Aut L) (d : ℕ),
      (Function.support fun κ => (Nat.card (B κ ⟶ B κ) : ℚ)⁻¹ *
        ∑ᶠ (β : B κ ⟶ B κ) (_ : GroupoidPolynomial.LiesOver (F := executionPolynomial h2 σ) β y),
          PowerSeries.coeff d (∏ᶠ γ : (executionPolynomial h2 σ).Cycles β,
            cycleCharacterSeries X (Marked.Hom.base β) γ.out)).Finite ∧
      ((PowerSeries.coeff d ((int h2 σ X).over.characterSeries L y) : ℕ) : ℚ) =
        Nat.card (Subgroup.centralizer {y}) *
          ∑ᶠ (κ : IsoClasses (Execution σ (configurationsOver K)))
          (_ : Nonempty (L ⟶ (int h2 σ (configurationsOver K)).over.proj.obj (B κ))),
          (Nat.card (B κ ⟶ B κ) : ℚ)⁻¹ * ∑ᶠ (β : B κ ⟶ B κ)
            (_ : GroupoidPolynomial.LiesOver (F := executionPolynomial h2 σ) β y),
            PowerSeries.coeff d (∏ᶠ γ : (executionPolynomial h2 σ).Cycles β,
              cycleCharacterSeries X (Marked.Hom.base β) γ.out) := by
  classical
  obtain ⟨⟨-, hcls, hdeg⟩, hform⟩ := GroupoidPolynomial.countsCompose
    (executionPolynomial h2 σ) X.over (locallyFinite_executionPolynomial h2 σ) hX h1 B hB
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := σ) (X := X)
  have hchar : (GroupoidPolynomial.Extension.over (executionPolynomial h2 σ) X.over).characterSeries
      = (int h2 σ X).over.characterSeries :=
    GroupoidOver.characterSeries_eq_of_isEquivalence (polyExtToInt h2 σ X)
      polyExtToInt_keeps.degree
  refine ⟨⟨fun d => ?_, fun Γ => ?_⟩, fun L y d => ?_⟩
  · refine ((hcls d).image fun κ => isoClass ((polyExtToInt h2 σ X).functor.obj κ.out)).subset ?_
    intro κ' hκ'
    obtain ⟨e, he⟩ := polyExtToInt_surjective (h2 := h2) (σ := σ) (X := X) κ'.out
    refine ⟨isoClass e, ?_, ?_⟩
    · refine ((GroupoidPolynomial.Extension.over (executionPolynomial h2 σ)
        X.over).degree_eq_of_hom (nonempty_hom_out e).some).symm.trans
        ((polyExtToInt_keeps.degree e).symm.trans ?_)
      rw [he]
      exact hκ'
    · show isoClass ((polyExtToInt h2 σ X).functor.obj (isoClass e).out) = κ'
      rw [← isoClass_out κ', ← he]
      exact isoClass_eq_iff.2 ⟨(polyExtToInt h2 σ X).functor.map (nonempty_hom_out e).some⟩
  · obtain ⟨e, rfl⟩ := polyExtToInt_surjective (h2 := h2) (σ := σ) (X := X) Γ
    exact (hdeg e).trans_eq (polyExtToInt_keeps.degree e).symm
  · obtain ⟨hsupp, heq⟩ := hform L y d
    simp only [cyclesSeries_executionPolynomial X] at hsupp heq
    refine ⟨hsupp, ?_⟩
    rw [← hchar]
    exact heq

end ContractionSystem

end Contraction
