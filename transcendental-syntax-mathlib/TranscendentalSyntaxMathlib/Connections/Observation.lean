import TranscendentalSyntaxMathlib.Connections.ProgTypes

/-!
# Observation of scalars

Paper III (Logic) at main bf83d994, Section 3: Proposition 3.12(1) (three classes of foci,
LOG-025), Proposition 3.13 (observational equivalence of scalars, LOG-026) and Proposition
3.14(3) (closed predicates at the five foci, LOG-027), with Proposition 3.14(1) for the
interface `I`.

Each statement is proved first for the scalars of a category with a focus, or of a commutative
monoid, with the facts about the scalars that it uses as hypotheses, and then for `Prog` over any
model of the rules of execution (`Prog.scalar_comp_comm` gives commuting scalars).

**Proposition 3.12(1).** A focus that accepts a scalar `z` that absorbs every scalar absorbs it
(`MonoidFocus.mem_absorbed_of_absorbing`, `Focus.mem_absorbed_of_absorbing`). So, when `z` is not
`ζ`, a focus that is not absorbing rejects `z` and satisfies (U0)
(`MonoidFocus.not_and_satisfiesU0_of_not_isAbsorbing`, `Focus.not_and_satisfiesU0_of_not_isAbsorbing`,
`Prog.not_and_satisfiesU0_of_not_isAbsorbing`). The hypothesis `z ≠ ζ` is needed: an absorbing
`z` is `ζ` exactly when every scalar is `ζ` (`MonoidFocus.eq_zero_iff_of_absorbing`), and in the
one-point model of the rules the focus `true` is not absorbing and accepts its absorbing scalar
(`Prog.onePoint_counterexample`). The paper's series give `z ≠ ζ` by Lemma 2.13(1), as
`[ ] ≠ ζ`.

**Proposition 3.13**, for any category with a focus: observational equivalence
(`Focus.ObsEquiv`, two points with the same polar) is kept by morphisms
(`Focus.ObsEquiv.comp`, item 1); on `I` it is equality of the predicates `t ↦ q(u + t)`
(`Focus.obsEquiv_iff_forall`), and it is the largest congruence of `q`
(`Focus.isCongruence_obsEquiv`, `Focus.IsCongruence.obsEquiv`, item 2); the fatal scalars form
one class, which absorbs every class (`Focus.obsEquiv_of_mem_fatal`,
`Focus.mem_fatal_of_obsEquiv`, `Focus.obsEquiv_comp_of_mem_fatal`), and it is the class whose
closure is `true` (`Focus.closure_singleton_of_mem_fatal`, `Focus.mem_fatal_of_closure_eq_univ`,
item 3). No commutativity of the scalars and no (U0) is used.

**Proposition 3.14(3)**, on the scalars of a category with commuting scalars that are
zero-sum-free and nontrivial: at a focus that rejects `ζ` and is not absorbing, the closed
predicates `{ζ}` and `q` on `I` have the join `true` (`Focus.closure_union_eq_univ`), and their
union is not closed, on the points or on the tests (`Focus.not_isClosed_union`,
`Focus.not_isTestClosed_union`; for `Prog`, `Prog.not_isClosed_union`). On `I` with commuting
scalars the two polars are one (`Focus.polar_eq_testPolar_of_comm`), so the closed predicates on
the points and on the tests of `I` are the same (`Focus.isClosed_iff_isTestClosed_of_comm`), the
first claim of Proposition 3.14(2).

It uses `Contraction.Logic.Focus` with its polars, `Focus.absorbed`, `Focus.fatal`,
`Focus.IsAbsorbing`, `Focus.SatisfiesU0`, `Focus.tfae_of_absorbing`,
`MonoidFocus.tfae_of_absorbing` and the lemmas of Proposition 3.10 (`Types/`), and `Prog`,
`Prog.scalar_comp_comm`, `Prog.onePoint_scalar_eq_id`, `ExecutionRules.onePoint` and
`Prog.comp_absorbing` (`ExecutionRules/`, `Connections/ProgTypes.lean`); of the core, `Prog` uses
`TranscendentalSyntax.Sign`.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Set

universe v u

/-! ### Proposition 3.12(1) in a commutative monoid -/

namespace MonoidFocus

variable {M : Type*} [AddCommMonoid M] (q : MonoidFocus M)

/-- An element `z` that absorbs every element is `0` exactly when the monoid is trivial. -/
theorem eq_zero_iff_of_absorbing {z : M} (hz : ∀ s, z + s = z) : z = 0 ↔ ∀ s : M, s = 0 :=
  ⟨fun h s => calc s = 0 + s := (zero_add s).symm
      _ = z + s := by rw [h]
      _ = z := hz s
      _ = 0 := h, fun h => h z⟩

/-- **Proposition 3.12(1)** (Paper III (Logic) at main bf83d994, LOG-025), in a commutative monoid
with an element `z` that absorbs every element: a focus that accepts `z` absorbs it. -/
theorem mem_absorbed_of_absorbing {z : M} (hz : ∀ s, z + s = z) (hqz : q z) :
    z ∈ q.absorbed := fun s _ => by rwa [add_comm, hz]

/-- **Proposition 3.12(1)**: if `z ≠ 0` absorbs every element, a focus that is not absorbing
rejects `z` and satisfies (U0). -/
theorem not_and_satisfiesU0_of_not_isAbsorbing {z : M} (hz : ∀ s, z + s = z) (hz0 : z ≠ 0)
    (h : ¬ q.IsAbsorbing) : ¬ q z ∧ q.SatisfiesU0 := by
  have hqz : ¬ q z := fun hqz => h ⟨z, q.mem_absorbed_of_absorbing hz hqz, hz0⟩
  exact ⟨hqz, ((q.tfae_of_absorbing hz).out 1 4).1 hqz⟩

end MonoidFocus

/-! ### On the scalars of a category -/

namespace Focus

variable {C : Type u} [Category.{v} C] {I : C}

section Absorbing

variable (q : Focus I I)

/-- `ζ` is absorbed by every focus, so a focus absorbs only `ζ` exactly when it is not
absorbing. -/
theorem absorbed_eq_singleton_iff : q.absorbed = {𝟙 I} ↔ ¬ q.IsAbsorbing := by
  refine ⟨fun h ⟨c, hc, hc1⟩ => hc1 (by rw [h] at hc; exact hc), fun h => ?_⟩
  ext c
  refine ⟨fun hc => by_contra fun hc1 => h ⟨c, hc, hc1⟩, fun hc => ?_⟩
  rw [mem_singleton_iff.1 hc]
  exact q.id_mem_absorbed

/-- **Proposition 3.12(1)** (Paper III (Logic) at main bf83d994, LOG-025) on the scalars of a
category: a focus that accepts a scalar `z` with `s ≫ z = z` for every `s` absorbs it. -/
theorem mem_absorbed_of_absorbing {z : I ⟶ I} (hz' : ∀ s, s ≫ z = z) (hqz : q z) :
    z ∈ q.absorbed := fun s _ => by rwa [hz']

/-- **Proposition 3.12(1)**: if a scalar `z ≠ ζ` absorbs on both sides, a focus that is not
absorbing rejects `z` and satisfies (U0). -/
theorem not_and_satisfiesU0_of_not_isAbsorbing {z : I ⟶ I} (hz : ∀ s, z ≫ s = z)
    (hz' : ∀ s, s ≫ z = z) (hz1 : z ≠ 𝟙 I) (h : ¬ q.IsAbsorbing) : ¬ q z ∧ q.SatisfiesU0 := by
  have hqz : ¬ q z := fun hqz => h ⟨z, q.mem_absorbed_of_absorbing hz' hqz, hz1⟩
  exact ⟨hqz, ((q.tfae_of_absorbing hz hz').out 1 4).1 hqz⟩

/-- Fatal scalars form a right ideal: `w + c` is fatal when `w` is (Proposition 3.9(1) on the
scalars of a category). -/
theorem comp_mem_fatal {w : I ⟶ I} (hw : w ∈ q.fatal) (c : I ⟶ I) : w ≫ c ∈ q.fatal :=
  fun t => by rw [Category.assoc]; exact hw _

end Absorbing

/-! ### Proposition 3.13: observational equivalence -/

section ObsEquiv

variable {K : C} (q : Focus I K)

/-- Two points `u` and `u'` of `R` are *observationally equivalent* (before Proposition 3.13,
LOG-026) when they pass the same tests: `pol{u} = pol{u'}`. -/
def ObsEquiv {R : C} (u u' : I ⟶ R) : Prop := q.polar {u} = q.polar {u'}

/-- Observational equivalence is an equivalence relation. -/
theorem obsEquiv_equivalence (R : C) : Equivalence (q.ObsEquiv (R := R)) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Two points are observationally equivalent exactly when their closures agree (Lemma 3.4(2)
and (4), LOG-017). -/
theorem obsEquiv_iff_closure {R : C} {u u' : I ⟶ R} :
    q.ObsEquiv u u' ↔ q.closure {u} = q.closure {u'} := by
  refine ⟨fun h => by rw [closure_eq_testPolar, closure_eq_testPolar, h], fun h => ?_⟩
  rw [ObsEquiv, ← q.polar_closure {u}, h, q.polar_closure]

/-- **Proposition 3.13(1)** (Paper III (Logic) at main bf83d994, LOG-026): morphisms keep
observational equivalence: if `u ~ u'`, then `f ∘ u ~ f ∘ u'`. -/
theorem ObsEquiv.comp {R S : C} {u u' : I ⟶ R} (h : q.ObsEquiv u u') (f : R ⟶ S) :
    q.ObsEquiv (u ≫ f) (u' ≫ f) := by
  ext y
  have := congrArg (f ≫ y ∈ ·) h
  simpa [mem_polar, Category.assoc] using this

end ObsEquiv

section OnI

variable (q : Focus I I)

/-- **Proposition 3.13(2)** (LOG-026): on `I`, `u ~ u'` exactly when `q(u + t)` and `q(u' + t)`
agree for every scalar `t`. -/
theorem obsEquiv_iff_forall {u u' : I ⟶ I} :
    q.ObsEquiv u u' ↔ ∀ t, (q (u ≫ t) ↔ q (u' ≫ t)) := by
  simp only [ObsEquiv, Set.ext_iff, mem_polar, mem_singleton_iff, forall_eq]

/-- A *congruence* of `q` on the scalars: an equivalence relation that adding a scalar keeps, and
of which `q` is a union of classes. -/
def IsCongruence (r : (I ⟶ I) → (I ⟶ I) → Prop) : Prop :=
  Equivalence r ∧ (∀ a b c, r a b → r (a ≫ c) (b ≫ c)) ∧ ∀ a b, r a b → (q a ↔ q b)

/-- **Proposition 3.13(2)**: observational equivalence on `I` is a congruence of `q`. -/
theorem isCongruence_obsEquiv : q.IsCongruence q.ObsEquiv :=
  ⟨q.obsEquiv_equivalence I, fun _ _ c h => h.comp q c, fun a b h => by
    simpa using (q.obsEquiv_iff_forall.1 h) (𝟙 I)⟩

/-- **Proposition 3.13(2)**: observational equivalence on `I` is the largest congruence of `q`,
its syntactic congruence: every congruence of `q` refines it. -/
theorem IsCongruence.obsEquiv {r : (I ⟶ I) → (I ⟶ I) → Prop} (hr : q.IsCongruence r)
    {a b : I ⟶ I} (h : r a b) : q.ObsEquiv a b :=
  q.obsEquiv_iff_forall.2 fun t => hr.2.2 _ _ (hr.2.1 a b t h)

/-- **Proposition 3.13(3)** (LOG-026): any two fatal scalars are observationally equivalent. -/
theorem obsEquiv_of_mem_fatal {w w' : I ⟶ I} (hw : w ∈ q.fatal) (hw' : w' ∈ q.fatal) :
    q.ObsEquiv w w' := by
  rw [ObsEquiv, q.mem_fatal_iff_polar.1 hw, q.mem_fatal_iff_polar.1 hw']

/-- **Proposition 3.13(3)**: a scalar observationally equivalent to a fatal one is fatal, so the
fatal scalars, if there are any, form one class. -/
theorem mem_fatal_of_obsEquiv {w w' : I ⟶ I} (hw : w ∈ q.fatal) (h : q.ObsEquiv w w') :
    w' ∈ q.fatal :=
  q.mem_fatal_iff_polar.2 (h ▸ q.mem_fatal_iff_polar.1 hw)

/-- **Proposition 3.13(3)**: the fatal class absorbs every class: `w + c ~ w` for every scalar `c`
and fatal `w`. -/
theorem obsEquiv_comp_of_mem_fatal {w : I ⟶ I} (hw : w ∈ q.fatal) (c : I ⟶ I) :
    q.ObsEquiv (w ≫ c) w :=
  q.obsEquiv_of_mem_fatal (q.comp_mem_fatal hw c) hw

/-- **Proposition 3.13(3)**: the closure of a fatal scalar is `true`. -/
theorem closure_singleton_of_mem_fatal {w : I ⟶ I} (hw : w ∈ q.fatal) :
    q.closure {w} = univ := by
  rw [closure_eq_testPolar, q.mem_fatal_iff_polar.1 hw, testPolar_empty]

/-- **Proposition 3.13(3)**, strengthened: if some scalar `w₀` is fatal, a scalar whose closure is
`true` is fatal, as `w₀` lies in its closure. Neither (U0) nor commutativity is used. -/
theorem mem_fatal_of_closure_eq_univ {w₀ : I ⟶ I} (hw₀ : w₀ ∈ q.fatal) {u : I ⟶ I}
    (hu : q.closure {u} = univ) : u ∈ q.fatal := by
  refine q.mem_fatal_iff_polar.2 (eq_empty_iff_forall_notMem.2 fun x hx => ?_)
  have h : w₀ ∈ q.closure {u} := hu ▸ mem_univ w₀
  exact hw₀ x (h hx)

end OnI

/-! ### Proposition 3.14(3) -/

section Closed

variable (q : Focus I I) (hcomm : ∀ s t : I ⟶ I, s ≫ t = t ≫ s)
include hcomm

/-- On `I`, with commuting scalars, the polar of a predicate on the points is its polar on the
tests (Proposition 3.14(2), LOG-027, first claim, for the scalars of a category). -/
theorem polar_eq_testPolar_of_comm (U : Set (I ⟶ I)) : q.polar U = q.testPolar U := by
  ext x
  simp only [mem_polar, mem_testPolar]
  exact forall₂_congr fun u _ => by rw [hcomm]

/-- **Proposition 3.14(2)**, first claim: on `I`, with commuting scalars, the closed predicates on
the points and on the tests are the same. -/
theorem isClosed_iff_isTestClosed_of_comm {U : Set (I ⟶ I)} :
    q.IsClosed U ↔ q.IsTestClosed U := by
  unfold IsClosed IsTestClosed closure testClosure
  rw [q.polar_eq_testPolar_of_comm hcomm U, q.polar_eq_testPolar_of_comm hcomm]

omit hcomm in
/-- **Proposition 3.14(3)** (Paper III (Logic) at main bf83d994, LOG-027): at a focus that rejects
`ζ` and is not absorbing, the closed predicates `{ζ}` and `q` on `I` have the join `true`. -/
theorem closure_union_eq_univ (hq1 : ¬ q (𝟙 I)) (h : ¬ q.IsAbsorbing) :
    q.closure ({𝟙 I} ∪ q.accepted) = univ := by
  have hinter : q.accepted ∩ q.absorbed = ∅ := by
    rw [(q.absorbed_eq_singleton_iff).2 h]
    ext x
    simp only [mem_inter_iff, mem_accepted, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and]
    rintro hx rfl
    exact hq1 hx
  rw [closure_eq_testPolar, polar_union, polar_singleton_id, polar_accepted, hinter,
    testPolar_empty]

omit hcomm in
/-- **Proposition 3.14(3)**: over zero-sum-free scalars with a scalar other than `ζ`, a focus that
rejects `ζ` and is not absorbing rejects some scalar other than `ζ`. -/
theorem exists_not_mem_union (hzsf : ∀ a b : I ⟶ I, a ≫ b = 𝟙 I → a = 𝟙 I)
    (hnt : ∃ a : I ⟶ I, a ≠ 𝟙 I) (hq1 : ¬ q (𝟙 I)) (h : ¬ q.IsAbsorbing) :
    ∃ s, s ∉ ({𝟙 I} ∪ q.accepted) := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  obtain ⟨a, ha⟩ := hnt
  refine h ⟨a, fun s hs => ?_, ha⟩
  have hs1 : s ≠ 𝟙 I := fun e => hq1 (e ▸ hs)
  rcases hall (s ≫ a) with h1 | h2
  · exact absurd (hzsf s a (mem_singleton_iff.1 h1)) hs1
  · exact h2

omit hcomm in
/-- **Proposition 3.14(3)** (LOG-027): over zero-sum-free scalars with a scalar other than `ζ`,
at a focus that rejects `ζ` and is not absorbing, "`{ζ}` or `q`" is not closed on the points of
`I`. -/
theorem not_isClosed_union (hzsf : ∀ a b : I ⟶ I, a ≫ b = 𝟙 I → a = 𝟙 I)
    (hnt : ∃ a : I ⟶ I, a ≠ 𝟙 I) (hq1 : ¬ q (𝟙 I)) (h : ¬ q.IsAbsorbing) :
    ¬ q.IsClosed ({𝟙 I} ∪ q.accepted) := fun hc => by
  obtain ⟨s, hs⟩ := q.exists_not_mem_union hzsf hnt hq1 h
  have hmem : s ∈ q.closure ({𝟙 I} ∪ q.accepted) := by
    rw [q.closure_union_eq_univ hq1 h]
    exact mem_univ s
  rw [hc] at hmem
  exact hs hmem

/-- **Proposition 3.14(3)**: with commuting scalars, "`{ζ}` or `q`" is not closed on the tests of
`I` either. -/
theorem not_isTestClosed_union (hzsf : ∀ a b : I ⟶ I, a ≫ b = 𝟙 I → a = 𝟙 I)
    (hnt : ∃ a : I ⟶ I, a ≠ 𝟙 I) (hq1 : ¬ q (𝟙 I)) (h : ¬ q.IsAbsorbing) :
    ¬ q.IsTestClosed ({𝟙 I} ∪ q.accepted) := fun hc =>
  q.not_isClosed_union hzsf hnt hq1 h ((q.isClosed_iff_isTestClosed_of_comm hcomm).2 hc)

end Closed

end Focus

/-! ### For `Prog` -/

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable (q : Focus (𝟙_ (Prog Series)) (𝟙_ (Prog Series)))

/-- **Proposition 3.12(1)** (Paper III (Logic) at main bf83d994, LOG-025) for `Prog`, over any
model of the rules: if a scalar `z` other than `ζ` absorbs every scalar, a focus that is not
absorbing rejects `z` and satisfies (U0). -/
theorem not_and_satisfiesU0_of_not_isAbsorbing {z : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series)}
    (hz : ∀ s, z ≫ s = z) (hz1 : z ≠ 𝟙 _) (h : ¬ q.IsAbsorbing) : ¬ q z ∧ q.SatisfiesU0 :=
  q.not_and_satisfiesU0_of_not_isAbsorbing hz (comp_absorbing hz) hz1 h

/-- The hypothesis `z ≠ ζ` of Proposition 3.12(1) is needed: in the one-point model of the rules
of execution, the focus `true` is not absorbing, and it accepts the scalar `ζ`, which absorbs every
scalar. -/
theorem onePoint_counterexample :
    ∃ z : 𝟙_ (Prog (fun _ : Type u => PUnit.{v + 1})) ⟶ 𝟙_ (Prog (fun _ : Type u => PUnit.{v + 1})),
      (∀ s, z ≫ s = z) ∧
      (fun _ => True : Focus (𝟙_ (Prog (fun _ : Type u => PUnit.{v + 1})))
        (𝟙_ (Prog (fun _ : Type u => PUnit.{v + 1})))) z ∧
      ¬ Focus.IsAbsorbing (fun _ => True : Focus (𝟙_ (Prog (fun _ : Type u => PUnit.{v + 1})))
        (𝟙_ (Prog (fun _ : Type u => PUnit.{v + 1})))) :=
  ⟨𝟙 _, fun s => by rw [Category.id_comp]; exact onePoint_scalar_eq_id s, trivial,
    fun ⟨c, _, hc⟩ => hc (onePoint_scalar_eq_id c)⟩

/-- **Proposition 3.13(2)** for `Prog` (LOG-026): observational equivalence of scalars is the
syntactic congruence of `q` in the commutative monoid of scalars. -/
theorem isCongruence_obsEquiv : q.IsCongruence q.ObsEquiv := q.isCongruence_obsEquiv

/-- **Proposition 3.14(2)**, first claim, for `Prog` (LOG-027): the closed predicates on the
points and on the tests of `I` are the same. -/
theorem isClosed_iff_isTestClosed {U : Set (𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series))} :
    q.IsClosed U ↔ q.IsTestClosed U :=
  q.isClosed_iff_isTestClosed_of_comm scalar_comp_comm

/-- **Proposition 3.14(3)** for `Prog` (LOG-027), over any model of the rules whose scalars are
zero-sum-free and not all `ζ` (Lemma 2.13(1) for the paper's series): at a focus that rejects
`ζ` and is not absorbing, the closed predicates `{ζ}` and `q` on `I` have the join `true`, and
"`{ζ}` or `q`" is not closed on the points of `I`, nor on its tests. -/
theorem not_isClosed_union
    (hzsf : ∀ a b : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series), a ≫ b = 𝟙 _ → a = 𝟙 _)
    (hnt : ∃ a : 𝟙_ (Prog Series) ⟶ 𝟙_ (Prog Series), a ≠ 𝟙 _) (hq1 : ¬ q (𝟙 _))
    (h : ¬ q.IsAbsorbing) :
    q.closure ({𝟙 _} ∪ q.accepted) = univ ∧ ¬ q.IsClosed ({𝟙 _} ∪ q.accepted) ∧
      ¬ q.IsTestClosed ({𝟙 _} ∪ q.accepted) :=
  ⟨q.closure_union_eq_univ hq1 h, q.not_isClosed_union hzsf hnt hq1 h,
    q.not_isTestClosed_union scalar_comp_comm hzsf hnt hq1 h⟩

end Prog

end Contraction.Logic
