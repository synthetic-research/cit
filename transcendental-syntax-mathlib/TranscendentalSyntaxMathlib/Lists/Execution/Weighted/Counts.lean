import Mathlib.SetTheory.Cardinal.Arithmetic
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Automorphisms
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Degrees
import TranscendentalSyntax.Staging.Labelled.Fibres

/-!
# Counts when the groups are forgotten

Paper I (Structure) at main 0e8f3800, Theorem 6.8(2) (STR-108), *Counts*, for programmes whose
clauses carry no groups and `A ⊆ B`: the counts of `(Y♭ + W)_B` and `(X + W)_B` agree exactly
when the comparison `q` is injective over every labelled configuration `K` for which the direct
classes over `K` are finitely many; where `q` is not injective over such a `K`, there are more
staged classes than direct ones; and the same holds degree by degree. Here `Y♭ + W` is the core's
`W.union (X.hide A)`, `X + W` is `W.union X`, and `q` is the core's
`Programme.expansionClass X A W B hAB`.

* **Surjections with finite fibres** (`mk_eq_of_surjective_of_finite_fibres`,
  `mk_eq_iff_of_surjective_of_finite_fibres`, `mk_lt_of_surjective_of_not_injective`): a
  surjection with finite fibres onto an infinite type has a domain of the same cardinal,
  `|β| ≤ |α| ≤ |β| · ℵ₀ = |β|`; onto a finite type it is a bijection exactly when the two have
  the same number of elements. This is the paper's cardinal arithmetic
  `|Dir(K)| ≤ |St(K)| ≤ |Dir(K)| · ℵ₀`.
* **The fibres of `q` are finite** (`finite_fibre_expansionClass`, from the core's
  `Programme.exists_list_of_expansionClass_eq`).
* **Counts over a set of direct classes** (`mk_preimage_expansionClass_eq_iff`,
  `mk_lt_mk_preimage_expansionClass`): for every property `P` of the direct classes, the staged
  classes over the direct classes with `P` are as many as these exactly when these are infinitely
  many or `q` is injective over them, and more where they are finitely many and `q` is not
  injective over them.
* **Readings of the residuals** (`mk_staged_eq_iff`, `counts_eq_iff`, `mk_direct_lt_staged`).
  The paper reads counts over labelled configurations up to variants, with labels renamed
  position by position; the library compares labelled residuals with the labels kept
  (`LabelledClause.Variant`), and its `Programme.CountsAgree` compares the resolvents. The
  statements hold for every reading `r` of a residual as a configuration `K` that does not
  separate variants (`hr`), which covers the three: `St(K)` and `Dir(K)` are the staged and the
  direct classes whose residual reads as `K`. With the resolvent reading this is
  `countsAgree_iff_injective`, the converse of the core's `Programme.countsAgree_of_injectiveOn`
  under the paper's finiteness condition, which strengthens `Programme.injectiveOn_of_countsAgree`
  to an equivalence.
* **Degree by degree** (`classDegree_expansionClass`, `mk_staged_degree_eq_iff`,
  `countsByDegree_eq_iff`, `mk_direct_lt_staged_degree`): `q` keeps degrees, with the degree
  `n(δ_c)` at a residual instance of the class `c` (`classDegree`), so the same holds for the
  classes of each degree `n` over each `K`.

No group of `X` is kept here: `Y♭` is `X.hide A` with the groups forgotten, and `X`'s clauses
carry none.

Core declarations used: `Programme.expansionClass`, `Programme.expansionClass_mk`,
`Programme.expansionClass_surjective`, `Programme.exists_list_of_expansionClass_eq`,
`Programme.residual_expansionClass`, `Programme.expansionClassWith`,
`Programme.expansionClassWith_surjective`, `Programme.accepted_expand`, `Programme.CountsAgree`,
`ProgrammeExecution.WithResolvent`, `ProgrammeExecution.residual_values`,
`ProgrammeExecution.isomorphic_rep`, `ProgrammeExecution.mk_rep`. Package declarations used:
`interactionDegree`, `interactionDegree_eq`, `interactionDegree_expand`, `classDegree`,
`isomorphic_iff_nonempty_instanceIso`, `linksAtInstances_of_admissible`.
-/

namespace Contraction

open TranscendentalSyntax Staging Cardinal

universe u v

/-! ## Surjections with finite fibres -/

section Surjections

variable {α β : Type u} {f : α → β}

/-- **A surjection with finite fibres onto an infinite type** has a domain of the same cardinal:
`|β| ≤ |α| ≤ |β| · ℵ₀ = |β|`. -/
theorem mk_eq_of_surjective_of_finite_fibres (hf : Function.Surjective f)
    (hfin : ∀ b, Finite {a // f a = b}) [Infinite β] : #α = #β := by
  refine le_antisymm ?_ (mk_le_of_surjective hf)
  calc #α ≤ #β * ℵ₀ := mk_le_mk_mul_of_mk_preimage_le f fun b => by
          have : Finite ↥(f ⁻¹' {b}) := hfin b
          exact mk_le_aleph0
    _ = #β := mul_aleph0_eq (aleph0_le_mk β)

/-- **A surjection with finite fibres** has a domain with as many elements as its codomain exactly
when the codomain is infinite or the surjection is injective. -/
theorem mk_eq_iff_of_surjective_of_finite_fibres (hf : Function.Surjective f)
    (hfin : ∀ b, Finite {a // f a = b}) : #α = #β ↔ (Finite β → Function.Injective f) := by
  constructor
  · intro h hβ
    have : Finite α := mk_lt_aleph0_iff.1 (h ▸ mk_lt_aleph0_iff.2 hβ)
    obtain ⟨e⟩ := Cardinal.eq.1 h
    exact (Finite.injective_iff_surjective_of_equiv e).2 hf
  · intro h
    rcases finite_or_infinite β with hβ | hβ
    · exact mk_congr (Equiv.ofBijective f ⟨h hβ, hf⟩)
    · exact mk_eq_of_surjective_of_finite_fibres hf hfin

/-- **A surjection with finite fibres onto a finite type that is not injective** has a domain
with more elements. -/
theorem mk_lt_of_surjective_of_not_injective (hf : Function.Surjective f)
    (hfin : ∀ b, Finite {a // f a = b}) [Finite β] (hinj : ¬ Function.Injective f) :
    #β < #α :=
  lt_of_le_of_ne (mk_le_of_surjective hf) fun h =>
    hinj ((mk_eq_iff_of_surjective_of_finite_fibres hf hfin).1 h.symm ‹_›)

/-- The restriction of `f` over the elements with a property `P`. -/
def restrictOver (f : α → β) (P : β → Prop) : {a // P (f a)} → {b // P b} :=
  fun a => ⟨f a.1, a.2⟩

theorem restrictOver_surjective (hf : Function.Surjective f) (P : β → Prop) :
    Function.Surjective (restrictOver f P) := by
  intro b
  obtain ⟨a, ha⟩ := hf b.1
  exact ⟨⟨a, ha ▸ b.2⟩, Subtype.ext ha⟩

theorem finite_fibre_restrictOver (hfin : ∀ b, Finite {a // f a = b}) (P : β → Prop)
    (b : {b // P b}) : Finite {a // restrictOver f P a = b} :=
  Finite.of_injective (fun a => (⟨a.1.1, congrArg Subtype.val a.2⟩ : {a // f a = b.1}))
    fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))

theorem injective_restrictOver_iff (P : β → Prop) :
    Function.Injective (restrictOver f P) ↔ Set.InjOn f {a | P (f a)} := by
  constructor
  · intro h a ha a' ha' e
    exact congrArg Subtype.val (h (a₁ := ⟨a, ha⟩) (a₂ := ⟨a', ha'⟩) (Subtype.ext e))
  · intro h a a' e
    exact Subtype.ext (h a.2 a'.2 (congrArg Subtype.val e))

/-- **Counts over a property**: for a surjection with finite fibres and a property `P` of its
codomain, the elements over those with `P` are as many as these exactly when these are infinitely
many or the surjection is injective over them. -/
theorem mk_preimage_eq_iff (hf : Function.Surjective f) (hfin : ∀ b, Finite {a // f a = b})
    (P : β → Prop) :
    #{a // P (f a)} = #{b // P b} ↔ (Finite {b // P b} → Set.InjOn f {a | P (f a)}) := by
  rw [mk_eq_iff_of_surjective_of_finite_fibres (restrictOver_surjective hf P)
    (finite_fibre_restrictOver hfin P), injective_restrictOver_iff]

/-- Where the elements with `P` are finitely many and the surjection is not injective over them,
the elements over them are more. -/
theorem mk_lt_mk_preimage (hf : Function.Surjective f) (hfin : ∀ b, Finite {a // f a = b})
    (P : β → Prop) [Finite {b // P b}] (hinj : ¬ Set.InjOn f {a | P (f a)}) :
    #{b // P b} < #{a // P (f a)} :=
  mk_lt_of_surjective_of_not_injective (restrictOver_surjective hf P)
    (finite_fibre_restrictOver hfin P) (by rwa [injective_restrictOver_iff])

end Surjections

/-! ## The comparison `q` -/

section Comparison

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : Programme ι Symbol}
  {A : Symbol → Prop} {W : Programme κ Symbol} {B : Symbol → Prop}

/-- **The fibres of `q` are finite** (Paper I, Theorem 6.8(2), from the core's
`Programme.exists_list_of_expansionClass_eq`). -/
theorem finite_fibre_expansionClass (hAB : ∀ s, A s → B s) (d : ProgrammeExecution (W.union X) B) :
    Finite {c // Programme.expansionClass X A W B hAB c = d} := by
  by_cases h : ∃ c₀, Programme.expansionClass X A W B hAB c₀ = d
  · obtain ⟨c₀, rfl⟩ := h
    obtain ⟨ε, hε, rfl⟩ := ProgrammeExecution.exists_mk _ B c₀
    obtain ⟨L, hL⟩ := Programme.exists_list_of_expansionClass_eq hAB hε
    have := (List.finite_toSet L).to_subtype
    exact Finite.of_injective (fun c => (⟨c.1, hL c.1 c.2⟩ : {x // x ∈ L}))
      fun _ _ e => Subtype.ext (Subtype.mk.inj e)
  · have : IsEmpty {c // Programme.expansionClass X A W B hAB c = d} :=
      ⟨fun c => h ⟨c.1, c.2⟩⟩
    infer_instance

/-- **Counts over any set of direct classes** (Paper I, Theorem 6.8(2)): for every property `P`
of the classes of `X + W` on `B`, the classes of `Y♭ + W` on `B` over those with `P` are as many
as these exactly when these are infinitely many or `q` is injective over them. -/
theorem mk_preimage_expansionClass_eq_iff (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (P : ProgrammeExecution (W.union X) B → Prop) :
    #{c // P (Programme.expansionClass X A W B hAB c)} = #{d // P d} ↔
      (Finite {d // P d} → Set.InjOn (Programme.expansionClass X A W B hAB)
        {c | P (Programme.expansionClass X A W B hAB c)}) :=
  mk_preimage_eq_iff (Programme.expansionClass_surjective hAB hW)
    (finite_fibre_expansionClass hAB) P

/-- Where the direct classes with `P` are finitely many and `q` is not injective over them, the
staged classes over them are more. -/
theorem mk_lt_mk_preimage_expansionClass (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (P : ProgrammeExecution (W.union X) B → Prop) [Finite {d // P d}]
    (hinj : ¬ Set.InjOn (Programme.expansionClass X A W B hAB)
      {c | P (Programme.expansionClass X A W B hAB c)}) :
    #{d // P d} < #{c // P (Programme.expansionClass X A W B hAB c)} :=
  mk_lt_mk_preimage (Programme.expansionClass_surjective hAB hW)
    (finite_fibre_expansionClass hAB) P hinj

/-! ### Readings of the residuals -/

/-- A reading that does not separate variants reads the residual of a class and that of its image
under `q` alike. -/
theorem read_residual_expansionClass_iff (hAB : ∀ s, A s → B s)
    {r : LabelledClause Symbol → Prop} (hr : ∀ R R', LabelledClause.Variant R R' → r R → r R')
    (c : ProgrammeExecution (W.union (X.hide A)) B) :
    r (ProgrammeExecution.residual (W.union X) B (Programme.expansionClass X A W B hAB c)) ↔
      r (ProgrammeExecution.residual (W.union (X.hide A)) B c) :=
  ⟨hr _ _ (Programme.residual_expansionClass hAB c),
    hr _ _ (Programme.residual_expansionClass hAB c).symm⟩

/-- **Counts over one configuration** (Paper I, Theorem 6.8(2)): for a reading `r` of a residual
as a configuration `K` that does not separate variants, the staged classes `St(K)` whose residual
reads as `K` are as many as the direct classes `Dir(K)` exactly when `Dir(K)` is infinite or `q`
is injective on `St(K)`. -/
theorem mk_staged_eq_iff (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (r : LabelledClause Symbol → Prop) (hr : ∀ R R', LabelledClause.Variant R R' → r R → r R') :
    #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c)} =
        #{d // r (ProgrammeExecution.residual (W.union X) B d)} ↔
      (Finite {d // r (ProgrammeExecution.residual (W.union X) B d)} →
        Set.InjOn (Programme.expansionClass X A W B hAB)
          {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c)}) := by
  rw [← mk_congr (Equiv.subtypeEquivRight fun c =>
    read_residual_expansionClass_iff (X := X) (W := W) hAB hr c)]
  refine (mk_preimage_expansionClass_eq_iff hAB hW
    fun d => r (ProgrammeExecution.residual (W.union X) B d)).trans ?_
  simp only [read_residual_expansionClass_iff hAB hr]

/-- **The counts agree exactly when `q` is injective over every configuration with finitely many
direct classes** (Paper I, Theorem 6.8(2)): for a reading `r` of residuals as configurations that
does not separate variants, `#((Y♭ + W)_B) = #((X + W)_B)` exactly when `q` is injective on
`St(K)` for every `K` for which `Dir(K)` is finite. -/
theorem counts_eq_iff (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (r : LabelledClause Symbol → LabelledClause Symbol → Prop)
    (hr : ∀ R R' K, LabelledClause.Variant R R' → r R K → r R' K) :
    (∀ K, #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K} =
        #{d // r (ProgrammeExecution.residual (W.union X) B d) K}) ↔
      ∀ K, Finite {d // r (ProgrammeExecution.residual (W.union X) B d) K} →
        Set.InjOn (Programme.expansionClass X A W B hAB)
          {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K} :=
  forall_congr' fun K => mk_staged_eq_iff hAB hW (r · K) fun R R' h => hr R R' K h

/-- **Where `q` is not injective over a configuration with finitely many direct classes**, there
are more staged classes than direct ones (Paper I, Theorem 6.8(2)). -/
theorem mk_direct_lt_staged (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (r : LabelledClause Symbol → Prop) (hr : ∀ R R', LabelledClause.Variant R R' → r R → r R')
    [Finite {d // r (ProgrammeExecution.residual (W.union X) B d)}]
    (hinj : ¬ Set.InjOn (Programme.expansionClass X A W B hAB)
      {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c)}) :
    #{d // r (ProgrammeExecution.residual (W.union X) B d)} <
      #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c)} := by
  rw [← mk_congr (Equiv.subtypeEquivRight fun c =>
    read_residual_expansionClass_iff (X := X) (W := W) hAB hr c)]
  refine mk_lt_mk_preimage_expansionClass hAB hW
    (fun d => r (ProgrammeExecution.residual (W.union X) B d)) ?_
  simpa only [read_residual_expansionClass_iff hAB hr] using hinj

/-- **The library's counts** (`Programme.CountsAgree`, which reads resolvents up to variants):
`Ex_B(W ⊎ Hide_A(X)) ≃_# Ex_B(W ⊎ X)` exactly when `q` is injective on the classes whose
resolvent is a variant of `η`, for every clause `η` that finitely many classes of `W ⊎ X` have.
The core proves the two directions with `η` unrestricted and with `η` finite
(`Programme.countsAgree_of_injectiveOn`, `Programme.injectiveOn_of_countsAgree`). -/
theorem countsAgree_iff_injective (hAB : ∀ s, A s → B s) (hW : W.Avoids A) :
    Programme.CountsAgree (W.union (X.hide A)) B (W.union X) B ↔
      ∀ η, Finite (ProgrammeExecution.WithResolvent (W.union X) B η) →
        Function.Injective (Programme.expansionClassWith (X := X) (W := W) hAB η) := by
  have hfin : ∀ η d,
      Finite {c // Programme.expansionClassWith (X := X) (W := W) hAB η c = d} := by
    intro η d
    have := finite_fibre_expansionClass (X := X) (W := W) hAB d.1
    exact Finite.of_injective
      (fun c => (⟨c.1.1, congrArg Subtype.val c.2⟩ :
        {c // Programme.expansionClass X A W B hAB c = d.1}))
      fun _ _ e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))
  refine forall_congr' fun η => ?_
  rw [← mk_eq_iff_of_surjective_of_finite_fibres
    (Programme.expansionClassWith_surjective hAB hW η) (hfin η), Cardinal.eq]
  constructor
  · rintro ⟨f, hf, hfs⟩
    exact ⟨Equiv.ofBijective f ⟨hf, hfs⟩⟩
  · rintro ⟨e⟩
    exact ⟨e, e.injective, e.surjective⟩

/-! ### Degree by degree -/

/-- **`q` keeps degrees** (Paper I, Theorem 6.8(2)): with the degrees of `W` and `X`, and the
degree `n(δ_c)` at a residual instance of the class `c`, a class of `Y♭ + W` and its image under
`q` have the same degree. -/
theorem classDegree_expansionClass (hAB : ∀ s, A s → B s) (nW : κ → ℕ) (nX : ι → ℕ)
    (c : ProgrammeExecution (W.union (X.hide A)) B) :
    classDegree (W.union X) B (Sum.elim nW nX) (Programme.expansionClass X A W B hAB c) =
      classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c := by
  have hε := ProgrammeExecution.rep_accepted (W.union (X.hide A)) B c
  unfold classDegree
  conv_lhs => rw [← ProgrammeExecution.mk_rep _ B c, Programme.expansionClass_mk]
  obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible (Programme.accepted_expand hAB hε).admissible)
    (linksAtInstances_of_admissible (ProgrammeExecution.rep_accepted _ B _).admissible)).1
      (ProgrammeExecution.isomorphic_rep _ B _ (Programme.accepted_expand hAB hε))
  rw [interactionDegree_eq f]
  exact interactionDegree_expand _ nW nX _

/-- **Counts over one configuration and one degree** (Paper I, Theorem 6.8(2), refined by degree):
the staged classes of degree `n` whose residual reads as `K` are as many as the direct ones exactly
when the direct ones are infinitely many or `q` is injective over them. -/
theorem mk_staged_degree_eq_iff (hAB : ∀ s, A s → B s) (hW : W.Avoids A) (nW : κ → ℕ)
    (nX : ι → ℕ) (r : LabelledClause Symbol → Prop)
    (hr : ∀ R R', LabelledClause.Variant R R' → r R → r R') (n : ℕ) :
    #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n} =
        #{d // r (ProgrammeExecution.residual (W.union X) B d) ∧
          classDegree (W.union X) B (Sum.elim nW nX) d = n} ↔
      (Finite {d // r (ProgrammeExecution.residual (W.union X) B d) ∧
          classDegree (W.union X) B (Sum.elim nW nX) d = n} →
        Set.InjOn (Programme.expansionClass X A W B hAB)
          {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
            classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n}) := by
  have h : ∀ c, (r (ProgrammeExecution.residual (W.union X) B
        (Programme.expansionClass X A W B hAB c)) ∧
      classDegree (W.union X) B (Sum.elim nW nX) (Programme.expansionClass X A W B hAB c) = n) ↔
      (r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n) :=
    fun c => by rw [read_residual_expansionClass_iff hAB hr, classDegree_expansionClass]
  rw [← mk_congr (Equiv.subtypeEquivRight h)]
  refine (mk_preimage_expansionClass_eq_iff hAB hW fun d =>
    r (ProgrammeExecution.residual (W.union X) B d) ∧
      classDegree (W.union X) B (Sum.elim nW nX) d = n).trans ?_
  simp only [h]

/-- **The counts refined by degree agree exactly when `q` is injective over every configuration
and degree with finitely many direct classes** (Paper I, Theorem 6.8(2)). -/
theorem countsByDegree_eq_iff (hAB : ∀ s, A s → B s) (hW : W.Avoids A) (nW : κ → ℕ)
    (nX : ι → ℕ) (r : LabelledClause Symbol → LabelledClause Symbol → Prop)
    (hr : ∀ R R' K, LabelledClause.Variant R R' → r R K → r R' K) :
    (∀ K n, #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n} =
        #{d // r (ProgrammeExecution.residual (W.union X) B d) K ∧
          classDegree (W.union X) B (Sum.elim nW nX) d = n}) ↔
      ∀ K n, Finite {d // r (ProgrammeExecution.residual (W.union X) B d) K ∧
          classDegree (W.union X) B (Sum.elim nW nX) d = n} →
        Set.InjOn (Programme.expansionClass X A W B hAB)
          {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c) K ∧
            classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n} :=
  forall_congr' fun K => forall_congr' fun n =>
    mk_staged_degree_eq_iff hAB hW nW nX (r · K) (fun R R' h => hr R R' K h) n

/-- Where `q` is not injective over a configuration and a degree with finitely many direct classes,
there are more staged classes of that degree than direct ones. -/
theorem mk_direct_lt_staged_degree (hAB : ∀ s, A s → B s) (hW : W.Avoids A) (nW : κ → ℕ)
    (nX : ι → ℕ) (r : LabelledClause Symbol → Prop)
    (hr : ∀ R R', LabelledClause.Variant R R' → r R → r R') (n : ℕ)
    [Finite {d // r (ProgrammeExecution.residual (W.union X) B d) ∧
      classDegree (W.union X) B (Sum.elim nW nX) d = n}]
    (hinj : ¬ Set.InjOn (Programme.expansionClass X A W B hAB)
      {c | r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n}) :
    #{d // r (ProgrammeExecution.residual (W.union X) B d) ∧
        classDegree (W.union X) B (Sum.elim nW nX) d = n} <
      #{c // r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n} := by
  have h : ∀ c, (r (ProgrammeExecution.residual (W.union X) B
        (Programme.expansionClass X A W B hAB c)) ∧
      classDegree (W.union X) B (Sum.elim nW nX) (Programme.expansionClass X A W B hAB c) = n) ↔
      (r (ProgrammeExecution.residual (W.union (X.hide A)) B c) ∧
        classDegree (W.union (X.hide A)) B (Sum.elim nW (classDegree X A nX)) c = n) :=
    fun c => by rw [read_residual_expansionClass_iff hAB hr, classDegree_expansionClass]
  rw [← mk_congr (Equiv.subtypeEquivRight h)]
  refine mk_lt_mk_preimage_expansionClass hAB hW (fun d =>
    r (ProgrammeExecution.residual (W.union X) B d) ∧
      classDegree (W.union X) B (Sum.elim nW nX) d = n) ?_
  simpa only [h] using hinj

end Comparison

end Contraction
