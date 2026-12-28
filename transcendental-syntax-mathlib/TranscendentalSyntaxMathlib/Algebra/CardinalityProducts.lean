import Mathlib.RingTheory.PowerSeries.Expand
import TranscendentalSyntaxMathlib.Algebra.FibredCardinality

/-!
# Cardinalities of equivalent groupoids, of finite products and with scaled degrees

Paper I (Structure) at main c21fa109: three facts on the cardinality
`|G| = ∑_{[a]} z^{n(a)}/|Aut a|` of a groupoid with degrees (Section "Execution is a polynomial
functor", subsection "Fibred cardinality") that the proof of Theorem "Counts compose" (STR-127)
uses in its Step 3 (the appendix "Counts compose" of the proofs for Section "What a context can
see"): an equivalence that keeps degrees keeps the cardinality; the cardinality of a finite product
of groupoids, with degrees added, is the product of their cardinalities; and multiplying the
degrees by `l` replaces `z` by `z^l`.

* `cardinality_eq_of_fullyFaithful`: **an equivalence that keeps degrees keeps the cardinality**,
  for a fully faithful, essentially surjective functor `G` with `n'(G a) = n(a)`. This is the
  claim after the definition of the cardinalities in Section "Execution is a polynomial functor"
  for the unweighted cardinality.
* `isoClassesPiEquiv`: the classes of a product `∏ᵢ Gᵢ` of groupoids are the families of classes;
  `natCard_hom_pi`: an object of the product has the product of the automorphism groups.
* `finsum_mem_prod_eq_sum_finsuppAntidiag`: the sum over the families `(κᵢ)ᵢ` of total degree `d`
  of `∏ᵢ gᵢ(κᵢ)` is the sum over the decompositions `d = ∑ᵢ lᵢ` of `∏ᵢ ∑_{deg κᵢ = lᵢ} gᵢ(κᵢ)`.
* `cardinality_pi`: **the cardinality of a finite product of groupoids, with degrees added, is the
  product of their cardinalities**, when each has finitely many classes of each degree.
* `cardinality_mul_degree`: with the degrees multiplied by `l ≥ 1`, the cardinality is `|G|(z^l)`,
  Mathlib's `PowerSeries.expand l`; `expand_congr`: `expand` at equal exponents.

Readings of the paper's text:
* "With degrees added": the product `∏ᵢ Gᵢ` is Mathlib's product groupoid `∀ i, G i`, whose
  morphisms are the families of morphisms, with the degree `∑ᵢ nᵢ(aᵢ)`; the index type is finite.
* "`f(z^l)` is the series with `z^l` in place of `z`" (before Theorem "Counts compose"): Mathlib's
  `PowerSeries.expand l`, the substitution of `X^l` for `X`.
* The cardinality is the series of `FibredCardinality.lean`, whose coefficients are `finsum`s: the
  identities hold coefficientwise in `ℚ`.

The package declarations used are `cardinality` and `coeff_cardinality`
(`TranscendentalSyntaxMathlib/Algebra/FibredCardinality.lean`); `IsoClasses`, `isoClass`,
`isoClass_eq_iff`, `isoClass_out`, `nonempty_hom_out`, `natCard_hom_self_eq`,
`ValuedGroupoid.classMap`, `ValuedGroupoid.classMap_bijective` and
`ValuedGroupoid.natCard_hom_self_map` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`).
No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v u' v' w

/-! ### Equivalences keep cardinalities -/

section Equivalence

variable {A : Type u} [Groupoid.{v} A] {A' : Type u'} [Groupoid.{v'} A'] {G : A ⥤ A'}

/-- **An equivalence that keeps degrees keeps the cardinality.** Let `G : A ⥤ A'` be fully faithful
and essentially surjective, `n'` degrees on `A'`, equal on isomorphic objects, and `n'(G a) = n(a)`.
Then `|A'| = |A|`. -/
theorem cardinality_eq_of_fullyFaithful (hG : G.FullyFaithful) [G.EssSurj] {n : A → ℕ}
    {n' : A' → ℕ} (hn' : ∀ {a a' : A'}, (a ⟶ a') → n' a' = n' a)
    (hGn : ∀ a, n' (G.obj a) = n a) : cardinality n' = cardinality n := by
  have hout : ∀ κ : IsoClasses A, Nonempty ((ValuedGroupoid.classMap G κ).out ⟶ G.obj κ.out) :=
    fun κ => nonempty_hom_out (G.obj κ.out)
  have hdeg : ∀ κ : IsoClasses A, n' (ValuedGroupoid.classMap G κ).out = n κ.out := fun κ =>
    (hn' (hout κ).some).symm.trans (hGn κ.out)
  ext d
  rw [coeff_cardinality, coeff_cardinality]
  refine (finsum_mem_eq_of_bijOn (ValuedGroupoid.classMap G) ⟨fun κ hκ => ?_,
    (ValuedGroupoid.classMap_bijective hG).1.injOn, fun κ' hκ' => ?_⟩ fun κ _ => ?_).symm
  · rw [Set.mem_ofPred_eq, hdeg]
    exact hκ
  · obtain ⟨κ, rfl⟩ := (ValuedGroupoid.classMap_bijective hG).2 κ'
    refine ⟨κ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← hdeg]
    exact hκ'
  · rw [natCard_hom_self_eq (hout κ).some, ValuedGroupoid.natCard_hom_self_map hG]

end Equivalence

/-! ### Finite products -/

section Pi

variable {ι : Type w} {G : ι → Type u} [∀ i, Groupoid.{v} (G i)]

/-- **The classes of a product of groupoids are the families of classes**: `[a] ↦ ([aᵢ])ᵢ`, with
inverse `(κᵢ)ᵢ ↦ [(κᵢ.out)ᵢ]`. -/
noncomputable def isoClassesPiEquiv : IsoClasses (∀ i, G i) ≃ ∀ i, IsoClasses (G i) where
  toFun := Quotient.lift (fun a i => isoClass (a i)) fun _ _ ⟨e⟩ =>
    funext fun i => isoClass_eq_iff.2 ⟨e.hom i⟩
  invFun κ := isoClass fun i => (κ i).out
  left_inv K := by
    induction K using Quotient.inductionOn with
    | h a => exact isoClass_eq_iff.2 ⟨fun i => (nonempty_hom_out (a i)).some⟩
  right_inv κ := funext fun i => isoClass_out (κ i)

/-- The class of `a` goes to the family of the classes of its components. -/
theorem isoClassesPiEquiv_isoClass (a : ∀ i, G i) :
    isoClassesPiEquiv (isoClass a) = fun i => isoClass (a i) :=
  rfl

variable [Fintype ι]

/-- The number of endomorphisms of an object of a product is the product of those of its
components. -/
theorem natCard_hom_pi (a : ∀ i, G i) : Nat.card (a ⟶ a) = ∏ i, Nat.card (a i ⟶ a i) :=
  Nat.card_pi

/-- **Sums over families of a given total degree.** For degrees `mᵢ` with finitely many elements of
each degree, the sum over the families `(κᵢ)ᵢ` with `∑ᵢ mᵢ(κᵢ) = d` of `∏ᵢ gᵢ(κᵢ)` is the sum over
the decompositions `d = ∑ᵢ lᵢ` of `∏ᵢ ∑_{mᵢ(κᵢ) = lᵢ} gᵢ(κᵢ)`. -/
theorem finsum_mem_prod_eq_sum_finsuppAntidiag [DecidableEq ι] {α : ι → Type*} (m : ∀ i, α i → ℕ)
    (hm : ∀ i e, {a : α i | m i a = e}.Finite) (g : ∀ i, α i → ℚ) (d : ℕ) :
    ∑ᶠ (κ : ∀ i, α i) (_ : κ ∈ {κ : ∀ i, α i | ∑ i, m i (κ i) = d}), ∏ i, g i (κ i) =
      ∑ l ∈ Finset.finsuppAntidiag Finset.univ d,
        ∏ i, ∑ᶠ (a : α i) (_ : a ∈ {a : α i | m i a = l i}), g i a := by
  classical
  have hle : ∀ i, {a : α i | m i a ≤ d}.Finite := fun i =>
    ((Finset.range (d + 1)).finite_toSet.biUnion fun e _ => hm i e).subset fun a ha =>
      Set.mem_iUnion₂.2 ⟨m i a, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le ha)), rfl⟩
  have hT : {κ : ∀ i, α i | ∑ i, m i (κ i) = d}.Finite := by
    refine (Set.Finite.pi (t := fun i => {a : α i | m i a ≤ d}) hle).subset fun κ hκ i _ => ?_
    rw [Set.mem_ofPred_eq] at hκ ⊢
    exact hκ ▸ Finset.single_le_sum (f := fun j => m j (κ j)) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
  rw [finsum_mem_eq_finite_toFinset_sum _ hT]
  have hin : ∀ l : ι →₀ ℕ, ∏ i, ∑ᶠ (a : α i) (_ : a ∈ {a : α i | m i a = l i}), g i a =
      ∑ κ ∈ Fintype.piFinset fun i => (hm i (l i)).toFinset, ∏ i, g i (κ i) := fun l => by
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_congr rfl fun i _ => finsum_mem_eq_finite_toFinset_sum _ (hm i (l i))
  rw [Finset.sum_congr rfl fun l _ => hin l, Finset.sum_sigma']
  refine (Finset.sum_bij' (fun x _ => x.2)
    (fun κ _ => ⟨Finsupp.equivFunOnFinite.symm fun i => m i (κ i), κ⟩) ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨l, κ⟩ hx
    rw [Finset.mem_sigma, Finset.mem_finsuppAntidiag, Fintype.mem_piFinset] at hx
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← hx.1.1]
    exact Finset.sum_congr rfl fun i _ => by
      have := hx.2 i
      rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
  · intro κ hκ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hκ
    rw [Finset.mem_sigma, Finset.mem_finsuppAntidiag, Fintype.mem_piFinset]
    refine ⟨⟨?_, fun _ _ => Finset.mem_univ _⟩, fun i => ?_⟩
    · simpa using hκ
    · simp
  · rintro ⟨l, κ⟩ hx
    rw [Finset.mem_sigma, Fintype.mem_piFinset] at hx
    have hl : ∀ i, m i (κ i) = l i := fun i => by
      have := hx.2 i
      rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    ext i
    simp [hl i]
  · intro κ _
    rfl
  · intro x _
    rfl

/-- **The cardinality of a finite product of groupoids**, with degrees added, is the product of
their cardinalities: `|∏ᵢ Gᵢ| = ∏ᵢ |Gᵢ|`, for degrees `nᵢ` equal on isomorphic objects and
finitely many classes of each degree in each `Gᵢ`. -/
theorem cardinality_pi (n : ∀ i, G i → ℕ) (hn : ∀ i {a a' : G i}, (a ⟶ a') → n i a' = n i a)
    (hfin : ∀ i e, {κ : IsoClasses (G i) | n i κ.out = e}.Finite) :
    cardinality (fun a : ∀ i, G i => ∑ i, n i (a i)) = ∏ i, cardinality (n i) := by
  classical
  have hcomp : ∀ (K : IsoClasses (∀ i, G i)) (i : ι),
      Nonempty ((isoClassesPiEquiv K i).out ⟶ K.out i) := fun K i => by
    rw [← isoClass_out K, isoClassesPiEquiv_isoClass, isoClass_out]
    exact nonempty_hom_out _
  ext d
  rw [PowerSeries.coeff_prod, coeff_cardinality]
  rw [finsum_mem_eq_of_bijOn (g := fun κ : ∀ i, IsoClasses (G i) =>
      ∏ i, (Nat.card ((κ i).out ⟶ (κ i).out) : ℚ)⁻¹)
    (t := {κ : ∀ i, IsoClasses (G i) | ∑ i, n i (κ i).out = d}) isoClassesPiEquiv
    ⟨fun K hK => ?_, isoClassesPiEquiv.injective.injOn, fun κ hκ => ?_⟩ fun K _ => ?_]
  · rw [finsum_mem_prod_eq_sum_finsuppAntidiag (α := fun i => IsoClasses (G i))
      (fun i κ => n i κ.out) hfin (fun i κ => (Nat.card (κ.out ⟶ κ.out) : ℚ)⁻¹)]
    exact Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun i _ =>
      (coeff_cardinality (n i) (l i)).symm
  · rw [Set.mem_ofPred_eq] at hK ⊢
    rw [← hK]
    exact Finset.sum_congr rfl fun i _ => (hn i (hcomp K i).some).symm
  · refine ⟨isoClassesPiEquiv.symm κ, ?_, isoClassesPiEquiv.apply_symm_apply κ⟩
    rw [Set.mem_ofPred_eq] at hκ ⊢
    rw [← hκ]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hcomp (isoClassesPiEquiv.symm κ) i
    rw [isoClassesPiEquiv.apply_symm_apply] at h
    exact hn i h.some
  · rw [natCard_hom_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [natCard_hom_self_eq (hcomp K i).some]

end Pi

/-! ### Scaled degrees -/

/-- `expand` with equal exponents. -/
theorem expand_congr {R : Type*} [CommRing R] {p q : ℕ} (e : p = q) (hp : p ≠ 0) (hq : q ≠ 0)
    (f : PowerSeries R) : PowerSeries.expand p hp f = PowerSeries.expand q hq f := by
  subst e
  rfl

/-- **Multiplying the degrees by `l` replaces `z` by `z^l`**: with the degrees `l n(a)`, `l ≥ 1`,
the cardinality is `|G|(z^l)`, Mathlib's `PowerSeries.expand l`. -/
theorem cardinality_mul_degree {A : Type u} [Groupoid.{v} A] (n : A → ℕ) (l : ℕ) (hl : l ≠ 0) :
    cardinality (fun a => l * n a) = PowerSeries.expand l hl (cardinality n) := by
  ext d
  rw [PowerSeries.coeff_expand, coeff_cardinality]
  split_ifs with h
  · obtain ⟨e, rfl⟩ := h
    rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hl), coeff_cardinality]
    refine finsum_mem_congr ?_ fun _ _ => rfl
    ext κ
    exact Nat.mul_right_inj hl
  · rw [Set.eq_empty_of_forall_notMem (s := {κ : IsoClasses A | l * n κ.out = d})
      fun κ hκ => h ⟨n κ.out, hκ.symm⟩, finsum_mem_empty]

end Contraction
