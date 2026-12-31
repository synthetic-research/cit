import TranscendentalSyntaxMathlib.Algebra.ExponentialMaps
import TranscendentalSyntaxMathlib.Algebra.PolynomialDerivatives
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Operator

/-!
# Ground configurations

Paper II (Algebra) at main 53df42cb, Proposition 7.1 (ALG-096), on the unlabelled algebra `Alg`
(`ConfigurationAlgebra k Symbol`). A term, an expression or a configuration is *ground* when it
has no variable, and `Alg_gr` is the span of the ground configurations.

* **Ground expressions and locations.** `GroundItem Symbol`: the ground expressions.
  `GroundLocation Symbol`: the locations `λ = (f, t)`, of a symbol and a ground term, with the
  ground literals `λ⁺ = f⁺(t)` and `λ⁻ = f⁻(t)` (`GroundLocation.literal`). `edge k λ λ'`: the
  edge `[λ⁻, λ'⁺]` from `λ` to `λ'`, of Definition 7.5 (ALG-098), *Edges*, in Paper II at main
  e351704d4. `Configuration.Ground`: the ground configurations, which are those of the multisets
  of ground expressions (`ground_iff_exists`).
* **The identification of (1), which the paper leaves implicit: the algebra map that sends `X e`
  to `[e]`.** `groundConfiguration m`: the configuration of a multiset of ground expressions. It
  sends sums to products (`groundConfiguration_add`), since ground expressions are apart, and it
  is injective (`groundConfiguration_injective`), since renaming does nothing to them.
  `groundAlgHom k Symbol`: the algebra map from the polynomial algebra on the ground expressions
  to `Alg` that sends each monomial to the configuration of its multiset of indeterminates
  (`groundAlgHom_monomial`), so `X e` to `[e]` (`groundAlgHom_X`). It is injective
  (`groundAlgHom_injective`), and its range is `Alg_gr` (below).
* **(1).** `groundSubalgebra k Symbol`: the range of `groundAlgHom`. It is the span of the ground
  configurations (`toSubmodule_groundSubalgebra`), so that span is a subalgebra, and the
  polynomial algebra on the ground expressions is isomorphic to it (`groundAlgEquiv`), `X e` going
  to `[e]`. For ground expressions, `[e₁, …, eₙ] = [e₁] ⋯ [eₙ]` (`mk_eq_prod_of_ground`). The
  indeterminates: a ground expression is `λ⁺`, giving `φ_λ`, `λ⁻`, giving `φ̄_λ`, or a ground term
  `t`, giving `[t]`, in exactly one way (`groundItemEquiv`). So `Alg_gr` is the polynomial algebra
  in the `φ_λ`, the `φ̄_λ` and the `[t]` (`groundPolynomialEquiv`, with
  `groundPolynomialEquiv_X_pos`, `groundPolynomialEquiv_X_neg` and `groundPolynomialEquiv_X_term`).
  The paper applies Proposition 2.8 (ALG-009) to the connected configurations `[e]`; here the map
  is built directly.
* **(2), `cp_A`.** `groundEval A`: the evaluation at `φ_λ = φ̄_λ = 0` for the locations `λ` on `A`
  (`groundEval_X_literal`), which sends the other indeterminates to themselves. On `Alg_gr`,
  `cp_A` is this evaluation: `cp_A ∘ groundAlgHom = groundAlgHom ∘ groundEval A`
  (`closure_groundAlgHom`). Both sides are algebra maps, and on each indeterminate the check is
  the paper's: `[e]` has no literal on `A` exactly when `e` is not a literal on `A`
  (`free_mk_singleton`). So `cp_A` maps `Alg_gr` into itself (`closure_mem_groundSubalgebra`).
* **(2), `D_A`.** `pairLaplacian λ = ∂²/∂φ_λ ∂φ̄_λ`; `laplacianOn U`, its sum over a finite set
  `U` of locations; and `groundLaplacian A = ∑_{λ on A} ∂²/∂φ_λ ∂φ̄_λ`, a locally finite sum: at
  `p`, it is `laplacianOn U p` for every finite set `U` of locations on `A` that contains the
  locations on `A` of the positive literals among the variables of `p`
  (`groundLaplacian_eq_laplacianOn`). On `Alg_gr`, `D_A` is this Laplacian:
  `D_A ∘ groundAlgHom = groundAlgHom ∘ groundLaplacian A` (`contraction_groundAlgHom`), so `D_A`
  maps `Alg_gr` into itself (`contraction_mem_groundSubalgebra`). The pairs are the paper's: a
  pair on `A` of ground expressions is solvable exactly when it joins `λ⁺` to `λ⁻` at a location
  `λ` on `A` (`isPair_solvable_iff_of_ground`), and its contraction removes the two expressions
  (`residual_ground_pair`). The count is not: the paper counts the `a_λ ā_λ` solvable pairs at
  each location of a monomial, while here each solvable pair of a product of indeterminates is
  matched with one term of the product rule (`pderiv_prod_X`, `laplacianOn_prod_X`,
  `contraction_groundAlgHom_prod`), and the identity extends to all polynomials by linearity
  (`contraction_groundAlgHom_of_subset`).
* `groundLaplacian A` is locally nilpotent (`locallyNilpotent_groundLaplacian`), since `D_A` is
  and `groundAlgHom` is injective and carries the one to the other.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`closure`, `closure_single_of_free`, `closure_single_of_not_free`, `Configuration.Free`,
`Configuration.free_mk`, `ConfigurationAlgebra`, `IsLiteralOn` and `ListFree` (`Algebra.lean`);
`Configuration`, `Configuration.ind`, `Configuration.mk`, `Configuration.mk_mul_mk_of_apart`,
`Configuration.MVarOf`, `Configuration.ofFamily`, `Configuration.ofMultiset`,
`Configuration.ofMultiset_add_of_apart`, `Configuration.ofMultiset_eq_ofMultiset_iff`,
`Configuration.one_def`, `Item.mem_vars_rename`, `Variant`, `Variant.symm`, `variantSetoid` and
`VarOf` (`Configuration.lean`); `equations`, `IsPair`, `Item.arg`, `Item.arg_subst`, `Item.head`,
`Item.subst_eq_self`, `Item.vars_eq_arg_vars`, `mem_support_singleton`, `residual`,
`residualFamily`, `Solvable`, `solves_equations_iff`, `support` and `unifierOf` (`Matching.lean`);
and `contraction`, `contraction_ofFamily`, `locallyNilpotent_contraction`, `mem_solvablePairs`,
`pairSum` and `solvablePairs` (`Operator.lean`). From `TranscendentalSyntaxMathlib/Algebra/`:
`LocallyNilpotent` (`Exponential.lean`); `LocallyNilpotent.of_injective` (`ExponentialMaps.lean`);
and `pderiv_prod_X` (`PolynomialDerivatives.lean`). The core declarations used are
`FiniteUnification.Solves`, `Item`, `Item.casesOn`, `Item.literal`, `Item.literal.noConfusion`,
`Item.rename`, `Item.subst`, `Item.term`, `Item.vars`, `Literal`, `Literal.casesOn`, `Literal.mk`,
`Literal.mk.noConfusion`, `Literal.sign`, `Literal.symbol`, `Sign`, `Sign.casesOn`, `Sign.neg`,
`Sign.pos`, `Term`, `Term.subst`, `Term.var` and `Term.vars`.
-/

namespace Contraction

open TranscendentalSyntax Configuration

universe u

variable {Symbol : Type u}

/-! ## Ground items -/

/-- A ground item: an item with no variable. -/
abbrev GroundItem (Symbol : Type u) := {e : Item Symbol // e.vars = []}

/-- A ground term. -/
abbrev GroundTerm (Symbol : Type u) := {t : Term Symbol // t.vars = []}

/-- A substitution fixes a ground item (`Item.subst_eq_self`). -/
theorem Item.subst_of_vars_eq_nil {e : Item Symbol} (h : e.vars = []) (θ : ℕ → Term Symbol) :
    e.subst θ = e :=
  Item.subst_eq_self (by simp [h])

theorem Item.rename_of_vars_eq_nil {e : Item Symbol} (h : e.vars = []) (f : ℕ → ℕ) :
    e.rename f = e :=
  Item.subst_of_vars_eq_nil h _

/-- The configuration of a multiset of ground items. -/
def groundConfiguration (m : Multiset (GroundItem Symbol)) : Configuration Symbol :=
  ofMultiset (m.map Subtype.val)

theorem groundConfiguration_zero : groundConfiguration (0 : Multiset (GroundItem Symbol)) = 1 :=
  rfl

theorem groundConfiguration_add (m m' : Multiset (GroundItem Symbol)) :
    groundConfiguration (m + m') = groundConfiguration m * groundConfiguration m' := by
  rw [groundConfiguration, Multiset.map_add, ofMultiset_add_of_apart]
  · rfl
  · rintro x ⟨e, he, hx⟩ -
    obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 he
    rw [g.2] at hx
    exact absurd hx List.not_mem_nil

theorem groundConfiguration_injective :
    Function.Injective (groundConfiguration (Symbol := Symbol)) := by
  intro m m' h
  obtain ⟨σ, hσ⟩ := ofMultiset_eq_ofMultiset_iff.1 h
  have : (m.map Subtype.val).map (Item.rename σ) = m.map Subtype.val := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun g _ => Item.rename_of_vars_eq_nil g.2 σ
  rw [this] at hσ
  exact Multiset.map_injective Subtype.val_injective hσ

/-- The configurations of multisets of ground items, as a monoid homomorphism. -/
def groundConfigurationHom : Multiplicative (Multiset (GroundItem Symbol)) →* Configuration Symbol
    where
  toFun m := groundConfiguration (Multiplicative.toAdd m)
  map_one' := groundConfiguration_zero
  map_mul' _ _ := groundConfiguration_add _ _

section Algebra

variable (k : Type*) [Field k] (Symbol : Type u)

/-- The algebra map from the polynomial algebra on the ground items to `Alg` that sends each
monomial to the configuration of its multiset of indeterminates. Its range is `Alg_gr`
(`groundSubalgebra`). -/
noncomputable def groundAlgHom :
    MvPolynomial (GroundItem Symbol) k →ₐ[k] ConfigurationAlgebra k Symbol :=
  (MonoidAlgebra.mapDomainAlgHom k k (groundConfigurationHom.comp
      (AddMonoidHom.toMultiplicative Finsupp.toMultiset))).comp
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k _).toAlgHom

variable {k Symbol}

theorem groundAlgHom_monomial (s : GroundItem Symbol →₀ ℕ) (c : k) :
    groundAlgHom k Symbol (MvPolynomial.monomial s c) =
      MonoidAlgebra.single (groundConfiguration (Finsupp.toMultiset s)) c := by
  rw [groundAlgHom, AlgHom.comp_apply, ← MvPolynomial.single_eq_monomial]
  simp [AddMonoidAlgebra.toMultiplicativeAlgEquiv_single, groundConfigurationHom]

theorem groundAlgHom_injective : Function.Injective (groundAlgHom k Symbol) := by
  classical
  rw [groundAlgHom, AlgHom.coe_comp]
  refine Function.Injective.comp ?_ (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k _).injective
  exact MonoidAlgebra.mapDomain_injective (groundConfiguration_injective.comp
    (Finsupp.orderIsoMultiset (ι := GroundItem Symbol)).injective)

end Algebra

/-! ## Locations and the pairs of a ground family -/

section Locations

variable {Symbol : Type u}

/-- A ground location `λ = (f, t)`: a symbol and a ground term. -/
abbrev GroundLocation (Symbol : Type u) := Symbol × GroundTerm Symbol

/-- The ground literal `f^s(t)` at a location `(f, t)`. -/
def GroundLocation.literal (s : Sign) (l : GroundLocation Symbol) : GroundItem Symbol :=
  ⟨.literal ⟨s, l.1, l.2.1⟩, l.2.2⟩

theorem GroundLocation.literal_injective (s : Sign) :
    Function.Injective (GroundLocation.literal (Symbol := Symbol) s) := by
  rintro ⟨f, t, ht⟩ ⟨f', t', ht'⟩ h
  simp only [GroundLocation.literal] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

@[simp] theorem GroundLocation.head_literal (s : Sign) (l : GroundLocation Symbol) :
    Item.head (l.literal s).1 = some (s, l.1) :=
  rfl

theorem GroundLocation.literal_ne_literal {s s' : Sign} (h : s ≠ s')
    (l l' : GroundLocation Symbol) :
    l.literal s ≠ l'.literal s' := by
  intro h'
  have h'' := congrArg (fun g : GroundItem Symbol => Item.head g.1) h'
  simp only [GroundLocation.head_literal, Option.some.injEq, Prod.mk.injEq] at h''
  exact h h''.1

/-- The edge `[λ⁻, λ'⁺]` from `λ` to `λ'` (Definition 7.5). -/
noncomputable def edge (k : Type*) [Field k] (l l' : GroundLocation Symbol) :
    ConfigurationAlgebra k Symbol :=
  MonoidAlgebra.single (Configuration.mk [(l.literal .neg).1, (l'.literal .pos).1]) 1

theorem Item.arg_subst_of_vars_eq_nil {e : Item Symbol} (h : e.vars = []) (θ : ℕ → Term Symbol) :
    (Item.arg e).subst θ = Item.arg e := by
  rw [← Item.arg_subst, Item.subst_of_vars_eq_nil h]

theorem Item.eq_literal_of_head {x : Item Symbol} {s : Sign} {f : Symbol}
    (h : Item.head x = some (s, f)) : x = .literal ⟨s, f, Item.arg x⟩ := by
  cases x with
  | term t => simp [Item.head] at h
  | literal a =>
    simp only [Item.head, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- A pair on `A` of a family of ground items is solvable exactly when it joins `f⁺(t)` to
`f⁻(t)` at a location `(f, t)` with `f ∈ A`. -/
theorem isPair_solvable_iff_of_ground {ι : Type*} {e : ι → GroundItem Symbol} {A : Set Symbol}
    {P : ι × ι} :
    IsPair A (fun i => (e i).1) P ∧ Solvable (fun i => (e i).1) {P} ↔
      ∃ l : GroundLocation Symbol, l.1 ∈ A ∧ e P.1 = l.literal .pos ∧ e P.2 = l.literal .neg := by
  constructor
  · rintro ⟨⟨f, hf, h₁, h₂⟩, ρ, hρ⟩
    rw [solves_equations_iff] at hρ
    have harg := hρ P (Finset.mem_singleton_self P)
    dsimp only at h₁ h₂ harg
    rw [Item.arg_subst_of_vars_eq_nil (e P.1).2, Item.arg_subst_of_vars_eq_nil (e P.2).2] at harg
    refine ⟨(f, ⟨Item.arg (e P.1).1, by rw [← Item.vars_eq_arg_vars]; exact (e P.1).2⟩), hf,
      Subtype.ext (Item.eq_literal_of_head h₁), Subtype.ext ?_⟩
    rw [Item.eq_literal_of_head h₂]
    exact congrArg (fun t => Item.literal ⟨Sign.neg, f, t⟩) harg.symm
  · rintro ⟨l, hl, h₁, h₂⟩
    refine ⟨⟨l.1, hl, ?_, ?_⟩, Term.var, ?_⟩
    · show Item.head (e P.1).1 = _
      rw [h₁]; rfl
    · show Item.head (e P.2).1 = _
      rw [h₂]; rfl
    · rw [solves_equations_iff]
      intro Q hQ
      rw [Finset.mem_singleton.1 hQ]
      show (Item.arg (e P.1).1).subst Term.var = (Item.arg (e P.2).1).subst Term.var
      rw [h₁, h₂]
      rfl

theorem GroundLocation.literal_eq_literal_iff {l l' : GroundLocation Symbol} {s s' : Sign} :
    l.literal s = l'.literal s' ↔ s = s' ∧ l = l' := by
  constructor
  · intro h
    have hs : s = s' := by
      by_contra hs
      exact GroundLocation.literal_ne_literal hs l l' h
    subst hs
    exact ⟨rfl, GroundLocation.literal_injective s h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end Locations

/-! ## Families of ground items and products of indeterminates -/

section Families

variable {Symbol : Type u}

theorem ofFamily_ground {ι : Type*} [Fintype ι] (e : ι → GroundItem Symbol) :
    ofFamily (fun i => (e i).1) = groundConfiguration (Finset.univ.val.map e) := by
  rw [ofFamily, groundConfiguration, Multiset.map_map]
  rfl

theorem ofFamily_subtype {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → Item Symbol) :
    ofFamily (fun r : {i // p i} => f r.1) = ofMultiset ((Finset.univ.filter p).val.map f) := by
  rw [ofFamily, ← Finset.univ_map_subtype p, Finset.map_val, Multiset.map_map]
  rfl

theorem groundConfiguration_singleton (e : GroundItem Symbol) :
    groundConfiguration {e} = mk [e.1] :=
  rfl

variable {k : Type*} [Field k]

theorem groundAlgHom_X (e : GroundItem Symbol) :
    groundAlgHom k Symbol (MvPolynomial.X e) = MonoidAlgebra.single (mk [e.1]) 1 := by
  rw [MvPolynomial.X, groundAlgHom_monomial, Finsupp.toMultiset_single, one_nsmul,
    groundConfiguration_singleton]

theorem groundAlgHom_prod_X {ι : Type*} (s : Finset ι) (e : ι → GroundItem Symbol) :
    groundAlgHom k Symbol (∏ i ∈ s, MvPolynomial.X (e i)) =
      MonoidAlgebra.single (groundConfiguration (s.val.map e)) 1 := by
  have h : ∏ i ∈ s, (MvPolynomial.X (e i) : MvPolynomial (GroundItem Symbol) k) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (e i) 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    rfl
  rw [h, groundAlgHom_monomial, Finsupp.toMultiset_sum]
  congr 2
  simp only [Finsupp.toMultiset_single, one_nsmul]
  rw [Finset.sum_eq_multiset_sum,
    show (fun x => ({e x} : Multiset (GroundItem Symbol))) = (fun a => {a}) ∘ e from rfl,
    ← Multiset.map_map, Multiset.sum_map_singleton]

theorem groundAlgHom_prod_univ_X {ι : Type*} [Fintype ι] (e : ι → GroundItem Symbol) :
    groundAlgHom k Symbol (∏ i, MvPolynomial.X (e i)) =
      MonoidAlgebra.single (ofFamily fun i => (e i).1) 1 := by
  rw [groundAlgHom_prod_X, ofFamily_ground]

/-- A monomial is the product of the indeterminates of its multiset of variables. -/
theorem monomial_one_eq_prod (s : GroundItem Symbol →₀ ℕ) :
    MvPolynomial.monomial s (1 : k) = ((Finsupp.toMultiset s).map MvPolynomial.X).prod := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]

theorem monomial_one_eq_prod_get {s : GroundItem Symbol →₀ ℕ} {L : List (GroundItem Symbol)}
    (hL : (L : Multiset (GroundItem Symbol)) = Finsupp.toMultiset s) :
    MvPolynomial.monomial s (1 : k) = ∏ i : Fin L.length, MvPolynomial.X (L.get i) := by
  rw [monomial_one_eq_prod, ← hL, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_fun_getElem]
  rfl

end Families

/-! ## Closure on ground configurations -/

section Closure

variable {Symbol : Type u} {k : Type*} [Field k]

open Classical in
/-- The evaluation at `φ_λ = φ̄_λ = 0` for the locations `λ` on `A`: the ground literals on `A`
are sent to `0`, the other ground items to themselves. -/
noncomputable def groundEval (A : Set Symbol) :
    MvPolynomial (GroundItem Symbol) k →ₐ[k] MvPolynomial (GroundItem Symbol) k :=
  MvPolynomial.aeval fun e => if IsLiteralOn A e.1 then 0 else MvPolynomial.X e

theorem free_mk_singleton {A : Set Symbol} {e : Item Symbol} :
    (mk [e]).Free A ↔ ¬ IsLiteralOn A e := by
  rw [free_mk]
  simp [ListFree]

/-- **Proposition 7.1(2)**, closure: on ground configurations, `cp_A` is the evaluation at
`φ_λ = φ̄_λ = 0` for the locations `λ` on `A`. -/
theorem closure_groundAlgHom (A : Set Symbol) (p : MvPolynomial (GroundItem Symbol) k) :
    closure k A (groundAlgHom k Symbol p) = groundAlgHom k Symbol (groundEval A p) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun e => ?_
  simp only [AlgHom.comp_apply, groundEval, MvPolynomial.aeval_X, groundAlgHom_X]
  by_cases h : IsLiteralOn A e.1
  · simp only [h, ↓reduceIte, map_zero]
    exact closure_single_of_not_free (free_mk_singleton.not.2 (not_not.2 h)) 1
  · simp only [h, ↓reduceIte, groundAlgHom_X]
    exact closure_single_of_free (free_mk_singleton.2 h) 1

end Closure

/-! ## The evaluation at `φ_λ = φ̄_λ = 0` -/

section Evaluation

open MvPolynomial

variable {Symbol : Type u} {k : Type*} [Field k]

theorem isLiteralOn_literal {A : Set Symbol} {l : GroundLocation Symbol} {s : Sign} :
    IsLiteralOn A (l.literal s).1 ↔ l.1 ∈ A :=
  Iff.rfl

theorem groundEval_X_literal {A : Set Symbol} {l : GroundLocation Symbol} (hl : l.1 ∈ A)
    (s : Sign) :
    groundEval (k := k) A (X (l.literal s)) = 0 := by
  rw [groundEval, aeval_X, ite_eq_left (isLiteralOn_literal.2 hl)]

theorem groundEval_of_forall_vars {A : Set Symbol} {q : MvPolynomial (GroundItem Symbol) k}
    (hq : ∀ x ∈ q.vars, ¬ IsLiteralOn A x.1) : groundEval A q = q := by
  have := hom_congr_vars (f₁ := (groundEval (k := k) A).toRingHom) (f₂ := RingHom.id _)
    (p₁ := q) (p₂ := q) (by ext; simp [groundEval]) (fun x hx _ => by
      simp [groundEval, hq x hx]) rfl
  simpa using this

end Evaluation

/-! ## Laplacians at locations -/

section Laplacian

open MvPolynomial

variable {Symbol : Type u} {k : Type*} [Field k]

/-- The operator `∂²/∂φ_λ ∂φ̄_λ` at one location `λ`. -/
noncomputable def pairLaplacian (l : GroundLocation Symbol) :
    Module.End k (MvPolynomial (GroundItem Symbol) k) :=
  (pderiv (l.literal .pos)).toLinearMap * (pderiv (l.literal .neg)).toLinearMap

theorem pairLaplacian_apply (l : GroundLocation Symbol) (p : MvPolynomial (GroundItem Symbol) k) :
    pairLaplacian l p = pderiv (l.literal .pos) (pderiv (l.literal .neg) p) :=
  rfl

/-- The Laplacian `∑_{λ ∈ U} ∂²/∂φ_λ ∂φ̄_λ` over a finite set `U` of locations. -/
noncomputable def laplacianOn (U : Finset (GroundLocation Symbol)) :
    Module.End k (MvPolynomial (GroundItem Symbol) k) :=
  ∑ l ∈ U, pairLaplacian l

theorem laplacianOn_apply (U : Finset (GroundLocation Symbol))
    (p : MvPolynomial (GroundItem Symbol) k) :
    laplacianOn U p = ∑ l ∈ U, pderiv (l.literal .pos) (pderiv (l.literal .neg) p) := by
  simp [laplacianOn, LinearMap.sum_apply, pairLaplacian_apply]

/-- On a product of ground items, the Laplacian over the locations on `A` of its positive
literals is the sum over its solvable pairs on `A` of the product of the other items. -/
theorem laplacianOn_prod_X {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Set Symbol)
    (e : ι → GroundItem Symbol) (U : Finset (GroundLocation Symbol)) (hUA : ∀ l ∈ U, l.1 ∈ A)
    (hU : ∀ (l : GroundLocation Symbol) i, l.1 ∈ A → e i = l.literal .pos → l ∈ U) :
    laplacianOn U (∏ i, X (e i) : MvPolynomial (GroundItem Symbol) k) =
      ∑ P ∈ solvablePairs A (fun i => (e i).1),
        ∏ i ∈ (Finset.univ.erase P.2).erase P.1, X (e i) := by
  classical
  set F : ι × ι → MvPolynomial (GroundItem Symbol) k :=
    fun P => ∏ i ∈ (Finset.univ.erase P.2).erase P.1, X (e i)
  have hinner : ∀ l : GroundLocation Symbol,
      pderiv (l.literal .pos)
          (pderiv (l.literal .neg) (∏ i, X (e i) : MvPolynomial (GroundItem Symbol) k)) =
        ∑ P : ι × ι, if e P.1 = l.literal .pos ∧ e P.2 = l.literal .neg then F P else 0 := by
    intro l
    rw [pderiv_prod_X, map_sum, Fintype.sum_prod_type_right, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : e q = l.literal .neg
    · have hq' : e q ≠ l.literal .pos := fun h =>
        GroundLocation.literal_ne_literal (by decide) l l (h.symm.trans hq)
      rw [ite_eq_left hq, pderiv_prod_X, Finset.sum_filter, Finset.sum_erase]
      · exact Finset.sum_congr rfl fun p _ => by simp only [F, hq, and_true]
      · rw [ite_eq_right hq']
    · rw [ite_eq_right hq]
      exact (Finset.sum_eq_zero fun p _ => by simp [hq]).symm
  rw [laplacianOn_apply, Finset.sum_congr rfl fun l _ => hinner l, Finset.sum_comm,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ fun P => P ∈ solvablePairs A _]
  have hfilter : (Finset.univ.filter fun P : ι × ι => P ∈ solvablePairs A fun i => (e i).1) =
      solvablePairs A fun i => (e i).1 := by
    ext P
    simp
  rw [hfilter]
  have hzero : ∀ P ∈ Finset.univ.filter fun P : ι × ι => P ∉ solvablePairs A fun i => (e i).1,
      (∑ l ∈ U, if e P.1 = l.literal .pos ∧ e P.2 = l.literal .neg then F P else 0) = 0 := by
    intro P hP
    refine Finset.sum_eq_zero fun l hl => ite_eq_right fun h => (Finset.mem_filter.1 hP).2 ?_
    exact mem_solvablePairs.2 (isPair_solvable_iff_of_ground.2 ⟨l, hUA l hl, h.1, h.2⟩)
  rw [Finset.sum_eq_zero hzero, add_zero]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨l₀, hl₀, h₁, h₂⟩ := isPair_solvable_iff_of_ground.1 (mem_solvablePairs.1 hP)
  have hcond : ∀ l : GroundLocation Symbol,
      (e P.1 = l.literal .pos ∧ e P.2 = l.literal .neg) ↔ l = l₀ := fun l => by
    constructor
    · rintro ⟨h, -⟩
      exact GroundLocation.literal_injective _ (h.symm.trans h₁)
    · rintro rfl
      exact ⟨h₁, h₂⟩
  simp only [hcond]
  rw [Finset.sum_ite_eq' U l₀, ite_eq_left (hU l₀ P.1 hl₀ h₁)]

end Laplacian

/-! ## Contraction on ground configurations -/

section GroundContraction

open MvPolynomial

variable {Symbol : Type u} {k : Type*} [Field k]

/-- The residual of a pair of a family of ground items is the configuration of the other
items. -/
theorem residual_ground_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → GroundItem Symbol)
    (P : ι × ι) :
    residual (fun i => (e i).1) {P} =
      groundConfiguration (((Finset.univ.erase P.2).erase P.1).val.map e) := by
  have hsub : ∀ (x : GroundItem Symbol) (θ : ℕ → Term Symbol), x.1.subst θ = x.1 :=
    fun x θ => Item.subst_of_vars_eq_nil x.2 θ
  rw [residual]
  change ofFamily (fun r : {i // i ∉ support {P}} =>
    ((e r.1).1).subst (unifierOf (fun i => (e i).1) {P})) = _
  simp only [hsub]
  rw [ofFamily_subtype (fun i => i ∉ support {P}) (fun i => (e i).1), groundConfiguration,
    Multiset.map_map]
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_support_singleton, not_or,
    Finset.mem_erase, ne_eq, and_true]
  exact ⟨fun h => ⟨fun h' => h.1 h'.symm, fun h' => h.2 h'.symm⟩,
    fun h => ⟨fun h' => h.1 h'.symm, fun h' => h.2 h'.symm⟩⟩

/-- On a product of ground items, `D_A` is the Laplacian over a finite set of locations on `A`
that contains those of its positive literals on `A`. -/
theorem contraction_groundAlgHom_prod {ι : Type*} [Fintype ι] (A : Set Symbol)
    (e : ι → GroundItem Symbol) (U : Finset (GroundLocation Symbol)) (hUA : ∀ l ∈ U, l.1 ∈ A)
    (hU : ∀ (l : GroundLocation Symbol) i, l.1 ∈ A → e i = l.literal .pos → l ∈ U) :
    contraction k A (groundAlgHom k Symbol (∏ i, X (e i))) =
      groundAlgHom k Symbol (laplacianOn U (∏ i, X (e i))) := by
  classical
  rw [groundAlgHom_prod_univ_X, contraction_ofFamily, laplacianOn_prod_X A e U hUA hU, map_sum,
    pairSum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [groundAlgHom_prod_X, residual_ground_pair]

/-- **Proposition 7.1(2)**, contraction, over a finite set of locations: on `Alg_gr`, `D_A` is
`∑_{λ ∈ U} ∂²/∂φ_λ ∂φ̄_λ` for every finite set `U` of locations on `A` that contains the
location of each positive literal on `A` among the variables. -/
theorem contraction_groundAlgHom_of_subset (A : Set Symbol) (p : MvPolynomial (GroundItem Symbol) k)
    (U : Finset (GroundLocation Symbol)) (hUA : ∀ l ∈ U, l.1 ∈ A)
    (hU : ∀ l : GroundLocation Symbol, l.1 ∈ A → l.literal .pos ∈ p.vars → l ∈ U) :
    contraction k A (groundAlgHom k Symbol p) = groundAlgHom k Symbol (laplacianOn U p) := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hL := Multiset.coe_toList (Finsupp.toMultiset s)
  have hm : monomial s (p.coeff s) = p.coeff s • monomial s (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, map_smul, map_smul, map_smul, monomial_one_eq_prod_get hL,
    contraction_groundAlgHom_prod A _ U hUA fun l i hl hi => hU l hl ?_]
  rw [MvPolynomial.mem_vars_iff_mem_support]
  refine ⟨s, hs, ?_⟩
  rw [← hi, ← Finsupp.mem_toMultiset]
  exact Multiset.mem_toList.1 (List.get_mem _ i)

open Classical in
/-- The locations on `A` of the positive literals among the variables of `p`. -/
noncomputable def locationsOn (A : Set Symbol) (p : MvPolynomial (GroundItem Symbol) k) :
    Finset (GroundLocation Symbol) :=
  (p.vars.preimage (GroundLocation.literal .pos)
    (GroundLocation.literal_injective _).injOn).filter fun l => l.1 ∈ A

theorem mem_locationsOn {A : Set Symbol} {p : MvPolynomial (GroundItem Symbol) k}
    {l : GroundLocation Symbol} :
    l ∈ locationsOn A p ↔ l.1 ∈ A ∧ l.literal .pos ∈ p.vars := by
  simp [locationsOn, and_comm]

theorem laplacianOn_eq_of_subset {U V : Finset (GroundLocation Symbol)}
    {p : MvPolynomial (GroundItem Symbol) k} (hUV : U ⊆ V)
    (h : ∀ l ∈ V, l ∉ U → l.literal .pos ∉ p.vars) : laplacianOn V p = laplacianOn U p := by
  classical
  rw [laplacianOn_apply, laplacianOn_apply, ← Finset.sum_sdiff hUV, add_eq_right]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨hlV, hlU⟩ := Finset.mem_sdiff.1 hl
  rw [pderiv_comm, pderiv_eq_zero_of_notMem_vars (h l hlV hlU), map_zero]

theorem laplacianOn_eq_locationsOn {A : Set Symbol} {U : Finset (GroundLocation Symbol)}
    {p : MvPolynomial (GroundItem Symbol) k} (hUA : ∀ l ∈ U, l.1 ∈ A)
    (hU : ∀ l : GroundLocation Symbol, l.1 ∈ A → l.literal .pos ∈ p.vars → l ∈ U) :
    laplacianOn U p = laplacianOn (locationsOn A p) p :=
  laplacianOn_eq_of_subset (fun l hl => hU l (mem_locationsOn.1 hl).1 (mem_locationsOn.1 hl).2)
    fun l hl hl' hv => hl' (mem_locationsOn.2 ⟨hUA l hl, hv⟩)

/-- `Δ_A = ∑_{λ on A} ∂²/∂φ_λ ∂φ̄_λ`, a locally finite sum: at `p`, the sum over the locations on
`A` of the positive literals among the variables of `p`. -/
noncomputable def groundLaplacian (A : Set Symbol) :
    Module.End k (MvPolynomial (GroundItem Symbol) k) where
  toFun p := laplacianOn (locationsOn A p) p
  map_add' p q := by
    classical
    have hA : ∀ l ∈ locationsOn A p ∪ locationsOn A q ∪ locationsOn A (p + q), l.1 ∈ A :=
      fun l hl => by
        simp only [Finset.mem_union] at hl
        rcases hl with (hl | hl) | hl <;> exact (mem_locationsOn.1 hl).1
    have hsub : ∀ r : MvPolynomial (GroundItem Symbol) k,
        locationsOn A r ⊆ locationsOn A p ∪ locationsOn A q ∪ locationsOn A (p + q) →
        ∀ l : GroundLocation Symbol, l.1 ∈ A → l.literal .pos ∈ r.vars →
          l ∈ locationsOn A p ∪ locationsOn A q ∪ locationsOn A (p + q) :=
      fun r hr l hl hv => hr (mem_locationsOn.2 ⟨hl, hv⟩)
    rw [← laplacianOn_eq_locationsOn hA (hsub (p + q) (by intro l; simp; tauto)), map_add,
      laplacianOn_eq_locationsOn hA (hsub p (by intro l; simp; tauto)),
      laplacianOn_eq_locationsOn hA (hsub q (by intro l; simp; tauto))]
  map_smul' c p := by
    classical
    have hA : ∀ l ∈ locationsOn A p ∪ locationsOn A (c • p), l.1 ∈ A := fun l hl => by
      rcases Finset.mem_union.1 hl with hl | hl <;> exact (mem_locationsOn.1 hl).1
    rw [← laplacianOn_eq_locationsOn hA fun l hl hv =>
        Finset.mem_union_right _ (mem_locationsOn.2 ⟨hl, hv⟩), map_smul,
      laplacianOn_eq_locationsOn hA fun l hl hv =>
        Finset.mem_union_left _ (mem_locationsOn.2 ⟨hl, hv⟩)]
    rfl

/-- **Proposition 7.1(2)**, the Laplacian as a locally finite sum: `Δ_A p` is
`∑_{λ ∈ U} ∂²/∂φ_λ ∂φ̄_λ p` for every finite set `U` of locations on `A` that contains the
location of each positive literal on `A` among the variables of `p`. -/
theorem groundLaplacian_eq_laplacianOn {A : Set Symbol} {U : Finset (GroundLocation Symbol)}
    {p : MvPolynomial (GroundItem Symbol) k} (hUA : ∀ l ∈ U, l.1 ∈ A)
    (hU : ∀ l : GroundLocation Symbol, l.1 ∈ A → l.literal .pos ∈ p.vars → l ∈ U) :
    groundLaplacian A p = laplacianOn U p :=
  (laplacianOn_eq_locationsOn hUA hU).symm

/-- **Proposition 7.1(2)**, contraction: on `Alg_gr`, `D_A = ∑_{λ on A} ∂²/∂φ_λ ∂φ̄_λ`. -/
theorem contraction_groundAlgHom (A : Set Symbol) (p : MvPolynomial (GroundItem Symbol) k) :
    contraction k A (groundAlgHom k Symbol p) = groundAlgHom k Symbol (groundLaplacian A p) :=
  contraction_groundAlgHom_of_subset A p _ (fun _ hl => (mem_locationsOn.1 hl).1)
    fun _ hl hv => mem_locationsOn.2 ⟨hl, hv⟩

theorem contraction_comp_groundAlgHom (A : Set Symbol) :
    contraction k A ∘ₗ (groundAlgHom k Symbol).toLinearMap =
      (groundAlgHom k Symbol).toLinearMap ∘ₗ groundLaplacian A :=
  LinearMap.ext fun p => contraction_groundAlgHom A p

/-- `Δ_A` is locally nilpotent, since `D_A` is and the ground algebra embeds into `Alg`. -/
theorem locallyNilpotent_groundLaplacian (A : Set Symbol) :
    LocallyNilpotent (groundLaplacian (k := k) (Symbol := Symbol) A) :=
  LocallyNilpotent.of_injective _ groundAlgHom_injective (locallyNilpotent_contraction k A)
    (contraction_comp_groundAlgHom A).symm

end GroundContraction

/-! ## Ground configurations and the ground algebra -/

section GroundConfigurations

variable {Symbol : Type u}

/-- A list of items is *ground* when none of its items has a variable. -/
def ListGround (L : List (Item Symbol)) : Prop := ∀ e ∈ L, e.vars = []

theorem listGround_of_variant {L L' : List (Item Symbol)} (h : Variant L L') (hL : ListGround L) :
    ListGround L' := by
  obtain ⟨σ, hσ⟩ := h
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 (hσ.symm.subset he)
  rw [List.eq_nil_iff_forall_not_mem]
  intro y hy
  obtain ⟨x, hx, -⟩ := Item.mem_vars_rename.1 hy
  rw [hL e₀ he₀] at hx
  exact List.not_mem_nil hx

/-- A configuration is *ground* when it has no variable. -/
def Configuration.Ground (C : Configuration Symbol) : Prop :=
  Quotient.liftOn C ListGround fun _ _ h =>
    propext ⟨listGround_of_variant h, listGround_of_variant (Variant.symm h)⟩

@[simp] theorem ground_mk {L : List (Item Symbol)} : (mk L).Ground ↔ ListGround L :=
  Iff.rfl

theorem groundConfiguration_coe (L : List (GroundItem Symbol)) :
    groundConfiguration (L : Multiset (GroundItem Symbol)) = mk (L.map Subtype.val) :=
  rfl

theorem ground_groundConfiguration (m : Multiset (GroundItem Symbol)) :
    (groundConfiguration m).Ground := by
  induction m using Quot.ind with | mk L => ?_
  change (groundConfiguration (L : Multiset (GroundItem Symbol))).Ground
  rw [groundConfiguration_coe, ground_mk]
  intro e he
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
  exact x.2

/-- A ground list of items is a list of ground items. -/
theorem exists_map_val_of_listGround {L : List (Item Symbol)} (hL : ListGround L) :
    ∃ L' : List (GroundItem Symbol), L'.map Subtype.val = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons e L ih =>
    obtain ⟨L', hL'⟩ := ih fun x hx => hL x (List.mem_cons_of_mem e hx)
    exact ⟨⟨e, hL e List.mem_cons_self⟩ :: L', by rw [List.map_cons, hL']⟩

/-- The ground configurations are the configurations of the multisets of ground items. -/
theorem ground_iff_exists {C : Configuration Symbol} :
    C.Ground ↔ ∃ m : Multiset (GroundItem Symbol), groundConfiguration m = C := by
  refine ⟨fun hC => ?_, fun ⟨m, hm⟩ => hm ▸ ground_groundConfiguration m⟩
  induction C using ind with | h L => ?_
  obtain ⟨L', rfl⟩ := exists_map_val_of_listGround hC
  exact ⟨L', groundConfiguration_coe L'⟩

theorem free_groundConfiguration {A : Set Symbol} {m : Multiset (GroundItem Symbol)} :
    (groundConfiguration m).Free A ↔ ∀ x ∈ m, ¬ IsLiteralOn A x.1 := by
  induction m using Quot.ind with | mk L => ?_
  change (groundConfiguration (L : Multiset (GroundItem Symbol))).Free A ↔
    ∀ x ∈ (L : Multiset (GroundItem Symbol)), ¬ IsLiteralOn A x.1
  rw [groundConfiguration_coe, free_mk]
  simp only [ListFree, List.forall_mem_map, Multiset.mem_coe]

/-- **Proposition 7.1(1)**: for ground expressions, `[e₁, …, eₙ] = [e₁] ⋯ [eₙ]`. -/
theorem mk_eq_prod_of_ground {L : List (Item Symbol)} (hL : ListGround L) :
    mk L = (L.map fun e => mk [e]).prod := by
  induction L with
  | nil => rw [List.map_nil, List.prod_nil, one_def]
  | cons e L ih =>
    rw [List.map_cons, List.prod_cons, ← ih fun x hx => hL x (List.mem_cons_of_mem e hx),
      mk_mul_mk_of_apart, List.singleton_append]
    rintro x ⟨e', he', hx⟩ -
    rw [List.mem_singleton.1 he', hL e List.mem_cons_self] at hx
    exact List.not_mem_nil hx

/-- **Proposition 7.1(1)**, the indeterminates: a ground item is `λ⁺` (giving `φ_λ`), `λ⁻`
(giving `φ̄_λ`) or a ground term `t` (giving `[t]`), in exactly one way. -/
def groundItemEquiv :
    GroundItem Symbol ≃ GroundLocation Symbol ⊕ GroundLocation Symbol ⊕ GroundTerm Symbol where
  toFun
    | ⟨.term t, h⟩ => .inr (.inr ⟨t, h⟩)
    | ⟨.literal ⟨.pos, f, t⟩, h⟩ => .inl (f, ⟨t, h⟩)
    | ⟨.literal ⟨.neg, f, t⟩, h⟩ => .inr (.inl (f, ⟨t, h⟩))
  invFun
    | .inl l => l.literal .pos
    | .inr (.inl l) => l.literal .neg
    | .inr (.inr t) => ⟨.term t.1, t.2⟩
  left_inv x := by rcases x with ⟨_ | ⟨_ | _, f, t⟩, h⟩ <;> rfl
  right_inv y := by rcases y with ⟨f, t, h⟩ | ⟨f, t, h⟩ | ⟨t, h⟩ <;> rfl

end GroundConfigurations

section GroundAlgebra

open MvPolynomial

variable (k : Type*) [Field k] (Symbol : Type u)

/-- The range of `groundAlgHom`, a subalgebra of `Alg`. As a submodule it is `Alg_gr`, the span of
the ground configurations (`toSubmodule_groundSubalgebra`). -/
noncomputable def groundSubalgebra : Subalgebra k (ConfigurationAlgebra k Symbol) :=
  (groundAlgHom k Symbol).range

/-- The polynomial algebra on the ground items is the ground algebra. -/
noncomputable def groundAlgEquiv :
    MvPolynomial (GroundItem Symbol) k ≃ₐ[k] groundSubalgebra k Symbol :=
  AlgEquiv.ofInjective (groundAlgHom k Symbol) groundAlgHom_injective

/-- **Proposition 7.1(1)**, the indeterminates: `Alg_gr` is the polynomial algebra in the `φ_λ`,
the `φ̄_λ` and the `[t]`, for the locations `λ` and the ground terms `t` (`groundItemEquiv`). -/
noncomputable def groundPolynomialEquiv :
    MvPolynomial (GroundLocation Symbol ⊕ GroundLocation Symbol ⊕ GroundTerm Symbol) k ≃ₐ[k]
      groundSubalgebra k Symbol :=
  (MvPolynomial.renameEquiv k (groundItemEquiv (Symbol := Symbol)).symm).trans
    (groundAlgEquiv k Symbol)

variable {k Symbol}

theorem groundPolynomialEquiv_X
    (y : GroundLocation Symbol ⊕ GroundLocation Symbol ⊕ GroundTerm Symbol) :
    (groundPolynomialEquiv k Symbol (X y) : ConfigurationAlgebra k Symbol) =
      groundAlgHom k Symbol (X (groundItemEquiv.symm y)) := by
  rw [groundPolynomialEquiv, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  rfl

/-- `φ_λ`, the configuration `[λ⁺]`. -/
@[simp]
theorem groundPolynomialEquiv_X_pos (l : GroundLocation Symbol) :
    (groundPolynomialEquiv k Symbol (X (.inl l)) : ConfigurationAlgebra k Symbol) =
      MonoidAlgebra.single (mk [(l.literal .pos).1]) 1 := by
  rw [groundPolynomialEquiv_X, groundAlgHom_X]
  rfl

/-- `φ̄_λ`, the configuration `[λ⁻]`. -/
@[simp]
theorem groundPolynomialEquiv_X_neg (l : GroundLocation Symbol) :
    (groundPolynomialEquiv k Symbol (X (.inr (.inl l))) : ConfigurationAlgebra k Symbol) =
      MonoidAlgebra.single (mk [(l.literal .neg).1]) 1 := by
  rw [groundPolynomialEquiv_X, groundAlgHom_X]
  rfl

/-- `[t]`, the configuration of the ground term `t`. -/
@[simp]
theorem groundPolynomialEquiv_X_term (t : GroundTerm Symbol) :
    (groundPolynomialEquiv k Symbol (X (.inr (.inr t))) : ConfigurationAlgebra k Symbol) =
      MonoidAlgebra.single (mk [.term t.1]) 1 := by
  rw [groundPolynomialEquiv_X, groundAlgHom_X]
  rfl

/-- The product of the indeterminates of a multiset of ground items is its configuration. -/
theorem groundAlgHom_multiset_prod_X (m : Multiset (GroundItem Symbol)) :
    groundAlgHom k Symbol (m.map X).prod = MonoidAlgebra.single (groundConfiguration m) 1 := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, map_one, groundConfiguration_zero,
      MonoidAlgebra.one_def]
  | cons e m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, groundAlgHom_X,
      MonoidAlgebra.single_mul_single, mul_one, ← groundConfiguration_singleton,
      ← groundConfiguration_add, Multiset.singleton_add]

theorem mem_of_mem_vars_multiset_prod_X {m : Multiset (GroundItem Symbol)} {x : GroundItem Symbol}
    (hx : x ∈ ((m.map X).prod : MvPolynomial (GroundItem Symbol) k).vars) : x ∈ m := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, vars_one] at hx
    exact absurd hx (Finset.notMem_empty x)
  | cons e m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hx
    rcases Finset.mem_union.1 (vars_mul _ _ hx) with h | h
    · rw [vars_X, Finset.mem_singleton] at h
      exact h ▸ Multiset.mem_cons_self e m
    · exact Multiset.mem_cons_of_mem (ih h)

/-- **Proposition 7.1(1)**, `Alg_gr` is a subalgebra: the range of `groundAlgHom` is, as a
submodule, the span of the ground configurations, which is `Alg_gr`. -/
theorem toSubmodule_groundSubalgebra :
    Subalgebra.toSubmodule (groundSubalgebra k Symbol) =
      Submodule.span k (Set.range fun C : {C : Configuration Symbol // C.Ground} =>
        MonoidAlgebra.single C.1 (1 : k)) := by
  apply le_antisymm
  · rintro x ⟨p, rfl⟩
    change groundAlgHom k Symbol p ∈ _
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [groundAlgHom_monomial, ← mul_one (p.coeff s), ← smul_eq_mul,
      ← MonoidAlgebra.smul_single]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨_, ground_groundConfiguration _⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro x ⟨⟨C, hC⟩, rfl⟩
    obtain ⟨m, rfl⟩ := ground_iff_exists.1 hC
    exact ⟨(m.map X).prod, groundAlgHom_multiset_prod_X m⟩

/-- **Proposition 7.1(2)**: `cp_A` maps `Alg_gr` into itself. -/
theorem closure_mem_groundSubalgebra (A : Set Symbol) {x : ConfigurationAlgebra k Symbol}
    (hx : x ∈ groundSubalgebra k Symbol) : closure k A x ∈ groundSubalgebra k Symbol := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨groundEval A p, (closure_groundAlgHom A p).symm⟩

/-- **Proposition 7.1(2)**: `D_A` maps `Alg_gr` into itself. -/
theorem contraction_mem_groundSubalgebra (A : Set Symbol) {x : ConfigurationAlgebra k Symbol}
    (hx : x ∈ groundSubalgebra k Symbol) : contraction k A x ∈ groundSubalgebra k Symbol := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨groundLaplacian A p, (contraction_groundAlgHom A p).symm⟩

end GroundAlgebra

end Contraction
