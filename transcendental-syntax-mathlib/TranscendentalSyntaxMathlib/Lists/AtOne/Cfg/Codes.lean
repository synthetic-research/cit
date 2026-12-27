import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Relabelling
import TranscendentalSyntax.Terms.Lists

/-!
# Codes, and the cut of two clauses on one symbol

Paper III (Logic) at main 58454a2a: the codes of Definition 7.9 (LOG-095), and the computation of
Step 7 of the proof of Theorem 8.7 (LOG-132), where two clauses meet on one literal of `b` each
and their codes unify only when their size lists agree, as the remark after Definition 7.9 says.

* **Codes** (`CfgCodes.code`): `c_n(t) := lst(lst(t₁₁, …, t₁ₙ₁), …, lst(t_k1, …, t_knₖ))`, with
  `lst` the core's lists of terms (`Term.list nil`). A substitution acts list by list
  (`CfgCodes.subst_code`), and two codes are equal exactly when their lists are
  (`CfgCodes.code_inj`). For one list (`CfgCodes.singleCode`), two codes unify only if their
  lengths agree (`CfgCodes.eq_of_subst_singleCode_eq`), and then exactly when the terms unify one
  by one (`CfgCodes.subst_singleCode_eq_iff`); the code of distinct variables against the code of
  terms without these variables has the principal unifier that sends the variables to the terms
  (`CfgCodes.principal_singleCode`).
* **One link** (`CfgCodes.expectCount_linkFamily`): for two clauses with one literal on `b`
  each, `b⁺(u)` and `b⁻(w)`, if `u ≐ w` has the principal unifier `θ`, the expectation on `b` of
  their product is the rest of the two clauses under `θ`, once; if `u` and `w` do not unify, it is
  zero (`CfgCodes.expectCount_linkFamily_eq_zero`).
* **Configurations and series**: injective renamings of families keep their configuration
  (`CfgCodes.ofFamily_rename_injective`); a clause of one item without variables multiplies by
  prepending it (`CfgCodes.mk_mul_mk_of_vars_eq_nil`); relabelling and expectation act on sums of
  configurations term by term (`CfgCodes.relabel_tsum_smul_single`, `CfgCodes.expect_tsum_tsum`).

Package declarations used: `CfgSeries.expect`, `CfgSeries.expect_single`, `CfgSeries.expect_smul`,
`CfgSeries.expect_tsum`, `CfgSeries.ofCount`, `expectCount`, `expectCount_ofFamily` (from
`Lists/AtOne/Cfg/Expectation.lean`); `CfgSeries`, `CfgSeries.ext`, `CfgSeries.pushforward`,
`CfgSeries.pushforward_add`, `CfgSeries.pushforward_apply`, `CfgSeries.pushforward_single`,
`CfgSeries.pushforward_smul`, `CfgSeries.pushforward_tsum`, `CfgSeries.single`,
`CfgSeries.single_apply_of_ne`, `CfgSeries.smul_apply` (from `Lists/AtOne/Cfg/Product.lean`);
`CfgSeries.relabel` (from `Lists/AtOne/Cfg/Relabelling.lean`); `CfgWires.unifier`,
`CfgWires.unifier_apply`, `CfgWires.unifier_apply_of_not_mem`, `Configuration.ofFamily_sum_elim_eq`
(from `Lists/AtOne/Cfg/Wires.lean`); `Configuration.relabel` (from `Lists/AtOne/Relabelling.lean`);
`IsLiteralOn` (from `Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration`, `Configuration.mk`,
`Configuration.mk_mul_mk_of_apart`, `Configuration.ofFamily`, `Configuration.ofFamily_comp_equiv`,
`Configuration.ofFamily_rename`, `Configuration.ofMultiset`, `Configuration.ofMultiset_coe`,
`Item.rename_congr`, `VarOf`, `exists_perm_extend` (from
`Lists/ConfigurationAlgebra/Configuration.lean`); `IsClosed`, `IsMatching`, `IsMatching.isPair`,
`IsPair`, `Item.arg`, `Item.head`, `Solvable`, `Term.subst_eq_self`, `equation`, `equations`,
`isLiteralOn_iff_head`, `isMatching_singleton`, `mem_support`, `mem_support_singleton`, `residual`,
`residualFamily`, `residual_eq`, `solves_equations_iff`, `support` (from
`Lists/ConfigurationAlgebra/Matching.lean`); `mem_solvableMatchings`, `solvableMatchings` (from
`Lists/ConfigurationAlgebra/Operator.lean`).

Core declarations used: `FiniteUnification.Equation`, `FiniteUnification.FactorsThrough`,
`FiniteUnification.Principal`, `FiniteUnification.Solves`, `Item`, `Item.literal`, `Item.rename`,
`Item.subst`, `Item.vars`, `Sign`, `Sign.neg`, `Sign.pos`, `Term`, `Term.list`,
`Term.list_inj`, `Term.subst`, `Term.subst_list`, `Term.subst_var`, `Term.var`, `Term.vars`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification
open scoped ENNReal

universe u

namespace CfgCodes

section Codes

variable {Sym : Type u} (nil : Sym)

/-- **The code** of a list of lists of terms (Paper III at main 58454a2a, Definition 7.9,
LOG-095): `c_n(t) := lst(lst(t₁₁, …, t₁ₙ₁), …, lst(t_k1, …, t_knₖ))`, with `lst` the lists of
terms `Term.list nil`; the size list `n` is the list of the lengths. -/
def code (ts : List (List (Term Sym))) : Term Sym :=
  Term.list nil (ts.map (Term.list nil))

/-- A substitution acts on a code entry by entry. -/
theorem subst_code (θ : ℕ → Term Sym) (ts : List (List (Term Sym))) :
    (code nil ts).subst θ = code nil (ts.map (List.map (Term.subst θ))) := by
  rw [code, code, Term.subst_list, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => Term.subst_list nil θ t

/-- Two codes are equal exactly when their lists of lists are. -/
theorem code_inj {ts ts' : List (List (Term Sym))} : code nil ts = code nil ts' ↔ ts = ts' := by
  rw [code, code, Term.list_inj]
  exact (List.map_injective_iff.2 fun t t' h => Term.list_inj.1 h).eq_iff

/-- **Codes unify as their entries do** (Paper III at main 58454a2a, the remark after
Definition 7.9): a substitution equates two codes exactly when it equates their lists of lists
entry by entry; so codes of different size lists have no unifier. -/
theorem subst_code_eq_iff (θ : ℕ → Term Sym) {ts ts' : List (List (Term Sym))} :
    (code nil ts).subst θ = (code nil ts').subst θ ↔
      ts.map (List.map (Term.subst θ)) = ts'.map (List.map (Term.subst θ)) := by
  rw [subst_code, subst_code, code_inj]

/-- The code of one list of `n` terms, `c_{(n)}(t) = lst(lst(t₁, …, tₙ))`, for an interface with
one symbol. -/
abbrev singleCode {n : ℕ} (t : Fin n → Term Sym) : Term Sym :=
  code nil [List.ofFn t]

/-- Codes of one list unify only for lists of one length. -/
theorem eq_of_subst_singleCode_eq {θ : ℕ → Term Sym} {n m : ℕ} {t : Fin n → Term Sym}
    {t' : Fin m → Term Sym} (h : (singleCode nil t).subst θ = (singleCode nil t').subst θ) :
    n = m := by
  rw [subst_code_eq_iff] at h
  simpa using congrArg (fun l => (l.headD []).length) h

/-- Codes of two lists of one length unify as their entries do. -/
theorem subst_singleCode_eq_iff {θ : ℕ → Term Sym} {n : ℕ} {t t' : Fin n → Term Sym} :
    (singleCode nil t).subst θ = (singleCode nil t').subst θ ↔
      ∀ j, (t j).subst θ = (t' j).subst θ := by
  rw [subst_code_eq_iff]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, List.map_ofFn,
    List.ofFn_inj]
  exact funext_iff

/-- **The unifier of two codes of one length** (Paper III at main 58454a2a, the remark after
Definition 7.9): the code of `t` against the code of fresh variables `y_j = v j` has the
principal unifier `y_j ↦ t j`. -/
theorem principal_singleCode {n : ℕ} (t : Fin n → Term Sym) {v : Fin n → ℕ}
    (hv : Function.Injective v) (ht : ∀ i, ∀ x ∈ (t i).vars, x ∉ Set.range v) :
    Principal [(singleCode nil t, singleCode nil fun j => .var (v j))]
      (CfgWires.unifier t v (Equiv.refl _)) := by
  have hfix : ∀ i, (t i).subst (CfgWires.unifier t v (Equiv.refl _)) = t i := fun i =>
    Contraction.Term.subst_eq_self fun x hx => CfgWires.unifier_apply_of_not_mem _ (ht i x hx)
  have hwire : ∀ j, CfgWires.unifier t v (Equiv.refl _) (v j) = t j :=
    CfgWires.unifier_apply hv _
  refine ⟨fun q hq => ?_, fun ρ hρ => ⟨ρ, fun x => ?_⟩⟩
  · rw [List.mem_singleton] at hq
    subst hq
    exact (subst_singleCode_eq_iff nil).2 fun j => by rw [hfix, Term.subst_var, hwire]
  · have h := (subst_singleCode_eq_iff nil).1 (hρ _ (List.mem_singleton_self _))
    by_cases hx : x ∈ Set.range v
    · obtain ⟨j, rfl⟩ := hx
      rw [hwire]
      have hj := h j
      rw [Term.subst_var] at hj
      exact hj.symm
    · rw [CfgWires.unifier_apply_of_not_mem _ hx, Term.subst_var]

end Codes

/-! ## One link -/

section OneLink

variable {S : Type u} {μ ν : Type*}

/-- Two lists with one literal on `b` each, `b⁺(u)` after the items `f` and `b⁻(w)` after the
items `g`, side by side. -/
def linkFamily (b : S) (f : μ → Item S) (u : Term S) (g : ν → Item S) (w : Term S) :
    (μ ⊕ Unit) ⊕ (ν ⊕ Unit) → Item S :=
  Sum.elim (Sum.elim f fun _ => .literal ⟨.pos, b, u⟩) (Sum.elim g fun _ => .literal ⟨.neg, b, w⟩)

/-- The link of the two literals on `b`, positive end first. -/
def link : ((μ ⊕ Unit) ⊕ (ν ⊕ Unit)) × ((μ ⊕ Unit) ⊕ (ν ⊕ Unit)) :=
  (.inl (.inr ()), .inr (.inr ()))

variable {b : S} {f : μ → Item S} {u : Term S} {g : ν → Item S} {w : Term S}

/-- **The one pair on `b`** is the link of the two literals on `b`. -/
theorem isPair_linkFamily_iff (hf : ∀ i, ¬IsLiteralOn {b} (f i))
    (hg : ∀ j, ¬IsLiteralOn {b} (g j)) {P : ((μ ⊕ Unit) ⊕ (ν ⊕ Unit)) × ((μ ⊕ Unit) ⊕ (ν ⊕ Unit))} :
    IsPair {b} (linkFamily b f u g w) P ↔ P = link := by
  constructor
  · rintro ⟨c, hc, h₁, h₂⟩
    rw [Set.mem_singleton_iff] at hc
    subst hc
    obtain ⟨P₁, P₂⟩ := P
    have e₁ : P₁ = .inl (.inr ()) := by
      rcases P₁ with (i | ⟨⟩) | (j | ⟨⟩)
      · exact absurd (isLiteralOn_iff_head.2 ⟨_, _, h₁, rfl⟩) (hf i)
      · rfl
      · exact absurd (isLiteralOn_iff_head.2 ⟨_, _, h₁, rfl⟩) (hg j)
      · simp [linkFamily, Item.head] at h₁
    have e₂ : P₂ = .inr (.inr ()) := by
      rcases P₂ with (i | ⟨⟩) | (j | ⟨⟩)
      · exact absurd (isLiteralOn_iff_head.2 ⟨_, _, h₂, rfl⟩) (hf i)
      · simp [linkFamily, Item.head] at h₂
      · exact absurd (isLiteralOn_iff_head.2 ⟨_, _, h₂, rfl⟩) (hg j)
      · rfl
    rw [e₁, e₂]
    rfl
  · rintro rfl
    exact ⟨b, rfl, rfl, rfl⟩

/-- The one equation of the link, `u ≐ w`. -/
theorem equations_link :
    equations (linkFamily b f u g w) {link} = [(u, w)] := by
  rw [equations, Finset.toList_singleton]
  rfl

section Decidable

variable [DecidableEq μ] [DecidableEq ν]

/-- The literals on `b` are the two ends of the link. -/
theorem mem_support_link_of_isLiteralOn (hf : ∀ i, ¬IsLiteralOn {b} (f i))
    (hg : ∀ j, ¬IsLiteralOn {b} (g j)) {r : (μ ⊕ Unit) ⊕ (ν ⊕ Unit)}
    (hr : IsLiteralOn {b} (linkFamily b f u g w r)) : r ∈ support {link} := by
  rw [mem_support_singleton]
  rcases r with (i | ⟨⟩) | (j | ⟨⟩)
  · exact absurd hr (hf i)
  · exact .inl rfl
  · exact absurd hr (hg j)
  · exact .inr rfl

/-- The items off the link, in the order of the two lists. -/
def offLink : μ ⊕ ν → {r : (μ ⊕ Unit) ⊕ (ν ⊕ Unit) // r ∉ support {link}}
  | .inl i => ⟨.inl (.inl i), by rw [mem_support_singleton]; simp [link]⟩
  | .inr j => ⟨.inr (.inl j), by rw [mem_support_singleton]; simp [link]⟩

/-- The indices off the link are the items of `f` and of `g`. -/
theorem offLink_bijective : Function.Bijective (offLink : μ ⊕ ν → _) := by
  constructor
  · rintro (i | j) (i' | j') h <;> simp [offLink] at h <;> simp [h]
  · rintro ⟨r, hr⟩
    rw [mem_support_singleton] at hr
    rcases r with (i | ⟨⟩) | (j | ⟨⟩)
    · exact ⟨.inl i, rfl⟩
    · exact absurd (.inl rfl) hr
    · exact ⟨.inr j, rfl⟩
    · exact absurd (.inr rfl) hr

end Decidable

variable [Fintype μ] [Fintype ν]

/-- **One link** (Paper II's contraction along one pair): two lists with one literal on `b`
each, of opposite signs, whose arguments `u` and `w` have the principal unifier `θ`, have on `b`
one complete solvable matching, the link, whose contraction is their other items under `θ`. -/
theorem expectCount_linkFamily (hf : ∀ i, ¬IsLiteralOn {b} (f i))
    (hg : ∀ j, ¬IsLiteralOn {b} (g j)) {θ : ℕ → Term S} (hθ : Principal [(u, w)] θ) :
    expectCount {b} (Configuration.ofFamily (linkFamily b f u g w)) =
      Finsupp.single (Configuration.ofFamily
        (Sum.elim (fun i => (f i).subst θ) fun j => (g j).subst θ)) 1 := by
  classical
  rw [expectCount_ofFamily]
  have hset : ((solvableMatchings {b} (linkFamily b f u g w)).filter fun M =>
      IsClosed {b} (linkFamily b f u g w) M) = {{link}} := by
    ext M
    simp only [Finset.mem_filter, mem_solvableMatchings, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hM, -⟩, hcl⟩
      have hsub : ∀ Q ∈ M, Q = link := fun Q hQ =>
        (isPair_linkFamily_iff hf hg).1 (hM.isPair Q hQ)
      obtain ⟨Q, hQ, -⟩ := mem_support.1 (hcl (.inl (.inr ())) (show b ∈ ({b} : Set S) from rfl))
      ext Q'
      rw [Finset.mem_singleton]
      exact ⟨hsub Q', fun h => h ▸ hsub Q hQ ▸ hQ⟩
    · rintro rfl
      refine ⟨⟨isMatching_singleton.2 ((isPair_linkFamily_iff hf hg).2 rfl), θ, ?_⟩,
        fun r hr => mem_support_link_of_isLiteralOn hf hg hr⟩
      rw [equations_link]
      exact hθ.1
  rw [hset, Finset.sum_singleton, residual_eq (equations_link (b := b) ▸ hθ),
    ← Configuration.ofFamily_comp_equiv (Equiv.ofBijective _ offLink_bijective)]
  congr 2
  funext x
  rcases x with i | j <;> rfl

/-- Two lists whose literals on `b` do not unify have no complete solvable matching on `b`. -/
theorem expectCount_linkFamily_eq_zero (hf : ∀ i, ¬IsLiteralOn {b} (f i))
    (hg : ∀ j, ¬IsLiteralOn {b} (g j)) (h : ∀ ρ : ℕ → Term S, u.subst ρ ≠ w.subst ρ) :
    expectCount {b} (Configuration.ofFamily (linkFamily b f u g w)) = 0 := by
  classical
  rw [expectCount_ofFamily]
  refine Finset.sum_eq_zero fun M hM => ?_
  exfalso
  rw [Finset.mem_filter, mem_solvableMatchings] at hM
  obtain ⟨⟨hM, ρ, hρ⟩, hcl⟩ := hM
  obtain ⟨Q, hQ, -⟩ := mem_support.1 (hcl (.inl (.inr ())) (show b ∈ ({b} : Set S) from rfl))
  have hQ' : Q = link := (isPair_linkFamily_iff hf hg).1 (hM.isPair Q hQ)
  subst hQ'
  exact h ρ ((solves_equations_iff.1 hρ) _ hQ)

end OneLink

/-! ## Configurations and series -/

section Helpers

variable {S : Type u}

/-- Renaming a family injectively does not change its configuration (as
`Configuration.ofFamily_rename_of_injective` of `Lists/Families/Copies.lean`, which `Lists/AtOne`
does not import). -/
theorem ofFamily_rename_injective {ι : Type*} [Fintype ι] {f : ℕ → ℕ}
    (hf : Function.Injective f) (e : ι → Item S) :
    Configuration.ofFamily (fun i => (e i).rename f) = Configuration.ofFamily e := by
  classical
  let T : Finset ℕ := Finset.univ.biUnion fun i => (e i).vars.toFinset
  obtain ⟨σ, hσ, -⟩ := exists_perm_extend (S := T) (V := T ∪ T.image f) (f := f)
    Finset.subset_union_left
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem f hx)) hf.injOn
  rw [← Configuration.ofFamily_rename σ e]
  congr 1
  funext i
  refine Contraction.Item.rename_congr fun x hx => (hσ x ?_).symm
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, List.mem_toFinset.2 hx⟩

/-- Two items, as a family over `Unit ⊕ Unit`. -/
theorem ofFamily_pair (x y : Item S) :
    Configuration.ofFamily (Sum.elim (fun _ : Unit => x) fun _ : Unit => y) =
      Configuration.mk [x, y] := by
  rw [Configuration.ofFamily_sum_elim_eq, ← Configuration.ofMultiset_coe]
  rfl

/-- The variables of a list of terms are those of its terms. -/
theorem mem_vars_list (nil : S) {x : ℕ} {ts : List (Term S)} :
    x ∈ (Term.list nil ts).vars ↔ ∃ t ∈ ts, x ∈ t.vars := by
  induction ts with
  | nil => simp [Term.vars]
  | cons t ts ih => simp [Term.vars, ih]

/-- The variables of the code of one list are those of its terms. -/
theorem mem_vars_singleCode (nil : S) {x n : ℕ} {t : Fin n → Term S} :
    x ∈ (singleCode nil t).vars ↔ ∃ j, x ∈ (t j).vars := by
  simp only [singleCode, code, List.map_cons, List.map_nil]
  rw [mem_vars_list]
  simp only [List.mem_singleton, exists_eq_left]
  rw [mem_vars_list]
  simp [List.mem_ofFn]

/-- A substitution acts on the code of one list term by term. -/
theorem subst_singleCode (nil : S) (θ : ℕ → Term S) {n : ℕ} (t : Fin n → Term S) :
    (singleCode nil t).subst θ = singleCode nil fun j => (t j).subst θ := by
  rw [subst_code]
  simp [List.map_ofFn, Function.comp_def]

/-- The configuration of a series of weight `w • [K]` at a configuration of nonzero weight. -/
theorem eq_of_smul_single_ne_zero {w : ℝ≥0∞} {K E : Configuration S}
    (h : (w • CfgSeries.single K 1) E ≠ 0) : E = K := by
  by_contra hE
  exact h (by rw [CfgSeries.smul_apply, CfgSeries.single_apply_of_ne hE, mul_zero])

/-- The configuration of a series `[K]` of weight `w` at a configuration of nonzero weight. -/
theorem eq_of_single_ne_zero {w : ℝ≥0∞} {K E : Configuration S}
    (h : CfgSeries.single K w E ≠ 0) : E = K := by
  by_contra hE
  exact h (CfgSeries.single_apply_of_ne hE w)

/-- The image of a finite sum of series is the sum of their images. -/
theorem pushforward_finset_sum (F : Configuration S → Configuration S) {ι : Type*}
    (s : Finset ι) (f : ι → CfgSeries S) :
    CfgSeries.pushforward F (∑ i ∈ s, f i) = ∑ i ∈ s, CfgSeries.pushforward F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext D
    simp [CfgSeries.pushforward_apply]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, CfgSeries.pushforward_add, ih]

/-- A one-item configuration without variables, times any configuration. -/
theorem mk_mul_mk_of_vars_eq_nil {x : Item S} (hx : x.vars = []) (L : List (Item S)) :
    Configuration.mk [x] * Configuration.mk L = Configuration.mk (x :: L) :=
  Configuration.mk_mul_mk_of_apart fun y ⟨e, he, hy⟩ => by
    rw [List.mem_singleton] at he
    subst he
    simp [hx] at hy

/-- Relabelling a sum of configurations relabels each. -/
theorem relabel_tsum_smul_single (ρ : S → S) {ι : Type*} (w : ι → ℝ≥0∞)
    (K : ι → Configuration S) :
    CfgSeries.relabel ρ (∑' i, w i • CfgSeries.single (K i) 1) =
      ∑' i, w i • CfgSeries.single ((K i).relabel ρ) 1 := by
  unfold CfgSeries.relabel
  rw [CfgSeries.pushforward_tsum]
  simp only [CfgSeries.pushforward_smul, CfgSeries.pushforward_single]

/-- The expectation of a double sum of configurations. -/
theorem expect_tsum_tsum (A : Set S) {ι κ : Type*} (w : ι → κ → ℝ≥0∞)
    (K : ι → κ → Configuration S) :
    CfgSeries.expect A (∑' i, ∑' k, w i k • CfgSeries.single (K i k) 1) =
      ∑' i, ∑' k, w i k • CfgSeries.ofCount (expectCount A (K i k)) := by
  rw [CfgSeries.expect_tsum]
  refine tsum_congr fun i => ?_
  rw [CfgSeries.expect_tsum]
  refine tsum_congr fun k => ?_
  rw [CfgSeries.expect_smul, CfgSeries.expect_single, one_smul]

end Helpers

end CfgCodes

end Contraction.AtOne
