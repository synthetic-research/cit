import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import TranscendentalSyntax.Terms.Unification.StagedUnification
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Algebra
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Unifier

/-!
# Pairs, matchings and contraction

The contraction paper at a38b294d, Section 2: Definition 2.6 (pairs, matchings and contraction),
the well-definedness remark after it, Lemma 2.8 (contracting in stages) and Lemma 2.9 (separate
factors).

A configuration is represented by a family `e : ι → Item Symbol` over a finite type of positions
(`ofFamily`). A *pair on `A`* (`IsPair`) is a pair of positions `(p, q)` with `e p = f⁺(t)` and
`e q = f⁻(u)` for a symbol `f ∈ A`: the paper's unordered pair `{p, q}`, written with its positive
end first. Its equation is `t ≐ u` (`equation`). A *matching* (`IsMatching`) is a finite set of
pairs no two of which share a position; its equations are `equations`, it is *solvable*
(`Solvable`) when they have a unifier, and *closed* on `A` (`IsClosed`) when every literal on `A`
lies in one of its pairs. The *contraction* `C/M` (`residual`) is the configuration of the items
outside the pairs (`support`), with a principal unifier of the equations applied
(`residualFamily`).

* The contraction does not depend on the principal unifier (`residual_eq`; the paper uses a tidy
  one, and any two principal unifiers differ on finitely many variables by a renaming,
  `exists_perm_of_principal`), nor on the representing family (`residual_mapPairs`, with
  `isMatching_mapPairs` and `solvable_mapPairs`).
* **Lemma 2.8** (`solvable_residualFamily_iff`, `residual_residualFamily`): the positions of `C/M₁`
  are those of `C` outside the pairs of `M₁`, so a matching `M₂` of `C/M₁` is a matching of `C`
  (`liftPairs`, `isMatching_residualFamily`) disjoint from `M₁`; `M₁ ∪ M₂` is solvable exactly when
  `M₂` is solvable in `C/M₁`, and then `C/(M₁ ∪ M₂) = (C/M₁)/M₂`. Subsets of solvable matchings are
  solvable (`Solvable.mono`).
* **Lemma 2.9** (`isMatching_sumPairs`, `solvable_sumPairs`, `residual_sumPairs`): for families
  with no variable in common, matchings of the two are a matching of the family side by side,
  solvable exactly when both are, with contraction the product of the two contractions.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification Configuration

universe u

variable {Symbol : Type u}

/-! ## Heads and arguments of items -/

namespace Item

/-- The sign and the symbol of a literal; nothing for a term. -/
def head : Item Symbol → Option (Sign × Symbol)
  | .term _ => none
  | .literal a => some (a.sign, a.symbol)

@[simp] theorem head_subst (θ : ℕ → Term Symbol) (x : Item Symbol) :
    Item.head (x.subst θ) = Item.head x := by
  cases x <;> rfl

@[simp] theorem head_rename (f : ℕ → ℕ) (x : Item Symbol) :
    Item.head (x.rename f) = Item.head x :=
  head_subst _ x

/-- The argument of an item: the term itself, or the argument of the literal. -/
def arg : Item Symbol → Term Symbol
  | .term t => t
  | .literal a => a.arg

theorem arg_subst (θ : ℕ → Term Symbol) (x : Item Symbol) :
    Item.arg (x.subst θ) = (Item.arg x).subst θ := by
  cases x <;> rfl

theorem vars_eq_arg_vars (x : Item Symbol) : x.vars = (Item.arg x).vars := by
  cases x <;> rfl

end Item

theorem isLiteralOn_iff_head {A : Set Symbol} {x : Item Symbol} :
    IsLiteralOn A x ↔ ∃ s f, Item.head x = some (s, f) ∧ f ∈ A := by
  cases x with
  | term t => simp [IsLiteralOn, Item.head]
  | literal a => simp [IsLiteralOn, Item.head]

/-! ## Pairs and matchings -/

section Pairs

variable {ι : Type*}

/-- A *pair on `A`* of the family `e` (Definition 2.6): a position `p` with `e p = f⁺(t)` and a
position `q` with `e q = f⁻(u)`, for a symbol `f ∈ A`. -/
def IsPair (A : Set Symbol) (e : ι → Item Symbol) (P : ι × ι) : Prop :=
  ∃ f ∈ A, Item.head (e P.1) = some (.pos, f) ∧ Item.head (e P.2) = some (.neg, f)

theorem IsPair.isLiteralOn_fst {A : Set Symbol} {e : ι → Item Symbol} {P : ι × ι}
    (h : IsPair A e P) : IsLiteralOn A (e P.1) := by
  obtain ⟨f, hf, h₁, -⟩ := h
  exact isLiteralOn_iff_head.2 ⟨_, f, h₁, hf⟩

theorem IsPair.isLiteralOn_snd {A : Set Symbol} {e : ι → Item Symbol} {P : ι × ι}
    (h : IsPair A e P) : IsLiteralOn A (e P.2) := by
  obtain ⟨f, hf, -, h₂⟩ := h
  exact isLiteralOn_iff_head.2 ⟨_, f, h₂, hf⟩

/-- The positive end of a pair is never the negative end of a pair. -/
theorem IsPair.fst_ne_snd {A B : Set Symbol} {e : ι → Item Symbol} {P Q : ι × ι}
    (hP : IsPair A e P) (hQ : IsPair B e Q) : P.1 ≠ Q.2 := by
  obtain ⟨f, -, h₁, -⟩ := hP
  obtain ⟨g, -, -, h₂⟩ := hQ
  intro h
  rw [h, h₂] at h₁
  simp at h₁

theorem IsPair.mono {A B : Set Symbol} {e : ι → Item Symbol} {P : ι × ι} (h : IsPair A e P)
    (hAB : A ⊆ B) : IsPair B e P := by
  obtain ⟨f, hf, h₁, h₂⟩ := h
  exact ⟨f, hAB hf, h₁, h₂⟩

/-- A pair on `A ∪ B` is a pair on `A` or a pair on `B`. -/
theorem isPair_union {A B : Set Symbol} {e : ι → Item Symbol} {P : ι × ι} :
    IsPair (A ∪ B) e P ↔ IsPair A e P ∨ IsPair B e P := by
  constructor
  · rintro ⟨f, hf | hf, h₁, h₂⟩
    · exact .inl ⟨f, hf, h₁, h₂⟩
    · exact .inr ⟨f, hf, h₁, h₂⟩
  · rintro (h | h)
    · exact h.mono Set.subset_union_left
    · exact h.mono Set.subset_union_right

/-- A pair is on one set of symbols only, among disjoint ones. -/
theorem IsPair.not_isPair_of_disjoint {A B : Set Symbol} {e : ι → Item Symbol} {P : ι × ι}
    (h : IsPair A e P) (hAB : Disjoint A B) : ¬ IsPair B e P := by
  obtain ⟨f, hf, h₁, -⟩ := h
  rintro ⟨g, hg, h₁', -⟩
  rw [h₁] at h₁'
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h₁'
  exact Set.disjoint_left.1 hAB hf (h₁' ▸ hg)

/-- A *matching on `A`* of the family `e` (Definition 2.6): a finite set of pairs on `A`, no two of
which share a position. The positive end of a pair is never the negative end of another, so it
suffices that distinct pairs have distinct positive ends and distinct negative ends. -/
structure IsMatching (A : Set Symbol) (e : ι → Item Symbol) (M : Finset (ι × ι)) : Prop where
  isPair : ∀ P ∈ M, IsPair A e P
  fst_inj : ∀ P ∈ M, ∀ Q ∈ M, P.1 = Q.1 → P = Q
  snd_inj : ∀ P ∈ M, ∀ Q ∈ M, P.2 = Q.2 → P = Q

theorem IsMatching.subset {A : Set Symbol} {e : ι → Item Symbol} {M M' : Finset (ι × ι)}
    (h : IsMatching A e M) (h' : M' ⊆ M) : IsMatching A e M' :=
  ⟨fun P hP => h.isPair P (h' hP), fun P hP Q hQ => h.fst_inj P (h' hP) Q (h' hQ),
    fun P hP Q hQ => h.snd_inj P (h' hP) Q (h' hQ)⟩

theorem isMatching_empty (A : Set Symbol) (e : ι → Item Symbol) : IsMatching A e ∅ :=
  ⟨by simp, by simp, by simp⟩

theorem isMatching_singleton {A : Set Symbol} {e : ι → Item Symbol} {P : ι × ι} :
    IsMatching A e {P} ↔ IsPair A e P :=
  ⟨fun h => h.isPair P (Finset.mem_singleton_self P), fun h => ⟨by simpa using h, by simp, by simp⟩⟩

/-- Distinct pairs of a matching share no position. -/
theorem IsMatching.disjoint {A : Set Symbol} {e : ι → Item Symbol} {M : Finset (ι × ι)}
    (h : IsMatching A e M) {P Q : ι × ι} (hP : P ∈ M) (hQ : Q ∈ M) (hPQ : P ≠ Q) :
    P.1 ≠ Q.1 ∧ P.1 ≠ Q.2 ∧ P.2 ≠ Q.1 ∧ P.2 ≠ Q.2 :=
  ⟨fun h' => hPQ (h.fst_inj P hP Q hQ h'), (h.isPair P hP).fst_ne_snd (h.isPair Q hQ),
    fun h' => (h.isPair Q hQ).fst_ne_snd (h.isPair P hP) h'.symm,
    fun h' => hPQ (h.snd_inj P hP Q hQ h')⟩

/-- The equation `t ≐ u` of a pair `(p, q)` with `e p = f⁺(t)` and `e q = f⁻(u)`. -/
def equation (e : ι → Item Symbol) (P : ι × ι) : Equation Symbol :=
  (Item.arg (e P.1), Item.arg (e P.2))

/-- The equations of a set of pairs. -/
noncomputable def equations (e : ι → Item Symbol) (M : Finset (ι × ι)) : List (Equation Symbol) :=
  M.toList.map (equation e)

theorem mem_equations {e : ι → Item Symbol} {M : Finset (ι × ι)} {q : Equation Symbol} :
    q ∈ equations e M ↔ ∃ P ∈ M, equation e P = q := by
  simp [equations]

theorem solves_equations_iff {e : ι → Item Symbol} {M : Finset (ι × ι)} {ρ : ℕ → Term Symbol} :
    Solves (equations e M) ρ ↔ ∀ P ∈ M, (Item.arg (e P.1)).subst ρ = (Item.arg (e P.2)).subst ρ := by
  constructor
  · intro h P hP
    exact h _ (mem_equations.2 ⟨P, hP, rfl⟩)
  · intro h q hq
    obtain ⟨P, hP, rfl⟩ := mem_equations.1 hq
    exact h P hP

/-- A set of pairs is *solvable* when its equations have a unifier (Definition 2.6). -/
def Solvable (e : ι → Item Symbol) (M : Finset (ι × ι)) : Prop :=
  ∃ ρ, Solves (equations e M) ρ

/-- Every subset of a solvable set of pairs is solvable. -/
theorem Solvable.mono {e : ι → Item Symbol} {M M' : Finset (ι × ι)} (h : Solvable e M)
    (h' : M' ⊆ M) : Solvable e M' := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨ρ, solves_equations_iff.2 fun P hP => solves_equations_iff.1 hρ P (h' hP)⟩

theorem solvable_empty (e : ι → Item Symbol) : Solvable e ∅ :=
  ⟨Term.var, solves_equations_iff.2 (by simp)⟩

/-- The variables of the equations of a set of pairs are variables of the family. -/
theorem fVarOf_of_usedIn {e : ι → Item Symbol} {M : Finset (ι × ι)} {x : ℕ}
    (h : UsedIn x (equations e M)) : FVarOf x e := by
  obtain ⟨q, hq, hx⟩ := h
  obtain ⟨P, -, rfl⟩ := mem_equations.1 hq
  rcases hx with hx | hx
  · exact ⟨P.1, by rw [Item.vars_eq_arg_vars]; exact hx⟩
  · exact ⟨P.2, by rw [Item.vars_eq_arg_vars]; exact hx⟩

/-- A tidy unifier of the equations of a set of pairs keeps the variables of the family. -/
theorem fVarOf_subst_of_tidy {e : ι → Item Symbol} {M : Finset (ι × ι)} {θ : ℕ → Term Symbol}
    (ht : Tidy (equations e M) θ) {i : ι} {y : ℕ} (hy : y ∈ ((e i).subst θ).vars) : FVarOf y e := by
  obtain ⟨x, hx, hyx⟩ := TranscendentalSyntax.Item.mem_vars_subst.1 hy
  by_cases hxE : UsedIn x (equations e M)
  · exact fVarOf_of_usedIn (ht.2 x hxE y hyx)
  · rw [ht.1 x hxE] at hyx
    simp only [Term.vars, List.mem_singleton] at hyx
    exact ⟨i, hyx ▸ hx⟩

open Classical in
/-- A principal unifier of the equations of a set of pairs, when they have one. -/
noncomputable def unifierOf (e : ι → Item Symbol) (M : Finset (ι × ι)) : ℕ → Term Symbol :=
  if h : ∃ θ, Principal (equations e M) θ then h.choose else Term.var

theorem principal_unifierOf {e : ι → Item Symbol} {M : Finset (ι × ι)} (h : Solvable e M) :
    Principal (equations e M) (unifierOf e M) := by
  have hex : ∃ θ, Principal (equations e M) θ := exists_principal h
  simp only [unifierOf, hex, ↓reduceDIte]
  exact hex.choose_spec

variable [DecidableEq ι]

/-- The positions of the pairs of a set of pairs. -/
def support (M : Finset (ι × ι)) : Finset ι := M.image Prod.fst ∪ M.image Prod.snd

theorem mem_support {M : Finset (ι × ι)} {i : ι} : i ∈ support M ↔ ∃ P ∈ M, P.1 = i ∨ P.2 = i := by
  simp only [support, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact ⟨P, hP, .inl rfl⟩
    · exact ⟨P, hP, .inr rfl⟩
  · rintro ⟨P, hP, h | h⟩
    · exact .inl ⟨P, hP, h⟩
    · exact .inr ⟨P, hP, h⟩

theorem fst_mem_support {M : Finset (ι × ι)} {P : ι × ι} (h : P ∈ M) : P.1 ∈ support M :=
  mem_support.2 ⟨P, h, .inl rfl⟩

theorem snd_mem_support {M : Finset (ι × ι)} {P : ι × ι} (h : P ∈ M) : P.2 ∈ support M :=
  mem_support.2 ⟨P, h, .inr rfl⟩

theorem support_union (M M' : Finset (ι × ι)) : support (M ∪ M') = support M ∪ support M' := by
  ext i
  simp only [mem_support, Finset.mem_union]
  constructor
  · rintro ⟨P, hP | hP, h⟩
    · exact .inl ⟨P, hP, h⟩
    · exact .inr ⟨P, hP, h⟩
  · rintro (⟨P, hP, h⟩ | ⟨P, hP, h⟩)
    · exact ⟨P, .inl hP, h⟩
    · exact ⟨P, .inr hP, h⟩

theorem mem_support_union {M M' : Finset (ι × ι)} {i : ι} :
    i ∈ support (M ∪ M') ↔ i ∈ support M ∨ i ∈ support M' := by
  rw [support_union, Finset.mem_union]

theorem mem_support_singleton {P : ι × ι} {i : ι} : i ∈ support {P} ↔ P.1 = i ∨ P.2 = i := by
  simp [mem_support]

/-- A matching is *closed* on `A` when every literal on `A` lies in one of its pairs
(Definition 2.6). -/
def IsClosed (A : Set Symbol) (e : ι → Item Symbol) (M : Finset (ι × ι)) : Prop :=
  ∀ i, IsLiteralOn A (e i) → i ∈ support M

/-- The *residual family* of a set of pairs under a substitution: the items outside its pairs,
with the substitution applied. -/
def residualFamily (e : ι → Item Symbol) (M : Finset (ι × ι)) (θ : ℕ → Term Symbol) :
    {i // i ∉ support M} → Item Symbol :=
  fun r => (e r.1).subst θ

variable [Fintype ι]

/-- The *contraction* `C/M` of the configuration of `e` along a solvable matching `M`
(Definition 2.6): the configuration of the items outside the pairs of `M`, with a principal
unifier of the equations of `M` applied. Also called the *residual* of `M`. -/
noncomputable def residual (e : ι → Item Symbol) (M : Finset (ι × ι)) : Configuration Symbol :=
  ofFamily (residualFamily e M (unifierOf e M))

/-- The contraction does not depend on the principal unifier. -/
theorem residual_eq {e : ι → Item Symbol} {M : Finset (ι × ι)} {θ : ℕ → Term Symbol}
    (hθ : Principal (equations e M) θ) : residual e M = ofFamily (residualFamily e M θ) := by
  classical
  have h₀ := principal_unifierOf (e := e) (M := M) ⟨θ, hθ.1⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_principal h₀ hθ
    (Finset.univ.biUnion fun i => (e i).vars.toFinset)
  rw [residual, ← ofFamily_rename σ (residualFamily e M (unifierOf e M))]
  congr 1
  funext r
  simp only [residualFamily, TranscendentalSyntax.Item.rename,
    TranscendentalSyntax.Item.subst_comp]
  refine TranscendentalSyntax.Item.subst_congr fun x hx => ?_
  rw [hσ x (Finset.mem_biUnion.2 ⟨r.1, Finset.mem_univ _, List.mem_toFinset.2 hx⟩)]
  rfl

/-- A contraction is `A`-free exactly when no item outside the pairs is a literal on `A`. -/
theorem free_residual {A : Set Symbol} {e : ι → Item Symbol} {M : Finset (ι × ι)} :
    Free A (residual e M) ↔ ∀ i, i ∉ support M → ¬ IsLiteralOn A (e i) := by
  rw [residual, free_ofFamily]
  simp only [residualFamily, isLiteralOn_subst, Subtype.forall]

/-- The contraction of a configuration along a matching on `A` is `A`-free exactly when the
matching is closed (the proof of Proposition 5.2). -/
theorem free_residual_iff_isClosed {A : Set Symbol} {e : ι → Item Symbol} {M : Finset (ι × ι)} :
    Free A (residual e M) ↔ IsClosed A e M := by
  rw [free_residual]
  exact ⟨fun h i hi => by_contra fun h' => h i h' hi, fun h i hi hA => hi (h i hA)⟩

/-- The contraction along no pair is the configuration itself. -/
theorem residual_empty (e : ι → Item Symbol) : residual e ∅ = ofFamily e := by
  have h₀ : equations e (∅ : Finset (ι × ι)) = [] := by simp [equations]
  rw [residual_eq (h₀ ▸ principal_empty)]
  let γ : {i // i ∉ support (∅ : Finset (ι × ι))} ≃ ι :=
    Equiv.subtypeUnivEquiv fun i => by simp [support]
  rw [← ofFamily_comp_equiv γ.symm]
  congr 1
  funext i
  simp [residualFamily, γ]

end Pairs

/-! ## Changing the representing family -/

/-- A principal unifier of a renamed system, from one of the system. -/
theorem principal_renameEquations {E : List (Equation Symbol)} {θ : ℕ → Term Symbol}
    (σ : Equiv.Perm ℕ) (hθ : Principal E θ) :
    Principal (renameEquations σ E) fun x => θ (σ.symm x) := by
  have hE : renameEquations σ.symm (renameEquations σ E) = E := by
    simp only [renameEquations, transform, List.map_map]
    conv_rhs => rw [← List.map_id E]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply, Term.subst_comp, Term.subst_var, Equiv.symm_apply_apply,
      Term.subst_id, id_eq]
  exact Principal.of_rename (f := σ.symm) (g := σ) (fun x => σ.apply_symm_apply x)
    (by rw [hE]; exact hθ)

section Transport

variable {ι κ : Type*}

/-- Pairs of positions carried along an equivalence of positions. -/
def mapPairs (β : ι ≃ κ) (M : Finset (ι × ι)) : Finset (κ × κ) :=
  M.map (β.prodCongr β).toEmbedding

theorem mem_mapPairs' {β : ι ≃ κ} {M : Finset (ι × ι)} {Q : κ × κ} :
    Q ∈ mapPairs β M ↔ (β.symm Q.1, β.symm Q.2) ∈ M := by
  rw [mapPairs, Finset.mem_map_equiv]
  rfl

theorem mem_mapPairs {β : ι ≃ κ} {M : Finset (ι × ι)} {P : ι × ι} :
    (β P.1, β P.2) ∈ mapPairs β M ↔ P ∈ M := by
  rw [mem_mapPairs']
  simp only [Equiv.symm_apply_apply]

variable {e : ι → Item Symbol} {e' : κ → Item Symbol} {β : ι ≃ κ} {σ : Equiv.Perm ℕ}

theorem isPair_map (h : ∀ i, e' (β i) = (e i).rename σ) {A : Set Symbol} {P : ι × ι} :
    IsPair A e' (β P.1, β P.2) ↔ IsPair A e P := by
  simp only [IsPair, h, Item.head_rename]

theorem isMatching_mapPairs (h : ∀ i, e' (β i) = (e i).rename σ) {A : Set Symbol}
    {M : Finset (ι × ι)} : IsMatching A e' (mapPairs β M) ↔ IsMatching A e M := by
  have hall : ∀ (p : κ × κ → Prop), (∀ Q ∈ mapPairs β M, p Q) ↔ ∀ P ∈ M, p (β P.1, β P.2) := by
    intro p
    constructor
    · intro hp P hP
      exact hp _ (mem_mapPairs.2 hP)
    · intro hp Q hQ
      have := hp _ (mem_mapPairs'.1 hQ)
      simpa only [Equiv.apply_symm_apply] using this
  constructor
  · intro hM
    refine ⟨fun P hP => (isPair_map h).1 (hM.isPair _ (mem_mapPairs.2 hP)),
      fun P hP Q hQ hPQ => ?_, fun P hP Q hQ hPQ => ?_⟩
    · have := hM.fst_inj _ (mem_mapPairs.2 hP) _ (mem_mapPairs.2 hQ) (by simp [hPQ])
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
      exact Prod.ext this.1 this.2
    · have := hM.snd_inj _ (mem_mapPairs.2 hP) _ (mem_mapPairs.2 hQ) (by simp [hPQ])
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
      exact Prod.ext this.1 this.2
  · intro hM
    refine ⟨(hall _).2 fun P hP => (isPair_map h).2 (hM.isPair P hP),
      (hall _).2 fun P hP => (hall _).2 fun Q hQ hPQ => ?_,
      (hall _).2 fun P hP => (hall _).2 fun Q hQ hPQ => ?_⟩
    · rw [hM.fst_inj P hP Q hQ (β.injective hPQ)]
    · rw [hM.snd_inj P hP Q hQ (β.injective hPQ)]

theorem mem_equations_mapPairs (h : ∀ i, e' (β i) = (e i).rename σ) {M : Finset (ι × ι)}
    {q : Equation Symbol} :
    q ∈ equations e' (mapPairs β M) ↔ q ∈ renameEquations σ (equations e M) := by
  simp only [mem_equations, renameEquations, transform, List.mem_map]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    simp only [mapPairs, Finset.mem_map, Equiv.coe_toEmbedding] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    refine ⟨equation e P, ⟨P, hP, rfl⟩, ?_⟩
    simp [equation, h, TranscendentalSyntax.Item.rename, Item.arg_subst]
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    refine ⟨(β P.1, β P.2), mem_mapPairs.2 hP, ?_⟩
    simp [equation, h, TranscendentalSyntax.Item.rename, Item.arg_subst]

theorem solvable_mapPairs (h : ∀ i, e' (β i) = (e i).rename σ) {M : Finset (ι × ι)} :
    Solvable e' (mapPairs β M) ↔ Solvable e M := by
  simp only [Solvable, solves_congr_mem (fun q => mem_equations_mapPairs h), solves_rename_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨_, hρ⟩
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun x => ρ (σ.symm x), ?_⟩
    simpa using hρ

variable [DecidableEq ι] [DecidableEq κ]

theorem mem_support_mapPairs {M : Finset (ι × ι)} {i : ι} :
    β i ∈ support (mapPairs β M) ↔ i ∈ support M := by
  rw [mem_support, mem_support]
  constructor
  · rintro ⟨Q, hQ, h⟩
    refine ⟨_, mem_mapPairs'.1 hQ, ?_⟩
    rcases h with h | h
    · exact .inl (by rw [h, Equiv.symm_apply_apply])
    · exact .inr (by rw [h, Equiv.symm_apply_apply])
  · rintro ⟨P, hP, h | h⟩
    · exact ⟨_, mem_mapPairs.2 hP, .inl (by rw [h])⟩
    · exact ⟨_, mem_mapPairs.2 hP, .inr (by rw [h])⟩

variable [Fintype ι] [Fintype κ]

/-- The contraction does not depend on the representing family. -/
theorem residual_mapPairs (h : ∀ i, e' (β i) = (e i).rename σ) {M : Finset (ι × ι)}
    (hM : Solvable e M) : residual e' (mapPairs β M) = residual e M := by
  obtain ⟨θ, hθ⟩ := exists_principal hM
  have hθ' : Principal (equations e' (mapPairs β M)) fun x => θ (σ.symm x) :=
    (principal_congr_mem (fun q => mem_equations_mapPairs h) _).2
      (principal_renameEquations σ hθ)
  rw [residual_eq hθ, residual_eq hθ']
  let γ : {i // i ∉ support M} ≃ {j // j ∉ support (mapPairs β M)} :=
    β.subtypeEquiv fun i => by rw [mem_support_mapPairs]
  rw [← ofFamily_comp_equiv γ]
  congr 1
  funext r
  simp only [Function.comp_apply, residualFamily, γ, Equiv.subtypeEquiv_apply, h,
    TranscendentalSyntax.Item.rename, TranscendentalSyntax.Item.subst_comp, Term.subst_var,
    Equiv.symm_apply_apply]

end Transport

/-! ## Lemma 2.8: contracting in stages -/

section Stages

variable {ι : Type*} [DecidableEq ι] {e : ι → Item Symbol} {M₁ : Finset (ι × ι)}
  {θ₁ : ℕ → Term Symbol}

/-- The pairs of the residual family of `M₁`, as pairs of the family. -/
def liftPairs (M₁ : Finset (ι × ι))
    (M₂ : Finset ({i // i ∉ support M₁} × {i // i ∉ support M₁})) : Finset (ι × ι) :=
  M₂.map ⟨fun Q => (Q.1.1, Q.2.1), fun Q Q' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)⟩

theorem mem_liftPairs {M₂ : Finset ({i // i ∉ support M₁} × {i // i ∉ support M₁})}
    {P : ι × ι} :
    P ∈ liftPairs M₁ M₂ ↔ ∃ Q ∈ M₂, (Q.1.1, Q.2.1) = P := by
  rw [liftPairs, Finset.mem_map]
  rfl

theorem liftPairs_singleton (Q : {i // i ∉ support M₁} × {i // i ∉ support M₁}) :
    liftPairs M₁ {Q} = {(Q.1.1, Q.2.1)} := by
  rw [liftPairs, Finset.map_singleton]
  rfl

theorem isPair_residualFamily {B : Set Symbol} {Q : {i // i ∉ support M₁} × {i // i ∉ support M₁}} :
    IsPair B (residualFamily e M₁ θ₁) Q ↔ IsPair B e (Q.1.1, Q.2.1) := by
  simp only [IsPair, residualFamily, Item.head_subst]

/-- The pairs of a contraction are the pairs of the configuration outside the contracted ones. -/
theorem isMatching_residualFamily {B : Set Symbol}
    {M₂ : Finset ({i // i ∉ support M₁} × {i // i ∉ support M₁})} :
    IsMatching B (residualFamily e M₁ θ₁) M₂ ↔ IsMatching B e (liftPairs M₁ M₂) := by
  constructor
  · intro h
    refine ⟨fun P hP => ?_, fun P hP P' hP' hPP' => ?_, fun P hP P' hP' hPP' => ?_⟩
    · obtain ⟨Q, hQ, rfl⟩ := mem_liftPairs.1 hP
      exact isPair_residualFamily.1 (h.isPair Q hQ)
    · obtain ⟨Q, hQ, rfl⟩ := mem_liftPairs.1 hP
      obtain ⟨Q', hQ', rfl⟩ := mem_liftPairs.1 hP'
      rw [h.fst_inj Q hQ Q' hQ' (Subtype.ext hPP')]
    · obtain ⟨Q, hQ, rfl⟩ := mem_liftPairs.1 hP
      obtain ⟨Q', hQ', rfl⟩ := mem_liftPairs.1 hP'
      rw [h.snd_inj Q hQ Q' hQ' (Subtype.ext hPP')]
  · intro h
    refine ⟨fun Q hQ => isPair_residualFamily.2 (h.isPair _ (mem_liftPairs.2 ⟨Q, hQ, rfl⟩)),
      fun Q hQ Q' hQ' hQQ' => ?_, fun Q hQ Q' hQ' hQQ' => ?_⟩
    · have := h.fst_inj _ (mem_liftPairs.2 ⟨Q, hQ, rfl⟩) _ (mem_liftPairs.2 ⟨Q', hQ', rfl⟩)
        (congrArg Subtype.val hQQ')
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)
    · have := h.snd_inj _ (mem_liftPairs.2 ⟨Q, hQ, rfl⟩) _ (mem_liftPairs.2 ⟨Q', hQ', rfl⟩)
        (congrArg Subtype.val hQQ')
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Subtype.ext this.1) (Subtype.ext this.2)

/-- In the contraction along `M₁`, the equations of further pairs are those of the configuration
with the unifier of `M₁` applied. -/
theorem mem_equations_residualFamily
    {M₂ : Finset ({i // i ∉ support M₁} × {i // i ∉ support M₁})} {q : Equation Symbol} :
    q ∈ equations (residualFamily e M₁ θ₁) M₂ ↔
      q ∈ transform θ₁ (equations e (liftPairs M₁ M₂)) := by
  rw [mem_equations, transform, List.mem_map]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨equation e (Q.1.1, Q.2.1), mem_equations.2 ⟨_, mem_liftPairs.2 ⟨Q, hQ, rfl⟩, rfl⟩,
      by simp [equation, residualFamily, Item.arg_subst]⟩
  · rintro ⟨_, hq, rfl⟩
    obtain ⟨P, hP, rfl⟩ := mem_equations.1 hq
    obtain ⟨Q, hQ, rfl⟩ := mem_liftPairs.1 hP
    exact ⟨Q, hQ, by simp [equation, residualFamily, Item.arg_subst]⟩

theorem mem_equations_union {M M' : Finset (ι × ι)} {q : Equation Symbol} :
    q ∈ equations e (M ∪ M') ↔ q ∈ equations e M ++ equations e M' := by
  simp only [mem_equations, List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨P, hP | hP, rfl⟩
    · exact .inl ⟨P, hP, rfl⟩
    · exact .inr ⟨P, hP, rfl⟩
  · rintro (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact ⟨P, .inl hP, rfl⟩
    · exact ⟨P, .inr hP, rfl⟩

/-- **Lemma 2.8, solvability.** With `θ₁` a principal unifier of `M₁`, the union of `M₁` and a set
of pairs `M₂` of the contraction along `M₁` is solvable exactly when `M₂` is solvable in the
contraction. -/
theorem solvable_residualFamily_iff (hθ₁ : Principal (equations e M₁) θ₁)
    {M₂ : Finset ({i // i ∉ support M₁} × {i // i ∉ support M₁})} :
    Solvable (residualFamily e M₁ θ₁) M₂ ↔ Solvable e (M₁ ∪ liftPairs M₁ M₂) := by
  simp only [Solvable, solves_congr_mem (fun q => mem_equations_residualFamily),
    solves_congr_mem (fun q => mem_equations_union)]
  exact hθ₁.solvable_append_iff.symm

/-- With principal unifiers of `M₁` and of `M₂` in the contraction along `M₁`, their composite is
a principal unifier of `M₁ ∪ M₂`. -/
theorem principal_residualFamily (hθ₁ : Principal (equations e M₁) θ₁)
    {M₂ : Finset ({i // i ∉ support M₁} × {i // i ∉ support M₁})} {ρ : ℕ → Term Symbol}
    (hρ : Principal (equations (residualFamily e M₁ θ₁) M₂) ρ) :
    Principal (equations e (M₁ ∪ liftPairs M₁ M₂)) (compose θ₁ ρ) := by
  rw [principal_congr_mem (fun q => mem_equations_union)]
  exact hθ₁.compose_append ((principal_congr_mem (fun q => mem_equations_residualFamily) ρ).1 hρ)

/-- The positions outside `M₂` in the contraction along `M₁` are the positions outside
`M₁ ∪ M₂`. -/
def outsideEquiv (M₁ : Finset (ι × ι))
    (M₂ : Finset ({i // i ∉ support M₁} × {i // i ∉ support M₁})) :
    {j : {i // i ∉ support M₁} // j ∉ support M₂} ≃ {i // i ∉ support (M₁ ∪ liftPairs M₁ M₂)} where
  toFun j := ⟨j.1.1, by
    rw [mem_support_union, not_or]
    refine ⟨j.1.2, fun h => j.2 ?_⟩
    obtain ⟨P, hP, h⟩ := mem_support.1 h
    obtain ⟨Q, hQ, rfl⟩ := mem_liftPairs.1 hP
    rcases h with h | h
    · exact mem_support.2 ⟨Q, hQ, .inl (Subtype.ext h)⟩
    · exact mem_support.2 ⟨Q, hQ, .inr (Subtype.ext h)⟩⟩
  invFun i := ⟨⟨i.1, fun h => i.2 (mem_support_union.2 (.inl h))⟩,
    fun h => i.2 (by
      refine mem_support_union.2 (.inr ?_)
      obtain ⟨Q, hQ, h⟩ := mem_support.1 h
      rcases h with h | h
      · exact mem_support.2 ⟨_, mem_liftPairs.2 ⟨Q, hQ, rfl⟩, .inl (congrArg Subtype.val h)⟩
      · exact mem_support.2 ⟨_, mem_liftPairs.2 ⟨Q, hQ, rfl⟩, .inr (congrArg Subtype.val h)⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype ι]

/-- **Lemma 2.8, contraction.** Contracting along `M₁` and then along `M₂` is contracting along
`M₁ ∪ M₂`. -/
theorem residual_residualFamily (hθ₁ : Principal (equations e M₁) θ₁)
    {M₂ : Finset ({i // i ∉ support M₁} × {i // i ∉ support M₁})}
    (h : Solvable (residualFamily e M₁ θ₁) M₂) :
    residual (residualFamily e M₁ θ₁) M₂ = residual e (M₁ ∪ liftPairs M₁ M₂) := by
  obtain ⟨ρ, hρ⟩ := exists_principal h
  rw [residual_eq hρ, residual_eq (principal_residualFamily hθ₁ hρ),
    ← ofFamily_comp_equiv (outsideEquiv M₁ M₂)]
  congr 1
  funext j
  simp only [residualFamily, Function.comp_apply, outsideEquiv, Equiv.coe_fn_mk,
    TranscendentalSyntax.Item.subst_comp]
  rfl

end Stages

/-! ## Lemma 2.9: separate factors -/

section Separate

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Pairs of two families, as pairs of the family side by side. -/
def sumPairs (M₁ : Finset (ι × ι)) (M₂ : Finset (κ × κ)) : Finset ((ι ⊕ κ) × (ι ⊕ κ)) :=
  M₁.map ⟨fun P => (.inl P.1, .inl P.2), fun P P' h => by
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2⟩ ∪
    M₂.map ⟨fun P => (.inr P.1, .inr P.2), fun P P' h => by
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.1 h.2⟩

theorem mem_sumPairs {M₁ : Finset (ι × ι)} {M₂ : Finset (κ × κ)} {P : (ι ⊕ κ) × (ι ⊕ κ)} :
    P ∈ sumPairs M₁ M₂ ↔
      (∃ P₁ ∈ M₁, (.inl P₁.1, .inl P₁.2) = P) ∨ ∃ P₂ ∈ M₂, (.inr P₂.1, .inr P₂.2) = P := by
  rw [sumPairs, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  rfl

theorem inl_mem_support_sumPairs {M₁ : Finset (ι × ι)} {M₂ : Finset (κ × κ)} {i : ι} :
    (.inl i : ι ⊕ κ) ∈ support (sumPairs M₁ M₂) ↔ i ∈ support M₁ := by
  simp only [mem_support, mem_sumPairs]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩, h | h⟩
    · exact ⟨P, hP, .inl (Sum.inl_injective h)⟩
    · exact ⟨P, hP, .inr (Sum.inl_injective h)⟩
    · cases h
    · cases h
  · rintro ⟨P, hP, h | h⟩
    · exact ⟨_, .inl ⟨P, hP, rfl⟩, .inl (h ▸ rfl)⟩
    · exact ⟨_, .inl ⟨P, hP, rfl⟩, .inr (h ▸ rfl)⟩

theorem inr_mem_support_sumPairs {M₁ : Finset (ι × ι)} {M₂ : Finset (κ × κ)} {j : κ} :
    (.inr j : ι ⊕ κ) ∈ support (sumPairs M₁ M₂) ↔ j ∈ support M₂ := by
  simp only [mem_support, mem_sumPairs]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩, h | h⟩
    · cases h
    · cases h
    · exact ⟨P, hP, .inl (Sum.inr_injective h)⟩
    · exact ⟨P, hP, .inr (Sum.inr_injective h)⟩
  · rintro ⟨P, hP, h | h⟩
    · exact ⟨_, .inr ⟨P, hP, rfl⟩, .inl (h ▸ rfl)⟩
    · exact ⟨_, .inr ⟨P, hP, rfl⟩, .inr (h ▸ rfl)⟩

variable {e₁ : ι → Item Symbol} {e₂ : κ → Item Symbol}

theorem mem_equations_sumPairs {M₁ : Finset (ι × ι)} {M₂ : Finset (κ × κ)} {q : Equation Symbol} :
    q ∈ equations (Sum.elim e₁ e₂) (sumPairs M₁ M₂) ↔ q ∈ equations e₁ M₁ ++ equations e₂ M₂ := by
  simp only [mem_equations, List.mem_append, mem_sumPairs]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩, rfl⟩
    · exact .inl ⟨P, hP, rfl⟩
    · exact .inr ⟨P, hP, rfl⟩
  · rintro (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact ⟨_, .inl ⟨P, hP, rfl⟩, rfl⟩
    · exact ⟨_, .inr ⟨P, hP, rfl⟩, rfl⟩

/-- **Lemma 2.9, matchings.** Matchings of two families make a matching of the family side by
side. -/
theorem isMatching_sumPairs {A : Set Symbol} {M₁ : Finset (ι × ι)} {M₂ : Finset (κ × κ)} :
    IsMatching A (Sum.elim e₁ e₂) (sumPairs M₁ M₂) ↔ IsMatching A e₁ M₁ ∧ IsMatching A e₂ M₂ := by
  constructor
  · intro h
    have hl : ∀ P ∈ M₁, ((.inl P.1, .inl P.2) : (ι ⊕ κ) × (ι ⊕ κ)) ∈ sumPairs M₁ M₂ :=
      fun P hP => mem_sumPairs.2 (.inl ⟨P, hP, rfl⟩)
    have hr : ∀ P ∈ M₂, ((.inr P.1, .inr P.2) : (ι ⊕ κ) × (ι ⊕ κ)) ∈ sumPairs M₁ M₂ :=
      fun P hP => mem_sumPairs.2 (.inr ⟨P, hP, rfl⟩)
    refine ⟨⟨fun P hP => h.isPair _ (hl P hP), fun P hP Q hQ hPQ => ?_, fun P hP Q hQ hPQ => ?_⟩,
      ⟨fun P hP => h.isPair _ (hr P hP), fun P hP Q hQ hPQ => ?_, fun P hP Q hQ hPQ => ?_⟩⟩
    · have := h.fst_inj _ (hl P hP) _ (hl Q hQ) (congrArg Sum.inl hPQ)
      simp only [Prod.mk.injEq, Sum.inl.injEq] at this
      exact Prod.ext this.1 this.2
    · have := h.snd_inj _ (hl P hP) _ (hl Q hQ) (congrArg Sum.inl hPQ)
      simp only [Prod.mk.injEq, Sum.inl.injEq] at this
      exact Prod.ext this.1 this.2
    · have := h.fst_inj _ (hr P hP) _ (hr Q hQ) (congrArg Sum.inr hPQ)
      simp only [Prod.mk.injEq, Sum.inr.injEq] at this
      exact Prod.ext this.1 this.2
    · have := h.snd_inj _ (hr P hP) _ (hr Q hQ) (congrArg Sum.inr hPQ)
      simp only [Prod.mk.injEq, Sum.inr.injEq] at this
      exact Prod.ext this.1 this.2
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_, fun P hP Q hQ hPQ => ?_⟩
    · rcases mem_sumPairs.1 hP with ⟨P₁, hP₁, rfl⟩ | ⟨P₂, hP₂, rfl⟩
      · exact h₁.isPair P₁ hP₁
      · exact h₂.isPair P₂ hP₂
    all_goals
      rcases mem_sumPairs.1 hP with ⟨P₁, hP₁, rfl⟩ | ⟨P₁, hP₁, rfl⟩ <;>
        rcases mem_sumPairs.1 hQ with ⟨Q₁, hQ₁, rfl⟩ | ⟨Q₁, hQ₁, rfl⟩ <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hPQ
    · rw [h₁.fst_inj P₁ hP₁ Q₁ hQ₁ hPQ]
    · rw [h₂.fst_inj P₁ hP₁ Q₁ hQ₁ hPQ]
    · rw [h₁.snd_inj P₁ hP₁ Q₁ hQ₁ hPQ]
    · rw [h₂.snd_inj P₁ hP₁ Q₁ hQ₁ hPQ]

/-- A substitution that fixes every variable of a term fixes the term. -/
theorem Term.subst_eq_self {θ : ℕ → Term Symbol} {t : Term Symbol}
    (h : ∀ x ∈ t.vars, θ x = .var x) : t.subst θ = t := by
  rw [Term.subst_congr (σ := Term.var) h, Term.subst_id]

/-- A substitution that fixes every variable of an item fixes the item. -/
theorem Item.subst_eq_self {θ : ℕ → Term Symbol} {x : Item Symbol}
    (h : ∀ y ∈ x.vars, θ y = .var y) : x.subst θ = x := by
  rw [TranscendentalSyntax.Item.subst_congr (σ := Term.var) h,
    TranscendentalSyntax.Item.subst_var]

variable (hdisj : ∀ x, FVarOf x e₁ → ¬ FVarOf x e₂)
include hdisj

/-- Tidy principal unifiers of matchings of two families with no variable in common: their
composite is a principal unifier of the two together, and acts on each family as its own
unifier. -/
theorem principal_sumPairs {M₁ : Finset (ι × ι)} {M₂ : Finset (κ × κ)} {θ₁ θ₂ : ℕ → Term Symbol}
    (hθ₁ : Principal (equations e₁ M₁) θ₁) (ht₁ : Tidy (equations e₁ M₁) θ₁)
    (hθ₂ : Principal (equations e₂ M₂) θ₂) (ht₂ : Tidy (equations e₂ M₂) θ₂) :
    Principal (equations (Sum.elim e₁ e₂) (sumPairs M₁ M₂)) (compose θ₁ θ₂) ∧
      (∀ i, (e₁ i).subst (compose θ₁ θ₂) = (e₁ i).subst θ₁) ∧
      ∀ j, (e₂ j).subst (compose θ₁ θ₂) = (e₂ j).subst θ₂ := by
  have hfix₁ : ∀ x, FVarOf x e₂ → θ₁ x = .var x := fun x hx =>
    ht₁.1 x fun hu => hdisj x (fVarOf_of_usedIn hu) hx
  have hfix₂ : ∀ x, FVarOf x e₁ → θ₂ x = .var x := fun x hx =>
    ht₂.1 x fun hu => hdisj x hx (fVarOf_of_usedIn hu)
  have htrans : transform θ₁ (equations e₂ M₂) = equations e₂ M₂ := by
    conv_rhs => rw [← List.map_id (equations e₂ M₂)]
    refine List.map_congr_left fun q hq => ?_
    have hvars : ∀ x, x ∈ q.1.vars ∨ x ∈ q.2.vars → θ₁ x = .var x := fun x hx =>
      hfix₁ x (fVarOf_of_usedIn ⟨q, hq, hx⟩)
    simp only [id_eq]
    rw [Term.subst_eq_self fun x hx => hvars x (.inl hx),
      Term.subst_eq_self fun x hx => hvars x (.inr hx)]
  refine ⟨?_, fun i => ?_, fun j => ?_⟩
  · rw [principal_congr_mem (fun q => mem_equations_sumPairs)]
    exact hθ₁.compose_append (by rw [htrans]; exact hθ₂)
  · change (e₁ i).subst (fun x => (θ₁ x).subst θ₂) = _
    rw [← TranscendentalSyntax.Item.subst_comp]
    exact Item.subst_eq_self fun y hy => hfix₂ y (fVarOf_subst_of_tidy ht₁ hy)
  · change (e₂ j).subst (fun x => (θ₁ x).subst θ₂) = _
    rw [← TranscendentalSyntax.Item.subst_comp, Item.subst_eq_self fun y hy => hfix₁ y ⟨j, hy⟩]

/-- **Lemma 2.9, solvability.** Matchings of two families with no variable in common are solvable
together exactly when each is. -/
theorem solvable_sumPairs {M₁ : Finset (ι × ι)} {M₂ : Finset (κ × κ)} :
    Solvable (Sum.elim e₁ e₂) (sumPairs M₁ M₂) ↔ Solvable e₁ M₁ ∧ Solvable e₂ M₂ := by
  constructor
  · rintro ⟨ρ, hρ⟩
    rw [solves_congr_mem (fun q => mem_equations_sumPairs), solves_append_iff] at hρ
    exact ⟨⟨ρ, hρ.1⟩, ⟨ρ, hρ.2⟩⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨θ₁, hθ₁, ht₁⟩ := exists_tidy_principal h₁
    obtain ⟨θ₂, hθ₂, ht₂⟩ := exists_tidy_principal h₂
    exact ⟨_, (principal_sumPairs hdisj hθ₁ ht₁ hθ₂ ht₂).1.1⟩

/-- The positions outside the pairs of two families side by side. -/
def sumOutsideEquiv (M₁ : Finset (ι × ι)) (M₂ : Finset (κ × κ)) :
    {i // i ∉ support M₁} ⊕ {j // j ∉ support M₂} ≃
      {r : ι ⊕ κ // r ∉ support (sumPairs M₁ M₂)} where
  toFun
    | .inl i => ⟨.inl i.1, by rw [inl_mem_support_sumPairs]; exact i.2⟩
    | .inr j => ⟨.inr j.1, by rw [inr_mem_support_sumPairs]; exact j.2⟩
  invFun
    | ⟨.inl i, h⟩ => .inl ⟨i, by rwa [inl_mem_support_sumPairs] at h⟩
    | ⟨.inr j, h⟩ => .inr ⟨j, by rwa [inr_mem_support_sumPairs] at h⟩
  left_inv := by rintro (i | j) <;> rfl
  right_inv := by rintro ⟨i | j, h⟩ <;> rfl

variable [Fintype ι] [Fintype κ]

omit hdisj in
theorem fVarOf_residualFamily_of_tidy {ι' : Type*} [DecidableEq ι'] {e : ι' → Item Symbol}
    {M : Finset (ι' × ι')} {θ : ℕ → Term Symbol} (ht : Tidy (equations e M) θ) {x : ℕ}
    (hx : FVarOf x (residualFamily e M θ)) : FVarOf x e := by
  obtain ⟨r, hr⟩ := hx
  exact fVarOf_subst_of_tidy ht hr

/-- **Lemma 2.9, contraction.** For families with no variable in common and solvable matchings
of each, contracting the family side by side along both is the product of the two
contractions. -/
theorem residual_sumPairs {M₁ : Finset (ι × ι)} {M₂ : Finset (κ × κ)} (h₁ : Solvable e₁ M₁)
    (h₂ : Solvable e₂ M₂) :
    residual (Sum.elim e₁ e₂) (sumPairs M₁ M₂) = residual e₁ M₁ * residual e₂ M₂ := by
  obtain ⟨θ₁, hθ₁, ht₁⟩ := exists_tidy_principal h₁
  obtain ⟨θ₂, hθ₂, ht₂⟩ := exists_tidy_principal h₂
  obtain ⟨hθ, hθe₁, hθe₂⟩ := principal_sumPairs hdisj hθ₁ ht₁ hθ₂ ht₂
  rw [residual_eq hθ, residual_eq hθ₁, residual_eq hθ₂,
    ← ofFamily_comp_equiv (sumOutsideEquiv M₁ M₂),
    ← ofFamily_sum_elim fun x hx₁ hx₂ => hdisj x (fVarOf_residualFamily_of_tidy ht₁ hx₁)
      (fVarOf_residualFamily_of_tidy ht₂ hx₂)]
  congr 1
  funext r
  rcases r with i | j
  · exact hθe₁ i.1
  · exact hθe₂ j.1

/-- **Lemma 2.9, one factor.** Contracting inside one factor of a product leaves the other
alone. -/
theorem residual_sumPairs_empty {M₁ : Finset (ι × ι)} (h₁ : Solvable e₁ M₁) :
    residual (Sum.elim e₁ e₂) (sumPairs M₁ ∅) = residual e₁ M₁ * ofFamily e₂ := by
  rw [residual_sumPairs hdisj h₁ (solvable_empty e₂), residual_empty]

end Separate

end Contraction
