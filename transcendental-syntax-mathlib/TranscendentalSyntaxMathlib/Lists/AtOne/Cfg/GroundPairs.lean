import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.LiteralTests

/-!
# Ground pairs at 1: a ground literal against a ground literal

Paper III (Logic) at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (2),
`app-proofs-configurations.tex`: "Interpret every atom by the *ladder* `Lad_s := (({a},
e^{w_a}), {p_i}, {q_j})`, with pairwise distinct ground terms `c_ij`, `i, j ∈ ℤ`,
`p_i := ∑_j s^{[i > j]} [a⁺(c_ij)]` and `q_j := ∑_i s^{[i ≤ j]} [a⁻(c_ij)]`; as
`q_j ∘ p_i = s`, it is slack at `=s`." The meet rests on one count: executing two literals on
`a` of dual signs with ground arguments, beside a configuration without literals on `a`, deletes
the pair when the arguments are equal, and gives `0` otherwise.

* **Lists of ground items** (`CfgLiterals.apart_of_vars_eq_nil`): a list whose items have no
  variables shares none with any list, so the product of its configuration with another is the
  configuration of the concatenation (`Configuration.mk_mul_mk_of_apart`).
* **The one pair** (`CfgLiterals.isPair_eq`): in a family whose literals on `a` are `a⁺(c)` at
  `i₀` and `a⁻(c')` at `i₁`, every pair on `{a}` is `(i₀, i₁)`.
* **The count** (`CfgLiterals.expectCount_ofFamily_groundPair`,
  `CfgLiterals.expectCount_ofFamily_groundPair_of_enum`): for ground `c` and `c'`, the one
  matching that covers the literals on `a` is that pair, solvable exactly when `c = c'`, and its
  contraction keeps the other items as they are (`residual_eq`, with the identity unifier).
* **The expectation** (`CfgSeries.expect_single_groundPair_mul`,
  `CfgSeries.expect_mul_single_groundPair`): `E_a[[a^t(c)] · [a^{-t}(c')] · K] = [c = c'] K`, with
  its weight, for ground `c` and `c'` and a configuration `K` without literals on `a`; and, by
  (E1), `E_a[σ · [a^t(c)] · [a^{-t}(c')]] = [c = c'] σ` for every series `σ` without literals on
  `a`.

`Cfg/Logic/Ladders.lean` reads the paper's ladder by these.

Package declarations used: `IsLiteralOn` (from `Lists/ConfigurationAlgebra/Algebra.lean`);
`Item.head`, `Item.arg`, `isLiteralOn_iff_head`, `IsPair`, `IsMatching`, `IsMatching.isPair`,
`isMatching_singleton`, `equations`, `solves_equations_iff`, `Solvable`, `support`, `mem_support`,
`IsClosed`, `residual_eq`, `Term.subst_eq_self` (from `Lists/ConfigurationAlgebra/Matching.lean`);
`solvableMatchings`, `mem_solvableMatchings` (from `Lists/ConfigurationAlgebra/Operator.lean`);
`Apart`, `Configuration`, `Configuration.mk`, `Configuration.ind`,
`Configuration.mk_mul_mk_of_apart`, `Configuration.ofFamily`, `Configuration.ofFamily_fin`,
`Configuration.ofFamily_comp_equiv` (from `Lists/ConfigurationAlgebra/Configuration.lean`);
`Configuration.Free` (from `Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration.heads`,
`Configuration.heads_one` (from `Lists/AtOne/Series.lean`); `CfgSeries`, `CfgSeries.single`,
`CfgSeries.single_eq_smul`, `CfgSeries.single_one_one`, `CfgSeries.SupportedOn` (from
`Lists/AtOne/Cfg/Product.lean`); `expectCount`, `expectCount_ofFamily`, `CfgSeries.ofCount_single`,
`CfgSeries.expect`, `CfgSeries.expect_single`, `CfgSeries.expect_mul_of_supportedOn` (from
`Lists/AtOne/Cfg/Expectation.lean`); `CfgLiterals.literalOf` (from
`Lists/AtOne/Cfg/LiteralTests.lean`). Core declarations used: `Item`, `Item.literal`, `Item.vars`,
`Item.subst_var`, `Term`, `Term.var`, `Term.vars`, `Sign`, `Sign.pos`, `Sign.neg`, `Sign.flip`,
`FiniteUnification.Solves`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification
open scoped ENNReal

universe u

namespace CfgLiterals

variable {S : Type u}

/-- **A list of ground items is apart from every list**: a list whose items have no variables
shares none with any list. -/
theorem apart_of_vars_eq_nil {L₁ : List (Item S)} (h : ∀ y ∈ L₁, y.vars = [])
    (L₂ : List (Item S)) : Apart L₁ L₂ := fun x hx _ => by
  obtain ⟨y, hy, hxy⟩ := hx
  rw [h y hy] at hxy
  exact List.not_mem_nil hxy

/-- **The one pair**: in a family whose literals on `a` are `a⁺(c)` at `i₀` and `a⁻(c')` at `i₁`,
every pair on `{a}` is `(i₀, i₁)`. -/
theorem isPair_eq {ι : Type*} {a : S} {e : ι → Item S} {i₀ i₁ : ι} {c c' : Term S}
    (h₀ : e i₀ = .literal ⟨.pos, a, c⟩) (h₁ : e i₁ = .literal ⟨.neg, a, c'⟩)
    (hg : ∀ i, i ≠ i₀ → i ≠ i₁ → ¬IsLiteralOn {a} (e i)) {P : ι × ι} (hP : IsPair {a} e P) :
    P = (i₀, i₁) := by
  obtain ⟨f, hf, hp, hn⟩ := hP
  have hfa : f = a := Set.mem_singleton_iff.1 hf
  rw [hfa] at hp hn
  have hfst : P.1 = i₀ := by
    by_contra hne
    by_cases h₁' : P.1 = i₁
    · rw [h₁', h₁] at hp
      simp [Item.head] at hp
    · exact hg P.1 hne h₁' (isLiteralOn_iff_head.2 ⟨_, a, hp, Set.mem_singleton a⟩)
  have hsnd : P.2 = i₁ := by
    by_contra hne
    by_cases h₀' : P.2 = i₀
    · rw [h₀', h₀] at hn
      simp [Item.head] at hn
    · exact hg P.2 h₀' hne (isLiteralOn_iff_head.2 ⟨_, a, hn, Set.mem_singleton a⟩)
  exact Prod.ext hfst hsnd

/-- **The count of a ground pair**: for ground `c` and `c'`, a family whose literals on `a` are
`a⁺(c)` at `i₀` and `a⁻(c')` at `i₁` has, on `{a}`, the family of its other positions once when
`c = c'`, and nothing otherwise: the one matching that covers the literals on `a` is the pair,
solvable exactly when `c = c'`, and the identity unifier is principal. -/
theorem expectCount_ofFamily_groundPair [DecidableEq S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : S} {e : ι → Item S} {i₀ i₁ : ι} {c c' : Term S} (hc : c.vars = []) (hc' : c'.vars = [])
    (h₀ : e i₀ = .literal ⟨.pos, a, c⟩) (h₁ : e i₁ = .literal ⟨.neg, a, c'⟩)
    (hg : ∀ i, i ≠ i₀ → i ≠ i₁ → ¬IsLiteralOn {a} (e i)) :
    expectCount {a} (Configuration.ofFamily e) =
      if c = c' then
        Finsupp.single (Configuration.ofFamily
          fun r : {i // i ∉ support ({(i₀, i₁)} : Finset (ι × ι))} => e r.1) 1
      else 0 := by
  classical
  have hsolve : ∀ ρ : ℕ → Term S, Solves (equations e {(i₀, i₁)}) ρ ↔ c = c' := by
    intro ρ
    rw [solves_equations_iff]
    constructor
    · intro h
      have h' := h (i₀, i₁) (Finset.mem_singleton_self _)
      simp only [h₀, h₁, Item.arg] at h'
      rwa [Term.subst_eq_self (fun x hx => by simp [hc] at hx),
        Term.subst_eq_self (fun x hx => by simp [hc'] at hx)] at h'
    · intro hcc P hP
      rw [Finset.mem_singleton.1 hP]
      simp only [h₀, h₁, Item.arg, hcc]
  have key : ∀ M, IsMatching {a} e M → Solvable e M → IsClosed {a} e M →
      M = {(i₀, i₁)} ∧ c = c' := by
    intro M hm hs hcl
    have hsub : ∀ P ∈ M, P = (i₀, i₁) := fun P hP => isPair_eq h₀ h₁ hg (hm.isPair P hP)
    have hi₀ : i₀ ∈ support M := hcl i₀ (by rw [h₀]; exact Set.mem_singleton a)
    obtain ⟨P, hP, -⟩ := mem_support.1 hi₀
    have hM : M = {(i₀, i₁)} := by
      ext Q
      constructor
      · intro hQ
        rw [hsub Q hQ]
        exact Finset.mem_singleton_self _
      · intro hQ
        rw [Finset.mem_singleton.1 hQ, ← hsub P hP]
        exact hP
    subst hM
    obtain ⟨ρ, hρ⟩ := hs
    exact ⟨rfl, (hsolve ρ).1 hρ⟩
  rw [expectCount_ofFamily]
  by_cases hcc : c = c'
  · rw [ite_eq_left hcc]
    have hpair : IsPair {a} e (i₀, i₁) :=
      ⟨a, Set.mem_singleton a, by simp [h₀, Item.head], by simp [h₁, Item.head]⟩
    have hclosed : IsClosed {a} e {(i₀, i₁)} := by
      intro i hi
      by_cases hi₀ : i = i₀
      · exact mem_support.2 ⟨(i₀, i₁), Finset.mem_singleton_self _, Or.inl hi₀.symm⟩
      by_cases hi₁ : i = i₁
      · exact mem_support.2 ⟨(i₀, i₁), Finset.mem_singleton_self _, Or.inr hi₁.symm⟩
      exact absurd hi (hg i hi₀ hi₁)
    rw [Finset.sum_eq_single_of_mem ({(i₀, i₁)} : Finset (ι × ι))
      (Finset.mem_filter.2 ⟨mem_solvableMatchings.2 ⟨isMatching_singleton.2 hpair,
        ⟨Term.var, (hsolve Term.var).2 hcc⟩⟩, hclosed⟩)
      fun M hM hne => by
        obtain ⟨hM', hcl⟩ := Finset.mem_filter.1 hM
        obtain ⟨hm, hs⟩ := mem_solvableMatchings.1 hM'
        exact absurd (key M hm hs hcl).1 hne]
    rw [residual_eq (θ := Term.var) ⟨(hsolve Term.var).2 hcc, fun ρ _ => ⟨ρ, fun x => by simp⟩⟩]
    congr 2
    funext r
    exact TranscendentalSyntax.Item.subst_var _
  · rw [ite_eq_right hcc]
    refine Finset.sum_eq_zero fun M hM => ?_
    obtain ⟨hM', hcl⟩ := Finset.mem_filter.1 hM
    obtain ⟨hm, hs⟩ := mem_solvableMatchings.1 hM'
    exact absurd (key M hm hs hcl).2 hcc

/-- **The count of a ground pair, the other positions enumerated**: the same count, with the
positions other than `i₀` and `i₁` given once each by an injective `j`, so that the family of
the other positions is `e ∘ j`. -/
theorem expectCount_ofFamily_groundPair_of_enum [DecidableEq S] {ι κ : Type*} [Fintype ι]
    [Fintype κ] {a : S} {e : ι → Item S} {i₀ i₁ : ι} {c c' : Term S}
    (hc : c.vars = []) (hc' : c'.vars = []) (h₀ : e i₀ = .literal ⟨.pos, a, c⟩)
    (h₁ : e i₁ = .literal ⟨.neg, a, c'⟩) {j : κ → ι} (hj : Function.Injective j)
    (hj₀ : ∀ k, j k ≠ i₀) (hj₁ : ∀ k, j k ≠ i₁) (hji : ∀ i, i ≠ i₀ → i ≠ i₁ → ∃ k, j k = i)
    (hg : ∀ k, ¬IsLiteralOn {a} (e (j k))) :
    expectCount {a} (Configuration.ofFamily e) =
      if c = c' then Finsupp.single (Configuration.ofFamily (e ∘ j)) 1 else 0 := by
  classical
  have hg' : ∀ i, i ≠ i₀ → i ≠ i₁ → ¬IsLiteralOn {a} (e i) := fun i h₀' h₁' => by
    obtain ⟨k, rfl⟩ := hji i h₀' h₁'
    exact hg k
  rw [expectCount_ofFamily_groundPair hc hc' h₀ h₁ hg']
  have hmem : ∀ k, j k ∉ support ({(i₀, i₁)} : Finset (ι × ι)) := fun k hk => by
    obtain ⟨P, hP, hPk⟩ := mem_support.1 hk
    rw [Finset.mem_singleton.1 hP] at hPk
    rcases hPk with h | h
    · exact hj₀ k h.symm
    · exact hj₁ k h.symm
  let β : κ ≃ {i // i ∉ support ({(i₀, i₁)} : Finset (ι × ι))} :=
    Equiv.ofBijective (fun k => ⟨j k, hmem k⟩) ⟨fun k k' h => hj (congrArg Subtype.val h),
      fun r => by
        have hr₀ : r.1 ≠ i₀ := fun h =>
          r.2 (mem_support.2 ⟨(i₀, i₁), Finset.mem_singleton_self _, Or.inl h.symm⟩)
        have hr₁ : r.1 ≠ i₁ := fun h =>
          r.2 (mem_support.2 ⟨(i₀, i₁), Finset.mem_singleton_self _, Or.inr h.symm⟩)
        obtain ⟨k, hk⟩ := hji r.1 hr₀ hr₁
        exact ⟨k, Subtype.ext hk⟩⟩
  rw [← Configuration.ofFamily_comp_equiv β (fun r => e r.1)]
  rfl

end CfgLiterals

namespace CfgSeries

variable {S : Type u}

/-- **A ground pair beside a configuration**: `E_a[[a^t(c)] · [a^{-t}(c')] · K]` is `K` when
`c = c'` and `0` otherwise, with the weight `w`, for ground `c` and `c'` and a configuration `K`
without literals on `a`. -/
theorem expect_single_groundPair_mul [DecidableEq S] {a : S} (t : Sign) {c c' : Term S}
    (hc : c.vars = []) (hc' : c'.vars = []) {K : Configuration S}
    (hK : ∀ s, (s, a) ∉ K.heads) (w : ℝ≥0∞) :
    expect {a} (single (CfgLiterals.literalOf t a c * CfgLiterals.literalOf t.flip a c' * K) w) =
      if c = c' then single K w else 0 := by
  classical
  induction K using Configuration.ind with | h L => ?_
  have hmul : CfgLiterals.literalOf t a c * CfgLiterals.literalOf t.flip a c' *
      Configuration.mk L =
      Configuration.mk (.literal ⟨t, a, c⟩ :: .literal ⟨t.flip, a, c'⟩ :: L) := by
    rw [CfgLiterals.literalOf, CfgLiterals.literalOf,
      Configuration.mk_mul_mk_of_apart
        (CfgLiterals.apart_of_vars_eq_nil (by simpa [Item.vars] using hc) _),
      Configuration.mk_mul_mk_of_apart
        (CfgLiterals.apart_of_vars_eq_nil (by simp [Item.vars, hc, hc']) _)]
    rfl
  have hg : ∀ k : Fin L.length,
      ¬IsLiteralOn {a}
        ((Item.literal ⟨t, a, c⟩ :: .literal ⟨t.flip, a, c'⟩ :: L).get k.succ.succ) := by
    intro k hk
    obtain ⟨s, f, hf, hfa⟩ := isLiteralOn_iff_head.1 hk
    rw [Set.mem_singleton_iff.1 hfa] at hf
    exact hK s ⟨L.get k, List.get_mem L k, hf⟩
  have hinj : Function.Injective fun k : Fin L.length => k.succ.succ :=
    Fin.succ_injective _ |>.comp (Fin.succ_injective _)
  have hji : ∀ i : Fin (L.length + 2), i ≠ 0 → i ≠ 1 → ∃ k : Fin L.length, k.succ.succ = i := by
    intro i hi₀ hi₁
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi₀
    have hi' : i' ≠ 0 := fun h => hi₁ (by rw [h]; rfl)
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi'
    exact ⟨k, rfl⟩
  have hrest : Configuration.ofFamily
      ((Item.literal ⟨t, a, c⟩ :: .literal ⟨t.flip, a, c'⟩ :: L).get ∘
        fun k : Fin L.length => k.succ.succ) = Configuration.mk L := by
    rw [← Configuration.ofFamily_fin L]
    rfl
  rw [hmul, expect_single, ← Configuration.ofFamily_fin]
  cases t with
  | pos =>
    rw [CfgLiterals.expectCount_ofFamily_groundPair_of_enum (i₀ := 0) (i₁ := 1) hc hc' rfl rfl
      hinj (fun k => Fin.succ_ne_zero _)
      (fun k h => Fin.succ_ne_zero k (Fin.succ_injective _ h)) hji hg, hrest]
    split_ifs
    · rw [ofCount_single, Nat.cast_one, ← single_eq_smul]
    · rw [map_zero, smul_zero]
  | neg =>
    rw [CfgLiterals.expectCount_ofFamily_groundPair_of_enum (i₀ := 1) (i₁ := 0) hc' hc rfl rfl
      hinj (fun k h => Fin.succ_ne_zero k (Fin.succ_injective _ h))
      (fun k => Fin.succ_ne_zero _) (fun i h₁ h₀ => hji i h₀ h₁) hg, hrest]
    by_cases hcc : c = c'
    · rw [ite_eq_left hcc.symm, ite_eq_left hcc, ofCount_single, Nat.cast_one,
        ← single_eq_smul]
    · rw [ite_eq_right (Ne.symm hcc), ite_eq_right hcc, map_zero, smul_zero]

/-- **A ground pair beside a series**: `E_a[σ · [a^t(c)] · [a^{-t}(c')]]` is `σ` when `c = c'` and
`0` otherwise, for ground `c` and `c'` and every series `σ` without literals on `a`, by (E1). -/
theorem expect_mul_single_groundPair [DecidableEq S] {a : S} (t : Sign) {c c' : Term S}
    (hc : c.vars = []) (hc' : c'.vars = []) {σ : CfgSeries S}
    (hσ : σ.SupportedOn (Configuration.Free {a})) :
    expect {a} (σ * single (CfgLiterals.literalOf t a c * CfgLiterals.literalOf t.flip a c') 1) =
      if c = c' then σ else 0 := by
  have h := expect_single_groundPair_mul (a := a) t hc hc' (K := 1)
    (fun s hs => by rw [Configuration.heads_one] at hs; exact hs) 1
  rw [mul_one] at h
  rw [expect_mul_of_supportedOn hσ, h]
  split_ifs
  · rw [single_one_one, mul_one]
  · rw [mul_zero]

end CfgSeries

end Contraction.AtOne
