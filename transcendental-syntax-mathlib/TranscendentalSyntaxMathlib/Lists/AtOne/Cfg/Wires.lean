import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Expectation

/-!
# Composing with wires at 1

Paper III (Logic) at main 0e8f3800, Section 8, the proof of Theorem 8.3 (LOG-127),
`app-proofs-configurations.tex`: the fact (E3) for the identity `id_S = e^{w_S}`. Executing a
series at 1 beside the exponential of wires relabels: the wire `[a^∓(y), b^±(y)]` of the sign `±`
takes each literal `a^±(t)` to `b^±(t)`, weights kept, infinite ones included.

The facts hold for every gadget `[a^{-s}(y), h(y)]`, for a template `h` from terms to items
without a literal on `a` that commutes with substitutions and keeps the variables; the wire
`[a^{-s}(y), b^s(y)]` is the gadget of `t ↦ b^s(t)` (`CfgWires.wireConfiguration_eq_gadget`).
The count of matchings is that of lone literals `a^{-s}(y)`, which `Cfg/LiteralTests.lean` uses
as well: a gadget is a lone literal whose variable the item `h(y)` also carries.

* **Complete matchings with lone literals are bijections** (`CfgWires.family`,
  `CfgWires.matching`, `CfgWires.exists_eq_matching`). Let a list have the literals `a^s(t i)` on
  `a`, all of the sign `s`, and other items without a literal on `a`, beside lone literals
  `a^{-s}(y_j)` with fresh variables, which the other items may carry. A pair on `a` joins a
  literal of the list to a lone literal, so a complete matching on `a` is a bijection `β` between
  them (`CfgWires.matching_injective`). Each is solvable: each equation binds the variable of its
  own lone literal (`CfgWires.principal_unifier`); and its contraction is the list of the other
  items, with the variable `y_{β i}` turned into `t i` (`CfgWires.residual_matching`). So the
  count is a sum over the bijections (`CfgWires.expectCount_family`), and `k!` times one
  contraction for `k` lone literals when the contraction does not depend on the bijection
  (`CfgWires.expectCount_family_of_forall`), none for other numbers of lone literals.
* **Gadgets** (`CfgWires.ofFamily_gadgetFamily`, `CfgWires.ofFamily_subst_unifier_gadget`): beside
  the gadgets `[a^{-s}(y_j), h(y_j)]`, the items `h(y_j)` are among the other items, and the
  contraction along each bijection is the list with each `a^s(t i)` turned into `h(t i)`.
* **One gadget** (`CfgSeries.expect_ofFamily_mul_exp_gadget`): `E_a[K · e^{[a^{-s}(y), h(y)]}]`
  is `K` with each `a^s(t)` turned into `h(t)`: the term with `k` gadgets is `k!/k!` times that
  configuration (`CfgSeries.expect_single_mul_exp_of_expectCount`), where the gadgets are the
  configuration `G^k` (`CfgWires.ofFamily_gadgets`).
* **One symbol** (`CfgSeries.expect_single_mul_exp_wire`): `E_a[K · e^{[a^{-s}(y), b^s(y)]}] = K`
  with `a` relabelled to `b`, when the literals of `K` on `a` have the sign `s`.
* **Several symbols** (`CfgSeries.expect_single_mul_prod_exp_wire`): by (E1) and (E2), one symbol
  at a time, where the paper takes all symbols at once.
* **Literal counts** (`Configuration.literalCount_ofFamily_sum_elim`,
  `Configuration.literalCount_wireConfiguration`): a family of `k` literals on `a` beside items
  without a literal on `a` has `k` literals at `a`, and a wire one at each end, by the counts of
  `Lists/AtOne/Series.lean`.

Package declarations used: Paper II's `IsPair`, `IsMatching`, `IsClosed`, `support`,
`mem_support`, `equations`, `solves_equations_iff`, `residual_eq`, `residualFamily`,
`solvableMatchings`, `mem_solvableMatchings`, `Configuration.ofFamily`,
`Configuration.ofFamily_comp_equiv`, `Configuration.ofFamily_sum_elim`,
`Configuration.mk_map_rename`; `Configuration.relabel`,
`Configuration.heads_relabel`, `Configuration.relabel_relabel` (from `AtOne.Relabelling`);
`IsLiteralOn` (from `Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration.literalCount`,
`Configuration.literalCount_mk`, `Configuration.literalCount_ofMultiset`, `countAt`, `literalAt`,
`literalAt_literal`, `literalAt_eq_true` (from `Lists/AtOne/Series.lean`).
-/

namespace Contraction

open TranscendentalSyntax GroundSemantics

universe u

variable {S : Type u}

/-! ## Families of items -/

theorem Configuration.ofFamily_sum_elim_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → Item S) (e' : κ → Item S) :
    Configuration.ofFamily (Sum.elim e e') =
      Configuration.ofMultiset (Finset.univ.val.map e + Finset.univ.val.map e') := by
  rw [Configuration.ofFamily, ← Finset.univ_disjSum_univ, Finset.val_disjSum,
    Multiset.map_disjSum]
  rfl

/-- The literals at `a` of a family of `k` literals on `a` beside items with no literal on `a`:
`k`. -/
theorem Configuration.literalCount_ofFamily_sum_elim [DecidableEq S] {a : S} (s : Sign) {k p : ℕ}
    (t : Fin k → Term S) (g : Fin p → Item S) (hg : ∀ q, ¬IsLiteralOn {a} (g q)) :
    (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g)).literalCount a =
      k := by
  have h₁ : ∀ x ∈ Finset.univ.val.map fun i => Item.literal ⟨s, a, t i⟩,
      literalAt a x = true := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    simp
  have h₂ : ∀ x ∈ Finset.univ.val.map g, ¬literalAt a x = true := by
    intro x hx h
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨y, hy, hya⟩ := literalAt_eq_true.1 h
    exact hg q (by rw [hy]; exact hya)
  rw [Configuration.ofFamily_sum_elim_eq, Configuration.literalCount_ofMultiset,
    Multiset.countP_add, Multiset.countP_eq_card.2 h₁, Multiset.countP_eq_zero.2 h₂, add_zero,
    Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

theorem Configuration.relabel_ofMultiset (ρ : S → S) (m : Multiset (Item S)) :
    (Configuration.ofMultiset m).relabel ρ = Configuration.ofMultiset (m.map (relabelItem ρ)) := by
  refine Quotient.inductionOn m fun L => ?_
  show (Configuration.ofMultiset (L : Multiset (Item S))).relabel ρ =
    Configuration.ofMultiset (((L : Multiset (Item S))).map (relabelItem ρ))
  rw [Multiset.map_coe, Configuration.ofMultiset_coe, Configuration.ofMultiset_coe,
    Configuration.relabel_mk]
  rfl

theorem Configuration.relabel_ofFamily {ι : Type*} [Fintype ι] (ρ : S → S) (e : ι → Item S) :
    (Configuration.ofFamily e).relabel ρ = Configuration.ofFamily fun i => relabelItem ρ (e i) := by
  rw [Configuration.ofFamily, Configuration.relabel_ofMultiset, Multiset.map_map]
  rfl

/-- A finite family of lists of numbers is bounded. -/
theorem exists_bound {ι : Type*} [Fintype ι] (f : ι → List ℕ) : ∃ V, ∀ i, ∀ x ∈ f i, x < V := by
  classical
  refine ⟨(Finset.univ.sup fun i => (f i).toFinset.sup id) + 1, fun i x hx => Nat.lt_succ_of_le ?_⟩
  exact (Finset.le_sup (f := id) (List.mem_toFinset.2 hx)).trans
    (Finset.le_sup (f := fun i => (f i).toFinset.sup id) (Finset.mem_univ i))

/-- A literal on `a` whose head is `(s, a)` is `a^s` of its argument. -/
theorem Item.eq_literal_of_head {x : Item S} {s : Sign} {a : S}
    (h : Item.head x = some (s, a)) : x = .literal ⟨s, a, Item.arg x⟩ := by
  cases x with
  | term t => simp [Item.head] at h
  | literal l =>
    simp only [Item.head, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification GroundSemantics
open scoped ENNReal

universe u

namespace CfgWires

/-! ## Complete matchings with lone literals -/

section Matchings

variable {S : Type u} {κ μ ν : Type*}

/-- The family of a list with its literals on `a` first, `a^s(t i)`, then its other items `g`,
beside one lone literal `a^{-s}(y)` for each `j`, with the variable `y = v j`. The other items
may carry the variables `v j`: beside the gadgets `[a^{-s}(y), h(y)]`, the items `h(y)` are
among them (`CfgWires.ofFamily_gadgetFamily`). -/
def family (s : Sign) (a : S) (t : κ → Term S) (g : μ → Item S) (v : ν → ℕ) :
    (κ ⊕ μ) ⊕ ν → Item S :=
  Sum.elim (Sum.elim (fun i => .literal ⟨s, a, t i⟩) g) fun j => .literal ⟨s.flip, a, .var (v j)⟩

/-- The pair of the literal `i` on `a` and the lone literal `j`, positive end first. -/
def pair : Sign → κ → ν → ((κ ⊕ μ) ⊕ ν) × ((κ ⊕ μ) ⊕ ν)
  | .pos, i, j => (Sum.inl (Sum.inl i), Sum.inr j)
  | .neg, i, j => (Sum.inr j, Sum.inl (Sum.inl i))

theorem pair_inj {s : Sign} {i i' : κ} {j j' : ν} :
    (pair s i j : ((κ ⊕ μ) ⊕ ν) × ((κ ⊕ μ) ⊕ ν)) = pair s i' j' ↔ i = i' ∧ j = j' := by
  cases s with
  | pos => simp [pair]
  | neg => simp [pair, and_comm]

variable {s : Sign} {a : S} {t : κ → Term S} {g : μ → Item S} {v : ν → ℕ}

/-- **The pairs on `a`** join a literal of the list to a lone literal. -/
theorem isPair_family (hg : ∀ p, ¬IsLiteralOn {a} (g p))
    {P : ((κ ⊕ μ) ⊕ ν) × ((κ ⊕ μ) ⊕ ν)} :
    IsPair {a} (family s a t g v) P ↔ ∃ i j, pair s i j = P := by
  have hg' : ∀ p s', Item.head (g p) ≠ some (s', a) := fun p s' h' =>
    hg p (isLiteralOn_iff_head.2 ⟨s', a, h', rfl⟩)
  have key : ∀ (z : (κ ⊕ μ) ⊕ ν) (s' : Sign),
      Item.head (family s a t g v z) = some (s', a) →
        (∃ i, z = Sum.inl (Sum.inl i) ∧ s' = s) ∨ ∃ j, z = Sum.inr j ∧ s' = s.flip := by
    intro z s' hz
    rcases z with ((i | p) | j)
    · simp only [family, Sum.elim_inl, Item.head, Option.some.injEq, Prod.mk.injEq] at hz
      exact Or.inl ⟨i, rfl, hz.1.symm⟩
    · exact absurd hz (hg' p s')
    · simp only [family, Sum.elim_inr, Item.head, Option.some.injEq, Prod.mk.injEq] at hz
      exact Or.inr ⟨j, rfl, hz.1.symm⟩
  obtain ⟨x, y⟩ := P
  constructor
  · rintro ⟨f, hf, h₁, h₂⟩
    rw [Set.mem_singleton_iff] at hf
    subst hf
    rcases key x _ h₁ with ⟨i, rfl, hs⟩ | ⟨j, rfl, hs⟩ <;>
      rcases key y _ h₂ with ⟨i', rfl, hs'⟩ | ⟨j', rfl, hs'⟩
    · exact absurd (hs.trans hs'.symm) (by decide)
    · subst hs
      exact ⟨i, j', rfl⟩
    · subst hs'
      exact ⟨i', j, rfl⟩
    · exact absurd (hs.trans hs'.symm) (by decide)
  · rintro ⟨i, j, h⟩
    cases s with
    | pos =>
      simp only [pair, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, rfl, rfl, rfl⟩
    | neg =>
      simp only [pair, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, rfl, rfl, rfl⟩

theorem eq_of_pair_left {A : Set S} {e : (κ ⊕ μ) ⊕ ν → Item S}
    {M : Finset (((κ ⊕ μ) ⊕ ν) × ((κ ⊕ μ) ⊕ ν))} (hM : IsMatching A e M) {i : κ}
    {j j' : ν} (h : pair s i j ∈ M) (h' : pair s i j' ∈ M) : j = j' := by
  cases s with
  | pos => exact (pair_inj.1 (hM.fst_inj _ h _ h' rfl)).2
  | neg => exact (pair_inj.1 (hM.snd_inj _ h _ h' rfl)).2

theorem eq_of_pair_right {A : Set S} {e : (κ ⊕ μ) ⊕ ν → Item S}
    {M : Finset (((κ ⊕ μ) ⊕ ν) × ((κ ⊕ μ) ⊕ ν))} (hM : IsMatching A e M) {i i' : κ}
    {j : ν} (h : pair s i j ∈ M) (h' : pair s i' j ∈ M) : i = i' := by
  cases s with
  | pos => exact (pair_inj.1 (hM.snd_inj _ h _ h' rfl)).1
  | neg => exact (pair_inj.1 (hM.fst_inj _ h _ h' rfl)).1

/-- The unifier of the matching of `β`: the variable `v j` of the lone literal `j` gets the
argument of the literal `β⁻¹ j`, and the other variables stay. -/
noncomputable def unifier (t : κ → Term S) (v : ν → ℕ) (β : κ ≃ ν) : ℕ → Term S :=
  Function.extend v (fun j => t (β.symm j)) Term.var

theorem unifier_apply_of_not_mem (β : κ ≃ ν) {x : ℕ} (hx : x ∉ Set.range v) :
    unifier t v β x = .var x :=
  Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hx ⟨j, hj⟩

/-- The unifier of `β` gives the variable of the lone literal `j` the argument of the literal
`β⁻¹ j`. -/
theorem unifier_apply (hv : Function.Injective v) (β : κ ≃ ν) (j : ν) :
    unifier t v β (v j) = t (β.symm j) :=
  hv.extend_apply _ _ j

variable [Fintype κ]

/-- The matching of a bijection `β` from the literals on `a` to the lone literals: the pairs
`(i, β i)`. -/
def matching (s : Sign) (β : κ ≃ ν) : Finset (((κ ⊕ μ) ⊕ ν) × ((κ ⊕ μ) ⊕ ν)) :=
  Finset.univ.map ⟨fun i => pair s i (β i), fun _ _ h => (pair_inj.1 h).1⟩

theorem mem_matching {β : κ ≃ ν} {P : ((κ ⊕ μ) ⊕ ν) × ((κ ⊕ μ) ⊕ ν)} :
    P ∈ matching s β ↔ ∃ i, pair s i (β i) = P := by
  simp only [matching, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

theorem pair_mem_matching (β : κ ≃ ν) (i : κ) :
    (pair s i (β i) : ((κ ⊕ μ) ⊕ ν) × ((κ ⊕ μ) ⊕ ν)) ∈ matching s β :=
  mem_matching.2 ⟨i, rfl⟩

theorem matching_injective :
    Function.Injective
      (matching s : (κ ≃ ν) → Finset (((κ ⊕ μ) ⊕ ν) × ((κ ⊕ μ) ⊕ ν))) := by
  intro β β' h
  ext i
  have hi := pair_mem_matching (μ := μ) (s := s) β i
  rw [h] at hi
  obtain ⟨i', hi'⟩ := mem_matching.1 hi
  obtain ⟨rfl, hj⟩ := pair_inj.1 hi'
  exact hj.symm

theorem isMatching_matching (hg : ∀ p, ¬IsLiteralOn {a} (g p)) (β : κ ≃ ν) :
    IsMatching {a} (family s a t g v) (matching s β) where
  isPair P hP := by
    obtain ⟨i, rfl⟩ := mem_matching.1 hP
    exact (isPair_family hg).2 ⟨i, β i, rfl⟩
  fst_inj P hP Q hQ h := by
    obtain ⟨i, rfl⟩ := mem_matching.1 hP
    obtain ⟨i', rfl⟩ := mem_matching.1 hQ
    cases s with
    | pos =>
      simp only [pair, Sum.inl.injEq] at h
      rw [h]
    | neg =>
      simp only [pair, Sum.inr.injEq] at h
      rw [β.injective h]
  snd_inj P hP Q hQ h := by
    obtain ⟨i, rfl⟩ := mem_matching.1 hP
    obtain ⟨i', rfl⟩ := mem_matching.1 hQ
    cases s with
    | pos =>
      simp only [pair, Sum.inr.injEq] at h
      rw [β.injective h]
    | neg =>
      simp only [pair, Sum.inl.injEq] at h
      rw [h]

/-- **Each complete matching is solvable**: each equation binds the variable of its own lone
literal, which does not occur in the literals of the list. -/
theorem principal_unifier (hv : Function.Injective v)
    (ht : ∀ i, ∀ x ∈ (t i).vars, x ∉ Set.range v) (β : κ ≃ ν) :
    Principal (equations (family s a t g v) (matching s β)) (unifier t v β) := by
  have hfix : ∀ i, (t i).subst (unifier t v β) = t i := fun i =>
    Contraction.Term.subst_eq_self fun x hx => unifier_apply_of_not_mem β (ht i x hx)
  have hwire : ∀ j, unifier t v β (v j) = t (β.symm j) := unifier_apply hv β
  refine ⟨solves_equations_iff.2 fun P hP => ?_, fun ρ hρ => ⟨ρ, fun x => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := mem_matching.1 hP
    cases s with
    | pos =>
      show (t i).subst _ = (Term.var (v (β i))).subst _
      rw [hfix, Term.subst_var, hwire, Equiv.symm_apply_apply]
    | neg =>
      show (Term.var (v (β i))).subst _ = (t i).subst _
      rw [hfix, Term.subst_var, hwire, Equiv.symm_apply_apply]
  · by_cases hx : x ∈ Set.range v
    · obtain ⟨j, rfl⟩ := hx
      rw [hwire]
      have h := solves_equations_iff.1 hρ _ (pair_mem_matching β (β.symm j))
      cases s with
      | pos =>
        change (t (β.symm j)).subst ρ = (Term.var (v (β (β.symm j)))).subst ρ at h
        rw [Term.subst_var, Equiv.apply_symm_apply] at h
        exact h.symm
      | neg =>
        change (Term.var (v (β (β.symm j)))).subst ρ = (t (β.symm j)).subst ρ at h
        rw [Term.subst_var, Equiv.apply_symm_apply] at h
        exact h
    · rw [unifier_apply_of_not_mem β hx, Term.subst_var]

variable [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]

theorem mem_support_matching {β : κ ≃ ν} {x : (κ ⊕ μ) ⊕ ν} :
    x ∈ support (matching s β) ↔ (∃ i, Sum.inl (Sum.inl i) = x) ∨ ∃ j, Sum.inr j = x := by
  rw [mem_support]
  constructor
  · rintro ⟨P, hP, h⟩
    obtain ⟨i, rfl⟩ := mem_matching.1 hP
    cases s with
    | pos =>
      rcases h with h | h
      · exact Or.inl ⟨i, h⟩
      · exact Or.inr ⟨β i, h⟩
    | neg =>
      rcases h with h | h
      · exact Or.inr ⟨β i, h⟩
      · exact Or.inl ⟨i, h⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨_, pair_mem_matching β i, ?_⟩
      cases s with
      | pos => exact Or.inl rfl
      | neg => exact Or.inr rfl
    · refine ⟨_, pair_mem_matching β (β.symm j), ?_⟩
      cases s with
      | pos => exact Or.inr (by simp [pair])
      | neg => exact Or.inl (by simp [pair])

theorem isClosed_matching (hg : ∀ p, ¬IsLiteralOn {a} (g p)) (β : κ ≃ ν) :
    IsClosed {a} (family s a t g v) (matching s β) := by
  intro x hx
  rw [mem_support_matching]
  rcases x with ((i | p) | j)
  · exact Or.inl ⟨i, rfl⟩
  · exact absurd hx (hg p)
  · exact Or.inr ⟨j, rfl⟩

/-- **Complete matchings are bijections**: a complete matching on `a` is the matching of a
bijection from the literals on `a` to the lone literals. -/
theorem exists_eq_matching (hg : ∀ p, ¬IsLiteralOn {a} (g p))
    {M : Finset (((κ ⊕ μ) ⊕ ν) × ((κ ⊕ μ) ⊕ ν))}
    (hM : IsMatching {a} (family s a t g v) M) (hcl : IsClosed {a} (family s a t g v) M) :
    ∃ β : κ ≃ ν, matching s β = M := by
  have hP : ∀ P ∈ M, ∃ i j, pair s i j = P := fun P hPM =>
    (isPair_family hg).1 (hM.isPair P hPM)
  have hK : ∀ i, ∃ j, pair s i j ∈ M := by
    intro i
    obtain ⟨P, hPM, h⟩ := mem_support.1 (hcl (Sum.inl (Sum.inl i)) (by
      simp [IsLiteralOn, family]))
    obtain ⟨i', j, rfl⟩ := hP P hPM
    refine ⟨j, ?_⟩
    have hi : i' = i := by
      cases s <;> rcases h with h | h <;>
        simp only [pair, Sum.inl.injEq, reduceCtorEq] at h <;> exact h
    rwa [hi] at hPM
  have hW : ∀ j, ∃ i, pair s i j ∈ M := by
    intro j
    obtain ⟨P, hPM, h⟩ := mem_support.1 (hcl (Sum.inr j) (by
      simp [IsLiteralOn, family]))
    obtain ⟨i, j', rfl⟩ := hP P hPM
    refine ⟨i, ?_⟩
    have hj : j' = j := by
      cases s <;> rcases h with h | h <;>
        simp only [pair, Sum.inr.injEq, reduceCtorEq] at h <;> exact h
    rwa [hj] at hPM
  choose f hf using hK
  choose f' hf' using hW
  refine ⟨⟨f, f', fun i => eq_of_pair_right hM (hf' (f i)) (hf i),
    fun j => eq_of_pair_left hM (hf (f' j)) (hf' j)⟩, ?_⟩
  ext P
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := mem_matching.1 h
    exact hf i
  · intro h
    obtain ⟨i, j, rfl⟩ := hP P h
    rw [eq_of_pair_left hM h (hf i)]
    exact pair_mem_matching _ i

/-- **The contraction along a complete matching** is the list of the other items, with the
variable of each lone literal `j` turned into the argument of the literal `β⁻¹ j`. -/
theorem residual_matching [Fintype μ] [Fintype ν] (hv : Function.Injective v)
    (ht : ∀ i, ∀ x ∈ (t i).vars, x ∉ Set.range v) (β : κ ≃ ν) :
    residual (family s a t g v) (matching s β) =
      Configuration.ofFamily fun p => (g p).subst (unifier t v β) := by
  rw [residual_eq (principal_unifier hv ht β)]
  let φ : μ → {x // x ∉ support (matching s β)} := fun p =>
    ⟨Sum.inl (Sum.inr p), by rw [mem_support_matching]; simp⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro p p' h
      have h' : (Sum.inl (Sum.inr p) : (κ ⊕ μ) ⊕ ν) = Sum.inl (Sum.inr p') :=
        congrArg Subtype.val h
      simpa using h'
    · rintro ⟨x, hx⟩
      rw [mem_support_matching] at hx
      rcases x with ((i | p) | j)
      · exact absurd (Or.inl ⟨i, rfl⟩) hx
      · exact ⟨p, rfl⟩
      · exact absurd (Or.inr ⟨j, rfl⟩) hx
  rw [← Configuration.ofFamily_comp_equiv (Equiv.ofBijective φ hφ)]
  rfl

/-- The number of bijections between two finite types. -/
theorem card_equiv_eq (κ ν : Type*) [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] :
    Fintype.card (κ ≃ ν) =
      if Fintype.card κ = Fintype.card ν then (Fintype.card κ).factorial else 0 := by
  split_ifs with h
  · exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  · exact Fintype.card_eq_zero_iff.2 ⟨fun e => h (Fintype.card_congr e)⟩

omit [DecidableEq μ] in
/-- **The count with lone literals**: the complete solvable matchings on `a` of a list beside
lone literals are the bijections `β` between its literals on `a` and the lone literals, each with
the other items of the list as contraction, the variable of each lone literal `j` turned into the
argument of `β⁻¹ j`. -/
theorem expectCount_family [Fintype μ] [Fintype ν] (hg : ∀ p, ¬IsLiteralOn {a} (g p))
    (hv : Function.Injective v) (ht : ∀ i, ∀ x ∈ (t i).vars, x ∉ Set.range v) :
    expectCount {a} (Configuration.ofFamily (family s a t g v)) =
      ∑ β : κ ≃ ν,
        Finsupp.single (Configuration.ofFamily fun p => (g p).subst (unifier t v β)) 1 := by
  classical
  rw [expectCount_ofFamily]
  have hset : ((solvableMatchings {a} (family s a t g v)).filter fun M =>
      IsClosed {a} (family s a t g v) M) = Finset.univ.image (matching s) := by
    ext M
    simp only [Finset.mem_filter, mem_solvableMatchings, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨hM, -⟩, hcl⟩
      exact exists_eq_matching hg hM hcl
    · rintro ⟨β, rfl⟩
      exact ⟨⟨isMatching_matching hg β, _, (principal_unifier hv ht β).1⟩,
        isClosed_matching hg β⟩
  rw [hset, Finset.sum_image fun β _ β' _ hββ' => matching_injective hββ']
  exact Finset.sum_congr rfl fun β _ => by rw [residual_matching hv ht β]

omit [DecidableEq μ] in
/-- **The count with one contraction**: when the contraction along each bijection is `R`, the
count is the number of bijections times `R`: `k!` times `R` for `k` lone literals beside `k`
literals on `a`, and none for other numbers (`CfgWires.card_equiv_eq`). -/
theorem expectCount_family_of_forall [Fintype μ] [Fintype ν] (hg : ∀ p, ¬IsLiteralOn {a} (g p))
    (hv : Function.Injective v) (ht : ∀ i, ∀ x ∈ (t i).vars, x ∉ Set.range v)
    {R : Configuration S}
    (hR : ∀ β : κ ≃ ν, Configuration.ofFamily (fun p => (g p).subst (unifier t v β)) = R) :
    expectCount {a} (Configuration.ofFamily (family s a t g v)) =
      Fintype.card (κ ≃ ν) • Finsupp.single R 1 := by
  rw [expectCount_family hg hv ht, Finset.sum_congr rfl fun β _ => by rw [hR β],
    Finset.sum_const, Finset.card_univ]

end Matchings

/-! ## Gadgets as lone literals -/

section GadgetFamilies

variable {S : Type u} {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
  {s : Sign} {a : S} {t : κ → Term S} {g : μ → Item S} {v : ν → ℕ}

/-- **Gadgets as lone literals**: a list beside the gadgets `[a^{-s}(y_j), h(y_j)]` is the list
with the items `h(y_j)` among its other items, beside the lone literals `a^{-s}(y_j)`. -/
theorem ofFamily_gadgetFamily (h : Term S → Item S) :
    Configuration.ofFamily (Sum.elim (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g)
        (Sum.elim (fun j => Item.literal ⟨s.flip, a, .var (v j)⟩) fun j => h (.var (v j)))) =
      Configuration.ofFamily (family s a t (Sum.elim g fun j => h (.var (v j))) v) := by
  let e : (κ ⊕ μ) ⊕ (ν ⊕ ν) ≃ (κ ⊕ (μ ⊕ ν)) ⊕ ν :=
    { toFun := fun x => match x with
        | .inl (.inl i) => .inl (.inl i)
        | .inl (.inr p) => .inl (.inr (.inl p))
        | .inr (.inl j) => .inr j
        | .inr (.inr j) => .inl (.inr (.inr j))
      invFun := fun x => match x with
        | .inl (.inl i) => .inl (.inl i)
        | .inl (.inr (.inl p)) => .inl (.inr p)
        | .inl (.inr (.inr j)) => .inr (.inr j)
        | .inr j => .inr (.inl j)
      left_inv := by rintro ((i | p) | (j | j)) <;> rfl
      right_inv := by rintro ((i | p | j) | j) <;> rfl }
  refine Eq.trans ?_ (Configuration.ofFamily_comp_equiv e _)
  congr 1
  funext x
  rcases x with ((i | p) | (j | j)) <;> rfl

/-- **The contraction beside gadgets**: along each bijection `β`, the items `h(y_j)` of the
gadgets become `h(t i)` for `j = β i`, so the contraction is the list with each `a^s(t i)` turned
into `h(t i)`, for a template `h` that commutes with substitutions. -/
theorem ofFamily_subst_unifier_gadget (hv : Function.Injective v)
    (hgv : ∀ p, ∀ x ∈ (g p).vars, x ∉ Set.range v) {h : Term S → Item S}
    (hsub : ∀ u θ, (h u).subst θ = h (u.subst θ)) (β : κ ≃ ν) :
    Configuration.ofFamily
        (fun p => ((Sum.elim g fun j => h (.var (v j))) p).subst (unifier t v β)) =
      Configuration.ofFamily (Sum.elim (fun i => h (t i)) g) := by
  refine Eq.trans ?_ (Configuration.ofFamily_comp_equiv
    ((Equiv.sumComm μ ν).trans (Equiv.sumCongr β.symm (Equiv.refl μ))) _)
  congr 1
  funext p
  rcases p with q | j
  · exact Contraction.Item.subst_eq_self fun x hx => unifier_apply_of_not_mem β (hgv q x hx)
  · show (h (.var (v j))).subst (unifier t v β) = h (t (β.symm j))
    rw [hsub, Term.subst_var, unifier_apply hv β]

end GadgetFamilies

/-! ## Powers of a gadget -/

section Powers

variable {S : Type u}

/-- The configuration of the gadget `[a^{-s}(y), h(y)]` of the sign `s` on `a`, for a template `h`
from terms to items: it takes a literal `a^s(t)` to `h(t)`. -/
def gadgetConfiguration (s : Sign) (a : S) (h : Term S → Item S) : Configuration S :=
  Configuration.mk [.literal ⟨s.flip, a, .var 0⟩, h (.var 0)]

/-- The configuration of the wire of the sign `s` from `a` to `b`, `[a^{-s}(y), b^s(y)]`: it
takes a literal `a^s(t)` to `b^s(t)`. -/
def wireConfiguration (s : Sign) (a b : S) : Configuration S :=
  Configuration.mk [.literal ⟨s.flip, a, .var 0⟩, .literal ⟨s, b, .var 0⟩]

/-- A wire is the gadget of the template `t ↦ b^s(t)`. -/
theorem wireConfiguration_eq_gadget (s : Sign) (a b : S) :
    wireConfiguration s a b = gadgetConfiguration s a fun u => .literal ⟨s, b, u⟩ := rfl

theorem heads_wireConfiguration {s : Sign} {a b : S} {p : Sign × S} :
    p ∈ (wireConfiguration s a b).heads ↔ p = (s.flip, a) ∨ p = (s, b) := by
  simp [wireConfiguration, listHeads, Item.head, eq_comm]

/-- The literals at `c` of a wire: one for each end at `c`. -/
theorem _root_.Contraction.Configuration.literalCount_wireConfiguration [DecidableEq S] (t : Sign)
    (a b c : S) :
    (wireConfiguration t a b).literalCount c =
      (if a = c then 1 else 0) + if b = c then 1 else 0 := by
  simp only [wireConfiguration, Configuration.literalCount_mk, countAt, List.countP_cons,
    List.countP_nil, literalAt_literal, decide_eq_true_eq]
  split_ifs <;> simp_all

variable {h : Term S → Item S}

theorem mk_gadget_var (hsub : ∀ u θ, (h u).subst θ = h (u.subst θ)) (s : Sign) (a : S)
    (V : ℕ) :
    Configuration.mk [.literal ⟨s.flip, a, .var V⟩, h (.var V)] = gadgetConfiguration s a h := by
  rw [gadgetConfiguration, ← Configuration.mk_map_rename (Equiv.swap 0 V)
    [.literal ⟨s.flip, a, .var 0⟩, h (.var 0)]]
  have h₂ : Item.rename (Equiv.swap 0 V) (h (.var 0)) = h (.var V) := by
    rw [Item.rename, hsub, Term.subst_var, Equiv.swap_apply_left]
  simp only [List.map_cons, List.map_nil, h₂]
  rfl

/-- `n` gadgets of the sign `s` on `a` for the template `h`, with the variables
`V, …, V + n - 1`. -/
def gadgets (s : Sign) (a : S) (h : Term S → Item S) (V n : ℕ) : Fin n ⊕ Fin n → Item S :=
  Sum.elim (fun j => .literal ⟨s.flip, a, .var (V + j)⟩) fun j => h (.var (V + j))

theorem ofFamily_gadgets_one (hsub : ∀ u θ, (h u).subst θ = h (u.subst θ)) (s : Sign) (a : S)
    (V : ℕ) : Configuration.ofFamily (gadgets s a h V 1) = gadgetConfiguration s a h := by
  rw [gadgets, Configuration.ofFamily_sum_elim_eq, Fin.univ_val_map, Fin.univ_val_map,
    List.ofFn_succ, List.ofFn_zero, List.ofFn_succ, List.ofFn_zero, Multiset.coe_add,
    Configuration.ofMultiset_coe, ← mk_gadget_var hsub s a V]
  rfl

/-- **Powers of a gadget**: `n` gadgets with distinct variables are the `n`-th power of the
gadget, for a template that commutes with substitutions and keeps the variables. -/
theorem ofFamily_gadgets (hsub : ∀ u θ, (h u).subst θ = h (u.subst θ))
    (hvars : ∀ u, (h u).vars = u.vars) (s : Sign) (a : S) (V : ℕ) :
    ∀ n, Configuration.ofFamily (gadgets s a h V n) = gadgetConfiguration s a h ^ n
  | 0 => by
    rw [pow_zero, Configuration.ofFamily, Finset.univ_eq_empty, Finset.empty_val,
      Multiset.map_zero, ← Multiset.coe_nil, Configuration.ofMultiset_coe]
    rfl
  | n + 1 => by
    have hap : ∀ x, Configuration.FVarOf x (gadgets s a h V n) →
        ¬Configuration.FVarOf x (gadgets s a h (V + n) 1) := by
      rintro x ⟨i, hi⟩ ⟨i', hi'⟩
      have hlt : ∀ j : Fin n, (j : ℕ) < n := fun j => j.isLt
      rcases i with j | j <;> rcases i' with j' | j' <;>
        simp only [gadgets, Sum.elim_inl, Sum.elim_inr, hvars] at hi hi' <;>
        simp [TranscendentalSyntax.Item.vars, Term.vars] at hi hi' <;>
        have := hlt j <;> omega
    have he : gadgets s a h V (n + 1) = Sum.elim (gadgets s a h V n) (gadgets s a h (V + n) 1) ∘
        ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
          (Equiv.sumSumSumComm _ _ _ _)) := by
      funext x
      rcases x with j | j <;> induction j using Fin.lastCases with
      | last => simp [gadgets, Equiv.sumSumSumComm]
      | cast j => simp [gadgets, Equiv.sumSumSumComm]
    rw [he, Configuration.ofFamily_comp_equiv, Configuration.ofFamily_sum_elim hap,
      ofFamily_gadgets hsub hvars s a V n, ofFamily_gadgets_one hsub, pow_succ]

end Powers

end CfgWires

/-! ## The expectation beside gadgets and wires -/

namespace CfgSeries

variable {S : Type u}

/-- A configuration whose literals on `a` have the sign `s`, with those literals first. -/
theorem exists_literals_first {a : S} {s : Sign} (K : Configuration S)
    (hK : ∀ s', (s', a) ∈ K.heads → s' = s) :
    ∃ (k p : ℕ) (t : Fin k → Term S) (g : Fin p → Item S),
      Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g) = K ∧
        ∀ q, ¬IsLiteralOn {a} (g q) := by
  classical
  let P : Fin K.size → Prop := fun i => IsLiteralOn {a} (K.family i)
  have hlit : ∀ i, P i → K.family i = .literal ⟨s, a, Item.arg (K.family i)⟩ := by
    intro i hi
    obtain ⟨s', f, hh, hf⟩ := isLiteralOn_iff_head.1 hi
    rw [Set.mem_singleton_iff] at hf
    subst hf
    have hs : s' = s := hK s' (by
      rw [← Configuration.ofFamily_family K, Configuration.heads_ofFamily]
      exact ⟨i, hh⟩)
    subst hs
    exact Item.eq_literal_of_head hh
  let eκ := Fintype.equivFin {i // P i}
  let eμ := Fintype.equivFin {i // ¬P i}
  refine ⟨_, _, fun i => Item.arg (K.family (eκ.symm i).1), fun q => K.family (eμ.symm q).1, ?_,
    fun q => (eμ.symm q).2⟩
  have h : (Sum.elim (fun i => Item.literal ⟨s, a, Item.arg (K.family (eκ.symm i).1)⟩)
      fun q => K.family (eμ.symm q).1) =
      K.family ∘ (Equiv.sumCompl P) ∘ (Equiv.sumCongr eκ eμ).symm := by
    funext y
    rcases y with i | q
    · exact (hlit _ (eκ.symm i).2).symm
    · rfl
  rw [h, ← Function.comp_assoc, Configuration.ofFamily_comp_equiv,
    Configuration.ofFamily_comp_equiv, Configuration.ofFamily_family]

/-- **The exponential beside a configuration with `k!` matchings at the power `k`**: if, for each
`n`, the configuration `K · L^n` has on `A` the count `k!` times `R` when `n = k` and none
otherwise, then `E_A[K · e^L] = R`, weights kept, as `e^L = ∑_n L^n / n!`. -/
theorem expect_single_mul_exp_of_expectCount {A : Set S} {K L R : Configuration S} {k : ℕ}
    (h : ∀ n, expectCount A (K * L ^ n) =
      (if k = n then k.factorial else 0) • Finsupp.single R 1) :
    expect A (single K 1 * exp (single L 1)) = single R 1 := by
  rw [exp_single, mul_tsum, expect_tsum]
  simp only [mul_smul', single_mul_single, one_mul, expect_smul, expect_single, one_smul, h]
  rw [tsum_eq_single k fun n hn => by
      rw [ite_eq_right (Ne.symm hn), zero_smul, map_zero, smul_zero],
    ite_eq_left rfl, map_nsmul, ofCount_single, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    Nat.cast_one, ENNReal.inv_mul_cancel (by exact_mod_cast k.factorial_ne_zero)
      (ENNReal.natCast_ne_top _), one_smul]

/-- **One gadget**: executing `a` on a configuration whose literals on `a` are `a^s(t i)`, beside
the exponential of the gadget `[a^{-s}(y), h(y)]`, turns each `a^s(t i)` into `h(t i)`, weights
kept, for a template `h` without literal on `a` that commutes with substitutions and keeps the
variables: the term with `k` gadgets is `k!/k!` times the configuration with the literals turned,
where the gadgets are the configuration `G^k` (`CfgWires.ofFamily_gadgets`), and their items
`h(y)` are among the other items of the list (`CfgWires.ofFamily_gadgetFamily`). -/
theorem expect_ofFamily_mul_exp_gadget {a : S} {h : Term S → Item S}
    (hh : ∀ u, ¬IsLiteralOn {a} (h u)) (hsub : ∀ u θ, (h u).subst θ = h (u.subst θ))
    (hvars : ∀ u, (h u).vars = u.vars) (s : Sign) {k p : ℕ} (t : Fin k → Term S)
    (g : Fin p → Item S) (hg : ∀ q, ¬IsLiteralOn {a} (g q)) :
    expect {a}
        (single (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g)) 1 *
          exp (single (CfgWires.gadgetConfiguration s a h) 1)) =
      single (Configuration.ofFamily (Sum.elim (fun i => h (t i)) g)) 1 := by
  classical
  obtain ⟨V₁, hV₁⟩ := exists_bound fun i => (t i).vars
  obtain ⟨V₂, hV₂⟩ := exists_bound fun q => (g q).vars
  refine expect_single_mul_exp_of_expectCount (k := k) fun n => ?_
  have hv : Function.Injective fun j : Fin n => V₁ + V₂ + (j : ℕ) := fun j j' hj =>
    Fin.ext (by simpa using hj)
  have hap : ∀ x, Configuration.FVarOf x (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g) →
      ¬Configuration.FVarOf x (CfgWires.gadgets s a h (V₁ + V₂) n) := by
    rintro x ⟨y, hy⟩ ⟨z, hz⟩
    have hx : x < V₁ + V₂ := by
      rcases y with i | q
      · have := hV₁ i x hy
        omega
      · have := hV₂ q x hy
        omega
    rcases z with j | j <;>
      simp only [CfgWires.gadgets, Sum.elim_inl, Sum.elim_inr, hvars] at hz <;>
      simp [TranscendentalSyntax.Item.vars, Term.vars] at hz <;>
      omega
  have hg' : ∀ p', ¬IsLiteralOn {a}
      ((Sum.elim g fun j : Fin n => h (.var (V₁ + V₂ + (j : ℕ)))) p') := by
    rintro (q | j)
    exacts [hg q, hh _]
  rw [← CfgWires.ofFamily_gadgets hsub hvars s a (V₁ + V₂) n,
    ← Configuration.ofFamily_sum_elim hap, CfgWires.gadgets,
    CfgWires.ofFamily_gadgetFamily (v := fun j : Fin n => V₁ + V₂ + (j : ℕ)) h,
    CfgWires.expectCount_family_of_forall hg' hv (fun i x hx ⟨j, hj⟩ => by
      have := hV₁ i x hx
      simp only at hj
      omega) fun β => CfgWires.ofFamily_subst_unifier_gadget hv (fun q x hx ⟨j, hj⟩ => by
        have := hV₂ q x hx
        simp only at hj
        omega) hsub β,
    CfgWires.card_equiv_eq, Fintype.card_fin, Fintype.card_fin]

/-- **One symbol**: executing `a` on a configuration beside the exponential of the wire of the
sign `s` from `a` to `b` relabels `a` to `b`, when the literals of the configuration on `a` have
the sign `s`; the wire is the gadget of the template `t ↦ b^s(t)`. -/
theorem expect_single_mul_exp_wire [DecidableEq S] {a b : S} (hab : b ≠ a) (s : Sign)
    (K : Configuration S)
    (hK : ∀ s', (s', a) ∈ K.heads → s' = s) :
    expect {a} (single K 1 * exp (single (CfgWires.wireConfiguration s a b) 1)) =
      single (K.relabel (Function.update id a b)) 1 := by
  classical
  obtain ⟨k, p, t, g, hKe, hg⟩ := exists_literals_first K hK
  have htarget : Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, b, t i⟩) g) =
      K.relabel (Function.update id a b) := by
    rw [← hKe, Configuration.relabel_ofFamily]
    congr 1
    funext y
    rcases y with i | q
    · show Item.literal ⟨s, b, t i⟩ = Item.literal ⟨s, Function.update id a b a, t i⟩
      rw [Function.update_self]
    · show g q = relabelItem (Function.update id a b) (g q)
      have hq := hg q
      generalize g q = x at hq ⊢
      cases x with
      | term u => rfl
      | literal l =>
        have hl : l.symbol ≠ a := hq
        show Item.literal l = Item.literal { l with symbol := Function.update id a b l.symbol }
        rw [Function.update_of_ne hl]
        rfl
  calc expect {a} (single K 1 * exp (single (CfgWires.wireConfiguration s a b) 1))
      = single (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, b, t i⟩) g)) 1 := by
        rw [← hKe]
        exact expect_ofFamily_mul_exp_gadget (h := fun u => Item.literal ⟨s, b, u⟩)
          (fun _ => hab) (fun _ _ => rfl) (fun _ => rfl) s t g hg
    _ = single (K.relabel (Function.update id a b)) 1 := by rw [htarget]

/-- **Several symbols**: executing the symbols `a t`, `t ∈ U`, on a configuration beside the
exponentials of the wires of the signs `sg t` from `a t` to `b t` relabels each `a t` to `b t`,
when the literals of the configuration on `a t` have the sign `sg t`; by (E1) and (E2), one
symbol at a time. -/
theorem expect_single_mul_prod_exp_wire {T : Type*} (a b : T → S) (sg : T → Sign)
    (ha : Function.Injective a) (hab : ∀ t t', b t' ≠ a t) (U : Finset T) :
    ∀ K : Configuration S, (∀ t ∈ U, ∀ s', (s', a t) ∈ K.heads → s' = sg t) →
      ∀ ρ : S → S, (∀ t ∈ U, ρ (a t) = b t) → (∀ c, (∀ t ∈ U, a t ≠ c) → ρ c = c) →
        expect (a '' U)
            (single K 1 * ∏ t ∈ U, exp (single (CfgWires.wireConfiguration (sg t) (a t) (b t)) 1)) =
          single (K.relabel ρ) 1 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro K _ ρ _ hρ
    have hid : ρ = id := funext fun c => hρ c fun t ht => absurd ht (Finset.notMem_empty t)
    rw [Finset.coe_empty, Set.image_empty, Finset.prod_empty, mul_one, expect_empty, hid,
      Configuration.relabel_id]
  | insert t₀ U ht₀ ih =>
    intro K hK ρ hρ₁ hρ₂
    set P := ∏ t ∈ U, exp (single (CfgWires.wireConfiguration (sg t) (a t) (b t)) 1)
    have hfree : ∀ K K' : Configuration S, K.Free {a t₀} → K'.Free {a t₀} →
        (K * K').Free {a t₀} := fun K K' hK hK' => Configuration.free_mul.2 ⟨hK, hK'⟩
    have hP : P.SupportedOn (Configuration.Free {a t₀}) := by
      refine SupportedOn.prod hfree (Configuration.free_one _) U fun t ht => ?_
      refine SupportedOn.exp hfree (Configuration.free_one _) (supportedOn_single ?_ 1)
      rw [Configuration.free_iff_heads]
      intro p hp hpa
      rw [Set.mem_singleton_iff] at hpa
      rcases CfgWires.heads_wireConfiguration.1 hp with rfl | rfl
      · exact (fun h : t = t₀ => ht₀ (h ▸ ht)) (ha hpa)
      · exact hab t₀ t hpa
    obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = Function.update ρ (a t₀) (a t₀) := ⟨_, rfl⟩
    have hcomp : ρ' ∘ Function.update id (a t₀) (b t₀) = ρ := by
      funext c
      by_cases hc : c = a t₀
      · subst hc
        rw [Function.comp_apply, Function.update_self, hρ', Function.update_of_ne (hab t₀ t₀),
          hρ₂ (b t₀) fun t _ => (hab t t₀).symm, hρ₁ t₀ (Finset.mem_insert_self t₀ U)]
      · rw [Function.comp_apply, Function.update_of_ne hc, id, hρ', Function.update_of_ne hc]
    have hK₁ : ∀ t ∈ U, ∀ s', (s', a t) ∈ (K.relabel (Function.update id (a t₀) (b t₀))).heads →
        s' = sg t := by
      intro t ht s' hs'
      rw [Configuration.heads_relabel] at hs'
      obtain ⟨⟨s'', c⟩, hc, hq⟩ := hs'
      simp only [Prod.mk.injEq] at hq
      obtain ⟨hs, hq⟩ := hq
      subst hs
      by_cases hct : c = a t₀
      · subst hct
        rw [Function.update_self] at hq
        exact absurd hq (hab t t₀)
      · rw [Function.update_of_ne hct, id] at hq
        subst hq
        exact hK t (Finset.mem_insert_of_mem ht) _ hc
    have hρ₁' : ∀ t ∈ U, ρ' (a t) = b t := fun t ht => by
      have hne : a t ≠ a t₀ := fun h => ht₀ (ha h ▸ ht)
      rw [hρ', Function.update_of_ne hne, hρ₁ t (Finset.mem_insert_of_mem ht)]
    have hρ₂' : ∀ c, (∀ t ∈ U, a t ≠ c) → ρ' c = c := fun c hc => by
      by_cases hct : c = a t₀
      · subst hct
        rw [hρ']
        exact Function.update_self _ _ _
      · rw [hρ', Function.update_of_ne hct]
        refine hρ₂ c fun t ht => ?_
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact Ne.symm hct
        · exact hc t ht
    have himg : (a '' ↑(insert t₀ U) : Set S) = {a t₀} ∪ a '' ↑U := by
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq]
    rw [Finset.prod_insert ht₀, himg, ← expect_expect,
      show single K 1 * (exp (single (CfgWires.wireConfiguration (sg t₀) (a t₀) (b t₀)) 1) * P) =
        P * (single K 1 * exp (single (CfgWires.wireConfiguration (sg t₀) (a t₀) (b t₀)) 1)) by
        ring,
      expect_mul_of_supportedOn hP,
      expect_single_mul_exp_wire (hab t₀ t₀) (sg t₀) K (hK t₀ (Finset.mem_insert_self t₀ U)),
      mul_comm, ih _ hK₁ ρ' hρ₁' hρ₂', Configuration.relabel_relabel, hcomp]

end CfgSeries

end Contraction.AtOne
