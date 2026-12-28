import TranscendentalSyntaxMathlib.Width.DisjointCertificate
import Mathlib.Data.List.Rotate

/-!
# Shared values: the words of a flow and a rotation

Lemma "Shared values"(1) (RES-141), being placed in Paper IV (Resources) Section 7.9, with
Definition 2.4 (RES-005) of Paper IV at main 1bc4e5e9. Let `g = [t, t']` be a flow and `X` a term
whose variables are the common variables of `t` and `t'` (the lemma's tuple `x̄ = (x_1, …, x_m)`).
The lemma reads the flows of the words `g C_k^(e_1) g ⋯ C_k^(e_(n-1)) g` of `Q = g + C_k`, with
`C_k` the rotation of `k`-tuples, on the shared-value flows `K_e`.

* **The flow of a path** (`FlowOf p a b`): `[a, b]` realizes exactly the pairs that the path `p`
  realizes. It is the principal product of `p` renamed apart, up to renaming (`flowOf_product`,
  `variant_of_flowOf`), and it exists exactly when that product is defined (`exists_flowOf_iff`).
* **The flow splits at its shared variables** (`split_at_shared`): `g` realizes the pairs of
  `π = [t, X]` followed by `π' = [X, t']`. So the word `g c_1 g ⋯ c_(n-1) g`, with any paths
  `c_i`, or nothing, between the copies of `g` (`flowWord`), realizes the pairs of
  `π (π' c_1 π) ⋯ (π' c_(n-1) π) π'` (`realizes_flowWord`).
* **The lemma for any middle paths.** The word has a flow exactly when its parts `π' c_i π`,
  taken together, have one (`exists_flowOf_flowWord_iff`); a flow `[X[β], X[β']]` of the parts
  gives the flow `[t[fill β], t'[fill β']]` of the word, with the values `β` on the variables of
  `X` and fresh variables for the other variables of `t` and `t'` (`fill`, `flowOf_flowWord`);
  and different flows of the parts give different flows of the word (`variant_of_flowWord`).
  By products in stages (`realizes_stages`, `exists_flowOf_sharedWord_iff`), the flow of the
  parts is the principal product of the flows `K_i` of the parts `π' c_i π` (`pathOf`).
* **The rotation** (`rotationPath`, `rotationPower`): `π' C_k^e` realizes the pairs of
  `[X, t'_(e)]` (`shared_rotation`), so the part `π' C_k^e π` has the flows of the path
  `[X, t'_(e)], [t, X]` (`realizes_sharedPart_rotation`), whose one equation, renamed apart, is
  the lemma's `t'_(e) ≐ t°` (`sharedValuePath_equations`): its flow is the shared-value flow
  `K_e` (`SharedValueFlow`).
* **Lemma "Shared values"(1)**: `shared_values_defined`, `shared_values_flow` and
  `shared_values_injective`.

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`realizes`; `FiniteUnification.Principal`; `GroundBasis.Instance`, `Variant`, `Instance.refl`;
`Term.subst`, `Term.subst_pair`, `Term.subst_var`, `Term.subst_comp`,
`Term.subst_congr_of_absent`, `Term.Absent`. From Mathlib: `Nat.pair`, `Nat.unpair_pair`,
`List.rotate`, `List.rotate_rotate`, `List.rotate_zero`, `List.map_rotate`, `List.length_rotate`,
`List.Forall₂`, `List.forall₂_map_left_iff`. From this package: `Width/DisjointFlows.lean`
(`appendPath`, `first_appendPath`, `last_appendPath`, `realizes_appendPath`,
`realizes_iff_instance`, `withFront`), `Width/DisjointProducts.lean` (`realizes_one_iff`,
`instance_iff_of_variant`, `variant_of_instances`), `Width/RenamingApart.lean` (`renameAt`,
`apartFrom`, `freshScopes_apartFrom`, `renamed_apartFrom`, `realizes_of_renamed`,
`realizes_cons_iff`, `principal_of_realizes`) and `Width/DisjointCertificate.lean`
(`optRealizes`, `realizes_withFront`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure FiniteUnification GroundBasis

universe u
variable {Symbol : Type u}

/-! ## Substitutions on the variables of a term -/

/-- Substitutions that give a term the same value agree on its variables. -/
theorem agree_of_subst {σ σ' : Nat → Term Symbol} (s : Term Symbol)
    (h : s.subst σ = s.subst σ') (v : Nat) (hv : ¬ Term.Absent v s) : σ v = σ' v := by
  induction s with
  | var x =>
    have hx : x = v := Classical.byContradiction fun hne => hv hne
    subst hx
    exact h
  | symbol _ => exact (hv trivial).elim
  | pair a b iha ihb =>
    simp only [Term.subst_pair, Term.pair.injEq] at h
    by_cases ha : Term.Absent v a
    · exact ihb h.2 fun hb => hv ⟨ha, hb⟩
    · exact iha h.1 ha

/-- A term renamed for the place `j`, then substituted: the substitution read at the place `j`. -/
theorem subst_renameAt (j : Nat) (s : Term Symbol) (τ : Nat → Term Symbol) :
    (renameAt j s).subst τ = s.subst fun w => τ (Nat.pair j w) := by
  rw [renameAt, Term.subst_comp]
  rfl

/-! ## The flow of a path -/

/-- **The flow of a path.** `[a, b]` realizes exactly the pairs that the path `p` realizes. With
fresh scopes the realized pairs are the instances of the principal product
(`realizes_iff_instance`), so `[a, b]` is the principal product of `p` renamed apart, up to
renaming (`flowOf_product`, `variant_of_flowOf`); it exists exactly when that product is defined
(`exists_flowOf_iff`). -/
def FlowOf (p : Path Symbol) (a b : Term Symbol) : Prop :=
  ∀ x y, Instance (.pair x y) (.pair a b) ↔ p.realizes x y

/-- The principal product of a path with fresh scopes is a flow of every path with its pairs. -/
theorem flowOf_product {p w : Path Symbol} (hw : w.freshScopes)
    (hwr : ∀ x y, w.realizes x y ↔ p.realizes x y) {μ : Nat → Term Symbol}
    (hμ : Principal w.equations μ) : FlowOf p (w.first.subst μ) (w.last.subst μ) :=
  fun x y => (realizes_iff_instance w hw hμ x y).symm.trans (hwr x y)

/-- Two flows of a path are renamings of each other. -/
theorem variant_of_flowOf {p : Path Symbol} {a b c d : Term Symbol} (h₁ : FlowOf p a b)
    (h₂ : FlowOf p c d) : Variant (.pair a b) (.pair c d) :=
  variant_of_instances fun x y => (h₁ x y).trans (h₂ x y).symm

theorem realizes_of_flowOf {p : Path Symbol} {a b : Term Symbol} (h : FlowOf p a b) :
    p.realizes a b :=
  (h a b).mp (Instance.refl _)

theorem exists_flowOf_of_realizes {p : Path Symbol} {x y : Term Symbol} (h : p.realizes x y) :
    ∃ a b, FlowOf p a b := by
  obtain ⟨μ, hμ⟩ := principal_of_realizes (freshScopes_apartFrom p 0)
    ((realizes_of_renamed (renamed_apartFrom p 0) x y).mp h)
  exact ⟨_, _, flowOf_product (freshScopes_apartFrom p 0)
    (fun x y => (realizes_of_renamed (renamed_apartFrom p 0) x y).symm) hμ⟩

/-- **A path has a flow exactly when its principal product, renamed apart, is defined.** -/
theorem exists_flowOf_iff (p : Path Symbol) :
    (∃ a b, FlowOf p a b) ↔ ∃ μ, Principal (apartFrom 0 p).equations μ := by
  constructor
  · rintro ⟨a, b, h⟩
    exact principal_of_realizes (freshScopes_apartFrom p 0)
      ((realizes_of_renamed (renamed_apartFrom p 0) a b).mp (realizes_of_flowOf h))
  · rintro ⟨μ, hμ⟩
    exact ⟨_, _, flowOf_product (freshScopes_apartFrom p 0)
      (fun x y => (realizes_of_renamed (renamed_apartFrom p 0) x y).symm) hμ⟩

/-- The left term of a realized pair is an instance of the first term of the path. -/
theorem instance_first {p : Path Symbol} {x y : Term Symbol} (h : p.realizes x y) :
    Instance x p.first := by
  cases p with
  | one a b => obtain ⟨ρ, h₁, -⟩ := h; exact ⟨ρ, h₁⟩
  | cons a b q => obtain ⟨ρ, h₁, -⟩ := h; exact ⟨ρ, h₁⟩

/-- The right term of a realized pair is an instance of the last term of the path. -/
theorem instance_last {p : Path Symbol} :
    ∀ {x y : Term Symbol}, p.realizes x y → Instance y p.last := by
  induction p with
  | one a b => intro x y h; obtain ⟨ρ, -, h₂⟩ := h; exact ⟨ρ, h₂⟩
  | cons a b q ih => intro x y h; obtain ⟨ρ, -, h₂⟩ := h; exact ih h₂

/-! ## The flow splits at its shared variables -/

/-- **The flow splits at its shared variables.** When every common variable of `t` and `t'` is a
variable of `X`, the flow `[t, t']` realizes exactly the pairs of `[t, X]` followed by
`[X, t']`. -/
theorem split_at_shared {t t' X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v t' → ¬ Term.Absent v X) (x y : Term Symbol) :
    Instance (.pair x y) (.pair t t') ↔
      ∃ z, Instance (.pair x z) (.pair t X) ∧ Instance (.pair z y) (.pair X t') := by
  classical
  constructor
  · rintro ⟨ρ, h⟩
    simp only [Term.subst_pair, Term.pair.injEq] at h
    exact ⟨X.subst ρ, ⟨ρ, by rw [Term.subst_pair, h.1]⟩, ⟨ρ, by rw [Term.subst_pair, h.2]⟩⟩
  · rintro ⟨z, ⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩
    simp only [Term.subst_pair, Term.pair.injEq] at hσ hσ'
    have hagree := hσ.2.trans hσ'.1.symm
    refine ⟨fun v => if Term.Absent v t' then σ v else σ' v, ?_⟩
    have ht : t.subst (fun v => if Term.Absent v t' then σ v else σ' v) = t.subst σ :=
      Term.subst_congr_of_absent fun v hv => by
        show (if Term.Absent v t' then σ v else σ' v) = σ v
        by_cases h' : Term.Absent v t'
        · rw [ite_eq_left h']
        · rw [ite_eq_right h']
          exact (agree_of_subst X hagree v (hX v hv h')).symm
    have ht' : t'.subst (fun v => if Term.Absent v t' then σ v else σ' v) = t'.subst σ' :=
      Term.subst_congr_of_absent fun v hv => by
        show (if Term.Absent v t' then σ v else σ' v) = σ' v
        rw [ite_eq_right hv]
    rw [Term.subst_pair, ht, ht', hσ.1, hσ'.2]

/-! ## Words of a flow, and their parts -/

/-- The word `g, c_1, g, …, c_(n-1), g` of the flow `g = [t, t']`, with the path `c_i`, or
nothing, between consecutive copies of `g`. -/
def flowWord (t t' : Term Symbol) : List (Option (Path Symbol)) → Path Symbol
  | [] => .one t t'
  | c :: cs => .cons t t' (withFront c (flowWord t t' cs))

/-- The part `[X, t'], c, [t, X]` of a word: what one copy of `g` passes to the next across `c`,
read on the variables of `X`. -/
def sharedPart (t t' X : Term Symbol) (c : Option (Path Symbol)) : Path Symbol :=
  .cons X t' (withFront c (.one t X))

/-- The parts `π' c_1 π, …, π' c_(n-1) π` of a word, one after the other. -/
def sharedWord (t t' X : Term Symbol) :
    Option (Path Symbol) → List (Option (Path Symbol)) → Path Symbol
  | c, [] => sharedPart t t' X c
  | c, d :: ds => appendPath (sharedPart t t' X c) (sharedWord t t' X d ds)

theorem first_sharedWord (t t' X : Term Symbol) (c : Option (Path Symbol)) :
    ∀ cs, (sharedWord t t' X c cs).first = X
  | [] => rfl
  | _ :: _ => first_appendPath _ _

theorem last_sharedPart (t t' X : Term Symbol) (c : Option (Path Symbol)) :
    (sharedPart t t' X c).last = X := by
  cases c with
  | none => rfl
  | some q => exact last_appendPath q (.one t X)

theorem last_sharedWord (t t' X : Term Symbol) :
    ∀ (c : Option (Path Symbol)) (cs : List (Option (Path Symbol))),
      (sharedWord t t' X c cs).last = X
  | c, [] => last_sharedPart t t' X c
  | _, d :: ds => (last_appendPath _ _).trans (last_sharedWord t t' X d ds)

/-- **A word realizes the pairs of its parts.** When every common variable of `t` and `t'` is a
variable of `X`, the word `g c_1 g ⋯ c_(n-1) g` realizes the pairs of
`π (π' c_1 π) ⋯ (π' c_(n-1) π) π'`, with `π = [t, X]` and `π' = [X, t']`. -/
theorem realizes_flowWord {t t' X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v t' → ¬ Term.Absent v X)
    (cs : List (Option (Path Symbol))) :
    ∀ (c : Option (Path Symbol)) (x y : Term Symbol),
      (flowWord t t' (c :: cs)).realizes x y ↔ ∃ u v, Instance (.pair x u) (.pair t X) ∧
        (sharedWord t t' X c cs).realizes u v ∧ Instance (.pair v y) (.pair X t') := by
  induction cs with
  | nil =>
    intro c x y
    simp only [flowWord, sharedWord, sharedPart, realizes_cons_iff, realizes_withFront,
      realizes_one_iff, split_at_shared hX]
    constructor
    · rintro ⟨z, ⟨u, hu, huz⟩, w, hzw, v, hwv, hvy⟩
      exact ⟨u, v, hu, ⟨z, huz, w, hzw, hwv⟩, hvy⟩
    · rintro ⟨u, v, hu, ⟨z, huz, w, hzw, hwv⟩, hvy⟩
      exact ⟨z, ⟨u, hu, huz⟩, w, hzw, v, hwv, hvy⟩
  | cons d ds ih =>
    intro c x y
    show (Path.cons t t' (withFront c (flowWord t t' (d :: ds)))).realizes x y ↔ _
    simp only [sharedWord, sharedPart, realizes_cons_iff, realizes_withFront, realizes_one_iff,
      realizes_appendPath, ih, split_at_shared hX]
    constructor
    · rintro ⟨z, ⟨u, hu, huz⟩, w, hzw, u', v, hwu', huv, hvy⟩
      exact ⟨u, v, hu, ⟨u', ⟨z, huz, w, hzw, hwu'⟩, huv⟩, hvy⟩
    · rintro ⟨u, v, hu, ⟨u', ⟨z, huz, w, hzw, hwu'⟩, huv⟩, hvy⟩
      exact ⟨z, ⟨u, hu, huz⟩, w, hzw, u', v, hwu', huv, hvy⟩

/-- The pairs of the parts of a word are the values on `X` of the pairs of the word, when the
variables of `X` are the common variables of `t` and `t'`. -/
theorem realizes_sharedWord_iff {t t' X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v t' → ¬ Term.Absent v X)
    (hsub : ∀ v, ¬ Term.Absent v X → ¬ Term.Absent v t ∧ ¬ Term.Absent v t')
    (c : Option (Path Symbol)) (cs : List (Option (Path Symbol))) (u v : Term Symbol) :
    (sharedWord t t' X c cs).realizes u v ↔ ∃ σ σ', u = X.subst σ ∧ v = X.subst σ' ∧
      (flowWord t t' (c :: cs)).realizes (t.subst σ) (t'.subst σ') := by
  constructor
  · intro h
    obtain ⟨β, hβ⟩ := instance_first h
    obtain ⟨β', hβ'⟩ := instance_last h
    rw [first_sharedWord] at hβ
    rw [last_sharedWord] at hβ'
    exact ⟨β, β', hβ.symm, hβ'.symm, (realizes_flowWord hX cs c _ _).mpr
      ⟨u, v, ⟨β, by rw [Term.subst_pair, hβ]⟩, h, ⟨β', by rw [Term.subst_pair, hβ']⟩⟩⟩
  · rintro ⟨σ, σ', rfl, rfl, h⟩
    obtain ⟨u, v, ⟨ρ, hρ⟩, huv, ⟨ρ', hρ'⟩⟩ := (realizes_flowWord hX cs c _ _).mp h
    simp only [Term.subst_pair, Term.pair.injEq] at hρ hρ'
    have hu : X.subst σ = u := by
      rw [← hρ.2]
      exact Term.subst_congr_of_absent fun z hz => (agree_of_subst t hρ.1 z (hsub z hz).1).symm
    have hv : X.subst σ' = v := by
      rw [← hρ'.1]
      exact Term.subst_congr_of_absent fun z hz => (agree_of_subst t' hρ'.2 z (hsub z hz).2).symm
    rw [hu, hv]
    exact huv

/-! ## The lemma for any paths between the copies of `g` -/

/-- **The word has a flow exactly when its parts, taken together, have one.** -/
theorem exists_flowOf_flowWord_iff {t t' X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v t' → ¬ Term.Absent v X)
    (c : Option (Path Symbol)) (cs : List (Option (Path Symbol))) :
    (∃ f f', FlowOf (flowWord t t' (c :: cs)) f f') ↔
      ∃ a a', FlowOf (sharedWord t t' X c cs) a a' := by
  constructor
  · rintro ⟨f, f', h⟩
    obtain ⟨u, v, -, huv, -⟩ := (realizes_flowWord hX cs c f f').mp (realizes_of_flowOf h)
    exact exists_flowOf_of_realizes huv
  · rintro ⟨a, a', h⟩
    have huv := realizes_of_flowOf h
    obtain ⟨β, hβ⟩ := instance_first huv
    obtain ⟨β', hβ'⟩ := instance_last huv
    rw [first_sharedWord] at hβ
    rw [last_sharedWord] at hβ'
    exact exists_flowOf_of_realizes ((realizes_flowWord hX cs c (t.subst β) (t'.subst β')).mpr
      ⟨a, a', ⟨β, by rw [Term.subst_pair, hβ]⟩, huv, ⟨β', by rw [Term.subst_pair, hβ']⟩⟩)

/-- A flow of the parts of a word is `[X[β], X[β']]` for some values `β` and `β'`. -/
theorem exists_values_of_flowOf {t t' X : Term Symbol} {c : Option (Path Symbol)}
    {cs : List (Option (Path Symbol))} {a a' : Term Symbol}
    (h : FlowOf (sharedWord t t' X c cs) a a') :
    ∃ β β' : Nat → Term Symbol, a = X.subst β ∧ a' = X.subst β' := by
  have huv := realizes_of_flowOf h
  obtain ⟨β, hβ⟩ := instance_first huv
  obtain ⟨β', hβ'⟩ := instance_last huv
  rw [first_sharedWord] at hβ
  rw [last_sharedWord] at hβ'
  exact ⟨β, β', hβ.symm, hβ'.symm⟩

open Classical in
/-- The substitution `[ā/x̄]` of the lemma, with `ā = X[β]`: the value `β z`, renamed for the
place 0, for a variable `z` of `X`, and the fresh variable `Nat.pair j z` for every other
variable `z`. -/
noncomputable def fill (X : Term Symbol) (j : Nat) (β : Nat → Term Symbol) (z : Nat) :
    Term Symbol :=
  if Term.Absent z X then .var (Nat.pair j z) else renameAt 0 (β z)

/-- The substitution that reads the place 0 by `γ`, the place 1 by `σ` and the others by `σ'`. -/
def byPlace (γ σ σ' : Nat → Term Symbol) (w : Nat) : Term Symbol :=
  if (Nat.unpair w).1 = 0 then γ (Nat.unpair w).2
  else if (Nat.unpair w).1 = 1 then σ (Nat.unpair w).2 else σ' (Nat.unpair w).2

theorem byPlace_zero (γ σ σ' : Nat → Term Symbol) (z : Nat) :
    byPlace γ σ σ' (Nat.pair 0 z) = γ z := by
  simp [byPlace, Nat.unpair_pair]

theorem byPlace_one (γ σ σ' : Nat → Term Symbol) (z : Nat) :
    byPlace γ σ σ' (Nat.pair 1 z) = σ z := by
  simp [byPlace, Nat.unpair_pair]

theorem byPlace_two (γ σ σ' : Nat → Term Symbol) (z : Nat) :
    byPlace γ σ σ' (Nat.pair 2 z) = σ' z := by
  simp [byPlace, Nat.unpair_pair]

/-- **The flow with the values on `X` filled in.** The instances of `[t[fill β], t'[fill β']]`
are the pairs `(x, y)` with `(x, u)` an instance of `[t, X]`, `(u, v)` one of `[X[β], X[β']]`
and `(v, y)` one of `[X, t']`. -/
theorem instance_fill (t t' X : Term Symbol) (β β' : Nat → Term Symbol) (x y : Term Symbol) :
    Instance (.pair x y) (.pair (t.subst (fill X 1 β)) (t'.subst (fill X 2 β'))) ↔
      ∃ u v, Instance (.pair x u) (.pair t X) ∧
        Instance (.pair u v) (.pair (X.subst β) (X.subst β')) ∧
          Instance (.pair v y) (.pair X t') := by
  constructor
  · rintro ⟨τ, hτ⟩
    simp only [Term.subst_pair, Term.pair.injEq, Term.subst_comp] at hτ
    have hval : ∀ (j : Nat) (γ : Nat → Term Symbol),
        X.subst (fun z => (fill X j γ z).subst τ) =
          (X.subst γ).subst fun w => τ (Nat.pair 0 w) := by
      intro j γ
      rw [Term.subst_comp]
      exact Term.subst_congr_of_absent fun z hz => by
        show (fill X j γ z).subst τ = (γ z).subst fun w => τ (Nat.pair 0 w)
        rw [fill, ite_eq_right hz, subst_renameAt]
    refine ⟨X.subst fun z => (fill X 1 β z).subst τ, X.subst fun z => (fill X 2 β' z).subst τ,
      ⟨fun z => (fill X 1 β z).subst τ, ?_⟩, ⟨fun w => τ (Nat.pair 0 w), ?_⟩,
      ⟨fun z => (fill X 2 β' z).subst τ, ?_⟩⟩
    · rw [Term.subst_pair, hτ.1]
    · rw [Term.subst_pair, hval 1 β, hval 2 β']
    · rw [Term.subst_pair, hτ.2]
  · rintro ⟨u, v, ⟨σ, hσ⟩, ⟨γ, hγ⟩, ⟨σ', hσ'⟩⟩
    simp only [Term.subst_pair, Term.pair.injEq] at hσ hγ hσ'
    have hval : ∀ (j : Nat) (δ ρ : Nat → Term Symbol),
        (∀ z, byPlace γ σ σ' (Nat.pair j z) = ρ z) → X.subst ρ = (X.subst δ).subst γ →
          ∀ s : Term Symbol, s.subst (fun z => (fill X j δ z).subst (byPlace γ σ σ')) =
            s.subst ρ := by
      intro j δ ρ hj hXρ s
      rw [Term.subst_comp] at hXρ
      apply Term.subst_congr_of_absent
      intro z _
      show (fill X j δ z).subst (byPlace γ σ σ') = ρ z
      by_cases hz : Term.Absent z X
      · rw [fill, ite_eq_left hz, Term.subst_var, hj]
      · rw [fill, ite_eq_right hz, subst_renameAt]
        simp only [byPlace_zero]
        exact (agree_of_subst X hXρ z hz).symm
    refine ⟨byPlace γ σ σ', ?_⟩
    rw [Term.subst_pair, Term.subst_comp, Term.subst_comp,
      hval 1 β σ (byPlace_one γ σ σ') (hσ.2.trans hγ.1.symm) t,
      hval 2 β' σ' (byPlace_two γ σ σ') (hσ'.1.trans hγ.2.symm) t', hσ.1, hσ'.2]

/-- **The flow of a word, from the flow of its parts.** If `[X[β], X[β']]` is a flow of the parts
`π' c_1 π ⋯ π' c_(n-1) π`, the word `g c_1 g ⋯ c_(n-1) g` has the flow
`[t[fill β], t'[fill β']]`: the values `β` and `β'` on the variables of `X`, and fresh variables
for the other variables of `t` and `t'`. -/
theorem flowOf_flowWord {t t' X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v t' → ¬ Term.Absent v X)
    (c : Option (Path Symbol)) (cs : List (Option (Path Symbol))) {β β' : Nat → Term Symbol}
    (hA : FlowOf (sharedWord t t' X c cs) (X.subst β) (X.subst β')) :
    FlowOf (flowWord t t' (c :: cs)) (t.subst (fill X 1 β)) (t'.subst (fill X 2 β')) := by
  intro x y
  have hA' : ∀ u v, Instance (.pair u v) (.pair (X.subst β) (X.subst β')) ↔
      (sharedWord t t' X c cs).realizes u v := hA
  rw [instance_fill, realizes_flowWord hX cs c]
  simp only [hA']

/-- **Different flows of the parts give different flows of the word**, when the variables of `X`
are the common variables of `t` and `t'`: renamed flows of two words come from renamed flows of
their parts. -/
theorem variant_of_flowWord {t t' X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v t' → ¬ Term.Absent v X)
    (hsub : ∀ v, ¬ Term.Absent v X → ¬ Term.Absent v t ∧ ¬ Term.Absent v t')
    {c₁ c₂ : Option (Path Symbol)} {cs₁ cs₂ : List (Option (Path Symbol))}
    {a₁ a₁' a₂ a₂' f₁ f₁' f₂ f₂' : Term Symbol}
    (hA₁ : FlowOf (sharedWord t t' X c₁ cs₁) a₁ a₁')
    (hA₂ : FlowOf (sharedWord t t' X c₂ cs₂) a₂ a₂')
    (hF₁ : FlowOf (flowWord t t' (c₁ :: cs₁)) f₁ f₁')
    (hF₂ : FlowOf (flowWord t t' (c₂ :: cs₂)) f₂ f₂')
    (h : Variant (.pair f₁ f₁') (.pair f₂ f₂')) : Variant (.pair a₁ a₁') (.pair a₂ a₂') := by
  have hF₁' : ∀ x y, Instance (.pair x y) (.pair f₁ f₁') ↔
      (flowWord t t' (c₁ :: cs₁)).realizes x y := hF₁
  have hF₂' : ∀ x y, Instance (.pair x y) (.pair f₂ f₂') ↔
      (flowWord t t' (c₂ :: cs₂)).realizes x y := hF₂
  refine variant_of_instances fun u v => ?_
  rw [hA₁ u v, hA₂ u v, realizes_sharedWord_iff hX hsub, realizes_sharedWord_iff hX hsub]
  simp only [← hF₁', ← hF₂', instance_iff_of_variant h]

/-! ## Products in stages: the flows of the parts -/

/-- The path of the flows `K, L_1, …, L_r`. -/
def pathOf : Term Symbol × Term Symbol → List (Term Symbol × Term Symbol) → Path Symbol
  | K, [] => .one K.1 K.2
  | K, L :: Ls => .cons K.1 K.2 (pathOf L Ls)

/-- **Products in stages, for the parts of a word.** If `K` is a flow of the part `π' c π` and
each `K_i` one of the part `π' c_i π`, the parts realize the pairs of the path `K, K_1, …`. -/
theorem realizes_stages {t t' X : Term Symbol} {cs : List (Option (Path Symbol))}
    {Ks : List (Term Symbol × Term Symbol)}
    (hKs : List.Forall₂ (fun c K => FlowOf (sharedPart t t' X c) K.1 K.2) cs Ks) :
    ∀ (c : Option (Path Symbol)) (K : Term Symbol × Term Symbol),
      FlowOf (sharedPart t t' X c) K.1 K.2 →
        ∀ u v, (sharedWord t t' X c cs).realizes u v ↔ (pathOf K Ks).realizes u v := by
  induction hKs with
  | nil =>
    intro c K hK u v
    exact (hK u v).symm.trans (realizes_one_iff _ _ _ _).symm
  | @cons d L ds Ls hL _ ih =>
    intro c K hK u v
    have hK' : ∀ x y, Instance (.pair x y) (.pair K.1 K.2) ↔
        (sharedPart t t' X c).realizes x y := hK
    show (appendPath (sharedPart t t' X c) (sharedWord t t' X d ds)).realizes u v ↔
      (Path.cons K.1 K.2 (pathOf L Ls)).realizes u v
    rw [realizes_appendPath, realizes_cons_iff]
    simp only [hK', ih d L hL]

/-- If the parts of a word realize a pair, each part has a flow. -/
theorem exists_stages {t t' X : Term Symbol} :
    ∀ (c : Option (Path Symbol)) (cs : List (Option (Path Symbol))) (u v : Term Symbol),
      (sharedWord t t' X c cs).realizes u v →
        ∃ (K : Term Symbol × Term Symbol) (Ks : List (Term Symbol × Term Symbol)),
          FlowOf (sharedPart t t' X c) K.1 K.2 ∧
            List.Forall₂ (fun c K => FlowOf (sharedPart t t' X c) K.1 K.2) cs Ks
  | c, [], _, _, h => by
    obtain ⟨a, b, hab⟩ := exists_flowOf_of_realizes (p := sharedPart t t' X c) h
    exact ⟨(a, b), [], hab, List.Forall₂.nil⟩
  | c, d :: ds, u, v, h => by
    obtain ⟨z, h₁, h₂⟩ :=
      (realizes_appendPath (sharedPart t t' X c) (sharedWord t t' X d ds) u v).mp h
    obtain ⟨a, b, hab⟩ := exists_flowOf_of_realizes h₁
    obtain ⟨L, Ls, hL, hLs⟩ := exists_stages d ds z v h₂
    exact ⟨(a, b), L :: Ls, hab, List.Forall₂.cons hL hLs⟩

/-- Given the flows of the parts, the flows of the parts taken together are those of the path of
their flows. -/
theorem flowOf_stages_iff {t t' X : Term Symbol} {c : Option (Path Symbol)}
    {cs : List (Option (Path Symbol))} {K : Term Symbol × Term Symbol}
    {Ks : List (Term Symbol × Term Symbol)} (hK : FlowOf (sharedPart t t' X c) K.1 K.2)
    (hKs : List.Forall₂ (fun c K => FlowOf (sharedPart t t' X c) K.1 K.2) cs Ks)
    (a a' : Term Symbol) :
    FlowOf (sharedWord t t' X c cs) a a' ↔ FlowOf (pathOf K Ks) a a' :=
  ⟨fun h x y => (h x y).trans (realizes_stages hKs c K hK x y),
    fun h x y => (h x y).trans (realizes_stages hKs c K hK x y).symm⟩

/-- **The parts have a flow exactly when each part has one and the path of their flows has
one.** -/
theorem exists_flowOf_sharedWord_iff {t t' X : Term Symbol} (c : Option (Path Symbol))
    (cs : List (Option (Path Symbol))) :
    (∃ a a', FlowOf (sharedWord t t' X c cs) a a') ↔
      ∃ K Ks, FlowOf (sharedPart t t' X c) K.1 K.2 ∧
        List.Forall₂ (fun c K => FlowOf (sharedPart t t' X c) K.1 K.2) cs Ks ∧
          ∃ a a', FlowOf (pathOf K Ks) a a' := by
  constructor
  · rintro ⟨a, a', h⟩
    obtain ⟨K, Ks, hK, hKs⟩ := exists_stages c cs a a' (realizes_of_flowOf h)
    exact ⟨K, Ks, hK, hKs, a, a', (flowOf_stages_iff hK hKs a a').mp h⟩
  · rintro ⟨K, Ks, hK, hKs, a, a', h⟩
    exact ⟨a, a', (flowOf_stages_iff hK hKs a a').mpr h⟩

/-! ## Tuples and the rotation -/

/-- The tuple `(s_1, …, s_k)`: the list notation, with the designated symbol `nil`. -/
def tuple (nil : Symbol) : List (Term Symbol) → Term Symbol
  | [] => .symbol nil
  | s :: l => .pair s (tuple nil l)

theorem subst_tuple (nil : Symbol) (ρ : Nat → Term Symbol) :
    ∀ l : List (Term Symbol), (tuple nil l).subst ρ = tuple nil (l.map (·.subst ρ))
  | [] => rfl
  | s :: l => by simp only [tuple, Term.subst_pair, subst_tuple nil ρ l, List.map_cons]

theorem tuple_injective (nil : Symbol) :
    ∀ {l l' : List (Term Symbol)}, tuple nil l = tuple nil l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tuple] at h
  | _ :: _, [], h => by simp [tuple] at h
  | _ :: _, _ :: _, h => by
    simp only [tuple, Term.pair.injEq] at h
    rw [h.1, tuple_injective nil h.2]

/-- The variables `y_0, …, y_(k-1)`. -/
def tupleVars (k : Nat) : List (Term Symbol) := (List.range k).map Term.var

theorem exists_tuple_values (l : List (Term Symbol)) :
    ∃ ρ : Nat → Term Symbol, (tupleVars l.length).map (·.subst ρ) = l := by
  refine ⟨fun i => l.getD i (.var 0), List.ext_getElem (by simp [tupleVars]) fun n _ h₂ => ?_⟩
  simp [tupleVars, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- The instances of the rotation `C_k = [(y_1, …, y_k), (y_2, …, y_k, y_1)]`: the pairs of a
`k`-tuple and the tuple with its slots moved by one. The rotation on tuples without `nil`, for
Theorem 7.20 "Two clauses suffice", is `rotationFlow` (`Width/SlotProducts.lean`). -/
theorem instance_rotation (nil : Symbol) (k : Nat) (x y : Term Symbol) :
    Instance (.pair x y) (.pair (tuple nil (tupleVars k)) (tuple nil ((tupleVars k).rotate 1))) ↔
      ∃ l : List (Term Symbol), l.length = k ∧ x = tuple nil l ∧ y = tuple nil (l.rotate 1) := by
  constructor
  · rintro ⟨ρ, h⟩
    simp only [Term.subst_pair, Term.pair.injEq, subst_tuple] at h
    refine ⟨(tupleVars k).map (·.subst ρ), by simp [tupleVars], h.1.symm, ?_⟩
    rw [← h.2, List.map_rotate]
  · rintro ⟨l, rfl, rfl, rfl⟩
    obtain ⟨ρ, hρ⟩ := exists_tuple_values l
    exact ⟨ρ, by simp only [Term.subst_pair, subst_tuple, List.map_rotate, hρ]⟩

/-- The path of `e + 1` rotations. -/
def rotationPath (nil : Symbol) (k : Nat) : Nat → Path Symbol
  | 0 => .one (tuple nil (tupleVars k)) (tuple nil ((tupleVars k).rotate 1))
  | e + 1 => .cons (tuple nil (tupleVars k)) (tuple nil ((tupleVars k).rotate 1))
      (rotationPath nil k e)

/-- The word `C_k^e`: `e` rotations, or nothing when `e = 0`. -/
def rotationPower (nil : Symbol) (k : Nat) : Nat → Option (Path Symbol)
  | 0 => none
  | e + 1 => some (rotationPath nil k e)

theorem realizes_rotationPath (nil : Symbol) (k : Nat) :
    ∀ (e : Nat) (x y : Term Symbol), (rotationPath nil k e).realizes x y ↔
      ∃ l : List (Term Symbol), l.length = k ∧ x = tuple nil l ∧ y = tuple nil (l.rotate (e + 1))
  | 0, x, y => by rw [rotationPath, realizes_one_iff, instance_rotation]
  | e + 1, x, y => by
    rw [rotationPath, realizes_cons_iff]
    simp only [instance_rotation, realizes_rotationPath nil k e]
    constructor
    · rintro ⟨_, ⟨l, hl, rfl, rfl⟩, l', -, hz, rfl⟩
      obtain rfl := tuple_injective nil hz
      exact ⟨l, hl, rfl, by rw [List.rotate_rotate, Nat.add_comm 1 (e + 1)]⟩
    · rintro ⟨l, hl, rfl, rfl⟩
      exact ⟨_, ⟨l, hl, rfl, rfl⟩, l.rotate 1, by rw [List.length_rotate, hl], rfl,
        by rw [List.rotate_rotate, Nat.add_comm 1 (e + 1)]⟩

/-- **The rotation moves the slots.** For the `k`-tuple `t' = (s'_1, …, s'_k)`, the flow
`[X, t']` followed by `C_k^e` realizes the pairs of `[X, t'_(e)]`. -/
theorem shared_rotation (nil : Symbol) (X : Term Symbol) (l' : List (Term Symbol)) :
    ∀ (e : Nat) (u w : Term Symbol),
      (∃ z, Instance (.pair u z) (.pair X (tuple nil l')) ∧
        optRealizes (rotationPower nil l'.length e) z w) ↔
          Instance (.pair u w) (.pair X (tuple nil (l'.rotate e)))
  | 0, u, w => by
    rw [List.rotate_zero]
    exact ⟨fun ⟨_, h, hzw⟩ => hzw ▸ h, fun h => ⟨w, h, rfl⟩⟩
  | e + 1, u, w => by
    simp only [rotationPower, optRealizes, realizes_rotationPath]
    constructor
    · rintro ⟨z, ⟨ρ, hρ⟩, l, -, rfl, rfl⟩
      simp only [Term.subst_pair, Term.pair.injEq, subst_tuple] at hρ
      obtain ⟨hu, hl⟩ := hρ
      obtain rfl := tuple_injective nil hl
      exact ⟨ρ, by rw [Term.subst_pair, subst_tuple, hu, List.map_rotate]⟩
    · rintro ⟨ρ, hρ⟩
      simp only [Term.subst_pair, Term.pair.injEq, subst_tuple] at hρ
      obtain ⟨hu, hw⟩ := hρ
      refine ⟨tuple nil (l'.map (·.subst ρ)), ⟨ρ, by rw [Term.subst_pair, subst_tuple, hu]⟩,
        l'.map (·.subst ρ), by simp, rfl, ?_⟩
      rw [← hw, List.map_rotate]

/-- The path `[X, s], [t, X]`; for `s = t'_(e)` its flow is the shared-value flow `K_e`. -/
def sharedValuePath (t X s : Term Symbol) : Path Symbol := .cons X s (.one t X)

/-- **The shared-value flow as the lemma defines it.** Renamed apart, the path `[X, s], [t, X]`
has the one equation `s ≐ t°`, with `t°` the renamed copy of `t`, so its principal product is
`[X[θ], X°[θ]]` for a principal unifier `θ` of that equation (`flowOf_product`). -/
theorem sharedValuePath_equations (t X s : Term Symbol) :
    (apartFrom 0 (sharedValuePath t X s)).equations = [(renameAt 0 s, renameAt 1 t)] :=
  rfl

/-- **The part across `C_k^e` is the path of `K_e`.** -/
theorem realizes_sharedPart_rotation (nil : Symbol) (t X : Term Symbol) (l' : List (Term Symbol))
    (e : Nat) (u v : Term Symbol) :
    (sharedPart t (tuple nil l') X (rotationPower nil l'.length e)).realizes u v ↔
      (sharedValuePath t X (tuple nil (l'.rotate e))).realizes u v := by
  simp only [sharedPart, sharedValuePath, realizes_cons_iff, realizes_withFront]
  constructor
  · rintro ⟨z, hz, w, hzw, hw⟩
    exact ⟨w, (shared_rotation nil X l' e u w).mp ⟨z, hz, hzw⟩, hw⟩
  · rintro ⟨w, huw, hw⟩
    obtain ⟨z, hz, hzw⟩ := (shared_rotation nil X l' e u w).mpr huw
    exact ⟨z, hz, w, hzw, hw⟩

/-! ## Lemma "Shared values"(1) -/

/-- `K` is the shared-value flow `K_e`: a flow of the path `[X, t'_(e)], [t, X]`, with `t'_(e)`
the `k`-tuple `t'` with its slots moved by `e` (`sharedValuePath_equations`). -/
def SharedValueFlow (nil : Symbol) (t X : Term Symbol) (l' : List (Term Symbol)) (e : Nat)
    (K : Term Symbol × Term Symbol) : Prop :=
  FlowOf (sharedValuePath t X (tuple nil (l'.rotate e))) K.1 K.2

theorem sharedValueFlow_iff (nil : Symbol) (t X : Term Symbol) (l' : List (Term Symbol))
    (e : Nat) (K : Term Symbol × Term Symbol) :
    SharedValueFlow nil t X l' e K ↔
      FlowOf (sharedPart t (tuple nil l') X (rotationPower nil l'.length e)) K.1 K.2 :=
  ⟨fun h x y => (h x y).trans (realizes_sharedPart_rotation nil t X l' e x y).symm,
    fun h x y => (h x y).trans (realizes_sharedPart_rotation nil t X l' e x y)⟩

/-- The word `g C_k^(e_1) g ⋯ C_k^(e_(n-1)) g` of `Q = g + C_k`, for `g = [t, t']` with the
`k`-tuple `t' = (s'_1, …, s'_k)` given by the list `l'` of length `k`. -/
def rotationWord (nil : Symbol) (t : Term Symbol) (l' : List (Term Symbol)) (es : List Nat) :
    Path Symbol :=
  flowWord t (tuple nil l') (es.map (rotationPower nil l'.length))

/-- The flows of the parts of a word of `Q`, from the shared-value flows and their product. -/
theorem flowOf_parts_of_shared (nil : Symbol) {t X : Term Symbol} {l' : List (Term Symbol)}
    {e : Nat} {es : List Nat} {K : Term Symbol × Term Symbol}
    {Ks : List (Term Symbol × Term Symbol)}
    (hK : List.Forall₂ (SharedValueFlow nil t X l') (e :: es) (K :: Ks)) (a a' : Term Symbol) :
    FlowOf (pathOf K Ks) a a' ↔ FlowOf (sharedWord t (tuple nil l') X
      (rotationPower nil l'.length e) (es.map (rotationPower nil l'.length))) a a' := by
  cases hK with
  | cons hK hKs =>
    have hKs' : List.Forall₂ (fun c K => FlowOf (sharedPart t (tuple nil l') X c) K.1 K.2)
        (es.map (rotationPower nil l'.length)) Ks :=
      List.forall₂_map_left_iff.mpr
        (hKs.imp fun e K h => (sharedValueFlow_iff nil t X l' e K).mp h)
    exact (flowOf_stages_iff ((sharedValueFlow_iff nil t X l' e K).mp hK) hKs' a a').symm

/-- **Lemma "Shared values"(1), definedness** (RES-141, being placed in Paper IV (Resources)
Section 7.9). For `n ≥ 2`, the flow of the word `g C_k^(e_1) g ⋯ C_k^(e_(n-1)) g` of `g + C_k` is
defined exactly when the shared-value flows `K_(e_1), …, K_(e_(n-1))` and their principal product
`A` are. Here `X` holds every common variable of `t` and `t'`; the bound `e_i < k` is not used. -/
theorem shared_values_defined (nil : Symbol) {t X : Term Symbol} {l' : List (Term Symbol)}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    (e : Nat) (es : List Nat) :
    (∃ f f', FlowOf (rotationWord nil t l' (e :: es)) f f') ↔
      ∃ K Ks, List.Forall₂ (SharedValueFlow nil t X l') (e :: es) (K :: Ks) ∧
        ∃ a a', FlowOf (pathOf K Ks) a a' := by
  rw [rotationWord, List.map_cons, exists_flowOf_flowWord_iff hX, exists_flowOf_sharedWord_iff]
  constructor
  · rintro ⟨K, Ks, hK, hKs, hA⟩
    exact ⟨K, Ks, List.Forall₂.cons ((sharedValueFlow_iff nil t X l' e K).mpr hK)
      ((List.forall₂_map_left_iff.mp hKs).imp fun e K h =>
        (sharedValueFlow_iff nil t X l' e K).mpr h), hA⟩
  · rintro ⟨K, Ks, hKs, hA⟩
    cases hKs with
    | cons hK hKs =>
      exact ⟨K, Ks, (sharedValueFlow_iff nil t X l' e K).mp hK,
        List.forall₂_map_left_iff.mpr
          (hKs.imp fun e K h => (sharedValueFlow_iff nil t X l' e K).mp h), hA⟩

/-- **Lemma "Shared values"(1), the flow** (RES-141, being placed in Paper IV (Resources)
Section 7.9). If `A = [ā, ā']` is the principal product of the shared-value flows, then
`ā = X[β]` and `ā' = X[β']`, and the flow of the word is `[t[ā/x̄], t'[ā'/x̄]]` with fresh
variables in place of the other variables of `t` and `t'` (`fill`). -/
theorem shared_values_flow (nil : Symbol) {t X : Term Symbol} {l' : List (Term Symbol)}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    {e : Nat} {es : List Nat} {K : Term Symbol × Term Symbol}
    {Ks : List (Term Symbol × Term Symbol)}
    (hK : List.Forall₂ (SharedValueFlow nil t X l') (e :: es) (K :: Ks))
    {a a' : Term Symbol} (hA : FlowOf (pathOf K Ks) a a') :
    ∃ β β' : Nat → Term Symbol, a = X.subst β ∧ a' = X.subst β' ∧
      FlowOf (rotationWord nil t l' (e :: es)) (t.subst (fill X 1 β))
        ((tuple nil l').subst (fill X 2 β')) := by
  have hA' := (flowOf_parts_of_shared nil hK a a').mp hA
  obtain ⟨β, β', rfl, rfl⟩ := exists_values_of_flowOf hA'
  exact ⟨β, β', rfl, rfl, flowOf_flowWord hX _ _ hA'⟩

/-- **Lemma "Shared values"(1), different products give different flows** (RES-141, being
placed in Paper IV (Resources) Section 7.9). When the variables of `X` are the common variables
of `t` and `t'`, two words of `g + C_k` with renamed flows have renamed products `A` of their
shared-value flows. -/
theorem shared_values_injective (nil : Symbol) {t X : Term Symbol} {l' : List (Term Symbol)}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    (hsub : ∀ v, ¬ Term.Absent v X → ¬ Term.Absent v t ∧ ¬ Term.Absent v (tuple nil l'))
    {e₁ e₂ : Nat} {es₁ es₂ : List Nat} {K₁ K₂ : Term Symbol × Term Symbol}
    {Ks₁ Ks₂ : List (Term Symbol × Term Symbol)}
    (hK₁ : List.Forall₂ (SharedValueFlow nil t X l') (e₁ :: es₁) (K₁ :: Ks₁))
    (hK₂ : List.Forall₂ (SharedValueFlow nil t X l') (e₂ :: es₂) (K₂ :: Ks₂))
    {a₁ a₁' a₂ a₂' f₁ f₁' f₂ f₂' : Term Symbol}
    (hA₁ : FlowOf (pathOf K₁ Ks₁) a₁ a₁') (hA₂ : FlowOf (pathOf K₂ Ks₂) a₂ a₂')
    (hF₁ : FlowOf (rotationWord nil t l' (e₁ :: es₁)) f₁ f₁')
    (hF₂ : FlowOf (rotationWord nil t l' (e₂ :: es₂)) f₂ f₂')
    (h : Variant (.pair f₁ f₁') (.pair f₂ f₂')) : Variant (.pair a₁ a₁') (.pair a₂ a₂') :=
  variant_of_flowWord hX hsub ((flowOf_parts_of_shared nil hK₁ a₁ a₁').mp hA₁)
    ((flowOf_parts_of_shared nil hK₂ a₂ a₂').mp hA₂) hF₁ hF₂ h

end GradedFlows
end Contraction
