import TranscendentalSyntax.Width.Chains.Closure
import TranscendentalSyntax.Width.Chains.PathClosure

/-!
# Graded flows and their products

Proposition "Graded clauses", being placed in Paper IV (Resources) Section 7 with row 14
("graded") of Table 5 of Theorem 7.12 (RES-082), at main 1bc4e5e9, calls a flow *graded* when
all the places of each of its variables in its two arguments have one depth. This module
proves:

* the definition (`PlaceAt`, `Graded`), and its reading as one depth map shared by the two
  arguments (`graded_iff_depthOK`);
* the core's `balancedRule H`, the hypothesis of `ResourcePath.Path.principal_height`, is exactly
  "graded, of height at most `H`" (`balancedRule_iff`): it asks for no linearity, so it is not the
  balance of Definition 2.3 (RES-004);
* the balanced flows of Definition 2.3 (RES-004) are graded (`graded_of_profile`,
  `graded_of_cappedRule`), as the placed text says of row 14;
* Proposition "Graded clauses"(2), first half: the principal product (Definition 2.4, RES-005) of
  two graded flows, when it is defined, is graded, of height at most the larger of their heights
  (`graded_product`). It holds for the principal product of any number of graded flows at once,
  for every principal unifier, with the largest of their heights (`principal_graded`,
  `principal_graded_maxHeight`); in the core's terms, products keep `balancedRule H`
  (`principal_balancedRule`).

The proof is the truncation argument of the core's `principal_height`, with one change. Instead
of grounding the principal product to one symbol, substitute for each of its variables the full
binary tree of height `H` (`fullTree`), cut the result at the depth `H` (`truncate`, which puts a
variable where a pair sits at the depth `H`), and factor the cut through the principal product
(`principal_map_subst`). At a place of a variable `x` at the depth `i`, the cut copy of the tree
is the full tree of height `H - i`; the factor sends `x` to that tree, so every place of `x` lies
at the depth `H - height(θ x)` (`depthOK_of_truncate`). So gradedness needs neither the cells of
a matching nor Lemma 7.1 (RES-071), whose proof the placed text uses. Cutting to a variable
rather than to a symbol also removes the symbol that `principal_height` takes: the theorems here
hold over any type of symbols.

Not formalised here: part (1) of the proposition (matchings, nodes, cells and rounds are not in
Lean) and row 14 of Table 5, which needs Lemma 7.1 (RES-071). The finiteness of part (2) is in
`Width/GradedFiniteness.lean`.

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`allRules`, `realizes_of_solves`, `map_realization`, `solves_of_realizes` and `endpoint_factor`;
`ResourcePath.depthOK`, `balancedRule`, `height_le_subst`; `ProtectedFork.height`;
`ResourceOverlay.Linear`, `Disjoint`; `ResourceClosure.measure`, `Profile`, `cappedRule`;
`FiniteUnification.Principal`, `Solves`, `compose`; `Term.subst`, `Term.subst_comp`,
`Term.Absent`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure ResourceOverlay ProtectedFork
  FiniteUnification

universe u
variable {Symbol : Type u}

/-! ## Places, depths and graded flows -/

/-- The variable `x` has a place at the depth `i` in the term `t`, when `t` itself sits at the
depth `d`. -/
def PlaceAt (x i : Nat) : Nat → Term Symbol → Prop
  | d, .var y => y = x ∧ d = i
  | _, .symbol _ => False
  | d, .pair a b => PlaceAt x i (d + 1) a ∨ PlaceAt x i (d + 1) b

/-- A flow `[a, b]` is *graded* when all the places of each of its variables in its two
arguments have one depth (Proposition "Graded clauses", being placed in Paper IV Section 7). -/
def Graded (a b : Term Symbol) : Prop :=
  ∀ x i j, (PlaceAt x i 0 a ∨ PlaceAt x i 0 b) → (PlaceAt x j 0 a ∨ PlaceAt x j 0 b) → i = j

/-- The height of a flow `[a, b]`, the larger height of its two arguments (Definition 2.3,
RES-004). -/
def flowHeight (a b : Term Symbol) : Nat := max (height a) (height b)

theorem Graded.symm {a b : Term Symbol} (h : Graded a b) : Graded b a :=
  fun x i j hi hj => h x i j hi.symm hj.symm

/-- A place of `x` is an occurrence of `x`. -/
theorem not_absent_of_placeAt {x i : Nat} :
    ∀ {d : Nat} {t : Term Symbol}, PlaceAt x i d t → ¬ Term.Absent x t
  | _, .var _, ⟨hy, _⟩, ha => ha hy
  | _, .symbol _, h, _ => h
  | _, .pair _ _, .inl h, ha => not_absent_of_placeAt h ha.1
  | _, .pair _ _, .inr h, ha => not_absent_of_placeAt h ha.2

/-- The core's `depthOK δ d t` says that every place of every variable `x` of `t` lies at the
depth `δ x`. -/
theorem depthOK_iff (δ : Nat → Nat) :
    ∀ (d : Nat) (t : Term Symbol), depthOK δ d t ↔ ∀ x i, PlaceAt x i d t → δ x = i
  | d, .var y => by
    constructor
    · rintro h x i ⟨rfl, rfl⟩
      exact h
    · intro h
      exact h y d ⟨rfl, rfl⟩
  | _, .symbol _ => by simp [depthOK, PlaceAt]
  | d, .pair a b => by
    change (depthOK δ (d + 1) a ∧ depthOK δ (d + 1) b) ↔
      ∀ x i, PlaceAt x i (d + 1) a ∨ PlaceAt x i (d + 1) b → δ x = i
    rw [depthOK_iff δ (d + 1) a, depthOK_iff δ (d + 1) b]
    constructor
    · rintro ⟨ha, hb⟩ x i (h | h)
      · exact ha x i h
      · exact hb x i h
    · intro h
      exact ⟨fun x i hx => h x i (Or.inl hx), fun x i hx => h x i (Or.inr hx)⟩

/-- A flow is graded exactly when one depth map serves both of its arguments. -/
theorem graded_iff_depthOK (a b : Term Symbol) :
    Graded a b ↔ ∃ δ : Nat → Nat, depthOK δ 0 a ∧ depthOK δ 0 b := by
  constructor
  · intro h
    classical
    let δ : Nat → Nat := fun x =>
      if hx : ∃ i, PlaceAt x i 0 a ∨ PlaceAt x i 0 b then hx.choose else 0
    have key : ∀ x i, (PlaceAt x i 0 a ∨ PlaceAt x i 0 b) → δ x = i := by
      intro x i hi
      have hx : ∃ i, PlaceAt x i 0 a ∨ PlaceAt x i 0 b := ⟨i, hi⟩
      simp only [δ, dite_eq_left hx]
      exact h x _ _ hx.choose_spec hi
    exact ⟨δ, (depthOK_iff δ 0 a).mpr fun x i hi => key x i (Or.inl hi),
      (depthOK_iff δ 0 b).mpr fun x i hi => key x i (Or.inr hi)⟩
  · rintro ⟨δ, ha, hb⟩ x i j hi hj
    have hδ : ∀ k, (PlaceAt x k 0 a ∨ PlaceAt x k 0 b) → δ x = k := fun k hk =>
      hk.elim ((depthOK_iff δ 0 a).mp ha x k) ((depthOK_iff δ 0 b).mp hb x k)
    exact (hδ i hi).symm.trans (hδ j hj)

/-- **The core's `balancedRule H` is "graded, of height at most `H`"**: the hypothesis of
`ResourcePath.Path.principal_height` is the notion of Proposition "Graded clauses", being placed
in Paper IV (Resources) Section 7, with a cap on the height (Definition 2.3, RES-004, at main
1bc4e5e9). It is not the balance of Definition 2.3, which also asks for linear arguments with
the same variables. -/
theorem balancedRule_iff (H : Nat) (a b : Term Symbol) :
    balancedRule H a b ↔ Graded a b ∧ flowHeight a b ≤ H := by
  rw [graded_iff_depthOK]
  unfold balancedRule flowHeight
  constructor
  · rintro ⟨ha, hb, hδ⟩
    exact ⟨hδ, by omega⟩
  · rintro ⟨hδ, hh⟩
    exact ⟨by omega, by omega, hδ⟩

/-! ## Balanced flows are graded -/

/-- The places of `x` at the depth `i` are counted by an additive measure. -/
theorem placeAt_iff_measure (x i : Nat) :
    ∀ (d : Nat) (t : Term Symbol),
      PlaceAt x i d t ↔ 0 < measure (fun y e => if y = x ∧ e = i then 1 else 0) d t
  | d, .var y => by
    change (y = x ∧ d = i) ↔ 0 < (if y = x ∧ d = i then 1 else 0)
    split <;> simp_all
  | _, .symbol _ => by simp [PlaceAt, ResourceClosure.measure]
  | d, .pair a b => by
    change (PlaceAt x i (d + 1) a ∨ PlaceAt x i (d + 1) b) ↔
      0 < measure (fun y e => if y = x ∧ e = i then 1 else 0) (d + 1) a +
        measure (fun y e => if y = x ∧ e = i then 1 else 0) (d + 1) b
    rw [placeAt_iff_measure x i (d + 1) a, placeAt_iff_measure x i (d + 1) b]
    omega

/-- Two arguments with the same profile (the core's `Profile`: the same variables at the same
depths, with multiplicity) have the same places. -/
theorem Profile.placeAt_iff {a b : Term Symbol} (h : Profile a b) (x i : Nat) :
    PlaceAt x i 0 a ↔ PlaceAt x i 0 b := by
  rw [placeAt_iff_measure, placeAt_iff_measure, h]

/-- In a linear term a variable has at most one place. -/
theorem Linear.placeAt_unique {x i j : Nat} :
    ∀ {d : Nat} {t : Term Symbol}, Linear t → PlaceAt x i d t → PlaceAt x j d t → i = j
  | _, .var _, _, ⟨_, hi⟩, ⟨_, hj⟩ => hi.symm.trans hj
  | _, .symbol _, _, h, _ => h.elim
  | _, .pair _ _, ⟨ha, hb, hd⟩, hi, hj => by
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Linear.placeAt_unique ha hi hj
    · exact absurd (hd x (not_absent_of_placeAt hi)) (not_absent_of_placeAt hj)
    · exact absurd (hd x (not_absent_of_placeAt hj)) (not_absent_of_placeAt hi)
    · exact Linear.placeAt_unique hb hi hj

/-- **Balanced flows are graded** (Definition 2.3, RES-004, at main 1bc4e5e9, against
Proposition "Graded clauses", being placed in Paper IV Section 7): a flow with a linear argument
and the profile of the other one is graded. -/
theorem graded_of_profile {a b : Term Symbol} (ha : Linear a) (hp : Profile a b) :
    Graded a b := by
  intro x i j hi hj
  have hi' : PlaceAt x i 0 a := hi.elim id (Profile.placeAt_iff hp x i).mpr
  have hj' : PlaceAt x j 0 a := hj.elim id (Profile.placeAt_iff hp x j).mpr
  exact Linear.placeAt_unique ha hi' hj'

/-- The core's balanced flows of rank at most `k` (`cappedRule k`) are graded. -/
theorem graded_of_cappedRule {k : Nat} {a b : Term Symbol} (h : cappedRule k a b) :
    Graded a b :=
  graded_of_profile h.1 h.2.2.1

/-! ## Truncation with a tall witness -/

/-- Cut a term at the depth `n`: each pair at the depth `n` becomes the variable `v`. This is the
core's `clip`, with a variable in place of its symbol. -/
def truncate (v : Nat) : Nat → Term Symbol → Term Symbol
  | _, .var x => .var x
  | _, .symbol s => .symbol s
  | 0, .pair _ _ => .var v
  | n + 1, .pair a b => .pair (truncate v n a) (truncate v n b)

theorem height_truncate (v : Nat) : ∀ (n : Nat) (t : Term Symbol), height (truncate v n t) ≤ n
  | n, .var _ => by cases n <;> simp [truncate, height]
  | n, .symbol _ => by cases n <;> simp [truncate, height]
  | 0, .pair _ _ => by simp [truncate, height]
  | n + 1, .pair a b => by
    have ha := height_truncate v n a
    have hb := height_truncate v n b
    change 1 + max (height (truncate v n a)) (height (truncate v n b)) ≤ n + 1
    omega

/-- Cutting an instance of a term whose variables sit at the depths `δ` cuts the image of each
variable at its own remaining depth. -/
theorem truncate_subst (v H : Nat) (δ : Nat → Nat) (ρ : Nat → Term Symbol) :
    ∀ (t : Term Symbol) (d : Nat), depthOK δ d t → d + height t ≤ H →
      truncate v (H - d) (t.subst ρ) = t.subst (fun x => truncate v (H - δ x) (ρ x))
  | .var x, d, hd, _ => by
    change δ x = d at hd
    rw [Term.subst_var, Term.subst_var, hd]
  | .symbol s, d, _, _ => by
    cases H - d <;> rfl
  | .pair a b, d, hd, hh => by
    obtain ⟨ha, hb⟩ := hd
    change d + (1 + max (height a) (height b)) ≤ H at hh
    have he : H - d = (H - (d + 1)) + 1 := by omega
    rw [he, Term.subst_pair, Term.subst_pair, truncate,
      truncate_subst v H δ ρ a (d + 1) ha (by omega),
      truncate_subst v H δ ρ b (d + 1) hb (by omega)]

/-- Cutting at the depth `H` preserves the instances of a graded flow of height at most `H`. -/
theorem truncate_step (H v : Nat) (a b : Term Symbol) (h : balancedRule H a b)
    (ρ : Nat → Term Symbol) :
    ∃ σ : Nat → Term Symbol,
      truncate v H (a.subst ρ) = a.subst σ ∧ truncate v H (b.subst ρ) = b.subst σ := by
  obtain ⟨ha, hb, δ, hda, hdb⟩ := h
  refine ⟨fun x => truncate v (H - δ x) (ρ x), ?_, ?_⟩
  · simpa only [Nat.sub_zero] using truncate_subst v H δ ρ a 0 hda (by omega)
  · simpa only [Nat.sub_zero] using truncate_subst v H δ ρ b 0 hdb (by omega)

/-- The full binary tree of height `n` whose leaves are the variable `v`. -/
def fullTree (v : Nat) : Nat → Term Symbol
  | 0 => .var v
  | n + 1 => .pair (fullTree v n) (fullTree v n)

theorem height_fullTree (v : Nat) : ∀ n : Nat, height (fullTree (Symbol := Symbol) v n) = n
  | 0 => rfl
  | n + 1 => by
    change 1 + max (height (fullTree (Symbol := Symbol) v n))
      (height (fullTree (Symbol := Symbol) v n)) = n + 1
    rw [height_fullTree v n]
    omega

theorem truncate_fullTree (v : Nat) :
    ∀ k n : Nat, truncate v k (fullTree (Symbol := Symbol) v n) = fullTree v (min k n)
  | _, 0 => by
    simp only [fullTree, Nat.min_zero]
    cases ‹Nat› <;> rfl
  | 0, n + 1 => by simp [fullTree, truncate]
  | k + 1, n + 1 => by
    simp only [fullTree, truncate, truncate_fullTree v k n]
    rw [Nat.add_min_add_right]
    rfl

/-- The core's `ResourcePath.Path.principal_map`, with any substitution `γ` in place of the
grounding to one symbol: a term operation that preserves the instances of every flow of a path
with fresh scopes, applied to an instance of the principal product, gives an instance of it. -/
theorem principal_map_subst (p : Path Symbol) (hs : p.freshScopes)
    (P : Term Symbol → Term Symbol → Prop) (hp : p.allRules P)
    {μ : Nat → Term Symbol} (hm : Principal p.equations μ)
    (γ : Nat → Term Symbol) (F : Term Symbol → Term Symbol)
    (hF : ∀ a b, P a b → ∀ ρ : Nat → Term Symbol,
      ∃ σ : Nat → Term Symbol, F (a.subst ρ) = a.subst σ ∧ F (b.subst ρ) = b.subst σ) :
    ∃ θ : Nat → Term Symbol,
      F ((p.first.subst μ).subst γ) = (p.first.subst μ).subst θ ∧
      F ((p.last.subst μ).subst γ) = (p.last.subst μ).subst θ := by
  let ρ := compose μ γ
  have hρ : Solves p.equations ρ := by
    intro e he
    have hh := congrArg (Term.subst γ) (hm.1 e he)
    rw [Term.subst_comp, Term.subst_comp] at hh
    exact hh
  have hr := p.realizes_of_solves ρ hρ
  have hmap := p.map_realization P hp F hF hr
  obtain ⟨ν, hn, hf, hl⟩ := p.solves_of_realizes hs hmap
  obtain ⟨θ, hθf, hθl⟩ := p.endpoint_factor hm hn
  refine ⟨θ, ?_, ?_⟩
  · rw [Term.subst_comp]
    exact hf.symm.trans hθf
  · rw [Term.subst_comp]
    exact hl.symm.trans hθl

/-- Reading the depths off a cut of the tall witness: if cutting `t[x := fullTree v H]` at the
depth `H - d` gives an instance `t[θ]`, then every variable `x` of `t` lies at the depth
`H - height(θ x)`. -/
theorem depthOK_of_truncate (v H : Nat) (θ : Nat → Term Symbol) :
    ∀ (d : Nat) (t : Term Symbol), d + height t ≤ H →
      truncate v (H - d) (t.subst fun _ => fullTree v H) = t.subst θ →
      depthOK (fun x => H - height (θ x)) d t
  | d, .var x, hh, he => by
    change truncate v (H - d) (fullTree v H) = θ x at he
    change H - height (θ x) = d
    change d + 0 ≤ H at hh
    rw [← he, truncate_fullTree, height_fullTree]
    omega
  | _, .symbol _, _, _ => trivial
  | d, .pair a b, hh, he => by
    change d + (1 + max (height a) (height b)) ≤ H at hh
    have he' : H - d = (H - (d + 1)) + 1 := by omega
    rw [he', Term.subst_pair, truncate, Term.subst_pair] at he
    obtain ⟨h1, h2⟩ := Term.pair.inj he
    exact ⟨depthOK_of_truncate v H θ (d + 1) a (by omega) h1,
      depthOK_of_truncate v H θ (d + 1) b (by omega) h2⟩

/-! ## Products of graded flows -/

/-- **Products keep `balancedRule H`**: along a path of any length whose flows are graded, of
height at most `H` (the core's `balancedRule H`), with fresh scopes, every principal product is
graded, of height at most `H` (Proposition "Graded clauses"(2), being placed in Paper IV
(Resources) Section 7; the height alone is the core's `principal_height`). No symbol is needed. -/
theorem principal_balancedRule (p : Path Symbol) (hs : p.freshScopes) (H : Nat)
    (hp : p.allRules (balancedRule H)) {μ : Nat → Term Symbol}
    (hm : Principal p.equations μ) :
    balancedRule H (p.first.subst μ) (p.last.subst μ) := by
  obtain ⟨θ, hf, hl⟩ := principal_map_subst p hs (balancedRule H) hp hm
    (fun _ => fullTree 0 H) (truncate 0 H) (fun a b h ρ => truncate_step H 0 a b h ρ)
  have hfH : height (p.first.subst μ) ≤ H := by
    have h := height_truncate 0 H ((p.first.subst μ).subst fun _ => fullTree 0 H)
    rw [hf] at h
    exact Nat.le_trans (height_le_subst θ _) h
  have hlH : height (p.last.subst μ) ≤ H := by
    have h := height_truncate 0 H ((p.last.subst μ).subst fun _ => fullTree 0 H)
    rw [hl] at h
    exact Nat.le_trans (height_le_subst θ _) h
  refine ⟨hfH, hlH, fun x => H - height (θ x), ?_, ?_⟩
  · exact depthOK_of_truncate 0 H θ 0 _ (by omega) (by rw [Nat.sub_zero]; exact hf)
  · exact depthOK_of_truncate 0 H θ 0 _ (by omega) (by rw [Nat.sub_zero]; exact hl)

/-- **Proposition "Graded clauses"(2), first half, for any number of flows** (being placed in
Paper IV (Resources) Section 7, with the principal product of Definition 2.4, RES-005, at main
1bc4e5e9): if the flows of a path are graded, of height at most `H`, and no two share a
variable, then every principal product of them is graded, of height at most `H`. -/
theorem principal_graded (p : Path Symbol) (hs : p.freshScopes) (H : Nat)
    (hp : p.allRules fun a b => Graded a b ∧ flowHeight a b ≤ H)
    {μ : Nat → Term Symbol} (hm : Principal p.equations μ) :
    Graded (p.first.subst μ) (p.last.subst μ) ∧
      flowHeight (p.first.subst μ) (p.last.subst μ) ≤ H :=
  (balancedRule_iff H _ _).mp (principal_balancedRule p hs H
    (p.allRules_mono (fun a b h => (balancedRule_iff H a b).mpr h) hp) hm)

/-- The largest height of the flows of a path. -/
def maxHeight : Path Symbol → Nat
  | .one a b => flowHeight a b
  | .cons a b p => max (flowHeight a b) (maxHeight p)

theorem allRules_flowHeight_le (p : Path Symbol) {H : Nat} (h : maxHeight p ≤ H) :
    p.allRules fun a b => flowHeight a b ≤ H := by
  induction p with
  | one a b => exact h
  | cons a b p ih =>
    change max (flowHeight a b) (maxHeight p) ≤ H at h
    exact ⟨by omega, ih (by omega)⟩

/-- The largest height of the flows of a path is at most `h` when each of these flows has height
at most `h`: the converse of `allRules_flowHeight_le`. -/
theorem maxHeight_le_of_allRules (p : Path Symbol) {h : Nat}
    (hp : p.allRules fun a b => flowHeight a b ≤ h) : maxHeight p ≤ h := by
  induction p with
  | one _ _ => exact hp
  | cons a b p ih =>
    change max (flowHeight a b) (maxHeight p) ≤ h
    have := ih hp.2
    have := hp.1
    omega

/-- Proposition "Graded clauses"(2), first half (being placed in Paper IV (Resources) Section 7),
as the appendix states it for many flows: the principal product of graded flows that share no
variable is graded, of height at most the largest of their heights. -/
theorem principal_graded_maxHeight (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules Graded) {μ : Nat → Term Symbol} (hm : Principal p.equations μ) :
    Graded (p.first.subst μ) (p.last.subst μ) ∧
      flowHeight (p.first.subst μ) (p.last.subst μ) ≤ maxHeight p := by
  have hh := allRules_flowHeight_le p (Nat.le_refl (maxHeight p))
  have hgh : p.allRules fun a b => Graded a b ∧ flowHeight a b ≤ maxHeight p := by
    clear hm hs
    revert hh
    generalize maxHeight p = H
    intro hh
    induction p with
    | one a b => exact ⟨hp, hh⟩
    | cons a b p ih => exact ⟨⟨hp.1, hh.1⟩, ih hp.2 hh.2⟩
  exact principal_graded p hs (maxHeight p) hgh hm

/-- **Proposition "Graded clauses"(2), first half** (being placed in Paper IV (Resources)
Section 7, with the principal product of Definition 2.4, RES-005, at main 1bc4e5e9): the
principal product of two graded flows `[a, b]` and `[c, e]` with no common variable, when it is
defined, is a graded flow whose height is at most the larger of their heights. Here `μ` is any
principal unifier of `b ≐ c`, and the product is `[a[μ], e[μ]]`. -/
theorem graded_product {a b c e : Term Symbol} (h₁ : Graded a b) (h₂ : Graded c e)
    (hd : ∀ x, ¬ Term.Absent x (.pair a b) → Term.Absent x c ∧ Term.Absent x e)
    {μ : Nat → Term Symbol} (hm : Principal [(b, c)] μ) :
    Graded (a.subst μ) (e.subst μ) ∧
      flowHeight (a.subst μ) (e.subst μ) ≤ max (flowHeight a b) (flowHeight c e) :=
  principal_graded (.cons a b (.one c e)) ⟨hd, trivial⟩ _
    ⟨⟨h₁, Nat.le_max_left _ _⟩, ⟨h₂, Nat.le_max_right _ _⟩⟩ hm

end GradedFlows
end Contraction
