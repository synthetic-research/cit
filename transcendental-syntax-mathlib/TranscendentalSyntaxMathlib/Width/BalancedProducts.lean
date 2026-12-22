import TranscendentalSyntaxMathlib.Width.GradedFlows
import TranscendentalSyntax.Width.Patterns.FinitePatterns
import Mathlib.Data.Finset.Card

/-!
# Balanced products at every rank

Lemma 2.7 (RES-008), "Balanced products", of Paper IV (Resources) at main 1bc4e5e9, at every
rank: if the flows `E_1, …, E_n` of a path are balanced (Definition 2.3, RES-004) and no two
share a variable, then every principal product `E` (Definition 2.4, RES-005) is balanced
(`principal_path_balanced`), with `hgt(E) ≤ max_j hgt(E_j)` (`balanced_products`); for `n = 2`
its rank is the number of variables of the unified term of `t'_1` and `t_2`, which Lemma 2.5
(RES-006) calls the overlay (`balanced_product_rank`).

The core proves balance at rank at most `2` (`ResourceClosure.principal_path_cap`), with the
number of variables as part of the induction. The proof here is the same induction without that
clause: the core's binary step `principal_flow_profile` already holds at every rank. The height
is the one of Proposition "Graded clauses"(2), being placed in Paper IV Section 7, since balanced
flows are graded (`Width/GradedFlows.lean`).

A balanced flow is `Balanced a b`: both arguments linear, with the same variables at the same
depths, with multiplicity (the core's `Profile`). This is Definition 2.3's balance: each variable
occurs exactly once in each argument, at one depth. The core's `cappedRule k` is `Balanced` with
at most `k` variables (`balanced_of_cappedRule`).

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`allRules`, `allRules_mono`, `allAbsent`; `ResourceClosure.Profile`, `Profile.subst`,
`Profile.holes_eq`, `path_profile`, `principal_flow_profile`, `principal_middle_linear`,
`principal_exists`, `principal_mutual`, `independent_head_linear`, `independent_head_disjoint`,
`linear_of_mutual`, `linear_iff_count`, `countVar`, `absent_iff_count_zero`, `cappedRule`;
`ResourceOverlay.Linear`, `Disjoint`, `holes`, `occurrences`; `ResourceAlphabet.occurrences_length`;
`FiniteUnification.Principal`, `Solves`, `solves_cons_iff`, `principal_empty`,
`principal_congr_mem`, `Principal.compose_append`, `FactorsThrough.subst_eq`, `compose`,
`transform`. From this package: `Width/GradedFlows.lean` (`graded_of_profile`, `flowHeight`,
`maxHeight`, `principal_graded_maxHeight`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure ResourceOverlay ProtectedFork
  FiniteUnification

universe u
variable {Symbol : Type u}

/-- A flow `[a, b]` is *balanced* (Definition 2.3, RES-004): its two arguments are linear and
have the same variables at the same depths. -/
def Balanced (a b : Term Symbol) : Prop := Linear a ∧ Linear b ∧ Profile a b

theorem balanced_of_cappedRule {k : Nat} {a b : Term Symbol} (h : cappedRule k a b) :
    Balanced a b :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem Balanced.graded {a b : Term Symbol} (h : Balanced a b) : Graded a b :=
  graded_of_profile h.1 h.2.2

/-- Every principal choice keeps balance once one does. -/
theorem balanced_of_principal {eqs : List (Equation Symbol)} {μ ν : Nat → Term Symbol}
    (hm : Principal eqs μ) (hn : Principal eqs ν) {a b : Term Symbol}
    (h : Balanced (a.subst ν) (b.subst ν)) (hp : Profile (a.subst μ) (b.subst μ)) :
    Balanced (a.subst μ) (b.subst μ) := by
  obtain ⟨θ, σ, ha, h'a⟩ := principal_mutual hn hm a
  obtain ⟨θ', σ', hb, h'b⟩ := principal_mutual hn hm b
  exact ⟨linear_of_mutual θ σ ha h'a h.1, linear_of_mutual θ' σ' hb h'b h.2.1, hp⟩

/-- **Lemma 2.7 (RES-008), balance, at every rank** (Paper IV (Resources) at main 1bc4e5e9):
every principal product of balanced flows with fresh scopes, along a path of any length, is
balanced. The core's `principal_path_cap` without its clause on the number of variables. -/
theorem principal_path_balanced (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules Balanced) {μ : Nat → Term Symbol} (hm : Principal p.equations μ) :
    Balanced (p.first.subst μ) (p.last.subst μ) := by
  have hprof := path_profile p (p.allRules_mono (fun _ _ h => h.2.2) hp) μ hm.1
  induction p generalizing μ with
  | one a b =>
    have hi : Principal (Path.one a b).equations Term.var := principal_empty
    have hbal : Balanced ((Path.one a b).first.subst Term.var)
        ((Path.one a b).last.subst Term.var) := by
      change Balanced (a.subst Term.var) (b.subst Term.var)
      rw [Term.subst_id, Term.subst_id]
      exact hp
    exact balanced_of_principal hm hi hbal hprof
  | cons a b p ih =>
    obtain ⟨hd, hs'⟩ := hs
    obtain ⟨hab, hp'⟩ := hp
    obtain ⟨he, ht⟩ := (solves_cons_iff b p.first p.equations μ).mp hm.1
    obtain ⟨ν, hn⟩ := principal_exists ⟨μ, ht⟩
    have htail := ih hs' hp' hn
      (path_profile p (p.allRules_mono (fun _ _ h => h.2.2) hp') ν hn.1)
    have hda : ∀ x, ¬ Term.Absent x a → p.allAbsent x :=
      fun x hx => hd x fun hh => hx hh.1
    have hdb : ∀ x, ¬ Term.Absent x b → p.allAbsent x :=
      fun x hx => hd x fun hh => hx hh.2
    have hhead : Balanced (a.subst ν) (b.subst ν) :=
      ⟨(independent_head_linear p a hda hn hab.1).1,
        (independent_head_linear p b hdb hn hab.2.1).1, hab.2.2.subst ν⟩
    have hdis := independent_head_disjoint p b hdb hn
    obtain ⟨θ, hθ⟩ := hn.2 μ ht
    have hlink : Solves [(b.subst ν, p.first.subst ν)] θ := by
      apply (solves_cons_iff _ _ [] θ).mpr
      constructor
      · rw [← FactorsThrough.subst_eq hθ b, ← FactorsThrough.subst_eq hθ p.first]
        exact he
      · intro e he
        cases he
    obtain ⟨τ, hτ⟩ := principal_exists ⟨θ, hlink⟩
    have hcomp : Balanced ((a.subst ν).subst τ) ((p.last.subst ν).subst τ) :=
      principal_flow_profile hhead.2.2 htail.2.2 hhead.2.1 htail.1 hdis hτ
    have hstage : Principal (p.equations ++ [(b, p.first)]) (compose ν τ) :=
      hn.compose_append (show Principal (transform ν [(b, p.first)]) τ from hτ)
    have hwhole : Principal (Path.cons a b p).equations (compose ν τ) := by
      apply (principal_congr_mem (fun e => ?_) _).mp hstage
      change e ∈ p.equations ++ [(b, p.first)] ↔ e ∈ (b, p.first) :: p.equations
      simp [List.mem_append, or_comm]
    have hbal : Balanced ((Path.cons a b p).first.subst (compose ν τ))
        ((Path.cons a b p).last.subst (compose ν τ)) := by
      change Balanced (a.subst (compose ν τ)) (p.last.subst (compose ν τ))
      rw [Term.subst_comp, Term.subst_comp] at hcomp
      exact hcomp
    exact balanced_of_principal hm hwhole hbal hprof

/-- **Lemma 2.7 (RES-008), at every rank** (Paper IV (Resources) at main 1bc4e5e9): the
principal product `E` of balanced flows `E_1, …, E_n` with no common variable is balanced, and
`hgt(E) ≤ max_j hgt(E_j)`. -/
theorem balanced_products (p : Path Symbol) (hs : p.freshScopes) (hp : p.allRules Balanced)
    {μ : Nat → Term Symbol} (hm : Principal p.equations μ) :
    Balanced (p.first.subst μ) (p.last.subst μ) ∧
      flowHeight (p.first.subst μ) (p.last.subst μ) ≤ maxHeight p :=
  ⟨principal_path_balanced p hs hp hm,
    (principal_graded_maxHeight p hs (p.allRules_mono (fun _ _ h => Balanced.graded h) hp) hm).2⟩

/-! ## The rank of a product of two flows -/

/-- The number of distinct variables of a term. -/
def varCount (t : Term Symbol) : Nat := (occurrences t).toFinset.card

/-- The rank of a flow (Definition 2.3, RES-004): its number of distinct variables. -/
def rank (a b : Term Symbol) : Nat := (occurrences a ++ occurrences b).toFinset.card

theorem mem_occurrences_iff (x : Nat) :
    ∀ t : Term Symbol, x ∈ occurrences t ↔ ¬ Term.Absent x t
  | .var y => by
    simp only [occurrences, List.mem_singleton]
    exact ⟨fun h => fun ha => ha h.symm, fun h => (Classical.byContradiction fun hn =>
      h fun hy => hn hy.symm)⟩
  | .symbol _ => by simp [occurrences, Term.Absent]
  | .pair a b => by
    simp only [occurrences, List.mem_append, mem_occurrences_iff x a, mem_occurrences_iff x b]
    change _ ↔ ¬ (Term.Absent x a ∧ Term.Absent x b)
    tauto

theorem count_occurrences (x : Nat) :
    ∀ t : Term Symbol, (occurrences t).count x = countVar x t
  | .var y => by
    by_cases h : x = y
    · subst h
      simp [occurrences, countVar]
    · simp [occurrences, countVar, h, Ne.symm h]
  | .symbol _ => rfl
  | .pair a b => by
    simp only [occurrences, List.count_append, count_occurrences x a, count_occurrences x b,
      countVar]

/-- A linear term has as many distinct variables as variable leaves. -/
theorem varCount_of_linear {t : Term Symbol} (h : Linear t) : varCount t = holes t := by
  have hnd : (occurrences t).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro x
    rw [count_occurrences]
    exact (linear_iff_count t).mp h x
  unfold varCount
  rw [List.toFinset_card_of_nodup hnd, ResourceAlphabet.occurrences_length]

/-- The rank of a balanced flow is the number of variables of either argument. -/
theorem rank_of_balanced {a b : Term Symbol} (h : Balanced a b) :
    rank a b = holes a ∧ rank a b = holes b := by
  have hsame : ∀ x, x ∈ occurrences b → x ∈ occurrences a := by
    intro x hx
    rw [mem_occurrences_iff] at hx ⊢
    intro ha
    apply hx
    rw [absent_iff_count_zero] at ha ⊢
    rw [← h.2.2.count_eq x]
    exact ha
  have hset : (occurrences a ++ occurrences b).toFinset = (occurrences a).toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_append]
    exact ⟨fun hx => hx.elim id (hsame x), Or.inl⟩
  have h1 : rank a b = holes a := by
    unfold rank
    rw [hset]
    exact varCount_of_linear h.1
  exact ⟨h1, h1.trans h.2.2.holes_eq⟩

/-- **Lemma 2.7 (RES-008), the rank for two flows** (Paper IV (Resources) at main 1bc4e5e9): the
principal product `[a[μ], e[μ]]` of two balanced flows `[a, b]` and `[c, e]` with no common
variable is balanced, and its rank is the number of variables of the unified term
`b[μ] = c[μ]` of Lemma 2.5 (RES-006), which is linear. -/
theorem balanced_product_rank {a b c e : Term Symbol} (h₁ : Balanced a b) (h₂ : Balanced c e)
    (hd : Disjoint b c) {μ : Nat → Term Symbol} (hm : Principal [(b, c)] μ) :
    Balanced (a.subst μ) (e.subst μ) ∧ Linear (b.subst μ) ∧
      rank (a.subst μ) (e.subst μ) = varCount (b.subst μ) := by
  have hE : Balanced (a.subst μ) (e.subst μ) :=
    principal_flow_profile h₁.2.2 h₂.2.2 h₁.2.1 h₂.1 hd hm
  have hlin := principal_middle_linear h₁.2.1 h₂.1 hd hm
  refine ⟨hE, hlin, ?_⟩
  rw [(rank_of_balanced hE).1, varCount_of_linear hlin]
  exact (h₁.2.2.subst μ).holes_eq

end GradedFlows
end Contraction
