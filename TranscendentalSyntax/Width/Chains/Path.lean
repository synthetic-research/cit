import TranscendentalSyntax.Width.Chains.ProtectedSize

/-!
# Scoped indexed paths and principal endpoint pruning

A nonempty path is an ordered sequence of already-scoped source copies.
Its equations are exactly the adjacent middle links. The local
realization relation does not assume one global substitution: the
scope separation theorem constructs it, using the existing finite
unification predicate. Ports are not needed for this term theorem;
a legal port-labelled path supplies such a sequence.
-/

namespace TranscendentalSyntax
namespace ResourcePath

open ResourceOverlay ProtectedFork FiniteUnification

universe u
variable {Symbol : Type u}

inductive Path (Symbol : Type u) where
  | one : Term Symbol → Term Symbol → Path Symbol
  | cons : Term Symbol → Term Symbol → Path Symbol → Path Symbol

namespace Path

def first : Path Symbol → Term Symbol
  | .one a _ => a
  | .cons a _ _ => a

def last : Path Symbol → Term Symbol
  | .one _ b => b
  | .cons _ _ p => p.last

def equations : Path Symbol → List (Equation Symbol)
  | .one _ _ => []
  | .cons _ b p => (b, p.first) :: p.equations

def allAbsent (x : Nat) : Path Symbol → Prop
  | .one a b => Term.Absent x a ∧ Term.Absent x b
  | .cons a b p => Term.Absent x a ∧ Term.Absent x b ∧ p.allAbsent x

def freshScopes : Path Symbol → Prop
  | .one _ _ => True
  | .cons a b p =>
    (∀ x, ¬ Term.Absent x (.pair a b) → p.allAbsent x) ∧ p.freshScopes

def allRules (P : Term Symbol → Term Symbol → Prop) : Path Symbol → Prop
  | .one a b => P a b
  | .cons a b p => P a b ∧ p.allRules P

/-- Independent substitution witnesses at each position of the word. -/
def realizes : Path Symbol → Term Symbol → Term Symbol → Prop
  | .one a b, x, y =>
    ∃ ρ : Nat → Term Symbol, a.subst ρ = x ∧ b.subst ρ = y
  | .cons a b p, x, y =>
    ∃ ρ : Nat → Term Symbol, a.subst ρ = x ∧ p.realizes (b.subst ρ) y

/-- Agreement on a path's variables suffices for both endpoints and every link. -/
theorem congr_on (p : Path Symbol) {ρ σ : Nat → Term Symbol}
    (h : ∀ x, ¬ p.allAbsent x → ρ x = σ x) :
    p.first.subst ρ = p.first.subst σ ∧
    p.last.subst ρ = p.last.subst σ ∧
    (Solves p.equations ρ ↔ Solves p.equations σ) := by
  induction p with
  | one a b =>
    have ha : a.subst ρ = a.subst σ :=
      Term.subst_congr_of_absent fun x hx => h x fun he => hx he.1
    have hb : b.subst ρ = b.subst σ :=
      Term.subst_congr_of_absent fun x hx => h x fun he => hx he.2
    refine ⟨ha, hb, ?_⟩
    constructor <;> intro _ e he <;> cases he
  | cons a b p ih =>
    have ha : a.subst ρ = a.subst σ :=
      Term.subst_congr_of_absent fun x hx => h x fun he => hx he.1
    have hb : b.subst ρ = b.subst σ :=
      Term.subst_congr_of_absent fun x hx => h x fun he => hx he.2.1
    obtain ⟨hf, hl, hs⟩ := ih (fun x hx => h x fun he => hx he.2.2)
    refine ⟨ha, hl, ?_⟩
    change Solves ((b,p.first)::p.equations) ρ ↔
      Solves ((b,p.first)::p.equations) σ
    rw [solves_cons_iff, solves_cons_iff, hb, hf, hs]

/-- A single global solution gives the corresponding local realization. -/
theorem realizes_of_solves (p : Path Symbol) (ρ : Nat → Term Symbol)
    (h : Solves p.equations ρ) :
    p.realizes (p.first.subst ρ) (p.last.subst ρ) := by
  induction p with
  | one a b => exact ⟨ρ, rfl, rfl⟩
  | cons a b p ih =>
    obtain ⟨he, ht⟩ := (solves_cons_iff b p.first p.equations ρ).mp h
    refine ⟨ρ, rfl, ?_⟩
    rw [he]
    exact ih ht

/-- Fresh copies permit merging all local witnesses into a single
substitution that solves the actual finite list of path equations. -/
theorem solves_of_realizes (p : Path Symbol) (hs : p.freshScopes)
    {x y : Term Symbol} (h : p.realizes x y) :
    ∃ ρ : Nat → Term Symbol, Solves p.equations ρ ∧
      p.first.subst ρ = x ∧ p.last.subst ρ = y := by
  induction p generalizing x y with
  | one a b =>
    obtain ⟨ρ, ha, hb⟩ := h
    refine ⟨ρ, ?_, ha, hb⟩
    intro e he
    cases he
  | cons a b p ih =>
    obtain ⟨hd, ht⟩ := hs
    obtain ⟨ρ, ha, hp⟩ := h
    obtain ⟨σ, hσ, hf, hl⟩ := ih ht hp
    classical
    let ν : Nat → Term Symbol := fun z =>
      if Term.Absent z (.pair a b) then σ z else ρ z
    have hna : a.subst ν = a.subst ρ := by
      apply Term.subst_congr_of_absent
      intro z hz
      have hn : ¬ Term.Absent z (.pair a b) := fun he => hz he.1
      simp [ν, hn]
    have hnb : b.subst ν = b.subst ρ := by
      apply Term.subst_congr_of_absent
      intro z hz
      have hn : ¬ Term.Absent z (.pair a b) := fun he => hz he.2
      simp [ν, hn]
    have hnt : ∀ z, ¬ p.allAbsent z → ν z = σ z := by
      intro z hz
      have he : Term.Absent z (.pair a b) :=
        Classical.byContradiction fun hn => hz (hd z hn)
      simp [ν, he]
    obtain ⟨hnf, hnl, hns⟩ := p.congr_on hnt
    refine ⟨ν, ?_, hna.trans ha, hnl.trans hl⟩
    apply (solves_cons_iff b p.first p.equations ν).mpr
    exact ⟨hnb.trans (hf.symm.trans hnf.symm), hns.mpr hσ⟩

/-- Any term operation that preserves each local rule instance
preserves the entire same indexed word. -/
theorem map_realization (p : Path Symbol)
    (P : Term Symbol → Term Symbol → Prop) (hp : p.allRules P)
    (F : Term Symbol → Term Symbol)
    (hF : ∀ a b, P a b → ∀ ρ : Nat → Term Symbol,
      ∃ σ : Nat → Term Symbol,
        F (a.subst ρ) = a.subst σ ∧ F (b.subst ρ) = b.subst σ)
    {x y : Term Symbol} (h : p.realizes x y) :
    p.realizes (F x) (F y) := by
  induction p generalizing x y with
  | one a b =>
    obtain ⟨ρ, ha, hb⟩ := h
    obtain ⟨σ, hsa, hsb⟩ := hF a b hp ρ
    exact ⟨σ, hsa.symm.trans (congrArg F ha), hsb.symm.trans (congrArg F hb)⟩
  | cons a b p ih =>
    obtain ⟨hab, ht⟩ := hp
    obtain ⟨ρ, ha, hr⟩ := h
    obtain ⟨σ, hsa, hsb⟩ := hF a b hab ρ
    refine ⟨σ, hsa.symm.trans (congrArg F ha), ?_⟩
    rw [← hsb]
    exact ih ht hr

/-- Any global solution factors through the principal endpoint terms. -/
theorem endpoint_factor (p : Path Symbol) {μ ν : Nat → Term Symbol}
    (hm : Principal p.equations μ) (hn : Solves p.equations ν) :
    ∃ θ : Nat → Term Symbol,
      p.first.subst ν = (p.first.subst μ).subst θ ∧
      p.last.subst ν = (p.last.subst μ).subst θ := by
  obtain ⟨θ, hθ⟩ := hm.2 ν hn
  refine ⟨θ, ?_, ?_⟩
  · rw [Term.subst_comp]
    exact Term.subst_congr_of_absent fun x _ => hθ x
  · rw [Term.subst_comp]
    exact Term.subst_congr_of_absent fun x _ => hθ x

/-- Ground a principal realization, apply a rule-preserving operation,
then factor the resulting realization through the same principal endpoints. -/
theorem principal_map (p : Path Symbol) (hs : p.freshScopes)
    (P : Term Symbol → Term Symbol → Prop) (hp : p.allRules P)
    {μ : Nat → Term Symbol} (hm : Principal p.equations μ)
    (d : Symbol) (F : Term Symbol → Term Symbol)
    (hF : ∀ a b, P a b → ∀ ρ : Nat → Term Symbol,
      ∃ σ : Nat → Term Symbol,
        F (a.subst ρ) = a.subst σ ∧ F (b.subst ρ) = b.subst σ) :
    ∃ θ : Nat → Term Symbol,
      F ((p.first.subst μ).subst fun _ => .symbol d) = (p.first.subst μ).subst θ ∧
      F ((p.last.subst μ).subst fun _ => .symbol d) = (p.last.subst μ).subst θ := by
  let γ : Nat → Term Symbol := fun _ => .symbol d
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

def capTwoRule (M : Nat) (a b : Term Symbol) : Prop :=
  nodes a ≤ M ∧ nodes b ≤ M ∧ holes a ≤ 2 ∧ holes b ≤ 2 ∧
    (occurrences a).Perm (occurrences b)

/-- Complete path-level pruning and principal factorization; only the
height bound is a separate hypothesis. -/
theorem principal_size_of_height (p : Path Symbol) (hs : p.freshScopes)
    (M H : Nat) (hp : p.allRules (capTwoRule M))
    {μ : Nat → Term Symbol} (hm : Principal p.equations μ)
    (c d : Symbol) (hf : height (p.first.subst μ) ≤ H)
    (hl : height (p.last.subst μ) ≤ H) :
    nodes (p.first.subst μ) ≤ (1+2*M)*((H+1)*(H+1))+M ∧
    nodes (p.last.subst μ) ≤ (1+2*M)*((H+1)*(H+1))+M := by
  obtain ⟨θ, hθf, hθl⟩ := p.principal_map hs (capTwoRule M) hp hm d
    (prune M c false) (fun a b h ρ => prune_step c ρ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  exact ⟨endpoint_bound M H c d _ hf θ hθf, endpoint_bound M H c d _ hl θ hθl⟩

end Path
end ResourcePath
end TranscendentalSyntax
