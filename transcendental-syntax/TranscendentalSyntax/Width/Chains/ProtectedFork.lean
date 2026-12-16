import TranscendentalSyntax.Terms.Size

/-!
# Protected forks: local obstruction and pruning

Paper IV (Resources) at e2082f50, the proof of Lemma 3.6, *Pruning*
(RES-016): a protected fork is never an explicit pair of a flow of rank at
most 2.

The size bound M is a bound on the explicit pattern, not on its
substitution instances. All sizes include both pair and leaf nodes.
-/

namespace TranscendentalSyntax
namespace ProtectedFork

open ResourceOverlay

universe u
variable {Symbol : Type u}

/-- The root is a fork if both children have more than M nodes. -/
def rootFork (M : Nat) : Term Symbol → Bool
  | .pair a b => decide (M < nodes a ∧ M < nodes b)
  | _ => false

/-- Some subtree has a fork at its root. -/
def hasFork (M : Nat) : Term Symbol → Bool
  | .pair a b => rootFork M (.pair a b) || hasFork M a || hasFork M b
  | _ => false

/-- An exposed fork is a fork at a pair explicitly in the source pattern. -/
def exposed (M : Nat) (ρ : Nat → Term Symbol) : Term Symbol → Bool
  | .pair a b =>
      rootFork M (.pair (a.subst ρ) (b.subst ρ)) ||
      exposed M ρ a || exposed M ρ b
  | _ => false

/-- An exposed fork with an incomparable fork witness. The witness can
be inside a substitution image; the exposed fork itself cannot. -/
def protectedExposed (M : Nat) (ρ : Nat → Term Symbol) : Term Symbol → Bool
  | .pair a b =>
      protectedExposed M ρ a || protectedExposed M ρ b ||
      (exposed M ρ a && hasFork M (b.subst ρ)) ||
      (hasFork M (a.subst ρ) && exposed M ρ b)
  | _ => false

theorem subst_of_no_holes (ρ : Nat → Term Symbol) (t : Term Symbol)
    (h : holes t = 0) : t.subst ρ = t := by
  induction t with
  | var _ => simp [holes] at h
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    simp only [holes] at h
    simp only [Term.subst_pair, ih₁ (by omega), ih₂ (by omega)]

theorem large_needs_hole {M : Nat} {ρ : Nat → Term Symbol} {t : Term Symbol}
    (hs : nodes t ≤ M) (hl : M < nodes (t.subst ρ)) : 0 < holes t := by
  by_cases h : holes t = 0
  · rw [subst_of_no_holes ρ t h] at hl
    omega
  · omega

theorem fork_large {M : Nat} {t : Term Symbol}
    (h : hasFork M t = true) : M < nodes t := by
  induction t with
  | var _ => simp [hasFork] at h
  | symbol _ => simp [hasFork] at h
  | pair a b ih₁ ih₂ =>
    simp only [hasFork, rootFork, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · simp only [nodes]
      omega
    · have := ih₁ h
      simp only [nodes]
      omega
    · have := ih₂ h
      simp only [nodes]
      omega

theorem no_fork_small {M : Nat} {t : Term Symbol} (h : nodes t ≤ M) :
    hasFork M t = false := by
  cases he : hasFork M t with
  | false => rfl
  | true =>
    have := fork_large he
    omega

theorem fork_needs_hole {M : Nat} {ρ : Nat → Term Symbol} {t : Term Symbol}
    (hs : nodes t ≤ M) (h : hasFork M (t.subst ρ) = true) : 0 < holes t :=
  large_needs_hole hs (fork_large h)

/-- An exposed fork needs two distinct variable occurrences below it. -/
theorem exposed_needs_two {M : Nat} {ρ : Nat → Term Symbol} {t : Term Symbol}
    (hs : nodes t ≤ M) (h : exposed M ρ t = true) : 2 ≤ holes t := by
  induction t with
  | var _ => simp [exposed] at h
  | symbol _ => simp [exposed] at h
  | pair a b ih₁ ih₂ =>
    simp only [nodes] at hs
    simp only [exposed, rootFork, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [holes]
    rcases h with (h | h) | h
    · have ha := large_needs_hole (by omega : nodes a ≤ M) h.1
      have hb := large_needs_hole (by omega : nodes b ≤ M) h.2
      omega
    · have := ih₁ (by omega) h
      omega
    · have := ih₂ (by omega) h
      omega

/-- A protected exposed fork requires three variable occurrences:
two for its large children and one for an incomparable fork. -/
theorem protected_exposed_needs_three {M : Nat} {ρ : Nat → Term Symbol}
    {t : Term Symbol} (hs : nodes t ≤ M)
    (h : protectedExposed M ρ t = true) : 3 ≤ holes t := by
  induction t with
  | var _ => simp [protectedExposed] at h
  | symbol _ => simp [protectedExposed] at h
  | pair a b ih₁ ih₂ =>
    simp only [nodes] at hs
    simp only [protectedExposed, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [holes]
    rcases h with ((h | h) | h) | h
    · have := ih₁ (by omega) h
      omega
    · have := ih₂ (by omega) h
      omega
    · have ha := exposed_needs_two (by omega : nodes a ≤ M) h.1
      have hb := fork_needs_hole (by omega : nodes b ≤ M) h.2
      omega
    · have ha := fork_needs_hole (by omega : nodes a ≤ M) h.1
      have hb := exposed_needs_two (by omega : nodes b ≤ M) h.2
      omega

theorem no_protected_exposed {M : Nat} {ρ : Nat → Term Symbol} {t : Term Symbol}
    (hs : nodes t ≤ M) (hk : holes t ≤ 2) :
    protectedExposed M ρ t = false := by
  cases he : protectedExposed M ρ t with
  | false => rfl
  | true =>
    have := protected_exposed_needs_three hs he
    omega

end ProtectedFork
end TranscendentalSyntax
