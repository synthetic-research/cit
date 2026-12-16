import TranscendentalSyntax.Width.Chains.ProtectedFork
import TranscendentalSyntax.Width.Chains.Overlay

/-!
# Protected-fork pruning commutes with cap-two substitution

Pruning carries a flag indicating a fork outside the current subtree.
At a fork with such an outside witness we cut the whole subtree. At
a variable image the outside flag can be replaced by the invariant
"at least two variable images contain forks". This eliminates address
transport and makes preservation under variable permutations explicit.
-/

namespace TranscendentalSyntax
namespace ProtectedFork

open ResourceOverlay

universe u
variable {Symbol : Type u}

/-- Cut outermost protected forks. The flag records an incomparable
fork outside the current subtree, calculated in the original tree. -/
def prune (M : Nat) (c : Symbol) (outside : Bool) : Term Symbol → Term Symbol
  | .var x => .var x
  | .symbol a => .symbol a
  | .pair a b =>
    if outside && rootFork M (.pair a b) then .symbol c
    else .pair (prune M c (outside || hasFork M b) a)
      (prune M c (outside || hasFork M a) b)

theorem prune_no_fork (M : Nat) (c : Symbol) (e : Bool) (t : Term Symbol)
    (h : hasFork M t = false) : prune M c e t = t := by
  induction t generalizing e with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    have hh : rootFork M (.pair a b) = false ∧ hasFork M a = false ∧ hasFork M b = false := by
      change (rootFork M (.pair a b) || hasFork M a || hasFork M b) = false at h
      cases hr : rootFork M (.pair a b) <;> cases ha : hasFork M a <;>
        cases hb : hasFork M b <;> simp_all
    rw [prune, hh.1, Bool.and_false]
    change (Term.pair (prune M c (e || hasFork M b) a)
      (prune M c (e || hasFork M a) b)) = Term.pair a b
    rw [ih₁ _ hh.2.1, ih₂ _ hh.2.2]

private theorem prune_and_self (M : Nat) (c : Symbol) (e : Bool) (t : Term Symbol) :
    prune M c (e && hasFork M t) t = prune M c e t := by
  cases h : hasFork M t with
  | false => simp [prune_no_fork M c _ t h]
  | true => simp

/-- Count variable occurrences whose substitution image contains a fork.
The constant is only a dummy for an image that does not contain one. -/
def forkImages (M : Nat) (c : Symbol) (ρ : Nat → Term Symbol) (t : Term Symbol) : Nat :=
  holes (t.subst fun x => if hasFork M (ρ x) then .var x else .symbol c)

theorem forkImages_le (M : Nat) (c : Symbol) (ρ : Nat → Term Symbol) (t : Term Symbol) :
    forkImages M c ρ t ≤ holes t := by
  induction t with
  | var x => cases h : hasFork M (ρ x) <;> simp [forkImages, h, holes]
  | symbol _ => exact Nat.le_refl 0
  | pair a b ih₁ ih₂ =>
    change forkImages M c ρ a + forkImages M c ρ b ≤ holes a + holes b
    omega

private theorem ground_child_no_fork {M : Nat} {ρ : Nat → Term Symbol} {t : Term Symbol}
    (hs : nodes t ≤ M) (h : holes t = 0) : hasFork M (t.subst ρ) = false := by
  rw [subst_of_no_holes ρ t h]
  exact no_fork_small hs

private theorem no_root_fork_one {M : Nat} {ρ : Nat → Term Symbol} {a b : Term Symbol}
    (hs : nodes (.pair a b) ≤ M) (hk : holes (.pair a b) ≤ 1) :
    rootFork M (.pair (a.subst ρ) (b.subst ρ)) = false := by
  cases he : rootFork M (.pair (a.subst ρ) (b.subst ρ)) with
  | false => rfl
  | true =>
    have hh : exposed M ρ (.pair a b) = true := by simp [exposed, he]
    have := exposed_needs_two hs hh
    omega

/-- With one or zero holes a fork can only be inside a substitution image. -/
theorem hasFork_one {M : Nat} (c : Symbol) (ρ : Nat → Term Symbol) (t : Term Symbol)
    (hs : nodes t ≤ M) (hk : holes t ≤ 1) :
    hasFork M (t.subst ρ) = decide (0 < forkImages M c ρ t) := by
  induction t with
  | var x => cases h : hasFork M (ρ x) <;> simp [forkImages, h, holes]
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    have hr := no_root_fork_one (ρ := ρ) hs hk
    simp only [nodes] at hs
    simp only [holes] at hk
    have ha := ih₁ (by omega) (by omega)
    have hb := ih₂ (by omega) (by omega)
    simp only [Term.subst_pair, hasFork, hr, Bool.false_or, ha, hb]
    change (decide (0 < forkImages M c ρ a) || decide (0 < forkImages M c ρ b)) =
      decide (0 < forkImages M c ρ a + forkImages M c ρ b)
    by_cases h₁ : 0 < forkImages M c ρ a
    · have h : 0 < forkImages M c ρ a + forkImages M c ρ b := by omega
      simp [h₁, h]
    · by_cases h₂ : 0 < forkImages M c ρ b
      · have h : 0 < forkImages M c ρ a + forkImages M c ρ b := by omega
        simp [h₁, h₂, h]
      · have h : ¬ 0 < forkImages M c ρ a + forkImages M c ρ b := by omega
        simp [h₁, h₂, h]

/-- For a cap-one pattern all protected-fork cuts can be made directly
in its image, with the inherited outside flag. -/
theorem prune_one {M : Nat} (c : Symbol) (ρ : Nat → Term Symbol) (t : Term Symbol)
    (hs : nodes t ≤ M) (hk : holes t ≤ 1) (e : Bool) :
    prune M c e (t.subst ρ) = t.subst (fun x => prune M c e (ρ x)) := by
  induction t generalizing e with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    have hr := no_root_fork_one (ρ := ρ) hs hk
    simp only [nodes] at hs
    simp only [holes] at hk
    by_cases ha : holes a = 0
    · have hfa := ground_child_no_fork (ρ := ρ) (by omega : nodes a ≤ M) ha
      have hpa := prune_no_fork M c (e || hasFork M (b.subst ρ)) (a.subst ρ) hfa
      have hqa := subst_of_no_holes (fun x => prune M c e (ρ x)) a ha
      have hsa := subst_of_no_holes ρ a ha
      rw [Term.subst_pair, Term.subst_pair, prune, hr, Bool.and_false]
      change Term.pair (prune M c (e || hasFork M (b.subst ρ)) (a.subst ρ))
        (prune M c (e || hasFork M (a.subst ρ)) (b.subst ρ)) = _
      rw [hpa, hfa, Bool.or_false, ih₂ (by omega) (by omega) e, hqa, hsa]
    · have hb : holes b = 0 := by omega
      have hfb := ground_child_no_fork (ρ := ρ) (by omega : nodes b ≤ M) hb
      have hpb := prune_no_fork M c (e || hasFork M (a.subst ρ)) (b.subst ρ) hfb
      have hqb := subst_of_no_holes (fun x => prune M c e (ρ x)) b hb
      have hsb := subst_of_no_holes ρ b hb
      rw [Term.subst_pair, Term.subst_pair, prune, hr, Bool.and_false]
      change Term.pair (prune M c (e || hasFork M (b.subst ρ)) (a.subst ρ))
        (prune M c (e || hasFork M (a.subst ρ)) (b.subst ρ)) = _
      rw [hfb, Bool.or_false, ih₁ (by omega) (by omega) e, hpb, hqb, hsb]

private theorem forkImages_zero {M : Nat} (c : Symbol) (ρ : Nat → Term Symbol)
    {t : Term Symbol} (h : holes t = 0) : forkImages M c ρ t = 0 := by
  have := forkImages_le M c ρ t
  omega

private theorem two_flags {M : Nat} (c : Symbol) (ρ : Nat → Term Symbol)
    {a b : Term Symbol} (ha : nodes a ≤ M) (hb : nodes b ≤ M)
    (ka : holes a ≤ 1) (kb : holes b ≤ 1) :
    decide (2 ≤ forkImages M c ρ a + forkImages M c ρ b) =
      (hasFork M (a.subst ρ) && hasFork M (b.subst ρ)) := by
  rw [hasFork_one c ρ a ha ka, hasFork_one c ρ b hb kb]
  have h₁ := forkImages_le M c ρ a
  have h₂ := forkImages_le M c ρ b
  by_cases x : 0 < forkImages M c ρ a
  · by_cases y : 0 < forkImages M c ρ b
    · have z : 2 ≤ forkImages M c ρ a + forkImages M c ρ b := by omega
      simp [x, y, z]
    · have z : ¬ 2 ≤ forkImages M c ρ a + forkImages M c ρ b := by omega
      simp [x, y, z]
  · have z : ¬ 2 ≤ forkImages M c ρ a + forkImages M c ρ b := by omega
    simp [x, z]

/-- Local pruning theorem: for a cap-two source pattern, the same
global flag suffices for every variable image. -/
theorem prune_two {M : Nat} (c : Symbol) (ρ : Nat → Term Symbol) (t : Term Symbol)
    (hs : nodes t ≤ M) (hk : holes t ≤ 2) :
    prune M c false (t.subst ρ) =
      t.subst (fun x => prune M c (decide (2 ≤ forkImages M c ρ t)) (ρ x)) := by
  induction t with
  | var x =>
    have h := forkImages_le M c ρ (.var x)
    simp only [holes] at h
    have e : ¬ 2 ≤ forkImages M c ρ (.var x) := by omega
    simp [e]
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    simp only [nodes] at hs
    simp only [holes] at hk
    let F := decide (2 ≤ forkImages M c ρ a + forkImages M c ρ b)
    change prune M c false (.pair (a.subst ρ) (b.subst ρ)) =
      .pair (a.subst (fun x => prune M c F (ρ x)))
        (b.subst (fun x => prune M c F (ρ x)))
    simp only [prune, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Term.pair.injEq]
    by_cases ha : holes a = 0
    · have hfa := ground_child_no_fork (ρ := ρ) (by omega : nodes a ≤ M) ha
      have hsa := subst_of_no_holes ρ a ha
      have hqa := subst_of_no_holes (fun x => prune M c F (ρ x)) a ha
      have hpa := prune_no_fork M c (hasFork M (b.subst ρ)) (a.subst ρ) hfa
      have hF : F = decide (2 ≤ forkImages M c ρ b) := by
        simp [F, forkImages_zero c ρ ha]
      refine ⟨?_, ?_⟩
      · rw [hpa, hsa, hqa]
      · rw [hfa, hF]
        exact ih₂ (by omega) (by omega)
    · by_cases hb : holes b = 0
      · have hfb := ground_child_no_fork (ρ := ρ) (by omega : nodes b ≤ M) hb
        have hsb := subst_of_no_holes ρ b hb
        have hqb := subst_of_no_holes (fun x => prune M c F (ρ x)) b hb
        have hpb := prune_no_fork M c (hasFork M (a.subst ρ)) (b.subst ρ) hfb
        have hF : F = decide (2 ≤ forkImages M c ρ a) := by
          simp [F, forkImages_zero c ρ hb]
        refine ⟨?_, ?_⟩
        · rw [hfb, hF]
          exact ih₁ (by omega) (by omega)
        · rw [hpb, hsb, hqb]
      · have ka : holes a ≤ 1 := by omega
        have kb : holes b ≤ 1 := by omega
        have hF : F = (hasFork M (a.subst ρ) && hasFork M (b.subst ρ)) :=
          two_flags c ρ (by omega) (by omega) ka kb
        refine ⟨?_, ?_⟩
        · rw [← prune_one c ρ a (by omega) ka F, hF,
            Bool.and_comm (hasFork M (a.subst ρ)), prune_and_self]
        · rw [← prune_one c ρ b (by omega) kb F, hF, prune_and_self]

/-- A variable multiset permutation preserves the global pruning flag. -/
theorem forkImages_eq_of_perm {M : Nat} (c : Symbol) (ρ : Nat → Term Symbol)
    {a b : Term Symbol} (h : (occurrences a).Perm (occurrences b)) :
    forkImages M c ρ a = forkImages M c ρ b :=
  holes_subst_eq_of_perm _ h

/-- Pruning a cap-two step yields another instance of the same rule,
using one common substitution. This is valid without depth balance. -/
theorem prune_step {M : Nat} (c : Symbol) (ρ : Nat → Term Symbol)
    {a b : Term Symbol} (ha : nodes a ≤ M) (hb : nodes b ≤ M)
    (ka : holes a ≤ 2) (kb : holes b ≤ 2)
    (h : (occurrences a).Perm (occurrences b)) :
    ∃ σ : Nat → Term Symbol,
      prune M c false (a.subst ρ) = a.subst σ ∧
      prune M c false (b.subst ρ) = b.subst σ := by
  refine ⟨fun x => prune M c (decide (2 ≤ forkImages M c ρ a)) (ρ x),
    prune_two c ρ a ha ka, ?_⟩
  rw [forkImages_eq_of_perm c ρ h]
  exact prune_two c ρ b hb kb

end ProtectedFork
end TranscendentalSyntax
