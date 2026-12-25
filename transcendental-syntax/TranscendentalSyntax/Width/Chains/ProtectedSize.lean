import TranscendentalSyntax.Width.Chains.ProtectedPruning

/-!
# Polynomial size of trees without incomparable forks

The count of large nodes is linear in height for fork-free trees, and
quadratic when all forks lie on a chain. This is Lemma 3.6(2) and (3)
of Paper IV (Resources) at e2082f50 (RES-016), with the weaker bound
`(1 + 2m)(h + 1)^2 + m`, on the existing term syntax.
-/

namespace TranscendentalSyntax
namespace ProtectedFork

open ResourceOverlay

universe u
variable {Symbol : Type u}

/-- There are no two incomparable forks. -/
def NoIncomparable (M : Nat) : Term Symbol → Prop
  | .pair a b => NoIncomparable M a ∧ NoIncomparable M b ∧
      (hasFork M a = false ∨ hasFork M b = false)
  | _ => True

theorem nodes_prune_le (M : Nat) (c : Symbol) (e : Bool) (t : Term Symbol) :
    nodes (prune M c e t) ≤ nodes t := by
  induction t generalizing e with
  | var _ => exact Nat.le_refl 1
  | symbol _ => exact Nat.le_refl 1
  | pair a b ih₁ ih₂ =>
    rw [prune]
    split
    · simp only [nodes]
      omega
    · have ha := ih₁ (e || hasFork M b)
      have hb := ih₂ (e || hasFork M a)
      simp only [nodes]
      omega

/-- With an outside witness, pruning removes every fork. -/
theorem prune_true_no_fork (M : Nat) (c : Symbol) (t : Term Symbol) :
    hasFork M (prune M c true t) = false := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    cases hr : rootFork M (.pair a b) with
    | true => simp [prune, hr, hasFork]
    | false =>
      have hp : rootFork M (.pair (prune M c true a) (prune M c true b)) = false := by
        cases hn : rootFork M (.pair (prune M c true a) (prune M c true b)) with
        | false => rfl
        | true =>
          simp only [rootFork, decide_eq_true_eq] at hn
          have ha := nodes_prune_le M c true a
          have hb := nodes_prune_le M c true b
          have hbad : rootFork M (.pair a b) = true := by
            simp only [rootFork, decide_eq_true_eq]
            exact ⟨by omega, by omega⟩
          rw [hr] at hbad
          cases hbad
      rw [prune, hr]
      change hasFork M (Term.pair (prune M c true a) (prune M c true b)) = false
      simp [hasFork, hp, ih₁, ih₂]

/-- Pruning removes all incomparable fork pairs, regardless of the
initial outside flag. -/
theorem prune_no_incomparable (M : Nat) (c : Symbol) (e : Bool) (t : Term Symbol) :
    NoIncomparable M (prune M c e t) := by
  induction t generalizing e with
  | var _ => trivial
  | symbol _ => trivial
  | pair a b ih₁ ih₂ =>
    rw [prune]
    split
    · trivial
    · refine ⟨ih₁ _, ih₂ _, ?_⟩
      cases ha : hasFork M a with
      | false =>
        left
        rw [prune_no_fork M c _ a ha, ha]
      | true =>
        cases hb : hasFork M b with
        | false =>
          right
          rw [prune_no_fork M c _ b hb, hb]
        | true =>
          left
          rw [Bool.or_true]
          exact prune_true_no_fork M c a

/- The generic term height is defined in Terms/Size.lean,
   in the same namespace. It does not depend on pruning.
   Subsequent bounds on the height belong here.
-/

/-- Number of nodes in the prefix-closed skeleton of large subtrees. -/
def largeCount (M : Nat) (t : Term Symbol) : Nat :=
  if nodes t ≤ M then 0 else
    match t with
    | .pair a b => 1 + largeCount M a + largeCount M b
    | _ => 1

theorem largeCount_small {M : Nat} {t : Term Symbol} (h : nodes t ≤ M) :
    largeCount M t = 0 := by
  cases t <;> simp_all [largeCount]

/-- Each small attachment contributes at most M nodes. -/
theorem nodes_le_largeCount (M : Nat) (t : Term Symbol) :
    nodes t ≤ (1 + 2 * M) * largeCount M t + M := by
  induction t with
  | var _ =>
    by_cases h : 1 ≤ M
    · simp [nodes, largeCount, h]
    · simp [nodes, largeCount, h]
      omega
  | symbol _ =>
    by_cases h : 1 ≤ M
    · simp [nodes, largeCount, h]
    · simp [nodes, largeCount, h]
      omega
  | pair a b ih₁ ih₂ =>
    by_cases h : nodes (.pair a b) ≤ M
    · rw [largeCount_small h]
      simpa using h
    · rw [largeCount, ite_eq_right h]
      change 1 + nodes a + nodes b ≤
        (1 + 2 * M) * (1 + largeCount M a + largeCount M b) + M
      simp only [Nat.mul_add, Nat.mul_one]
      omega

private theorem fork_free_children {M : Nat} {a b : Term Symbol}
    (h : hasFork M (.pair a b) = false) :
    hasFork M a = false ∧ hasFork M b = false ∧
      (nodes a ≤ M ∨ nodes b ≤ M) := by
  have hh : rootFork M (.pair a b) = false ∧ hasFork M a = false ∧ hasFork M b = false := by
    change (rootFork M (.pair a b) || hasFork M a || hasFork M b) = false at h
    cases hr : rootFork M (.pair a b) <;> cases ha : hasFork M a <;>
      cases hb : hasFork M b <;> simp_all
  refine ⟨hh.2.1, hh.2.2, ?_⟩
  by_cases ha : nodes a ≤ M
  · exact Or.inl ha
  · right
    by_cases hb : nodes b ≤ M
    · exact hb
    · have he : rootFork M (.pair a b) = true := by
        simp only [rootFork, decide_eq_true_eq]
        exact ⟨by omega, by omega⟩
      rw [hh.1] at he
      cases he

/-- The large-node skeleton of a fork-free tree is a chain. -/
theorem largeCount_chain (M : Nat) (t : Term Symbol)
    (h : hasFork M t = false) : largeCount M t ≤ height t + 1 := by
  induction t with
  | var _ => simp [largeCount, height]; split <;> omega
  | symbol _ => simp [largeCount, height]; split <;> omega
  | pair a b ih₁ ih₂ =>
    obtain ⟨ha, hb, hsmall⟩ := fork_free_children h
    by_cases hs : nodes (.pair a b) ≤ M
    · rw [largeCount_small hs]
      omega
    · rw [largeCount, ite_eq_right hs]
      simp only [height]
      have hla := ih₁ ha
      have hlb := ih₂ hb
      rcases hsmall with hsmall | hsmall
      · rw [largeCount_small hsmall]
        have hmax := Nat.le_max_right (height a) (height b)
        omega
      · rw [largeCount_small hsmall]
        have hmax := Nat.le_max_left (height a) (height b)
        omega

private theorem square_step (H : Nat) :
    1 + (H + 1) + (H + 1) * (H + 1) ≤ (H + 2) * (H + 2) := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- If forks are comparable, all branching in the large-node skeleton
lies on a chain, and the off-chain parts are chains. -/
theorem largeCount_square (M H : Nat) (t : Term Symbol)
    (hh : height t ≤ H) (hf : NoIncomparable M t) :
    largeCount M t ≤ (H + 1) * (H + 1) := by
  induction H generalizing t with
  | zero =>
    cases t with
    | var _ => simp [largeCount]; split <;> omega
    | symbol _ => simp [largeCount]; split <;> omega
    | pair a b =>
      simp only [height] at hh
      omega
  | succ H ih =>
    have hpos : 1 ≤ (H + 1 + 1) * (H + 1 + 1) := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    cases t with
    | var _ => simp only [largeCount]; split <;> omega
    | symbol _ => simp only [largeCount]; split <;> omega
    | pair a b =>
      have hha : height a ≤ H := by
        have hmax := Nat.le_max_left (height a) (height b)
        simp only [height] at hh
        omega
      have hhb : height b ≤ H := by
        have hmax := Nat.le_max_right (height a) (height b)
        simp only [height] at hh
        omega
      by_cases hs : nodes (.pair a b) ≤ M
      · rw [largeCount_small hs]
        omega
      · rw [largeCount, ite_eq_right hs]
        change 1 + largeCount M a + largeCount M b ≤ (H + 2) * (H + 2)
        obtain ⟨hfa, hfb, hc⟩ := hf
        have hstep := square_step H
        rcases hc with hc | hc
        · have h₁ := largeCount_chain M a hc
          have h₂ := ih b hhb hfb
          omega
        · have h₁ := ih a hha hfa
          have h₂ := largeCount_chain M b hc
          omega

/-- **Lemma 3.6(3)** (RES-016), with the weaker bound
`(1 + 2m)(h + 1)^2 + m`: the size of a term of height at most `h` whose
forks lie on one chain. -/
theorem nodes_le_polynomial (M H : Nat) (t : Term Symbol)
    (hh : height t ≤ H) (hf : NoIncomparable M t) :
    nodes t ≤ (1 + 2 * M) * ((H + 1) * (H + 1)) + M := by
  exact Nat.le_trans (nodes_le_largeCount M t)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (largeCount_square M H t hh hf)) _)

/-- Substituting a constant for every variable preserves explicit size. -/
theorem nodes_ground (d : Symbol) (t : Term Symbol) :
    nodes (t.subst fun _ => .symbol d) = nodes t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair _ _ ih₁ ih₂ => simp only [Term.subst_pair, nodes, ih₁, ih₂]

/-- Constant grounding also preserves height. -/
theorem height_ground (d : Symbol) (t : Term Symbol) :
    height (t.subst fun _ => .symbol d) = height t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair _ _ ih₁ ih₂ => simp only [Term.subst_pair, height, ih₁, ih₂]

/-- If the pruning of a constant-grounded pattern is still an instance
of that pattern, pruning did not change the grounded pattern. -/
theorem prune_ground_fixed (M : Nat) (c d : Symbol) (e : Bool) (t : Term Symbol)
    (ρ : Nat → Term Symbol)
    (h : prune M c e (t.subst fun _ => .symbol d) = t.subst ρ) :
    prune M c e (t.subst fun _ => .symbol d) = t.subst (fun _ => .symbol d) := by
  induction t generalizing e with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    simp only [Term.subst_pair] at h ⊢
    rw [prune] at h ⊢
    split at h
    · cases h
    · rename_i hn
      rw [ite_eq_right hn]
      simp only [Term.pair.injEq] at h ⊢
      exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩

/-- The endpoint step of the proof of **Theorem "Polynomial residuals"** (RES-018): once
principal factorization (Lemma "Maps that commute with the steps", RES-017) provides
a substitution witnessing the pruned endpoint, the polynomial bound
follows without reasoning about individual tree addresses. -/
theorem endpoint_bound (M H : Nat) (c d : Symbol) (t : Term Symbol)
    (hh : height t ≤ H) (ρ : Nat → Term Symbol)
    (h : prune M c false (t.subst fun _ => .symbol d) = t.subst ρ) :
    nodes t ≤ (1 + 2 * M) * ((H + 1) * (H + 1)) + M := by
  have he := prune_ground_fixed M c d false t ρ h
  have hf := prune_no_incomparable M c false (t.subst fun _ => .symbol d)
  rw [he] at hf
  have hb := nodes_le_polynomial M H (t.subst fun _ => .symbol d)
    (by rw [height_ground]; exact hh) hf
  rwa [nodes_ground] at hb

end ProtectedFork
end TranscendentalSyntax
