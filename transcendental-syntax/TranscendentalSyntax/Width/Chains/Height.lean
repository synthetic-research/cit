import TranscendentalSyntax.Width.Chains.Path

/-!
# Balanced height by truncation of principal realizations

Rather than inductively composing principal unifiers, truncate every
state of a realization at the maximal source height. Balanced rules
commute with this operation. Principality factors the truncated
endpoints through the original endpoints, proving their height bound.
-/

namespace TranscendentalSyntax
namespace ResourcePath

open ResourceOverlay ProtectedFork FiniteUnification

universe u
variable {Symbol : Type u}

/-- Cut pairs below the permitted depth, retaining all existing leaves. -/
def clip (c : Symbol) : Nat → Term Symbol → Term Symbol
  | 0, .pair _ _ => .symbol c
  | h+1, .pair a b => .pair (clip c h a) (clip c h b)
  | _, .var x => .var x
  | _, .symbol s => .symbol s

theorem height_clip (c : Symbol) (H : Nat) (t : Term Symbol) :
    height (clip c H t) ≤ H := by
  induction t generalizing H with
  | var x => cases H <;> simp [clip, height]
  | symbol s => cases H <;> simp [clip, height]
  | pair a b ih₁ ih₂ =>
    cases H with
    | zero => exact Nat.le_refl 0
    | succ H =>
      change 1 + max (height (clip c H a)) (height (clip c H b)) ≤ H+1
      have ha := ih₁ H
      have hb := ih₂ H
      have hm : max (height (clip c H a)) (height (clip c H b)) ≤ H :=
        by omega
      omega

theorem height_le_subst (ρ : Nat → Term Symbol) (t : Term Symbol) :
    height t ≤ height (t.subst ρ) := by
  induction t with
  | var _ => exact Nat.zero_le _
  | symbol _ => exact Nat.le_refl 0
  | pair a b ih₁ ih₂ =>
    change 1 + max (height a) (height b) ≤
      1 + max (height (a.subst ρ)) (height (b.subst ρ))
    have ha := Nat.le_trans ih₁ (Nat.le_max_left (height (a.subst ρ)) (height (b.subst ρ)))
    have hb := Nat.le_trans ih₂ (Nat.le_max_right (height (a.subst ρ)) (height (b.subst ρ)))
    have hm : max (height a) (height b) ≤
      max (height (a.subst ρ)) (height (b.subst ρ)) := by omega
    omega

/-- Each occurrence is at the absolute depth assigned to its variable.
For linear balanced flows the shared assignment is their variable-depth map. -/
def depthOK (δ : Nat → Nat) (d : Nat) : Term Symbol → Prop
  | .var x => δ x = d
  | .symbol _ => True
  | .pair a b => depthOK δ (d+1) a ∧ depthOK δ (d+1) b

/-- Truncating a substitution instance at absolute depth H is equivalent
to truncating each variable image at its own remaining depth budget. -/
theorem clip_subst (c : Symbol) (H : Nat) (δ : Nat → Nat)
    (ρ : Nat → Term Symbol) (t : Term Symbol) (d : Nat)
    (hd : depthOK δ d t) (hh : d + height t ≤ H) :
    clip c (H-d) (t.subst ρ) =
      t.subst (fun x => clip c (H-δ x) (ρ x)) := by
  induction t generalizing d with
  | var x =>
    change δ x = d at hd
    rw [Term.subst_var, Term.subst_var, hd]
  | symbol s =>
    cases he : H-d <;> rfl
  | pair a b ih₁ ih₂ =>
    obtain ⟨ha, hb⟩ := hd
    have hmaxa := Nat.le_max_left (height a) (height b)
    have hmaxb := Nat.le_max_right (height a) (height b)
    simp only [height] at hh
    have hha : d+1+height a ≤ H := by omega
    have hhb : d+1+height b ≤ H := by omega
    have he : H-d = (H-(d+1))+1 := by omega
    rw [he, Term.subst_pair, clip, Term.subst_pair, ih₁ (d+1) ha hha, ih₂ (d+1) hb hhb]

def balancedRule (H : Nat) (a b : Term Symbol) : Prop :=
  height a ≤ H ∧ height b ≤ H ∧
    ∃ δ : Nat → Nat, depthOK δ 0 a ∧ depthOK δ 0 b

theorem clip_step (H : Nat) (c : Symbol) (a b : Term Symbol)
    (h : balancedRule H a b) (ρ : Nat → Term Symbol) :
    ∃ σ : Nat → Term Symbol,
      clip c H (a.subst ρ) = a.subst σ ∧
      clip c H (b.subst ρ) = b.subst σ := by
  obtain ⟨ha, hb, δ, hda, hdb⟩ := h
  refine ⟨fun x => clip c (H-δ x) (ρ x), ?_, ?_⟩
  · simpa only [Nat.sub_zero] using clip_subst c H δ ρ a 0 hda (by omega)
  · simpa only [Nat.sub_zero] using clip_subst c H δ ρ b 0 hdb (by omega)

namespace Path

theorem allRules_mono (p : Path Symbol) {P Q : Term Symbol → Term Symbol → Prop}
    (h : ∀ a b, P a b → Q a b) (hp : p.allRules P) :
    p.allRules Q := by
  induction p with
  | one a b => exact h a b hp
  | cons a b p ih => exact ⟨h a b hp.1, ih hp.2⟩

/-- Height preservation for any principal unifier of a fresh balanced path,
without needing linearity, an iteration of binary products, or a cap. -/
theorem principal_height (p : Path Symbol) (hs : p.freshScopes)
    (H : Nat) (hp : p.allRules (balancedRule H))
    {μ : Nat → Term Symbol} (hm : Principal p.equations μ) (c : Symbol) :
    height (p.first.subst μ) ≤ H ∧ height (p.last.subst μ) ≤ H := by
  obtain ⟨θ, hf, hl⟩ := p.principal_map hs (balancedRule H) hp hm c
    (clip c H) (clip_step H c)
  constructor
  · have h := height_clip c H ((p.first.subst μ).subst fun _ => .symbol c)
    rw [hf] at h
    exact Nat.le_trans (height_le_subst θ _) h
  · have h := height_clip c H ((p.last.subst μ).subst fun _ => .symbol c)
    rw [hl] at h
    exact Nat.le_trans (height_le_subst θ _) h

/-- **Theorem "Polynomial residuals"** (Paper IV, RES-018),
with the weaker bound `(1 + 2m)(h + 1)^2 + m` (Paper IV's
`(1 + m)h(h + 1)/2 + m`, for flows of rank at most `2`, is proved in the second package,
`Contraction.Residuals.residual_nodes_le_polynomial`): the explicit size of both
principal endpoints is polynomial in the largest size and height of the
rules, independent of word length. -/
theorem principal_size (p : Path Symbol) (hs : p.freshScopes)
    (M H : Nat)
    (hp : p.allRules (fun a b => capTwoRule M a b ∧ balancedRule H a b))
    {μ : Nat → Term Symbol} (hm : Principal p.equations μ) (c : Symbol) :
    nodes (p.first.subst μ) ≤ (1+2*M)*((H+1)*(H+1))+M ∧
    nodes (p.last.subst μ) ≤ (1+2*M)*((H+1)*(H+1))+M := by
  have hcap := p.allRules_mono (fun _ _ h => h.1) hp
  have hbal := p.allRules_mono (fun _ _ h => h.2) hp
  obtain ⟨hf, hl⟩ := p.principal_height hs H hbal hm c
  exact p.principal_size_of_height hs M H hcap hm c c hf hl

end Path
end ResourcePath
end TranscendentalSyntax
