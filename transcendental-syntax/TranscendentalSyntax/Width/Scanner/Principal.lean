import TranscendentalSyntax.Width.Scanner.Size
import TranscendentalSyntax.Width.Chains.PathClosure

/-!
# Principal scanner endpoints

The exact public relation is a principal pair of patterns. Any
freshly scoped path realizing that relation has these endpoints up
to mutual substitution instances, independently of the unifier's
choice of variable names.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceOverlay ResourceClosure ResourcePath FiniteUnification

theorem fullTree_instance (h s : Nat) (F : T) (hf : Full h F) :
    ∃ ρ : Nat → T, (fullTree h s).subst ρ = F := by
  induction h generalizing s F with
  | zero => exact ⟨fun _ => F,rfl⟩
  | succ h ih =>
    cases F with
    | var _ => exact False.elim hf
    | symbol _ => exact False.elim hf
    | pair a b =>
      obtain ⟨ha,hb⟩ := hf
      obtain ⟨ρ,hρ⟩ := ih s a ha
      obtain ⟨σ,hσ⟩ := ih (s+2^h) b hb
      let τ : Nat → T := fun x => if x < s+2^h then ρ x else σ x
      have hL : (fullTree h s).subst τ = (fullTree h s).subst ρ := by
        apply Term.subst_congr_of_absent
        intro x hx
        have hc : countVar x (fullTree h s) ≠ 0 :=
          fun he => hx ((absent_iff_count_zero _ _).mpr he)
        rw [count_fullTree] at hc
        by_cases he : s ≤ x ∧ x < s+2^h
        · simp [τ,he.2]
        · simp [he] at hc
      have hR : (fullTree h (s+2^h)).subst τ = (fullTree h (s+2^h)).subst σ := by
        apply Term.subst_congr_of_absent
        intro x hx
        have hc : countVar x (fullTree h (s+2^h)) ≠ 0 :=
          fun he => hx ((absent_iff_count_zero _ _).mpr he)
        rw [count_fullTree] at hc
        by_cases he : s+2^h ≤ x ∧ x < s+2^h+2^h
        · have hn : ¬ x < s+2^h := by omega
          simp [τ,hn]
        · simp [he] at hc
      refine ⟨τ,?_⟩
      simp only [fullTree,Term.subst_pair,hL,hR,hρ,hσ]

def template (D : Nat) (q : Phase) : T :=
  record D 0 q (fullTree D 0) (.symbol .stop)

/-- The flow `E_fine` of Paper IV, Section 3.3: the entry record of a full
tree of depth `D` with distinct variables at its leaves, to the exit record
of the same tree. It is the residual of the scanner (Theorem 3.3) and of
the split scanner (Proposition 3.8). -/
def fineFlow (D : Nat) : ResourceInteraction.Flow Sym :=
  ⟨.a,.b,template D .enter,template D .done⟩

theorem template_holes (D : Nat) (q : Phase) : holes (template D q) = 2^D := by
  rw [← measure_ones 0]
  simp only [template,measure_record,ResourceClosure.measure,Nat.add_zero]
  rw [measure_ones,holes_fullTree]

theorem template_linear (D : Nat) (q : Phase) : Linear (template D q) := by
  apply (linear_iff_count _).mpr
  intro x
  rw [countVar_measure x 0]
  simp only [template,measure_record,ResourceClosure.measure,Nat.add_zero]
  rw [← countVar_measure]
  exact (linear_iff_count _).mp (linear_fullTree D 0) x

/-- The exact word relation identifies every principal choice with the
same independent-variable template, on both endpoints simultaneously. -/
theorem principal_template (D : Nat) (p : Path Sym) (hs : p.freshScopes)
    (hrel : ∀ x y, p.realizes x y ↔ Run (publicWord D) x y)
    {μ : Nat → T} (hm : Principal p.equations μ) :
    ∃ ρ θ : Nat → T,
      (template D .enter).subst ρ = p.first.subst μ ∧
      (template D .done).subst ρ = p.last.subst μ ∧
      (p.first.subst μ).subst θ = template D .enter ∧
      (p.last.subst μ).subst θ = template D .done := by
  have hr := (hrel _ _).mp (p.realizes_of_solves μ hm.1)
  obtain ⟨F,hF,hx,hy⟩ := (public_exact D _ _).mp hr
  obtain ⟨ρ,hρ⟩ := fullTree_instance D 0 F hF
  have hsym := (hrel _ _).mpr (public_symbolic D)
  obtain ⟨ν,hn,hf,hl⟩ := p.solves_of_realizes hs hsym
  obtain ⟨θ,hθf,hθl⟩ := p.endpoint_factor hm hn
  refine ⟨ρ,θ,?_,?_,hθf.symm.trans hf,hθl.symm.trans hl⟩
  · rw [template,subst_record,hρ,Term.subst_symbol]
    exact hx.symm
  · rw [template,subst_record,hρ,Term.subst_symbol]
    exact hy.symm

theorem principal_template_counts (D : Nat) (p : Path Sym) (hs : p.freshScopes)
    (hrel : ∀ x y, p.realizes x y ↔ Run (publicWord D) x y)
    {μ : Nat → T} (hm : Principal p.equations μ) :
    holes (p.first.subst μ) = 2^D ∧ holes (p.last.subst μ) = 2^D ∧
      Linear (p.first.subst μ) ∧ Linear (p.last.subst μ) := by
  obtain ⟨ρ,θ,hf,hl,h'f,h'l⟩ := principal_template D p hs hrel hm
  exact ⟨(holes_eq_of_instances ρ θ hf h'f).symm.trans (template_holes D .enter),
    (holes_eq_of_instances ρ θ hl h'l).symm.trans (template_holes D .done),
    linear_of_mutual ρ θ hf h'f (template_linear D .enter),
    linear_of_mutual ρ θ hl h'l (template_linear D .done)⟩

end ResourceScanner
end TranscendentalSyntax
