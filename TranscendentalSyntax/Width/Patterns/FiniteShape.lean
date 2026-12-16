import TranscendentalSyntax.Width.Patterns.FinitePatterns

/-!
# Bounded residuals use only source constants and ports

Both ends of every equation are scoped source arguments.
Principality excludes invented constants even for infinite symbol
types. The finite symbol list is an explicit source bound.
-/
namespace TranscendentalSyntax
namespace ResourceInteraction

open ResourceAlphabet GroundBasis ResourceOverlay FiniteUnification
universe u v
variable {ι : Type u} {Symbol : Type v}
variable {F : ι → Flow Symbol} {δ : Interaction ι} {A : Symbol → Prop}

def SourceOver (F : ι → Flow Symbol) (S : List Symbol) : Prop :=
  ∀ i, (F i).input ∈ S ∧ (F i).output ∈ S ∧ Over S (F i).left ∧ Over S (F i).right

theorem argument_over (S : List Symbol) (hF : SourceOver F S)
    {o : Occurrence} {t : Term Symbol} (ht : δ.argument (programme F) o = some t) :
    Over S t := by
  obtain ⟨a,ha,rfl⟩ := Interaction.argument_eq_some.mp ht
  intro z hz
  rw [symbols_rename] at hz
  obtain ⟨i,_,hk⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp ha)
  rcases o with ⟨n,k⟩
  rcases k with _ | _ | k
  · simp [programme,Flow.clause] at hk
    rw [← hk] at hz
    exact (hF i).2.2.1 z hz
  · simp [programme,Flow.clause] at hk
    rw [← hk] at hz
    exact (hF i).2.2.2 z hz
  · simp [programme,Flow.clause] at hk

theorem equations_over (S : List Symbol) (hF : SourceOver F S)
    (e : Equation Symbol) (he : e ∈ δ.equations (programme F)) :
    Over S e.1 ∧ Over S e.2 := by
  obtain ⟨l,_,h₁,h₂⟩ := Interaction.mem_equations.mp he
  exact ⟨argument_over S hF h₁,argument_over S hF h₂⟩

def FiniteShape (S : List Symbol) (B : Nat) (C : Clause Symbol) : Prop :=
  C = [] ∨ ∃ a b : Literal Symbol, a.sign = .neg ∧ b.sign = .pos ∧
    a.symbol ∈ S ∧ b.symbol ∈ S ∧ Over S a.arg ∧ Over S b.arg ∧
    nodes a.arg ≤ B ∧ nodes b.arg ≤ B ∧ C.Perm [.literal a,.literal b]

theorem accepted_finite_shape [DecidableEq Symbol] (S : List Symbol) (c : Symbol)
    (hc : c ∈ S) (hF : SourceOver F S) (M H : Nat)
    (hsize : ∀ i, ResourcePath.Path.capTwoRule M (F i).left (F i).right ∧
      ResourcePath.balancedRule H (F i).left (F i).right)
    (ha : δ.Accepted (programme F) A .closed) :
    FiniteShape S ((1+2*M)*((H+1)*(H+1))+M) (δ.resolvent (programme F)) := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
  rw [Interaction.resolvent,hμ,Option.getD_some]
  by_cases he : Edge δ (x d) (x 0)
  · exact Or.inl (cycle_resolventWith ho ha.admissible he μ)
  · have h₀ := ho.1.1 0 (Nat.zero_le _)
    have hd := ho.1.1 d (Nat.le_refl _)
    have hp := open_resolventWith_ports ho ha.admissible he μ
    have hm := Interaction.unifier_principal hμ
    obtain ⟨hleft,hright⟩ := ordered_principal_size ho ha.admissible he M H hsize hm c
    have hl := argument_over S hF (argument_leftArg (F := F) h₀)
    have hr := argument_over S hF (argument_rightArg (F := F) hd)
    exact Or.inr ⟨_,_,rfl,rfl,(hF (δ.instances[x 0]'h₀)).1,
      (hF (δ.instances[x d]'hd)).2.1,
      principal_over S c hc _ μ hm (equations_over S hF) _ hl,
      principal_over S c hc _ μ hm (equations_over S hF) _ hr,
      hleft,hright,hp⟩

end ResourceInteraction
end TranscendentalSyntax
