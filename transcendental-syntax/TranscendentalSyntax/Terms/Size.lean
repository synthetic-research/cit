import TranscendentalSyntax.Terms.Term

/-!
# The size of a term

Two counts of a term: its nodes (`nodes`), and its variable occurrences, with multiplicity
(`holes`). Substitution never decreases the number of nodes (`nodes_le_subst`). When it keeps the
number of nodes, it does not increase the number of variable occurrences
(`holes_le_of_nodes_eq`). So two terms that are instances of each other have as many variable
occurrences (`holes_eq_of_instances`).

These declarations keep the namespace `ResourceOverlay` of the module they come from,
`Width/Chains/Overlay.lean`, until the names of the library are revised.
-/

namespace TranscendentalSyntax
namespace ResourceOverlay

universe u

variable {Symbol : Type u}

/-- Count variable leaves, with multiplicity. -/
def holes : Term Symbol → Nat
  | .var _ => 1
  | .symbol _ => 0
  | .pair a b => holes a + holes b

/-- Number of nodes, including constants and variables. -/
def nodes : Term Symbol → Nat
  | .var _ => 1
  | .symbol _ => 1
  | .pair a b => 1 + nodes a + nodes b

theorem nodes_pos (t : Term Symbol) : 0 < nodes t := by
  cases t <;> simp [nodes]
  omega

theorem nodes_le_subst (ρ : Nat → Term Symbol) (t : Term Symbol) :
    nodes t ≤ nodes (t.subst ρ) := by
  induction t with
  | var x => exact nodes_pos (ρ x)
  | symbol _ => exact Nat.le_refl 1
  | pair _ _ ih₁ ih₂ =>
    simp only [nodes, Term.subst_pair]
    omega

/-- If substitution does not increase size, it cannot increase the
number of variable occurrences. -/
theorem holes_le_of_nodes_eq (ρ : Nat → Term Symbol) (t : Term Symbol)
    (h : nodes t = nodes (t.subst ρ)) : holes (t.subst ρ) ≤ holes t := by
  induction t with
  | var x =>
    cases he : ρ x with
    | var _ => simp [holes, Term.subst_var, he]
    | symbol _ => simp [holes, Term.subst_var, he]
    | pair a b =>
      simp only [nodes, Term.subst_var, he] at h
      have ha := nodes_pos a
      have hb := nodes_pos b
      omega
  | symbol _ => exact Nat.le_refl 0
  | pair a b ih₁ ih₂ =>
    simp only [nodes, Term.subst_pair] at h
    have ha := nodes_le_subst ρ a
    have hb := nodes_le_subst ρ b
    have ea : nodes a = nodes (a.subst ρ) := by omega
    have eb : nodes b = nodes (b.subst ρ) := by omega
    exact Nat.add_le_add (ih₁ ea) (ih₂ eb)

/-- Mutual substitution instances have equal occurrence counts. -/
theorem holes_eq_of_instances {a b : Term Symbol} (ρ σ : Nat → Term Symbol)
    (hab : a.subst ρ = b) (hba : b.subst σ = a) : holes a = holes b := by
  have ha := nodes_le_subst ρ a
  have hb := nodes_le_subst σ b
  rw [hab] at ha
  rw [hba] at hb
  have hn := Nat.le_antisymm ha hb
  have h₁ := holes_le_of_nodes_eq ρ a (by rw [hab]; exact hn)
  have h₂ := holes_le_of_nodes_eq σ b (by rw [hba]; exact hn.symm)
  rw [hab] at h₁
  rw [hba] at h₂
  exact Nat.le_antisymm h₂ h₁

end ResourceOverlay
namespace ProtectedFork

universe v
variable {Symbol : Type v}

/-- Height in edges; leaves have height zero. -/
def height : Term Symbol → Nat
  | .pair a b => 1 + max (height a) (height b)
  | _ => 0

end ProtectedFork
end TranscendentalSyntax
