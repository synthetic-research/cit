import TranscendentalSyntax.Width.Scanner.Potential
import TranscendentalSyntax.Width.Scanner.Observational

/-!
# The scanner has no hidden cycle

Paper IV, proof of Theorem 3.3 (*The scanner*, RES-013), paragraph "Part (2):
the class": "A cycle links all its literals, so it uses only the flows down,
up and leaf, whose literals are on `e`. A unifier of its equations [...] would
turn it into a run that returns to its first term, and there is no such run."
The hidden symbol `e` of the paper is `Sym.p` here.

`no_hidden_cycle`: for every interaction of the scanner that is admissible on
`{p}` and solvable, and every order of its instances (`Order`), the last
instance is not linked back to the first. Along a closing edge every
instance would have both literals linked on `p`, so each would be an
instance of a flow down, up or leaf, and the potential of
`Width/Scanner/Potential.lean`, evaluated on the terms of any solution,
would drop by one at every step around the cycle. No groundness, no
completeness and no well-formed initial state are assumed.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceInteraction FiniteUnification

/-- An edge of an admissible interaction of the scanner joins the positive
literal of one instance to the negative literal of the next on the hidden
symbol `p`, and a solution equates the two arguments. -/
theorem edge_values {D : Nat} {δ : Interaction (Source D)} {i j : Nat}
    (ha : δ.Admissible (programme Subtype.val) selected)
    (he : Edge δ i j) (ρ : Nat → T) (hs : Solves (δ.equations (programme Subtype.val)) ρ) :
    (readFlow δ i).output = (readFlow δ j).input ∧ (readFlow δ i).output = .p ∧
      (rightArg Subtype.val δ i).subst ρ = (leftArg Subtype.val δ j).subst ρ := by
  have hb := edge_bound ha he
  have hpos := readFlow_pos hb.1
  have hneg := readFlow_neg hb.2
  have h₁ := argument_rightArg (F := Subtype.val) hb.1
  have h₂ := argument_leftArg (F := Subtype.val) hb.2
  rcases he with he | he
  · obtain ⟨a₀,b₀,ha',hb',hsel,hc⟩ := ha.complementary _ he
    have he₁ := Option.some.inj (ha'.symm.trans hpos)
    have he₂ := Option.some.inj (hb'.symm.trans hneg)
    subst a₀
    subst b₀
    exact ⟨hc.2.1,hsel,hs _ (Interaction.mem_equations_of_mem_links he h₁ h₂)⟩
  · obtain ⟨a₀,b₀,ha',hb',hsel,hc⟩ := ha.complementary _ he
    have he₁ := Option.some.inj (ha'.symm.trans hneg)
    have he₂ := Option.some.inj (hb'.symm.trans hpos)
    subst a₀
    subst b₀
    have hsel' : (readFlow δ j).input = .p := hsel
    exact ⟨hc.2.1.symm,hc.2.1.symm.trans hsel',
      (hs _ (Interaction.mem_equations_of_mem_links he h₂ h₁)).symm⟩

/-- **The scanner has no hidden cycle** (Paper IV, Theorem 3.3(2), the
absence of hidden cycles): an interaction of the scanner that is admissible
on `{p}` and solvable has no closing edge in any order of its instances. -/
theorem no_hidden_cycle {D d : Nat} {δ : Interaction (Source D)} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Admissible (programme Subtype.val) selected)
    (hsol : δ.Solvable (programme Subtype.val)) :
    ¬ Edge δ (x d) (x 0) := by
  intro hc
  obtain ⟨ρ,hρ⟩ := hsol
  let f := fun j => readFlow δ (x j)
  let l := fun j => (leftArg Subtype.val δ (x j)).subst ρ
  let r := fun j => (rightArg Subtype.val δ (x j)).subst ρ
  have hb : ∀ j ≤ d, x j < δ.instances.length := ho.1.1
  have hstep : ∀ j ≤ d, Step (f j) (l j) (r j) := by
    intro j hj
    refine ⟨fun z => ρ (slot (x j) z),?_,?_⟩
    · change (readFlow δ (x j)).left.subst _ = (leftArg Subtype.val δ (x j)).subst ρ
      rw [readFlow_left (hb j hj),Term.subst_rename]
    · change (readFlow δ (x j)).right.subst _ = (rightArg Subtype.val δ (x j)).subst ρ
      rw [readFlow_right (hb j hj),Term.subst_rename]
  have hlink : ∀ i j, Edge δ (x i) (x j) →
      (f i).output = (f j).input ∧ (f i).output = .p ∧ r i = l j :=
    fun i j he => edge_values ha he ρ hρ
  have hclose := hlink d 0 hc
  have hnext : ∀ j < d, (f j).output = (f (j+1)).input ∧ (f j).output = .p ∧ r j = l (j+1) :=
    fun j hj => hlink j (j+1) (ho.1.2.2 j hj)
  have hout : ∀ j ≤ d, (f j).output = .p := by
    intro j hj
    by_cases he : j = d
    · subst j
      exact hclose.2.1
    · exact (hnext j (by omega)).2.1
  have hin : ∀ j ≤ d, (f j).input = .p := by
    intro j hj
    cases j with
    | zero => rw [← hclose.1]; exact hclose.2.1
    | succ j =>
      have he := hnext j (by omega)
      rw [← he.1]
      exact he.2.1
  have hdesc : ∀ j ≤ d, potential D (r j) < potential D (l j) :=
    fun j hj => original_descent D _ (readFlow_mem (hb j hj)) (hin j hj) (hout j hj) _ _
      (hstep j hj)
  have hle : ∀ j ≤ d, potential D (l j) ≤ potential D (l 0) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.le_refl _
    | succ j ih =>
      intro hj
      have h := hdesc j (by omega)
      rw [(hnext j (by omega)).2.2] at h
      exact Nat.le_trans (Nat.le_of_lt h) (ih (by omega))
  have h := hdesc d (Nat.le_refl _)
  rw [hclose.2.2] at h
  exact Nat.not_lt_of_ge (hle d (Nat.le_refl _)) h

end ResourceScanner
end TranscendentalSyntax
