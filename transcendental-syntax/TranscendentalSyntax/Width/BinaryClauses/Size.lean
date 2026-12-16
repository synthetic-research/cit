import TranscendentalSyntax.Width.BinaryClauses.Execution

/-!
# Polynomial bounds for actual execution resolvents

Slot renaming preserves the source size, height, variable multiplicity
and depth consistency hypotheses of the principal-path theorem.
-/
namespace TranscendentalSyntax
namespace ResourceInteraction

open ResourcePath ResourceOverlay ProtectedFork FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}
variable {F : ι → Flow Symbol} {δ : Interaction ι} {A : Symbol → Prop}

theorem nodes_rename (f : Nat → Nat) (t : Term Symbol) :
    nodes (t.rename f) = nodes t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    change 1 + nodes (a.rename f) + nodes (b.rename f) = 1 + nodes a + nodes b
    rw [ih₁,ih₂]

theorem height_rename (f : Nat → Nat) (t : Term Symbol) :
    height (t.rename f) = height t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    change 1 + max (height (a.rename f)) (height (b.rename f)) = 1 + max (height a) (height b)
    rw [ih₁,ih₂]

theorem holes_rename (f : Nat → Nat) (t : Term Symbol) :
    holes (t.rename f) = holes t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    change holes (a.rename f) + holes (b.rename f) = holes a + holes b
    rw [ih₁,ih₂]

theorem occurrences_rename (f : Nat → Nat) (t : Term Symbol) :
    occurrences (t.rename f) = (occurrences t).map f := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    change occurrences (a.rename f) ++ occurrences (b.rename f) =
      (occurrences a ++ occurrences b).map f
    rw [ih₁,ih₂,List.map_append]

theorem depthOK_rename (f δ₁ δ₂ : Nat → Nat) (he : ∀ x, δ₂ (f x) = δ₁ x)
    (d : Nat) (t : Term Symbol) (h : depthOK δ₁ d t) :
    depthOK δ₂ d (t.rename f) := by
  induction t generalizing d with
  | var x =>
    change δ₂ (f x) = d
    rw [he]
    exact h
  | symbol _ => trivial
  | pair a b ih₁ ih₂ =>
    exact ⟨ih₁ _ h.1,ih₂ _ h.2⟩

theorem size_rule_rename (n M H : Nat) {a b : Term Symbol}
    (h : Path.capTwoRule M a b ∧ balancedRule H a b) :
    Path.capTwoRule M (a.rename (slot n)) (b.rename (slot n)) ∧
      balancedRule H (a.rename (slot n)) (b.rename (slot n)) := by
  obtain ⟨⟨ha,hb,hca,hcb,hperm⟩,hha,hhb,depth,hda,hdb⟩ := h
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rwa [nodes_rename]
  · rwa [nodes_rename]
  · rwa [holes_rename]
  · rwa [holes_rename]
  · rw [occurrences_rename,occurrences_rename]
    exact hperm.map _
  · rwa [height_rename]
  · rwa [height_rename]
  · let depth' := fun z => depth ((unslot z).map Prod.snd |>.getD 0)
    have he : ∀ x, depth' (slot n x) = depth x := by
      intro x
      simp [depth']
    exact ⟨depth',depthOK_rename _ _ _ he 0 a hda,depthOK_rename _ _ _ he 0 b hdb⟩

theorem read_size_rules {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (M H : Nat)
    (hF : ∀ i, Path.capTwoRule M (F i).left (F i).right ∧ balancedRule H (F i).left (F i).right) :
    (readPath (leftArg F δ) (rightArg F δ) x 0 d).allRules
      (fun a b => Path.capTwoRule M a b ∧ balancedRule H a b) := by
  apply read_allRules
  intro j _ hj
  have hj' := h.1.1 j (by omega)
  rw [leftArg_eq (List.getElem?_eq_getElem hj'),rightArg_eq (List.getElem?_eq_getElem hj')]
  exact size_rule_rename (x j) M H (hF δ.instances[x j])

theorem ordered_principal_size {d : Nat} {x : Nat → Nat}
    (h : Order δ d x) (ha : δ.Admissible (programme F) A)
    (hc : ¬ Edge δ (x d) (x 0)) (M H : Nat)
    (hF : ∀ i, Path.capTwoRule M (F i).left (F i).right ∧ balancedRule H (F i).left (F i).right)
    {μ : Nat → Term Symbol} (hm : Principal (δ.equations (programme F)) μ) (c : Symbol) :
    nodes ((leftArg F δ (x 0)).subst μ) ≤ (1+2*M)*((H+1)*(H+1))+M ∧
    nodes ((rightArg F δ (x d)).subst μ) ≤ (1+2*M)*((H+1)*(H+1))+M := by
  have he := (readPath (leftArg F δ) (rightArg F δ) x 0 d).principal_size
    (read_interaction_fresh h) M H (read_size_rules h M H hF)
    (read_principal h ha hc hm) c
  simpa only [read_first,read_last,Nat.zero_add] using he

/-- Every actual resolvent is empty or has exactly two signed literals
whose arguments obey the polynomial bound. -/
def SizedClause (B : Nat) (C : Clause Symbol) : Prop :=
  C = [] ∨ ∃ a b : Literal Symbol, a.sign = .neg ∧ b.sign = .pos ∧
    nodes a.arg ≤ B ∧ nodes b.arg ≤ B ∧ C.Perm [.literal a,.literal b]

theorem accepted_size [DecidableEq Symbol] (M H : Nat)
    (hF : ∀ i, Path.capTwoRule M (F i).left (F i).right ∧ balancedRule H (F i).left (F i).right)
    (c : Symbol) (h : δ.Accepted (programme F) A .closed) :
    SizedClause ((1+2*M)*((H+1)*(H+1))+M) (δ.resolvent (programme F)) := by
  obtain ⟨d,x,ho⟩ := order_exists h.admissible
  obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp h.solvable
  rw [Interaction.resolvent,hμ,Option.getD_some]
  by_cases hc : Edge δ (x d) (x 0)
  · exact Or.inl (cycle_resolventWith ho h.admissible hc μ)
  · obtain ⟨a,b,ha,hb,harg,hbr,hp⟩ := open_resolventWith_perm ho h.admissible hc μ
    obtain ⟨hs,ht⟩ := ordered_principal_size ho h.admissible hc M H hF (Interaction.unifier_principal hμ) c
    exact Or.inr ⟨a,b,ha,hb,by rwa [harg],by rwa [hbr],hp⟩

theorem execution_size [DecidableEq Symbol] (M H : Nat)
    (hF : ∀ i, Path.capTwoRule M (F i).left (F i).right ∧ balancedRule H (F i).left (F i).right)
    (c : Symbol) (κ : Execution (programme F) A .closed) :
    SizedClause ((1+2*M)*((H+1)*(H+1))+M) (Execution.resolvent (programme F) A .closed κ) :=
  accepted_size M H hF c (Execution.rep_accepted (programme F) A .closed κ)

end ResourceInteraction
end TranscendentalSyntax
