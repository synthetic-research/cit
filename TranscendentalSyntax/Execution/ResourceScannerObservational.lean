import TranscendentalSyntax.Execution.ResourceScannerUnique
import TranscendentalSyntax.Execution.ResourceScannerAccepted
import TranscendentalSyntax.Execution.ResourceRepresentation

/-!
# All actual open scanner interactions have the public word

Read the exhaustive directed order of an accepted interaction.
The actual joint solution supplies each local step, and
complementarity supplies the adjacent port equalities.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceInteraction ResourcePath FiniteUnification ResourceOverlay ResourceRepresentation

def wordFrom (f : Nat → Flow Sym) (s : Nat) : Nat → List (Flow Sym)
  | 0 => [f s]
  | d+1 => f s :: wordFrom f (s+1) d

theorem wordFrom_mem (f : Nat → Flow Sym) (s d : Nat) (g : Flow Sym)
    (h : g ∈ wordFrom f s d) : ∃ j, s ≤ j ∧ j ≤ s+d ∧ g = f j := by
  induction d generalizing s with
  | zero =>
    have he : g = f s := List.mem_singleton.mp h
    exact ⟨s,by omega,by omega,he⟩
  | succ d ih =>
    rcases List.mem_cons.mp h with he | ht
    · exact ⟨s,by omega,by omega,he⟩
    · obtain ⟨j,hj,hjd,he⟩ := ih (s+1) ht
      exact ⟨j,by omega,by omega,he⟩

theorem wordFrom_run (f : Nat → Flow Sym) (l r : Nat → T) (s d : Nat)
    (hstep : ∀ j, s ≤ j → j ≤ s+d → Step (f j) (l j) (r j))
    (hlink : ∀ j, s ≤ j → j < s+d → (f j).output = (f (j+1)).input ∧ r j = l (j+1)) :
    PortRun (wordFrom f s d) (f s).input (l s) (f (s+d)).output (r (s+d)) := by
  induction d generalizing s with
  | zero =>
    change (f s).input = (f s).input ∧ ∃ z, Step (f s) (l s) z ∧
      (f s).output = (f s).output ∧ z = r s
    exact ⟨rfl,r s,hstep s (by omega) (by omega),rfl,rfl⟩
  | succ d ih =>
    have he := hlink s (by omega) (by omega)
    have ht := ih (s+1) (fun j hj hjd => hstep j (by omega) (by omega))
      (fun j hj hjd => hlink j (by omega) (by omega))
    change (f s).input = (f s).input ∧ ∃ z, Step (f s) (l s) z ∧
      PortRun (wordFrom f (s+1) d) (f s).output z (f (s+(d+1))).output (r (s+(d+1)))
    refine ⟨rfl,r s,hstep s (by omega) (by omega),?_⟩
    rw [he.1,he.2,show s+(d+1) = s+1+d by omega]
    exact ht

def readFlow {D : Nat} (δ : Interaction (Source D)) (n : Nat) : Flow Sym :=
  (δ.instances[n]?.map Subtype.val).getD (entry D)

theorem readFlow_eq {D n : Nat} {δ : Interaction (Source D)}
    (h : n < δ.instances.length) : readFlow δ n = δ.instances[n].val := by
  simp [readFlow,List.getElem?_eq_getElem h]

theorem readFlow_mem {D n : Nat} {δ : Interaction (Source D)}
    (h : n < δ.instances.length) : readFlow δ n ∈ source D := by
  rw [readFlow_eq h]
  exact δ.instances[n].property

theorem readFlow_left {D n : Nat} {δ : Interaction (Source D)}
    (h : n < δ.instances.length) :
    leftArg Subtype.val δ n = (readFlow δ n).left.rename (slot n) := by
  rw [readFlow_eq h]
  exact leftArg_eq (List.getElem?_eq_getElem h)

theorem readFlow_right {D n : Nat} {δ : Interaction (Source D)}
    (h : n < δ.instances.length) :
    rightArg Subtype.val δ n = (readFlow δ n).right.rename (slot n) := by
  rw [readFlow_eq h]
  exact rightArg_eq (List.getElem?_eq_getElem h)

theorem readFlow_neg {D n : Nat} {δ : Interaction (Source D)}
    (h : n < δ.instances.length) :
    δ.literal (programme Subtype.val) (neg n) = some ⟨.neg,(readFlow δ n).input,(readFlow δ n).left⟩ := by
  rw [readFlow_eq h]
  exact Interaction.literal_eq_some.mpr (neg_item (List.getElem?_eq_getElem h))

theorem readFlow_pos {D n : Nat} {δ : Interaction (Source D)}
    (h : n < δ.instances.length) :
    δ.literal (programme Subtype.val) (pos n) = some ⟨.pos,(readFlow δ n).output,(readFlow δ n).right⟩ := by
  rw [readFlow_eq h]
  exact Interaction.literal_eq_some.mpr (pos_item (List.getElem?_eq_getElem h))

theorem source_input_cases (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    f.input = .a ∨ f.input = .p := by
  obtain ⟨r,_,rfl⟩ := source_rule D f hf
  cases r <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem source_output_cases (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    f.output = .b ∨ f.output = .p := by
  obtain ⟨r,_,rfl⟩ := source_rule D f hf
  cases r <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem edge_ports {D i j : Nat} {δ : Interaction (Source D)}
    (ha : δ.Admissible (programme Subtype.val) selected) (he : Edge δ i j) :
    (readFlow δ i).output = (readFlow δ j).input := by
  have hb := edge_bound ha he
  have hpos := readFlow_pos hb.1
  have hneg := readFlow_neg hb.2
  rcases he with he | he
  · obtain ⟨a,b,ha',hb',_,hc⟩ := ha.complementary _ he
    have h₁ := Option.some.inj (ha'.symm.trans hpos)
    have h₂ := Option.some.inj (hb'.symm.trans hneg)
    subst a
    subst b
    exact hc.2.1
  · obtain ⟨a,b,ha',hb',_,hc⟩ := ha.complementary _ he
    have h₁ := Option.some.inj (ha'.symm.trans hneg)
    have h₂ := Option.some.inj (hb'.symm.trans hpos)
    subst a
    subst b
    exact hc.2.1.symm

theorem open_ports {D d : Nat} {δ : Interaction (Source D)} {x : Nat → Nat}
    (h : Order δ d x) (ha : δ.Accepted (programme Subtype.val) selected .closed)
    (hc : ¬ Edge δ (x d) (x 0)) :
    (readFlow δ (x 0)).input = .a ∧ (readFlow δ (x d)).output = .b := by
  have h₀ := h.1.1 0 (by omega)
  have hd := h.1.1 d (by omega)
  have hneg := (path_unlinked h ha.admissible hc (neg (x 0))).mpr (Or.inl rfl)
  have hpos := (path_unlinked h ha.admissible hc (pos (x d))).mpr (Or.inr rfl)
  have hn := unlinked_unselected ha hneg (readFlow_neg h₀)
  have hp := unlinked_unselected ha hpos (readFlow_pos hd)
  exact ⟨(source_input_cases D _ (readFlow_mem h₀)).resolve_right hn,
    (source_output_cases D _ (readFlow_mem hd)).resolve_right hp⟩

/-- Every actual open interaction, with any joint solution, reads as
the unique public word and has exactly its input-output relation. -/
theorem actual_open_word {D d : Nat} {δ : Interaction (Source D)} {x : Nat → Nat}
    (h : Order δ d x) (ha : δ.Accepted (programme Subtype.val) selected .closed)
    (hc : ¬ Edge δ (x d) (x 0)) (ρ : Nat → T)
    (hs : Solves (δ.equations (programme Subtype.val)) ρ) :
    wordFrom (fun j => readFlow δ (x j)) 0 d = publicWord D ∧
    Run (publicWord D) ((leftArg Subtype.val δ (x 0)).subst ρ)
      ((rightArg Subtype.val δ (x d)).subst ρ) := by
  let f := fun j => readFlow δ (x j)
  let l := fun j => (leftArg Subtype.val δ (x j)).subst ρ
  let r := fun j => (rightArg Subtype.val δ (x j)).subst ρ
  have hstep : ∀ j, 0 ≤ j → j ≤ 0+d → Step (f j) (l j) (r j) := by
    intro j _ hj
    have hb := h.1.1 j (by omega)
    refine ⟨fun z => ρ (slot (x j) z),?_,?_⟩
    · change _ = (leftArg Subtype.val δ (x j)).subst ρ
      rw [readFlow_left hb,Term.subst_rename]
    · change _ = (rightArg Subtype.val δ (x j)).subst ρ
      rw [readFlow_right hb,Term.subst_rename]
  have hlink : ∀ j, 0 ≤ j → j < 0+d → (f j).output = (f (j+1)).input ∧ r j = l (j+1) := by
    intro j hj hjd
    have he := h.1.2.2 j (by omega)
    refine ⟨edge_ports ha.admissible he,?_⟩
    have hsol := (read_solves_iff h ha.admissible hc ρ).mp hs
    exact hsol _ ((read_equations _ _ x 0 d _).mpr ⟨j,hj,hjd,rfl⟩)
  have hr := wordFrom_run f l r 0 d hstep hlink
  have hports := open_ports h ha hc
  simp only [Nat.zero_add] at hr
  have hr' : PortRun (wordFrom f 0 d) .a (l 0) .b (r d) := by
    change PortRun (wordFrom f 0 d) (readFlow δ (x 0)).input (l 0) (readFlow δ (x d)).output (r d) at hr
    rw [hports.1,hports.2] at hr
    exact hr
  have hmem : ∀ g ∈ wordFrom f 0 d, g ∈ source D := by
    intro g hg
    obtain ⟨j,_,hj,rfl⟩ := wordFrom_mem f 0 d g hg
    exact readFlow_mem (h.1.1 j (by omega))
  have hw := public_word_unique D _ _ _ hmem hr'
  have hrun := portRun_run _ _ _ _ _ hr'
  rw [hw] at hrun
  exact ⟨hw,hrun⟩

/-- Joint ground endpoint solutions are exactly ground instances of
the principal endpoints. Unused variables in the factor substitution
may be grounded afterwards without changing either ground endpoint. -/
theorem principal_ground_pairs (eqs : List (Equation Sym)) (u v : T)
    (μ : Nat → T) (hm : Principal eqs μ) (s t : T) :
    (∃ ρ : Nat → T, Solves eqs ρ ∧ u.subst ρ = s ∧ v.subst ρ = t ∧
        holes s = 0 ∧ holes t = 0) ↔
    (∃ θ : Nat → T, GroundSub θ ∧ (u.subst μ).subst θ = s ∧
        (v.subst μ).subst θ = t) := by
  constructor
  · rintro ⟨ρ,hρ,hu,hv,hs,ht⟩
    obtain ⟨θ,hθ⟩ := hm.2 ρ hρ
    have he := (FactorsThrough.subst_eq hθ u).symm.trans hu
    have he' := (FactorsThrough.subst_eq hθ v).symm.trans hv
    let τ : Nat → T := fun z => (θ z).subst fun _ => .symbol .stop
    refine ⟨τ,fun z => ground_all (θ z),?_,?_⟩
    · rw [show (u.subst μ).subst τ =
          ((u.subst μ).subst θ).subst (fun _ => .symbol .stop) from
          (Term.subst_comp θ _ _).symm,he,holes_zero_subst s _ hs]
    · rw [show (v.subst μ).subst τ =
          ((v.subst μ).subst θ).subst (fun _ => .symbol .stop) from
          (Term.subst_comp θ _ _).symm,he',holes_zero_subst t _ ht]
  · rintro ⟨θ,hθ,hu,hv⟩
    let ρ : Nat → T := fun z => (μ z).subst θ
    have hg (w : T) : holes (w.subst θ) = 0 := by
      induction w with
      | var z => exact hθ z
      | symbol _ => rfl
      | pair a b ih₁ ih₂ => simp only [Term.subst_pair,holes,ih₁,ih₂,Nat.zero_add]
    refine ⟨ρ,?_,?_,?_,by rw [← hu]; exact hg _,by rw [← hv]; exact hg _⟩
    · intro e he
      have h := hm.1 e he
      change e.1.subst μ = e.2.subst μ at h
      change e.1.subst ρ = e.2.subst ρ
      rw [show e.1.subst ρ = (e.1.subst μ).subst θ from (Term.subst_comp μ θ _).symm,
        show e.2.subst ρ = (e.2.subst μ).subst θ from (Term.subst_comp μ θ _).symm,h]
    · exact (Term.subst_comp μ θ u).symm.trans hu
    · exact (Term.subst_comp μ θ v).symm.trans hv

/-- Ground endpoint pairs of actual accepted open interactions, using
all joint solutions (equivalently instances of principal endpoints). -/
def ActualGroundPairs (D : Nat) (s t : T) : Prop :=
  ∃ (δ : Interaction (Source D)) (d : Nat) (x : Nat → Nat) (ρ : Nat → T),
    Order δ d x ∧ δ.Accepted (programme Subtype.val) selected .closed ∧
    ¬ Edge δ (x d) (x 0) ∧ Solves (δ.equations (programme Subtype.val)) ρ ∧
    (leftArg Subtype.val δ (x 0)).subst ρ = s ∧
    (rightArg Subtype.val δ (x d)).subst ρ = t ∧ holes s = 0 ∧ holes t = 0

theorem actual_ground_exact (D : Nat) (s t : T) :
    ActualGroundPairs D s t ↔ TemplatePairs D s t := by
  constructor
  · rintro ⟨δ,d,x,ρ,ho,ha,hc,hs,h₁,h₂,hg,hg'⟩
    have hr := (actual_open_word ho ha hc ρ hs).2
    rw [h₁,h₂] at hr
    exact (ground_public_exact D s t).mp ⟨hr,hg,hg'⟩
  · intro ht
    obtain ⟨hr,hg,hg'⟩ := (ground_public_exact D s t).mpr ht
    have hp := (publicPath_realizes D s t).mpr hr
    obtain ⟨ρ,hρ,h₁,h₂⟩ := (publicPath D).solves_of_realizes (publicPath_fresh D) hp
    have ho := chain_order (publicIndices D) (public_nonempty D)
    have hc := chain_open (publicIndices D)
    have ha := public_accepted D
    have he := public_read D
    rw [← he] at hρ h₁ h₂
    have hs := (read_solves_iff ho ha.admissible hc ρ).mpr hρ
    refine ⟨publicInteraction D,_,id,ρ,ho,ha,hc,hs,?_,?_,hg,hg'⟩
    · simpa only [read_first,id_eq] using h₁
    · simpa only [read_last,id_eq,Nat.zero_add] using h₂

theorem actual_representation_lower_bound (D : Nat) (L : List (Flow Sym))
    (he : ∀ s t, GroundPairs L s t ↔ ActualGroundPairs D s t) :
    ∃ f ∈ L, 2^D ≤ holes f.left :=
  finite_representation_lower_bound D L (fun s t => (he s t).trans (actual_ground_exact D s t))

/-- A formulation directly in terms of the existing principal
resolvent, for an actual accepted open interaction and its order. -/
theorem actual_open_principal_ground {D d : Nat} {δ : Interaction (Source D)} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Accepted (programme Subtype.val) selected .closed)
    (hc : ¬ Edge δ (x d) (x 0)) (s t : T)
    (h : ∃ ρ : Nat → T, Solves (δ.equations (programme Subtype.val)) ρ ∧
      (leftArg Subtype.val δ (x 0)).subst ρ = s ∧
      (rightArg Subtype.val δ (x d)).subst ρ = t ∧ holes s = 0 ∧ holes t = 0) :
    ∃ a b : Literal Sym, a.sign = .neg ∧ b.sign = .pos ∧
      (δ.resolvent (programme Subtype.val)).Perm [.literal a,.literal b] ∧
      ∃ θ : Nat → T, GroundSub θ ∧ a.arg.subst θ = s ∧ b.arg.subst θ = t := by
  obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
  have hm := Interaction.unifier_principal hμ
  obtain ⟨θ,hθ,hs,ht⟩ := (principal_ground_pairs _ _ _ μ hm s t).mp h
  obtain ⟨a,b,han,hbp,harg,hbr,hperm⟩ := open_resolventWith_perm ho ha.admissible hc μ
  refine ⟨a,b,han,hbp,?_,θ,hθ,by rw [harg]; exact hs,by rw [hbr]; exact ht⟩
  rw [Interaction.resolvent,hμ,Option.getD_some]
  exact hperm

end ResourceScanner
end TranscendentalSyntax
