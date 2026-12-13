import TranscendentalSyntax.Execution.ResourceScannerSplit

/-!
# Generic ordered-word bridge for two-literal programmes

This is the forward half of the word/interaction correspondence,
independent of the scanner's source indexing or selected symbols.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction ResourcePath FiniteUnification
universe u
variable {ι : Type u}
variable {F₀ : ι → Flow Sym} {δ : Interaction ι} {A : Sym → Prop}

def flowAt (F₀ : ι → Flow Sym) (δ : Interaction ι) (fallback : Flow Sym) (n : Nat) : Flow Sym :=
  (δ.instances[n]?.map F₀).getD fallback

theorem flowAt_eq (fallback : Flow Sym) {n : Nat} (h : n < δ.instances.length) :
    flowAt F₀ δ fallback n = F₀ δ.instances[n] := by
  simp [flowAt,List.getElem?_eq_getElem h]

theorem ordered_port_run (fallback : Flow Sym) {d : Nat} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Admissible (programme F₀) A)
    (hc : ¬ Edge δ (x d) (x 0)) (ρ : Nat → T)
    (hs : Solves (δ.equations (programme F₀)) ρ) :
    PortRun (wordFrom (fun j => flowAt F₀ δ fallback (x j)) 0 d)
      (flowAt F₀ δ fallback (x 0)).input ((leftArg F₀ δ (x 0)).subst ρ)
      (flowAt F₀ δ fallback (x d)).output ((rightArg F₀ δ (x d)).subst ρ) := by
  let f := fun j => flowAt F₀ δ fallback (x j)
  let l := fun j => (leftArg F₀ δ (x j)).subst ρ
  let r := fun j => (rightArg F₀ δ (x j)).subst ρ
  have hstep : ∀ j, 0 ≤ j → j ≤ 0+d → Step (f j) (l j) (r j) := by
    intro j _ hj
    have hb := ho.1.1 j (by omega)
    refine ⟨fun z => ρ (slot (x j) z),?_,?_⟩
    · change (flowAt F₀ δ fallback (x j)).left.subst _ = (leftArg F₀ δ (x j)).subst ρ
      rw [flowAt_eq fallback hb,leftArg_eq (List.getElem?_eq_getElem hb),Term.subst_rename]
    · change (flowAt F₀ δ fallback (x j)).right.subst _ = (rightArg F₀ δ (x j)).subst ρ
      rw [flowAt_eq fallback hb,rightArg_eq (List.getElem?_eq_getElem hb),Term.subst_rename]
  have hlink : ∀ j, 0 ≤ j → j < 0+d → (f j).output = (f (j+1)).input ∧ r j = l (j+1) := by
    intro j hj hjd
    have he := ho.1.2.2 j (by omega)
    have hb := edge_bound ha he
    have hpos := Interaction.literal_eq_some.mpr (pos_item (F := F₀) (List.getElem?_eq_getElem hb.1))
    have hneg := Interaction.literal_eq_some.mpr (neg_item (F := F₀) (List.getElem?_eq_getElem hb.2))
    refine ⟨?_,?_⟩
    · change (flowAt F₀ δ fallback (x j)).output = (flowAt F₀ δ fallback (x (j+1))).input
      rw [flowAt_eq fallback hb.1,flowAt_eq fallback hb.2]
      rcases he with he | he
      · obtain ⟨a,b,ha',hb',_,hc'⟩ := ha.complementary _ he
        have h₁ := Option.some.inj (ha'.symm.trans hpos)
        have h₂ := Option.some.inj (hb'.symm.trans hneg)
        subst a
        subst b
        exact hc'.2.1
      · obtain ⟨a,b,ha',hb',_,hc'⟩ := ha.complementary _ he
        have h₁ := Option.some.inj (ha'.symm.trans hneg)
        have h₂ := Option.some.inj (hb'.symm.trans hpos)
        subst a
        subst b
        exact hc'.2.1.symm
    · have hsol := (read_solves_iff ho ha hc ρ).mp hs
      exact hsol _ ((read_equations _ _ x 0 d _).mpr ⟨j,hj,hjd,rfl⟩)
  simpa only [Nat.zero_add] using wordFrom_run f l r 0 d hstep hlink

theorem combined_ports (D : Nat) (f : Flow Sym) (hf : f ∈ combined D) :
    (f.input = .a ∨ selected f.input) ∧ (f.output = .b ∨ selected f.output) := by
  rw [combined,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hg,ho⟩ := List.mem_filter.mp hg
    have ho' := of_decide_eq_true ho
    rcases source_input_cases D g hg with ha | hp
    · have he := source_input_a D g hg ha
      subst g
      exact ⟨Or.inl rfl,Or.inr (Or.inl rfl)⟩
    · obtain ⟨hi,ho⟩ := split_hidden g hp ho'
      exact ⟨Or.inr (Or.inr hi),Or.inr (Or.inl ho)⟩
  · simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl),Or.inl rfl⟩

abbrev SplitSource (D : Nat) := {f : Flow Sym // f ∈ combined D}

theorem split_open_run {D d : Nat} {δ : Interaction (SplitSource D)} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Accepted (programme Subtype.val) selected .closed)
    (hc : ¬ Edge δ (x d) (x 0)) (ρ : Nat → T)
    (hs : Solves (δ.equations (programme Subtype.val)) ρ) :
    Run (publicWord D) ((leftArg Subtype.val δ (x 0)).subst ρ)
      ((rightArg Subtype.val δ (x d)).subst ρ) := by
  let fallback := entry D
  let f := fun j => flowAt Subtype.val δ fallback (x j)
  have hm : ∀ j ≤ d, f j ∈ combined D := by
    intro j hj
    change flowAt Subtype.val δ fallback (x j) ∈ combined D
    rw [flowAt_eq fallback (ho.1.1 j hj)]
    exact (δ.instances[x j]'(ho.1.1 j hj)).property
  have h₀ := ho.1.1 0 (Nat.zero_le _)
  have hd := ho.1.1 d (Nat.le_refl _)
  have hneg := (path_unlinked ho ha.admissible hc (neg (x 0))).mpr (Or.inl rfl)
  have hpos := (path_unlinked ho ha.admissible hc (pos (x d))).mpr (Or.inr rfl)
  have hn := unlinked_unselected ha hneg
    (Interaction.literal_eq_some.mpr (neg_item (F := Subtype.val) (List.getElem?_eq_getElem h₀)))
  have hp := unlinked_unselected ha hpos
    (Interaction.literal_eq_some.mpr (pos_item (F := Subtype.val) (List.getElem?_eq_getElem hd)))
  have hin : (f 0).input = .a := by
    apply (combined_ports D _ (hm 0 (Nat.zero_le _))).1.resolve_right
    change ¬ selected (flowAt Subtype.val δ fallback (x 0)).input
    rw [flowAt_eq fallback h₀]
    exact hn
  have hout : (f d).output = .b := by
    apply (combined_ports D _ (hm d (Nat.le_refl _))).2.resolve_right
    change ¬ selected (flowAt Subtype.val δ fallback (x d)).output
    rw [flowAt_eq fallback hd]
    exact hp
  have hr : PortRun (wordFrom f 0 d) (f 0).input ((leftArg Subtype.val δ (x 0)).subst ρ)
      (f d).output ((rightArg Subtype.val δ (x d)).subst ρ) :=
    ordered_port_run fallback ho ha.admissible hc ρ hs
  rw [hin,hout] at hr
  have hw : ∀ g ∈ wordFrom f 0 d, g ∈ combined D := by
    intro g hg
    obtain ⟨j,_,hj,rfl⟩ := wordFrom_mem f 0 d g hg
    exact hm j (by omega)
  exact portRun_run _ _ _ _ _ ((public_relation D _ _).mp ⟨_,hw,hr⟩)

/-- Read the exact split word of every actual accepted open interaction. -/
theorem split_open_word_exact {D d : Nat} {δ : Interaction (SplitSource D)} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Accepted (programme Subtype.val) selected .closed)
    (hc : ¬ Edge δ (x d) (x 0)) (ρ : Nat → T)
    (hs : Solves (δ.equations (programme Subtype.val)) ρ) :
    wordFrom (fun j => flowAt Subtype.val δ (entry D) (x j)) 0 d =
      expand (publicWord D) := by
  let fallback := entry D
  let f := fun j => flowAt Subtype.val δ fallback (x j)
  have hm : ∀ j ≤ d, f j ∈ combined D := by
    intro j hj
    change flowAt Subtype.val δ fallback (x j) ∈ combined D
    rw [flowAt_eq fallback (ho.1.1 j hj)]
    exact (δ.instances[x j]'(ho.1.1 j hj)).property
  have h₀ := ho.1.1 0 (Nat.zero_le _)
  have hd := ho.1.1 d (Nat.le_refl _)
  have hneg := (path_unlinked ho ha.admissible hc (neg (x 0))).mpr (Or.inl rfl)
  have hpos := (path_unlinked ho ha.admissible hc (pos (x d))).mpr (Or.inr rfl)
  have hn := unlinked_unselected ha hneg
    (Interaction.literal_eq_some.mpr (neg_item (F := Subtype.val) (List.getElem?_eq_getElem h₀)))
  have hp := unlinked_unselected ha hpos
    (Interaction.literal_eq_some.mpr (pos_item (F := Subtype.val) (List.getElem?_eq_getElem hd)))
  have hin : (f 0).input = .a := by
    apply (combined_ports D _ (hm 0 (Nat.zero_le _))).1.resolve_right
    change ¬ selected (flowAt Subtype.val δ fallback (x 0)).input
    rw [flowAt_eq fallback h₀]
    exact hn
  have hout : (f d).output = .b := by
    apply (combined_ports D _ (hm d (Nat.le_refl _))).2.resolve_right
    change ¬ selected (flowAt Subtype.val δ fallback (x d)).output
    rw [flowAt_eq fallback hd]
    exact hp
  have hr : PortRun (wordFrom f 0 d) (f 0).input ((leftArg Subtype.val δ (x 0)).subst ρ)
      (f d).output ((rightArg Subtype.val δ (x d)).subst ρ) :=
    ordered_port_run fallback ho ha.admissible hc ρ hs
  rw [hin,hout] at hr
  have hw : ∀ g ∈ wordFrom f 0 d, g ∈ combined D := by
    intro g hg
    obtain ⟨j,_,hj,rfl⟩ := wordFrom_mem f 0 d g hg
    exact hm j (by omega)
  exact split_public_word_unique D _ _ _ hw hr

end Split
end ResourceScanner
end TranscendentalSyntax
