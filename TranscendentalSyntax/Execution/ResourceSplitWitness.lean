import TranscendentalSyntax.Execution.ResourceSplitRead

/-!
# Realizing split words in the actual interaction carrier

A word with a compatible run supplies a joint solution on fresh
instance slots. A chain of its source indices is admissible and
closed when every intermediate port is selected and the public
endpoints are not.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction ResourcePath FiniteUnification
universe u
variable {ι : Type u}
variable {F₀ : ι → Flow Sym} {A : Sym → Prop}

theorem run_first_port (f : Flow Sym) (fs : List (Flow Sym)) (port dest : Sym)
    (s t : T) (h : PortRun (f::fs) port s dest t) : f.input = port := h.1

theorem run_last_port (w : List (Flow Sym)) (port dest : Sym) (s t : T)
    (h : PortRun w port s dest t) (j : Nat) (f : Flow Sym)
    (hj : w[j]? = some f) (hl : j+1 = w.length) : f.output = dest := by
  induction w generalizing port s j with
  | nil => simp at hj
  | cons g gs ih =>
    obtain ⟨_,z,_,hr⟩ := h
    cases j with
    | zero =>
      have he : g = f := Option.some.inj hj
      subst f
      have hnil : gs = [] := List.length_eq_zero_iff.mp (by change 0+1 = gs.length+1 at hl; omega)
      rw [hnil] at hr
      exact hr.1
    | succ j =>
      exact ih g.output z hr j hj (by change j+1+1 = gs.length+1 at hl; omega)

theorem run_adjacent_ports (w : List (Flow Sym)) (port dest : Sym) (s t : T)
    (h : PortRun w port s dest t) (j : Nat) (f g : Flow Sym)
    (hf : w[j]? = some f) (hg : w[j+1]? = some g) : f.output = g.input := by
  induction w generalizing port s j with
  | nil => simp at hf
  | cons a₀ as ih =>
    obtain ⟨_,z,_,hr⟩ := h
    cases j with
    | zero =>
      have he : a₀ = f := Option.some.inj hf
      subst a₀
      cases as with
      | nil => simp at hg
      | cons b₀ bs =>
        have he : b₀ = g := Option.some.inj hg
        subst b₀
        exact hr.1.symm
    | succ j =>
      exact ih a₀.output z hr j hf hg

theorem chain_lookup_ports (is : List ι) (s t : T)
    (hr : PortRun (is.map F₀) .a s .b t)
    (hF : ∀ i ∈ is, (F₀ i).input = .a ∨ selected (F₀ i).input)
    (hG : ∀ i ∈ is, (F₀ i).output = .b ∨ selected (F₀ i).output)
    {j : Nat} {i k : ι} (hi : is[j]? = some i) (hk : is[j+1]? = some k) :
    (F₀ i).output = (F₀ k).input ∧ selected (F₀ i).output := by
  have hi' : (is.map F₀)[j]? = some (F₀ i) := by rw [List.getElem?_map,hi]; rfl
  have hk' : (is.map F₀)[j+1]? = some (F₀ k) := by rw [List.getElem?_map,hk]; rfl
  have he := run_adjacent_ports _ _ _ _ _ hr j _ _ hi' hk'
  refine ⟨he,?_⟩
  rcases hG i (List.mem_of_getElem? hi) with hb | hs
  · rcases hF k (List.mem_of_getElem? hk) with ha | hs
    · rw [hb,ha] at he
      cases he
    · rw [he] at hb
      rw [hb] at hs
      rcases hs with hs | hs <;> cases hs
  · exact hs

theorem chain_run_solution (is : List ι) (s t : T)
    (hr : PortRun (is.map F₀) .a s .b t) :
    ∃ ρ : Nat → T, Solves ((chain is).equations (programme F₀)) ρ ∧
      (leftArg F₀ (chain is) 0).subst ρ = s ∧
      (rightArg F₀ (chain is) (is.length-1)).subst ρ = t := by
  cases hw : is.map F₀ with
  | nil =>
    rw [hw] at hr
    have he : Sym.a = .b := hr.1
    cases he
  | cons f fs =>
    have hrun : Run (f::fs) s t := portRun_run _ _ _ _ _ (hw ▸ hr)
    have hp := (wordPath_realizes 0 f fs s t).mpr hrun
    obtain ⟨ρ,hρ,h₁,h₂⟩ := (wordPath 0 f fs).solves_of_realizes (wordPath_fresh 0 f fs) hp
    have he := chain_read F₀ is f fs hw
    rw [← he] at hρ h₁ h₂
    refine ⟨ρ,?_,?_,?_⟩
    · intro eq heq
      obtain ⟨l,hl,ha,hb⟩ := Interaction.mem_equations.mp heq
      obtain ⟨j,hj,rfl⟩ := chain_link.mp hl
      have ha' := argument_rightArg (F := F₀) (δ := chain is) (n := j)
        (by change j < is.length; omega)
      have hb' := argument_leftArg (F := F₀) (δ := chain is) (n := j+1)
        (by change j+1 < is.length; omega)
      rw [ha] at ha'
      rw [hb] at hb'
      have hmem := (read_equations (leftArg F₀ (chain is)) (rightArg F₀ (chain is))
        id 0 (is.length-1) _).mpr ⟨j,by omega,by omega,rfl⟩
      have hsol := hρ _ hmem
      change (rightArg F₀ (chain is) j).subst ρ = (leftArg F₀ (chain is) (j+1)).subst ρ at hsol
      rw [← Option.some.inj ha',← Option.some.inj hb'] at hsol
      exact hsol
    · simpa only [read_first,id_eq] using h₁
    · simpa only [read_last,id_eq,Nat.zero_add] using h₂

theorem chain_run_accepted (is : List ι) (s t : T)
    (hr : PortRun (is.map F₀) .a s .b t)
    (hF : ∀ i ∈ is, (F₀ i).input = .a ∨ selected (F₀ i).input)
    (hG : ∀ i ∈ is, (F₀ i).output = .b ∨ selected (F₀ i).output) :
    (chain is).Accepted (programme F₀) selected .closed := by
  obtain ⟨ρ,hρ,_,_⟩ := chain_run_solution is s t hr
  have hne : is ≠ [] := by
    intro he
    rw [he] at hr
    have hn : Sym.a = .b := hr.1
    cases hn
  have had : (chain is).Admissible (programme F₀) selected := by
    refine ⟨hne,?_,chain_disjoint _,chain_connected _⟩
    intro l hl
    obtain ⟨j,hj,rfl⟩ := chain_link.mp hl
    have h₁ : j < is.length := by omega
    have h₂ : j+1 < is.length := by omega
    let i := is[j]
    let k := is[j+1]
    have hi : is[j]? = some i := List.getElem?_eq_getElem h₁
    have hk : is[j+1]? = some k := List.getElem?_eq_getElem h₂
    obtain ⟨he,hsel⟩ := chain_lookup_ports is s t hr hF hG hi hk
    let a₀ : Literal Sym := ⟨.pos,(F₀ i).output,(F₀ i).right⟩
    let b₀ : Literal Sym := ⟨.neg,(F₀ k).input,(F₀ k).left⟩
    have hla : (chain is).literal (programme F₀) (pos j) = some a₀ :=
      Interaction.literal_eq_some.mpr (pos_item (F := F₀) hi)
    have hlb : (chain is).literal (programme F₀) (neg (j+1)) = some b₀ :=
      Interaction.literal_eq_some.mpr (neg_item (F := F₀) hk)
    refine ⟨a₀,b₀,hla,hlb,hsel,by change Sign.pos ≠ Sign.neg; decide,he,?_⟩
    have har := right_argument (F := F₀) (δ := chain is) hi
    have hbr := left_argument (F := F₀) (δ := chain is) hk
    have hsol := hρ _ (Interaction.mem_equations_of_mem_links hl har hbr)
    change ((F₀ i).right.rename (slot j)).subst ρ =
      ((F₀ k).left.rename (slot (j+1))).subst ρ at hsol
    rw [Term.subst_rename,Term.subst_rename] at hsol
    exact ⟨fun x => ρ (slot j x),fun x => ρ (slot (j+1) x),hsol⟩
  refine ⟨had,⟨ρ,hρ⟩,?_⟩
  intro o a₀ ho hsel
  have hn := Interaction.inst_lt_of_literal_eq_some ho
  change o.inst < is.length at hn
  let i := is[o.inst]
  have hi : is[o.inst]? = some i := List.getElem?_eq_getElem hn
  obtain hp | hp := literal_shape ho
  · have he : o = neg o.inst := by cases o; simp_all [neg]
    have hl := Interaction.literal_eq_some.mpr (neg_item (F := F₀) (δ := chain is) hi)
    rw [← he,ho] at hl
    have hsym := congrArg Literal.symbol (Option.some.inj hl)
    change a₀.symbol = (F₀ i).input at hsym
    have hpos : 0 < o.inst := by
      by_cases hz : o.inst = 0
      · have hget : (is.map F₀)[0]? = some (F₀ i) := by
          rw [hz] at hi
          rw [List.getElem?_map,hi]; rfl
        have hport : (F₀ i).input = .a := by
          cases hw : is.map F₀ with
          | nil => rw [hw] at hget; cases hget
          | cons f fs =>
            rw [hw] at hget hr
            have hf : f = F₀ i := Option.some.inj hget
            exact hf ▸ hr.1
        change selected a₀.symbol at hsel
        rw [hsym,hport] at hsel
        rcases hsel with h | h <;> cases h
      · omega
    rw [he,neg_linked_iff had]
    exact ⟨o.inst-1,chain_edge.mpr ⟨by omega,by omega⟩⟩
  · have he : o = pos o.inst := by cases o; simp_all [pos]
    have hl := Interaction.literal_eq_some.mpr (pos_item (F := F₀) (δ := chain is) hi)
    rw [← he,ho] at hl
    have hsym := congrArg Literal.symbol (Option.some.inj hl)
    change a₀.symbol = (F₀ i).output at hsym
    have hlt : o.inst < is.length-1 := by
      by_cases hz : o.inst+1 = is.length
      · have hget : (is.map F₀)[o.inst]? = some (F₀ i) := by
          rw [List.getElem?_map,hi]; rfl
        have hport := run_last_port _ _ _ _ _ hr o.inst _ hget (by simpa using hz)
        change selected a₀.symbol at hsel
        rw [hsym,hport] at hsel
        rcases hsel with h | h <;> cases h
      · omega
    rw [he,pos_linked_iff had]
    exact ⟨o.inst+1,chain_edge.mpr ⟨hlt,rfl⟩⟩

theorem original_public_portRun (D : Nat) (s t : T)
    (h : Run (publicWord D) s t) : PortRun (publicWord D) .a s .b t := by
  have hgeneral : ∀ (w : List (Flow Sym)) (port : Sym) (s t : T),
      Run w s t →
      (∀ j f, w[j]? = some f → f.input = (if j=0 then port else .p) ∧
        f.output = (if j+1=w.length then .b else .p)) →
      w ≠ [] → PortRun w port s .b t := by
    intro w
    induction w with
    | nil => intro _ _ _ _ _ hne; exact False.elim (hne rfl)
    | cons f fs ih =>
      intro port s t hr hp _
      obtain ⟨z,hs,ht⟩ := hr
      have hf := hp 0 f rfl
      refine ⟨hf.1,z,hs,?_⟩
      cases fs with
      | nil => exact ⟨by simpa using hf.2,ht⟩
      | cons g gs =>
        have hout : f.output = .p := by
          have hne : ¬ 0+1 = (f::g::gs).length := by simp
          simpa only [ite_eq_right hne] using hf.2
        rw [hout]
        apply ih .p z t ht
        · intro j k hk
          have he := hp (j+1) k hk
          have hj : ¬ j+1 = 0 := by omega
          refine ⟨by simpa only [ite_eq_right hj,ite_self] using he.1,?_⟩
          by_cases hj' : j+1=(g::gs).length
          · rw [ite_eq_left hj']
            have hh : j+1+1=(f::g::gs).length := by simpa only [List.length_cons] using congrArg (fun n => n+1) hj'
            simpa only [ite_eq_left hh] using he.2
          · rw [ite_eq_right hj']
            have hh : ¬ j+1+1=(f::g::gs).length := by
              intro h'
              apply hj'
              change j+1+1=(g::gs).length+1 at h'
              omega
            simpa only [ite_eq_right hh] using he.2
        · simp
  exact hgeneral _ _ _ _ h (public_ports D) (by simp [publicWord])

def splitIndices (D : Nat) (w : List (Flow Sym)) (hw : ∀ f ∈ w, f ∈ combined D) :
    List (SplitSource D) := w.attach.map fun f => ⟨f.val,hw f.val f.property⟩

theorem splitIndices_map (D : Nat) (w : List (Flow Sym)) (hw : ∀ f ∈ w, f ∈ combined D) :
    (splitIndices D w hw).map Subtype.val = w := by
  simp [splitIndices,List.map_map]

theorem split_word_witness (D : Nat) (s t : T) (hr : Run (publicWord D) s t) :
    ∃ (δ : Interaction (SplitSource D)) (d : Nat) (x : Nat → Nat) (ρ : Nat → T),
      Order δ d x ∧ δ.Accepted (programme Subtype.val) selected .closed ∧
      ¬ Edge δ (x d) (x 0) ∧ Solves (δ.equations (programme Subtype.val)) ρ ∧
      (leftArg Subtype.val δ (x 0)).subst ρ = s ∧
      (rightArg Subtype.val δ (x d)).subst ρ = t := by
  let w := expand (publicWord D)
  have hw : ∀ f ∈ w, f ∈ combined D := fun f hf => expand_mem D _ (public_mem D) f hf
  let is := splitIndices D w hw
  have he : is.map Subtype.val = w := splitIndices_map D w hw
  have hrun : PortRun (is.map Subtype.val) .a s .b t := by
    rw [he]
    exact expand_run _ _ _ _ _ (original_public_portRun D s t hr)
  have hn : is ≠ [] := by
    intro h
    rw [h] at hrun
    have he' : Sym.a = .b := hrun.1
    cases he'
  obtain ⟨ρ,hρ,hl,ht⟩ := chain_run_solution is s t hrun
  have ha := chain_run_accepted is s t hrun
    (fun i _ => (combined_ports D i.val i.property).1)
    (fun i _ => (combined_ports D i.val i.property).2)
  exact ⟨chain is,is.length-1,id,ρ,chain_order is hn,ha,chain_open is,hρ,hl,ht⟩

end Split
end ResourceScanner
end TranscendentalSyntax
