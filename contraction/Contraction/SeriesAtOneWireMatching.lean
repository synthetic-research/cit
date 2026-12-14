import Contraction.SeriesAtOneWires
import Contraction.Translation.Occurrences

/-!
# Matching of selected centre positions and wire leaves

Work with numbered accepted interactions. The classification is on
positions, not distinct literal values: repeated literals must have
distinct leaves. No choices of principal unifier are involved here.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal BigOperators

namespace SeriesAtOne

universe u v w
variable {ι : Type u} {κ : Type w} {Symbol : Type v}
  {δ : TranscendentalSyntax.Interaction (ι ⊕ κ)}

/-- A selected literal occurrence at the distinguished centre. -/
def CentrePosition (P : ι → Clause Symbol) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (δ : TranscendentalSyntax.Interaction (ι ⊕ κ)) (c : ℕ) :=
  {p : ℕ // ∃ a : Literal Symbol,
    δ.literal (Sum.elim P Q) ⟨c, p⟩ = some a ∧ A a.symbol}

/-- Every instance other than the unique centre. -/
def LeafInstance (δ : TranscendentalSyntax.Interaction (ι ⊕ κ)) (c : ℕ) :=
  {n : Fin δ.instances.length // n.val ≠ c}

section Matching

variable (P : ι → Clause Symbol) (Q : κ → Clause Symbol) (A : Symbol → Prop)
    (k c : ℕ)
    (h : δ.Accepted (Sum.elim P Q) A .closed)
    (hc : IsCentre δ c)
    (hstar : ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n))
    (hcross : ∀ l ∈ δ.links, (IsCentre δ l.1.inst ∧ ¬ IsCentre δ l.2.inst) ∨
      (IsCentre δ l.2.inst ∧ ¬ IsCentre δ l.1.inst))
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k)

include h hpos in
/-- At a noncentre link end, the position is the unique selected
leaf position. -/
theorem leaf_endpoint_position {o : Occurrence}
    (ho : o ∈ δ.endpoints) (hn : ¬ IsCentre δ o.inst) : o.pos = k := by
  obtain ⟨a, ha, hs, _⟩ := h.admissible.hasPartner_of_mem_endpoints ho
  obtain ⟨j, hj, hp⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
  cases j with
  | inl j => exact False.elim (hn ⟨j, hj⟩)
  | inr j => exact hpos j o.pos a hp hs

include h hc hcross hpos in
/-- Each selected centre position is linked to a leaf at position k. -/
theorem centrePosition_has_leaf (p : CentrePosition P Q A δ c) :
    ∃ n : LeafInstance δ c, δ.Linked ⟨c, p.1⟩ ⟨n.1, k⟩ := by
  obtain ⟨a, ha, hs⟩ := p.2
  obtain ⟨o, ho⟩ := h.complete.exists_linked ha hs
  have hn : ¬ IsCentre δ o.inst := by
    rcases ho with hl | hl
    · rcases hcross _ hl with hh | hh
      · exact hh.2
      · exact False.elim (hh.2 hc)
    · rcases hcross _ hl with hh | hh
      · exact False.elim (hh.2 hc)
      · exact hh.2
  have hp := leaf_endpoint_position P Q A k h hpos ho.right_mem_endpoints hn
  have hlt := h.admissible.inst_lt_of_mem_endpoints ho.right_mem_endpoints
  let n : LeafInstance δ c := ⟨⟨o.inst, hlt⟩, fun he => by
    change o.inst = c at he
    apply hn
    rw [he]
    exact hc⟩
  refine ⟨n, ?_⟩
  have he : o = ⟨n.1, k⟩ := by
    change o = ⟨o.inst, k⟩
    cases o
    exact congrArg (Occurrence.mk _) hp
  exact he ▸ ho

include h hstar hpos in
/-- Every leaf is linked to a selected centre position. -/
theorem leaf_has_centrePosition (n : LeafInstance δ c) :
    ∃ p : CentrePosition P Q A δ c, δ.Linked ⟨c, p.1⟩ ⟨n.1, k⟩ := by
  rcases hstar n.1 n.1.isLt with he | ⟨hn, l, hl, he⟩
  · exact False.elim (n.2 he)
  have aux (o o' : Occurrence) (ho : o.inst = c) (ho' : o'.inst = n.1)
      (hlink : δ.Linked o o') :
      ∃ p : CentrePosition P Q A δ c, δ.Linked ⟨c, p.1⟩ ⟨n.1, k⟩ := by
    obtain ⟨a, b, ha, hb, hs, _⟩ := (linksMatch_of_admissible h.admissible).literals_of_linked hlink
    have hp := leaf_endpoint_position P Q A k h hpos hlink.right_mem_endpoints
      (fun h' => hn (ho' ▸ h'))
    have e : o = ⟨c, o.pos⟩ := by
      cases o
      exact congrArg (fun z => Occurrence.mk z _) ho
    have e' : o' = ⟨n.1, k⟩ := by
      cases o'
      exact congrArg₂ Occurrence.mk ho' hp
    refine ⟨⟨o.pos, a, ?_, hs⟩, ?_⟩
    · exact e ▸ ha
    · exact e' ▸ (e ▸ hlink)
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact aux l.1 l.2 h₁ h₂ (Or.inl hl)
  · exact aux l.2 l.1 h₂ h₁ (Or.inr hl)

/-- A literal position has exactly one leaf and every leaf has
exactly one centre position. The bijection counts occurrences,
including equal literals at different positions. -/
noncomputable def centreLeafEquiv :
    CentrePosition P Q A δ c ≃ LeafInstance δ c := by
  classical
  let f := fun p : CentrePosition P Q A δ c =>
    Classical.choose (centrePosition_has_leaf P Q A k c h hc hcross hpos p)
  have hf (p : CentrePosition P Q A δ c) :
      δ.Linked ⟨c, p.1⟩ ⟨(f p).1, k⟩ :=
    Classical.choose_spec (centrePosition_has_leaf P Q A k c h hc hcross hpos p)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q he
    have hp := hf p
    rw [he] at hp
    have ho := (linksMatch_of_admissible h.admissible).linked_unique hp.symm (hf q).symm
    exact Subtype.ext (congrArg Occurrence.pos ho)
  · intro n
    obtain ⟨p, hp⟩ := leaf_has_centrePosition P Q A k c h hstar hpos n
    refine ⟨p, Subtype.ext (Fin.ext ?_)⟩
    exact congrArg Occurrence.inst
      ((linksMatch_of_admissible h.admissible).linked_unique (hf p) hp)

theorem centreLeafEquiv_linked (p : CentrePosition P Q A δ c) :
    δ.Linked ⟨c, p.1⟩
      ⟨(centreLeafEquiv P Q A k c h hc hstar hcross hpos p).1, k⟩ :=
  Classical.choose_spec (centrePosition_has_leaf P Q A k c h hc hcross hpos p)



/-- Every stored link is one of the pairs specified by the
centre-leaf equivalence. Both orientations are allowed. -/
theorem centreLeafEquiv_links (e : Link) (he : e ∈ δ.links) :
    ∃ p : CentrePosition P Q A δ c,
      e = (⟨c, p.1⟩, ⟨(centreLeafEquiv P Q A k c h hc hstar hcross hpos p).1, k⟩) ∨
      e = (⟨(centreLeafEquiv P Q A k c h hc hstar hcross hpos p).1, k⟩, ⟨c, p.1⟩) := by
  have aux (o o' : Occurrence) (ho : IsCentre δ o.inst)
      (ho' : ¬ IsCentre δ o'.inst) (hl : δ.Linked o o') :
      ∃ p : CentrePosition P Q A δ c, o = ⟨c, p.1⟩ ∧
        o' = ⟨(centreLeafEquiv P Q A k c h hc hstar hcross hpos p).1, k⟩ := by
    have hlt := h.admissible.inst_lt_of_mem_endpoints hl.symm.right_mem_endpoints
    have hcentre : o.inst = c := by
      rcases hstar o.inst hlt with he | he
      · exact he
      · exact False.elim (he.1 ho)
    obtain ⟨a, b, ha, hb, hs, _⟩ :=
      (linksMatch_of_admissible h.admissible).literals_of_linked hl
    have hocc : o = ⟨c, o.pos⟩ := by
      cases o
      exact congrArg (fun n => Occurrence.mk n _) hcentre
    let p : CentrePosition P Q A δ c := ⟨o.pos, a, hocc ▸ ha, hs⟩
    have hl' : δ.Linked ⟨c, p.1⟩ o' := hocc ▸ hl
    have hm := centreLeafEquiv_linked P Q A k c h hc hstar hcross hpos p
    exact ⟨p, hocc, (linksMatch_of_admissible h.admissible).linked_unique hl' hm⟩
  rcases hcross e he with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
  · obtain ⟨p, hp, hq⟩ := aux e.1 e.2 h₁ h₂ (Or.inl he)
    exact ⟨p, Or.inl (Prod.ext hp hq)⟩
  · obtain ⟨p, hp, hq⟩ := aux e.2 e.1 h₂ h₁ (Or.inr he)
    exact ⟨p, Or.inr (Prod.ext hq hp)⟩

include h hc hstar hpos in
/-- Every automorphism of an accepted leaf-cut star is trivial:
it fixes the sole centre and then each leaf by its attached
centre occurrence. -/
theorem leafCut_autCard_one (hc' : c < δ.instances.length) :
    InstanceIso.autCard δ = 1 := by
  apply InstanceIso.autCard_eq_one_iff.2
  intro e n
  let c' : Fin δ.instances.length := ⟨c, hc'⟩
  have hcentre : IsCentre δ (e.toEquiv c').val := by
    obtain ⟨i, hi⟩ := hc
    refine ⟨i, List.getElem?_eq_some_iff.2 ⟨(e.toEquiv c').isLt, ?_⟩⟩
    exact (e.index_eq c').trans (List.getElem?_eq_some_iff.1 hi).2
  have hfix : e.toEquiv c' = c' := by
    apply Fin.ext
    rcases hstar (e.toEquiv c').val (e.toEquiv c').isLt with he | he
    · exact he
    · exact False.elim (he.1 hcentre)
  by_cases hn : n.val = c
  · have he : n = c' := Fin.ext hn
    rw [he, hfix]
  · let leaf : LeafInstance δ c := ⟨n, hn⟩
    obtain ⟨p, hp⟩ := leaf_has_centrePosition P Q A k c h hstar hpos leaf
    have hp' : δ.Linked ⟨c', p.1⟩ ⟨n, k⟩ := hp
    have himage := (e.linked_iff c' n p.1 k).1 hp'
    rw [hfix] at himage
    have he := (linksMatch_of_admissible h.admissible).linked_unique himage hp'
    exact Fin.ext (congrArg Occurrence.inst he)


include hstar in
/-- The product of the weights is exactly the weight of the unique
ordinary source. This includes zero and infinite centre weights. -/
theorem leafCut_interactionWeight (w : ι → ℝ≥0∞) (hc' : c < δ.instances.length)
    (i : ι) (hi : δ.instances[c]? = some (.inl i)) :
    interactionWeight (Sum.elim w (fun _ => 1)) δ = w i := by
  classical
  let c' : Fin δ.instances.length := ⟨c, hc'⟩
  unfold interactionWeight
  rw [← Fin.prod_univ_fun_getElem]
  rw [Finset.prod_eq_single c']
  · change Sum.elim w (fun _ : κ => 1) δ.instances[c] = w i
    rw [(List.getElem?_eq_some_iff.1 hi).2]
    rfl
  · intro n _ hn
    have hnc : n.val ≠ c := fun he => hn (Fin.ext he)
    have hnot : ¬ IsCentre δ n.val :=
      (hstar n.val n.isLt).resolve_left hnc |>.1
    have he : ∃ j : κ, δ.instances[n.val]? = some (.inr j) := by
      have hn' : δ.instances[n.val]? = some δ.instances[n.val] :=
        List.getElem?_eq_some_iff.2 ⟨n.isLt, rfl⟩
      cases hj : δ.instances[n.val] with
      | inl j => exact False.elim (hnot ⟨j, hn'.trans (congrArg some hj)⟩)
      | inr j => exact ⟨j, hn'.trans (congrArg some hj)⟩
    obtain ⟨j, hj⟩ := he
    change Sum.elim w (fun _ : κ => 1) δ.instances[n.val] = 1
    rw [(List.getElem?_eq_some_iff.1 hj).2]
    rfl
  · simp

include h hc hstar hpos in
/-- With unit leaf weights, division by the automorphism order
does not change the ordinary source weight. -/
theorem leafCut_groupoidWeight (w : ι → ℝ≥0∞) (hc' : c < δ.instances.length)
    (i : ι) (hi : δ.instances[c]? = some (.inl i)) :
    groupoidWeight (Sum.elim w (fun _ => 1)) δ = w i := by
  unfold groupoidWeight
  rw [leafCut_interactionWeight c hstar w hc' i hi,
    leafCut_autCard_one P Q A k c h hc hstar hpos hc']
  simp

end Matching

section FreshLeafUnifier

variable {Symbol : Type v}

/-- A partial assignment of fresh leaf variables to centre terms,
extended by the identity on all other variables. -/
def leafSubst (rhs : Nat → Option (Term Symbol)) (x : Nat) : Term Symbol :=
  (rhs x).getD (.var x)

theorem leafSubst_fixes_term (rhs : Nat → Option (Term Symbol))
    (t : Term Symbol) (h : ∀ x ∈ t.vars, rhs x = none) :
    t.subst (leafSubst rhs) = t := by
  calc
    _ = t.subst Term.var :=
      Term.subst_congr (fun x hx => by simp [leafSubst, h x hx])
    _ = t := Term.subst_id t

/-- A system of fresh leaf assignments has the indicated principal
unifier. Both orientations of an equation and repetitions in the
equation list are permitted. In particular, no equation constrains
a centre variable. The converse coverage hypothesis rules out
assigning a variable not actually constrained by the system. -/
theorem leafSubst_principal
    (E : List (FiniteUnification.Equation Symbol))
    (rhs : Nat → Option (Term Symbol))
    (heq : ∀ e ∈ E, ∃ x t, rhs x = some t ∧
      (e = (.var x, t) ∨ e = (t, .var x)))
    (hcover : ∀ x t, rhs x = some t →
      (Term.var x, t) ∈ E ∨ (t, Term.var x) ∈ E)
    (hfresh : ∀ x t, rhs x = some t → ∀ y ∈ t.vars, rhs y = none) :
    FiniteUnification.Principal E (leafSubst rhs) := by
  constructor
  · intro e he
    obtain ⟨x, t, ht, he | he⟩ := heq e he
    · subst e
      change leafSubst rhs x = t.subst (leafSubst rhs)
      rw [leafSubst_fixes_term rhs t (hfresh x t ht)]
      simp [leafSubst, ht]
    · subst e
      change t.subst (leafSubst rhs) = leafSubst rhs x
      rw [leafSubst_fixes_term rhs t (hfresh x t ht)]
      simp [leafSubst, ht]
  · intro ρ hρ
    refine ⟨ρ, fun x => ?_⟩
    cases hx : rhs x with
    | none => simp [leafSubst, hx]
    | some t =>
      have hs : ρ x = t.subst ρ := by
        rcases hcover x t hx with he | he
        · exact hρ _ he
        · exact (hρ _ he).symm
      simpa [leafSubst, hx] using hs

end FreshLeafUnifier


namespace Tagged

variable {Base : Type v} {ι : Type u}

/-- The selected end of a wire determines its base port. In the
input-cut orientation, linking a centre occurrence to a wire fixes
the wire's index, not merely its sign or its residual support. -/
theorem linked_wire_input_index (X : SignedInterface Base) (j k : ℕ)
    (P : ι → Clause (ℕ × Base))
    {δ : TranscendentalSyntax.Interaction (ι ⊕ {b // b ∈ X.ports})}
    (h : δ.Admissible (Sum.elim P (wireClause X j k))
      (fun s => s ∈ (X.tagged j).ports))
    {o : Occurrence} {n : ℕ} {a : Literal (ℕ × Base)}
    (b : {b // b ∈ X.ports})
    (ha : δ.literal (Sum.elim P (wireClause X j k)) o = some a)
    (hi : δ.instances[n]? = some (.inr b))
    (hl : δ.Linked o ⟨n, 0⟩) : a.symbol = (j, b.1) := by
  have hb : δ.literal (Sum.elim P (wireClause X j k)) ⟨n, 0⟩ =
      some ⟨(X.sign b).flip, (j, b.1), .var 0⟩ :=
    Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hi, rfl⟩)
  obtain ⟨a', b', ha', hb', _, _, he⟩ :=
    (linksMatch_of_admissible h).literals_of_linked hl
  rw [ha] at ha'
  rw [hb] at hb'
  cases ha'
  cases hb'
  exact he

/-- The output-cut orientation has the same determinacy of the
base port. -/
theorem linked_wire_output_index (X : SignedInterface Base) (i j : ℕ)
    (P : ι → Clause (ℕ × Base))
    {δ : TranscendentalSyntax.Interaction (ι ⊕ {b // b ∈ X.ports})}
    (h : δ.Admissible (Sum.elim P (wireClause X i j))
      (fun s => s ∈ (X.tagged j).ports))
    {o : Occurrence} {n : ℕ} {a : Literal (ℕ × Base)}
    (b : {b // b ∈ X.ports})
    (ha : δ.literal (Sum.elim P (wireClause X i j)) o = some a)
    (hi : δ.instances[n]? = some (.inr b))
    (hl : δ.Linked o ⟨n, 1⟩) : a.symbol = (j, b.1) := by
  have hb : δ.literal (Sum.elim P (wireClause X i j)) ⟨n, 1⟩ =
      some ⟨X.sign b, (j, b.1), .var 0⟩ :=
    Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hi, rfl⟩)
  obtain ⟨a', b', ha', hb', _, _, he⟩ :=
    (linksMatch_of_admissible h).literals_of_linked hl
  rw [ha] at ha'
  rw [hb] at hb'
  cases ha'
  cases hb'
  exact he

end Tagged


section SlotAssignments

variable {Symbol : Type v} {L : Type u}

/-- Given the distinct noncentre instance numbers and the centre
terms to be transmitted, assign each leaf's slot(n,0) to its term
renamed into the centre's slots. -/
noncomputable def slotLeafRhs (number : L → ℕ) (c : ℕ)
    (t : L → Term Symbol) (x : ℕ) : Option (Term Symbol) := by
  classical
  exact if h : ∃ l, slot (number l) 0 = x then
    some ((t (Classical.choose h)).rename (slot c))
  else none

theorem slotLeafRhs_at (number : L → ℕ) (c : ℕ) (t : L → Term Symbol)
    (hinj : Function.Injective number) (l : L) :
    slotLeafRhs number c t (slot (number l) 0) = some ((t l).rename (slot c)) := by
  classical
  unfold slotLeafRhs
  have hex : ∃ l', slot (number l') 0 = slot (number l) 0 := ⟨l, rfl⟩
  rw [dite_eq_left hex]
  congr 2
  exact congrArg t (hinj (slot_injective (Classical.choose_spec hex)).1)

theorem slotLeafRhs_none_centre (number : L → ℕ) (c : ℕ) (t : L → Term Symbol)
    (haway : ∀ l, number l ≠ c) (x : ℕ) :
    slotLeafRhs number c t (slot c x) = none := by
  classical
  unfold slotLeafRhs
  rw [dite_eq_right]
  rintro ⟨l, hl⟩
  exact haway l (slot_injective hl).1

theorem slotLeafRhs_some (number : L → ℕ) (c : ℕ) (t : L → Term Symbol)
    {x : ℕ} {s : Term Symbol}
    (h : slotLeafRhs number c t x = some s) :
    ∃ l, x = slot (number l) 0 ∧ s = (t l).rename (slot c) := by
  classical
  unfold slotLeafRhs at h
  split at h
  · rename_i hex
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).symm, (Option.some.inj h).symm⟩
  · cases h

/-- Equations of a wire-star, written without reference to any
chosen enumeration of its leaves, admit a principal substitution
which leaves all centre slots unchanged. -/
theorem slotLeafSubst_principal (number : L → ℕ) (c : ℕ) (t : L → Term Symbol)
    (hinj : Function.Injective number) (haway : ∀ l, number l ≠ c)
    (E : List (FiniteUnification.Equation Symbol))
    (heq : ∀ e ∈ E, ∃ l, e = (.var (slot (number l) 0), (t l).rename (slot c)) ∨
      e = ((t l).rename (slot c), .var (slot (number l) 0)))
    (hcover : ∀ l, (Term.var (slot (number l) 0), (t l).rename (slot c)) ∈ E ∨
      ((t l).rename (slot c), Term.var (slot (number l) 0)) ∈ E) :
    FiniteUnification.Principal E (leafSubst (slotLeafRhs number c t)) := by
  apply leafSubst_principal
  · intro e he
    obtain ⟨l, hl⟩ := heq e he
    exact ⟨_, _, slotLeafRhs_at number c t hinj l, hl⟩
  · intro x s hs
    obtain ⟨l, rfl, rfl⟩ := slotLeafRhs_some number c t hs
    exact hcover l
  · intro x s hs y hy
    obtain ⟨l, _, rfl⟩ := slotLeafRhs_some number c t hs
    change y ∈ ((t l).subst fun z => Term.var (slot c z)).vars at hy
    obtain ⟨z, _, hz⟩ := Term.mem_vars_subst.1 hy
    simp only [Term.vars, List.mem_singleton] at hz
    rw [hz]
    exact slotLeafRhs_none_centre number c t haway z

/-- A centre item is preserved after standardizing its variables
apart and applying the leaf substitution. -/
theorem slotLeafSubst_fixes_centre (number : L → ℕ) (c : ℕ) (t : L → Term Symbol)
    (haway : ∀ l, number l ≠ c) (x : Item Symbol) :
    (x.rename (slot c)).subst (leafSubst (slotLeafRhs number c t)) = x.rename (slot c) := by
  have h : ∀ y ∈ (x.rename (slot c)).vars,
      leafSubst (slotLeafRhs number c t) y = Term.var y := by
    intro y hy
    change y ∈ (x.subst fun z => Term.var (slot c z)).vars at hy
    obtain ⟨z, _, hz⟩ := Item.mem_vars_subst.1 hy
    simp only [Term.vars, List.mem_singleton] at hz
    rw [hz]
    simp [leafSubst, slotLeafRhs_none_centre number c t haway z]
  calc
    _ = (x.rename (slot c)).subst Term.var := Item.subst_congr h
    _ = x.rename (slot c) := by cases x <;> simp [Item.rename, Item.subst, Literal.subst, Term.subst_id]

end SlotAssignments


/-- A linked pair of actual occurrences contributes the corresponding
equation, irrespective of the stored orientation of the link. -/
theorem linked_equation_mem {I : Type u} {Symbol : Type v}
    (P : I → Clause Symbol) {δ : TranscendentalSyntax.Interaction I}
    {o o' : Occurrence} {a b : Literal Symbol}
    (ha : δ.literal P o = some a) (hb : δ.literal P o' = some b)
    (hl : δ.Linked o o') :
    (a.arg.rename (slot o.inst), b.arg.rename (slot o'.inst)) ∈ δ.equations P ∨
      (b.arg.rename (slot o'.inst), a.arg.rename (slot o.inst)) ∈ δ.equations P := by
  unfold Interaction.equations
  rcases hl with hl | hl
  · exact Or.inl (List.mem_filterMap.2 ⟨(o, o'), hl, by
      simp [Interaction.argument, ha, hb]⟩)
  · exact Or.inr (List.mem_filterMap.2 ⟨(o', o), hl, by
      simp [Interaction.argument, ha, hb]⟩)


/-- A numbered star whose links are exactly the specified centre/leaf
pairs has the slot-assignment principal unifier. Unlike the
equation-list lemma, this statement takes the native interaction
and literal lookups as its inputs. -/
theorem slotLeafSubst_principal_of_links {I : Type u} {L : Type w}
    {Symbol : Type v} (P : I → Clause Symbol)
    (δ : TranscendentalSyntax.Interaction I) (c k : ℕ)
    (number pos : L → ℕ) (a b : L → Literal Symbol)
    (hinj : Function.Injective number) (haway : ∀ l, number l ≠ c)
    (ha : ∀ l, δ.literal P ⟨c, pos l⟩ = some (a l))
    (hb : ∀ l, δ.literal P ⟨number l, k⟩ = some (b l))
    (hbarg : ∀ l, (b l).arg = Term.var 0)
    (hlinks : ∀ e ∈ δ.links, ∃ l,
      e = (⟨c, pos l⟩, ⟨number l, k⟩) ∨
      e = (⟨number l, k⟩, ⟨c, pos l⟩))
    (hcover : ∀ l, δ.Linked ⟨c, pos l⟩ ⟨number l, k⟩) :
    FiniteUnification.Principal (δ.equations P)
      (leafSubst (slotLeafRhs number c (fun l => (a l).arg))) := by
  apply slotLeafSubst_principal number c (fun l => (a l).arg) hinj haway
  · intro e he
    unfold Interaction.equations at he
    obtain ⟨edge, hedge, he⟩ := List.mem_filterMap.1 he
    obtain ⟨l, hl | hl⟩ := hlinks edge hedge
    · subst edge
      refine ⟨l, Or.inr ?_⟩
      simpa [Interaction.argument, ha l, hb l, hbarg l, Term.rename] using he.symm
    · subst edge
      refine ⟨l, Or.inl ?_⟩
      simpa [Interaction.argument, ha l, hb l, hbarg l, Term.rename] using he.symm
  · intro l
    have h := linked_equation_mem P (ha l) (hb l) (hcover l)
    simpa [hbarg l, Term.rename] using h.symm



/-- For a classified accepted star, each ordinary selected position
provides its literal, and the leaf provides a literal with argument
var 0. This yields an explicit principal substitution for the
entire native equation list, including the case of no selected
positions. -/
theorem leafCut_principal {I : Type u} {J : Type w} {Symbol : Type v}
    (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (k c : ℕ) {δ : TranscendentalSyntax.Interaction (I ⊕ J)}
    (h : δ.Accepted (Sum.elim P Q) A .closed)
    (hc : IsCentre δ c)
    (hstar : ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n))
    (hcross : ∀ l ∈ δ.links, (IsCentre δ l.1.inst ∧ ¬ IsCentre δ l.2.inst) ∨
      (IsCentre δ l.2.inst ∧ ¬ IsCentre δ l.1.inst))
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k)
    (harg : ∀ j a, (Q j)[k]? = some (Item.literal a) → a.arg = Term.var 0) :
    ∃ μ : Nat → Term Symbol,
      FiniteUnification.Principal (δ.equations (Sum.elim P Q)) μ ∧
      (∀ x : Item Symbol, (x.rename (slot c)).subst μ = x.rename (slot c)) ∧
      ∀ p : CentrePosition P Q A δ c, ∀ a : Literal Symbol,
        δ.literal (Sum.elim P Q) ⟨c, p.1⟩ = some a →
        μ (slot (centreLeafEquiv P Q A k c h hc hstar hcross hpos p).1 0) =
          a.arg.rename (slot c) := by
  classical
  let E := centreLeafEquiv P Q A k c h hc hstar hcross hpos
  let number := fun p : CentrePosition P Q A δ c => (E p).1.val
  let a := fun p : CentrePosition P Q A δ c => Classical.choose p.2
  have ha (p : CentrePosition P Q A δ c) :
      δ.literal (Sum.elim P Q) ⟨c, p.1⟩ = some (a p) :=
    (Classical.choose_spec p.2).1
  have hl (p : CentrePosition P Q A δ c) : δ.Linked ⟨c, p.1⟩ ⟨number p, k⟩ :=
    centreLeafEquiv_linked P Q A k c h hc hstar hcross hpos p
  have hleaf (p : CentrePosition P Q A δ c) :
      ∃ b : Literal Symbol, δ.literal (Sum.elim P Q) ⟨number p, k⟩ = some b ∧
        b.arg = Term.var 0 := by
    obtain ⟨a', b, ha', hb, hs, _⟩ :=
      (linksMatch_of_admissible h.admissible).literals_of_linked (hl p)
    obtain ⟨j, hj, hitem⟩ :=
      Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hb)
    cases j with
    | inl j =>
      have hn : ¬ IsCentre δ (number p) :=
        ((hstar (number p) (E p).1.isLt).resolve_left (E p).2).1
      exact False.elim (hn ⟨j, hj⟩)
    | inr j => exact ⟨b, hb, harg j b hitem⟩
  let b := fun p => Classical.choose (hleaf p)
  have hb (p : CentrePosition P Q A δ c) :=
    (Classical.choose_spec (hleaf p)).1
  have hbarg (p : CentrePosition P Q A δ c) :=
    (Classical.choose_spec (hleaf p)).2
  have hinj : Function.Injective number := by
    intro p q he
    apply E.injective
    exact Subtype.ext (Fin.ext he)
  have haway (p : CentrePosition P Q A δ c) : number p ≠ c := (E p).2
  let μ := leafSubst (slotLeafRhs number c (fun p => (a p).arg))
  refine ⟨μ, ?_, ?_, ?_⟩
  · exact slotLeafSubst_principal_of_links (Sum.elim P Q) δ c k number
      (fun p => p.1) a b hinj haway ha hb hbarg
      (centreLeafEquiv_links P Q A k c h hc hstar hcross hpos) hl
  · exact slotLeafSubst_fixes_centre number c (fun p => (a p).arg) haway
  · intro p a' ha'
    have he : a p = a' := Option.some.inj ((ha p).symm.trans ha')
    change μ (slot (number p) 0) = a'.arg.rename (slot c)
    unfold μ leafSubst
    rw [slotLeafRhs_at number c (fun p => (a p).arg) hinj p, he]
    rfl


namespace Tagged

variable {Base : Type v} {I : Type u}

/-- The actual equation at the input end of an attached wire has
the centre argument on one side and its leaf variable on the other. -/
theorem linked_wire_input_equation (X : SignedInterface Base) (j k : ℕ)
    (P : I → Clause (ℕ × Base))
    {δ : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ X.ports})}
    {o : Occurrence} {n : ℕ} {a : Literal (ℕ × Base)}
    (b : {b // b ∈ X.ports})
    (ha : δ.literal (Sum.elim P (wireClause X j k)) o = some a)
    (hi : δ.instances[n]? = some (.inr b))
    (hl : δ.Linked o ⟨n, 0⟩) :
    (Term.var (slot n 0), a.arg.rename (slot o.inst)) ∈
        δ.equations (Sum.elim P (wireClause X j k)) ∨
      (a.arg.rename (slot o.inst), Term.var (slot n 0)) ∈
        δ.equations (Sum.elim P (wireClause X j k)) := by
  have hb : δ.literal (Sum.elim P (wireClause X j k)) ⟨n, 0⟩ =
      some ⟨(X.sign b).flip, (j, b.1), .var 0⟩ :=
    Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hi, rfl⟩)
  exact (linked_equation_mem _ ha hb hl).symm

/-- Likewise for the output end of the wire. -/
theorem linked_wire_output_equation (X : SignedInterface Base) (i j : ℕ)
    (P : I → Clause (ℕ × Base))
    {δ : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ X.ports})}
    {o : Occurrence} {n : ℕ} {a : Literal (ℕ × Base)}
    (b : {b // b ∈ X.ports})
    (ha : δ.literal (Sum.elim P (wireClause X i j)) o = some a)
    (hi : δ.instances[n]? = some (.inr b))
    (hl : δ.Linked o ⟨n, 1⟩) :
    (Term.var (slot n 0), a.arg.rename (slot o.inst)) ∈
        δ.equations (Sum.elim P (wireClause X i j)) ∨
      (a.arg.rename (slot o.inst), Term.var (slot n 0)) ∈
        δ.equations (Sum.elim P (wireClause X i j)) := by
  have hb : δ.literal (Sum.elim P (wireClause X i j)) ⟨n, 1⟩ =
      some ⟨X.sign b, (j, b.1), .var 0⟩ :=
    Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hi, rfl⟩)
  exact (linked_equation_mem _ ha hb hl).symm

end Tagged

end SeriesAtOne
end Contraction
