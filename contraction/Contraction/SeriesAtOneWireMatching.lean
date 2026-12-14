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
open scoped ENNReal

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

/-- At a noncentre link end, the position is the unique selected
leaf position. -/
theorem leaf_endpoint_position {o : Occurrence}
    (ho : o ∈ δ.endpoints) (hn : ¬ IsCentre δ o.inst) : o.pos = k := by
  obtain ⟨a, ha, hs, _⟩ := h.admissible.hasPartner_of_mem_endpoints ho
  obtain ⟨j, hj, hp⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
  cases j with
  | inl j => exact False.elim (hn ⟨j, hj⟩)
  | inr j => exact hpos j o.pos a hp hs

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
  let n : LeafInstance δ c := ⟨⟨o.inst, hlt⟩, fun he => hn (he.symm ▸ hc)⟩
  refine ⟨n, ?_⟩
  have he : o = ⟨n.1, k⟩ := by cases o; simp_all [n]
  exact he ▸ ho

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
    have e : o = ⟨c, o.pos⟩ := by cases o; simp_all
    have e' : o' = ⟨n.1, k⟩ := by cases o'; simp_all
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

end Matching
end SeriesAtOne
end Contraction
