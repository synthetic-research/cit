import Contraction.SeriesAtOneWireExpansion

/-!
# Comparing numbered stars

Use an optional selected source position as the common index type:
none denotes the centre, some p its unique attached leaf.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne

universe u v w z
variable {I : Type u} {J : Type w} {Symbol : Type v}
  {δ δ' : TranscendentalSyntax.Interaction (I ⊕ J)}

/-- The selected positions in two copies of the same centre clause
are identified by their actual position numbers. -/
def centreSourceEquiv (P : I → Clause Symbol) (Q : J → Clause Symbol)
    (A : Symbol → Prop) (c : ℕ) (i : I)
    (hi : δ.instances[c]? = some (.inl i)) :
    CentrePosition P Q A δ c ≃ SelectedSourcePosition (P i) A where
  toFun p := ⟨p.1, by
    obtain ⟨a, ha, hs⟩ := p.2
    obtain ⟨j, hj, hitem⟩ :=
      Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
    rw [hi] at hj
    cases hj
    exact ⟨a, hitem, hs⟩⟩
  invFun p := ⟨p.1, by
    obtain ⟨a, ha, hs⟩ := p.2
    exact ⟨a, Interaction.literal_eq_some.2
      (Interaction.item_eq_some.2 ⟨.inl i, hi, ha⟩), hs⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A centre plus its leaves enumerates every instance exactly once. -/
noncomputable def starNumbering {S : Type z} (c : ℕ) (hc : c < δ.instances.length)
    (E : S ≃ LeafInstance δ c) :
    Option S ≃ Fin δ.instances.length := by
  classical
  let f : Option S → Fin δ.instances.length := fun x =>
    match x with
    | none => ⟨c, hc⟩
    | some p => (E p).1
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some q => exact False.elim ((E q).2 (congrArg Fin.val h).symm)
    | some p =>
      cases y with
      | none => exact False.elim ((E p).2 (congrArg Fin.val h))
      | some q => exact congrArg some (E.injective (Subtype.ext h))
  · intro n
    by_cases hn : n.val = c
    · exact ⟨none, Fin.ext hn.symm⟩
    · let q : LeafInstance δ c := ⟨n, hn⟩
      exact ⟨some (E.symm q), congrArg Subtype.val (E.apply_symm_apply q)⟩

@[simp] theorem starNumbering_none {S : Type z} (c : ℕ) (hc : c < δ.instances.length)
    (E : S ≃ LeafInstance δ c) :
    starNumbering c hc E none = ⟨c, hc⟩ := rfl

@[simp] theorem starNumbering_some {S : Type z} (c : ℕ) (hc : c < δ.instances.length)
    (E : S ≃ LeafInstance δ c) (p : S) :
    starNumbering c hc E (some p) = (E p).1 := rfl

/-- Isomorphism of two stars described on one common position type.
The link characterization is orientation independent. -/
noncomputable def starInstanceIso {S : Type z}
    (e : Option S ≃ Fin δ.instances.length)
    (e' : Option S ≃ Fin δ'.instances.length)
    (pos : S → ℕ) (k : ℕ)
    (hlabel : ∀ x, δ'.instances[e' x] = δ.instances[e x])
    (hlinks : ∀ x y : Option S, ∀ p q : ℕ,
      δ.Linked ⟨e x, p⟩ ⟨e y, q⟩ ↔
        (∃ s, x = none ∧ y = some s ∧ p = pos s ∧ q = k) ∨
        (∃ s, y = none ∧ x = some s ∧ q = pos s ∧ p = k))
    (hlinks' : ∀ x y : Option S, ∀ p q : ℕ,
      δ'.Linked ⟨e' x, p⟩ ⟨e' y, q⟩ ↔
        (∃ s, x = none ∧ y = some s ∧ p = pos s ∧ q = k) ∨
        (∃ s, y = none ∧ x = some s ∧ q = pos s ∧ p = k)) :
    InstanceIso δ δ' where
  toEquiv := e.symm.trans e'
  index_eq n := by
    have h := hlabel (e.symm n)
    exact h.trans (congrArg (fun m : Fin δ.instances.length => δ.instances[m.val]) (e.apply_symm_apply n))
  linked_iff n m p q := by
    have h := (hlinks (e.symm n) (e.symm m) p q).trans
      (hlinks' (e.symm n) (e.symm m) p q).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h


/-- Read the link pattern of an accepted star in the common optional
source-position indexing. -/
theorem starNumbering_linked {S : Type z}
    (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (k c : ℕ) (hc' : c < δ.instances.length)
    (h : δ.Accepted (Sum.elim P Q) A .closed)
    (hc : IsCentre δ c)
    (hstar : ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n))
    (hcross : ∀ l ∈ δ.links, (IsCentre δ l.1.inst ∧ ¬ IsCentre δ l.2.inst) ∨
      (IsCentre δ l.2.inst ∧ ¬ IsCentre δ l.1.inst))
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k)
    (d : S ≃ CentrePosition P Q A δ c)
    (x y : Option S) (p q : ℕ) :
    let E := centreLeafEquiv P Q A k c h hc hstar hcross hpos
    let e := starNumbering c hc' (d.trans E)
    δ.Linked ⟨e x, p⟩ ⟨e y, q⟩ ↔
      (∃ s, x = none ∧ y = some s ∧ p = (d s).1 ∧ q = k) ∨
      (∃ s, y = none ∧ x = some s ∧ q = (d s).1 ∧ p = k) := by
  let E := centreLeafEquiv P Q A k c h hc hstar hcross hpos
  let e := starNumbering c hc' (d.trans E)
  change δ.Linked ⟨e x, p⟩ ⟨e y, q⟩ ↔ _
  have hpair (s : S) : δ.Linked ⟨e none, (d s).1⟩ ⟨e (some s), k⟩ :=
    centreLeafEquiv_linked P Q A k c h hc hstar hcross hpos (d s)
  have aux (x y : Option S) (p q : ℕ)
      (he : (⟨e x, p⟩, ⟨e y, q⟩) ∈ δ.links) :
      (∃ s, x = none ∧ y = some s ∧ p = (d s).1 ∧ q = k) ∨
      (∃ s, y = none ∧ x = some s ∧ q = (d s).1 ∧ p = k) := by
    obtain ⟨t, ht | ht⟩ := centreLeafEquiv_links P Q A k c h hc hstar hcross hpos _ he
    · let s := d.symm t
      have hs : d s = t := d.apply_symm_apply t
      have hx := congrArg Prod.fst ht
      have hy := congrArg Prod.snd ht
      have hxn : x = none := e.injective (Fin.ext (congrArg Occurrence.inst hx))
      have hyn : y = some s := by
        apply e.injective
        apply Fin.ext
        change (e y).val = (E (d s)).1.val
        rw [hs]
        exact congrArg Occurrence.inst hy
      exact Or.inl ⟨s, hxn, hyn, by rw [hs]; exact congrArg Occurrence.pos hx,
        congrArg Occurrence.pos hy⟩
    · let s := d.symm t
      have hs : d s = t := d.apply_symm_apply t
      have hx := congrArg Prod.fst ht
      have hy := congrArg Prod.snd ht
      have hyn : y = none := e.injective (Fin.ext (congrArg Occurrence.inst hy))
      have hxn : x = some s := by
        apply e.injective
        apply Fin.ext
        change (e x).val = (E (d s)).1.val
        rw [hs]
        exact congrArg Occurrence.inst hx
      exact Or.inr ⟨s, hyn, hxn, by rw [hs]; exact congrArg Occurrence.pos hy,
        congrArg Occurrence.pos hx⟩
  constructor
  · intro hl
    rcases hl with hl | hl
    · exact aux x y p q hl
    · exact (aux y x q p hl).symm
  · rintro (⟨s, rfl, rfl, rfl, rfl⟩ | ⟨s, rfl, rfl, rfl, rfl⟩)
    · exact hpair s
    · exact (hpair s).symm



/-- The matched leaf's source label is determined by the selected
centre literal, whenever selected leaf heads determine leaf indices. -/
theorem matchedLeaf_label
    (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (k c : ℕ) (i : I) (hi : δ.instances[c]? = some (.inl i))
    (h : δ.Accepted (Sum.elim P Q) A .closed)
    (hc : IsCentre δ c)
    (hstar : ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n))
    (hcross : ∀ l ∈ δ.links, (IsCentre δ l.1.inst ∧ ¬ IsCentre δ l.2.inst) ∨
      (IsCentre δ l.2.inst ∧ ¬ IsCentre δ l.1.inst))
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k)
    (p : SelectedSourcePosition (P i) A) (a : Literal Symbol)
    (ha : (P i)[p.1]? = some (Item.literal a)) :
    let E := centreLeafEquiv P Q A k c h hc hstar hcross hpos
    let d := (centreSourceEquiv P Q A c i hi).symm
    ∃ j b, δ.instances[(E (d p)).1.val]? = some (.inr j) ∧
      (Q j)[k]? = some (Item.literal b) ∧ a.symbol = b.symbol := by
  let E := centreLeafEquiv P Q A k c h hc hstar hcross hpos
  let d := (centreSourceEquiv P Q A c i hi).symm
  have hl := centreLeafEquiv_linked P Q A k c h hc hstar hcross hpos (d p)
  have ha' : δ.literal (Sum.elim P Q) ⟨c, (d p).1⟩ = some a :=
    Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inl i, hi, ha⟩)
  obtain ⟨a', b, hca, hb, _, _, he⟩ :=
    (linksMatch_of_admissible h.admissible).literals_of_linked hl
  rw [ha'] at hca
  cases hca
  obtain ⟨j, hj, hitem⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hb)
  cases j with
  | inl j =>
    have hn := ((hstar (E (d p)).1.val (E (d p)).1.isLt).resolve_left (E (d p)).2).1
    exact False.elim (hn ⟨j, hj⟩)
  | inr j => exact ⟨j, b, hj, hitem, he⟩

/-- Two classified stars with the same source index are isomorphic
if a leaf's selected literal head uniquely determines its label.
This does not assume a canonical enumeration of positions. -/
theorem leafCut_isomorphic
    (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (k c c' : ℕ) (i : I)
    (hi : δ.instances[c]? = some (.inl i))
    (hi' : δ'.instances[c']? = some (.inl i))
    (h : δ.Accepted (Sum.elim P Q) A .closed)
    (h' : δ'.Accepted (Sum.elim P Q) A .closed)
    (hstar : ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n))
    (hstar' : ∀ n < δ'.instances.length, n = c' ∨ (¬ IsCentre δ' n ∧ δ'.Adjacent c' n))
    (hcross : ∀ l ∈ δ.links, (IsCentre δ l.1.inst ∧ ¬ IsCentre δ l.2.inst) ∨
      (IsCentre δ l.2.inst ∧ ¬ IsCentre δ l.1.inst))
    (hcross' : ∀ l ∈ δ'.links, (IsCentre δ' l.1.inst ∧ ¬ IsCentre δ' l.2.inst) ∨
      (IsCentre δ' l.2.inst ∧ ¬ IsCentre δ' l.1.inst))
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k)
    (hdet : ∀ j j' a b, (Q j)[k]? = some (Item.literal a) →
      (Q j')[k]? = some (Item.literal b) → a.symbol = b.symbol → j = j') :
    TranscendentalSyntax.Interaction.Isomorphic δ δ' := by
  let hc : IsCentre δ c := ⟨i, hi⟩
  let hc' : IsCentre δ' c' := ⟨i, hi'⟩
  let ht := (List.getElem?_eq_some_iff.1 hi).1
  let ht' := (List.getElem?_eq_some_iff.1 hi').1
  let E := centreLeafEquiv P Q A k c h hc hstar hcross hpos
  let E' := centreLeafEquiv P Q A k c' h' hc' hstar' hcross' hpos
  let d := (centreSourceEquiv P Q A c i hi).symm
  let d' := (centreSourceEquiv P Q A c' i hi').symm
  let e := starNumbering c ht (d.trans E)
  let e' := starNumbering c' ht' (d'.trans E')
  have hl (x : Option (SelectedSourcePosition (P i) A)) :
      δ'.instances[e' x] = δ.instances[e x] := by
    cases x with
    | none =>
      change δ'.instances[c'] = δ.instances[c]
      exact ((List.getElem?_eq_some_iff.1 hi').2).trans
        ((List.getElem?_eq_some_iff.1 hi).2).symm
    | some p =>
      obtain ⟨a, ha, _⟩ := p.2
      obtain ⟨j, b, hj, hb, he⟩ := matchedLeaf_label P Q A k c i hi h hc hstar hcross hpos p a ha
      obtain ⟨j', b', hj', hb', he'⟩ := matchedLeaf_label P Q A k c' i hi' h' hc' hstar' hcross' hpos p a ha
      have hjj := hdet j j' b b' hb hb' (he.symm.trans he')
      change δ'.instances[(E' (d' p)).1.val] = δ.instances[(E (d p)).1.val]
      rw [(List.getElem?_eq_some_iff.1 hj').2, (List.getElem?_eq_some_iff.1 hj).2, hjj]
  apply (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible h.admissible)
    (linksAtInstances_of_admissible h'.admissible)).2
  refine ⟨starInstanceIso e e' (fun p => p.1) k hl ?_ ?_⟩
  · exact starNumbering_linked P Q A k c ht h hc hstar hcross hpos d
  · exact starNumbering_linked P Q A k c' ht' h' hc' hstar' hcross' hpos d'



/-- A classified star can be recentered at any known ordinary
source occurrence, because there is only one such occurrence. -/
theorem star_at_centre (c : ℕ) (hc' : c < δ.instances.length)
    (hc : IsCentre δ c)
    (hs : ∃ d, d < δ.instances.length ∧ IsCentre δ d ∧
      ∀ n < δ.instances.length, n = d ∨ (¬ IsCentre δ n ∧ δ.Adjacent d n)) :
    ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n) := by
  obtain ⟨d, _, _, hd⟩ := hs
  have he : c = d := (hd c hc').resolve_right (fun hh => hh.1 hc)
  rw [he]
  exact hd

namespace Tagged

variable {Base : Type v}

/-- A wire's selected head determines its source index. -/
theorem wire_input_label_unique (X : SignedInterface Base) (j k : ℕ)
    (b b' : {b // b ∈ X.ports}) (a a' : Literal (ℕ × Base))
    (ha : (wireClause X j k b)[0]? = some (Item.literal a))
    (ha' : (wireClause X j k b')[0]? = some (Item.literal a'))
    (he : a.symbol = a'.symbol) : b = b' := by
  have h₁ := Item.literal.inj (Option.some.inj ha)
  have h₂ := Item.literal.inj (Option.some.inj ha')
  rw [← h₁, ← h₂] at he
  exact Subtype.ext (congrArg Prod.snd he)

theorem wire_output_label_unique (X : SignedInterface Base) (i j : ℕ)
    (b b' : {b // b ∈ X.ports}) (a a' : Literal (ℕ × Base))
    (ha : (wireClause X i j b)[1]? = some (Item.literal a))
    (ha' : (wireClause X i j b')[1]? = some (Item.literal a'))
    (he : a.symbol = a'.symbol) : b = b' := by
  have h₁ := Item.literal.inj (Option.some.inj ha)
  have h₂ := Item.literal.inj (Option.some.inj ha')
  rw [← h₁, ← h₂] at he
  exact Subtype.ext (congrArg Prod.snd he)

/-- Any two accepted right-wire cuts with the same ordinary source
are isomorphic, regardless of their instance numbering. -/
theorem wire_input_isomorphic (X Y : SignedInterface Base) {i j k : ℕ}
    (hij : i ≠ j) (hjk : j ≠ k) (P : I → Clause (ℕ × Base))
    (hP : ∀ x a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged i) (Y.tagged j) a.symbol a.sign)
    {δ δ' : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ Y.ports})}
    (h : δ.Accepted (Sum.elim P (wireClause Y j k))
      (fun s => s ∈ (Y.tagged j).ports) .closed)
    (h' : δ'.Accepted (Sum.elim P (wireClause Y j k))
      (fun s => s ∈ (Y.tagged j).ports) .closed)
    (c c' : ℕ) (x : I)
    (hx : δ.instances[c]? = some (.inl x))
    (hx' : δ'.instances[c']? = some (.inl x)) :
    TranscendentalSyntax.Interaction.Isomorphic δ δ' := by
  apply leafCut_isomorphic P (wireClause Y j k) _ 0 c c' x hx hx' h h'
  · exact star_at_centre c (List.getElem?_eq_some_iff.1 hx).1 ⟨x, hx⟩
      (wire_input_star X Y hij hjk P hP h)
  · exact star_at_centre c' (List.getElem?_eq_some_iff.1 hx').1 ⟨x, hx'⟩
      (wire_input_star X Y hij hjk P hP h')
  · exact leafCut_crossing P (wireClause Y j k) _ h.admissible
      (fun x y a b ha hb _ => tagged_bound_not_complementary X Y hij a b (hP x a ha) (hP y b hb))
      (fun x y a b ha hb _ => tagged_bound_not_complementary Y Y hjk a b
        (wireClause_bound Y j k x a ha) (wireClause_bound Y j k y b hb))
  · exact leafCut_crossing P (wireClause Y j k) _ h'.admissible
      (fun x y a b ha hb _ => tagged_bound_not_complementary X Y hij a b (hP x a ha) (hP y b hb))
      (fun x y a b ha hb _ => tagged_bound_not_complementary Y Y hjk a b
        (wireClause_bound Y j k x a ha) (wireClause_bound Y j k y b hb))
  · intro b p a hp hs
    exact wire_selected_input_position Y hjk b hp hs
  · exact wire_input_label_unique Y j k

/-- The same uniqueness theorem for left-wire cuts. -/
theorem wire_output_isomorphic (X Y : SignedInterface Base) {i j k : ℕ}
    (hij : i ≠ j) (hjk : j ≠ k) (P : I → Clause (ℕ × Base))
    (hP : ∀ x a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged j) (Y.tagged k) a.symbol a.sign)
    {δ δ' : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ X.ports})}
    (h : δ.Accepted (Sum.elim P (wireClause X i j))
      (fun s => s ∈ (X.tagged j).ports) .closed)
    (h' : δ'.Accepted (Sum.elim P (wireClause X i j))
      (fun s => s ∈ (X.tagged j).ports) .closed)
    (c c' : ℕ) (x : I)
    (hx : δ.instances[c]? = some (.inl x))
    (hx' : δ'.instances[c']? = some (.inl x)) :
    TranscendentalSyntax.Interaction.Isomorphic δ δ' := by
  apply leafCut_isomorphic P (wireClause X i j) _ 1 c c' x hx hx' h h'
  · exact star_at_centre c (List.getElem?_eq_some_iff.1 hx).1 ⟨x, hx⟩
      (wire_output_star X Y hij hjk P hP h)
  · exact star_at_centre c' (List.getElem?_eq_some_iff.1 hx').1 ⟨x, hx'⟩
      (wire_output_star X Y hij hjk P hP h')
  · exact leafCut_crossing P (wireClause X i j) _ h.admissible
      (fun x y a b ha hb _ => tagged_bound_not_complementary X Y hjk a b (hP x a ha) (hP y b hb))
      (fun x y a b ha hb _ => tagged_bound_not_complementary X X hij a b
        (wireClause_bound X i j x a ha) (wireClause_bound X i j y b hb))
  · exact leafCut_crossing P (wireClause X i j) _ h'.admissible
      (fun x y a b ha hb _ => tagged_bound_not_complementary X Y hjk a b (hP x a ha) (hP y b hb))
      (fun x y a b ha hb _ => tagged_bound_not_complementary X X hij a b
        (wireClause_bound X i j x a ha) (wireClause_bound X i j y b hb))
  · intro b p a hp hs
    exact wire_selected_output_position X hij b hp hs
  · exact wire_output_label_unique X i j

end Tagged

end SeriesAtOne
end Contraction
