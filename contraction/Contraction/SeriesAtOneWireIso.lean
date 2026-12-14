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
    rw [Equiv.apply_symm_apply] at h
    exact h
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


end SeriesAtOne
end Contraction
