import Contraction.SeriesAtOneWireMatching

/-!
# Residual transport through wire stars

Separate the bijection of surviving numbered occurrences from the
choice of principal unifier. The residual is a list modulo
permutation, not a set of distinct items.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne

universe u v w
variable {I : Type u} {Symbol : Type v}

/-- Standardizing a clause apart at any instance slot preserves its
configuration. The extension is needed only on its finite variables. -/
theorem slot_configuration (L : Clause Symbol) (c : ℕ) :
    Configuration.mk (L.map (Item.rename (slot c))) = Configuration.mk L := by
  classical
  let S := varSet L
  let V := S ∪ S.image (slot c)
  obtain ⟨p, hp, _⟩ := exists_perm_extend
    (S := S) (V := V) (f := slot c) Finset.subset_union_left
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    (fun _ _ _ _ h => (slot_injective h).2)
  have he : L.map (Item.rename (slot c)) = L.map (Item.rename p) := by
    apply List.map_congr_left
    intro e he
    exact Item.subst_congr fun x hx => by rw [hp x (mem_varSet.2 ⟨e, he, hx⟩)]
  rw [he, Configuration.mk_map_rename]

/-- The executable choice of principal unifier has the same residual
configuration as any explicit principal substitution. -/
theorem residual_configuration_principal [DecidableEq Symbol]
    (P : I → Clause Symbol) (δ : TranscendentalSyntax.Interaction I)
    (μ : Nat → Term Symbol) (hμ : FiniteUnification.Principal (δ.equations P) μ) :
    Configuration.mk (δ.resolvent P) = Configuration.mk (δ.resolventWith P μ) := by
  obtain ⟨ν, hν⟩ := Interaction.solvable_iff_unifier.1 ⟨μ, hμ.1⟩
  unfold Interaction.resolvent
  rw [hν]
  exact configuration_eq_of_clauseVariant
    (Interaction.resolventWith_variant (Interaction.unifier_principal hν) hμ)

private theorem filterMap_range_items {α β : Type _} (g : α → β) :
    ∀ l : List α, (List.range l.length).filterMap (fun k => l[k]?.map g) = l.map g
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero, Option.map_some, List.map_cons]
    congr 1
    refine Eq.trans ?_ (filterMap_range_items g l)
    congr 1

private theorem filterMap_congr_on {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr_on fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- To establish the exact residual, it suffices to associate each
position of the desired clause with a distinct unlinked occurrence,
exhaust all unlinked occurrences, and preserve the substituted item
at that position. This proves equality of configurations even for
repeated equal items. -/
theorem residual_configuration_of_positions [DecidableEq Symbol]
    (P : I → Clause Symbol) (δ : TranscendentalSyntax.Interaction I)
    (μ : Nat → Term Symbol) (hμ : FiniteUnification.Principal (δ.equations P) μ)
    (D : Clause Symbol) (c : ℕ) (f : ℕ → Occurrence)
    (hinj : ∀ p < D.length, ∀ q < D.length, f p = f q → p = q)
    (hcover : ∀ o, o ∈ δ.unlinked P ↔ ∃ p < D.length, f p = o)
    (hitem : ∀ p < D.length,
      (δ.item P (f p)).map (fun x => (x.rename (slot (f p).inst)).subst μ) =
        D[p]?.map (Item.rename (slot c))) :
    Configuration.mk (δ.resolvent P) = Configuration.mk D := by
  have hnd : ((List.range D.length).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.nodup_range.imp_of_mem fun hp hq hpq he =>
      hpq (hinj _ (List.mem_range.1 hp) _ (List.mem_range.1 hq) he)
  have hp : ((List.range D.length).map f).Perm (δ.unlinked P) := by
    rw [List.perm_ext_iff_of_nodup hnd Interaction.unlinked_nodup]
    intro o
    rw [List.mem_map, hcover]
    simp only [List.mem_range]
  let g := fun o : Occurrence =>
    (δ.item P o).map fun x => (x.rename (slot o.inst)).subst μ
  have hv : (δ.resolventWith P μ).Perm (D.map (Item.rename (slot c))) := by
    unfold Interaction.resolventWith
    change ((δ.unlinked P).filterMap g).Perm _
    have hperm := hp.symm.filterMap g
    rw [List.filterMap_map] at hperm
    refine hperm.trans (List.Perm.of_eq ?_)
    calc
      _ = (List.range D.length).filterMap (fun p => D[p]?.map (Item.rename (slot c))) :=
        filterMap_congr_on (fun p hp => hitem p (List.mem_range.1 hp))
      _ = _ := filterMap_range_items _ D
  calc
    _ = Configuration.mk (δ.resolventWith P μ) :=
      residual_configuration_principal P δ μ hμ
    _ = Configuration.mk (D.map (Item.rename (slot c))) :=
      configuration_eq_of_clauseVariant (Clause.Variant.of_perm hv)
    _ = _ := slot_configuration D c


section Survivors

variable {J : Type w}
  {δ : TranscendentalSyntax.Interaction (I ⊕ J)}
  (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
  (c k r : ℕ)
  (E : CentrePosition P Q A δ c ≃ LeafInstance δ c)

/-- A selected source position survives at its attached leaf's other
end; an unselected position survives at the centre itself. -/
noncomputable def survivor (p : ℕ) : Occurrence := by
  classical
  exact if h : ∃ a : Literal Symbol,
      δ.literal (Sum.elim P Q) ⟨c, p⟩ = some a ∧ A a.symbol then
    ⟨(E ⟨p, h⟩).1.val, r⟩
  else ⟨c, p⟩

theorem survivor_selected (p : CentrePosition P Q A δ c) :
    survivor P Q A c r E p.1 = ⟨(E p).1.val, r⟩ := by
  classical
  unfold survivor
  rw [dite_eq_left p.2]
  rfl

theorem survivor_unselected (p : ℕ)
    (hp : ¬ ∃ a : Literal Symbol,
      δ.literal (Sum.elim P Q) ⟨c, p⟩ = some a ∧ A a.symbol) :
    survivor P Q A c r E p = ⟨c, p⟩ := by
  classical
  unfold survivor
  rw [dite_eq_right hp]

/-- Surviving positions cannot merge, even if their items are equal. -/
theorem survivor_injective :
    Function.Injective (survivor P Q A c r E) := by
  classical
  intro p q he
  unfold survivor at he
  split at he <;> split at he
  · rename_i hp hq
    have hn := congrArg Occurrence.inst he
    exact congrArg Subtype.val (E.injective (Subtype.ext (Fin.ext hn)))
  · rename_i hp hq
    exact False.elim ((E ⟨p, hp⟩).2 (congrArg Occurrence.inst he))
  · rename_i hp hq
    exact False.elim ((E ⟨q, hq⟩).2 (congrArg Occurrence.inst he).symm)
  · exact congrArg Occurrence.pos he


/-- A residual occurrence at the centre is precisely an existing
unselected centre item. This is closed completion in both directions. -/
theorem centre_unlinked_iff
    (h : δ.Accepted (Sum.elim P Q) A .closed) (p : ℕ) :
    (⟨c, p⟩ : Occurrence) ∈ δ.unlinked (Sum.elim P Q) ↔
      (∃ x : Item Symbol, δ.item (Sum.elim P Q) ⟨c, p⟩ = some x) ∧
      ¬ ∃ a : Literal Symbol,
        δ.literal (Sum.elim P Q) ⟨c, p⟩ = some a ∧ A a.symbol := by
  rw [Interaction.mem_unlinked, Interaction.mem_occurrences_iff]
  constructor
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun ⟨a, ha, hs⟩ => hn (h.complete _ _ ha hs)⟩
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun he => ?_⟩
    obtain ⟨a, ha, hs, _⟩ := h.admissible.hasPartner_of_mem_endpoints he
    exact hn ⟨a, ha, hs⟩

/-- Exact coverage of unlinked occurrences, once a leaf's only
unlinked position is its other end. This is a positional statement
and does not require equality or distinctness of literal values. -/
theorem survivor_cover (i : I) (hi : δ.instances[c]? = some (.inl i))
    (h : δ.Accepted (Sum.elim P Q) A .closed)
    (hleaf : ∀ n : LeafInstance δ c, ∀ p : ℕ,
      (⟨n.1.val, p⟩ : Occurrence) ∈ δ.unlinked (Sum.elim P Q) ↔ p = r)
    (o : Occurrence) :
    o ∈ δ.unlinked (Sum.elim P Q) ↔
      ∃ p < (P i).length, survivor P Q A c r E p = o := by
  constructor
  · intro ho
    by_cases he : o.inst = c
    · have hoc : o = ⟨c, o.pos⟩ := by
        cases o
        exact congrArg (fun n => Occurrence.mk n _) he
      have hu := (centre_unlinked_iff P Q A c h o.pos).1 (hoc ▸ ho)
      obtain ⟨x, hx⟩ := hu.1
      obtain ⟨j, hj, hitem⟩ := Interaction.item_eq_some.1 hx
      rw [hi] at hj
      cases hj
      refine ⟨o.pos, (List.getElem?_eq_some_iff.1 hitem).1, ?_⟩
      exact (survivor_unselected P Q A c r E o.pos hu.2).trans hoc.symm
    · let n : LeafInstance δ c := ⟨⟨o.inst, Interaction.inst_lt_of_mem_unlinked ho⟩, he⟩
      let p := E.symm n
      have hoc : o = ⟨n.1.val, o.pos⟩ := by cases o; rfl
      have hr := (hleaf n o.pos).1 (hoc ▸ ho)
      obtain ⟨a, ha, _⟩ := p.2
      obtain ⟨j, hj, hitem⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
      rw [hi] at hj
      cases hj
      refine ⟨p.1, (List.getElem?_eq_some_iff.1 hitem).1, ?_⟩
      rw [survivor_selected P Q A c r E p]
      have hn : E p = n := E.apply_symm_apply n
      rw [hn]
      exact (congrArg (Occurrence.mk n.1.val) hr.symm).trans hoc.symm
  · rintro ⟨p, hp, rfl⟩
    classical
    by_cases hs : ∃ a : Literal Symbol,
      δ.literal (Sum.elim P Q) ⟨c, p⟩ = some a ∧ A a.symbol
    · let q : CentrePosition P Q A δ c := ⟨p, hs⟩
      change survivor P Q A c r E q.1 ∈ _
      rw [survivor_selected P Q A c r E q]
      exact (hleaf (E q) r).2 rfl
    · rw [survivor_unselected P Q A c r E p hs]
      apply (centre_unlinked_iff P Q A c h p).2
      exact ⟨⟨(P i)[p], Interaction.item_eq_some.2
        ⟨.inl i, hi, List.getElem?_eq_getElem hp⟩⟩, hs⟩



/-- A two-ended leaf has exactly its nonselected end in the
unlinked list. This uses native closure and admissibility, rather
than an assertion about the residual after substitution. -/
theorem leaf_unlinked_iff (n : LeafInstance δ c)
    (h : δ.Accepted (Sum.elim P Q) A .closed)
    (a b : Literal Symbol)
    (ha : δ.literal (Sum.elim P Q) ⟨n.1.val, k⟩ = some a)
    (hb : δ.literal (Sum.elim P Q) ⟨n.1.val, r⟩ = some b)
    (hsa : A a.symbol) (hsb : ¬ A b.symbol)
    (hends : ∀ p, (∃ x : Item Symbol,
      δ.item (Sum.elim P Q) ⟨n.1.val, p⟩ = some x) → p = k ∨ p = r)
    (p : ℕ) :
    (⟨n.1.val, p⟩ : Occurrence) ∈ δ.unlinked (Sum.elim P Q) ↔ p = r := by
  constructor
  · intro hp
    obtain ⟨ho, hn⟩ := Interaction.mem_unlinked.1 hp
    rcases hends p (Interaction.mem_occurrences_iff.1 ho) with he | he
    · subst p
      exact False.elim (hn (h.complete _ _ ha hsa))
    · exact he
  · intro he
    subst p
    refine Interaction.mem_unlinked.2
      ⟨Interaction.mem_occurrences_of_item_eq_some (Interaction.literal_eq_some.1 hb), ?_⟩
    intro hp
    obtain ⟨b', hb', hs, _⟩ := h.admissible.hasPartner_of_mem_endpoints hp
    have he : b' = b := Option.some.inj (hb'.symm.trans hb)
    exact hsb (he ▸ hs)


end Survivors


/-- Assemble residual equality from a classified star. The only
wire-specific hypotheses remaining are its surviving endpoint and
the relation between its surviving literal and the centre head. -/
theorem leafCut_residual [DecidableEq Symbol] {J : Type w}
    (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (k r c : ℕ) {δ : TranscendentalSyntax.Interaction (I ⊕ J)}
    (h : δ.Accepted (Sum.elim P Q) A .closed)
    (hc : IsCentre δ c)
    (hstar : ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n))
    (hcross : ∀ l ∈ δ.links, (IsCentre δ l.1.inst ∧ ¬ IsCentre δ l.2.inst) ∨
      (IsCentre δ l.2.inst ∧ ¬ IsCentre δ l.1.inst))
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k)
    (harg : ∀ j a, (Q j)[k]? = some (Item.literal a) → a.arg = Term.var 0)
    (i : I) (hi : δ.instances[c]? = some (.inl i))
    (f : Symbol → Symbol)
    (hfix : ∀ a : Literal Symbol, Item.literal a ∈ P i →
      ¬ A a.symbol → f a.symbol = a.symbol)
    (hleaf : ∀ n : LeafInstance δ c, ∀ p : ℕ,
      (⟨n.1.val, p⟩ : Occurrence) ∈ δ.unlinked (Sum.elim P Q) ↔ p = r)
    (hother : ∀ (p : CentrePosition P Q A δ c) (a : Literal Symbol),
      δ.literal (Sum.elim P Q) ⟨c, p.1⟩ = some a →
      δ.literal (Sum.elim P Q)
        ⟨(centreLeafEquiv P Q A k c h hc hstar hcross hpos p).1.val, r⟩ =
        some ⟨a.sign, f a.symbol, .var 0⟩) :
    Configuration.mk (δ.resolvent (Sum.elim P Q)) =
      Configuration.mk (portClause f (P i)) := by
  classical
  let E := centreLeafEquiv P Q A k c h hc hstar hcross hpos
  obtain ⟨μ, hμ, hcentre, hleafμ⟩ :=
    leafCut_principal P Q A k c h hc hstar hcross hpos harg
  apply residual_configuration_of_positions (Sum.elim P Q) δ μ hμ
    (portClause f (P i)) c (survivor P Q A c r E)
  · intro p _ q _ he
    exact survivor_injective P Q A c r E he
  · intro o
    simpa only [portClause, List.length_map] using
      survivor_cover P Q A c r E i hi h hleaf o
  · intro p hp
    have hp' : p < (P i).length := by
      simpa only [portClause, List.length_map] using hp
    have hitem : δ.item (Sum.elim P Q) ⟨c, p⟩ = some (P i)[p] :=
      Interaction.item_eq_some.2 ⟨.inl i, hi, List.getElem?_eq_getElem hp'⟩
    have hget : (portClause f (P i))[p]? = some (portItem f (P i)[p]) := by
      simp only [portClause, List.getElem?_map, List.getElem?_eq_getElem hp', Option.map_some]
    rw [hget]
    by_cases hs : ∃ a : Literal Symbol,
      δ.literal (Sum.elim P Q) ⟨c, p⟩ = some a ∧ A a.symbol
    · let q : CentrePosition P Q A δ c := ⟨p, hs⟩
      obtain ⟨a, ha, hsa⟩ := hs
      have hx : (P i)[p] = Item.literal a :=
        Option.some.inj (hitem.symm.trans (Interaction.literal_eq_some.1 ha))
      change (δ.item (Sum.elim P Q) (survivor P Q A c r E q.1)).map _ = _
      rw [survivor_selected P Q A c r E q]
      have hb := Interaction.literal_eq_some.1 (hother q a ha)
      change δ.item (Sum.elim P Q) ⟨(E q).1.val, r⟩ = _ at hb
      rw [hb, hx]
      have hm := hleafμ q a ha
      change μ (slot (E q).1.val 0) = _ at hm
      change some (Item.literal ⟨a.sign, f a.symbol, μ (slot (E q).1.val 0)⟩) =
        some (Item.literal ⟨a.sign, f a.symbol, a.arg.rename (slot c)⟩)
      rw [hm]
    · rw [survivor_unselected P Q A c r E p hs, hitem]
      have hf : portItem f (P i)[p] = (P i)[p] := by
        generalize hx : (P i)[p] = x
        cases x with
        | term t => rfl
        | literal a =>
          have ha : δ.literal (Sum.elim P Q) ⟨c, p⟩ = some a :=
            Interaction.literal_eq_some.2 (hitem.trans (congrArg some hx))
          have hna : ¬ A a.symbol := fun hsel => hs ⟨a, ha, hsel⟩
          have hm : Item.literal a ∈ P i := hx ▸ List.getElem_mem hp'
          simp only [portItem, portLiteral, hfix a hm hna]
      rw [hf]
      exact congrArg some (hcentre (P i)[p])



namespace Tagged

variable {Base : Type v} {I : Type u}

/-- Every noncentre instance in a classified wire star has a wire
source index. -/
theorem wire_leaf_index (X : SignedInterface Base)
    {δ : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ X.ports})}
    (c : ℕ)
    (hstar : ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n))
    (n : LeafInstance δ c) :
    ∃ b : {b // b ∈ X.ports}, δ.instances[n.1.val]? = some (.inr b) := by
  have hn := ((hstar n.1.val n.1.isLt).resolve_left n.2).1
  have hget : δ.instances[n.1.val]? = some δ.instances[n.1.val] :=
    List.getElem?_eq_some_iff.2 ⟨n.1.isLt, rfl⟩
  cases he : δ.instances[n.1.val] with
  | inl i => exact False.elim (hn ⟨i, hget.trans (congrArg some he)⟩)
  | inr b => exact ⟨b, hget.trans (congrArg some he)⟩

theorem wire_position_exhaustion (X : SignedInterface Base) (i j : ℕ)
    (b : {b // b ∈ X.ports}) (p : ℕ) (x : Item (ℕ × Base))
    (h : (wireClause X i j b)[p]? = some x) : p = 0 ∨ p = 1 := by
  have hlt := (List.getElem?_eq_some_iff.1 h).1
  change p < 2 at hlt
  omega

theorem wire_input_leaf_unlinked (X : SignedInterface Base) {j k : ℕ}
    (hjk : j ≠ k) (P : I → Clause (ℕ × Base))
    {δ : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ X.ports})}
    (h : δ.Accepted (Sum.elim P (wireClause X j k))
      (fun s => s ∈ (X.tagged j).ports) .closed)
    (c : ℕ)
    (hstar : ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n))
    (n : LeafInstance δ c) (p : ℕ) :
    (⟨n.1.val, p⟩ : Occurrence) ∈ δ.unlinked (Sum.elim P (wireClause X j k)) ↔ p = 1 := by
  obtain ⟨b, hb⟩ := wire_leaf_index X c hstar n
  apply leaf_unlinked_iff P (wireClause X j k) _ c 0 1 n h
    ⟨(X.sign b).flip, (j, b.1), .var 0⟩ ⟨X.sign b, (k, b.1), .var 0⟩
  · exact Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hb, rfl⟩)
  · exact Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hb, rfl⟩)
  · exact (SignedInterface.mem_tagged_ports X j (j, b.1)).2 ⟨rfl, b.2⟩
  · intro hs
    exact hjk (((SignedInterface.mem_tagged_ports X j (k, b.1)).1 hs).1.symm)
  · intro q hq
    obtain ⟨x, hx⟩ := hq
    obtain ⟨z, hz, hitem⟩ := Interaction.item_eq_some.1 hx
    rw [hb] at hz
    cases hz
    exact wire_position_exhaustion X j k b q x hitem

theorem wire_output_leaf_unlinked (X : SignedInterface Base) {i j : ℕ}
    (hij : i ≠ j) (P : I → Clause (ℕ × Base))
    {δ : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ X.ports})}
    (h : δ.Accepted (Sum.elim P (wireClause X i j))
      (fun s => s ∈ (X.tagged j).ports) .closed)
    (c : ℕ)
    (hstar : ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n))
    (n : LeafInstance δ c) (p : ℕ) :
    (⟨n.1.val, p⟩ : Occurrence) ∈ δ.unlinked (Sum.elim P (wireClause X i j)) ↔ p = 0 := by
  obtain ⟨b, hb⟩ := wire_leaf_index X c hstar n
  apply leaf_unlinked_iff P (wireClause X i j) _ c 1 0 n h
    ⟨X.sign b, (j, b.1), .var 0⟩ ⟨(X.sign b).flip, (i, b.1), .var 0⟩
  · exact Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hb, rfl⟩)
  · exact Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hb, rfl⟩)
  · exact (SignedInterface.mem_tagged_ports X j (j, b.1)).2 ⟨rfl, b.2⟩
  · intro hs
    exact hij ((SignedInterface.mem_tagged_ports X j (i, b.1)).1 hs).1
  · intro q hq
    obtain ⟨x, hx⟩ := hq
    obtain ⟨z, hz, hitem⟩ := Interaction.item_eq_some.1 hx
    rw [hb] at hz
    cases hz
    exact (wire_position_exhaustion X i j b q x hitem).symm

/-- At either wire end the argument is the same variable. -/
theorem wire_input_arg (X : SignedInterface Base) (i j : ℕ)
    (b : {b // b ∈ X.ports}) (a : Literal (ℕ × Base))
    (h : (wireClause X i j b)[0]? = some (Item.literal a)) :
    a.arg = Term.var 0 := by
  exact congrArg Literal.arg (Item.literal.inj (Option.some.inj h)).symm

theorem wire_output_arg (X : SignedInterface Base) (i j : ℕ)
    (b : {b // b ∈ X.ports}) (a : Literal (ℕ × Base))
    (h : (wireClause X i j b)[1]? = some (Item.literal a)) :
    a.arg = Term.var 0 := by
  exact congrArg Literal.arg (Item.literal.inj (Option.some.inj h)).symm


/-- A wire's other end has the same sign as the centre literal
and its head is the transposed tag. -/
theorem wire_input_other (X : SignedInterface Base) {j k : ℕ}
    (P : I → Clause (ℕ × Base))
    {δ : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ X.ports})}
    (h : δ.Admissible (Sum.elim P (wireClause X j k))
      (fun s => s ∈ (X.tagged j).ports))
    {o : Occurrence} {n : ℕ} {a : Literal (ℕ × Base)}
    (b : {b // b ∈ X.ports})
    (ha : δ.literal (Sum.elim P (wireClause X j k)) o = some a)
    (hi : δ.instances[n]? = some (.inr b))
    (hl : δ.Linked o ⟨n, 0⟩) :
    δ.literal (Sum.elim P (wireClause X j k)) ⟨n, 1⟩ =
      some ⟨a.sign, tagPerm (Equiv.swap j k) a.symbol, .var 0⟩ := by
  have hb : δ.literal (Sum.elim P (wireClause X j k)) ⟨n, 0⟩ =
      some ⟨(X.sign b).flip, (j, b.1), .var 0⟩ :=
    Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hi, rfl⟩)
  obtain ⟨a', b', ha', hb', _, hne, he⟩ :=
    (linksMatch_of_admissible h).literals_of_linked hl
  rw [ha] at ha'
  rw [hb] at hb'
  cases ha'
  cases hb'
  have hs : a.sign = X.sign b := by
    change a.sign ≠ (X.sign b).flip at hne
    cases haS : a.sign <;> cases hbS : X.sign b <;> simp [haS, hbS, Sign.flip] at hne ⊢
  have ht : tagPerm (Equiv.swap j k) a.symbol = (k, b.1) := by
    rw [he]
    change ((Equiv.swap j k) j, b.1) = (k, b.1)
    rw [Equiv.swap_apply_left]
  rw [hs, ht]
  exact Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hi, rfl⟩)

theorem wire_output_other (X : SignedInterface Base) {i j : ℕ}
    (P : I → Clause (ℕ × Base))
    {δ : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ X.ports})}
    (h : δ.Admissible (Sum.elim P (wireClause X i j))
      (fun s => s ∈ (X.tagged j).ports))
    {o : Occurrence} {n : ℕ} {a : Literal (ℕ × Base)}
    (b : {b // b ∈ X.ports})
    (ha : δ.literal (Sum.elim P (wireClause X i j)) o = some a)
    (hi : δ.instances[n]? = some (.inr b))
    (hl : δ.Linked o ⟨n, 1⟩) :
    δ.literal (Sum.elim P (wireClause X i j)) ⟨n, 0⟩ =
      some ⟨a.sign, tagPerm (Equiv.swap i j) a.symbol, .var 0⟩ := by
  have hb : δ.literal (Sum.elim P (wireClause X i j)) ⟨n, 1⟩ =
      some ⟨X.sign b, (j, b.1), .var 0⟩ :=
    Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hi, rfl⟩)
  obtain ⟨a', b', ha', hb', _, hne, he⟩ :=
    (linksMatch_of_admissible h).literals_of_linked hl
  rw [ha] at ha'
  rw [hb] at hb'
  cases ha'
  cases hb'
  have hs : a.sign = (X.sign b).flip := by
    change a.sign ≠ X.sign b at hne
    cases haS : a.sign <;> cases hbS : X.sign b <;> simp [haS, hbS, Sign.flip] at hne ⊢
  have ht : tagPerm (Equiv.swap i j) a.symbol = (i, b.1) := by
    rw [he]
    change ((Equiv.swap i j) j, b.1) = (i, b.1)
    rw [Equiv.swap_apply_right]
  rw [hs, ht]
  exact Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr b, hi, rfl⟩)


/-- Forward residual law for a right identity cut, on arbitrary
typed source presentations. No restriction on repeated items or
term variables. The third tag must be fresh from both endpoints. -/
theorem wire_input_residual [DecidableEq Base] (X Y : SignedInterface Base)
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (P : I → Clause (ℕ × Base))
    (hP : ∀ x a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged i) (Y.tagged j) a.symbol a.sign)
    {δ : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ Y.ports})}
    (h : δ.Accepted (Sum.elim P (wireClause Y j k))
      (fun s => s ∈ (Y.tagged j).ports) .closed) :
    ∃ (c : ℕ) (x : I), δ.instances[c]? = some (.inl x) ∧
      Configuration.mk (δ.resolvent (Sum.elim P (wireClause Y j k))) =
      Configuration.mk (portClause (tagPerm (Equiv.swap j k)) (P x)) := by
  obtain ⟨c, hc', hc, hstar⟩ := wire_input_star X Y hij hjk P hP h
  obtain ⟨x, hx⟩ := hc
  have hc : IsCentre δ c := ⟨x, hx⟩
  have hcross := leafCut_crossing P (wireClause Y j k) _ h.admissible
    (fun x y a b ha hb _ => tagged_bound_not_complementary X Y hij a b (hP x a ha) (hP y b hb))
    (fun x y a b ha hb _ => tagged_bound_not_complementary Y Y hjk a b
      (wireClause_bound Y j k x a ha) (wireClause_bound Y j k y b hb))
  have hpos := fun b p a hp hs => wire_selected_input_position Y hjk b (k := p) (a := a) hp hs
  refine ⟨c, x, hx, leafCut_residual P (wireClause Y j k) _ 0 1 c h hc hstar hcross
    hpos (wire_input_arg Y j k) x hx (tagPerm (Equiv.swap j k)) ?_ ?_ ?_⟩
  · intro a ha hs
    rcases (SignedInterface.tagged_homBound_iff X Y i j a.symbol a.sign).1 (hP x a ha) with
      ⟨ht, _⟩ | ⟨ht, hm, _⟩
    · apply Prod.ext
      · change (Equiv.swap j k) a.symbol.1 = a.symbol.1
        rw [ht, Equiv.swap_apply_of_ne_of_ne hij hik]
      · rfl
    · exact False.elim (hs ((SignedInterface.mem_tagged_ports Y j a.symbol).2 ⟨ht, hm⟩))
  · exact wire_input_leaf_unlinked Y hjk P h c hstar
  · intro p a ha
    let E := centreLeafEquiv P (wireClause Y j k) _ 0 c h hc hstar hcross hpos
    obtain ⟨b, hb⟩ := wire_leaf_index Y c hstar (E p)
    exact wire_input_other Y P h.admissible b ha hb
      (centreLeafEquiv_linked P (wireClause Y j k) _ 0 c h hc hstar hcross hpos p)

/-- Forward residual law for a left identity cut. -/
theorem wire_output_residual [DecidableEq Base] (X Y : SignedInterface Base)
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (P : I → Clause (ℕ × Base))
    (hP : ∀ x a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged j) (Y.tagged k) a.symbol a.sign)
    {δ : TranscendentalSyntax.Interaction (I ⊕ {b // b ∈ X.ports})}
    (h : δ.Accepted (Sum.elim P (wireClause X i j))
      (fun s => s ∈ (X.tagged j).ports) .closed) :
    ∃ (c : ℕ) (x : I), δ.instances[c]? = some (.inl x) ∧
      Configuration.mk (δ.resolvent (Sum.elim P (wireClause X i j))) =
      Configuration.mk (portClause (tagPerm (Equiv.swap i j)) (P x)) := by
  obtain ⟨c, hc', hc, hstar⟩ := wire_output_star X Y hij hjk P hP h
  obtain ⟨x, hx⟩ := hc
  have hc : IsCentre δ c := ⟨x, hx⟩
  have hcross := leafCut_crossing P (wireClause X i j) _ h.admissible
    (fun x y a b ha hb _ => tagged_bound_not_complementary X Y hjk a b (hP x a ha) (hP y b hb))
    (fun x y a b ha hb _ => tagged_bound_not_complementary X X hij a b
      (wireClause_bound X i j x a ha) (wireClause_bound X i j y b hb))
  have hpos := fun b p a hp hs => wire_selected_output_position X hij b (k := p) (a := a) hp hs
  refine ⟨c, x, hx, leafCut_residual P (wireClause X i j) _ 1 0 c h hc hstar hcross
    hpos (wire_output_arg X i j) x hx (tagPerm (Equiv.swap i j)) ?_ ?_ ?_⟩
  · intro a ha hs
    rcases (SignedInterface.tagged_homBound_iff X Y j k a.symbol a.sign).1 (hP x a ha) with
      ⟨ht, hm, _⟩ | ⟨ht, _⟩
    · exact False.elim (hs ((SignedInterface.mem_tagged_ports X j a.symbol).2 ⟨ht, hm⟩))
    · apply Prod.ext
      · change (Equiv.swap i j) a.symbol.1 = a.symbol.1
        rw [ht, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
      · rfl
  · exact wire_output_leaf_unlinked X hij P h c hstar
  · intro p a ha
    let E := centreLeafEquiv P (wireClause X i j) _ 1 c h hc hstar hcross hpos
    obtain ⟨b, hb⟩ := wire_leaf_index X c hstar (E p)
    exact wire_output_other X P h.admissible b ha hb
      (centreLeafEquiv_linked P (wireClause X i j) _ 1 c h hc hstar hcross hpos p)

end Tagged

end SeriesAtOne
end Contraction
