import Contraction.SeriesAtOneWireMatching
import TranscendentalSyntax.Execution.Trees

/-!
# Inverse leaf-star expansion

A finite list of (centre position, leaf source index) pairs
specifies the numbered star. Its construction does not presuppose
acceptance or the existence of a unifier.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne

universe u v w
variable {I : Type u} {J : Type w} {Symbol : Type v}

/-- The centre position of the nth leaf, with an irrelevant default
outside the range of leaf indices. -/
def expansionPos (L : List (ℕ × J)) (n : ℕ) : ℕ :=
  ((L[n]?).map Prod.fst).getD 0

theorem expansionPos_at (L : List (ℕ × J)) (n : Fin L.length) :
    expansionPos L n.val = (L[n.val]).1 := by
  simp [expansionPos]

def expansionLink (L : List (ℕ × J)) (k n : ℕ) : Link :=
  (⟨0, expansionPos L n⟩, ⟨n + 1, k⟩)

/-- Instance zero is the ordinary source; instance n+1 is leaf n.
Links are stored with their centre end first. -/
def expandStar (i : I) (L : List (ℕ × J)) (k : ℕ) :
    TranscendentalSyntax.Interaction (I ⊕ J) :=
  ⟨.inl i :: L.map (fun e => .inr e.2),
    (List.range L.length).map (expansionLink L k)⟩

theorem expandStar_length (i : I) (L : List (ℕ × J)) (k : ℕ) :
    (expandStar i L k).instances.length = L.length + 1 := by
  simp [expandStar]

theorem expandStar_centre (i : I) (L : List (ℕ × J)) (k : ℕ) :
    (expandStar i L k).instances[0]? = some (.inl i) := rfl

theorem expandStar_leaf (i : I) (L : List (ℕ × J)) (k : ℕ) (n : Fin L.length) :
    (expandStar i L k).instances[n.val + 1]? = some (.inr (L[n.val]).2) := by
  simp [expandStar]

theorem expandStar_link_mem (i : I) (L : List (ℕ × J)) (k : ℕ) (n : Fin L.length) :
    expansionLink L k n.val ∈ (expandStar i L k).links :=
  List.mem_map.2 ⟨n.val, List.mem_range.2 n.isLt, rfl⟩

theorem expandStar_linked (i : I) (L : List (ℕ × J)) (k : ℕ) (n : Fin L.length) :
    (expandStar i L k).Linked ⟨0, (L[n.val]).1⟩ ⟨n.val + 1, k⟩ := by
  apply Or.inl
  have h := expandStar_link_mem i L k n
  simpa only [expansionLink, expansionPos_at L n] using h

/-- Distinct centre positions give disjoint link endpoints. -/
theorem expandStar_disjoint (i : I) (L : List (ℕ × J)) (k : ℕ)
    (hpos : Function.Injective (fun n : Fin L.length => (L[n.val]).1)) :
    (expandStar i L k).endpoints.Nodup := by
  apply Interaction.endpoints_nodup_iff.2
  constructor
  · intro e he
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he
    intro h
    have hn' := congrArg Occurrence.inst h
    change 0 = n + 1 at hn'
    omega
  · change ((List.range L.length).map (expansionLink L k)).Pairwise _
    rw [List.pairwise_map]
    exact List.nodup_range.imp_of_mem (fun hn hm hnm => by
      let n' : Fin L.length := ⟨_, List.mem_range.1 hn⟩
      let m' : Fin L.length := ⟨_, List.mem_range.1 hm⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro he
        have hp := congrArg Occurrence.pos he
        change expansionPos L n'.val = expansionPos L m'.val at hp
        rw [expansionPos_at L n', expansionPos_at L m'] at hp
        exact hnm (congrArg Fin.val (hpos hp))
      · intro he
        have h := congrArg Occurrence.inst he
        change 0 = m'.val + 1 at h
        omega
      · intro he
        have h := congrArg Occurrence.inst he
        change n'.val + 1 = 0 at h
        omega
      · intro he
        have h := congrArg Occurrence.inst he
        change n'.val + 1 = m'.val + 1 at h
        exact hnm (Nat.add_right_cancel h))

theorem expandStar_connected (i : I) (L : List (ℕ × J)) (k : ℕ) :
    ∀ n < (expandStar i L k).instances.length, (expandStar i L k).Reaches 0 n := by
  intro n hn
  cases n with
  | zero => exact .refl _
  | succ n =>
    rw [expandStar_length] at hn
    let m : Fin L.length := ⟨n, by omega⟩
    apply Interaction.Reaches.single
    exact ⟨expansionLink L k n, expandStar_link_mem i L k m, Or.inl ⟨rfl, rfl⟩⟩

/-- The centre and leaf lookups of the explicit expansion. -/
theorem expandStar_centre_literal (P : I → Clause Symbol) (Q : J → Clause Symbol)
    (i : I) (L : List (ℕ × J)) (k p : ℕ) (a : Literal Symbol)
    (ha : (P i)[p]? = some (Item.literal a)) :
    (expandStar i L k).literal (Sum.elim P Q) ⟨0, p⟩ = some a :=
  Interaction.literal_eq_some.2 (Interaction.item_eq_some.2
    ⟨.inl i, expandStar_centre i L k, ha⟩)

theorem expandStar_leaf_literal (P : I → Clause Symbol) (Q : J → Clause Symbol)
    (i : I) (L : List (ℕ × J)) (k : ℕ) (n : Fin L.length) (a : Literal Symbol)
    (ha : (Q (L[n.val]).2)[k]? = some (Item.literal a)) :
    (expandStar i L k).literal (Sum.elim P Q) ⟨n.val + 1, k⟩ = some a :=
  Interaction.literal_eq_some.2 (Interaction.item_eq_some.2
    ⟨.inr (L[n.val]).2, expandStar_leaf i L k n, ha⟩)

/-- A star with matching selected complementary literal pairs is
admissible, independently of unification. -/
theorem expandStar_admissible (P : I → Clause Symbol) (Q : J → Clause Symbol)
    (A : Symbol → Prop) (i : I) (L : List (ℕ × J)) (k : ℕ)
    (a b : Fin L.length → Literal Symbol)
    (hpos : Function.Injective (fun n : Fin L.length => (L[n.val]).1))
    (ha : ∀ n, (P i)[(L[n.val]).1]? = some (Item.literal (a n)))
    (hb : ∀ n, (Q (L[n.val]).2)[k]? = some (Item.literal (b n)))
    (hs : ∀ n, A (a n).symbol) (hc : ∀ n, (a n).Complementary (b n)) :
    (expandStar i L k).Admissible (Sum.elim P Q) A := by
  refine ⟨by simp [expandStar], ?_, expandStar_disjoint i L k hpos,
    expandStar_connected i L k⟩
  intro e he
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he
  let m : Fin L.length := ⟨n, List.mem_range.1 hn⟩
  refine ⟨a m, b m, ?_, ?_, hs m, hc m⟩
  · change (expandStar i L k).literal (Sum.elim P Q)
      ⟨0, expansionPos L m.val⟩ = some (a m)
    rw [expansionPos_at L m]
    exact expandStar_centre_literal P Q i L k _ _ (ha m)
  · exact expandStar_leaf_literal P Q i L k m _ (hb m)


/-- If the leaf list covers exactly the selected centre positions,
and each leaf's only selected position is k, the star is closed. -/
theorem expandStar_complete (P : I → Clause Symbol) (Q : J → Clause Symbol)
    (A : Symbol → Prop) (i : I) (L : List (ℕ × J)) (k : ℕ)
    (hcover : ∀ p a, (P i)[p]? = some (Item.literal a) → A a.symbol →
      ∃ n : Fin L.length, (L[n.val]).1 = p)
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k) :
    (expandStar i L k).Complete (Sum.elim P Q) A .closed := by
  intro o a ha hs
  change A a.symbol at hs
  obtain ⟨x, hx, hitem⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
  cases o with
  | mk inst pos =>
    cases inst with
    | zero =>
      change (expandStar i L k).instances[0]? = some x at hx
      rw [expandStar_centre] at hx
      cases hx
      obtain ⟨n, hn⟩ := hcover pos a hitem hs
      rw [← hn]
      exact (expandStar_linked i L k n).left_mem_endpoints
    | succ n =>
      have hlt := (List.getElem?_eq_some_iff.1 hx).1
      change n + 1 < (expandStar i L k).instances.length at hlt
      rw [expandStar_length] at hlt
      let m : Fin L.length := ⟨n, by omega⟩
      change (expandStar i L k).instances[m.val + 1]? = some x at hx
      rw [expandStar_leaf i L k m] at hx
      cases hx
      have he := hpos (L[m.val]).2 pos a hitem hs
      rw [he]
      exact (expandStar_linked i L k m).right_mem_endpoints

/-- The inverse construction is accepted if the selected leaf
arguments are fresh variables and the list covers the centre.
The proof invokes the native link principal-unifier theorem; it
does not assume solvability of the constructed star. -/
theorem expandStar_accepted (P : I → Clause Symbol) (Q : J → Clause Symbol)
    (A : Symbol → Prop) (i : I) (L : List (ℕ × J)) (k : ℕ)
    (a b : Fin L.length → Literal Symbol)
    (hinj : Function.Injective (fun n : Fin L.length => (L[n.val]).1))
    (ha : ∀ n, (P i)[(L[n.val]).1]? = some (Item.literal (a n)))
    (hb : ∀ n, (Q (L[n.val]).2)[k]? = some (Item.literal (b n)))
    (hs : ∀ n, A (a n).symbol) (hc : ∀ n, (a n).Complementary (b n))
    (harg : ∀ n, (b n).arg = Term.var 0)
    (hcover : ∀ p a, (P i)[p]? = some (Item.literal a) → A a.symbol →
      ∃ n : Fin L.length, (L[n.val]).1 = p)
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k) :
    (expandStar i L k).Accepted (Sum.elim P Q) A .closed := by
  refine ⟨expandStar_admissible P Q A i L k a b hinj ha hb hs hc, ?_,
    expandStar_complete P Q A i L k hcover hpos⟩
  let number := fun n : Fin L.length => n.val + 1
  have hnumber : Function.Injective number := by
    intro n m he
    apply Fin.ext
    change n.val + 1 = m.val + 1 at he
    omega
  have hp := slotLeafSubst_principal_of_links (Sum.elim P Q) (expandStar i L k) 0 k
    number (fun n => (L[n.val]).1) a b hnumber (fun n => Nat.succ_ne_zero n.val)
    (fun n => expandStar_centre_literal P Q i L k _ _ (ha n))
    (fun n => expandStar_leaf_literal P Q i L k n _ (hb n)) harg
    (fun e he => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he
      let m : Fin L.length := ⟨n, List.mem_range.1 hn⟩
      refine ⟨m, Or.inl ?_⟩
      change expansionLink L k m.val = _
      unfold expansionLink
      rw [expansionPos_at L m])
    (expandStar_linked i L k)
  exact ⟨_, hp.1⟩



/-- Finite selected positions of a single source, including
repeated literal values at distinct indices. -/
def SelectedSourcePosition (C : Clause Symbol) (A : Symbol → Prop) :=
  {p : ℕ // ∃ a : Literal Symbol, C[p]? = some (Item.literal a) ∧ A a.symbol}

theorem selectedSourcePosition_lt (C : Clause Symbol) (A : Symbol → Prop)
    (p : SelectedSourcePosition C A) : p.1 < C.length := by
  obtain ⟨a, ha, _⟩ := p.2
  exact (List.getElem?_eq_some_iff.1 ha).1

@[instance_reducible] noncomputable def selectedSourcePositionFintype (C : Clause Symbol) (A : Symbol → Prop) :
    Fintype (SelectedSourcePosition C A) := by
  classical
  exact Fintype.ofInjective
    (fun p : SelectedSourcePosition C A => (⟨p.1, selectedSourcePosition_lt C A p⟩ : Fin C.length))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

/-- A typed source need not supply an enumeration of its selected
positions. Enumerate the finite subtype, pick one complementary
leaf for each position, and apply the explicit star construction.
No choice of numbering is claimed to be canonical yet. -/
theorem exists_accepted_star (P : I → Clause Symbol) (Q : J → Clause Symbol)
    (A : Symbol → Prop) (i : I) (k : ℕ)
    (hpartner : ∀ a : Literal Symbol, Item.literal a ∈ P i → A a.symbol →
      ∃ j b, (Q j)[k]? = some (Item.literal b) ∧ a.Complementary b ∧ b.arg = Term.var 0)
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k) :
    ∃ L : List (ℕ × J), (expandStar i L k).Accepted (Sum.elim P Q) A .closed := by
  classical
  let S := SelectedSourcePosition (P i) A
  let : Fintype S := selectedSourcePositionFintype (P i) A
  let a : S → Literal Symbol := fun p => Classical.choose p.2
  have ha (p : S) : (P i)[p.1]? = some (Item.literal (a p)) :=
    (Classical.choose_spec p.2).1
  have hs (p : S) : A (a p).symbol := (Classical.choose_spec p.2).2
  have hchoice (p : S) := hpartner (a p) (List.mem_of_getElem? (ha p)) (hs p)
  let j : S → J := fun p => Classical.choose (hchoice p)
  let b : S → Literal Symbol := fun p => Classical.choose (Classical.choose_spec (hchoice p))
  have hb (p : S) : (Q (j p))[k]? = some (Item.literal (b p)) :=
    (Classical.choose_spec (Classical.choose_spec (hchoice p))).1
  have hc (p : S) : (a p).Complementary (b p) :=
    (Classical.choose_spec (Classical.choose_spec (hchoice p))).2.1
  have harg (p : S) : (b p).arg = Term.var 0 :=
    (Classical.choose_spec (Classical.choose_spec (hchoice p))).2.2
  let e := (Fintype.equivFin S).symm
  let L := List.ofFn (fun n : Fin (Fintype.card S) => ((e n).1, j (e n)))
  have hlen : L.length = Fintype.card S := List.length_ofFn
  let g : Fin L.length → S := fun n => e (Fin.cast hlen n)
  have hg (n : Fin L.length) : L[n.val] = ((g n).1, j (g n)) := by
    simp only [L, List.getElem_ofFn, g, Fin.cast]
  have hginj : Function.Injective g := by
    intro n m he
    apply Fin.ext
    have hcast := e.injective he
    exact congrArg (fun x : Fin (Fintype.card S) => x.val) hcast
  have hgsurj : Function.Surjective g := by
    intro p
    obtain ⟨n, hn⟩ := e.surjective p
    exact ⟨Fin.cast hlen.symm n, by simpa [g] using hn⟩
  refine ⟨L, expandStar_accepted P Q A i L k (a ∘ g) (b ∘ g)
    ?_ ?_ ?_ (fun n => hs (g n)) (fun n => hc (g n))
    (fun n => harg (g n)) ?_ hpos⟩
  · intro n m he
    apply hginj
    apply Subtype.ext
    simpa only [hg] using he
  · intro n
    rw [hg]
    exact ha (g n)
  · intro n
    rw [hg]
    exact hb (g n)
  · intro p a' hp hsel
    let q : S := ⟨p, a', hp, hsel⟩
    obtain ⟨n, hn⟩ := hgsurj q
    exact ⟨n, by rw [hg, hn]⟩



namespace Tagged

variable {Base : Type v}

/-- A selected centre literal always has a complementary wire at
its base port, in either polarity. The variable argument of the
wire has a common instance with every centre argument. -/
theorem complementary_variable_wire (a : Literal (ℕ × Base)) :
    a.Complementary ⟨a.sign.flip, a.symbol, Term.var 0⟩ := by
  exact ⟨fun h => Sign.flip_ne a.sign h.symm, rfl,
    Term.var, (fun _ => a.arg), by simp [Term.subst_id]⟩

theorem wire_input_partner (X Y : SignedInterface Base) {i j k : ℕ}
    (hij : i ≠ j) (P : I → Clause (ℕ × Base)) (x : I)
    (hP : ∀ a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged i) (Y.tagged j) a.symbol a.sign)
    (a : Literal (ℕ × Base)) (ha : Item.literal a ∈ P x)
    (hs : a.symbol ∈ (Y.tagged j).ports) :
    ∃ b d, (wireClause Y j k b)[0]? = some (Item.literal d) ∧
      a.Complementary d ∧ d.arg = Term.var 0 := by
  have hm := (SignedInterface.mem_tagged_ports Y j a.symbol).1 hs
  let b : {b // b ∈ Y.ports} := ⟨a.symbol.2, hm.2⟩
  have hsign : a.sign = Y.sign b := by
    rcases (SignedInterface.tagged_homBound_iff X Y i j a.symbol a.sign).1 (hP a ha) with
      ⟨ht, _⟩ | ⟨_, h⟩
    · exact False.elim (hij (ht.symm.trans hm.1))
    · obtain ⟨_, h⟩ := h
      exact h.symm
  have hhead : a.symbol = (j, b.1) := Prod.ext hm.1 rfl
  refine ⟨b, ⟨a.sign.flip, a.symbol, .var 0⟩, ?_, complementary_variable_wire a, rfl⟩
  rw [hsign, hhead]
  rfl

theorem wire_output_partner (X Y : SignedInterface Base) {i j k : ℕ}
    (hjk : j ≠ k) (P : I → Clause (ℕ × Base)) (x : I)
    (hP : ∀ a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged j) (Y.tagged k) a.symbol a.sign)
    (a : Literal (ℕ × Base)) (ha : Item.literal a ∈ P x)
    (hs : a.symbol ∈ (X.tagged j).ports) :
    ∃ b d, (wireClause X i j b)[1]? = some (Item.literal d) ∧
      a.Complementary d ∧ d.arg = Term.var 0 := by
  have hm := (SignedInterface.mem_tagged_ports X j a.symbol).1 hs
  let b : {b // b ∈ X.ports} := ⟨a.symbol.2, hm.2⟩
  have hsign : a.sign = (X.sign b).flip := by
    rcases (SignedInterface.tagged_homBound_iff X Y j k a.symbol a.sign).1 (hP a ha) with
      ⟨_, h⟩ | ⟨ht, _⟩
    · obtain ⟨_, h⟩ := h
      exact h.symm
    · exact False.elim (hjk (hm.1.symm.trans ht))
  have hhead : a.symbol = (j, b.1) := Prod.ext hm.1 rfl
  refine ⟨b, ⟨a.sign.flip, a.symbol, .var 0⟩, ?_, complementary_variable_wire a, rfl⟩
  rw [hsign, Sign.flip_flip, hhead]
  rfl

/-- Every ordinary typed source has an accepted expansion against
the input ends of its target wires. -/
theorem exists_wire_input_star (X Y : SignedInterface Base) {i j k : ℕ}
    (hij : i ≠ j) (hjk : j ≠ k) (P : I → Clause (ℕ × Base)) (x : I)
    (hP : ∀ a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged i) (Y.tagged j) a.symbol a.sign) :
    ∃ L, (expandStar x L 0).Accepted (Sum.elim P (wireClause Y j k))
      (fun s => s ∈ (Y.tagged j).ports) .closed :=
  exists_accepted_star P (wireClause Y j k) _ x 0
    (wire_input_partner X Y hij P x hP)
    (fun b p a hp hs => wire_selected_input_position Y hjk b (k := p) (a := a) hp hs)

/-- Every ordinary typed source has an accepted expansion against
the output ends of its source wires. -/
theorem exists_wire_output_star (X Y : SignedInterface Base) {i j k : ℕ}
    (hij : i ≠ j) (hjk : j ≠ k) (P : I → Clause (ℕ × Base)) (x : I)
    (hP : ∀ a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged j) (Y.tagged k) a.symbol a.sign) :
    ∃ L, (expandStar x L 1).Accepted (Sum.elim P (wireClause X i j))
      (fun s => s ∈ (X.tagged j).ports) .closed :=
  exists_accepted_star P (wireClause X i j) _ x 1
    (wire_output_partner X Y hjk P x hP)
    (fun b p a hp hs => wire_selected_output_position X hij b (k := p) (a := a) hp hs)

end Tagged

end SeriesAtOne
end Contraction
