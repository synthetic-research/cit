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
  simp [expansionPos, List.getElem?_eq_getElem n.isLt]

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
  simp [expandStar, Nat.add_comm]

theorem expandStar_centre (i : I) (L : List (ℕ × J)) (k : ℕ) :
    (expandStar i L k).instances[0]? = some (.inl i) := rfl

theorem expandStar_leaf (i : I) (L : List (ℕ × J)) (k : ℕ) (n : Fin L.length) :
    (expandStar i L k).instances[n.val + 1]? = some (.inr (L[n.val]).2) := by
  simp [expandStar, List.getElem?_eq_getElem n.isLt]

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
        exact hnm (by omega))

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


end SeriesAtOne
end Contraction
