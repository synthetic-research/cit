import Contraction.SeriesAtOneTensorPorts
import Contraction.SeriesAtOneWires
import Contraction.SeriesAtOneIndependent

/-!
# Tensor interchange

In a common three-tag layout, the left and right components
avoid each other's intermediate interface. Weighted staging
therefore splits the joint cut, including scalar-only clauses.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe v
variable {B : Type v}


/-- Each mapped port corresponds to exactly one original port. -/
noncomputable def mappedPortEquiv (e : B ↪ B) (X : SignedInterface B) :
    {b // b ∈ X.ports} ≃ {b // b ∈ (X.mapPorts e).ports} :=
  Equiv.ofBijective (fun b => ⟨e b.1, Finset.mem_map.2 ⟨b.1, b.2, rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (e.injective (congrArg Subtype.val h)),
      fun b => by
        obtain ⟨a, ha, he⟩ := Finset.mem_map.1 b.2
        exact ⟨⟨a, ha⟩, Subtype.ext he⟩⟩

/-- Transport of the indexed wire family along a finite extension
of the head embedding. The original signs and variable are retained. -/
theorem embeddedSeries_wire (e : B ↪ B)
    (X : SignedInterface B) (i j : ℕ) :
    embeddedSeries (liftPortEmbedding e) (Tagged.wireSeries X i j) =
      Tagged.wireSeries (X.mapPorts e) i j := by
  classical
  let U := (X.tagged i).ports ∪ (X.tagged j).ports
  obtain ⟨p, hp, he⟩ := embeddedSeries_eq_portSeries (liftPortEmbedding e)
    (Tagged.wireSeries X i j) U
    (arrow_finite_heads (Tagged.wireProgram X i j) U
      Finset.subset_union_left Finset.subset_union_right)
  rw [he]
  let d := mappedPortEquiv e X
  have hcl (b : {b // b ∈ X.ports}) :
      portClause p (Tagged.wireClause X i j b) =
        Tagged.wireClause (X.mapPorts e) i j (d b) := by
    have hi : (i, b.1) ∈ U :=
      Finset.mem_union.2 (Or.inl ((SignedInterface.mem_tagged_ports X i _).2 ⟨rfl, b.2⟩))
    have hj : (j, b.1) ∈ U :=
      Finset.mem_union.2 (Or.inr ((SignedInterface.mem_tagged_ports X j _).2 ⟨rfl, b.2⟩))
    have hpi := hp (i, b.1) hi
    have hpj := hp (j, b.1) hj
    change p (i,b.1) = (i,e b.1) at hpi
    change p (j,b.1) = (j,e b.1) at hpj
    have hs : (X.mapPorts e).sign (d b) = X.sign b :=
      X.mapPorts_sign e b.1 b.2 (d b).2
    simp only [Tagged.wireClause, portClause, List.map_cons, List.map_nil,
      portItem, portLiteral, hpi, hpj, hs]
    rfl
  unfold Tagged.wireSeries
  rw [← present_port]
  funext C
  let E : {b : {b // b ∈ X.ports} //
        Configuration.mk ((portClause p ∘ Tagged.wireClause X i j) b) = C} ≃
      {b : {b // b ∈ (X.mapPorts e).ports} //
        Configuration.mk (Tagged.wireClause (X.mapPorts e) i j b) = C} :=
    Equiv.ofBijective (fun b => ⟨d b.1, by rw [← hcl]; exact b.2⟩) (by
      constructor
      · intro a b h
        exact Subtype.ext (d.injective (congrArg Subtype.val h))
      · intro b
        obtain ⟨a, ha⟩ := d.surjective b.1
        refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
        change Configuration.mk (portClause p (Tagged.wireClause X i j a)) = C
        rw [hcl, ha]
        exact b.2)
  exact E.tsum_eq (fun _ => (1 : ENNReal))

theorem embedArrow_identity (e : B ↪ B) (X : SignedInterface B) :
    embedArrow e (Tagged.identity X) = Tagged.identity (X.mapPorts e) := by
  apply Subtype.ext
  exact embeddedSeries_wire e X 0 1


namespace TensorPorts

/-- The cut of the tensor interface is the union of the two
actual mapped cuts, at any common outer tag. -/
theorem tensor_cut [DecidableEq B] (T : TensorPorts B)
    (Y W : SignedInterface B) (j : ℕ) :
    (fun s => s ∈ ((T.tensorObj Y W).tagged j).ports) =
      (fun s => s ∈ ((Y.mapPorts T.left).tagged j).ports ∨
        s ∈ ((W.mapPorts T.right).tagged j).ports) := by
  funext s
  apply propext
  constructor
  · intro hs
    obtain ⟨ht, hm⟩ := (SignedInterface.mem_tagged_ports (T.tensorObj Y W) j s).1 hs
    change s.2 ∈ (Y.mapPorts T.left).ports ∪ (W.mapPorts T.right).ports at hm
    rcases Finset.mem_union.1 hm with hl | hr
    · exact Or.inl ((SignedInterface.mem_tagged_ports (Y.mapPorts T.left) j s).2 ⟨ht, hl⟩)
    · exact Or.inr ((SignedInterface.mem_tagged_ports (W.mapPorts T.right) j s).2 ⟨ht, hr⟩)
  · intro hs
    apply (SignedInterface.mem_tagged_ports (T.tensorObj Y W) j s).2
    rcases hs with hl | hr
    · obtain ⟨ht, hm⟩ := (SignedInterface.mem_tagged_ports (Y.mapPorts T.left) j s).1 hl
      exact ⟨ht, Finset.mem_union.2 (Or.inl hm)⟩
    · obtain ⟨ht, hm⟩ := (SignedInterface.mem_tagged_ports (W.mapPorts T.right) j s).1 hr
      exact ⟨ht, Finset.mem_union.2 (Or.inr hm)⟩

/-- Disjoint base embeddings imply disjoint tagged port sets,
even if the outer tags coincide. -/
theorem mapped_tagged_disjoint (e f : B ↪ B)
    (hsep : ∀ a b, e a ≠ f b) (X Y : SignedInterface B) (i j : ℕ) :
    Disjoint ((X.mapPorts e).tagged i).ports ((Y.mapPorts f).tagged j).ports := by
  apply Finset.disjoint_left.2
  intro s hs ht
  obtain ⟨a, _, ha⟩ := Finset.mem_map.1
    ((SignedInterface.mem_tagged_ports (X.mapPorts e) i s).1 hs).2
  obtain ⟨b, _, hb⟩ := Finset.mem_map.1
    ((SignedInterface.mem_tagged_ports (Y.mapPorts f) j s).1 ht).2
  exact hsep a b (ha.trans hb.symm)

theorem mapped_avoids (e f : B ↪ B) (hsep : ∀ a b, e a ≠ f b)
    {X Y Z : SignedInterface B} {i j k : ℕ}
    (F : SignedInterface.Program ((X.mapPorts e).tagged i) ((Y.mapPorts e).tagged j)) :
    AvoidsSelection F.1 (fun s => s ∈ ((Z.mapPorts f).tagged k).ports) :=
  SignedInterface.program_avoids
    (mapped_tagged_disjoint e f hsep X Z i k)
    (mapped_tagged_disjoint e f hsep Y Z j k) F

/-- Avoidance is closed under addition, including extended
coefficients and overlapping residual configuration values. -/
theorem add_avoids (S T : SeriesAtOne (ℕ × B)) (A : (ℕ × B) → Prop)
    (hS : AvoidsSelection S A) (hT : AvoidsSelection T A) :
    AvoidsSelection (S + T) A :=
  fun C hC a ha => (signedSupport_add S T (fun s _ => ¬ A s)
    (fun s _ => ¬ A s) hS hT C hC a ha).elim id id

/-- Tensor preserves composition in the fixed-copy category. -/
theorem tensor_compose [DecidableEq B] (T : TensorPorts B)
    {X Y Z U V W : SignedInterface B}
    (F : Tagged.Arrow X Y) (G : Tagged.Arrow Y Z)
    (H : Tagged.Arrow U V) (K : Tagged.Arrow V W) :
    Tagged.compose (T.tensorArrow F H) (T.tensorArrow G K) =
      T.tensorArrow (Tagged.compose F G) (Tagged.compose H K) := by
  apply Subtype.ext
  let L := embedArrow T.left F
  let L' := Tagged.shiftRight (embedArrow T.left G)
  let R := embedArrow T.right H
  let R' := Tagged.shiftRight (embedArrow T.right K)
  let A := fun s => s ∈ ((Y.mapPorts T.left).tagged 1).ports
  let D := fun s => s ∈ ((V.mapPorts T.right).tagged 1).ports
  have hL : AvoidsSelection (L.1 + L'.1) D :=
    add_avoids _ _ _
      (mapped_avoids T.left T.right T.separate L)
      (mapped_avoids T.left T.right T.separate L')
  have hR : AvoidsSelection (R.1 + R'.1) A :=
    add_avoids _ _ _
      (mapped_avoids T.right T.left (fun a b h => T.separate b a h.symm) R)
      (mapped_avoids T.right T.left (fun a b h => T.separate b a h.symm) R')
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute ((L.1 + R.1) + portSeries (Tagged.tagPerm Tagged.stepPerm)
      ((embedArrow T.left G).1 + (embedArrow T.right K).1))
      (fun s => s ∈ ((T.tensorObj Y V).tagged 1).ports)) =
    (embedArrow T.left (Tagged.compose F G)).1 +
      (embedArrow T.right (Tagged.compose H K)).1
  rw [portSeries_add, tensor_cut]
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute ((L.1 + R.1) + (L'.1 + R'.1)) (fun s => A s ∨ D s)) = _
  rw [add_add_add_comm L.1 R.1 L'.1 R'.1,
    execute_independent _ _ A D hL hR, portSeries_add,
    embedArrow_compose, embedArrow_compose]
  rfl


/-- The ports of the tensor object are the disjoint sum of the
original port sets, with their chosen embeddings. -/
noncomputable def tensorPortEquiv [DecidableEq B] (T : TensorPorts B)
    (X Y : SignedInterface B) :
    ({b // b ∈ X.ports} ⊕ {b // b ∈ Y.ports}) ≃
      {b // b ∈ (T.tensorObj X Y).ports} := by
  let d : ({b // b ∈ X.ports} ⊕ {b // b ∈ Y.ports}) →
      {b // b ∈ (T.tensorObj X Y).ports} :=
    Sum.elim
      (fun b => ⟨T.left b.1, Finset.mem_union.2
        (Or.inl (Finset.mem_map.2 ⟨b.1, b.2, rfl⟩))⟩)
      (fun b => ⟨T.right b.1, Finset.mem_union.2
        (Or.inr (Finset.mem_map.2 ⟨b.1, b.2, rfl⟩))⟩)
  refine Equiv.ofBijective d ⟨?_, ?_⟩
  · intro a b h
    have he := congrArg Subtype.val h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        exact congrArg Sum.inl (Subtype.ext (T.left.injective he))
      | inr b => exact False.elim (T.separate a.1 b.1 he)
    | inr a =>
      cases b with
      | inl b => exact False.elim (T.separate b.1 a.1 he.symm)
      | inr b =>
        exact congrArg Sum.inr (Subtype.ext (T.right.injective he))
  · intro b
    have hb : b.1 ∈ (X.mapPorts T.left).ports ∪ (Y.mapPorts T.right).ports := b.2
    rcases Finset.mem_union.1 hb with hl | hr
    · obtain ⟨a, ha, he⟩ := Finset.mem_map.1 hl
      exact ⟨.inl ⟨a, ha⟩, Subtype.ext he⟩
    · obtain ⟨a, ha, he⟩ := Finset.mem_map.1 hr
      exact ⟨.inr ⟨a, ha⟩, Subtype.ext he⟩

/-- The identity on the tensor object is the sum of the two
mapped identity wire families. -/
theorem tensor_wireSeries [DecidableEq B] (T : TensorPorts B)
    (X Y : SignedInterface B) (i j : ℕ) :
    Tagged.wireSeries (T.tensorObj X Y) i j =
      Tagged.wireSeries (X.mapPorts T.left) i j +
      Tagged.wireSeries (Y.mapPorts T.right) i j := by
  let d := T.tensorPortEquiv X Y
  let P := Sum.elim
    (Tagged.wireClause (X.mapPorts T.left) i j ∘ mappedPortEquiv T.left X)
    (Tagged.wireClause (Y.mapPorts T.right) i j ∘ mappedPortEquiv T.right Y)
  have hcl (b : {b // b ∈ X.ports} ⊕ {b // b ∈ Y.ports}) :
      Tagged.wireClause (T.tensorObj X Y) i j (d b) = P b := by
    cases b with
    | inl b =>
      have hs : (T.tensorObj X Y).Allows (T.left b.1)
          (X.sign b) :=
        (T.tensorObj_allows X Y _ _).2 (Or.inl ⟨b.1, rfl, b.2, rfl⟩)
      obtain ⟨hb, hs⟩ := hs
      have hm : (X.mapPorts T.left).sign (mappedPortEquiv T.left X b) = X.sign b :=
        X.mapPorts_sign T.left b.1 b.2 (mappedPortEquiv T.left X b).2
      change (T.tensorObj X Y).sign (d (.inl b)) = X.sign b at hs
      change Tagged.wireClause (T.tensorObj X Y) i j (d (.inl b)) =
        Tagged.wireClause (X.mapPorts T.left) i j (mappedPortEquiv T.left X b)
      unfold Tagged.wireClause
      rw [hs, hm]
      rfl
    | inr b =>
      have hs : (T.tensorObj X Y).Allows (T.right b.1)
          (Y.sign b) :=
        (T.tensorObj_allows X Y _ _).2 (Or.inr ⟨b.1, rfl, b.2, rfl⟩)
      obtain ⟨hb, hs⟩ := hs
      have hm : (Y.mapPorts T.right).sign (mappedPortEquiv T.right Y b) = Y.sign b :=
        Y.mapPorts_sign T.right b.1 b.2 (mappedPortEquiv T.right Y b).2
      change (T.tensorObj X Y).sign (d (.inr b)) = Y.sign b at hs
      change Tagged.wireClause (T.tensorObj X Y) i j (d (.inr b)) =
        Tagged.wireClause (Y.mapPorts T.right) i j (mappedPortEquiv T.right Y b)
      unfold Tagged.wireClause
      rw [hs, hm]
      rfl
  have hp : Tagged.wireSeries (T.tensorObj X Y) i j = present P (fun _ => 1) := by
    funext C
    let E : {b : {b // b ∈ X.ports} ⊕ {b // b ∈ Y.ports} //
          Configuration.mk (P b) = C} ≃
        {b : {b // b ∈ (T.tensorObj X Y).ports} //
          Configuration.mk (Tagged.wireClause (T.tensorObj X Y) i j b) = C} :=
      Equiv.ofBijective (fun b => ⟨d b.1, by rw [hcl]; exact b.2⟩) (by
        constructor
        · intro a b h
          exact Subtype.ext (d.injective (congrArg Subtype.val h))
        · intro b
          obtain ⟨a, ha⟩ := d.surjective b.1
          refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
          rw [← hcl a, ha]
          exact b.2)
    exact (E.tsum_eq (fun _ => (1 : ENNReal))).symm
  have reindex_wire (e : B ↪ B) (Z : SignedInterface B) :
      present (Tagged.wireClause (Z.mapPorts e) i j ∘ mappedPortEquiv e Z)
        (fun _ => 1) = Tagged.wireSeries (Z.mapPorts e) i j := by
    funext C
    let E : {b : {b // b ∈ Z.ports} //
          Configuration.mk ((Tagged.wireClause (Z.mapPorts e) i j ∘ mappedPortEquiv e Z) b) = C} ≃
        {b : {b // b ∈ (Z.mapPorts e).ports} //
          Configuration.mk (Tagged.wireClause (Z.mapPorts e) i j b) = C} :=
      (mappedPortEquiv e Z).subtypeEquiv (fun _ => Iff.rfl)
    exact E.tsum_eq (fun _ => (1 : ENNReal))
  rw [hp]
  have hw : (fun (_ : {b // b ∈ X.ports} ⊕ {b // b ∈ Y.ports}) => (1 : ENNReal)) =
      Sum.elim (fun _ => 1) (fun _ => 1) := by
    funext b
    cases b <;> rfl
  rw [hw]
  unfold P
  rw [present_sum, reindex_wire, reindex_wire]

theorem tensor_identity [DecidableEq B] (T : TensorPorts B)
    (X Y : SignedInterface B) :
    T.tensorArrow (Tagged.identity X) (Tagged.identity Y) =
      Tagged.identity (T.tensorObj X Y) := by
  apply Subtype.ext
  change (embedArrow T.left (Tagged.identity X)).1 +
    (embedArrow T.right (Tagged.identity Y)).1 =
      Tagged.wireSeries (T.tensorObj X Y) 0 1
  rw [embedArrow_identity, embedArrow_identity, tensor_wireSeries]
  rfl


end TensorPorts
end SeriesAtOne
end Contraction
