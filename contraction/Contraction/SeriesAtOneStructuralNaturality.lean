import Contraction.SeriesAtOneStructuralTensor

/-!
# Fixed-copy structural transport

For naturality it suffices to compare literal-head maps on each
original component. The two transport lemmas expose their actions
in the fixed source/target tags rather than in a local three-tag cut.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne

universe v
variable {B : Type v}

namespace PortIso

/-- Postcomposition in the fixed-copy category acts on output heads
by the structural port map, fixing all input heads. -/
theorem compose_right_transport [DecidableEq B]
    {X Y Z : SignedInterface B} (F : Tagged.Arrow X Y) (e : PortIso Y Z) :
    ∃ p : Equiv.Perm (ℕ × B),
      (∀ b : {b // b ∈ Y.ports}, p (1,b.1) = (1,(e.equiv b).1)) ∧
      (∀ b : B, p (0,b) = (0,b)) ∧
      (Tagged.compose F e.arrow).1 = portSeries p F.1 := by
  obtain ⟨p,hout,hfix,h⟩ := e.execute_right (X := X)
    (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) F
  let q : Equiv.Perm (ℕ × B) := Tagged.tagPerm (Equiv.swap 1 2)
  let r := (q.trans p).trans (Tagged.tagPerm Tagged.returnPerm)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro b
    change Tagged.tagPerm Tagged.returnPerm (p (q (1,b.1))) = _
    have hq : q (1,b.1) = (2,b.1) := by
      change (Equiv.swap 1 2 1,b.1) = _
      rw [Equiv.swap_apply_left]
    rw [hq, hout]
    change (Tagged.returnPerm 2,(e.equiv b).1) = _
    rw [Tagged.returnPerm_two]
  · intro b
    change Tagged.tagPerm Tagged.returnPerm (p (q (0,b))) = _
    have hq : q (0,b) = (0,b) := by
      change (Equiv.swap 1 2 0,b) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rw [hq, hfix 0 b (by decide)]
    change (Tagged.returnPerm 0,b) = _
    rw [Tagged.returnPerm_zero]
  · change portSeries (Tagged.tagPerm Tagged.returnPerm)
      (execute (F.1 + portSeries (Tagged.tagPerm Tagged.stepPerm) (e.series 0 1))
        (fun s => s ∈ (Y.tagged 1).ports)) = _
    rw [e.series_tag, Tagged.stepPerm_zero, Tagged.stepPerm_one]
    change execute (F.1 + e.series 1 2) _ = portSeries p (portSeries q F.1) at h
    rw [h, portSeries_comp, portSeries_comp]
    <;> rfl

/-- Precomposition in the fixed-copy category acts on input heads
by the inverse structural port map, fixing all output heads. -/
theorem compose_left_transport [DecidableEq B]
    {X Y Z : SignedInterface B} (e : PortIso X Y) (F : Tagged.Arrow Y Z) :
    ∃ p : Equiv.Perm (ℕ × B),
      (∀ b : {b // b ∈ Y.ports}, p (0,b.1) = (0,(e.equiv.symm b).1)) ∧
      (∀ b : B, p (1,b) = (1,b)) ∧
      (Tagged.compose e.arrow F).1 = portSeries p F.1 := by
  obtain ⟨p,hin,hfix,h⟩ := e.execute_left (Z := Z)
    (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    (Tagged.shiftRight F)
  let q : Equiv.Perm (ℕ × B) := Tagged.tagPerm (Equiv.swap 0 1)
  let r := (((Tagged.tagPerm (Base := B) Tagged.stepPerm).trans q).trans p).trans
    (Tagged.tagPerm Tagged.returnPerm)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro b
    change Tagged.tagPerm Tagged.returnPerm (p (q (Tagged.tagPerm Tagged.stepPerm (0,b.1)))) = _
    have hq : q (Tagged.tagPerm Tagged.stepPerm (0,b.1)) = (0,b.1) := by
      change (Equiv.swap 0 1 (Tagged.stepPerm 0),b.1) = _
      rw [Tagged.stepPerm_zero, Equiv.swap_apply_right]
    rw [hq, hin]
    change (Tagged.returnPerm 0,(e.equiv.symm b).1) = _
    rw [Tagged.returnPerm_zero]
  · intro b
    change Tagged.tagPerm Tagged.returnPerm (p (q (Tagged.tagPerm Tagged.stepPerm (1,b)))) = _
    have hq : q (Tagged.tagPerm Tagged.stepPerm (1,b)) = (2,b) := by
      change (Equiv.swap 0 1 (Tagged.stepPerm 1),b) = _
      rw [Tagged.stepPerm_one, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rw [hq, hfix 2 b (by decide)]
    change (Tagged.returnPerm 2,b) = _
    rw [Tagged.returnPerm_two]
  · change portSeries (Tagged.tagPerm Tagged.returnPerm)
      (execute (e.series 0 1 + (Tagged.shiftRight F).1)
        (fun s => s ∈ (Y.tagged 1).ports)) = _
    change execute (e.series 0 1 + (Tagged.shiftRight F).1) _ =
      portSeries p (portSeries q (portSeries (Tagged.tagPerm Tagged.stepPerm) F.1)) at h
    rw [h, portSeries_comp, portSeries_comp, portSeries_comp]
    rfl

end PortIso

/-- Compare two permutation transports of an embedded component
by testing only its original finite head bound. -/
theorem transport_embedded_compare (e f : B ↪ B) (p q : Equiv.Perm B)
    (S : SeriesAtOne B) (U : Finset B)
    (hS : SignedSupport S (fun s _ => s ∈ U))
    (h : ∀ s ∈ U, p (e s) = q (f s)) :
    portSeries p (embeddedSeries e S) = portSeries q (embeddedSeries f S) := by
  obtain ⟨a,ha,he⟩ := embeddedSeries_eq_portSeries e S U hS
  obtain ⟨b,hb,hf⟩ := embeddedSeries_eq_portSeries f S U hS
  rw [he, hf, portSeries_comp, portSeries_comp]
  apply portSeries_congr_of_signedSupport (a.trans p) (b.trans q) S _ hS
  intro s t hs
  change p (a s) = q (b s)
  rw [ha s hs, hb s hs]
  exact h s hs


namespace TensorPorts

variable [DecidableEq B] (T : TensorPorts B)

/-- Symmetry is natural for arbitrary weighted programmes. On each
original component, the two paths agree on every permitted head.
This compares exact series, not only their wire or scalar parts. -/
theorem symmetry_naturality {X Y U V : SignedInterface B}
    (F : Tagged.Arrow X Y) (G : Tagged.Arrow U V) :
    Tagged.compose (T.tensorArrow F G) (T.symmetryPorts Y V).arrow =
      Tagged.compose (T.symmetryPorts X U).arrow (T.tensorArrow G F) := by
  obtain ⟨p,hpout,hpin,hp⟩ :=
    PortIso.compose_right_transport (T.tensorArrow F G) (T.symmetryPorts Y V)
  obtain ⟨q,hqin,hqout,hq⟩ :=
    PortIso.compose_left_transport (T.symmetryPorts X U) (T.tensorArrow G F)
  apply Subtype.ext
  rw [hp,hq]
  change portSeries p (embeddedSeries (liftPortEmbedding T.left) F.1 +
      embeddedSeries (liftPortEmbedding T.right) G.1) =
    portSeries q (embeddedSeries (liftPortEmbedding T.left) G.1 +
      embeddedSeries (liftPortEmbedding T.right) F.1)
  rw [portSeries_add, portSeries_add]
  have hF : portSeries p (embeddedSeries (liftPortEmbedding T.left) F.1) =
      portSeries q (embeddedSeries (liftPortEmbedding T.right) F.1) := by
    apply transport_embedded_compare _ _ p q F.1
      ((X.tagged 0).ports ∪ (Y.tagged 1).ports)
      (arrow_finite_heads F _ Finset.subset_union_left Finset.subset_union_right)
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports X 0 s).1 hs
      let b : X.Port := ⟨s.2,hb⟩
      let c := T.tensorPortEquiv X U (.inl b)
      have h := hqin ((T.symmetryPorts X U).equiv c)
      dsimp only [c] at h
      rw [Equiv.symm_apply_apply, T.symmetryPorts_inl] at h
      change q (0,T.right b.1) = (0,T.left b.1) at h
      change p (s.1,T.left s.2) = q (s.1,T.right s.2)
      rw [ht,hpin]
      exact h.symm
    · obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports Y 1 s).1 hs
      let b : Y.Port := ⟨s.2,hb⟩
      have h := hpout (T.tensorPortEquiv Y V (.inl b))
      rw [T.symmetryPorts_inl] at h
      change p (1,T.left b.1) = (1,T.right b.1) at h
      change p (s.1,T.left s.2) = q (s.1,T.right s.2)
      rw [ht,hqout]
      exact h
  have hG : portSeries p (embeddedSeries (liftPortEmbedding T.right) G.1) =
      portSeries q (embeddedSeries (liftPortEmbedding T.left) G.1) := by
    apply transport_embedded_compare _ _ p q G.1
      ((U.tagged 0).ports ∪ (V.tagged 1).ports)
      (arrow_finite_heads G _ Finset.subset_union_left Finset.subset_union_right)
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports U 0 s).1 hs
      let b : U.Port := ⟨s.2,hb⟩
      let c := T.tensorPortEquiv X U (.inr b)
      have h := hqin ((T.symmetryPorts X U).equiv c)
      dsimp only [c] at h
      rw [Equiv.symm_apply_apply, T.symmetryPorts_inr] at h
      change q (0,T.left b.1) = (0,T.right b.1) at h
      change p (s.1,T.right s.2) = q (s.1,T.left s.2)
      rw [ht,hpin]
      exact h.symm
    · obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports V 1 s).1 hs
      let b : V.Port := ⟨s.2,hb⟩
      have h := hpout (T.tensorPortEquiv Y V (.inr b))
      rw [T.symmetryPorts_inr] at h
      change p (1,T.right b.1) = (1,T.left b.1) at h
      change p (s.1,T.right s.2) = q (s.1,T.left s.2)
      rw [ht,hqout]
      exact h
  rw [hF,hG,add_comm]

end TensorPorts

end SeriesAtOne
end Contraction
