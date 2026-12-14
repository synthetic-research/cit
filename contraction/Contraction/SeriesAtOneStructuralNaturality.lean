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
  let q := Tagged.tagPerm (Equiv.swap 1 2)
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
    have hq : q (0,b) = (0,b) := by decide
    rw [hq, hfix 0 b (by decide)]
    change (Tagged.returnPerm 0,b) = _
    rw [Tagged.returnPerm_zero]
  · change portSeries (Tagged.tagPerm Tagged.returnPerm)
      (execute (F.1 + portSeries (Tagged.tagPerm Tagged.stepPerm) (e.series 0 1))
        (fun s => s ∈ (Y.tagged 1).ports)) = _
    rw [e.series_tag, Tagged.stepPerm_zero, Tagged.stepPerm_one]
    change execute (F.1 + e.series 1 2) _ = portSeries p (portSeries q F.1) at h
    rw [h, portSeries_comp, portSeries_comp]
    rfl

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
  let q := Tagged.tagPerm (Equiv.swap 0 1)
  let r := (((Tagged.tagPerm Tagged.stepPerm).trans q).trans p).trans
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

end SeriesAtOne
end Contraction
