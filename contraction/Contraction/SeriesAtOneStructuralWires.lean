import Contraction.SeriesAtOneWires
import Contraction.SeriesAtOnePorts

/-!
# Structural wire programmes

Structural maps are sign-preserving bijections of the actual finite
port sets. Their wires carry the original variable, with coefficient
one. This module does not yet assert that these maps compose as
bijections or that they form categorical isomorphisms.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe v
variable {B : Type v}

/-- A bijection of finite signed ports, with no action on term symbols. -/
structure PortIso (X Y : SignedInterface B) where
  equiv : {b // b ∈ X.ports} ≃ {b // b ∈ Y.ports}
  sign_eq : ∀ b, Y.sign (equiv b) = X.sign b

namespace PortIso

variable {X Y Z : SignedInterface B}

def refl (X : SignedInterface B) : PortIso X X :=
  ⟨Equiv.refl _, fun _ => rfl⟩

def symm (e : PortIso X Y) : PortIso Y X :=
  ⟨e.equiv.symm, fun b => by
    have h := e.sign_eq (e.equiv.symm b)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm⟩

def trans (e : PortIso X Y) (f : PortIso Y Z) : PortIso X Z :=
  ⟨e.equiv.trans f.equiv, fun b =>
    (f.sign_eq (e.equiv b)).trans (e.sign_eq b)⟩

/-- One wire per source port, targeting the corresponding port of Y. -/
def clause (e : PortIso X Y) (i j : ℕ) (b : {b // b ∈ X.ports}) :
    Clause (ℕ × B) :=
  [.literal ⟨(X.sign b).flip, (i, b.1), .var 0⟩,
   .literal ⟨X.sign b, (j, (e.equiv b).1), .var 0⟩]

noncomputable def series (e : PortIso X Y) (i j : ℕ) : SeriesAtOne (ℕ × B) :=
  present (e.clause i j) (fun _ => 1)

theorem clause_bound (e : PortIso X Y) (i j : ℕ)
    (b : {b // b ∈ X.ports}) (a : Literal (ℕ × B))
    (ha : Item.literal a ∈ e.clause i j b) :
    SignedInterface.HomBound (X.tagged i) (Y.tagged j) a.symbol a.sign := by
  apply (SignedInterface.tagged_homBound_iff X Y i j a.symbol a.sign).2
  simp only [clause, List.mem_cons, List.not_mem_nil, or_false, Item.literal.injEq] at ha
  rcases ha with rfl | rfl
  · exact Or.inl ⟨rfl, b.2, rfl⟩
  · exact Or.inr ⟨rfl, (e.equiv b).2, e.sign_eq b⟩

theorem series_bound (e : PortIso X Y) (i j : ℕ) :
    SignedSupport (e.series i j) (SignedInterface.HomBound (X.tagged i) (Y.tagged j)) := by
  classical
  intro C hC a ha
  have hb : ∃ b : {b // b ∈ X.ports}, Configuration.mk (e.clause i j b) = C := by
    by_contra hn
    apply hC
    unfold series present
    exact ENNReal.tsum_eq_zero.2 fun b => False.elim (hn ⟨b.1, b.2⟩)
  obtain ⟨b, hb⟩ := hb
  have hv := configuration_eq_iff_clauseVariant.1 ((mk_representative C).trans hb.symm)
  obtain ⟨d, hd, hs, ht⟩ := instanceOf_signed_symbol hv.1 ha
  have h := e.clause_bound i j b d hd
  rw [hs, ht] at h
  exact h

noncomputable def program (e : PortIso X Y) (i j : ℕ) :
    SignedInterface.Program (X.tagged i) (Y.tagged j) :=
  ⟨e.series i j, e.series_bound i j⟩

noncomputable def arrow (e : PortIso X Y) : Tagged.Arrow X Y :=
  e.program 0 1

theorem refl_arrow (X : SignedInterface B) :
    (refl X).arrow = Tagged.identity X := rfl

theorem clause_tag (e : PortIso X Y) (i j : ℕ) (p : Equiv.Perm ℕ)
    (b : {b // b ∈ X.ports}) :
    portClause (Tagged.tagPerm p) (e.clause i j b) =
      e.clause (p i) (p j) b := rfl

theorem series_tag (e : PortIso X Y) (i j : ℕ) (p : Equiv.Perm ℕ) :
    portSeries (Tagged.tagPerm p) (e.series i j) = e.series (p i) (p j) := by
  unfold series
  rw [← present_port]
  have he : portClause (Tagged.tagPerm p) ∘ e.clause i j =
      e.clause (p i) (p j) := funext (e.clause_tag i j p)
  rw [he]

/-- Realize a structural bijection by relabelling only the output
heads of an ordinary identity wire family. The ambient permutation
fixes every symbol outside the union of the old and new output
interfaces, so it also fixes the entire input tag. -/
theorem series_eq_transport (e : PortIso X Y) (i j : ℕ) (hij : i ≠ j) :
    ∃ p : Equiv.Perm (ℕ × B),
      (∀ b : {b // b ∈ X.ports}, p (j,b.1) = (j,(e.equiv b).1)) ∧
      (∀ (n : ℕ) (b : B), n ≠ j → p (n,b) = (n,b)) ∧
      e.series i j = portSeries p (Tagged.wireSeries X i j) := by
  classical
  let S := (X.tagged j).ports
  let V := S ∪ (Y.tagged j).ports
  let f : ℕ × B → ℕ × B := fun s =>
    if h : s.2 ∈ X.ports then (j,(e.equiv ⟨s.2,h⟩).1) else s
  have hfV : ∀ s ∈ S, f s ∈ V := by
    intro s hs
    have hm := (SignedInterface.mem_tagged_ports X j s).1 hs
    have he : f s = (j,(e.equiv ⟨s.2,hm.2⟩).1) := by simp [f, hm.2]
    rw [he]
    exact Finset.mem_union.2 (Or.inr ((SignedInterface.mem_tagged_ports Y j _).2
      ⟨rfl,(e.equiv ⟨s.2,hm.2⟩).2⟩))
  have hf : Set.InjOn f S := by
    intro s hs t ht h
    have hm := (SignedInterface.mem_tagged_ports X j s).1 hs
    have hn := (SignedInterface.mem_tagged_ports X j t).1 ht
    have he : (j,(e.equiv ⟨s.2,hm.2⟩).1) =
        (j,(e.equiv ⟨t.2,hn.2⟩).1) := by simpa [f, hm.2, hn.2] using h
    have hval := congrArg (fun x : ℕ × B => x.2) he
    have hsub := e.equiv.injective (Subtype.ext hval)
    exact Prod.ext (hm.1.trans hn.1.symm) (congrArg Subtype.val hsub)
  obtain ⟨p,hp,hfix⟩ := exists_portPerm_extend
    (S := S) (V := V) (f := f) Finset.subset_union_left hfV hf
  have hout (b : {b // b ∈ X.ports}) : p (j,b.1) = (j,(e.equiv b).1) := by
    rw [hp _ ((SignedInterface.mem_tagged_ports X j _).2 ⟨rfl,b.2⟩)]
    simp [f,b.2]
  have hother (n : ℕ) (b : B) (hn : n ≠ j) : p (n,b) = (n,b) := by
    apply hfix
    intro h
    rcases Finset.mem_union.1 h with hx | hy
    · exact hn ((SignedInterface.mem_tagged_ports X j _).1 hx).1
    · exact hn ((SignedInterface.mem_tagged_ports Y j _).1 hy).1
  have hin (b : B) : p (i,b) = (i,b) := hother i b hij
  refine ⟨p,hout,hother,?_⟩
  unfold series Tagged.wireSeries
  rw [← present_port]
  have hcl : portClause p ∘ Tagged.wireClause X i j = e.clause i j := by
    funext b
    simp only [Function.comp_apply, Tagged.wireClause, clause, portClause,
      List.map_cons, List.map_nil, portItem, portLiteral, hin, hout]
  rw [hcl]

end PortIso
end SeriesAtOne
end Contraction
