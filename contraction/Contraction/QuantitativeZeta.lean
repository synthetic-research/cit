import TranscendentalSyntax.Execution.GroundPairBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite weighted symbolic reconstruction

A fresh ground instance of a pattern tests exactly its symbolic
subsumers, including sharing between endpoints of a packed pair.
On a finite family with one representative per mutual-instantiation
class, the resulting triangular sums determine cancellative weights.

This is the finite-coefficient part of CR3.B. It makes no claim about
cancellation at infinity, effective choice of fresh constants, or
arbitrary-test adequacy.
-/
namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax GroundBasis GroundSemantics
open scoped BigOperators
universe v w
variable {Symbol : Type v} {M : Type w} [AddCancelCommMonoid M]

/-- A single fresh ground instance witnesses precisely subsumption. -/
theorem encode_instance_iff (e : Nat → Symbol)
    (he : ∀ x y, e x = e y → x = y) (s t : Term Symbol)
    (hs : ∀ x, e x ∉ symbols s) (ht : ∀ x, e x ∉ symbols t) :
    Instance (encode e s) t ↔ Instance s t := by
  constructor
  · rintro ⟨ρ,hρ⟩
    refine ⟨fun x => decode e (ρ x),?_⟩
    have hd := congrArg (decode e) hρ
    rw [decode_subst e t ρ ht, decode_encode e he s hs] at hd
    exact hd
  · intro h
    exact (show Instance (encode e s) s from ⟨_,rfl⟩).trans h

/-- Zeta sum over symbolic supersumers (or, at a ground point,
over the matching patterns). -/
noncomputable def zeta (T : Finset (Term Symbol)) (a : Term Symbol → M)
    (s : Term Symbol) : M := by
  classical
  exact ∑ t ∈ T.filter (fun t => Instance s t), a t

theorem zeta_encode (T : Finset (Term Symbol)) (a : Term Symbol → M)
    (s : Term Symbol) (e : Nat → Symbol)
    (he : ∀ x y, e x = e y → x = y)
    (hs : ∀ x, e x ∉ symbols s)
    (ht : ∀ t ∈ T, ∀ x, e x ∉ symbols t) :
    zeta T a (encode e s) = zeta T a s := by
  classical
  unfold zeta
  congr 1
  ext t
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1,(encode_instance_iff e he s t hs (ht t h.1)).mp h.2⟩,
    fun h => ⟨h.1,(encode_instance_iff e he s t hs (ht t h.1)).mpr h.2⟩⟩

/-- All the symbolic sums are recovered from ground observations. -/
theorem symbolic_zeta_of_ground (fresh : FreshSupply Symbol)
    (T : Finset (Term Symbol)) (a b : Term Symbol → M)
    (h : ∀ x, GroundTerm x → zeta T a x = zeta T b x) :
    ∀ s, zeta T a s = zeta T b s := by
  classical
  intro s
  obtain ⟨e,he,hfresh⟩ := fresh (symbols s ++ T.toList.flatMap symbols)
  have hs : ∀ x, e x ∉ symbols s := fun x hx =>
    hfresh x (List.mem_append_left _ hx)
  have ht : ∀ t ∈ T, ∀ x, e x ∉ symbols t := by
    intro t hT x hx
    exact hfresh x (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨t,Finset.mem_toList.mpr hT,hx⟩))
  have hg : GroundTerm (encode e s) := ground_term_subst _ (fun _ _ => rfl) s
  rw [← zeta_encode T a s e he hs ht, ← zeta_encode T b s e he hs ht]
  exact h _ hg

/-- Finite triangular reconstruction: maximal disagreement cannot be
hidden by strictly more general patterns. No order on variable names
or arbitrary linear extension of the subsumption preorder is needed. -/
theorem zeta_injective_on (T : Finset (Term Symbol)) (a b : Term Symbol → M)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, Variant s t → s = t)
    (h : ∀ s ∈ T, zeta T a s = zeta T b s) :
    ∀ s ∈ T, a s = b s := by
  classical
  intro s hs
  by_contra hne
  let D := T.filter (fun t => a t ≠ b t)
  have hsD : s ∈ D.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hs,hne⟩)
  obtain ⟨t,ht,_⟩ := maximal_above D.toList s hsD
  have htD := Finset.mem_filter.mp (Finset.mem_toList.mp ht.1)
  let U := T.filter (fun u => Instance t u)
  have htU : t ∈ U := Finset.mem_filter.mpr ⟨htD.1,Instance.refl t⟩
  have he : ∑ u ∈ U.erase t, a u = ∑ u ∈ U.erase t, b u := by
    apply Finset.sum_congr rfl
    intro u hu
    obtain ⟨hut,huU⟩ := Finset.mem_erase.mp hu
    have huT := Finset.mem_filter.mp huU
    by_contra hneq
    have huD : u ∈ D.toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨huT.1,hneq⟩)
    exact hut ((hsep t htD.1 u huT.1 ⟨huT.2,ht.2 u huD huT.2⟩).symm)
  have hz := h t htD.1
  change (∑ u ∈ U, a u) = ∑ u ∈ U, b u at hz
  rw [← Finset.sum_erase_add U a htU, ← Finset.sum_erase_add U b htU, he] at hz
  exact htD.2 (add_left_cancel hz)

/-- Equality of all ground weights implies equality of all finite
symbolic coefficients on a common variant-separated support. -/
theorem ground_zeta_injective (fresh : FreshSupply Symbol)
    (T : Finset (Term Symbol)) (a b : Term Symbol → M)
    (hsep : ∀ s ∈ T, ∀ t ∈ T, Variant s t → s = t)
    (h : ∀ x, GroundTerm x → zeta T a x = zeta T b x) :
    ∀ s ∈ T, a s = b s :=
  zeta_injective_on T a b hsep (fun s _ => symbolic_zeta_of_ground fresh T a b h s)

/-- The fresh-point argument respects the joint substitution at both
endpoints. Independent freshening of the endpoints is not used. -/
theorem fresh_pair_instance_iff (e : Nat → Symbol)
    (he : ∀ x y, e x = e y → x = y)
    (p q : GroundProbe.Pair Symbol)
    (hp : ∀ x, e x ∉ symbols (pack p))
    (hq : ∀ x, e x ∉ symbols (pack q)) :
    PairInstance (encode e p.1, encode e p.2) q ↔ PairInstance p q := by
  rw [← pack_instance, ← pack_instance]
  change Instance (encode e (pack p)) (pack q) ↔ Instance (pack p) (pack q)
  exact encode_instance_iff e he _ _ hp hq

end QuantitativeZeta
end Contraction
