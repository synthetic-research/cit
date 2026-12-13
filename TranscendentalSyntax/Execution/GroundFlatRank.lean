import TranscendentalSyntax.Execution.GroundPairBasis
import TranscendentalSyntax.Execution.GroundProbeContexts

/-!
# Intrinsic rank of finite observable programmes

A finite list of pairs and a scalar-support flag present an indexed
programme. The canonical maximal family attains the minimum rank
among all equivalent finite presentations, including any restriction
on individual flows inherited by subfamilies.
-/
namespace TranscendentalSyntax
namespace GroundBasis

open GroundSemantics
universe v
variable {Symbol : Type v}

def FlatIndex (L : List (GroundProbe.Pair Symbol)) (scalar : Prop) :=
  {p : GroundProbe.Pair Symbol // p ∈ L} ⊕ {_u : Unit // scalar}

def flat (L : List (GroundProbe.Pair Symbol)) (scalar : Prop) :
    FlatIndex L scalar → Option (GroundProbe.Pair Symbol)
  | .inl p => some p.val
  | .inr _ => none

theorem flat_scalar (L : List (GroundProbe.Pair Symbol)) (scalar : Prop) :
    GroundProbe.ScalarSupport (flat L scalar) ↔ scalar := by
  constructor
  · rintro ⟨i,hi⟩
    cases i with
    | inl p => cases hi
    | inr u => exact u.property
  · intro h
    exact ⟨.inr ⟨(),h⟩,rfl⟩

theorem flat_pair (L : List (GroundProbe.Pair Symbol)) (scalar : Prop) (s t : Term Symbol) :
    GroundProbe.PairSupport (flat L scalar) s t ↔ PairLanguage L s t := by
  constructor
  · rintro ⟨hs,ht,i,u,v,hi,ρ,hu,hv⟩
    cases i with
    | inr j => cases hi
    | inl p =>
      have he : p.val = (u,v) := Option.some.inj hi
      exact ⟨hs,ht,p.val,p.property,ρ,by rw [he]; exact hu,by rw [he]; exact hv⟩
  · rintro ⟨hs,ht,p,hp,ρ,hu,hv⟩
    exact ⟨hs,ht,.inl ⟨p,hp⟩,p.1,p.2,by cases p; rfl,ρ,hu,hv⟩

theorem flat_equivalent (c a b : Symbol) (L K : List (GroundProbe.Pair Symbol))
    (scalar scalar' : Prop) :
    GroundEquivalent (GroundProbe.family a b (flat L scalar))
      (GroundProbe.family a b (flat K scalar')) ↔
      (scalar ↔ scalar') ∧ PairEquivalent L K := by
  rw [GroundProbe.ground_equivalent_iff c,flat_scalar,flat_scalar]
  constructor
  · rintro ⟨hs,hp⟩
    exact ⟨hs,fun s t => (flat_pair L scalar s t).symm.trans
      ((hp s t).trans (flat_pair K scalar' s t))⟩
  · rintro ⟨hs,hp⟩
    exact ⟨hs,fun s t => (flat_pair L scalar s t).trans
      ((hp s t).trans (flat_pair K scalar' s t).symm)⟩

theorem flat_canonical (fresh : FreshSupply Symbol) (c a b : Symbol)
    (L K : List (GroundProbe.Pair Symbol)) (scalar scalar' : Prop) :
    GroundEquivalent (GroundProbe.family a b (flat L scalar))
      (GroundProbe.family a b (flat K scalar')) ↔
      (scalar ↔ scalar') ∧ PairSameVariants (pairMaxima L) (pairMaxima K) := by
  rw [flat_equivalent c a b L K scalar scalar',pair_equivalent_iff_maxima fresh]

/-- The canonical family itself is a permitted presentation whenever
the original family satisfies a pointwise restriction. It minimizes
the rank even against unrestricted finite presentations. -/
theorem flat_rank_attained (fresh : FreshSupply Symbol) (c a b : Symbol)
    (L : List (GroundProbe.Pair Symbol)) (scalar : Prop)
    (Allowed : GroundProbe.Pair Symbol → Prop) (hL : ∀ p ∈ L, Allowed p) :
    (∀ p ∈ pairMaxima L, Allowed p) ∧
    GroundEquivalent (GroundProbe.family a b (flat L scalar))
      (GroundProbe.family a b (flat (pairMaxima L) scalar)) ∧
    (∀ (K : List (GroundProbe.Pair Symbol)) (scalar' : Prop),
      GroundEquivalent (GroundProbe.family a b (flat L scalar))
        (GroundProbe.family a b (flat K scalar')) →
      pairRank (pairMaxima L) ≤ pairRank K) := by
  refine ⟨fun p hp => hL p (pair_maxima_mem L p hp),
    (flat_equivalent c a b L (pairMaxima L) scalar scalar).mpr
      ⟨Iff.rfl,pair_maxima_equivalent L⟩,?_⟩
  intro K scalar' h
  exact pair_rank_minimal fresh L K ((flat_equivalent c a b L K scalar scalar').mp h).2

/-- Canonical bases determine all elementary execution observations,
and conversely, by the verified characteristic-context theorem. -/
theorem flat_contextual_canonical [DecidableEq Symbol] (fresh : FreshSupply Symbol)
    (c a b : Symbol) (hne : a ≠ b) (L K : List (GroundProbe.Pair Symbol))
    (scalar scalar' : Prop) :
    ((ClassGroundSupport (GroundProbe.family a b (flat L scalar)) (fun _ => False) [] ↔
      ClassGroundSupport (GroundProbe.family a b (flat K scalar')) (fun _ => False) []) ∧
      (∀ s t : Term Symbol, GroundTerm s → GroundTerm t →
        (ClassGroundSupport (add (GroundProbe.family a b (flat L scalar))
          (GroundProbe.probeContext a b s t (.symbol c))) (GroundProbe.selected a b) [.term (.symbol c)] ↔
        ClassGroundSupport (add (GroundProbe.family a b (flat K scalar'))
          (GroundProbe.probeContext a b s t (.symbol c))) (GroundProbe.selected a b) [.term (.symbol c)]))) ↔
      (scalar ↔ scalar') ∧ PairSameVariants (pairMaxima L) (pairMaxima K) :=
  (GroundProbe.contextual_probe_full_abstraction (P := flat L scalar) c hne (flat K scalar')).symm.trans
    (flat_canonical fresh c a b L K scalar scalar')

end GroundBasis
end TranscendentalSyntax
