import TranscendentalSyntax.Terms.GroundMaxima
import TranscendentalSyntax.Execution.GroundProbeAbstraction

/-!
# Canonical bases for simultaneous argument pairs

Encode a pair by a single binary term. This retains variable sharing
across the two endpoints. Maximal members are selected from the
original finite family, hence preserve any source-side restriction.
-/
namespace TranscendentalSyntax
namespace GroundBasis

open GroundSemantics ResourceOverlay
universe v
variable {Symbol : Type v}

def pack (p : GroundProbe.Pair Symbol) : Term Symbol := .pair p.1 p.2

def PairInstance (s t : GroundProbe.Pair Symbol) : Prop :=
  ∃ ρ : Nat → Term Symbol, t.1.subst ρ = s.1 ∧ t.2.subst ρ = s.2

theorem pack_instance (s t : GroundProbe.Pair Symbol) :
    Instance (pack s) (pack t) ↔ PairInstance s t := by
  constructor
  · rintro ⟨ρ,hρ⟩
    exact ⟨ρ,(Term.pair.inj hρ).1,(Term.pair.inj hρ).2⟩
  · rintro ⟨ρ,h₁,h₂⟩
    exact ⟨ρ,by simp only [pack,Term.subst_pair,h₁,h₂]⟩

theorem pack_ground (s t : Term Symbol) :
    GroundTerm (.pair s t) ↔ GroundTerm s ∧ GroundTerm t := by
  constructor
  · intro h
    exact ⟨fun ρ => (Term.pair.inj (h ρ)).1,fun ρ => (Term.pair.inj (h ρ)).2⟩
  · rintro ⟨hs,ht⟩ ρ
    rw [Term.subst_pair,hs ρ,ht ρ]

def PairLanguage (L : List (GroundProbe.Pair Symbol)) (s t : Term Symbol) : Prop :=
  GroundTerm s ∧ GroundTerm t ∧ ∃ p ∈ L, PairInstance (s,t) p

def PairEquivalent (L K : List (GroundProbe.Pair Symbol)) : Prop :=
  ∀ s t, PairLanguage L s t ↔ PairLanguage K s t

theorem pair_language_pack (L : List (GroundProbe.Pair Symbol)) (s t : Term Symbol) :
    PairLanguage L s t ↔ Language (L.map pack) (.pair s t) := by
  constructor
  · rintro ⟨hs,ht,p,hp,hi⟩
    exact ⟨(pack_ground s t).mpr ⟨hs,ht⟩,pack p,List.mem_map.mpr ⟨p,hp,rfl⟩,
      (pack_instance (s,t) p).mpr hi⟩
  · rintro ⟨hg,p,hp,hi⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨(pack_ground s t).mp hg |>.1,(pack_ground s t).mp hg |>.2,
      q,hq,(pack_instance (s,t) q).mp hi⟩

theorem language_pack_shape (L : List (GroundProbe.Pair Symbol)) (x : Term Symbol)
    (h : Language (L.map pack) x) : ∃ s t, x = .pair s t := by
  obtain ⟨_,p,hp,ρ,hρ⟩ := h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨q.1.subst ρ,q.2.subst ρ,hρ.symm⟩

theorem pair_equivalent_pack (L K : List (GroundProbe.Pair Symbol)) :
    PairEquivalent L K ↔ Equivalent (L.map pack) (K.map pack) := by
  constructor
  · intro h x
    constructor
    · intro hx
      obtain ⟨s,t,rfl⟩ := language_pack_shape L x hx
      exact (pair_language_pack K s t).mp ((h s t).mp ((pair_language_pack L s t).mpr hx))
    · intro hx
      obtain ⟨s,t,rfl⟩ := language_pack_shape K x hx
      exact (pair_language_pack L s t).mp ((h s t).mpr ((pair_language_pack K s t).mpr hx))
  · intro h s t
    exact (pair_language_pack L s t).trans ((h (.pair s t)).trans (pair_language_pack K s t).symm)

def PairMaximal (L : List (GroundProbe.Pair Symbol)) (p : GroundProbe.Pair Symbol) : Prop :=
  Maximal (L.map pack) (pack p)

noncomputable def pairMaxima (L : List (GroundProbe.Pair Symbol)) : List (GroundProbe.Pair Symbol) := by
  classical
  exact L.filter (fun p => decide (PairMaximal L p))

theorem pack_injective {s t : GroundProbe.Pair Symbol} (h : pack s = pack t) : s = t :=
  Prod.ext (Term.pair.inj h).1 (Term.pair.inj h).2

theorem pairMaxima_pack (L : List (GroundProbe.Pair Symbol)) :
    (pairMaxima L).map pack = maxima (L.map pack) := by
  classical
  unfold pairMaxima maxima PairMaximal
  rw [List.filter_map]
  rfl

def PairVariant (s t : GroundProbe.Pair Symbol) : Prop :=
  PairInstance s t ∧ PairInstance t s

theorem pair_variant_pack (s t : GroundProbe.Pair Symbol) :
    PairVariant s t ↔ Variant (pack s) (pack t) :=
  ⟨fun h => ⟨(pack_instance s t).mpr h.1,(pack_instance t s).mpr h.2⟩,
   fun h => ⟨(pack_instance s t).mp h.1,(pack_instance t s).mp h.2⟩⟩

theorem pair_maxima_equivalent (L : List (GroundProbe.Pair Symbol)) :
    PairEquivalent L (pairMaxima L) := by
  apply (pair_equivalent_pack _ _).mpr
  rw [pairMaxima_pack]
  exact maxima_equivalent _

def PairSameVariants (L K : List (GroundProbe.Pair Symbol)) : Prop :=
  (∀ s ∈ L, ∃ t ∈ K, PairVariant s t) ∧ (∀ t ∈ K, ∃ s ∈ L, PairVariant s t)

theorem pair_same_variants_pack (L K : List (GroundProbe.Pair Symbol)) :
    PairSameVariants L K ↔ SameVariants (L.map pack) (K.map pack) := by
  constructor
  · rintro ⟨h,h'⟩
    constructor
    · intro s hs
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
      obtain ⟨q,hq,hv⟩ := h p hp
      exact ⟨pack q,List.mem_map.mpr ⟨q,hq,rfl⟩,(pair_variant_pack p q).mp hv⟩
    · intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      obtain ⟨p,hp,hv⟩ := h' q hq
      exact ⟨pack p,List.mem_map.mpr ⟨p,hp,rfl⟩,(pair_variant_pack p q).mp hv⟩
  · rintro ⟨h,h'⟩
    constructor
    · intro p hp
      obtain ⟨t,ht,hv⟩ := h (pack p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact ⟨q,hq,(pair_variant_pack p q).mpr hv⟩
    · intro q hq
      obtain ⟨s,hs,hv⟩ := h' (pack q) (List.mem_map.mpr ⟨q,hq,rfl⟩)
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
      exact ⟨p,hp,(pair_variant_pack p q).mpr hv⟩

theorem pair_equivalent_iff_maxima (fresh : FreshSupply Symbol)
    (L K : List (GroundProbe.Pair Symbol)) :
    PairEquivalent L K ↔ PairSameVariants (pairMaxima L) (pairMaxima K) := by
  rw [pair_equivalent_pack,pair_same_variants_pack,pairMaxima_pack,pairMaxima_pack]
  exact equivalent_iff_maxima fresh _ _

/-- On a balanced linear flow this is its number of independent
transmitted variables. The measure is defined on all terms to reuse
the general rank theorem. -/
def leftHoles : Term Symbol → Nat
  | .pair s _ => holes s
  | _ => 0

theorem leftHoles_variant (s t : Term Symbol) (h : Variant s t) :
    leftHoles s = leftHoles t := by
  obtain ⟨⟨ρ,hρ⟩,⟨σ,hσ⟩⟩ := h
  cases s with
  | var x =>
    cases t <;> first | rfl | cases hρ
  | symbol a =>
    cases t <;> first | rfl | cases hρ
  | pair a b =>
    cases t with
    | var x => cases hσ
    | symbol c => cases hρ
    | pair c d =>
      exact holes_eq_of_instances σ ρ (Term.pair.inj hσ).1 (Term.pair.inj hρ).1

def pairRank (L : List (GroundProbe.Pair Symbol)) : Nat := rank leftHoles (L.map pack)

theorem pair_rank_minimal (fresh : FreshSupply Symbol)
    (L K : List (GroundProbe.Pair Symbol)) (h : PairEquivalent L K) :
    pairRank (pairMaxima L) ≤ pairRank K := by
  unfold pairRank
  rw [pairMaxima_pack]
  exact rank_minimal fresh leftHoles leftHoles_variant _ _ ((pair_equivalent_pack L K).mp h)

theorem pair_rank_invariant (fresh : FreshSupply Symbol)
    (L K : List (GroundProbe.Pair Symbol)) (h : PairEquivalent L K) :
    pairRank (pairMaxima L) = pairRank (pairMaxima K) := by
  unfold pairRank
  rw [pairMaxima_pack,pairMaxima_pack]
  exact rank_invariant fresh leftHoles leftHoles_variant _ _ ((pair_equivalent_pack L K).mp h)

theorem pair_maxima_mem (L : List (GroundProbe.Pair Symbol)) (p : GroundProbe.Pair Symbol)
    (h : p ∈ pairMaxima L) : p ∈ L := by
  classical
  exact (List.mem_filter.mp h).1

end GroundBasis
end TranscendentalSyntax
