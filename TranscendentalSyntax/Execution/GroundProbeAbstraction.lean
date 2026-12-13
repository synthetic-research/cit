import TranscendentalSyntax.Execution.GroundProbeMarker
import TranscendentalSyntax.Execution.GroundCongruence

/-!
# Full abstraction on the two-literal-plus-scalar fragment

The pair probes recover the ground relations; empty source clauses
are observed separately. This is a support-level result.
-/
namespace TranscendentalSyntax
namespace GroundProbe

open GroundSemantics
universe u u' v
variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}
variable {a b : Symbol} {P : ι → Option (Pair Symbol)}

theorem scalar_source_iff :
    SourceGroundSupport (family a b P) [] ↔ ScalarSupport P := by
  constructor
  · rintro ⟨i,_,ρ,hρ⟩
    refine ⟨i,?_⟩
    cases hp : P i with
    | none => rfl
    | some uv =>
      obtain ⟨u,v⟩ := uv
      have he := hρ.length_eq
      simp [family,hp,flowClause,Clause.subst] at he
  · rintro ⟨i,hi⟩
    refine ⟨i,fun _ => rfl,Term.var,?_⟩
    simp [family,hi,Clause.subst]

theorem pair_source_iff (c : Symbol) (s t : Term Symbol) :
    SourceGroundSupport (family a b P) (flowClause a b s t) ↔ PairSupport P s t := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨ρ,hρ,hperm⟩ := (ground_instance_iff c _ _).mp hi
    cases hp : P i with
    | none => simp [family,hp,Clause.subst,flowClause] at hperm
    | some uv =>
      obtain ⟨u,v⟩ := uv
      change ((family a b P i).subst ρ).Perm (flowClause a b s t) at hperm
      simp only [family,hp,flowClause,Clause.subst,List.map_cons,List.map_nil,Item.subst] at hperm
      have h₁ : Item.literal ((⟨.neg,a,u⟩ : Literal Symbol).subst ρ) ∈ flowClause a b s t :=
        hperm.mem_iff.mp (by simp)
      have h₂ : Item.literal ((⟨.pos,b,v⟩ : Literal Symbol).subst ρ) ∈ flowClause a b s t :=
        hperm.mem_iff.mp (by simp)
      simp only [flowClause,List.mem_cons,List.not_mem_nil,or_false,Item.literal.injEq] at h₁ h₂
      have hu : u.subst ρ = s := by
        rcases h₁ with he | he
        · exact congrArg Literal.arg he
        · have h := congrArg Literal.sign he
          cases h
      have hv : v.subst ρ = t := by
        rcases h₂ with he | he
        · have h := congrArg Literal.sign he
          cases h
        · exact congrArg Literal.arg he
      exact ⟨by rw [← hu]; exact ground_term_subst ρ hρ u,
        by rw [← hv]; exact ground_term_subst ρ hρ v,i,u,v,hp,ρ,hu,hv⟩
  · rintro ⟨hs,ht,i,u,v,hp,ρ,hu,hv⟩
    refine ⟨i,?_,ρ,?_⟩
    · intro θ
      change [Item.literal ⟨.neg,a,s.subst θ⟩,Item.literal ⟨.pos,b,t.subst θ⟩] = _
      rw [hs θ,ht θ]
      rfl
    · simp [family,hp,flowClause,Clause.subst,Item.subst,Literal.subst,hu,hv]

theorem ground_equivalent_iff (c : Symbol) (Q : ι' → Option (Pair Symbol)) :
    GroundEquivalent (family a b P) (family a b Q) ↔
      (ScalarSupport P ↔ ScalarSupport Q) ∧ (∀ s t, PairSupport P s t ↔ PairSupport Q s t) := by
  constructor
  · intro h
    exact ⟨(scalar_source_iff (a := a) (b := b) (P := P)).symm.trans
      ((h []).trans scalar_source_iff),fun s t =>
      (pair_source_iff (a := a) (b := b) (P := P) c s t).symm.trans
        ((h (flowClause a b s t)).trans (pair_source_iff c s t))⟩
  · rintro ⟨hscalar,hpair⟩ D
    have transfer : ∀ {κ κ' : Type _} (F : κ → Option (Pair Symbol))
        (G : κ' → Option (Pair Symbol)),
        (ScalarSupport F → ScalarSupport G) →
        (∀ s t, PairSupport F s t → PairSupport G s t) →
        SourceGroundSupport (family a b F) D → SourceGroundSupport (family a b G) D := by
      intro κ κ' F G hsc hpa hD
      obtain ⟨i,hi⟩ := hD
      obtain ⟨ρ,hρ,hperm⟩ := (ground_instance_iff c _ _).mp hi
      have hbase : SourceGroundSupport (family a b F) ((family a b F i).subst ρ) :=
        ⟨i,(ground_instance_iff c _ _).mpr ⟨ρ,hρ,List.Perm.refl _⟩⟩
      have hG : SourceGroundSupport (family a b G) ((family a b F i).subst ρ) := by
        cases hf : F i with
        | none =>
          change SourceGroundSupport (family a b G) ((family a b F i).subst ρ)
          rw [show (family a b F i).subst ρ = [] from by simp [family,hf,Clause.subst]]
          exact scalar_source_iff.mpr (hsc ⟨i,hf⟩)
        | some uv =>
          obtain ⟨u,v⟩ := uv
          rw [show (family a b F i).subst ρ = flowClause a b (u.subst ρ) (v.subst ρ) from by
            simp [family,hf,flowClause,Clause.subst,Item.subst,Literal.subst]] at hbase ⊢
          exact (pair_source_iff c _ _).mpr (hpa _ _ ((pair_source_iff c _ _).mp hbase))
      obtain ⟨j,hj⟩ := hG
      obtain ⟨σ,hσ,hp⟩ := (ground_instance_iff c _ _).mp hj
      exact ⟨j,(ground_instance_iff c _ _).mpr ⟨σ,hσ,hp.trans hperm⟩⟩
    exact ⟨transfer P Q hscalar.mp (fun s t => (hpair s t).mp),
      transfer Q P hscalar.mpr (fun s t => (hpair s t).mpr)⟩

/-- The observation family is precisely ground support: one scalar
observation and every singleton-marker pair test. -/
theorem probe_full_abstraction [DecidableEq Symbol] (c : Symbol) (hne : a ≠ b)
    (Q : ι' → Option (Pair Symbol)) :
    GroundEquivalent (family a b P) (family a b Q) ↔
      (ScalarSupport P ↔ ScalarSupport Q) ∧
      (∀ s t : Term Symbol, GroundTerm s → GroundTerm t →
        (ClassGroundSupport (tested a b P s t (.symbol c)) (selected a b) [.term (.symbol c)] ↔
         ClassGroundSupport (tested a b Q s t (.symbol c)) (selected a b) [.term (.symbol c)])) := by
  rw [ground_equivalent_iff c Q]
  constructor
  · rintro ⟨hsc,hpair⟩
    refine ⟨hsc,fun s t hs ht => ?_⟩
    exact (marker_iff hne hs ht (fun _ => rfl)).trans
      ((hpair s t).trans (marker_iff hne hs ht (fun _ => rfl)).symm)
  · rintro ⟨hsc,hobs⟩
    refine ⟨hsc,fun s t => ⟨?_,?_⟩⟩
    · intro h
      exact (marker_iff hne h.1 h.2.1 (fun _ => rfl)).mp
        ((hobs s t h.1 h.2.1).mp ((marker_iff hne h.1 h.2.1 (fun _ => rfl)).mpr h))
    · intro h
      exact (marker_iff hne h.1 h.2.1 (fun _ => rfl)).mp
        ((hobs s t h.1 h.2.1).mpr ((marker_iff hne h.1 h.2.1 (fun _ => rfl)).mpr h))

end GroundProbe
end TranscendentalSyntax
