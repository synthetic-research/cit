import TranscendentalSyntax.Execution.GroundProbeAbstraction

/-!
# Empty scalar observations

With no selected symbols every accepted interaction has no links.
An empty observed residual therefore requires an empty source
clause. A single empty source instance is sufficient.
-/
namespace TranscendentalSyntax
namespace GroundProbe

open GroundSemantics FiniteUnification
universe u u' v
variable {ι : Type u} {ι' : Type u'} {Symbol : Type v}
variable {a b : Symbol} {P : ι → Option (Pair Symbol)}

theorem scalar_execution_iff [DecidableEq Symbol] :
    ClassGroundSupport (family a b P) (fun _ => False) [] ↔ ScalarSupport P := by
  rw [← symbolic_class_iff]
  constructor
  · rintro ⟨δ,ha,_,ρ,hρ⟩
    have hlinks : δ.links = [] := by
      cases he : δ.links with
      | nil => rfl
      | cons l ls =>
        have hl : l ∈ δ.links := by rw [he]; simp
        obtain ⟨_,_,_,_,hf,_⟩ := ha.admissible.complementary l hl
        exact False.elim hf
    have hlen := hρ.length_eq
    change ((δ.resolvent (family a b P)).map (Item.subst ρ)).length = 0 at hlen
    rw [List.length_map] at hlen
    unfold Interaction.resolvent at hlen
    rw [Interaction.length_resolventWith] at hlen
    have hocc : δ.occurrences (family a b P) = [] := by
      have hu := List.length_eq_zero_iff.mp hlen
      have he : δ.unlinked (family a b P) = δ.occurrences (family a b P) := by
        simp [Interaction.unlinked,Interaction.endpoints,hlinks]
      exact he.symm.trans hu
    cases hi : δ.instances with
    | nil => exact False.elim (ha.admissible.nonempty hi)
    | cons i is =>
      refine ⟨i,?_⟩
      cases hp : P i with
      | none => rfl
      | some uv =>
        obtain ⟨u,v⟩ := uv
        have he : δ.item (family a b P) ⟨0,0⟩ = some (.literal ⟨.neg,a,u⟩) :=
          Interaction.item_eq_some.mpr ⟨i,by rw [hi]; rfl,by simp [family,hp,flowClause]⟩
        have hmem := Interaction.mem_occurrences_of_item_eq_some he
        rw [hocc] at hmem
        cases hmem
  · rintro ⟨i,hi⟩
    let δ : Interaction ι := ⟨[i],[]⟩
    have ha : δ.Accepted (family a b P) (fun _ => False) .closed := by
      refine ⟨⟨by simp [δ],?_,by simp [δ,Interaction.endpoints],?_⟩,⟨Term.var,?_⟩,?_⟩
      · intro l hl
        cases hl
      · intro n hn
        change n < 1 at hn
        have he : n = 0 := by omega
        rw [he]
        exact .refl 0
      · intro q hq
        cases hq
      · intro o l hl hf
        exact False.elim hf
    refine ⟨δ,ha,fun _ => rfl,Term.var,?_⟩
    have he : δ.unlinked (family a b P) = [] := by
      simp [δ,Interaction.unlinked,Interaction.occurrences,Interaction.endpoints,family,hi,List.range_succ]
    simp [Interaction.resolvent,Interaction.resolventWith,he,Clause.subst]

/-- A source scalar is observable by actual closed execution with
empty selection; pair observations are actual closed executions with
a single additional ground probe. -/
theorem execution_probe_full_abstraction [DecidableEq Symbol] (c : Symbol) (hne : a ≠ b)
    (Q : ι' → Option (Pair Symbol)) :
    GroundEquivalent (family a b P) (family a b Q) ↔
      (ClassGroundSupport (family a b P) (fun _ => False) [] ↔
        ClassGroundSupport (family a b Q) (fun _ => False) []) ∧
      (∀ s t : Term Symbol, GroundTerm s → GroundTerm t →
        (ClassGroundSupport (tested a b P s t (.symbol c)) (selected a b) [.term (.symbol c)] ↔
         ClassGroundSupport (tested a b Q s t (.symbol c)) (selected a b) [.term (.symbol c)])) := by
  rw [scalar_execution_iff,scalar_execution_iff]
  exact probe_full_abstraction c hne Q

end GroundProbe
end TranscendentalSyntax
