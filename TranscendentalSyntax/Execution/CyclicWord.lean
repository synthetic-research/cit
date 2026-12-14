import TranscendentalSyntax.Interactions.Solvability
import TranscendentalSyntax.Interactions.Slots

/-!
# Indexed cyclic words

The canonical directed cycle of a word uses one instance per letter and
links its positive occurrence to the next negative occurrence. Here we
identify joint solvability with the existence of local substitutions
satisfying the cyclic equations. Source indices are not quotiented by
equality of their clauses.

This file concerns solvability of the canonical interaction only.
Classification of arbitrary accepted interactions and automorphism
weights are separate statements.
-/
namespace TranscendentalSyntax
namespace CyclicWord

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- The two-literal programme associated with indexed root rules. -/
def programme (p : Symbol) (P : ι → Term Symbol × Term Symbol) :
    ι → Clause Symbol :=
  fun i => [.literal ⟨.neg, p, (P i).1⟩, .literal ⟨.pos, p, (P i).2⟩]

/-- One instance per letter, with the positive occurrence linked to
the following negative occurrence (including the wraparound). -/
def interaction (w : List ι) : Interaction ι :=
  ⟨w, (List.range w.length).map fun j =>
    (⟨j, 1⟩, ⟨(j + 1) % w.length, 0⟩)⟩

/-- The local equations of the cyclic word, with a separate substitution
at each occurrence of a source index. -/
def LocalSolves (P : ι → Term Symbol × Term Symbol) (w : List ι)
    (σ : Nat → Nat → Term Symbol) : Prop :=
  ∀ j < w.length, ∀ i k : ι,
    w[j]? = some i → w[(j + 1) % w.length]? = some k →
      ((P i).2).subst (σ j) =
        ((P k).1).subst (σ ((j + 1) % w.length))

theorem input_argument (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    (w : List ι) (j : Nat) (i : ι) (h : w[j]? = some i) :
    (interaction w).argument (programme p P) ⟨j, 0⟩ =
      some (((P i).1).rename (slot j)) := by
  simp [Interaction.argument, Interaction.literal, Interaction.item,
    interaction, programme, h]

theorem output_argument (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    (w : List ι) (j : Nat) (i : ι) (h : w[j]? = some i) :
    (interaction w).argument (programme p P) ⟨j, 1⟩ =
      some (((P i).2).rename (slot j)) := by
  simp [Interaction.argument, Interaction.literal, Interaction.item,
    interaction, programme, h]

/-- A global solution gives local solutions by reading the slots. -/
theorem local_of_solvable (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    (w : List ι) (h : (interaction w).Solvable (programme p P)) :
    ∃ σ, LocalSolves P w σ := by
  obtain ⟨ρ, hρ⟩ := h
  refine ⟨fun j x => ρ (slot j x), ?_⟩
  intro j hj i k hi hk
  let e := (((P i).2).rename (slot j),
    ((P k).1).rename (slot ((j + 1) % w.length)))
  have he : e ∈ (interaction w).equations (programme p P) := by
    apply List.mem_filterMap.mpr
    refine ⟨(⟨j, 1⟩, ⟨(j + 1) % w.length, 0⟩), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    · change (match (interaction w).argument (programme p P) ⟨j, 1⟩,
          (interaction w).argument (programme p P) ⟨(j + 1) % w.length, 0⟩ with
        | some s, some t => some (s, t)
        | _, _ => none) = some e
      rw [output_argument p P w j i hi,
        input_argument p P w ((j + 1) % w.length) k hk]
  have hh := hρ e he
  simpa only [e, Term.subst_rename] using hh

/-- Local solutions combine into a single global substitution because
the slots of distinct occurrences are disjoint. -/
theorem solvable_of_local (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    (w : List ι) (σ : Nat → Nat → Term Symbol) (h : LocalSolves P w σ) :
    (interaction w).Solvable (programme p P) := by
  let ρ : Nat → Term Symbol := fun x =>
    match unslot x with
    | some (j, y) => σ j y
    | none => Term.var x
  refine ⟨ρ, ?_⟩
  intro e he
  obtain ⟨l, hl, harg⟩ := List.mem_filterMap.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
  have hj' : j < w.length := List.mem_range.mp hj
  have hk' : (j + 1) % w.length < w.length :=
    Nat.mod_lt _ (Nat.zero_lt_of_lt hj')
  let i := w[j]
  let k := w[(j + 1) % w.length]
  have hi : w[j]? = some i := by simp [i, hj']
  have hk : w[(j + 1) % w.length]? = some k := by simp [k, hk']
  change (match (interaction w).argument (programme p P) ⟨j, 1⟩,
      (interaction w).argument (programme p P) ⟨(j + 1) % w.length, 0⟩ with
    | some s, some t => some (s, t)
    | _, _ => none) = some e at harg
  rw [output_argument p P w j i hi,
    input_argument p P w ((j + 1) % w.length) k hk] at harg
  have heq := Option.some.inj harg
  rw [← heq]
  simp only [Term.subst_rename, ρ, unslot_slot]
  exact h j hj' i k hi hk

/-- Exact solvability bridge for the canonical indexed word. -/
theorem solvable_iff_local (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    (w : List ι) :
    (interaction w).Solvable (programme p P) ↔ ∃ σ, LocalSolves P w σ :=
  ⟨local_of_solvable p P w, fun ⟨σ, h⟩ => solvable_of_local p P w σ h⟩

end CyclicWord
end TranscendentalSyntax
