import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Slots

/-!
# Indexed cyclic words

The canonical directed cycle of a word uses one instance per letter and
links its positive occurrence to the next negative occurrence. Here we
identify joint solvability with the existence of local substitutions
satisfying the cyclic equations. Source indices are not quotiented by
equality of their clauses.

This file concerns solvability and acceptance of the canonical interaction.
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

/-- The canonical cycle has exactly one link leaving every instance. -/
theorem link_mem (w : List ι) {j : Nat} (hj : j < w.length) :
    (⟨j, 1⟩, ⟨(j + 1) % w.length, 0⟩) ∈ (interaction w).links :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

private theorem next_injective {n i j : Nat} (hi : i < n) (hj : j < n)
    (h : (i + 1) % n = (j + 1) % n) : i = j := by
  by_cases hi' : i + 1 < n
  · rw [Nat.mod_eq_of_lt hi'] at h
    by_cases hj' : j + 1 < n
    · rw [Nat.mod_eq_of_lt hj'] at h
      omega
    · rw [show j + 1 = n by omega, Nat.mod_self] at h
      omega
  · rw [show i + 1 = n by omega, Nat.mod_self] at h
    by_cases hj' : j + 1 < n
    · rw [Nat.mod_eq_of_lt hj'] at h
      omega
    · omega

/-- No literal occurrence appears twice among the endpoints. -/
theorem endpoints_nodup (w : List ι) : (interaction w).endpoints.Nodup := by
  change ((List.range w.length).flatMap
    (fun j => [⟨j, 1⟩, ⟨(j + 1) % w.length, 0⟩] : Nat → List Occurrence)).Nodup
  rw [List.Nodup, List.pairwise_flatMap]
  constructor
  · intro j _
    simp
  · refine List.nodup_range.imp_of_mem ?_
    intro i j hi hj hij a ha b hb hab
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hij (congrArg Occurrence.inst hab)
    · exact (by decide : (1 : Nat) ≠ 0) (congrArg Occurrence.pos hab)
    · exact (by decide : (0 : Nat) ≠ 1) (congrArg Occurrence.pos hab)
    · exact hij (next_injective hi' hj' (congrArg Occurrence.inst hab))

/-- Every instance is reached by following the consecutive links from zero. -/
theorem connected (w : List ι) : ∀ j < w.length, (interaction w).Reaches 0 j := by
  intro j
  induction j with
  | zero => intro _; exact .refl 0
  | succ j ih =>
    intro hj
    have hl := link_mem w (show j < w.length by omega)
    rw [Nat.mod_eq_of_lt hj] at hl
    exact .tail (ih (by omega)) ⟨_, hl, Or.inl ⟨rfl, rfl⟩⟩

/-- Both positions of each instance belong to the endpoint list. -/
theorem positions_linked (w : List ι) {j : Nat} (hj : j < w.length) :
    (⟨j, 0⟩ : Occurrence) ∈ (interaction w).endpoints ∧
      (⟨j, 1⟩ : Occurrence) ∈ (interaction w).endpoints := by
  constructor
  · by_cases hz : j = 0
    · subst j
      have hl := link_mem w (show w.length - 1 < w.length by omega)
      rw [show w.length - 1 + 1 = w.length by omega, Nat.mod_self] at hl
      exact Interaction.mem_endpoints.mpr ⟨_, hl, Or.inr rfl⟩
    · have hl := link_mem w (show j - 1 < w.length by omega)
      rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj] at hl
      exact Interaction.mem_endpoints.mpr ⟨_, hl, Or.inr rfl⟩
  · exact Interaction.mem_endpoints.mpr ⟨_, link_mem w hj, Or.inl rfl⟩

/-- A canonical word with a local solution has complementary links. -/
theorem admissible_of_local (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    (w : List ι) (A : Symbol → Prop) (hp : A p) (hw : w ≠ [])
    (σ : Nat → Nat → Term Symbol) (h : LocalSolves P w σ) :
    (interaction w).Admissible (programme p P) A where
  nonempty := hw
  complementary := by
    intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    have hj' : j < w.length := List.mem_range.mp hj
    have hk' : (j + 1) % w.length < w.length := Nat.mod_lt _ (by omega)
    let i := w[j]
    let k := w[(j + 1) % w.length]
    have hi : w[j]? = some i := by simp [i, hj']
    have hk : w[(j + 1) % w.length]? = some k := by simp [k, hk']
    refine ⟨⟨.pos, p, (P i).2⟩, ⟨.neg, p, (P k).1⟩, ?_, ?_, hp,
      (fun e => nomatch e), rfl, σ j, σ ((j + 1) % w.length), h j hj' i k hi hk⟩
    · simp [Interaction.literal, Interaction.item, interaction, programme, hi]
    · simp [Interaction.literal, Interaction.item, interaction, programme, hk]
  disjoint := endpoints_nodup w
  connected := connected w

/-- Every existing literal is linked in a canonical cycle, independently
of the selection or of its solvability. -/
theorem complete (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    (w : List ι) (A : Symbol → Prop) (c : Completion) :
    (interaction w).Complete (programme p P) A c := by
  intro o a ho _
  obtain ⟨i, hi, hitem⟩ := Interaction.item_eq_some.mp
    (Interaction.literal_eq_some.mp ho)
  have hj : o.inst < w.length := (List.getElem?_eq_some_iff.mp hi).1
  have hpos : o.pos < 2 := by
    have hh := (List.getElem?_eq_some_iff.mp hitem).1
    simpa [programme] using hh
  rcases o with ⟨j, k⟩
  change k < 2 at hpos
  have hlinks := positions_linked w hj
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact hlinks.1
  · exact hlinks.2

/-- A nonempty word is accepted for closure precisely when its local
cyclic equations have a solution, provided the port is selected. -/
theorem accepted_iff_local (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    (w : List ι) (A : Symbol → Prop) (hp : A p) :
    (interaction w).Accepted (programme p P) A .closed ↔
      w ≠ [] ∧ ∃ σ, LocalSolves P w σ := by
  constructor
  · intro h
    exact ⟨h.admissible.nonempty, local_of_solvable p P w h.solvable⟩
  · rintro ⟨hw, σ, h⟩
    exact ⟨admissible_of_local p P w A hp hw σ h,
      solvable_of_local p P w σ h, complete p P w A .closed⟩

end CyclicWord
end TranscendentalSyntax
