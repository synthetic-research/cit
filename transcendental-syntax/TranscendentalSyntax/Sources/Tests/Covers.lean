import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntax.Execution.Degree
import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntax.Sources.Tests.Orthogonality

/-!
# Covers and finitely many resolvents

An accepted interaction with a link that is not a bridge has accepted covers of every degree
(`Execution/Covers.lean`), so its programme has infinitely many classes. When the interaction also
leaves an occurrence unlinked, the resolvents of its covers grow with the degree, so the programme
has infinitely many resolvents, up to variants.

* **Counting occurrences.** An interaction has one occurrence for each item of each instance
  (`Interaction.length_occurrences`). In an admissible interaction the unlinked occurrences and the
  two ends of each link are all the occurrences (`Interaction.Admissible.length_unlinked_add`).
* **The unlinked occurrences of a cover.** When the cover of degree `n` of an admissible interaction
  is admissible, it leaves `n` times as many occurrences unlinked
  (`Interaction.length_unlinked_cover`): it has `n` copies of each instance and of each link.
* **Infinitely many resolvents** (`Execution.not_finiteResolvents_of_not_isBridge`): if an accepted
  interaction has a link that is not a bridge and an unlinked occurrence, then for every finite
  list of clauses, some cover has a resolvent longer than every clause of the list, while a variant
  keeps the length.

Sources. This is the argument of the paper's Section `sec:audit` (*Two witnesses in words*) for the
clause `J = [+f, −f, −e]`: "the classes of `J` are the `f`-cycles of `k ≥ 1` copies of `J`, whose
`k` rays `−e` stay free, since `J` has no `+e`; their entries `[−e, …, −e]` are pairwise distinct,
so `Ex(J ⊎ Ex(K)) = Ex(J)` is infinite". The old library proves it for a cycle of links through
an unlinked occurrence, as `not_orthogonalFin_of_onCycle` (`CyclicCovers.lean`).
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u} {Symbol : Type v} {P : ι → Clause Symbol} {A : Symbol → Prop}
  {δ : Interaction ι}

/-- **One occurrence for each item of each instance.** -/
theorem length_occurrences (P : ι → Clause Symbol) (δ : Interaction ι) :
    (δ.occurrences P).length = (δ.instances.map fun i => (P i).length).sum := by
  have h := countP_occurrences (P := P) (δ := δ) (fun _ => true)
  rw [List.countP_eq_length.2 fun o ho => ?_] at h
  · rw [h]
    simp only [List.countP_true]
  · obtain ⟨x, hx⟩ := mem_occurrences_iff.1 ho
    rw [hx]
    rfl

private theorem length_filter_add {α : Type _} (p : α → Bool) :
    ∀ l : List α, (l.filter fun a => !p a).length + (l.filter p).length = l.length
  | [] => rfl
  | a :: l => by
    have := length_filter_add p l
    cases h : p a <;> simp [h] <;> omega

/-- **The unlinked occurrences and the ends of the links are all the occurrences** of an
admissible interaction. -/
theorem Admissible.length_unlinked_add (h : δ.Admissible P A) :
    (δ.unlinked P).length + 2 * δ.links.length =
      (δ.instances.map fun i => (P i).length).sum := by
  have hperm : ((δ.occurrences P).filter fun o => δ.endpoints.contains o).Perm δ.endpoints := by
    refine (List.perm_ext_iff_of_nodup
      (List.Nodup.sublist List.filter_sublist occurrences_nodup) h.disjoint).2 fun o => ?_
    rw [List.mem_filter, List.contains_iff_mem]
    refine ⟨fun h' => h'.2, fun ho => ⟨?_, ho⟩⟩
    obtain ⟨a, ha⟩ := h.exists_literal ho
    exact mem_occurrences_of_item_eq_some (literal_eq_some.1 ha)
  rw [← length_endpoints, ← hperm.length_eq, ← length_occurrences]
  exact length_filter_add _ _

private theorem sum_flatMap_range_const (f : ι → Nat) (L : List ι) (n : Nat) :
    (((List.range n).flatMap fun _ => L).map f).sum = n * (L.map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      List.flatMap_singleton, Nat.succ_mul]

private theorem sum_map_const {α : Type _} (k : Nat) :
    ∀ L : List α, (L.map fun _ => k).sum = L.length * k
  | [] => by simp
  | _ :: L => by
    rw [List.map_cons, List.sum_cons, sum_map_const k L, List.length_cons, Nat.succ_mul]
    omega

/-- The cover of degree `n` has `n` copies of each link. -/
theorem length_links_cover (δ : Interaction ι) (l₀ : Link) (n : Nat) :
    (δ.cover l₀ n).links.length = n * δ.links.length := by
  show ((List.range n).flatMap fun c =>
    δ.links.map (coverLink δ.instances.length n l₀ c)).length = _
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [sum_map_const, List.length_range]

/-- **A cover leaves `n` times as many occurrences unlinked**: the cover of degree `n` of an
admissible interaction, when admissible, has `n` unlinked occurrences for each unlinked occurrence
of the interaction. -/
theorem length_unlinked_cover (hδ : δ.Admissible P A) {l₀ : Link} {n : Nat}
    (hc : (δ.cover l₀ n).Admissible P A) :
    ((δ.cover l₀ n).unlinked P).length = n * (δ.unlinked P).length := by
  have h₁ := hc.length_unlinked_add
  have h₂ := hδ.length_unlinked_add
  rw [length_links_cover,
    show (δ.cover l₀ n).instances = (List.range n).flatMap fun _ => δ.instances from rfl,
    sum_flatMap_range_const, ← h₂, Nat.mul_add, Nat.mul_left_comm] at h₁
  omega

end Interaction

namespace Execution

variable {ι : Type u} {Symbol : Type v} [DecidableEq Symbol] {P : ι → Clause Symbol}
  {A : Symbol → Prop}

private theorem le_sum_of_mem {M : List Nat} {x : Nat} (h : x ∈ M) : x ≤ M.sum := by
  induction M with
  | nil => cases h
  | cons y M ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with h | h
    · omega
    · have := ih h
      omega

/-- **Infinitely many resolvents.** If an accepted interaction has a link that is not a bridge and
an unlinked occurrence, no finite list of clauses holds a variant of the resolvent of each accepted
interaction: the cover of degree `n` has a resolvent of length at least `n`. -/
theorem not_finiteResolvents_of_not_isBridge {c : Completion} {δ : Interaction ι}
    (h : δ.Accepted P A c) {l₀ : Link} (hl₀ : l₀ ∈ δ.links) (hb : ¬ δ.IsBridge l₀)
    (hu : δ.unlinked P ≠ []) : ¬ FiniteResolvents P A c := by
  rintro ⟨L, hL⟩
  have hcov := h.cover (n := (L.map List.length).sum + 1) hl₀ hb (Nat.succ_pos _)
  obtain ⟨r, hr, hv⟩ := hL _ hcov
  have hlen := hv.length_eq
  rw [Interaction.resolvent, Interaction.length_resolventWith,
    Interaction.length_unlinked_cover h.admissible hcov.admissible] at hlen
  have hle := le_sum_of_mem (List.mem_map_of_mem (f := List.length) hr)
  have hpos := List.length_pos_iff.2 hu
  have := Nat.le_mul_of_pos_right ((L.map List.length).sum + 1) hpos
  omega

end Execution

end TranscendentalSyntax
