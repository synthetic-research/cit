import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Examples.Cycles
import TranscendentalSyntax.Examples.Loop
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Slots

/-!
# Indexed cyclic words

The canonical directed cycle of a word uses one instance per letter and
links its positive occurrence to the next negative occurrence. Here we
identify joint solvability with the existence of local substitutions
satisfying the cyclic equations. Source indices are not quotiented by
equality of their clauses.

This file concerns solvability, acceptance and classification of closed
interactions, and their isomorphisms on valid instances. Automorphism
cardinalities and weights are a separate statement.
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
  simp only [Interaction.endpoints, interaction, List.flatMap_map]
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

/-! ## Classification of all accepted closed interactions -/

/-- The literal positions of a root-rule clause determine its signs. -/
private theorem literal_shape (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    {δ : Interaction ι} {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal (programme p P) o = some a) :
    (o.pos = 0 ∧ a.sign = .neg) ∨ (o.pos = 1 ∧ a.sign = .pos) := by
  obtain ⟨i, _, hk⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp h)
  rcases o with ⟨n, k⟩
  rcases k with _ | _ | k
  · simp [programme] at hk
    exact Or.inl ⟨rfl, by rw [← hk]⟩
  · simp [programme] at hk
    exact Or.inr ⟨rfl, by rw [← hk]⟩
  · simp [programme] at hk

private theorem link_shape (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    {δ : Interaction ι} {A : Symbol → Prop}
    (h : δ.Admissible (programme p P) A) {l : Link} (hl : l ∈ δ.links) :
    (l.1.pos = 0 ∧ l.2.pos = 1) ∨ (l.1.pos = 1 ∧ l.2.pos = 0) := by
  obtain ⟨a, b, ha, hb, _, hc⟩ := h.complementary l hl
  rcases literal_shape p P ha with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩ <;>
    rcases literal_shape p P hb with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
  · exact False.elim (hc.1 (ha₂.trans hb₂.symm))
  · exact Or.inl ⟨ha₁, hb₁⟩
  · exact Or.inr ⟨ha₁, hb₁⟩
  · exact False.elim (hc.1 (ha₂.trans hb₂.symm))

private theorem covered_positions (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    {δ : Interaction ι} {A : Symbol → Prop} (hp : A p)
    (h : δ.Accepted (programme p P) A .closed) {j : Nat} (hj : j < δ.instances.length) :
    (⟨j, 0⟩ : Occurrence) ∈ δ.endpoints ∧ (⟨j, 1⟩ : Occurrence) ∈ δ.endpoints := by
  let i := δ.instances[j]
  have hi : δ.instances[j]? = some i := List.getElem?_eq_getElem hj
  have h₀ : δ.literal (programme p P) ⟨j, 0⟩ = some ⟨.neg, p, (P i).1⟩ := by
    simp [Interaction.literal, Interaction.item, programme, hi]
  have h₁ : δ.literal (programme p P) ⟨j, 1⟩ = some ⟨.pos, p, (P i).2⟩ := by
    simp [Interaction.literal, Interaction.item, programme, hi]
  exact ⟨h.complete _ _ h₀ hp, h.complete _ _ h₁ hp⟩

/-- Swap positions 0 and 1, leaving all other positions unchanged.
This is only a proof adapter for the existing unlabelled cycle lemma. -/
private def flipPos : Nat → Nat
  | 0 => 1
  | 1 => 0
  | k + 2 => k + 2

private def flipOccurrence (o : Occurrence) : Occurrence := ⟨o.inst, flipPos o.pos⟩

@[simp] private theorem flipOccurrence_flip (o : Occurrence) :
    flipOccurrence (flipOccurrence o) = o := by
  rcases o with ⟨j, k⟩
  rcases k with _ | _ | k <;> rfl

@[simp] private theorem flipOccurrence_inst (o : Occurrence) :
    (flipOccurrence o).inst = o.inst := rfl

private theorem flip_relabel (o : Occurrence) (f : Nat → Nat) :
    flipOccurrence (o.relabel f) = (flipOccurrence o).relabel f := rfl

private def flipLink (l : Link) : Link := (flipOccurrence l.1, flipOccurrence l.2)

/-- Forget labels and swap the two positions to use the existing
position-0-to-position-1 cycle classification. -/
private def shape (δ : Interaction ι) : Interaction Unit :=
  ⟨List.replicate δ.instances.length (), δ.links.map flipLink⟩

@[simp] private theorem shape_length (δ : Interaction ι) :
    (shape δ).instances.length = δ.instances.length := List.length_replicate

private theorem shape_endpoints (δ : Interaction ι) :
    (shape δ).endpoints = δ.endpoints.map flipOccurrence := by
  simp only [shape, Interaction.endpoints, List.flatMap_map, List.map_flatMap]
  congr 1

private theorem shape_linked (δ : Interaction ι) (o o' : Occurrence) :
    (shape δ).Linked (flipOccurrence o) (flipOccurrence o') ↔ δ.Linked o o' := by
  have hf : ∀ a b : Occurrence,
      (flipOccurrence a, flipOccurrence b) ∈ (shape δ).links ↔ (a, b) ∈ δ.links := by
    intro a b
    change (flipOccurrence a, flipOccurrence b) ∈ δ.links.map flipLink ↔ _
    constructor
    · intro h
      obtain ⟨l, hl, he⟩ := List.mem_map.mp h
      have h₁ : l.1 = a := by
        have := congrArg (fun q : Link => flipOccurrence q.1) he
        simpa [flipLink] using this
      have h₂ : l.2 = b := by
        have := congrArg (fun q : Link => flipOccurrence q.2) he
        simpa [flipLink] using this
      have h' : l = (a, b) := Prod.ext h₁ h₂
      rwa [h'] at hl
    · intro h
      exact List.mem_map.mpr ⟨(a, b), h, rfl⟩
  unfold Interaction.Linked
  rw [hf o o', hf o' o]

private theorem shape_classification (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    {δ : Interaction ι} {A : Symbol → Prop} (hp : A p)
    (h : δ.Accepted (programme p P) A .closed) :
    Interaction.Isomorphic (Examples.Cycles.cycleAt () δ.instances.length) (shape δ) := by
  rw [← shape_length δ]
  apply Examples.Cycles.isomorphic_cycleAt
  · intro j hj
    have hj' : j < δ.instances.length := by simpa using hj
    simp [shape, hj']
  · intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    rcases link_shape p P h.admissible hl₀ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · right
      simp [flipLink, flipOccurrence, flipPos, h₁, h₂]
    · left
      simp [flipLink, flipOccurrence, flipPos, h₁, h₂]
  · intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    have h₁ := h.admissible.inst_lt_of_mem_endpoints
      (Interaction.mem_endpoints.mpr ⟨l₀, hl₀, Or.inl rfl⟩)
    have h₂ := h.admissible.inst_lt_of_mem_endpoints
      (Interaction.mem_endpoints.mpr ⟨l₀, hl₀, Or.inr rfl⟩)
    simpa [flipLink] using And.intro h₁ h₂
  · intro j hj
    have hc := covered_positions p P hp h (by simpa using hj)
    rw [shape_endpoints]
    exact ⟨List.mem_map.mpr ⟨⟨j, 1⟩, hc.2, rfl⟩,
      List.mem_map.mpr ⟨⟨j, 0⟩, hc.1, rfl⟩⟩
  · rw [shape_endpoints, List.Nodup, List.pairwise_map]
    exact h.admissible.disjoint.imp fun hne he =>
      hne (by simpa using congrArg flipOccurrence he)
  · intro j hj
    have hr := h.admissible.connected j (by simpa using hj)
    clear hj
    induction hr with
    | refl => exact .refl _
    | tail _ ha ih =>
      obtain ⟨l, hl, he⟩ := ha
      exact .tail ih ⟨flipLink l, List.mem_map.mpr ⟨l, hl, rfl⟩, he⟩
  · intro he
    apply h.admissible.nonempty
    apply List.length_eq_zero_iff.mp
    have hh := congrArg List.length he
    simpa using hh

/-- Every accepted closed two-literal interaction has a canonical
indexed cyclic-word representative with the same number of instances.
The word records the original indices, not the clauses' contents. -/
theorem classified (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    {δ : Interaction ι} {A : Symbol → Prop} (hp : A p)
    (h : δ.Accepted (programme p P) A .closed) :
    ∃ w : List ι, w.length = δ.instances.length ∧
      Interaction.Isomorphic (interaction w) δ := by
  obtain ⟨e⟩ := shape_classification p P hp h
  have hn : 0 < δ.instances.length := List.length_pos_iff.mpr h.admissible.nonempty
  let i₀ := δ.instances[0]
  let w := (List.range δ.instances.length).map fun j => (δ.instances[e.toFun j]?).getD i₀
  have hw : w.length = δ.instances.length := by simp [w]
  have hf : ∀ j < δ.instances.length, e.toFun j < δ.instances.length := by
    intro j hj
    simpa using e.toFun_lt j (by simpa using hj)
  have hb : ∀ j < δ.instances.length, e.invFun j < δ.instances.length := by
    intro j hj
    simpa using e.invFun_lt j (by simpa using hj)
  have hlabel : ∀ j < δ.instances.length, w[j]? = δ.instances[e.toFun j]? := by
    intro j hj
    have he := hf j hj
    rw [show w = (List.range δ.instances.length).map
        (fun j => (δ.instances[e.toFun j]?).getD i₀) from rfl,
      List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem he]
    simp only [Option.map_some, List.getElem?_eq_getElem he, Option.getD_some]
  refine ⟨w, hw, ⟨{
    toFun := e.toFun
    invFun := e.invFun
    toFun_lt := fun j hj => hf j (by simpa [interaction, hw] using hj)
    invFun_lt := fun j hj => by simpa [interaction, hw] using hb j hj
    left_inv := fun j hj => e.left_inv j (by simpa [interaction, hw] using hj)
    right_inv := fun j hj => e.right_inv j (by simpa using hj)
    label := fun j hj => (hlabel j (by simpa [interaction, hw] using hj)).symm
    links_fwd := ?_
    links_bwd := ?_ }⟩⟩
  · intro l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    have hj' : j < δ.instances.length := by simpa [hw] using List.mem_range.mp hj
    have hlink : (⟨j, 0⟩, ⟨(j + 1) % δ.instances.length, 1⟩) ∈
        (Examples.Cycles.cycleAt () δ.instances.length).links :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj', rfl⟩
    have hh := e.links_fwd _ hlink
    apply (shape_linked δ _ _).mp
    simpa [hw, Occurrence.relabel, flipOccurrence, flipPos] using hh
  · intro l hl
    have hh := e.links_bwd (flipLink l) (List.mem_map.mpr ⟨l, hl, rfl⟩)
    rcases hh with hh | hh
    · obtain ⟨j, hj, he⟩ := List.mem_map.mp hh
      apply Or.inl
      refine List.mem_map.mpr ⟨j, by simpa [hw] using hj, ?_⟩
      have he' := congrArg flipLink he
      simp only [flipLink, flip_relabel, flipOccurrence_flip] at he'
      simpa [hw, flipOccurrence, flipPos] using he'
    · obtain ⟨j, hj, he⟩ := List.mem_map.mp hh
      apply Or.inr
      refine List.mem_map.mpr ⟨j, by simpa [hw] using hj, ?_⟩
      have he' := congrArg flipLink he
      simp only [flipLink, flip_relabel, flipOccurrence_flip] at he'
      simpa [hw, flipOccurrence, flipPos] using he'

/-- The representative can be chosen to have solvable local equations. -/
theorem classified_local (p : Symbol) (P : ι → Term Symbol × Term Symbol)
    {δ : Interaction ι} {A : Symbol → Prop} (hp : A p)
    (h : δ.Accepted (programme p P) A .closed) :
    ∃ w : List ι, w.length = δ.instances.length ∧ w ≠ [] ∧
      (∃ σ, LocalSolves P w σ) ∧ Interaction.Isomorphic (interaction w) δ := by
  obtain ⟨w, hw, ⟨e⟩⟩ := classified p P hp h
  have hne : w ≠ [] := by
    intro he
    apply h.admissible.nonempty
    apply List.length_eq_zero_iff.mp
    rw [← hw, he]
    rfl
  exact ⟨w, hw, hne, local_of_solvable p P w (e.symm.solvable _ h.solvable), ⟨e⟩⟩

/-! ## Label-preserving rotations -/

/-- A shift preserves the original indexed labels, not just clause contents. -/
def Preserves (w z : List ι) (k : Nat) : Prop :=
  ∀ j < w.length, z[(j + k) % w.length]? = w[j]?

@[simp] theorem instance_length (w : List ι) :
    (interaction w).instances.length = w.length := rfl

/-- Forgetting labels in a canonical word gives the existing cycle,
with its positions swapped by the private shape adapter. -/
private theorem shape_interaction (w : List ι) :
    shape (interaction w) = Examples.Loop.cycle w.length := by
  simp [shape, interaction, Examples.Loop.cycle, List.map_map,
    Function.comp_def, flipLink, flipOccurrence, flipPos]

/-- Restrict an indexed isomorphism to the unlabelled cycle shape,
without changing either instance map. -/
private def forgetIso {w z : List ι} (h : w.length = z.length)
    (e : Interaction.Iso (interaction w) (interaction z)) :
    Interaction.Iso (Examples.Loop.cycle w.length) (Examples.Loop.cycle w.length) where
  toFun := e.toFun
  invFun := e.invFun
  toFun_lt j hj := by
    rw [Examples.Loop.cycle_length] at hj ⊢
    exact h.symm ▸ e.toFun_lt j hj
  invFun_lt j hj := by
    rw [Examples.Loop.cycle_length] at hj ⊢
    exact e.invFun_lt j (h ▸ hj)
  left_inv j hj := e.left_inv j (by simpa using hj)
  right_inv j hj := e.right_inv j (by simpa [← h] using hj)
  label j hj := by
    have hj' : j < w.length := by simpa using hj
    have he : e.toFun j < w.length := h.symm ▸ e.toFun_lt j hj'
    simp [Examples.Loop.cycle, hj', he]
  links_fwd l hl := by
    rw [← shape_interaction w] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    have hh := (shape_linked (interaction z)
      (l₀.1.relabel e.toFun) (l₀.2.relabel e.toFun)).mpr (e.links_fwd l₀ hl₀)
    rw [shape_interaction z, ← h] at hh
    simpa only [flipLink, flip_relabel] using hh
  links_bwd l hl := by
    rw [h, ← shape_interaction z] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    have hh := (shape_linked (interaction w)
      (l₀.1.relabel e.invFun) (l₀.2.relabel e.invFun)).mpr (e.links_bwd l₀ hl₀)
    rw [shape_interaction w] at hh
    simpa only [flipLink, flip_relabel] using hh

/-- Every indexed isomorphism acts on valid instances as a cyclic shift. -/
theorem iso_rotation {w z : List ι} (h : w.length = z.length)
    (e : Interaction.Iso (interaction w) (interaction z)) :
    ∀ j < w.length, e.toFun j = (j + e.toFun 0) % w.length := by
  intro j hj
  exact Examples.Loop.eq_rotation (forgetIso h e) j hj

/-- A label-preserving shift lifts the existing unlabelled rotation. -/
def liftRotation {w z : List ι} (h : w.length = z.length) (k : Nat)
    (hk : Preserves w z k) : Interaction.Iso (interaction w) (interaction z) := by
  let e := Examples.Loop.rotation w.length k
  refine {
    toFun := e.toFun
    invFun := e.invFun
    toFun_lt := fun j hj => by simpa [← h] using e.toFun_lt j (by simpa using hj)
    invFun_lt := fun j hj => by simpa using e.invFun_lt j (by simpa [h] using hj)
    left_inv := fun j hj => e.left_inv j (by simpa using hj)
    right_inv := fun j hj => e.right_inv j (by simpa [h] using hj)
    label := fun j hj => hk j hj
    links_fwd := ?_
    links_bwd := ?_ }
  · intro l hl
    have hs : flipLink l ∈ (Examples.Loop.cycle w.length).links := by
      rw [← shape_interaction w]
      exact List.mem_map.mpr ⟨l, hl, rfl⟩
    have hh := e.links_fwd _ hs
    have hs' : shape (interaction z) = Examples.Loop.cycle w.length := by
      rw [shape_interaction, ← h]
    apply (shape_linked (interaction z) _ _).mp
    rw [hs']
    simpa only [flipLink, flip_relabel] using hh
  · intro l hl
    have hs : flipLink l ∈ (Examples.Loop.cycle w.length).links := by
      rw [h, ← shape_interaction z]
      exact List.mem_map.mpr ⟨l, hl, rfl⟩
    have hh := e.links_bwd _ hs
    apply (shape_linked (interaction w) _ _).mp
    rw [shape_interaction]
    simpa only [flipLink, flip_relabel] using hh

@[simp] theorem liftRotation_toFun {w z : List ι} (h : w.length = z.length)
    (k : Nat) (hk : Preserves w z k) (j : Nat) :
    (liftRotation h k hk).toFun j = (j + k) % w.length := rfl

/-- Nonempty canonical words represent the same interaction class
exactly when their indexed labels differ by a cyclic shift. -/
theorem isomorphic_iff_rotation (w z : List ι) (hn : 0 < w.length) :
    Interaction.Isomorphic (interaction w) (interaction z) ↔
      w.length = z.length ∧ ∃ k < w.length, Preserves w z k := by
  constructor
  · rintro ⟨e⟩
    have h : w.length = z.length := e.instances_length_eq
    have hk : e.toFun 0 < w.length := h.symm ▸ e.toFun_lt 0 hn
    refine ⟨h, e.toFun 0, hk, ?_⟩
    intro j hj
    have he := e.label j hj
    rw [iso_rotation h e j hj] at he
    exact he
  · rintro ⟨h, k, _, hk⟩
    exact ⟨liftRotation h k hk⟩

/-- For a nonempty word the shift of an automorphism is unique on
valid instances. No equality of the total Nat maps is asserted. -/
theorem automorphism_rotation (w : List ι) (hn : 0 < w.length)
    (e : Interaction.Iso (interaction w) (interaction w)) :
    ∃ k < w.length, Preserves w w k ∧
      (∀ j < w.length, e.toFun j = (j + k) % w.length) ∧
      (∀ k' < w.length, (∀ j < w.length, e.toFun j = (j + k') % w.length) → k' = k) := by
  have hk : e.toFun 0 < w.length := e.toFun_lt 0 hn
  refine ⟨e.toFun 0, hk, ?_, iso_rotation rfl e, ?_⟩
  · intro j hj
    have he := e.label j hj
    rw [iso_rotation rfl e j hj] at he
    exact he
  · intro k' hk' he
    have h := he 0 hn
    simpa only [Nat.zero_add, Nat.mod_eq_of_lt hk'] using h.symm

end CyclicWord
end TranscendentalSyntax
