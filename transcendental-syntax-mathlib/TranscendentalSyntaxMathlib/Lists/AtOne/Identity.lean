import TranscendentalSyntaxMathlib.Lists.AtOne.Relabelling
import TranscendentalSyntaxMathlib.Lists.AtOne.Scalars
import TranscendentalSyntaxMathlib.Lists.AtOne.Staging

/-!
# The identity law at 1

Paper III at 964c2c6a, Theorem 2.8 (LOG-008), the paragraph *Identities* of its proof: for
`f : R → S` and `id_S : S → S'`, `id_S ∘ f = (f + id_S)_S` is `f` relabelled along `S → S'`,
with the same weights, infinite ones included; in the same way `f ∘ id_R = f`.

* **Wires** (`wire`, `wiresProgramme`, `Series.wires`): the wire of a symbol `a` of `S` is the
  list `[a^∓(y), ρ(a)^±(y)]`, where `±` is the sign `sgn a` that the interface gives `a` and
  `ρ(a)` is its copy, with weight `1`.
* **The canonical interaction** of a list whose literals on `S` come first
  (`wiredInteraction`): one instance of the list, then one wire for each of its literals on
  `S`, the `j`-th wire joined to the `j`-th literal. It is accepted on `S` under closure
  (`accepted_wiredInteraction`); each equation sets the variable of its own wire
  (`wiredUnifier`, `principal_wiredUnifier`), so its residual is the list with its literals on
  `S` relabelled (`mk_resolvent_wiredInteraction`). Its only automorphism is the identity
  (`autCard_wiredInteraction`), so its weight is the weight of the list
  (`groupoidWeight_wiredInteraction`).
* **The shape of accepted interactions** (`linked_wired`, `exists_hub`,
  `exists_instanceIso_wiredInteraction`): every link joins a literal of a list to the first
  literal of a wire; a connected interaction has one instance of a list, the *hub*, and every
  other instance is a wire linked to it; completeness links each literal of the hub on `S`.
  So every accepted interaction is isomorphic to the canonical interaction of its hub, and the
  classes are the indices of the lists (`execution_sum_wires`).
* **The identity law** (`Series.execution_add_wires`): a series whose literals on `S` have the
  signs `sgn`, executed on `S` with the wires of `S`, gives its image along `ρ`
  (`Series.map`), when `ρ` carries `S` outside `S` and fixes the other symbols of its literals.
  Along a bijection the image is the relabelling (`Series.map_equiv`,
  `Series.execution_add_wires_relabel`). Both laws of the paper are instances: `id_S ∘ f` with
  the interface `S`, and `f ∘ id_R` with the copy `R'` of `R` as the interface, whose wire
  `[a'^±(y), a^∓(y)]` is the clause of `id_R` up to the order of its items.

The lists of a series are first put in this form, their literals on `S` first
(`literalsOn`, `map_literalsOn`), which keeps their configurations.

* **Staging needs its whole condition** (`staging_needs_condition_on_inter`). Rule (X2) of
  Lemma 2.6 (LOG-006) asks `τ` to have no literal on `R`; it cannot ask only for none on
  `R \ S`. With `R = S = {a}`, `σ = [a⁺(t)]` and `τ` the wire `[a⁻(y), b⁺(y)]`, the identity
  law gives `(σ + τ)_{R ∪ S} = [b⁺(t)]`, while `σ_R = 0` (the vacuum,
  `Series.execution_eq_literalFree`) and `τ_S = 0`, so `(σ_R + τ)_S = 0`.

Core declarations used: `Interaction.Accepted`, `Interaction.Admissible`, `Interaction.Reaches`,
`Interaction.Linked`, `Interaction.endpoints`, `Interaction.mem_endpoints`,
`Interaction.link_eq_of_mem`, `Interaction.unlinked`, `Interaction.mem_unlinked`,
`Interaction.mem_occurrences_iff`, `Interaction.equations`, `Interaction.resolventWith`,
`Interaction.resolventWith_variant`, `Interaction.unifier_principal`,
`Interaction.solvable_iff_unifier`, `FiniteUnification.Principal`, `slot_inj`,
`Clause.Variant`, `Execution.mk_eq_mk_iff`, `GroundSemantics.relabelClause`. Package
declarations used: `InstanceIso`, `InstanceIso.autCard`, `isomorphic_iff_nonempty_instanceIso`,
`linksAtInstances_of_admissible`, `groupoidWeight`, `Configuration`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax GroundSemantics FiniteUnification
open scoped ENNReal

universe u

/-! ## Lists read by positions -/

theorem filterMap_range_getElem? {α β : Type*} (L : List α) (h : α → β) :
    (List.range L.length).filterMap (fun k => L[k]?.map h) = L.map h := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero, Option.map_some, List.map_cons]
    exact congrArg _ ih

/-! ## Wires -/

section Wires

variable {Symbol : Type u} (S : Set Symbol) (sgn : Symbol → Sign) (ρ : Symbol → Symbol)

/-- The *wire* of a symbol `a`: `[a^∓(y), ρ(a)^±(y)]`, where `±` is the sign `sgn a`. -/
def wire (a : Symbol) : Clause Symbol :=
  [.literal ⟨(sgn a).flip, a, .var 0⟩, .literal ⟨sgn a, ρ a, .var 0⟩]

/-- The literal `a^±(t)` of a symbol `a` of `S`, with its sign `sgn a`. -/
def signedLiteral (q : S × Term Symbol) : Item Symbol :=
  .literal ⟨sgn q.1.1, q.1.1, q.2⟩

variable {I : Type u} (A : I → List (S × Term Symbol)) (B : I → Clause Symbol)

/-- The lists of a programme whose lists start with their literals on `S` (`A i`), followed by
the wires of `S`. -/
def wiredClause : I ⊕ S → Clause Symbol :=
  Sum.elim (fun i => (A i).map (signedLiteral S sgn) ++ B i) fun a => wire sgn ρ a.1

/-- The *canonical interaction* of an index `i`: one instance of `i`, then one wire for each
literal of `A i`, the `j`-th wire joined to the `j`-th literal. -/
def wiredInteraction (i : I) : Interaction (I ⊕ S) :=
  ⟨.inl i :: (A i).map (fun q => .inr q.1),
    (List.range (A i).length).map fun j => (⟨0, j⟩, ⟨j + 1, 0⟩)⟩

/-- The unifier of the canonical interaction: the variable of the `j`-th wire is set to the
argument of the `j`-th literal. -/
noncomputable def wiredUnifier (i : I) (x : ℕ) : Term Symbol := by
  classical exact
    if h : ∃ j, slot (j + 1) 0 = x then
      ((A i)[h.choose]?).elim (.var x) fun q => q.2.rename (slot 0)
    else .var x

variable {S sgn ρ A B}

section Canonical

variable (i : I)

theorem wiredInteraction_length :
    (wiredInteraction S A i).instances.length = (A i).length + 1 := by
  simp [wiredInteraction]

theorem mem_wiredInteraction_links {l : Link} :
    l ∈ (wiredInteraction S A i).links ↔
      ∃ j < (A i).length, l = (⟨0, j⟩, ⟨j + 1, 0⟩) := by
  simp only [wiredInteraction, List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩

theorem item_wiredInteraction_zero (k : ℕ) :
    (wiredInteraction S A i).item (wiredClause S sgn ρ A B) ⟨0, k⟩ =
      ((A i).map (signedLiteral S sgn) ++ B i)[k]? := by
  simp [Interaction.item, wiredInteraction, wiredClause]

theorem item_wiredInteraction_succ (j k : ℕ) :
    (wiredInteraction S A i).item (wiredClause S sgn ρ A B) ⟨j + 1, k⟩ =
      ((A i)[j]?).bind fun q => (wire sgn ρ q.1.1)[k]? := by
  simp only [Interaction.item, wiredInteraction, List.getElem?_cons_succ, List.getElem?_map]
  cases (A i)[j]? <;> rfl

theorem item_wiredInteraction_of_lt {j : ℕ} (hj : j < (A i).length) :
    (wiredInteraction S A i).item (wiredClause S sgn ρ A B) ⟨0, j⟩ =
      some (signedLiteral S sgn (A i)[j]) := by
  rw [item_wiredInteraction_zero, List.getElem?_append_left (by simpa using hj),
    List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem item_wiredInteraction_add (k : ℕ) :
    (wiredInteraction S A i).item (wiredClause S sgn ρ A B) ⟨0, (A i).length + k⟩ =
      (B i)[k]? := by
  rw [item_wiredInteraction_zero, List.getElem?_append_right (by simp)]
  simp

theorem item_wiredInteraction_wire {j : ℕ} (hj : j < (A i).length) (k : ℕ) :
    (wiredInteraction S A i).item (wiredClause S sgn ρ A B) ⟨j + 1, k⟩ =
      (wire sgn ρ (A i)[j].1.1)[k]? := by
  rw [item_wiredInteraction_succ, List.getElem?_eq_getElem hj]
  rfl

theorem argument_wiredInteraction_zero {j : ℕ} (hj : j < (A i).length) :
    (wiredInteraction S A i).argument (wiredClause S sgn ρ A B) ⟨0, j⟩ =
      some ((A i)[j].2.rename (slot 0)) := by
  simp only [Interaction.argument, Interaction.literal, item_wiredInteraction_of_lt i hj]
  rfl

theorem argument_wiredInteraction_succ {j : ℕ} (hj : j < (A i).length) :
    (wiredInteraction S A i).argument (wiredClause S sgn ρ A B) ⟨j + 1, 0⟩ =
      some (.var (slot (j + 1) 0)) := by
  simp only [Interaction.argument, Interaction.literal, item_wiredInteraction_wire i hj]
  rfl

theorem mem_wiredInteraction_equations {e : Equation Symbol} :
    e ∈ (wiredInteraction S A i).equations (wiredClause S sgn ρ A B) ↔
      ∃ j, ∃ hj : j < (A i).length, e = ((A i)[j].2.rename (slot 0), .var (slot (j + 1) 0)) := by
  rw [Interaction.equations, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨j, hj, rfl⟩ := (mem_wiredInteraction_links i).1 hl
    rw [argument_wiredInteraction_zero i hj, argument_wiredInteraction_succ i hj] at he
    exact ⟨j, hj, (Option.some.inj he).symm⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨_, (mem_wiredInteraction_links i).2 ⟨j, hj, rfl⟩, ?_⟩
    simp only
    rw [argument_wiredInteraction_zero i hj, argument_wiredInteraction_succ i hj]

theorem wiredUnifier_slot_succ {j : ℕ} (hj : j < (A i).length) :
    wiredUnifier S A i (slot (j + 1) 0) = (A i)[j].2.rename (slot 0) := by
  have h : ∃ j', slot (j' + 1) 0 = slot (j + 1) 0 := ⟨j, rfl⟩
  have hc : h.choose = j := by
    have := (slot_inj.1 h.choose_spec).1
    omega
  simp only [wiredUnifier, dite_eq_left h, hc, List.getElem?_eq_getElem hj, Option.elim_some]

theorem wiredUnifier_slot_zero (k : ℕ) :
    wiredUnifier S A i (slot 0 k) = .var (slot 0 k) := by
  have h : ¬ ∃ j, slot (j + 1) 0 = slot 0 k := fun ⟨j, hj⟩ => by
    have := (slot_inj.1 hj).1
    omega
  simp only [wiredUnifier, dite_eq_right h]

theorem rename_slot_zero_subst_wiredUnifier (t : Term Symbol) :
    (t.rename (slot 0)).subst (wiredUnifier S A i) = t.rename (slot 0) := by
  rw [Term.subst_rename]
  exact congrArg (fun θ => t.subst θ) (funext fun k => wiredUnifier_slot_zero i k)

theorem item_rename_slot_zero_subst_wiredUnifier (x : Item Symbol) :
    (x.rename (slot 0)).subst (wiredUnifier S A i) = x.rename (slot 0) := by
  cases x with
  | term t => exact congrArg Item.term (rename_slot_zero_subst_wiredUnifier i t)
  | literal a =>
    exact congrArg Item.literal (congrArg (fun t => { a with arg := t })
      (rename_slot_zero_subst_wiredUnifier i a.arg))

/-- The unifier of the canonical interaction is principal. -/
theorem principal_wiredUnifier :
    Principal ((wiredInteraction S A i).equations (wiredClause S sgn ρ A B))
      (wiredUnifier S A i) := by
  refine ⟨fun e he => ?_, fun ν hν => ⟨ν, fun x => ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := (mem_wiredInteraction_equations i).1 he
    simp only [Term.subst_var]
    rw [rename_slot_zero_subst_wiredUnifier, wiredUnifier_slot_succ i hj]
  · classical
    by_cases h : ∃ j, slot (j + 1) 0 = x
    · obtain ⟨j, rfl⟩ := h
      by_cases hj : j < (A i).length
      · rw [wiredUnifier_slot_succ i hj]
        have := hν _ ((mem_wiredInteraction_equations i).2 ⟨j, hj, rfl⟩)
        simpa using this.symm
      · have hn : (A i)[j]? = none := List.getElem?_eq_none (by omega)
        have h' : ∃ j', slot (j' + 1) 0 = slot (j + 1) 0 := ⟨j, rfl⟩
        have hc : h'.choose = j := by
          have := (slot_inj.1 h'.choose_spec).1
          omega
        simp only [wiredUnifier, dite_eq_left h', hc, hn, Option.elim_none, Term.subst_var]
    · simp only [wiredUnifier, dite_eq_right h, Term.subst_var]


theorem mem_wiredInteraction_endpoints {o : Occurrence} :
    o ∈ (wiredInteraction S A i).endpoints ↔
      (o.inst = 0 ∧ o.pos < (A i).length) ∨ ∃ j < (A i).length, o.inst = j + 1 ∧ o.pos = 0 := by
  rw [Interaction.mem_endpoints]
  constructor
  · rintro ⟨l, hl, ho⟩
    obtain ⟨j, hj, rfl⟩ := (mem_wiredInteraction_links i).1 hl
    rcases ho with rfl | rfl
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr ⟨j, hj, rfl, rfl⟩
  · obtain ⟨n, k⟩ := o
    rintro (⟨h0, hk⟩ | ⟨j, hj, h1, h2⟩)
    · simp only at h0 hk
      subst h0
      exact ⟨_, (mem_wiredInteraction_links i).2 ⟨k, hk, rfl⟩, Or.inl rfl⟩
    · simp only at h1 h2
      subst h1 h2
      exact ⟨_, (mem_wiredInteraction_links i).2 ⟨j, hj, rfl⟩, Or.inr rfl⟩

/-- The canonical interaction is accepted on `S` under closure. -/
theorem accepted_wiredInteraction (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ S)
    (hρ : ∀ a ∈ S, ρ a ∉ S) :
    (wiredInteraction S A i).Accepted (wiredClause S sgn ρ A B) (· ∈ S) .closed where
  admissible :=
    { nonempty := List.cons_ne_nil _ _
      complementary := fun l hl => by
        obtain ⟨j, hj, rfl⟩ := (mem_wiredInteraction_links i).1 hl
        refine ⟨⟨sgn (A i)[j].1.1, (A i)[j].1.1, (A i)[j].2⟩,
          ⟨(sgn (A i)[j].1.1).flip, (A i)[j].1.1, .var 0⟩, ?_, ?_, (A i)[j].1.2,
          fun h => Sign.flip_ne _ h.symm, rfl, Term.var, fun _ => (A i)[j].2,
          Term.subst_id _⟩
        · simp only [Interaction.literal, item_wiredInteraction_of_lt i hj]
          rfl
        · simp only [Interaction.literal, item_wiredInteraction_wire i hj]
          rfl
      disjoint := by
        simp only [Interaction.endpoints, wiredInteraction, List.flatMap_map]
        refine List.nodup_flatMap.2 ⟨fun j _ => by simp, ?_⟩
        refine List.nodup_range.imp fun {j j'} hne o h1 h2 => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
          simp only [Occurrence.mk.injEq] at h <;> omega
      connected := fun n hn => by
        rw [wiredInteraction_length] at hn
        cases n with
        | zero => exact .refl 0
        | succ j =>
          exact .tail (.refl 0) ⟨_, (mem_wiredInteraction_links i).2 ⟨j, by omega, rfl⟩,
            Or.inl ⟨rfl, rfl⟩⟩ }
  solvable := ⟨_, (principal_wiredUnifier i).1⟩
  complete := fun o a ha hR => by
    have hR' : a.symbol ∈ S := hR
    rw [mem_wiredInteraction_endpoints]
    obtain ⟨n, k⟩ := o
    have hx := Interaction.literal_eq_some.1 ha
    cases n with
    | zero =>
      by_cases hk : k < (A i).length
      · exact Or.inl ⟨rfl, hk⟩
      · exfalso
        obtain ⟨k', rfl⟩ : ∃ k', k = (A i).length + k' := ⟨k - (A i).length, by omega⟩
        rw [item_wiredInteraction_add] at hx
        exact hB i a (List.mem_of_getElem? hx) hR'
    | succ j =>
      by_cases hj : j < (A i).length
      · rw [item_wiredInteraction_wire i hj] at hx
        match k, hx with
        | 0, _ => exact Or.inr ⟨j, hj, rfl, rfl⟩
        | 1, hx =>
          exfalso
          simp only [wire, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Item.literal.injEq] at hx
          subst hx
          exact hρ _ (A i)[j].1.2 hR'
        | k + 2, hx => simp [wire] at hx
      · rw [item_wiredInteraction_succ, List.getElem?_eq_none (by omega)] at hx
        simp at hx


/-- The occurrences no link of the canonical interaction joins: those of `B i`, then the second
literal of each wire. -/
theorem unlinked_wiredInteraction_perm :
    ((wiredInteraction S A i).unlinked (wiredClause S sgn ρ A B)).Perm
      ((List.range (B i).length).map (fun k => ⟨0, (A i).length + k⟩) ++
        (List.range (A i).length).map fun j => ⟨j + 1, 1⟩) := by
  refine (List.perm_ext_iff_of_nodup Interaction.unlinked_nodup ?_).2 fun o => ?_
  · refine List.Nodup.append ((List.nodup_range).map fun k k' h => by
      simp only [Occurrence.mk.injEq] at h
      omega) ((List.nodup_range).map fun j j' h => by
      simp only [Occurrence.mk.injEq] at h
      omega) ?_
    intro o h1 h2
    simp only [List.mem_map, List.mem_range] at h1 h2
    obtain ⟨k, -, rfl⟩ := h1
    obtain ⟨j, -, h⟩ := h2
    simp only [Occurrence.mk.injEq] at h
    omega
  · rw [Interaction.mem_unlinked, Interaction.mem_occurrences_iff, mem_wiredInteraction_endpoints]
    simp only [List.mem_append, List.mem_map, List.mem_range]
    obtain ⟨n, k⟩ := o
    simp only [Occurrence.mk.injEq]
    cases n with
    | zero =>
      rw [item_wiredInteraction_zero]
      constructor
      · rintro ⟨⟨x, hx⟩, hn⟩
        have hk : ¬ k < (A i).length := fun hk => hn (Or.inl ⟨rfl, hk⟩)
        rw [List.getElem?_append_right (by simpa using hk), List.length_map] at hx
        refine Or.inl ⟨k - (A i).length, ?_, rfl, by omega⟩
        by_contra h'
        rw [List.getElem?_eq_none (by omega)] at hx
        simp at hx
      · rintro (⟨k', hk', -, rfl⟩ | ⟨j, -, h, -⟩)
        · refine ⟨⟨(B i)[k'], ?_⟩, ?_⟩
          · rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
              List.getElem?_eq_getElem hk']
          · rintro (⟨-, h⟩ | ⟨j, -, h, -⟩) <;> omega
        · omega
    | succ j =>
      rw [item_wiredInteraction_succ]
      constructor
      · rintro ⟨⟨x, hx⟩, hn⟩
        refine Or.inr ⟨j, ?_, rfl, ?_⟩
        · by_contra hj
          rw [List.getElem?_eq_none (by omega)] at hx
          simp at hx
        · have hj : j < (A i).length := by
            by_contra hj
            rw [List.getElem?_eq_none (by omega)] at hx
            simp at hx
          rw [List.getElem?_eq_getElem hj] at hx
          match k, hx with
          | 0, _ => exact absurd (Or.inr ⟨j, hj, rfl, rfl⟩) hn
          | 1, _ => rfl
          | k + 2, hx => simp [wire] at hx
      · rintro (⟨k', -, h, -⟩ | ⟨j', hj', h, rfl⟩)
        · omega
        · obtain rfl : j' = j := by omega
          refine ⟨⟨_, by rw [List.getElem?_eq_getElem hj']; rfl⟩, ?_⟩
          rintro (⟨h, -⟩ | ⟨j'', -, -, h⟩) <;> omega

/-- The resolvent of the canonical interaction with its unifier: the items of `B i`, then the
literals of `A i` relabelled, all renamed by the first instance. -/
theorem resolventWith_wiredInteraction_perm :
    ((wiredInteraction S A i).resolventWith (wiredClause S sgn ρ A B)
        (wiredUnifier S A i)).Perm
      ((B i).map (Item.rename (slot 0)) ++
        (A i).map fun q => .literal ⟨sgn q.1.1, ρ q.1.1, q.2.rename (slot 0)⟩) := by
  refine ((unlinked_wiredInteraction_perm i).filterMap _).trans (List.Perm.of_eq ?_)
  rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
  congr 1
  · rw [← filterMap_range_getElem?]
    refine List.filterMap_congr fun k _ => ?_
    simp only [Function.comp_apply, item_wiredInteraction_add]
    cases (B i)[k]? with
    | none => rfl
    | some x =>
      simp only [Option.map_some]
      exact congrArg some (item_rename_slot_zero_subst_wiredUnifier i x)
  · rw [← filterMap_range_getElem?]
    refine List.filterMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    simp only [Function.comp_apply, item_wiredInteraction_wire i hj, List.getElem?_eq_getElem hj,
      wire, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
    congr 1
    simp only [Item.rename, Item.subst, Literal.subst, Term.rename, Term.subst_var]
    rw [show slot (j + 1) 0 = slot (j + 1) 0 from rfl, wiredUnifier_slot_succ i hj]
    rfl


theorem item_subst_var (x : Item Symbol) : x.subst Term.var = x := by
  cases x <;> simp [Item.subst, Literal.subst, Term.subst_id]

theorem term_rename_slot_zero_unslot (t : Term Symbol) :
    (t.rename (slot 0)).subst (fun x => .var ((x - 1) / 2)) = t := by
  rw [Term.subst_rename]
  convert Term.subst_id t using 2
  funext y
  simp [slot]

theorem item_rename_slot_zero_unslot (x : Item Symbol) :
    (x.rename (slot 0)).subst (fun x => .var ((x - 1) / 2)) = x := by
  cases x with
  | term t => exact congrArg Item.term (term_rename_slot_zero_unslot t)
  | literal a =>
    exact congrArg Item.literal (congrArg (fun t => { a with arg := t })
      (term_rename_slot_zero_unslot a.arg))

/-- **The residual of the canonical interaction** is its list with the literals on `S`
relabelled along `ρ`. -/
theorem mk_resolvent_wiredInteraction [DecidableEq Symbol]
    (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ S) (hρ : ∀ a ∈ S, ρ a ∉ S) :
    Configuration.mk ((wiredInteraction S A i).resolvent (wiredClause S sgn ρ A B)) =
      Configuration.mk ((A i).map (fun q => .literal ⟨sgn q.1.1, ρ q.1.1, q.2⟩) ++ B i) := by
  obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.1
    (accepted_wiredInteraction (S := S) (sgn := sgn) (A := A) i hB hρ).solvable
  have hp := resolventWith_wiredInteraction_perm (S := S) (sgn := sgn) (ρ := ρ) (A := A)
    (B := B) i
  refine mk_eq_mk_of_clauseVariant (Clause.Variant.trans
    (c' := (wiredInteraction S A i).resolventWith (wiredClause S sgn ρ A B) (wiredUnifier S A i))
    ?_ ?_)
  · rw [Interaction.resolvent, hμ, Option.getD_some]
    exact Interaction.resolventWith_variant (Interaction.unifier_principal hμ)
      (principal_wiredUnifier i)
  refine ⟨⟨fun x => .var ((x - 1) / 2), ?_⟩, ⟨fun y => .var (slot 0 y), ?_⟩⟩
  · refine (hp.map _).trans (List.Perm.of_eq ?_ |>.trans List.perm_append_comm)
    rw [List.map_append, List.map_map, List.map_map]
    congr 1
    · exact (List.map_congr_left fun x _ => item_rename_slot_zero_unslot x).trans (List.map_id _)
    · refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply, Item.subst, Literal.subst]
      rw [term_rename_slot_zero_unslot]
  · refine List.Perm.trans (List.Perm.of_eq ?_) (List.perm_append_comm.trans hp.symm)
    simp only [Clause.subst, List.map_append, List.map_map]
    rfl

end Canonical


/-! ## The shape of accepted interactions -/

section Shape

/-- Two occurrences linked to one occurrence are equal. -/
theorem eq_of_linked_of_linked {ι : Type*} {δ : Interaction ι} (hnd : δ.endpoints.Nodup)
    {o o₁ o₂ : Occurrence} (h₁ : δ.Linked o o₁) (h₂ : δ.Linked o o₂) : o₁ = o₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · have := Interaction.link_eq_of_mem hnd h₁ h₂ (o := o) (Or.inl rfl) (Or.inl rfl)
    simp only [Prod.mk.injEq] at this
    exact this.2
  · have := Interaction.link_eq_of_mem hnd h₁ h₂ (o := o) (Or.inl rfl) (Or.inr rfl)
    simp only [Prod.mk.injEq] at this
    exact this.2.trans this.1
  · have := Interaction.link_eq_of_mem hnd h₁ h₂ (o := o) (Or.inr rfl) (Or.inl rfl)
    simp only [Prod.mk.injEq] at this
    exact this.1.trans this.2
  · have := Interaction.link_eq_of_mem hnd h₁ h₂ (o := o) (Or.inr rfl) (Or.inr rfl)
    simp only [Prod.mk.injEq] at this
    exact this.1

variable {δ : Interaction (I ⊕ S)}

/-- A literal on `S` at an occurrence is a literal of some `A i`, with its sign, or the first
literal of a wire. -/
theorem literal_wired_cases (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ S)
    (hρ : ∀ a ∈ S, ρ a ∉ S) {o : Occurrence} {a : Literal Symbol}
    (ha : δ.literal (wiredClause S sgn ρ A B) o = some a) (hS : a.symbol ∈ S) :
    (∃ i, δ.instances[o.inst]? = some (.inl i) ∧ ∃ h : o.pos < (A i).length,
        a = ⟨sgn (A i)[o.pos].1.1, (A i)[o.pos].1.1, (A i)[o.pos].2⟩) ∨
      ∃ t : S, δ.instances[o.inst]? = some (.inr t) ∧ o.pos = 0 ∧
        a = ⟨(sgn t.1).flip, t.1, .var 0⟩ := by
  obtain ⟨x, hx, hk⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
  cases x with
  | inl i =>
    refine Or.inl ⟨i, hx, ?_⟩
    simp only [wiredClause, Sum.elim_inl] at hk
    by_cases hp : o.pos < (A i).length
    · refine ⟨hp, ?_⟩
      rw [List.getElem?_append_left (by simpa using hp), List.getElem?_map,
        List.getElem?_eq_getElem hp] at hk
      simp only [Option.map_some, Option.some.injEq, signedLiteral, Item.literal.injEq] at hk
      exact hk.symm
    · rw [List.getElem?_append_right (by simpa using hp)] at hk
      exact absurd hS (hB i a (List.mem_of_getElem? hk))
  | inr t =>
    refine Or.inr ⟨t, hx, ?_⟩
    simp only [wiredClause, Sum.elim_inr, wire] at hk
    match h : o.pos, hk with
    | 0, hk =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at hk
      exact ⟨rfl, hk.symm⟩
    | 1, hk =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Item.literal.injEq] at hk
      subst hk
      exact absurd hS (hρ _ t.2)
    | k + 2, hk => simp at hk

/-- **Every link joins a literal of a list to the first literal of a wire.** -/
theorem linked_wired (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ S)
    (hρ : ∀ a ∈ S, ρ a ∉ S) (hδ : δ.Admissible (wiredClause S sgn ρ A B) (· ∈ S))
    {o o' : Occurrence} (h : δ.Linked o o') :
    ∃ (p q : ℕ) (i : I) (t : S) (k : ℕ), δ.instances[p]? = some (.inl i) ∧
      δ.instances[q]? = some (.inr t) ∧ ∃ hk : k < (A i).length, (A i)[k].1 = t ∧
        ((o = ⟨p, k⟩ ∧ o' = ⟨q, 0⟩) ∨ (o = ⟨q, 0⟩ ∧ o' = ⟨p, k⟩)) := by
  have key : ∀ l ∈ δ.links, ∃ (p q : ℕ) (i : I) (t : S) (k : ℕ),
      δ.instances[p]? = some (.inl i) ∧ δ.instances[q]? = some (.inr t) ∧
      ∃ hk : k < (A i).length, (A i)[k].1 = t ∧
        ((l.1 = ⟨p, k⟩ ∧ l.2 = ⟨q, 0⟩) ∨ (l.1 = ⟨q, 0⟩ ∧ l.2 = ⟨p, k⟩)) := by
    intro l hl
    obtain ⟨a, b, ha, hb, hS, hs, hsym, -⟩ := hδ.complementary l hl
    have hS' : b.symbol ∈ S := hsym ▸ hS
    rcases literal_wired_cases hB hρ ha hS with ⟨i, hi, hk, rfl⟩ | ⟨t, ht, h0, rfl⟩ <;>
      rcases literal_wired_cases hB hρ hb hS' with ⟨i', hi', hk', rfl⟩ | ⟨t', ht', h0', rfl⟩
    · exact absurd (by rw [show (A i)[l.1.pos].1.1 = (A i')[l.2.pos].1.1 from hsym]) hs
    · refine ⟨l.1.inst, l.2.inst, i, t', l.1.pos, hi, ht', hk, Subtype.ext hsym, Or.inl ⟨rfl, ?_⟩⟩
      rw [← h0']
    · refine ⟨l.2.inst, l.1.inst, i', t, l.2.pos, hi', ht, hk', Subtype.ext hsym.symm,
        Or.inr ⟨?_, rfl⟩⟩
      rw [← h0]
    · exact absurd (by simp only at hsym; rw [hsym]) hs
  rcases h with h | h
  · exact key _ h
  · obtain ⟨p, q, i, t, k, hp, hq, hk, hkt, hl⟩ := key _ h
    exact ⟨p, q, i, t, k, hp, hq, hk, hkt, hl.symm.imp And.symm And.symm⟩


theorem exists_linked_of_adjacent {ι : Type*} {δ : Interaction ι} {m k : ℕ}
    (h : δ.Adjacent m k) : ∃ a b, δ.Linked ⟨m, a⟩ ⟨k, b⟩ := by
  obtain ⟨l, hl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · subst h1 h2
    exact ⟨l.1.pos, l.2.pos, Or.inl hl⟩
  · subst h1 h2
    exact ⟨l.2.pos, l.1.pos, Or.inr hl⟩

theorem linked_of_mem_links {ι : Type*} {δ : Interaction ι} {l : Link} (hl : l ∈ δ.links) :
    δ.Linked l.1 l.2 :=
  Or.inl hl

/-- The first literal of a wire is linked to a literal of a list. -/
theorem exists_linked_of_wire (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ S)
    (hρ : ∀ a ∈ S, ρ a ∉ S) (hδ : δ.Accepted (wiredClause S sgn ρ A B) (· ∈ S) .closed)
    {q : ℕ} {t : S} (hq : δ.instances[q]? = some (.inr t)) :
    ∃ (p : ℕ) (i : I) (k : ℕ), δ.instances[p]? = some (.inl i) ∧ δ.Linked ⟨p, k⟩ ⟨q, 0⟩ := by
  have hlit : δ.literal (wiredClause S sgn ρ A B) ⟨q, 0⟩ = some ⟨(sgn t.1).flip, t.1, .var 0⟩ :=
    Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨_, hq, rfl⟩)
  obtain ⟨l, hl, ho⟩ := Interaction.mem_endpoints.1 (hδ.complete ⟨q, 0⟩ _ hlit t.2)
  obtain ⟨p, q', i, t', k, hp, hq', -, -, hshape⟩ :=
    linked_wired hB hρ hδ.admissible (linked_of_mem_links hl)
  rcases ho with ho | ho <;> rcases hshape with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← ho, Occurrence.mk.injEq] at h1
    rw [h1.1, hp] at hq
    simp at hq
  · refine ⟨p, i, k, hp, Or.inr ?_⟩
    rw [ho, ← h2]
    exact hl
  · refine ⟨p, i, k, hp, Or.inl ?_⟩
    rw [ho, ← h1]
    exact hl
  · rw [← ho, Occurrence.mk.injEq] at h2
    rw [h2.1, hp] at hq
    simp at hq

/-- **The hub.** An accepted interaction has one instance of a list, and each other instance is a
wire whose first literal is linked to it. -/
theorem exists_hub (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ S)
    (hρ : ∀ a ∈ S, ρ a ∉ S) (hδ : δ.Accepted (wiredClause S sgn ρ A B) (· ∈ S) .closed) :
    ∃ (p : ℕ) (i : I), δ.instances[p]? = some (.inl i) ∧
      ∀ x < δ.instances.length, x ≠ p →
        ∃ t : S, δ.instances[x]? = some (.inr t) ∧ ∃ k, δ.Linked ⟨p, k⟩ ⟨x, 0⟩ := by
  obtain ⟨y, hy⟩ : ∃ y, δ.instances[0]? = some y := by
    cases h : δ.instances with
    | nil => exact absurd h hδ.admissible.nonempty
    | cons y _ => exact ⟨y, rfl⟩
  obtain ⟨p, i, hp, h0⟩ : ∃ (p : ℕ) (i : I), δ.instances[p]? = some (.inl i) ∧
      (0 = p ∨ ∃ t : S, δ.instances[0]? = some (.inr t) ∧ ∃ k, δ.Linked ⟨p, k⟩ ⟨0, 0⟩) := by
    cases y with
    | inl i => exact ⟨0, i, hy, Or.inl rfl⟩
    | inr t =>
      obtain ⟨p, i, k, hp, hl⟩ := exists_linked_of_wire hB hρ hδ hy
      exact ⟨p, i, hp, Or.inr ⟨t, hy, k, hl⟩⟩
  have key : ∀ a x, δ.Reaches a x → a = 0 → x = p ∨
      ∃ t : S, δ.instances[x]? = some (.inr t) ∧ ∃ k, δ.Linked ⟨p, k⟩ ⟨x, 0⟩ := by
    intro a x hr
    induction hr with
    | refl =>
      rintro rfl
      exact h0
    | @tail m z _ hadj ih =>
      intro ha
      obtain ⟨a', b', hl⟩ := exists_linked_of_adjacent hadj
      obtain ⟨p', q, i', t, k, hp', hq, -, -, hshape⟩ := linked_wired hB hρ hδ.admissible hl
      rcases ih ha with rfl | ⟨t₀, hm, k₀, hl₀⟩ <;>
        rcases hshape with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Occurrence.mk.injEq] at h1 h2
      · obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        exact Or.inr ⟨t, hq, a', hl⟩
      · rw [← h1.1, hp] at hq
        simp at hq
      · rw [← h1.1, hm] at hp'
        simp at hp'
      · obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        have := eq_of_linked_of_linked hδ.admissible.disjoint hl hl₀.symm
        simp only [Occurrence.mk.injEq] at this
        exact Or.inl this.1
  refine ⟨p, i, hp, fun x hx hxp => ?_⟩
  rcases key 0 x (hδ.admissible.connected x hx) rfl with h | h
  · exact absurd h hxp
  · exact h


theorem exists_linked_of_mem_endpoints {ι : Type*} {δ : Interaction ι} {o : Occurrence}
    (h : o ∈ δ.endpoints) : ∃ o', δ.Linked o o' := by
  obtain ⟨l, hl, rfl | rfl⟩ := Interaction.mem_endpoints.1 h
  · exact ⟨l.2, Or.inl hl⟩
  · exact ⟨l.1, Or.inr hl⟩

/-- **An accepted interaction is isomorphic to the canonical interaction of its list.** -/
theorem exists_instanceIso_wiredInteraction (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ S)
    (hρ : ∀ a ∈ S, ρ a ∉ S) (hδ : δ.Accepted (wiredClause S sgn ρ A B) (· ∈ S) .closed) :
    ∃ i, Nonempty (InstanceIso δ (wiredInteraction S A i)) := by
  obtain ⟨p, i, hp, hwire⟩ := exists_hub hB hρ hδ
  refine ⟨i, ?_⟩
  have hnd := hδ.admissible.disjoint
  have hpn : p < δ.instances.length := (List.getElem?_eq_some_iff.1 hp).1
  -- the wire at `x` is linked to the literal `k` of the hub, with `k < |A i|`
  have hs : ∀ x k, δ.Linked ⟨p, k⟩ ⟨x, 0⟩ →
      ∃ t : S, δ.instances[x]? = some (.inr t) ∧ ∃ hk : k < (A i).length, (A i)[k].1 = t := by
    intro x k hl
    obtain ⟨p', q, i', t, kk, hp', hq, hkk, hkt, hshape⟩ := linked_wired hB hρ hδ.admissible hl
    rcases hshape with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> simp only [Occurrence.mk.injEq] at h1
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [Occurrence.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rw [hp] at hp'
      obtain rfl : i = i' := by simpa using hp'
      exact ⟨t, hq, hkk, hkt⟩
    · rw [← h1.1, hp] at hq
      simp at hq
  -- every literal of the hub is linked to a wire
  have hc : ∀ k < (A i).length, ∃ x < δ.instances.length, x ≠ p ∧ δ.Linked ⟨p, k⟩ ⟨x, 0⟩ := by
    intro k hk
    have hlit : δ.literal (wiredClause S sgn ρ A B) ⟨p, k⟩ =
        some ⟨sgn (A i)[k].1.1, (A i)[k].1.1, (A i)[k].2⟩ := by
      refine Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨_, hp, ?_⟩)
      simp only [wiredClause, Sum.elim_inl]
      rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map,
        List.getElem?_eq_getElem hk]
      rfl
    obtain ⟨o', hl⟩ := exists_linked_of_mem_endpoints (hδ.complete _ _ hlit (A i)[k].1.2)
    obtain ⟨p', q, i', t, kk, hp', hq, -, -, hshape⟩ := linked_wired hB hρ hδ.admissible hl
    rcases hshape with ⟨-, rfl⟩ | ⟨h1, -⟩
    · refine ⟨q, (List.getElem?_eq_some_iff.1 hq).1, fun h => ?_, hl⟩
      rw [h, hp] at hq
      simp at hq
    · simp only [Occurrence.mk.injEq] at h1
      rw [← h1.1, hp] at hq
      simp at hq
  let kOf : ℕ → ℕ := fun x => Classical.epsilon fun k => δ.Linked ⟨p, k⟩ ⟨x, 0⟩
  have hk : ∀ x < δ.instances.length, x ≠ p → δ.Linked ⟨p, kOf x⟩ ⟨x, 0⟩ := by
    intro x hx hxp
    obtain ⟨-, -, k, hl⟩ := hwire x hx hxp
    exact Classical.epsilon_spec (⟨k, hl⟩ : ∃ k, δ.Linked ⟨p, k⟩ ⟨x, 0⟩)
  have hkOf : ∀ x k, x < δ.instances.length → x ≠ p → δ.Linked ⟨p, k⟩ ⟨x, 0⟩ → kOf x = k := by
    intro x k hx hxp hl
    have := eq_of_linked_of_linked hnd (hk x hx hxp).symm hl.symm
    simp only [Occurrence.mk.injEq] at this
    exact this.2
  have hlt : ∀ x < δ.instances.length, x ≠ p → kOf x < (A i).length := by
    intro x hx hxp
    obtain ⟨-, -, h, -⟩ := hs x _ (hk x hx hxp)
    exact h
  let φ : Fin δ.instances.length → Fin (wiredInteraction S A i).instances.length :=
    fun x => ⟨if (x : ℕ) = p then 0 else kOf x + 1, by
      rw [wiredInteraction_length]
      split_ifs with h
      · omega
      · exact Nat.succ_lt_succ (hlt x x.2 h)⟩
  have hφ0 : ∀ x, (φ x : ℕ) = 0 ↔ (x : ℕ) = p := by
    intro x
    by_cases h : (x : ℕ) = p <;> simp [φ, h]
  have hφs : ∀ x j, (φ x : ℕ) = j + 1 ↔ (x : ℕ) ≠ p ∧ kOf x = j := by
    intro x j
    by_cases h : (x : ℕ) = p <;> simp [φ, h]
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hv := congrArg Fin.val hxy
    by_cases hx : (x : ℕ) = p
    · exact Fin.ext (hx.trans ((hφ0 y).1 (hv ▸ (hφ0 x).2 hx)).symm)
    · obtain ⟨-, hkx⟩ := (hφs x (kOf x)).1 (by simp [φ, hx])
      obtain ⟨hy, hky⟩ := (hφs y (kOf x)).1 (hv ▸ (by simp [φ, hx]))
      have := eq_of_linked_of_linked hnd (hk x x.2 hx) (hky ▸ hk y y.2 hy)
      simp only [Occurrence.mk.injEq] at this
      exact Fin.ext this.1
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [wiredInteraction_length] at hy
    cases y with
    | zero => exact ⟨⟨p, hpn⟩, Fin.ext ((hφ0 _).2 rfl)⟩
    | succ j =>
      obtain ⟨x, hxn, hxp, hl⟩ := hc j (by omega)
      exact ⟨⟨x, hxn⟩, Fin.ext ((hφs _ j).2 ⟨hxp, hkOf x j hxn hxp hl⟩)⟩
  have hidx : ∀ x : Fin δ.instances.length,
      (wiredInteraction S A i).instances[(φ x : ℕ)]? = δ.instances[(x : ℕ)]? := by
    intro x
    by_cases hx : (x : ℕ) = p
    · rw [(hφ0 x).2 hx, hx, hp]
      rfl
    · obtain ⟨t, ht, hkk, hkt⟩ := hs x _ (hk x x.2 hx)
      rw [(hφs x (kOf x)).2 ⟨hx, rfl⟩, ht]
      simp only [wiredInteraction, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_eq_getElem hkk, Option.map_some, hkt]
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  refine ⟨⟨Equiv.ofBijective φ hbij, fun x => ?_, fun x y a b => ?_⟩⟩
  · show (wiredInteraction S A i).instances[φ x] = δ.instances[x]
    have := hidx x
    rw [List.getElem?_eq_getElem (φ x).2, List.getElem?_eq_getElem x.2] at this
    simpa using this
  · show δ.Linked _ _ ↔ (wiredInteraction S A i).Linked ⟨φ x, a⟩ ⟨φ y, b⟩
    constructor
    · intro h
      obtain ⟨p', q, i', t, kk, hp', hq, hkk, -, hshape⟩ := linked_wired hB hρ hδ.admissible h
      have hp'p : p' = p := by
        by_contra hne
        obtain ⟨t', ht', -⟩ := hwire p' (List.getElem?_eq_some_iff.1 hp').1 hne
        rw [hp'] at ht'
        simp at ht'
      subst hp'p
      rw [hp] at hp'
      obtain rfl : i = i' := by simpa using hp'
      rcases hshape with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Occurrence.mk.injEq] at h1 h2
      · obtain ⟨hx, rfl⟩ := h1
        obtain ⟨hy, rfl⟩ := h2
        have hyp : (y : ℕ) ≠ p' := fun h' => by
          rw [← hy, h', hp] at hq
          simp at hq
        have hky := hkOf y a y.2 hyp (by rw [← hx]; exact h)
        refine Or.inl ((mem_wiredInteraction_links i).2 ⟨a, hkk, ?_⟩)
        rw [(hφ0 x).2 hx, (hφs y a).2 ⟨hyp, hky⟩]
      · obtain ⟨hx, rfl⟩ := h1
        obtain ⟨hy, rfl⟩ := h2
        have hxp : (x : ℕ) ≠ p' := fun h' => by
          rw [← hx, h', hp] at hq
          simp at hq
        have hkx := hkOf x b x.2 hxp (by rw [← hy]; exact h.symm)
        refine Or.inr ((mem_wiredInteraction_links i).2 ⟨b, hkk, ?_⟩)
        rw [(hφ0 y).2 hy, (hφs x b).2 ⟨hxp, hkx⟩]
    · rintro (h | h) <;> obtain ⟨j, -, hj⟩ := (mem_wiredInteraction_links i).1 h <;>
        simp only [Prod.mk.injEq, Occurrence.mk.injEq] at hj
      · obtain ⟨⟨hx, rfl⟩, hy, rfl⟩ := hj
        obtain ⟨hyp, hky⟩ := (hφs y a).1 hy
        rw [(hφ0 x).1 hx, ← hky]
        exact hk y y.2 hyp
      · obtain ⟨⟨hy, rfl⟩, hx, rfl⟩ := hj
        obtain ⟨hxp, hkx⟩ := (hφs x b).1 hx
        rw [(hφ0 y).1 hy, ← hkx]
        exact (hk x x.2 hxp).symm

end Shape


/-! ## Classes, automorphisms and weights -/

section Classes

theorem eq_of_instanceIso_wiredInteraction {i i' : I}
    (f : InstanceIso (wiredInteraction S A i) (wiredInteraction S A i')) : i = i' := by
  have h0 : 0 < (wiredInteraction S A i).instances.length := by
    rw [wiredInteraction_length]
    omega
  have h := f.index_eq ⟨0, h0⟩
  have h' : (wiredInteraction S A i').instances[(f.toEquiv ⟨0, h0⟩ : ℕ)]? = some (.inl i) := by
    rw [List.getElem?_eq_getElem (f.toEquiv ⟨0, h0⟩).2]
    simpa [wiredInteraction] using h
  generalize (f.toEquiv ⟨0, h0⟩ : ℕ) = y at h'
  cases y with
  | zero => simpa [wiredInteraction] using h'.symm
  | succ j =>
    simp only [wiredInteraction, List.getElem?_cons_succ, List.getElem?_map] at h'
    cases (A i')[j]? <;> simp at h'

/-- An automorphism of the canonical interaction fixes every instance. -/
theorem instanceIso_wiredInteraction_apply (i : I)
    (f : InstanceIso (wiredInteraction S A i) (wiredInteraction S A i))
    (x : Fin (wiredInteraction S A i).instances.length) : (f.toEquiv x : ℕ) = x := by
  have h0 : 0 < (wiredInteraction S A i).instances.length := by
    rw [wiredInteraction_length]
    omega
  have hf0 : (f.toEquiv ⟨0, h0⟩ : ℕ) = 0 := by
    have h := f.index_eq ⟨0, h0⟩
    have h' : (wiredInteraction S A i).instances[(f.toEquiv ⟨0, h0⟩ : ℕ)]? = some (.inl i) := by
      rw [List.getElem?_eq_getElem (f.toEquiv ⟨0, h0⟩).2]
      simpa [wiredInteraction] using h
    generalize (f.toEquiv ⟨0, h0⟩ : ℕ) = y at h'
    cases y with
    | zero => rfl
    | succ j =>
      simp only [wiredInteraction, List.getElem?_cons_succ, List.getElem?_map] at h'
      cases (A i)[j]? <;> simp at h'
  obtain ⟨x, hx⟩ := x
  cases x with
  | zero => exact hf0
  | succ j =>
    show (f.toEquiv ⟨j + 1, hx⟩ : ℕ) = j + 1
    have hj : j < (A i).length := by
      rw [wiredInteraction_length] at hx
      omega
    have hl : (wiredInteraction S A i).Linked ⟨(⟨0, h0⟩ : Fin _), j⟩ ⟨(⟨j + 1, hx⟩ : Fin _), 0⟩ :=
      Or.inl ((mem_wiredInteraction_links i).2 ⟨j, hj, rfl⟩)
    rcases (f.linked_iff _ _ _ _).1 hl with h | h <;>
      obtain ⟨j', -, hj'⟩ := (mem_wiredInteraction_links i).1 h <;>
      simp only [Prod.mk.injEq, Occurrence.mk.injEq, hf0] at hj'
    · omega
    · omega

theorem autCard_wiredInteraction (i : I) :
    InstanceIso.autCard (wiredInteraction S A i) = 1 := by
  rw [InstanceIso.autCard, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => InstanceIso.ext (Equiv.ext fun x => Fin.ext ?_)⟩,
    ⟨InstanceIso.refl _⟩⟩
  rw [instanceIso_wiredInteraction_apply, instanceIso_wiredInteraction_apply]

theorem groupoidWeight_wiredInteraction (w : I → ℝ≥0∞) (i : I) :
    groupoidWeight (Sum.elim w fun _ : S => (1 : ℝ≥0∞)) (wiredInteraction S A i) = w i := by
  rw [groupoidWeight, autCard_wiredInteraction, Nat.cast_one, div_one, interactionWeight]
  simp only [wiredInteraction, List.map_cons, List.prod_cons, Sum.elim_inl, List.map_map]
  rw [List.prod_eq_one (fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    rfl), mul_one]

end Classes

end Wires


/-! ## Executing wires -/

/-- The wires of `S` as a programme: one wire for each symbol of `S`, with weight `1`. -/
def wiresProgramme {Symbol : Type u} (S : Set Symbol) (sgn : Symbol → Sign)
    (ρ : Symbol → Symbol) : Programme Symbol S :=
  ⟨fun a => wire sgn ρ a.1, fun _ => 1⟩

section Execution

variable {Symbol : Type u} [DecidableEq Symbol] {S : Set Symbol} {sgn : Symbol → Sign}
  {ρ : Symbol → Symbol} {I : Type u} {A : I → List (S × Term Symbol)} {B : I → Clause Symbol}

/-- **Executing wires, for programmes.** A programme whose lists start with their literals on
`S`, each with the sign `sgn` gives its symbol, executed on `S` with the wires of `S`, gives
each list with its literals on `S` relabelled along `ρ`, with its weight. -/
theorem execution_sum_wires (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ S)
    (hρ : ∀ a ∈ S, ρ a ∉ S) (w : I → ℝ≥0∞) (D : Configuration Symbol) :
    ((⟨fun i => (A i).map (signedLiteral S sgn) ++ B i, w⟩ : Programme Symbol I).sum
        (wiresProgramme S sgn ρ)).execution S D =
      ∑' i : {i // Configuration.mk
          ((A i).map (fun q => .literal ⟨sgn q.1.1, ρ q.1.1, q.2⟩) ++ B i) = D}, w i := by
  set P := (⟨fun i => (A i).map (signedLiteral S sgn) ++ B i, w⟩ : Programme Symbol I).sum
    (wiresProgramme S sgn ρ) with hP
  let g : I → Execution P.clause (· ∈ S) .closed := fun i =>
    Execution.mk P.clause _ .closed (wiredInteraction S A i) (accepted_wiredInteraction i hB hρ)
  have hg : Function.Bijective g := by
    refine ⟨fun i j hij => eq_of_instanceIso_wiredInteraction
      (InstanceIso.ofIso (Classical.choice ((Execution.mk_eq_mk_iff _ _).1 hij))), fun κ => ?_⟩
    induction κ using Quotient.inductionOn with
    | h δ =>
      obtain ⟨i, ⟨f⟩⟩ := exists_instanceIso_wiredInteraction hB hρ δ.2
      obtain ⟨e⟩ := (isomorphic_iff_nonempty_instanceIso
        (linksAtInstances_of_admissible δ.2.admissible)
        (linksAtInstances_of_admissible
          (accepted_wiredInteraction (sgn := sgn) (ρ := ρ) (B := B) i hB hρ).admissible)).2 ⟨f⟩
      exact ⟨i, Quotient.sound ⟨e.symm⟩⟩
  have hres : ∀ i, P.residual S (g i) =
      Configuration.mk ((A i).map (fun q => .literal ⟨sgn q.1.1, ρ q.1.1, q.2⟩) ++ B i) :=
    fun i => (Programme.residual_mk (accepted_wiredInteraction i hB hρ)).trans
      (mk_resolvent_wiredInteraction i hB hρ)
  have hwt : ∀ i, P.classWeight S (g i) = w i :=
    fun i => (Programme.classWeight_mk (accepted_wiredInteraction i hB hρ)).trans
      (groupoidWeight_wiredInteraction w i)
  let e := (Equiv.ofBijective g hg).subtypeEquiv
    (p := fun i => Configuration.mk
      ((A i).map (fun q => .literal ⟨sgn q.1.1, ρ q.1.1, q.2⟩) ++ B i) = D)
    (q := fun κ => P.residual S κ = D) fun i => by rw [Equiv.ofBijective_apply, hres]
  calc P.execution S D
      = ∑' κ : {κ // P.residual S κ = D}, P.classWeight S κ := rfl
    _ = ∑' i : {i // Configuration.mk
          ((A i).map (fun q => .literal ⟨sgn q.1.1, ρ q.1.1, q.2⟩) ++ B i) = D},
          P.classWeight S (e i) :=
        (e.tsum_eq fun κ => P.classWeight S κ.1).symm
    _ = _ := tsum_congr fun i => hwt i.1

end Execution


/-! ## The identity law -/

section Identity

variable {Symbol : Type u} {S : Set Symbol} {sgn : Symbol → Sign} {ρ : Symbol → Symbol}

open Classical in
/-- The literals on `S` of a list, with their symbols and arguments, in order. -/
noncomputable def literalsOn (S : Set Symbol) (L : Clause Symbol) : List (S × Term Symbol) :=
  L.filterMap fun x => match x with
    | .literal a => if h : a.symbol ∈ S then some (⟨a.symbol, h⟩, a.arg) else none
    | .term _ => none

open Classical in
/-- Whether an item is a literal on `S`. -/
noncomputable def isOn (S : Set Symbol) : Item Symbol → Bool
  | .literal a => decide (a.symbol ∈ S)
  | .term _ => false

theorem map_literalsOn {L : Clause Symbol}
    (hL : ∀ a, Item.literal a ∈ L → a.symbol ∈ S → a.sign = sgn a.symbol) :
    (literalsOn S L).map (signedLiteral S sgn) = L.filter (isOn S) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have ih' := ih fun a ha => hL a (List.mem_cons_of_mem _ ha)
    cases x with
    | term t => simpa [literalsOn, isOn] using ih'
    | literal a =>
      by_cases h : a.symbol ∈ S
      · have hs := hL a List.mem_cons_self h
        simp only [literalsOn, isOn, List.filterMap_cons, h, dite_true, List.map_cons,
          List.filter_cons, decide_true, ite_true] at ih' ⊢
        rw [ih']
        congr 1
        simp only [signedLiteral, ← hs]
      · simpa [literalsOn, isOn, h] using ih'

/-- The wires of `S` as a series: the weight `1` at the wire of each symbol of `S`. -/
noncomputable def Series.wires (S : Set Symbol) (sgn : Symbol → Sign) (ρ : Symbol → Symbol) :
    Series Symbol :=
  (wiresProgramme S sgn ρ).series

/-- The image of a series along a map `ρ` of the symbols: its weight at `D` is the sum of the
weights at the configurations that `ρ` relabels to `D`. -/
noncomputable def Series.map (ρ : Symbol → Symbol) (σ : Series Symbol) : Series Symbol :=
  fun D => ∑' E : {E : Configuration Symbol // E.relabel ρ = D}, σ E

/-- Along a bijection, the image of a series is its relabelling. -/
theorem Series.map_equiv (e : Symbol ≃ Symbol) (σ : Series Symbol) : σ.map e = σ.relabel e := by
  funext D
  let i₀ : {E : Configuration Symbol // E = D.relabel e.symm} := ⟨_, rfl⟩
  calc σ.map e D = ∑' E : {E : Configuration Symbol // E = D.relabel e.symm}, σ E :=
        (Equiv.subtypeEquivRight fun E => Configuration.relabel_eq_iff e).tsum_eq fun E => σ E.1
    _ = σ (D.relabel e.symm) := by
        rw [tsum_eq_single i₀ fun E hE => (hE (Subtype.ext E.2)).elim]

theorem mk_eq_mk_of_perm {L L' : Clause Symbol} (h : L.Perm L') :
    Configuration.mk L = Configuration.mk L' :=
  Configuration.mk_eq_mk.2 ⟨1, by simpa only [Equiv.Perm.coe_one, Item.rename_id', List.map_id]⟩

variable [DecidableEq Symbol]

/-- **The identity law** (Paper III at 964c2c6a, Theorem 2.8 (LOG-008), the paragraph
*Identities*): a series whose literals on `S` have the signs `sgn`, executed on `S` with the
wires of `S`, which carry each symbol `a` of `S` to `ρ a` outside `S`, is relabelled along `ρ`,
with the same weights, infinite ones included. -/
theorem Series.execution_add_wires (σ : Series Symbol)
    (hS : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ∈ S → p.1 = sgn p.2)
    (hfix : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ∉ S → ρ p.2 = p.2)
    (hρ : ∀ a ∈ S, ρ a ∉ S) :
    (σ + Series.wires S sgn ρ).execution S = σ.map ρ := by
  classical
  let A : Configuration Symbol → List (S × Term Symbol) := fun E => literalsOn S E.out
  let B : Configuration Symbol → Clause Symbol := fun E => E.out.filter fun x => !isOn S x
  have hB : ∀ E a, Item.literal a ∈ B E → a.symbol ∉ S := by
    intro E a ha hs
    have := (List.mem_filter.1 ha).2
    simp [isOn, hs] at this
  have hhead : ∀ (E : Configuration Symbol) (a : Literal Symbol), Item.literal a ∈ E.out →
      (a.sign, a.symbol) ∈ E.heads := by
    intro E a ha
    rw [← Configuration.mk_out E, Configuration.heads_mk]
    exact ⟨_, ha, rfl⟩
  have hnf : ∀ E, σ E ≠ 0 →
      Configuration.mk ((A E).map (signedLiteral S sgn) ++ B E) = E := by
    intro E hE
    have hp : ((A E).map (signedLiteral S sgn) ++ B E).Perm E.out := by
      rw [map_literalsOn fun a ha hs => hS E hE _ (hhead E a ha) hs]
      exact List.filter_append_perm _ _
    rw [mk_eq_mk_of_perm hp, Configuration.mk_out]
  have hrel : ∀ E, σ E ≠ 0 → Configuration.mk
      ((A E).map (fun q => .literal ⟨sgn q.1.1, ρ q.1.1, q.2⟩) ++ B E) = E.relabel ρ := by
    intro E hE
    have hBfix : relabelClause ρ (B E) = B E := by
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
      cases x with
      | term t => rfl
      | literal a =>
        have hx' := List.mem_filter.1 hx
        have hns : a.symbol ∉ S := fun hs => by simp [isOn, hs] at hx'
        show Item.literal { a with symbol := ρ a.symbol } = Item.literal a
        rw [hfix E hE _ (hhead E a hx'.1) hns]
    have h : (A E).map (fun q => .literal ⟨sgn q.1.1, ρ q.1.1, q.2⟩) ++ B E =
        relabelClause ρ ((A E).map (signedLiteral S sgn) ++ B E) := by
      rw [relabelClause, List.map_append, List.map_map, ← relabelClause, hBfix]
      rfl
    rw [h, ← Configuration.relabel_mk, hnf E hE]
  let P : Programme Symbol (Configuration Symbol) :=
    ⟨fun E => (A E).map (signedLiteral S sgn) ++ B E, σ⟩
  have hPσ : P.series = σ := by
    funext D
    refine (tsum_subtype {E | Configuration.mk (P.clause E) = D} σ).trans ?_
    calc ∑' E, {E | Configuration.mk (P.clause E) = D}.indicator σ E
        = ∑' E, if E = D then σ E else 0 := tsum_congr fun E => by
          by_cases hE : σ E = 0
          · by_cases hD : E = D
            · subst hD
              simp [Set.indicator_apply, hE]
            · simp [Set.indicator_apply, hE, hD]
          · have h := hnf E hE
            by_cases hD : E = D
            · subst hD
              rw [Set.indicator_of_mem (by exact h)]
              simp
            · rw [Set.indicator_of_notMem (by exact fun h' => hD (h.symm.trans h'))]
              simp [hD]
      _ = σ D := tsum_ite_eq D σ
  have hpres : (P.sum (wiresProgramme S sgn ρ)).Presents (σ + Series.wires S sgn ρ) := by
    have h1 : (⟨(P.sum (wiresProgramme S sgn ρ)).clause ∘ Sum.inl,
        (P.sum (wiresProgramme S sgn ρ)).weight ∘ Sum.inl⟩ :
          Programme Symbol (Configuration Symbol)).series = σ := hPσ
    have h2 : (⟨(P.sum (wiresProgramme S sgn ρ)).clause ∘ Sum.inr,
        (P.sum (wiresProgramme S sgn ρ)).weight ∘ Sum.inr⟩ : Programme Symbol S).series =
          Series.wires S sgn ρ := rfl
    rw [Programme.Presents, Programme.series_sumIndex, h1, h2]
  funext D
  rw [← hpres.execution_eq, execution_sum_wires (A := A) (B := B) hB hρ σ D]
  refine (tsum_subtype {E | Configuration.mk
    ((A E).map (fun q => .literal ⟨sgn q.1.1, ρ q.1.1, q.2⟩) ++ B E) = D} σ).trans
    ((tsum_congr fun E => ?_).trans (tsum_subtype {E | E.relabel ρ = D} σ).symm)
  by_cases hE : σ E = 0
  · simp [Set.indicator_apply, hE]
  · have h := hrel E hE
    by_cases hD : E.relabel ρ = D
    · rw [Set.indicator_of_mem (by exact h.trans hD), Set.indicator_of_mem (by exact hD)]
    · rw [Set.indicator_of_notMem (by exact fun h' => hD (h.symm.trans h')),
        Set.indicator_of_notMem (by exact hD)]

/-- **The identity law, along a bijection** (Paper III at 964c2c6a, Theorem 2.8 (LOG-008), the
paragraph *Identities*): `id_S ∘ f = (f + id_S)_S` is `f` relabelled. -/
theorem Series.execution_add_wires_relabel (e : Symbol ≃ Symbol) (σ : Series Symbol)
    (hS : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ∈ S → p.1 = sgn p.2)
    (hfix : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ∉ S → e p.2 = p.2)
    (hρ : ∀ a ∈ S, e a ∉ S) :
    (σ + Series.wires S sgn e).execution S = σ.relabel e := by
  rw [Series.execution_add_wires σ hS hfix hρ, Series.map_equiv]

end Identity

section Condition

variable {Symbol : Type u} [DecidableEq Symbol]

omit [DecidableEq Symbol] in
theorem mem_heads_mk_literal {x : Literal Symbol} {p : Sign × Symbol} :
    p ∈ (Configuration.mk [.literal x]).heads ↔ p = (x.sign, x.symbol) := by
  rw [Configuration.heads_mk]
  constructor
  · rintro ⟨y, hy, hp⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact (Option.some.inj hp).symm
  · rintro rfl
    exact ⟨_, List.mem_singleton_self _, rfl⟩

omit [DecidableEq Symbol] in
theorem Series.single_apply_ne_zero_iff {E D : Configuration Symbol} {w : ℝ≥0∞} (hw : w ≠ 0) :
    Series.single E w D ≠ 0 ↔ D = E := by
  classical
  unfold Series.single
  by_cases h : D = E <;> simp [h, hw]

omit [DecidableEq Symbol] in
/-- The image of the zero series is zero. -/
theorem Series.map_zero (ρ : Symbol → Symbol) : (0 : Series Symbol).map ρ = 0 := by
  funext D
  exact tsum_zero

/-- **Staging needs its condition on `R ∩ S` as well** (Paper III at 964c2c6a, Lemma 2.6
(LOG-006), rule (X2)): the condition cannot be weakened to "`τ` has no literal on `R \ S`".
Take `R = S = {a}`, `σ = [a⁺(t)]` and `τ` the wire `[a⁻(y), b⁺(y)]`, which has no literal on
`R \ S = ∅`. Then `(σ_R + τ)_S = 0`, while `(σ + τ)_{R ∪ S}` is `σ` relabelled, `[b⁺(t)]`, by
the identity law. -/
theorem staging_needs_condition_on_inter {a b : Symbol} (hab : b ≠ a) (t : Term Symbol) :
    ((Series.single (Configuration.mk [.literal ⟨.pos, a, t⟩]) 1).execution {a} +
        Series.wires {a} (fun _ => .pos) (fun _ => b)).execution {a} ≠
      (Series.single (Configuration.mk [.literal ⟨.pos, a, t⟩]) 1 +
        Series.wires {a} (fun _ => .pos) (fun _ => b)).execution ({a} ∪ {a}) := by
  set E₀ : Configuration Symbol := Configuration.mk [.literal ⟨.pos, a, t⟩]
  set σ : Series Symbol := Series.single E₀ 1
  have hσ : ∀ E, σ E ≠ 0 → E = E₀ := fun E h => (Series.single_apply_ne_zero_iff one_ne_zero).1 h
  have hhead : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p = (.pos, a) := by
    intro E hE p hp
    rw [hσ E hE] at hp
    exact mem_heads_mk_literal.1 hp
  have hρ : ∀ x ∈ ({a} : Set Symbol), (fun _ => b) x ∉ ({a} : Set Symbol) :=
    fun _ _ h => hab h
  have hwires : ∀ τ : Series Symbol,
      (∀ E, τ E ≠ 0 → ∀ p ∈ E.heads, p = (.pos, a)) →
        (τ + Series.wires {a} (fun _ => .pos) (fun _ => b)).execution {a} =
          τ.map fun _ => b := by
    intro τ hτ
    refine Series.execution_add_wires τ (fun E hE p hp _ => ?_) (fun E hE p hp hn => ?_) hρ
    · rw [hτ E hE p hp]
    · exact (hn (by rw [hτ E hE p hp]; rfl)).elim
  have hzero : σ.execution {a} = 0 := by
    rw [Series.execution_eq_literalFree (fun E hE p hp => by rw [hhead E hE p hp]; rfl)
      (fun E E' hE hE' p hp p' hp' _ => by rw [hhead E hE p hp, hhead E' hE' p' hp'])]
    funext E
    by_cases hE : σ E = 0
    · simp [Series.literalFree, hE]
    · have hnf : ¬ E.Free Set.univ := fun h =>
        Configuration.free_iff_heads.1 h (.pos, a)
          (by rw [hσ E hE]; exact mem_heads_mk_literal.2 rfl) (Set.mem_univ a)
      simp [Series.literalFree, hnf]
  intro h
  rw [hzero, Set.union_self, hwires 0 (fun E hE => (hE rfl).elim), hwires σ hhead,
    Series.map_zero] at h
  have hD : (σ.map fun _ => b) (Configuration.mk [.literal ⟨.pos, b, t⟩]) ≠ 0 := by
    have hle : σ E₀ ≤ (σ.map fun _ => b) (Configuration.mk [.literal ⟨.pos, b, t⟩]) :=
      ENNReal.le_tsum (f := fun E : {E : Configuration Symbol //
        E.relabel (fun _ => b) = Configuration.mk [.literal ⟨.pos, b, t⟩]} => σ E.1) ⟨E₀, rfl⟩
    have h1 : σ E₀ = 1 := by simp [σ, Series.single]
    rw [h1] at hle
    exact (lt_of_lt_of_le zero_lt_one hle).ne'
  exact hD (congrFun h _).symm

end Condition

end Contraction.AtOne
