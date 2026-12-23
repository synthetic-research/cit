import TranscendentalSyntaxMathlib.Lists.AtOne.Identity
import TranscendentalSyntaxMathlib.Lists.AtOne.Presentation

/-!
# Cappings at 1

Paper III (Logic) at main 1bc4e5e9, Lemma 5.12 (LOG-057, *Cappings*): let each clause of a series
`τ` have exactly one literal on a set of symbols `A`, and let the literals of a series `σ` on `A`
have, for each symbol, one sign, and those of `τ` the other. Then `(σ + τ)_A` is the sum, over the
clauses `E` of `σ` and their choices of caps `κ` whose caps match the symbols of their hub literals and whose capping is solvable, of
`σ(E) ∏ τ(κ(k))` times the residual of the capping. When the argument of the literal on `A` of each
clause of `τ` is a variable that occurs nowhere else in it, every symbol-matching capping is solvable, and its
residual is `E` and the caps without their literals on `A`.

* **Caps and cappings** (`capLiteral`, `cappedClause`, `capping`). The lists of the first programme
  have their literals on `A` first, with the signs `sgn` (`L i`), then `B i`; a cap `j` has its one
  literal on `A` first, with the opposite sign (`c j`), then `C j`. The capping of an index `i` and
  a choice of caps `κ` has one instance of `i` and one of `κ k` for each literal `k` of `L i`,
  joined at it. A capping is solvable exactly when one substitution equates the argument of each
  literal with that of its cap (`solvable_capping_iff`); a solvable capping whose caps have the
  symbols of their literals is accepted on `A` under closure (`accepted_capping`).
* **The shape of accepted interactions** (`linked_capped`, `exists_hub_capped`,
  `exists_instanceIso_capping`). By the signs, every link joins a literal of a list to the literal
  of a cap. A cap has one literal on `A`, so at most one link, and completeness asks for it; so a
  connected interaction has one instance of a list, the *hub*, every other instance is a cap
  linked to it, and completeness links each literal of the hub on `A`. Every accepted interaction
  is isomorphic to the capping of its hub and of the choice of caps that its links define.
* **Classes and weights** (`instanceIso_capping_apply`, `eq_of_instanceIso_capping`,
  `autCard_capping`, `groupoidWeight_capping`). An isomorphism between cappings fixes every
  instance, so isomorphic cappings have the same index and the same choice; the only automorphism
  of a capping is the identity, and its weight is `w(i) ∏ w'(κ(k))`.
* **Cappings** (`execution_sum_caps` for programmes, `Series.execution_add_caps_of_presents` for
  series that programmes of this shape present, `Series.execution_add_caps` for all series as in
  the paper). The classes are the symbol-matching solvable choices of caps; the residual items must be free of literals on `A`. In the last form the clauses of `σ`
  are the configurations of nonzero weight and the caps of `τ` its configurations of nonzero
  weight with one literal on `A` (`Series.Cap`), each read in its fixed list with its literals on
  `A` first (`literalsOn`, `offList`). The residual of a capping is its list and its caps without
  their literals on `A`, renamed apart, under a principal unifier (`mk_resolvent_capping`).
* **Variable caps** (`solvable_capping_of_var`, `mk_resolvent_capping_of_var`,
  `Series.execution_add_caps_of_var`). When the argument of the literal on `A` of each cap is a
  variable, every symbol-matching capping is solvable, whether or not the variable occurs elsewhere in the cap.
  When it occurs nowhere else, the residual of the capping of `i` and `κ` is
  `[B i] · ∏ [C (κ k)]`, the product of the configurations of the list and of the caps without
  their literals on `A`.
* **Paper III's example** (`execution_examplePoint_add_exampleTest`, `example_outcome_ne_roots`),
  at main 1bc4e5e9, Section 3.2, the paragraph "The correspondence has limits" after
  Proposition 3.3 (LOG-016): `u = [a⁺(y), r(y)]` against `x = [a⁻(c₀)]` gives the single clause
  `[r(c₀)]`, with the weight `1`, which is not the product `[r(y)]` of the plain terms of `u` and
  `x`. This is the pair on which Theorem D(1), being placed in Paper III Section 3.3, shows that no
  encoding realising `⊥^rts` at a focus is a functor; `Contraction.Logic.RootsData.map_comp_ne`
  takes this outcome and these roots as hypotheses.

The proofs follow those of the identity law (`Lists/AtOne/Identity.lean`), whose wires are caps
whose variable argument occurs again in the wire.

Core declarations used: `Interaction.Accepted`, `Interaction.Admissible`, `Interaction.Reaches`,
`Interaction.Linked`, `Interaction.endpoints`, `Interaction.mem_endpoints`,
`Interaction.item_eq_some`, `Interaction.literal_eq_some`, `Interaction.unlinked`,
`Interaction.unlinked_nodup`, `Interaction.mem_unlinked`, `Interaction.mem_occurrences_iff`,
`Interaction.equations`, `Interaction.resolventWith`, `Interaction.resolventWith_variant`,
`Interaction.unifier_principal`, `Interaction.solvable_iff_unifier`, `Interaction.Iso.solvable`,
`FiniteUnification.Principal`, `slot`, `slot_inj`, `Term.subst_rename`, `Term.subst_congr`,
`Clause.mem_vars`, `Execution.mk_eq_mk_iff`. Package declarations used: `InstanceIso`,
`InstanceIso.toIso`, `InstanceIso.autCard`, `isomorphic_iff_nonempty_instanceIso`,
`linksAtInstances_of_admissible`, `groupoidWeight`, `interactionWeight`, `Programme.execution`,
`Programme.residual_mk`, `Programme.classWeight_mk`, `Programme.series_sumIndex`,
`Presents.execution_eq`, `Series.clauseProgramme_presents`, `Series.single`, `exists_perm_extend`,
`Configuration.mk_map_rename`, `Configuration.mk_mul_mk_of_apart`, and from the identity law
`signedLiteral`, `literalsOn`, `isOn`, `map_literalsOn`, `eq_of_linked_of_linked`,
`exists_linked_of_adjacent`, `exists_linked_of_mem_endpoints`, `filterMap_range_getElem?`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax GroundSemantics FiniteUnification
open scoped ENNReal

universe u

/-! ## Caps and cappings -/

section Caps

variable {Symbol : Type u} (A : Set Symbol) (sgn : Symbol → Sign)

/-- The literal `a^∓(t)` of a cap, for a symbol `a` of `A`: its sign is opposite to `sgn a`. -/
def capLiteral (q : A × Term Symbol) : Item Symbol :=
  .literal ⟨(sgn q.1.1).flip, q.1.1, q.2⟩

variable {I J : Type u} (L : I → List (A × Term Symbol)) (B : I → Clause Symbol)
  (c : J → A × Term Symbol) (C : J → Clause Symbol)

/-- The lists of the two programmes: the list of each index `i` of the first has its literals on
`A` first, with the signs `sgn` (`L i`), then `B i`; the list of each index `j` of the second, a
*cap*, has one literal on `A` first, with the opposite sign (`c j`), then `C j`. -/
def cappedClause : I ⊕ J → Clause Symbol :=
  Sum.elim (fun i => (L i).map (signedLiteral A sgn) ++ B i) fun j => capLiteral A sgn (c j) :: C j

/-- The *capping* of an index `i` and a choice of caps `κ`: one instance of `i`, then one
instance of `κ k` for each literal `k` of `L i`, the `k`-th joined to the `k`-th literal by its
own literal on `A`. -/
def capping {A : Set Symbol} (L : I → List (A × Term Symbol)) (i : I)
    (κ : Fin (L i).length → J) : Interaction (I ⊕ J) :=
  ⟨.inl i :: List.ofFn (fun k => .inr (κ k)),
    (List.range (L i).length).map fun j => (⟨0, j⟩, ⟨j + 1, 0⟩)⟩

variable {A sgn L B c C}

section Capping

variable (i : I) (κ : Fin (L i).length → J)

theorem capping_length : (capping L i κ).instances.length = (L i).length + 1 := by
  simp [capping]

theorem mem_capping_links {l : Link} :
    l ∈ (capping L i κ).links ↔ ∃ j < (L i).length, l = (⟨0, j⟩, ⟨j + 1, 0⟩) := by
  simp only [capping, List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩

theorem instances_capping_zero : (capping L i κ).instances[0]? = some (.inl i) := rfl

theorem instances_capping_succ {j : ℕ} (hj : j < (L i).length) :
    (capping L i κ).instances[j + 1]? = some (.inr (κ ⟨j, hj⟩)) := by
  simp [capping, hj]

theorem instances_capping_succ_of_le {j : ℕ} (hj : (L i).length ≤ j) :
    (capping L i κ).instances[j + 1]? = none := by
  simp only [capping, List.getElem?_cons_succ, List.getElem?_ofFn]
  exact dite_eq_right_iff.2 fun h => absurd h (by omega)

theorem item_capping_zero (k : ℕ) :
    (capping L i κ).item (cappedClause A sgn L B c C) ⟨0, k⟩ =
      ((L i).map (signedLiteral A sgn) ++ B i)[k]? := by
  simp [Interaction.item, capping, cappedClause]

theorem item_capping_of_lt {j : ℕ} (hj : j < (L i).length) :
    (capping L i κ).item (cappedClause A sgn L B c C) ⟨0, j⟩ =
      some (signedLiteral A sgn (L i)[j]) := by
  rw [item_capping_zero, List.getElem?_append_left (by simpa using hj),
    List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

theorem item_capping_add (k : ℕ) :
    (capping L i κ).item (cappedClause A sgn L B c C) ⟨0, (L i).length + k⟩ = (B i)[k]? := by
  rw [item_capping_zero, List.getElem?_append_right (by simp)]
  simp

theorem item_capping_cap {j : ℕ} (hj : j < (L i).length) (k : ℕ) :
    (capping L i κ).item (cappedClause A sgn L B c C) ⟨j + 1, k⟩ =
      (capLiteral A sgn (c (κ ⟨j, hj⟩)) :: C (κ ⟨j, hj⟩))[k]? := by
  simp only [Interaction.item, instances_capping_succ i κ hj, Option.bind_some]
  rfl

theorem item_capping_succ_of_le {j : ℕ} (hj : (L i).length ≤ j) (k : ℕ) :
    (capping L i κ).item (cappedClause A sgn L B c C) ⟨j + 1, k⟩ = none := by
  simp only [Interaction.item, instances_capping_succ_of_le i κ hj, Option.bind_none]

theorem argument_capping_zero {j : ℕ} (hj : j < (L i).length) :
    (capping L i κ).argument (cappedClause A sgn L B c C) ⟨0, j⟩ =
      some ((L i)[j].2.rename (slot 0)) := by
  simp only [Interaction.argument, Interaction.literal, item_capping_of_lt i κ hj]
  rfl

theorem argument_capping_succ {j : ℕ} (hj : j < (L i).length) :
    (capping L i κ).argument (cappedClause A sgn L B c C) ⟨j + 1, 0⟩ =
      some ((c (κ ⟨j, hj⟩)).2.rename (slot (j + 1))) := by
  simp only [Interaction.argument, Interaction.literal, item_capping_cap i κ hj]
  rfl

theorem mem_capping_equations {e : Equation Symbol} :
    e ∈ (capping L i κ).equations (cappedClause A sgn L B c C) ↔
      ∃ j, ∃ hj : j < (L i).length,
        e = ((L i)[j].2.rename (slot 0), (c (κ ⟨j, hj⟩)).2.rename (slot (j + 1))) := by
  rw [Interaction.equations, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, he⟩
    obtain ⟨j, hj, rfl⟩ := (mem_capping_links i κ).1 hl
    rw [argument_capping_zero i κ hj, argument_capping_succ i κ hj] at he
    exact ⟨j, hj, (Option.some.inj he).symm⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨_, (mem_capping_links i κ).2 ⟨j, hj, rfl⟩, ?_⟩
    simp only
    rw [argument_capping_zero i κ hj, argument_capping_succ i κ hj]

/-- **A capping is solvable** exactly when one substitution equates, at each literal of `L i`,
its argument with that of its cap, each renamed by its instance. -/
theorem solvable_capping_iff :
    (capping L i κ).Solvable (cappedClause A sgn L B c C) ↔
      ∃ μ : ℕ → Term Symbol, ∀ (j : ℕ) (hj : j < (L i).length),
        ((L i)[j].2.rename (slot 0)).subst μ =
          ((c (κ ⟨j, hj⟩)).2.rename (slot (j + 1))).subst μ := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, fun j hj => hμ _ ((mem_capping_equations i κ).2 ⟨j, hj, rfl⟩)⟩
  · rintro ⟨μ, hμ⟩
    refine ⟨μ, fun e he => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (mem_capping_equations i κ).1 he
    exact hμ j hj

theorem mem_capping_endpoints {o : Occurrence} :
    o ∈ (capping L i κ).endpoints ↔
      (o.inst = 0 ∧ o.pos < (L i).length) ∨ ∃ j < (L i).length, o.inst = j + 1 ∧ o.pos = 0 := by
  rw [Interaction.mem_endpoints]
  constructor
  · rintro ⟨l, hl, ho⟩
    obtain ⟨j, hj, rfl⟩ := (mem_capping_links i κ).1 hl
    rcases ho with rfl | rfl
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr ⟨j, hj, rfl, rfl⟩
  · obtain ⟨n, k⟩ := o
    rintro (⟨h0, hk⟩ | ⟨j, hj, h1, h2⟩)
    · simp only at h0 hk
      subst h0
      exact ⟨_, (mem_capping_links i κ).2 ⟨k, hk, rfl⟩, Or.inl rfl⟩
    · simp only at h1 h2
      subst h1 h2
      exact ⟨_, (mem_capping_links i κ).2 ⟨j, hj, rfl⟩, Or.inr rfl⟩

/-- **A solvable capping is accepted** on `A` under closure, when each cap has the symbol of its
literal and the lists `B i` and `C j` have no literal on `A`. -/
theorem accepted_capping (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ A)
    (hC : ∀ j a, Item.literal a ∈ C j → a.symbol ∉ A)
    (hκ : ∀ k, (c (κ k)).1 = ((L i).get k).1)
    (hs : (capping L i κ).Solvable (cappedClause A sgn L B c C)) :
    (capping L i κ).Accepted (cappedClause A sgn L B c C) (· ∈ A) .closed where
  admissible :=
    { nonempty := List.cons_ne_nil _ _
      complementary := fun l hl => by
        obtain ⟨j, hj, rfl⟩ := (mem_capping_links i κ).1 hl
        obtain ⟨μ, hμ⟩ := (solvable_capping_iff i κ).1 hs
        have hsym : (c (κ ⟨j, hj⟩)).1 = (L i)[j].1 := hκ ⟨j, hj⟩
        refine ⟨⟨sgn (L i)[j].1.1, (L i)[j].1.1, (L i)[j].2⟩,
          ⟨(sgn (c (κ ⟨j, hj⟩)).1.1).flip, (c (κ ⟨j, hj⟩)).1.1, (c (κ ⟨j, hj⟩)).2⟩, ?_, ?_,
          (L i)[j].1.2, fun h => ?_, by rw [hsym], fun x => μ (slot 0 x),
          fun x => μ (slot (j + 1) x), ?_⟩
        · simp only [Interaction.literal, item_capping_of_lt i κ hj]
          rfl
        · simp only [Interaction.literal, item_capping_cap i κ hj]
          rfl
        · rw [hsym] at h
          exact Sign.flip_ne _ h.symm
        · have := hμ j hj
          rwa [Term.subst_rename, Term.subst_rename] at this
      disjoint := by
        simp only [Interaction.endpoints, capping, List.flatMap_map]
        refine List.nodup_flatMap.2 ⟨fun j _ => by simp, ?_⟩
        refine List.nodup_range.imp fun {j j'} hne o h1 h2 => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
          simp only [Occurrence.mk.injEq] at h <;> omega
      connected := fun n hn => by
        rw [capping_length] at hn
        cases n with
        | zero => exact .refl 0
        | succ j =>
          exact .tail (.refl 0) ⟨_, (mem_capping_links i κ).2 ⟨j, by omega, rfl⟩,
            Or.inl ⟨rfl, rfl⟩⟩ }
  solvable := hs
  complete := fun o a ha hR => by
    have hR' : a.symbol ∈ A := hR
    rw [mem_capping_endpoints]
    obtain ⟨n, k⟩ := o
    have hx := Interaction.literal_eq_some.1 ha
    cases n with
    | zero =>
      by_cases hk : k < (L i).length
      · exact Or.inl ⟨rfl, hk⟩
      · exfalso
        obtain ⟨k', rfl⟩ : ∃ k', k = (L i).length + k' := ⟨k - (L i).length, by omega⟩
        rw [item_capping_add] at hx
        exact hB i a (List.mem_of_getElem? hx) hR'
    | succ j =>
      by_cases hj : j < (L i).length
      · rw [item_capping_cap i κ hj] at hx
        match k, hx with
        | 0, _ => exact Or.inr ⟨j, hj, rfl, rfl⟩
        | k + 1, hx =>
          exfalso
          rw [List.getElem?_cons_succ] at hx
          exact hC _ a (List.mem_of_getElem? hx) hR'
      · rw [item_capping_succ_of_le i κ (by omega)] at hx
        simp at hx

end Capping

/-! ## The shape of accepted interactions -/

section Shape

variable {δ : Interaction (I ⊕ J)}

/-- A literal on `A` at an occurrence is a literal of some `L i`, with its sign, or the literal
of a cap. -/
theorem literal_capped_cases (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ A)
    (hC : ∀ j a, Item.literal a ∈ C j → a.symbol ∉ A) {o : Occurrence} {a : Literal Symbol}
    (ha : δ.literal (cappedClause A sgn L B c C) o = some a) (hA : a.symbol ∈ A) :
    (∃ i, δ.instances[o.inst]? = some (.inl i) ∧ ∃ h : o.pos < (L i).length,
        a = ⟨sgn (L i)[o.pos].1.1, (L i)[o.pos].1.1, (L i)[o.pos].2⟩) ∨
      ∃ j, δ.instances[o.inst]? = some (.inr j) ∧ o.pos = 0 ∧
        a = ⟨(sgn (c j).1.1).flip, (c j).1.1, (c j).2⟩ := by
  obtain ⟨x, hx, hk⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
  cases x with
  | inl i =>
    refine Or.inl ⟨i, hx, ?_⟩
    simp only [cappedClause, Sum.elim_inl] at hk
    by_cases hp : o.pos < (L i).length
    · refine ⟨hp, ?_⟩
      rw [List.getElem?_append_left (by simpa using hp), List.getElem?_map,
        List.getElem?_eq_getElem hp] at hk
      simp only [Option.map_some, Option.some.injEq, signedLiteral, Item.literal.injEq] at hk
      exact hk.symm
    · rw [List.getElem?_append_right (by simpa using hp)] at hk
      exact absurd hA (hB i a (List.mem_of_getElem? hk))
  | inr j =>
    refine Or.inr ⟨j, hx, ?_⟩
    simp only [cappedClause, Sum.elim_inr] at hk
    match h : o.pos, hk with
    | 0, hk =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, capLiteral,
        Item.literal.injEq] at hk
      exact ⟨rfl, hk.symm⟩
    | k + 1, hk =>
      rw [List.getElem?_cons_succ] at hk
      exact absurd hA (hC j a (List.mem_of_getElem? hk))

/-- **Every link joins a literal of a list to the literal of a cap with the same symbol.** -/
theorem linked_capped (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ A)
    (hC : ∀ j a, Item.literal a ∈ C j → a.symbol ∉ A)
    (hδ : δ.Admissible (cappedClause A sgn L B c C) (· ∈ A)) {o o' : Occurrence}
    (h : δ.Linked o o') :
    ∃ (p q : ℕ) (i : I) (j : J) (k : ℕ), δ.instances[p]? = some (.inl i) ∧
      δ.instances[q]? = some (.inr j) ∧ ∃ hk : k < (L i).length, (c j).1 = (L i)[k].1 ∧
        ((o = ⟨p, k⟩ ∧ o' = ⟨q, 0⟩) ∨ (o = ⟨q, 0⟩ ∧ o' = ⟨p, k⟩)) := by
  have key : ∀ l ∈ δ.links, ∃ (p q : ℕ) (i : I) (j : J) (k : ℕ),
      δ.instances[p]? = some (.inl i) ∧ δ.instances[q]? = some (.inr j) ∧
      ∃ hk : k < (L i).length, (c j).1 = (L i)[k].1 ∧
        ((l.1 = ⟨p, k⟩ ∧ l.2 = ⟨q, 0⟩) ∨ (l.1 = ⟨q, 0⟩ ∧ l.2 = ⟨p, k⟩)) := by
    intro l hl
    obtain ⟨a, b, ha, hb, hA, hs, hsym, -⟩ := hδ.complementary l hl
    have hA' : b.symbol ∈ A := hsym ▸ hA
    rcases literal_capped_cases hB hC ha hA with ⟨i, hi, hk, rfl⟩ | ⟨j, hj, h0, rfl⟩ <;>
      rcases literal_capped_cases hB hC hb hA' with ⟨i', hi', hk', rfl⟩ | ⟨j', hj', h0', rfl⟩
    · exact absurd (by rw [show (L i)[l.1.pos].1.1 = (L i')[l.2.pos].1.1 from hsym]) hs
    · refine ⟨l.1.inst, l.2.inst, i, j', l.1.pos, hi, hj', hk, Subtype.ext hsym.symm,
        Or.inl ⟨rfl, ?_⟩⟩
      rw [← h0']
    · refine ⟨l.2.inst, l.1.inst, i', j, l.2.pos, hi', hj, hk', Subtype.ext hsym,
        Or.inr ⟨?_, rfl⟩⟩
      rw [← h0]
    · exact absurd (by simp only at hsym; rw [hsym]) hs
  rcases h with h | h
  · exact key _ h
  · obtain ⟨p, q, i, j, k, hp, hq, hk, hkj, hl⟩ := key _ h
    exact ⟨p, q, i, j, k, hp, hq, hk, hkj, hl.symm.imp And.symm And.symm⟩

/-- The literal of a cap is linked to a literal of a list. -/
theorem exists_linked_of_cap (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ A)
    (hC : ∀ j a, Item.literal a ∈ C j → a.symbol ∉ A)
    (hδ : δ.Accepted (cappedClause A sgn L B c C) (· ∈ A) .closed)
    {q : ℕ} {j : J} (hq : δ.instances[q]? = some (.inr j)) :
    ∃ (p : ℕ) (i : I) (k : ℕ), δ.instances[p]? = some (.inl i) ∧ δ.Linked ⟨p, k⟩ ⟨q, 0⟩ := by
  have hlit : δ.literal (cappedClause A sgn L B c C) ⟨q, 0⟩ =
      some ⟨(sgn (c j).1.1).flip, (c j).1.1, (c j).2⟩ :=
    Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨_, hq, rfl⟩)
  obtain ⟨l, hl, ho⟩ := Interaction.mem_endpoints.1 (hδ.complete ⟨q, 0⟩ _ hlit (c j).1.2)
  obtain ⟨p, q', i, j', k, hp, hq', -, -, hshape⟩ :=
    linked_capped hB hC hδ.admissible (linked_of_mem_links hl)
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
cap whose literal is linked to it. -/
theorem exists_hub_capped (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ A)
    (hC : ∀ j a, Item.literal a ∈ C j → a.symbol ∉ A)
    (hδ : δ.Accepted (cappedClause A sgn L B c C) (· ∈ A) .closed) :
    ∃ (p : ℕ) (i : I), δ.instances[p]? = some (.inl i) ∧
      ∀ x < δ.instances.length, x ≠ p →
        ∃ j, δ.instances[x]? = some (.inr j) ∧ ∃ k, δ.Linked ⟨p, k⟩ ⟨x, 0⟩ := by
  obtain ⟨y, hy⟩ : ∃ y, δ.instances[0]? = some y := by
    cases h : δ.instances with
    | nil => exact absurd h hδ.admissible.nonempty
    | cons y _ => exact ⟨y, rfl⟩
  obtain ⟨p, i, hp, h0⟩ : ∃ (p : ℕ) (i : I), δ.instances[p]? = some (.inl i) ∧
      (0 = p ∨ ∃ j, δ.instances[0]? = some (.inr j) ∧ ∃ k, δ.Linked ⟨p, k⟩ ⟨0, 0⟩) := by
    cases y with
    | inl i => exact ⟨0, i, hy, Or.inl rfl⟩
    | inr j =>
      obtain ⟨p, i, k, hp, hl⟩ := exists_linked_of_cap hB hC hδ hy
      exact ⟨p, i, hp, Or.inr ⟨j, hy, k, hl⟩⟩
  have key : ∀ a x, δ.Reaches a x → a = 0 → x = p ∨
      ∃ j, δ.instances[x]? = some (.inr j) ∧ ∃ k, δ.Linked ⟨p, k⟩ ⟨x, 0⟩ := by
    intro a x hr
    induction hr with
    | refl =>
      rintro rfl
      exact h0
    | @tail m z _ hadj ih =>
      intro ha
      obtain ⟨a', b', hl⟩ := exists_linked_of_adjacent hadj
      obtain ⟨p', q, i', j, k, hp', hq, -, -, hshape⟩ := linked_capped hB hC hδ.admissible hl
      rcases ih ha with rfl | ⟨j₀, hm, k₀, hl₀⟩ <;>
        rcases hshape with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Occurrence.mk.injEq] at h1 h2
      · obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        exact Or.inr ⟨j, hq, a', hl⟩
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

/-- **An accepted interaction is isomorphic to a capping**: that of its hub and of the caps its
links choose. -/
theorem exists_instanceIso_capping (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ A)
    (hC : ∀ j a, Item.literal a ∈ C j → a.symbol ∉ A)
    (hδ : δ.Accepted (cappedClause A sgn L B c C) (· ∈ A) .closed) :
    ∃ (i : I) (κ : Fin (L i).length → J), (∀ k, (c (κ k)).1 = ((L i).get k).1) ∧
      Nonempty (InstanceIso δ (capping L i κ)) := by
  obtain ⟨p, i, hp, hcap⟩ := exists_hub_capped hB hC hδ
  have hnd := hδ.admissible.disjoint
  have hpn : p < δ.instances.length := (List.getElem?_eq_some_iff.1 hp).1
  -- the cap at `x` is linked to the literal `k` of the hub, with `k < |L i|`
  have hs : ∀ x k, δ.Linked ⟨p, k⟩ ⟨x, 0⟩ →
      ∃ j, δ.instances[x]? = some (.inr j) ∧ ∃ hk : k < (L i).length, (c j).1 = (L i)[k].1 := by
    intro x k hl
    obtain ⟨p', q, i', j, kk, hp', hq, hkk, hkj, hshape⟩ := linked_capped hB hC hδ.admissible hl
    rcases hshape with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> simp only [Occurrence.mk.injEq] at h1
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [Occurrence.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rw [hp] at hp'
      obtain rfl : i = i' := by simpa using hp'
      exact ⟨j, hq, hkk, hkj⟩
    · rw [← h1.1, hp] at hq
      simp at hq
  -- every literal of the hub on `A` is linked to a cap
  have hc : ∀ k < (L i).length, ∃ x < δ.instances.length, x ≠ p ∧ δ.Linked ⟨p, k⟩ ⟨x, 0⟩ := by
    intro k hk
    have hlit : δ.literal (cappedClause A sgn L B c C) ⟨p, k⟩ =
        some ⟨sgn (L i)[k].1.1, (L i)[k].1.1, (L i)[k].2⟩ := by
      refine Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨_, hp, ?_⟩)
      simp only [cappedClause, Sum.elim_inl]
      rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map,
        List.getElem?_eq_getElem hk]
      rfl
    obtain ⟨o', hl⟩ := exists_linked_of_mem_endpoints (hδ.complete _ _ hlit (L i)[k].1.2)
    obtain ⟨p', q, i', j, kk, hp', hq, -, -, hshape⟩ := linked_capped hB hC hδ.admissible hl
    rcases hshape with ⟨-, rfl⟩ | ⟨h1, -⟩
    · refine ⟨q, (List.getElem?_eq_some_iff.1 hq).1, fun h => ?_, hl⟩
      rw [h, hp] at hq
      simp at hq
    · simp only [Occurrence.mk.injEq] at h1
      rw [← h1.1, hp] at hq
      simp at hq
  -- the instance linked to the literal `k` of the hub, and its index
  let xOf : ℕ → ℕ := fun k => Classical.epsilon fun x => δ.Linked ⟨p, k⟩ ⟨x, 0⟩
  have hxOf : ∀ k < (L i).length, δ.Linked ⟨p, k⟩ ⟨xOf k, 0⟩ := fun k hk => by
    obtain ⟨x, -, -, hl⟩ := hc k hk
    exact Classical.epsilon_spec (⟨x, hl⟩ : ∃ x, δ.Linked ⟨p, k⟩ ⟨x, 0⟩)
  have hjOf : ∀ k : Fin (L i).length, ∃ j, δ.instances[xOf k]? = some (.inr j) ∧
      (c j).1 = ((L i).get k).1 := fun k => by
    obtain ⟨j, hj, hk', hjk⟩ := hs _ _ (hxOf k k.2)
    exact ⟨j, hj, by simpa using hjk⟩
  let κ : Fin (L i).length → J := fun k => Classical.choose (hjOf k)
  have hκx : ∀ k : Fin (L i).length, δ.instances[xOf k]? = some (.inr (κ k)) :=
    fun k => (Classical.choose_spec (hjOf k)).1
  refine ⟨i, κ, fun k => (Classical.choose_spec (hjOf k)).2, ?_⟩
  let kOf : ℕ → ℕ := fun x => Classical.epsilon fun k => δ.Linked ⟨p, k⟩ ⟨x, 0⟩
  have hk : ∀ x < δ.instances.length, x ≠ p → δ.Linked ⟨p, kOf x⟩ ⟨x, 0⟩ := by
    intro x hx hxp
    obtain ⟨-, -, k, hl⟩ := hcap x hx hxp
    exact Classical.epsilon_spec (⟨k, hl⟩ : ∃ k, δ.Linked ⟨p, k⟩ ⟨x, 0⟩)
  have hkOf : ∀ x k, x < δ.instances.length → x ≠ p → δ.Linked ⟨p, k⟩ ⟨x, 0⟩ → kOf x = k := by
    intro x k hx hxp hl
    have := eq_of_linked_of_linked hnd (hk x hx hxp).symm hl.symm
    simp only [Occurrence.mk.injEq] at this
    exact this.2
  have hlt : ∀ x < δ.instances.length, x ≠ p → kOf x < (L i).length := by
    intro x hx hxp
    obtain ⟨-, -, h, -⟩ := hs x _ (hk x hx hxp)
    exact h
  have hxk : ∀ x < δ.instances.length, x ≠ p → xOf (kOf x) = x := by
    intro x hx hxp
    have := eq_of_linked_of_linked hnd (hxOf _ (hlt x hx hxp)) (hk x hx hxp)
    simp only [Occurrence.mk.injEq] at this
    exact this.1
  let φ : Fin δ.instances.length → Fin (capping L i κ).instances.length :=
    fun x => ⟨if (x : ℕ) = p then 0 else kOf x + 1, by
      rw [capping_length]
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
    rw [capping_length] at hy
    cases y with
    | zero => exact ⟨⟨p, hpn⟩, Fin.ext ((hφ0 _).2 rfl)⟩
    | succ j =>
      obtain ⟨x, hxn, hxp, hl⟩ := hc j (by omega)
      exact ⟨⟨x, hxn⟩, Fin.ext ((hφs _ j).2 ⟨hxp, hkOf x j hxn hxp hl⟩)⟩
  have hidx : ∀ x : Fin δ.instances.length,
      (capping L i κ).instances[(φ x : ℕ)]? = δ.instances[(x : ℕ)]? := by
    intro x
    by_cases hx : (x : ℕ) = p
    · rw [(hφ0 x).2 hx, hx, hp]
      rfl
    · rw [(hφs x (kOf x)).2 ⟨hx, rfl⟩, instances_capping_succ i κ (hlt x x.2 hx)]
      have := hκx ⟨kOf x, hlt x x.2 hx⟩
      simp only [hxk x x.2 hx] at this
      exact this.symm
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  refine ⟨⟨Equiv.ofBijective φ hbij, fun x => ?_, fun x y a b => ?_⟩⟩
  · show (capping L i κ).instances[φ x] = δ.instances[x]
    have := hidx x
    rw [List.getElem?_eq_getElem (φ x).2, List.getElem?_eq_getElem x.2] at this
    simpa using this
  · show δ.Linked _ _ ↔ (capping L i κ).Linked ⟨φ x, a⟩ ⟨φ y, b⟩
    constructor
    · intro h
      obtain ⟨p', q, i', j, kk, hp', hq, hkk, -, hshape⟩ := linked_capped hB hC hδ.admissible h
      have hp'p : p' = p := by
        by_contra hne
        obtain ⟨j', hj', -⟩ := hcap p' (List.getElem?_eq_some_iff.1 hp').1 hne
        rw [hp'] at hj'
        simp at hj'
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
        refine Or.inl ((mem_capping_links i κ).2 ⟨a, hkk, ?_⟩)
        rw [(hφ0 x).2 hx, (hφs y a).2 ⟨hyp, hky⟩]
      · obtain ⟨hx, rfl⟩ := h1
        obtain ⟨hy, rfl⟩ := h2
        have hxp : (x : ℕ) ≠ p' := fun h' => by
          rw [← hx, h', hp] at hq
          simp at hq
        have hkx := hkOf x b x.2 hxp (by rw [← hy]; exact h.symm)
        refine Or.inr ((mem_capping_links i κ).2 ⟨b, hkk, ?_⟩)
        rw [(hφ0 y).2 hy, (hφs x b).2 ⟨hxp, hkx⟩]
    · rintro (h | h) <;> obtain ⟨j, -, hj⟩ := (mem_capping_links i κ).1 h <;>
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

/-- An isomorphism between two cappings fixes every instance. -/
theorem instanceIso_capping_apply {i i' : I} {κ : Fin (L i).length → J}
    {κ' : Fin (L i').length → J} (f : InstanceIso (capping L i κ) (capping L i' κ'))
    (x : Fin (capping L i κ).instances.length) : (f.toEquiv x : ℕ) = x := by
  have h0 : 0 < (capping L i κ).instances.length := by
    rw [capping_length]
    omega
  have hf0 : (f.toEquiv ⟨0, h0⟩ : ℕ) = 0 := by
    have h := f.index_eq ⟨0, h0⟩
    have h' : (capping L i' κ').instances[(f.toEquiv ⟨0, h0⟩ : ℕ)]? = some (.inl i) := by
      rw [List.getElem?_eq_getElem (f.toEquiv ⟨0, h0⟩).2]
      simpa [capping] using h
    generalize (f.toEquiv ⟨0, h0⟩ : ℕ) = y at h'
    cases y with
    | zero => rfl
    | succ j =>
      by_cases hj : j < (L i').length
      · rw [instances_capping_succ i' κ' hj] at h'
        simp at h'
      · rw [instances_capping_succ_of_le i' κ' (by omega)] at h'
        simp at h'
  obtain ⟨x, hx⟩ := x
  cases x with
  | zero => exact hf0
  | succ j =>
    show (f.toEquiv ⟨j + 1, hx⟩ : ℕ) = j + 1
    have hj : j < (L i).length := by
      rw [capping_length] at hx
      omega
    have hl : (capping L i κ).Linked ⟨(⟨0, h0⟩ : Fin _), j⟩ ⟨(⟨j + 1, hx⟩ : Fin _), 0⟩ :=
      Or.inl ((mem_capping_links i κ).2 ⟨j, hj, rfl⟩)
    rcases (f.linked_iff _ _ _ _).1 hl with h | h <;>
      obtain ⟨j', -, hj'⟩ := (mem_capping_links i' κ').1 h <;>
      simp only [Prod.mk.injEq, Occurrence.mk.injEq, hf0] at hj'
    · omega
    · omega

/-- **Isomorphic cappings have the same index and the same choice of caps.** -/
theorem eq_of_instanceIso_capping {i i' : I} {κ : Fin (L i).length → J}
    {κ' : Fin (L i').length → J} (f : InstanceIso (capping L i κ) (capping L i' κ')) :
    (⟨i, κ⟩ : Σ i, Fin (L i).length → J) = ⟨i', κ'⟩ := by
  have h0 : 0 < (capping L i κ).instances.length := by
    rw [capping_length]
    omega
  have hi : i = i' := by
    have h := f.index_eq ⟨0, h0⟩
    have h' : (capping L i' κ').instances[(f.toEquiv ⟨0, h0⟩ : ℕ)]? = some (.inl i) := by
      rw [List.getElem?_eq_getElem (f.toEquiv ⟨0, h0⟩).2]
      simpa [capping] using h
    rw [instanceIso_capping_apply f] at h'
    simpa [capping] using h'.symm
  subst hi
  refine congrArg (Sigma.mk i) (funext fun k => ?_)
  have hk : (k : ℕ) + 1 < (capping L i κ).instances.length := by
    rw [capping_length]
    omega
  have h := f.index_eq ⟨k + 1, hk⟩
  have h' : (capping L i κ').instances[(f.toEquiv ⟨k + 1, hk⟩ : ℕ)]? =
      (capping L i κ).instances[(k : ℕ) + 1]? := by
    rw [List.getElem?_eq_getElem (f.toEquiv ⟨k + 1, hk⟩).2, List.getElem?_eq_getElem hk]
    exact congrArg some h
  rw [instanceIso_capping_apply f, instances_capping_succ i κ' k.2,
    instances_capping_succ i κ k.2] at h'
  simpa using h'.symm

/-- The only automorphism of a capping is the identity. -/
theorem autCard_capping (i : I) (κ : Fin (L i).length → J) :
    InstanceIso.autCard (capping L i κ) = 1 := by
  rw [InstanceIso.autCard, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun f g => InstanceIso.ext (Equiv.ext fun x => Fin.ext ?_)⟩,
    ⟨InstanceIso.refl _⟩⟩
  rw [instanceIso_capping_apply, instanceIso_capping_apply]

/-- **The weight of a capping** is the weight of its list times those of its caps. -/
theorem groupoidWeight_capping (w : I → ℝ≥0∞) (w' : J → ℝ≥0∞) (i : I)
    (κ : Fin (L i).length → J) :
    groupoidWeight (Sum.elim w w') (capping L i κ) = w i * ∏ k, w' (κ k) := by
  rw [groupoidWeight, autCard_capping, Nat.cast_one, div_one, interactionWeight]
  simp only [capping, List.map_cons, List.prod_cons, Sum.elim_inl, List.map_ofFn]
  rw [List.prod_ofFn]
  rfl

end Classes

/-! ## Executing against caps -/

section Execution

theorem linksAtInstances_capping (i : I) (κ : Fin (L i).length → J) :
    LinksAtInstances (capping L i κ) := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := (mem_capping_links i κ).1 hl
  rw [capping_length]
  exact ⟨Nat.succ_pos _, Nat.succ_lt_succ hj⟩

variable [DecidableEq Symbol]

/-- **Cappings, for programmes** (Paper III at main 1bc4e5e9, Lemma 5.12 (LOG-057)): a programme
whose lists have their literals on `A` first, with the signs `sgn`, executed on `A` with a
programme of caps, each with one literal on `A` of the opposite sign, gives at `D` the sum, over
the indices `i` and their symbol-matching choices of caps `κ` whose capping is solvable with the residual `D`, of
`w i * ∏ k, w' (κ k)`. The residual lists `B` and `C` are free of literals on `A`. -/
theorem execution_sum_caps (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ A)
    (hC : ∀ j a, Item.literal a ∈ C j → a.symbol ∉ A) (w : I → ℝ≥0∞) (w' : J → ℝ≥0∞)
    (D : Configuration Symbol) :
    ((⟨fun i => (L i).map (signedLiteral A sgn) ++ B i, w⟩ : Programme Symbol I).sum
        (⟨fun j => capLiteral A sgn (c j) :: C j, w'⟩ : Programme Symbol J)).execution A D =
      ∑' x : {x : Σ i, Fin (L i).length → J // (∀ k, (c (x.2 k)).1 = ((L x.1).get k).1) ∧
          (capping L x.1 x.2).Solvable (cappedClause A sgn L B c C) ∧
          Configuration.mk ((capping L x.1 x.2).resolvent (cappedClause A sgn L B c C)) = D},
        w x.1.1 * ∏ k, w' (x.1.2 k) := by
  set P := (⟨fun i => (L i).map (signedLiteral A sgn) ++ B i, w⟩ : Programme Symbol I).sum
    (⟨fun j => capLiteral A sgn (c j) :: C j, w'⟩ : Programme Symbol J) with hP
  let X := {x : Σ i, Fin (L i).length → J // (∀ k, (c (x.2 k)).1 = ((L x.1).get k).1) ∧
      (capping L x.1 x.2).Solvable (cappedClause A sgn L B c C)}
  have hacc : ∀ x : X, (capping L x.1.1 x.1.2).Accepted P.clause (· ∈ A) .closed :=
    fun x => accepted_capping x.1.1 x.1.2 hB hC x.2.1 x.2.2
  let g : X → Execution P.clause (· ∈ A) .closed := fun x =>
    Execution.mk P.clause _ .closed (capping L x.1.1 x.1.2) (hacc x)
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => Subtype.ext (eq_of_instanceIso_capping
      (InstanceIso.ofIso (Classical.choice ((Execution.mk_eq_mk_iff _ _).1 hxy)))), fun κ => ?_⟩
    induction κ using Quotient.inductionOn with
    | h δ =>
      obtain ⟨i, κ, hκ, ⟨f⟩⟩ := exists_instanceIso_capping hB hC δ.2
      have hs : (capping L i κ).Solvable (cappedClause A sgn L B c C) :=
        (f.toIso (linksAtInstances_of_admissible δ.2.admissible)
          (linksAtInstances_capping i κ)).solvable P.clause δ.2.solvable
      let x : X := ⟨⟨i, κ⟩, hκ, hs⟩
      obtain ⟨e⟩ := (isomorphic_iff_nonempty_instanceIso
        (linksAtInstances_of_admissible δ.2.admissible)
        (linksAtInstances_capping i κ)).2 ⟨f⟩
      exact ⟨x, Quotient.sound ⟨e.symm⟩⟩
  have hres : ∀ x : X, P.residual A (g x) =
      Configuration.mk ((capping L x.1.1 x.1.2).resolvent (cappedClause A sgn L B c C)) :=
    fun x => Programme.residual_mk (hacc x)
  have hwt : ∀ x : X, P.classWeight A (g x) = w x.1.1 * ∏ k, w' (x.1.2 k) :=
    fun x => (Programme.classWeight_mk (hacc x)).trans (groupoidWeight_capping w w' x.1.1 x.1.2)
  let e := (Equiv.ofBijective g hg).subtypeEquiv
    (p := fun x => Configuration.mk
      ((capping L x.1.1 x.1.2).resolvent (cappedClause A sgn L B c C)) = D)
    (q := fun κ => P.residual A κ = D) fun x => by rw [Equiv.ofBijective_apply, hres]
  let e' : {x : X // Configuration.mk
      ((capping L x.1.1 x.1.2).resolvent (cappedClause A sgn L B c C)) = D} ≃
      {x : Σ i, Fin (L i).length → J // (∀ k, (c (x.2 k)).1 = ((L x.1).get k).1) ∧
        (capping L x.1 x.2).Solvable (cappedClause A sgn L B c C) ∧
        Configuration.mk ((capping L x.1 x.2).resolvent (cappedClause A sgn L B c C)) = D} :=
    { toFun := fun x => ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc P.execution A D
      = ∑' κ : {κ // P.residual A κ = D}, P.classWeight A κ := rfl
    _ = ∑' x : {x : X // Configuration.mk
          ((capping L x.1.1 x.1.2).resolvent (cappedClause A sgn L B c C)) = D},
          P.classWeight A (e x) :=
        (e.tsum_eq fun κ => P.classWeight A κ.1).symm
    _ = ∑' x : {x : X // Configuration.mk
          ((capping L x.1.1 x.1.2).resolvent (cappedClause A sgn L B c C)) = D},
          w x.1.1.1 * ∏ k, w' (x.1.1.2 k) := tsum_congr fun x => hwt x.1
    _ = _ := e'.tsum_eq fun x => w x.1.1 * ∏ k, w' (x.1.2 k)

/-- **Cappings** (Paper III at main 1bc4e5e9, Lemma 5.12 (LOG-057)), for series presented by
programmes of this shape: `(σ + τ)_A` at `D` is the sum, over the presenting programme indices `i` and symbol-matching choices
of caps whose capping is solvable with the residual `D`, of `w i * ∏ k, w' (κ k)`. -/
theorem Series.execution_add_caps_of_presents {σ τ : Series Symbol} {w : I → ℝ≥0∞}
    {w' : J → ℝ≥0∞}
    (hσ : (⟨fun i => (L i).map (signedLiteral A sgn) ++ B i, w⟩ : Programme Symbol I).Presents σ)
    (hτ : (⟨fun j => capLiteral A sgn (c j) :: C j, w'⟩ : Programme Symbol J).Presents τ)
    (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ A)
    (hC : ∀ j a, Item.literal a ∈ C j → a.symbol ∉ A) (D : Configuration Symbol) :
    (σ + τ).execution A D =
      ∑' x : {x : Σ i, Fin (L i).length → J // (∀ k, (c (x.2 k)).1 = ((L x.1).get k).1) ∧
          (capping L x.1 x.2).Solvable (cappedClause A sgn L B c C) ∧
          Configuration.mk ((capping L x.1 x.2).resolvent (cappedClause A sgn L B c C)) = D},
        w x.1.1 * ∏ k, w' (x.1.2 k) := by
  have hpres : ((⟨fun i => (L i).map (signedLiteral A sgn) ++ B i, w⟩ : Programme Symbol I).sum
      (⟨fun j => capLiteral A sgn (c j) :: C j, w'⟩ : Programme Symbol J)).Presents (σ + τ) := by
    rw [Programme.Presents, Programme.series_sumIndex]
    exact congrArg₂ (· + ·) hσ hτ
  rw [← hpres.execution_eq, execution_sum_caps hB hC w w' D]

end Execution

/-! ## Caps with variable arguments -/

section Variables

/-- Renaming injectively keeps the configuration of a list. -/
theorem mk_map_rename_of_injective {f : ℕ → ℕ} (hf : Function.Injective f) (K : Clause Symbol) :
    Configuration.mk (K.map (Item.rename f)) = Configuration.mk K := by
  classical
  let S : Finset ℕ := (Clause.vars K).toFinset
  obtain ⟨σ, hσ, -⟩ := exists_perm_extend (S := S) (V := S ∪ S.image f) (f := f)
    Finset.subset_union_left
    (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem f hx)) hf.injOn
  rw [← Configuration.mk_map_rename σ K]
  congr 1
  refine List.map_congr_left fun x hx => Item.rename_congr fun y hy => (hσ y ?_).symm
  exact List.mem_toFinset.2 (Clause.mem_vars.2 ⟨x, hx, hy⟩)

theorem varOf_flatten_ofFn_rename_slot {n m x : ℕ} {F : Fin n → Clause Symbol}
    (h : VarOf x
      (List.ofFn fun k : Fin n => (F k).map (Item.rename (slot ((k : ℕ) + m)))).flatten) :
    ∃ (k : Fin n) (y : ℕ), slot ((k : ℕ) + m) y = x := by
  obtain ⟨e, he, hx⟩ := h
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hl
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 hel
  obtain ⟨y, -, hy⟩ := Item.mem_vars_rename.1 hx
  exact ⟨k, y, hy⟩

/-- Lists renamed by the slots `m, m + 1, …` and put end to end have, as configuration, the
product of their configurations. -/
theorem mk_flatten_ofFn_rename_slot : ∀ (n m : ℕ) (F : Fin n → Clause Symbol),
    Configuration.mk
        ((List.ofFn fun k : Fin n => (F k).map (Item.rename (slot ((k : ℕ) + m)))).flatten) =
      ∏ k, Configuration.mk (F k)
  | 0, m, F => by simp [Configuration.one_def]
  | n + 1, m, F => by
    rw [List.ofFn_succ, List.flatten_cons, Fin.prod_univ_succ]
    have h : (List.ofFn fun k : Fin n =>
        (F k.succ).map (Item.rename (slot ((k.succ : ℕ) + m)))) =
        List.ofFn fun k : Fin n => (F k.succ).map (Item.rename (slot ((k : ℕ) + (m + 1)))) := by
      congr 1
      funext k
      rw [Fin.val_succ, Nat.add_right_comm, Nat.add_assoc]
    have hap : Apart ((F 0).map (Item.rename (slot (((0 : Fin (n + 1)) : ℕ) + m))))
        (List.ofFn fun k : Fin n =>
          (F k.succ).map (Item.rename (slot ((k : ℕ) + (m + 1))))).flatten := by
      intro x hx hx'
      obtain ⟨y, -, rfl⟩ := varOf_map_rename.1 hx
      obtain ⟨k, y', hk⟩ := varOf_flatten_ofFn_rename_slot hx'
      have := (slot_inj.1 hk).1
      simp only [Fin.val_zero] at this
      omega
    rw [h, ← Configuration.mk_mul_mk_of_apart hap,
      mk_flatten_ofFn_rename_slot n (m + 1) fun k => F k.succ,
      mk_map_rename_of_injective (fun x y h => (slot_inj.1 h).2)]

theorem term_rename_subst_of_vars {f : ℕ → ℕ} {μ : ℕ → Term Symbol} {t : Term Symbol}
    (h : ∀ y ∈ t.vars, μ (f y) = .var (f y)) : (t.rename f).subst μ = t.rename f := by
  rw [Term.subst_rename]
  exact Term.subst_congr h

theorem item_rename_subst_of_vars {f : ℕ → ℕ} {μ : ℕ → Term Symbol} {x : Item Symbol}
    (h : ∀ y ∈ x.vars, μ (f y) = .var (f y)) : (x.rename f).subst μ = x.rename f := by
  cases x with
  | term t => exact congrArg Item.term (term_rename_subst_of_vars h)
  | literal a =>
    exact congrArg Item.literal (congrArg (fun t => { a with arg := t })
      (term_rename_subst_of_vars (t := a.arg) h))

variable (i : I) (κ : Fin (L i).length → J) (v : J → ℕ)

/-- The substitution of a capping whose caps have the variables `v` as arguments: the variable
of the cap at `k`, renamed by its instance, is set to the argument of the `k`-th literal of
`L i`, renamed by the first instance. -/
noncomputable def capUnifier (x : ℕ) : Term Symbol := by
  classical exact
    if h : ∃ k : Fin (L i).length, slot ((k : ℕ) + 1) (v (κ k)) = x then
      ((L i).get h.choose).2.rename (slot 0)
    else .var x

theorem capUnifier_cap (k : Fin (L i).length) :
    capUnifier i κ v (slot ((k : ℕ) + 1) (v (κ k))) = ((L i).get k).2.rename (slot 0) := by
  have h : ∃ k' : Fin (L i).length,
      slot ((k' : ℕ) + 1) (v (κ k')) = slot ((k : ℕ) + 1) (v (κ k)) := ⟨k, rfl⟩
  have hc : h.choose = k := Fin.ext (by have := (slot_inj.1 h.choose_spec).1; omega)
  simp only [capUnifier, dite_eq_left h, hc]

theorem capUnifier_of_forall_ne {x : ℕ}
    (hx : ∀ k : Fin (L i).length, slot ((k : ℕ) + 1) (v (κ k)) ≠ x) :
    capUnifier i κ v x = .var x := by
  have h : ¬ ∃ k : Fin (L i).length, slot ((k : ℕ) + 1) (v (κ k)) = x := fun ⟨k, hk⟩ => hx k hk
  simp only [capUnifier, dite_eq_right h]

theorem capUnifier_slot_zero (y : ℕ) : capUnifier i κ v (slot 0 y) = .var (slot 0 y) :=
  capUnifier_of_forall_ne i κ v fun k hk => by have := (slot_inj.1 hk).1; omega

/-- **The substitution is a principal unifier** of a capping whose caps have the variables `v`
as arguments. -/
theorem principal_capUnifier (hv : ∀ j, (c j).2 = .var (v j)) :
    Principal ((capping L i κ).equations (cappedClause A sgn L B c C)) (capUnifier i κ v) := by
  refine ⟨fun e he => ?_, fun ν hν => ⟨ν, fun x => ?_⟩⟩
  · obtain ⟨j, hj, rfl⟩ := (mem_capping_equations i κ).1 he
    rw [term_rename_subst_of_vars (fun y _ => capUnifier_slot_zero i κ v y), hv]
    simp only [Term.rename, Term.subst_var]
    rw [capUnifier_cap i κ v ⟨j, hj⟩]
    rfl
  · classical
    by_cases h : ∃ k : Fin (L i).length, slot ((k : ℕ) + 1) (v (κ k)) = x
    · obtain ⟨k, rfl⟩ := h
      rw [capUnifier_cap i κ v k]
      have := hν _ ((mem_capping_equations i κ).2 ⟨k, k.2, rfl⟩)
      rw [hv] at this
      simpa [Term.rename] using this.symm
    · rw [capUnifier_of_forall_ne i κ v fun k hk => h ⟨k, hk⟩]
      simp

/-- **Caps with variable arguments make every capping solvable** (Paper III at main 1bc4e5e9,
Lemma 5.12 (LOG-057), its last case, with a weaker hypothesis): if the argument of the literal on
`A` of each cap is a variable, every symbol-matching capping is solvable, whether or not the variable occurs
elsewhere in its cap. -/
theorem solvable_capping_of_var (hvar : ∀ j, ∃ y, (c j).2 = .var y) :
    (capping L i κ).Solvable (cappedClause A sgn L B c C) := by
  choose v hv using hvar
  exact ⟨_, (principal_capUnifier i κ v hv).1⟩

/-- The occurrences no link of a capping joins: those of `B i`, then those of each cap after
its literal on `A`. -/
theorem unlinked_capping_perm :
    ((capping L i κ).unlinked (cappedClause A sgn L B c C)).Perm
      ((List.range (B i).length).map (fun k => ⟨0, (L i).length + k⟩) ++
        (List.finRange (L i).length).flatMap fun k =>
          (List.range (C (κ k)).length).map fun p => ⟨(k : ℕ) + 1, p + 1⟩) := by
  refine (List.perm_ext_iff_of_nodup Interaction.unlinked_nodup ?_).2 fun o => ?_
  · refine List.Nodup.append ((List.nodup_range).map fun k k' h => by
      simp only [Occurrence.mk.injEq] at h
      omega) ?_ ?_
    · refine List.nodup_flatMap.2 ⟨fun k _ => (List.nodup_range).map fun p p' h => by
        simp only [Occurrence.mk.injEq] at h
        omega, ?_⟩
      refine (List.nodup_finRange _).imp fun {k k'} hne o h1 h2 => ?_
      simp only [List.mem_map, List.mem_range] at h1 h2
      obtain ⟨p, -, rfl⟩ := h1
      obtain ⟨p', -, h⟩ := h2
      simp only [Occurrence.mk.injEq] at h
      exact hne (Fin.ext (by omega))
    · intro o h1 h2
      simp only [List.mem_map, List.mem_range, List.mem_flatMap, List.mem_finRange,
        true_and] at h1 h2
      obtain ⟨k, -, rfl⟩ := h1
      obtain ⟨k', p, -, h⟩ := h2
      simp only [Occurrence.mk.injEq] at h
      omega
  · rw [Interaction.mem_unlinked, Interaction.mem_occurrences_iff, mem_capping_endpoints]
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_finRange, true_and]
    obtain ⟨n, k⟩ := o
    simp only [Occurrence.mk.injEq]
    cases n with
    | zero =>
      rw [item_capping_zero]
      constructor
      · rintro ⟨⟨x, hx⟩, hn⟩
        have hk : ¬ k < (L i).length := fun hk => hn (Or.inl ⟨rfl, hk⟩)
        rw [List.getElem?_append_right (by simpa using hk), List.length_map] at hx
        refine Or.inl ⟨k - (L i).length, ?_, rfl, by omega⟩
        by_contra h'
        rw [List.getElem?_eq_none (by omega)] at hx
        simp at hx
      · rintro (⟨k', hk', -, rfl⟩ | ⟨j, p, -, h, -⟩)
        · refine ⟨⟨(B i)[k'], ?_⟩, ?_⟩
          · rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
              List.getElem?_eq_getElem hk']
          · rintro (⟨-, h⟩ | ⟨j, -, h, -⟩) <;> omega
        · omega
    | succ j =>
      constructor
      · rintro ⟨⟨x, hx⟩, hn⟩
        have hj : j < (L i).length := by
          by_contra hj
          rw [item_capping_succ_of_le i κ (by omega)] at hx
          simp at hx
        rw [item_capping_cap i κ hj] at hx
        cases k with
        | zero => exact absurd (Or.inr ⟨j, hj, rfl, rfl⟩) hn
        | succ k =>
          rw [List.getElem?_cons_succ] at hx
          exact Or.inr ⟨⟨j, hj⟩, k, (List.getElem?_eq_some_iff.1 hx).1, rfl, rfl⟩
      · rintro (⟨k', -, h, -⟩ | ⟨j', p, hp, h, rfl⟩)
        · omega
        · have hjj : (j' : ℕ) = j := by omega
          have hj : j < (L i).length := hjj ▸ j'.2
          obtain rfl : j' = ⟨j, hj⟩ := Fin.ext hjj
          refine ⟨⟨(C (κ ⟨j, hj⟩))[p], ?_⟩, ?_⟩
          · rw [item_capping_cap i κ hj, List.getElem?_cons_succ, List.getElem?_eq_getElem hp]
          · rintro (⟨h, -⟩ | ⟨j'', -, -, h⟩) <;> omega

/-- **The resolvent of a capping** with a substitution `μ`: the items of `B i`, then those of each
cap after its literal on `A`, each renamed by its instance, with `μ` applied. -/
theorem resolventWith_capping_perm (μ : ℕ → Term Symbol) :
    ((capping L i κ).resolventWith (cappedClause A sgn L B c C) μ).Perm
      ((B i).map (fun x => (x.rename (slot 0)).subst μ) ++
        (List.finRange (L i).length).flatMap fun k =>
          (C (κ k)).map fun x => (x.rename (slot ((k : ℕ) + 1))).subst μ) := by
  refine ((unlinked_capping_perm i κ).filterMap _).trans (List.Perm.of_eq ?_)
  rw [List.filterMap_append, List.filterMap_map, List.filterMap_flatMap]
  congr 1
  · rw [← filterMap_range_getElem?]
    refine List.filterMap_congr rfl fun k _ => ?_
    simp only [Function.comp_apply, item_capping_add]
  · refine List.flatMap_congr fun k _ => ?_
    rw [List.filterMap_map, ← filterMap_range_getElem?]
    refine List.filterMap_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, item_capping_cap i κ k.2, List.getElem?_cons_succ]

theorem flatMap_finRange_eq_flatten_ofFn (F : Fin (L i).length → Clause Symbol) :
    (List.finRange (L i).length).flatMap F = (List.ofFn F).flatten := by
  rw [List.flatMap_def, List.ofFn_eq_map]

variable [DecidableEq Symbol]

/-- **The residual of a solvable capping** (Paper III at main 1bc4e5e9, Lemma 5.12 (LOG-057)): for
a principal unifier `μ` of its equations, the residual of a capping is the configuration of `B i`
and of the caps after their literals on `A`, each renamed by its instance, with `μ` applied. -/
theorem mk_resolvent_capping {μ : ℕ → Term Symbol}
    (hμ : Principal ((capping L i κ).equations (cappedClause A sgn L B c C)) μ) :
    Configuration.mk ((capping L i κ).resolvent (cappedClause A sgn L B c C)) =
      Configuration.mk ((B i).map (fun x => (x.rename (slot 0)).subst μ) ++
        (List.finRange (L i).length).flatMap fun k =>
          (C (κ k)).map fun x => (x.rename (slot ((k : ℕ) + 1))).subst μ) := by
  obtain ⟨ν, hν⟩ := Interaction.solvable_iff_unifier.1
    (⟨μ, hμ.1⟩ : (capping L i κ).Solvable (cappedClause A sgn L B c C))
  rw [Interaction.resolvent, hν, Option.getD_some]
  exact (mk_eq_mk_of_clauseVariant
    (Interaction.resolventWith_variant (Interaction.unifier_principal hν) hμ)).trans
    (Configuration.mk_perm (resolventWith_capping_perm i κ μ))

/-- **The residual of a capping with variable caps** (Paper III at main 1bc4e5e9, Lemma 5.12
(LOG-057), its last case): when the argument of the literal on `A` of each cap is a variable
that occurs nowhere else in the cap, the residual of a capping is the list without its literals
on `A`, times the caps without their literals on `A`. -/
theorem mk_resolvent_capping_of_var (hvar : ∀ j, ∃ y, (c j).2 = .var y ∧ ∀ x ∈ C j, y ∉ x.vars) :
    Configuration.mk ((capping L i κ).resolvent (cappedClause A sgn L B c C)) =
      Configuration.mk (B i) * ∏ k, Configuration.mk (C (κ k)) := by
  choose v hv hfresh using hvar
  rw [mk_resolvent_capping i κ (principal_capUnifier i κ v hv)]
  have h₁ : (B i).map (fun x => (x.rename (slot 0)).subst (capUnifier i κ v)) =
      (B i).map (Item.rename (slot 0)) :=
    List.map_congr_left fun x _ =>
      item_rename_subst_of_vars fun y _ => capUnifier_slot_zero i κ v y
  have h₂ : ((List.finRange (L i).length).flatMap fun k =>
      (C (κ k)).map fun x => (x.rename (slot ((k : ℕ) + 1))).subst (capUnifier i κ v)) =
      (List.finRange (L i).length).flatMap fun k =>
        (C (κ k)).map (Item.rename (slot ((k : ℕ) + 1))) := by
    refine List.flatMap_congr fun k _ => List.map_congr_left fun x hx =>
      item_rename_subst_of_vars fun y hy => capUnifier_of_forall_ne i κ v fun k' hk' => ?_
    obtain ⟨h1, h2⟩ := slot_inj.1 hk'
    obtain rfl : k' = k := Fin.ext (by omega)
    exact hfresh _ x hx (h2 ▸ hy)
  have hap : Apart ((B i).map (Item.rename (slot 0)))
      (List.ofFn fun k => (C (κ k)).map (Item.rename (slot ((k : ℕ) + 1)))).flatten := by
    intro x hx hx'
    obtain ⟨y, -, rfl⟩ := varOf_map_rename.1 hx
    obtain ⟨k, y', hk⟩ := varOf_flatten_ofFn_rename_slot hx'
    have := (slot_inj.1 hk).1
    omega
  rw [h₁, h₂, flatMap_finRange_eq_flatten_ofFn, ← Configuration.mk_mul_mk_of_apart hap,
    mk_map_rename_of_injective (fun x y h => (slot_inj.1 h).2), mk_flatten_ofFn_rename_slot]

end Variables

section SeriesCaps

variable [DecidableEq Symbol]

/-- **Cappings with variable caps** (Paper III at main 1bc4e5e9, Lemma 5.12 (LOG-057), its last
case), for series presented by programmes of this shape: when the argument of the literal on `A` of
each cap is a variable that occurs nowhere else in it, every symbol-matching capping is solvable, and `(σ + τ)_A`
at `D` is the sum, over the presenting programme indices `i` and symbol-matching choices of caps such that the list without its
literals on `A` times the caps without theirs is `D`, of `w i * ∏ k, w' (κ k)`. -/
theorem Series.execution_add_caps_of_var {σ τ : Series Symbol} {w : I → ℝ≥0∞}
    {w' : J → ℝ≥0∞}
    (hσ : (⟨fun i => (L i).map (signedLiteral A sgn) ++ B i, w⟩ : Programme Symbol I).Presents σ)
    (hτ : (⟨fun j => capLiteral A sgn (c j) :: C j, w'⟩ : Programme Symbol J).Presents τ)
    (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ A)
    (hC : ∀ j a, Item.literal a ∈ C j → a.symbol ∉ A)
    (hvar : ∀ j, ∃ y, (c j).2 = .var y ∧ ∀ x ∈ C j, y ∉ x.vars) (D : Configuration Symbol) :
    (σ + τ).execution A D =
      ∑' x : {x : Σ i, Fin (L i).length → J // (∀ k, (c (x.2 k)).1 = ((L x.1).get k).1) ∧
          Configuration.mk (B x.1) * ∏ k, Configuration.mk (C (x.2 k)) = D},
        w x.1.1 * ∏ k, w' (x.1.2 k) := by
  rw [Series.execution_add_caps_of_presents hσ hτ hB hC D]
  have h : ∀ x : Σ i, Fin (L i).length → J,
      ((∀ k, (c (x.2 k)).1 = ((L x.1).get k).1) ∧
        (capping L x.1 x.2).Solvable (cappedClause A sgn L B c C) ∧
        Configuration.mk ((capping L x.1 x.2).resolvent (cappedClause A sgn L B c C)) = D) ↔
      ((∀ k, (c (x.2 k)).1 = ((L x.1).get k).1) ∧
        Configuration.mk (B x.1) * ∏ k, Configuration.mk (C (x.2 k)) = D) := fun x => by
    rw [mk_resolvent_capping_of_var x.1 x.2 hvar]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, solvable_capping_of_var x.1 x.2
      (fun j => (hvar j).imp fun _ hy => hy.1), h.2⟩⟩
  exact (Equiv.subtypeEquivRight h).tsum_eq fun x => w x.1.1 * ∏ k, w' (x.1.2 k)

end SeriesCaps

end Caps

/-! ## Cappings for series -/

section SeriesForm

variable {Symbol : Type u} (A : Set Symbol) (sgn : Symbol → Sign)

/-- The items of a list other than its literals on `A`. -/
noncomputable def offList (K : Clause Symbol) : Clause Symbol :=
  K.filter fun x => !isOn A x

/-- The clauses of `τ` with exactly one literal on `A`: the *caps* of `τ`. -/
def Series.Cap (τ : Series Symbol) : Type u :=
  {F : Configuration Symbol // τ F ≠ 0 ∧ (literalsOn A F.out).length = 1}

/-- The literal on `A` of a cap of `τ`, with its symbol and its argument. -/
noncomputable def Series.Cap.literal {τ : Series Symbol} (F : τ.Cap A) : A × Term Symbol :=
  (literalsOn A F.1.out)[0]'(by rw [F.2.2]; exact Nat.one_pos)

variable {A}

theorem not_mem_offList {K : Clause Symbol} {a : Literal Symbol}
    (ha : Item.literal a ∈ offList A K) : a.symbol ∉ A := fun hs => by
  have := (List.mem_filter.1 ha).2
  simp [isOn, hs] at this

theorem mem_heads_of_mem_out (E : Configuration Symbol) {a : Literal Symbol}
    (ha : Item.literal a ∈ E.out) : (a.sign, a.symbol) ∈ E.heads := by
  rw [← Configuration.mk_out E, Configuration.heads_mk]
  exact ⟨_, ha, rfl⟩

/-- A configuration whose literals on `A` have the signs `sgn` is that of its literals on `A`,
first, then its other items. -/
theorem mk_literalsOn_append_offList {E : Configuration Symbol}
    (hE : ∀ p ∈ E.heads, p.2 ∈ A → p.1 = sgn p.2) :
    Configuration.mk ((literalsOn A E.out).map (signedLiteral A sgn) ++ offList A E.out) = E := by
  have hp : ((literalsOn A E.out).map (signedLiteral A sgn) ++ offList A E.out).Perm E.out := by
    rw [map_literalsOn fun a ha hs => hE _ (mem_heads_of_mem_out E ha) hs]
    exact List.filter_append_perm _ _
  rw [mk_eq_mk_of_perm hp, Configuration.mk_out]

/-- A cap of `τ` whose literal on `A` has the sign opposite to `sgn` is the configuration of that
literal, then its other items. -/
theorem mk_capLiteral_cons_offList {τ : Series Symbol} (F : τ.Cap A)
    (hF : ∀ p ∈ F.1.heads, p.2 ∈ A → p.1 = (sgn p.2).flip) :
    Configuration.mk (capLiteral A sgn (Series.Cap.literal A F) :: offList A F.1.out) = F.1 := by
  have hmap := map_literalsOn (sgn := fun a => (sgn a).flip)
    fun a ha hs => hF _ (mem_heads_of_mem_out F.1 ha) hs
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 F.2.2
  have hlit : Series.Cap.literal A F = q := by simp [Series.Cap.literal, hq]
  have hfilter : F.1.out.filter (isOn A) = [capLiteral A sgn q] := by
    rw [← hmap, hq]
    rfl
  have hp : (capLiteral A sgn (Series.Cap.literal A F) :: offList A F.1.out).Perm F.1.out := by
    rw [hlit, ← List.singleton_append, ← hfilter]
    exact List.filter_append_perm _ _
  rw [mk_eq_mk_of_perm hp, Configuration.mk_out]

/-- The caps of `τ`, each read as its literal on `A` and then its other items, present `τ` when
every clause of `τ` is a cap whose literal on `A` has the sign opposite to `sgn`. -/
theorem Series.Cap.presents {τ : Series Symbol}
    (hτ : ∀ F, τ F ≠ 0 → (literalsOn A F.out).length = 1 ∧
      ∀ p ∈ F.heads, p.2 ∈ A → p.1 = (sgn p.2).flip) :
    (⟨fun F : τ.Cap A => capLiteral A sgn (Series.Cap.literal A F) :: offList A F.1.out,
      fun F => τ F.1⟩ : Programme Symbol (τ.Cap A)).Presents τ := by
  funext D
  show ∑' F : {F : τ.Cap A // Configuration.mk
    (capLiteral A sgn (Series.Cap.literal A F) :: offList A F.1.out) = D}, τ F.1.1 = τ D
  have hF : ∀ F : {F : τ.Cap A // Configuration.mk
      (capLiteral A sgn (Series.Cap.literal A F) :: offList A F.1.out) = D}, F.1.1 = D :=
    fun F => (mk_capLiteral_cons_offList sgn F.1 (hτ F.1.1 F.1.2.1).2).symm.trans F.2
  by_cases hD : τ D = 0
  · rw [hD]
    exact tsum_eq_zero_iff.2 fun F => by rw [hF F, hD]
  · let F₀ : {F : τ.Cap A // Configuration.mk
        (capLiteral A sgn (Series.Cap.literal A F) :: offList A F.1.out) = D} :=
      ⟨⟨D, hD, (hτ D hD).1⟩, mk_capLiteral_cons_offList sgn _ (hτ D hD).2⟩
    rw [tsum_eq_single F₀ fun F hne => absurd (Subtype.ext (Subtype.ext (hF F))) hne]

/-- The clauses of `σ`, each read as its literals on `A` first and then its other items, present
`σ` when the literals of `σ` on `A` have the signs `sgn`. -/
theorem Series.literalsFirst_presents {σ : Series Symbol}
    (hσ : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ∈ A → p.1 = sgn p.2) :
    (⟨fun E : {E // σ E ≠ 0} =>
      (literalsOn A E.1.out).map (signedLiteral A sgn) ++ offList A E.1.out,
      fun E => σ E.1⟩ : Programme Symbol {E // σ E ≠ 0}).Presents σ := by
  refine Eq.trans ?_ (Series.clauseProgramme_presents σ)
  funext D
  have h : ∀ E : {E // σ E ≠ 0}, Configuration.mk
      ((literalsOn A E.1.out).map (signedLiteral A sgn) ++ offList A E.1.out) = D ↔
      Configuration.mk (Configuration.out E.1) = D := fun E => by
    rw [mk_literalsOn_append_offList sgn (hσ E.1 E.2), Configuration.mk_out]
  exact (Equiv.subtypeEquivRight h).tsum_eq fun E => σ E.1.1

variable [DecidableEq Symbol]

/-- **Cappings** (Paper III at main 1bc4e5e9, Lemma 5.12 (LOG-057)). Let each clause of `τ` have
exactly one literal on `A`, and let the literals of `σ` on `A` have the signs `sgn` and those of
`τ` the opposite ones. Then `(σ + τ)_A` at `D` is the sum, over the clauses `E` of `σ` and their
choices of caps `κ` (a clause of `τ` for each literal of `E` on `A`, with the same symbol) whose
capping is solvable with the residual `D`, of `σ(E) ∏ τ(κ(k))`. The positions of a clause are
those of its fixed list with its literals on `A` first. -/
theorem Series.execution_add_caps (σ τ : Series Symbol)
    (hσ : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ∈ A → p.1 = sgn p.2)
    (hτ : ∀ F, τ F ≠ 0 → (literalsOn A F.out).length = 1 ∧
      ∀ p ∈ F.heads, p.2 ∈ A → p.1 = (sgn p.2).flip)
    (D : Configuration Symbol) :
    (σ + τ).execution A D =
      ∑' x : {x : Σ E : {E : Configuration Symbol // σ E ≠ 0},
            Fin (literalsOn A E.1.out).length → τ.Cap A //
          (∀ k, (Series.Cap.literal A (x.2 k)).1 = ((literalsOn A x.1.1.out).get k).1) ∧
          (capping (fun E : {E // σ E ≠ 0} => literalsOn A E.1.out) x.1 x.2).Solvable
            (cappedClause A sgn (fun E : {E // σ E ≠ 0} => literalsOn A E.1.out)
              (fun E => offList A E.1.out) (Series.Cap.literal A) fun F => offList A F.1.out) ∧
          Configuration.mk
            ((capping (fun E : {E // σ E ≠ 0} => literalsOn A E.1.out) x.1 x.2).resolvent
              (cappedClause A sgn (fun E : {E // σ E ≠ 0} => literalsOn A E.1.out)
                (fun E => offList A E.1.out) (Series.Cap.literal A)
                fun F => offList A F.1.out)) = D},
        σ x.1.1.1 * ∏ k, τ (x.1.2 k).1 :=
  Series.execution_add_caps_of_presents (Series.literalsFirst_presents sgn hσ)
    (Series.Cap.presents sgn hτ) (fun _ _ ha => not_mem_offList ha)
    (fun _ _ ha => not_mem_offList ha) D

end SeriesForm

/-! ## Paper III's example: an outcome that is not the roots -/

section Example

variable {Symbol : Type u}

/-- A programme with one index presents the series of its list, with its weight. -/
theorem Programme.series_of_unique {I : Type u} [Unique I] (P : Programme Symbol I) :
    P.series = Series.single (Configuration.mk (P.clause default)) (P.weight default) := by
  classical
  funext E
  refine (tsum_subtype {i | Configuration.mk (P.clause i) = E} P.weight).trans ?_
  rw [tsum_eq_single default fun i hi => absurd (Unique.eq_default i) hi]
  by_cases h : Configuration.mk (P.clause default) = E
  · rw [Set.indicator_of_mem (by exact h)]
    simp [Series.single, h]
  · rw [Set.indicator_of_notMem (by exact h)]
    simp [Series.single, Ne.symm h]

variable [DecidableEq Symbol] (a r c₀ : Symbol)

/-- The point `u = [a⁺(y), r(y)]` of Paper III's example in Section 3.2, with the weight `1`. -/
noncomputable def examplePoint : Series Symbol :=
  Series.single
    (Configuration.mk [.literal ⟨.pos, a, .var 0⟩, .term (.pair (.symbol r) (.var 0))]) 1

/-- The test `x = [a⁻(c₀)]` of Paper III's example in Section 3.2, with the weight `1`. -/
noncomputable def exampleTest : Series Symbol :=
  Series.single (Configuration.mk [.literal ⟨.neg, a, .symbol c₀⟩]) 1

/-- **Paper III's example** (Paper III at main 1bc4e5e9, Section 3.2, the paragraph "The
correspondence has limits" after Proposition 3.3, LOG-016): `u = [a⁺(y), r(y)]` executed with
`x = [a⁻(c₀)]` on `a` gives the single clause `[r(c₀)]`, with the weight `1`. By Cappings, the one
capping sets `y` to `c₀`. -/
theorem execution_examplePoint_add_exampleTest :
    (examplePoint a r + exampleTest a c₀).execution {a} =
      Series.single (Configuration.mk [.term (.pair (.symbol r) (.symbol c₀))]) 1 := by
  let A : Set Symbol := {a}
  let a' : A := ⟨a, rfl⟩
  let L : PUnit.{u + 1} → List (A × Term Symbol) := fun _ => [(a', .var 0)]
  let B : PUnit.{u + 1} → Clause Symbol := fun _ => [.term (.pair (.symbol r) (.var 0))]
  let c : PUnit.{u + 1} → A × Term Symbol := fun _ => (a', .symbol c₀)
  let C : PUnit.{u + 1} → Clause Symbol := fun _ => []
  let sgn : Symbol → Sign := fun _ => .pos
  have hσ : (⟨fun i => (L i).map (signedLiteral A sgn) ++ B i, fun _ => 1⟩ :
      Programme Symbol PUnit.{u + 1}).Presents (examplePoint a r) :=
    Programme.series_of_unique _
  have hτ : (⟨fun j => capLiteral A sgn (c j) :: C j, fun _ => 1⟩ :
      Programme Symbol PUnit.{u + 1}).Presents (exampleTest a c₀) :=
    Programme.series_of_unique _
  have hB : ∀ i x, Item.literal x ∈ B i → x.symbol ∉ A := by simp [B]
  have hC : ∀ j x, Item.literal x ∈ C j → x.symbol ∉ A := by simp [C]
  -- the one choice of caps, and its principal unifier
  let κ : Fin (L PUnit.unit).length → PUnit.{u + 1} := fun _ => PUnit.unit
  let μ : ℕ → Term Symbol := fun x => if x = slot 0 0 then .symbol c₀ else .var x
  have hμ : Principal ((capping L PUnit.unit κ).equations (cappedClause A sgn L B c C)) μ := by
    refine ⟨fun e he => ?_, fun ν hν => ⟨ν, fun x => ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := (mem_capping_equations PUnit.unit κ).1 he
      obtain rfl : j = 0 := by simpa [L] using hj
      simp [μ, L, c, Term.rename]
    · have he := hν _ ((mem_capping_equations PUnit.unit κ).2 ⟨0, by simp [L], rfl⟩)
      by_cases hx : x = slot 0 0
      · subst hx
        simpa [μ, L, c, Term.rename] using he
      · simp [μ, hx]
  have hres : Configuration.mk ((capping L PUnit.unit κ).resolvent (cappedClause A sgn L B c C)) =
      Configuration.mk [.term (.pair (.symbol r) (.symbol c₀))] := by
    have hnil : ((List.finRange (L PUnit.unit).length).flatMap fun k =>
        (C (κ k)).map fun x => (x.rename (slot ((k : ℕ) + 1))).subst μ) = [] :=
      List.flatMap_eq_nil_iff.2 fun _ _ => rfl
    rw [mk_resolvent_capping PUnit.unit κ hμ, hnil]
    simp [B, μ, Item.rename, Item.subst]
  funext D
  rw [Series.execution_add_caps_of_presents hσ hτ hB hC D]
  let x₀ : Σ i : PUnit.{u + 1}, Fin (L i).length → PUnit.{u + 1} := ⟨PUnit.unit, κ⟩
  have hx₀ : ∀ x : Σ i : PUnit.{u + 1}, Fin (L i).length → PUnit.{u + 1}, x = x₀ := by
    rintro ⟨⟨⟩, κ'⟩
    exact congrArg (Sigma.mk PUnit.unit) (funext fun _ => rfl)
  by_cases hD : Configuration.mk [.term (.pair (.symbol r) (.symbol c₀))] = D
  · let y : {x : Σ i : PUnit.{u + 1}, Fin (L i).length → PUnit.{u + 1} //
        (∀ k, (c (x.2 k)).1 = ((L x.1).get k).1) ∧
        (capping L x.1 x.2).Solvable (cappedClause A sgn L B c C) ∧
        Configuration.mk ((capping L x.1 x.2).resolvent (cappedClause A sgn L B c C)) = D} :=
      ⟨x₀, fun _ => Subsingleton.elim _ _, ⟨μ, hμ.1⟩, hres.trans hD⟩
    rw [tsum_eq_single y fun z hz => absurd (Subtype.ext ((hx₀ z.1).trans (hx₀ y.1).symm)) hz]
    simp [Series.single, hD.symm]
  · refine (tsum_eq_zero_iff.2 fun z => ?_).trans ?_
    · exfalso
      obtain ⟨⟨⟨⟩, κ'⟩, -, -, hz⟩ := z
      have hκ' : κ' = κ := funext fun _ => rfl
      subst hκ'
      exact hD (hres.symm.trans hz)
    · simp [Series.single, Ne.symm hD]

omit [DecidableEq Symbol] in
/-- **The outcome is not the roots** (Theorem D(1), being placed in Paper III Section 3.3, on
Paper III's example): the outcome `[r(c₀)]` of `u = [a⁺(y), r(y)]` and `x = [a⁻(c₀)]` is not the
product `[r(y)]` of the plain terms of `u` and of `x`. -/
theorem example_outcome_ne_roots :
    Configuration.mk ([.term (.pair (.symbol r) (.symbol c₀))] : Clause Symbol) ≠
      Configuration.mk [.term (.pair (.symbol r) (.var 0))] * Configuration.mk [] := by
  rw [← Configuration.one_def, mul_one]
  intro h
  obtain ⟨σ, hσ⟩ := Configuration.mk_eq_mk.1 h
  have hmem := hσ.mem_iff.1 (List.mem_singleton_self _)
  simp [Item.rename, Item.subst] at hmem

end Example

end Contraction.AtOne
