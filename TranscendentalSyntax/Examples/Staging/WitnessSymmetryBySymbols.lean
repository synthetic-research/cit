import TranscendentalSyntax.Staging.Expansion
import TranscendentalSyntax.Staging.StagingBySymbols
import TranscendentalSyntax.Cycles.Cycle
import TranscendentalSyntax.Examples.Tools.Shapes
import TranscendentalSyntax.Interactions.VariableArguments

/-!
# Witness symmetry in staging by symbols

The paper's witness of witness symmetry for staging by symbols. The programme is

  `Φ = [+b(x), −b(x), +a(y)] + [−a(z), d(z)] + [−a(z), e(z)]`,

where `d(z)` and `e(z)` are terms, the symbols `d` and `e` paired with the variable `z`. Staging by
symbols executes `Φ` on `{b}` first, and then the resolvents of the classes of that stage on
`{a, b}`; the direct execution runs `Φ` on `{a, b}` at once. The resolvent compared is
`[d(u), e(v)]`: one term headed by `d` and one headed by `e`, in either order (`DE`).

The results hold in two settings, with the same completion in every execution: structural
maximality (`Setting.maximal`) or closure (`Setting.closed`).

**Variables.** The argument of every literal of `Φ` is a variable (`varArgs_Φ`). So every
interaction is solvable, its unifier sends variables to variables, and the literals of every
resolvent have variables as arguments (`Interactions/VariableArguments.lean`).

**The first stage, on `{b}`.**

* An admissible interaction has only instances of `p = [+b(x), −b(x), +a(y)]`, or is a cap alone
  (`first_cases`): the caps have no literal with the symbol `b`, so no link reaches them.
* With only instances of `p`, an accepted interaction is isomorphic to the cycle with as many
  instances (`isomorphic_cycle`), and the cycle of `k ≥ 1` instances is accepted
  (`cycle_accepted`). A cap alone is accepted (`cap_accepted`). So every class is the class of a
  cycle or of a cap alone (`class_cases`, `eq_cycleClass`).
* The resolvent of an accepted interaction with `k` instances of `p` is `k` literals `+a(w)`
  (`resolvent_first`), and that of a cap alone is the cap, renamed (`resolvent_single_cap`).

**The resolvent `[d(u), e(v)]`.**

* The direct execution has exactly one class with this resolvent (`direct_classes`): the 2-cycle
  of instances of `p`, each `+a(y)` capped by a different cap (`U₀`, an
  `Examples.Shapes.cappedPair`). Its two placements of the caps are isomorphic, by exchanging the
  two instances of `p`.
* The staged execution has exactly two (`staged_classes`): the resolvent `[+a(w₀), +a(w₁)]` of the
  2-cycle, its position `0` capped by the staged `[−a(z), d(z)]` and its position `1` by the staged
  `[−a(z), e(z)]`, or the converse (`S₁`, `S₂`, both `Examples.Shapes.capped`). They are not
  isomorphic, because an isomorphism keeps positions.
* Both counts rest on `Interaction.caps_of_twoTerms` (`Examples/Tools/Classes.lean`): a resolvent with
  one `d`-term and one `e`-term comes from exactly one instance of each cap.
* **Expansion is not injective on classes** (`expand_not_injective`): the expansions of the two
  staged classes are isomorphic, while the staged classes are not. The expansion of every staged
  class with this resolvent is accepted, with a resolvent of the same form (`expand_accepted`,
  from `Staging.expand_spec`).

So `[d(u), e(v)]` has one class in the direct execution and two in the staged one, under structural
maximality and under closure alike: `direct_maximal`, `staged_maximal`, `direct_closed` and
`staged_closed`. Any two lists of the classes have the same length
(`Execution.ListsClasses.length_eq`), so these counts are well defined.

The staged programme `T c` is `staged noRest Φ (Execution.rep Φ onlyB c)` and the direct programme
`D` is `direct noRest Φ`: the forms of `Staging/Staging.lean` with no other clause, as in
`Staging/StagingBySymbols.lean`, whose `Staging.sameCounts_direct_noRest` gives `D` and `Φ`
the same counts.

Sources. The paper, Section 3.2 (`sec:mechanisms`): "Another constellation has two staged classes
that expand to one class, through an automorphism of a 2-cycle: witness symmetry", and the rows of
ES2022's Lemma 3.17 and Theorem 3.18 in its Table `tab:audit`. The programme is that of the
paper's Lean reference for this sentence, `MultiplicityCounterexample.theorem3_18_fails` in the
archive's `Calibration/MultiplicityCounterexample.lean`: "Φ = [+b(x), −b(x), +a(y)] +
[−a(z), d(z)] + [−a(z), e(z)], with A = {a} and B = {b}". The archive counts "at least two" staged
occurrences with one `d`-ray and one `e`-ray (`DEStar`) and exactly one direct one; here both
counts are exact.
Of item F17 of the paper's appendix on Lean declarations ("The witness of colour bracketing by
witness symmetry, as a failure of ES2022's Theorem 3.18"), this module proves the classes of both
sides and that expansion is not injective; its reading as a failure of ES2022's Theorem 3.18, or of
Lemma 3.17 at `Φ' = ∅` (item F18), is not stated here. The paper states the mechanism for ES2022's
saturation, which is structural maximality here. Closure is added as for the paper's Example 3.6:
witness symmetry survives closure (`docs/reconstruction.md`, §4.2, item 5).
-/

namespace TranscendentalSyntax

namespace Examples

namespace WitnessSymmetryBySymbols

open Interaction Staging Shapes Cycles

/-! ## The programme -/

/-- The symbols: `a` and `b` head literals, and `d` and `e` head the terms of the caps. -/
inductive Sym where
  | a
  | b
  | d
  | e
  deriving DecidableEq, Repr

/-- `+b(x)`, with `x` the variable `0`. -/
def plusB : Literal Sym := ⟨.pos, .b, .var 0⟩

/-- `−b(x)` -/
def minusB : Literal Sym := ⟨.neg, .b, .var 0⟩

/-- `+a(y)`, with `y` the variable `1`. -/
def plusA : Literal Sym := ⟨.pos, .a, .var 1⟩

/-- `−a(z)`. The variable `z` is the variable `0` of its clause: clauses are renamed apart. -/
def minusA : Literal Sym := ⟨.neg, .a, .var 0⟩

/-- The two caps: `[−a(z), d(z)]` and `[−a(z), e(z)]`. -/
inductive Cap where
  | d
  | e
  deriving DecidableEq, Repr

/-- The symbol heading the term of a cap. -/
def Cap.sym : Cap → Sym
  | .d => .d
  | .e => .e

/-- The clauses of `Φ`: `p = [+b(x), −b(x), +a(y)]` and the two caps. -/
inductive Cl where
  | p
  | cap (k : Cap)
  deriving DecidableEq, Repr

/-- The programme `Φ = [+b(x), −b(x), +a(y)] + [−a(z), d(z)] + [−a(z), e(z)]`. The term `d(z)`
is the pair of the symbol `d` and the variable `z`. -/
def Φ : Cl → Clause Sym
  | .p => [.literal plusB, .literal minusB, .literal plusA]
  | .cap k => [.literal minusA, .term (.pair (.symbol k.sym) (.var 0))]

/-- The symbol `b`, executed first. -/
def onlyB : Sym → Prop := (· = .b)

/-- The symbols `a` and `b`, executed in the second stage and in the direct execution. -/
def aAndB : Sym → Prop := fun s => s = .a ∨ s = .b

/-- A term headed by `h`: the pair of the symbol `h` and a term. -/
def Headed (h : Sym) (t : Term Sym) : Prop :=
  ∃ u, t = .pair (.symbol h) u

theorem Headed.subst {h : Sym} {t : Term Sym} (ht : Headed h t) (ρ : Nat → Term Sym) :
    Headed h (t.subst ρ) := by
  obtain ⟨u, rfl⟩ := ht
  exact ⟨u.subst ρ, by simp⟩

theorem Headed.not_e {t : Term Sym} (h : Headed .d t) : ¬ Headed .e t := by
  obtain ⟨u, rfl⟩ := h
  rintro ⟨u', h'⟩
  simp at h'

/-- **The resolvent `[d(u), e(v)]`**: one term headed by `d` and one headed by `e`, in either
order. -/
def DE (r : Clause Sym) : Prop :=
  Clause.TwoTerms (Headed .d) (Headed .e) r

theorem complementary_plusB_minusB : plusB.Complementary minusB :=
  Literal.complementary_of_vars (by decide) rfl ⟨0, rfl⟩ ⟨0, rfl⟩

theorem complementary_plusA_minusA : plusA.Complementary minusA :=
  Literal.complementary_of_vars (by decide) rfl ⟨1, rfl⟩ ⟨0, rfl⟩

/-- **The literals of `Φ`.** -/
theorem clause_literal {i : Cl} {k : Nat} {x : Literal Sym}
    (h : (Φ i)[k]? = some (.literal x)) :
    (i = .p ∧ ((k = 0 ∧ x = plusB) ∨ (k = 1 ∧ x = minusB) ∨ (k = 2 ∧ x = plusA))) ∨
      ((∃ cap, i = .cap cap) ∧ k = 0 ∧ x = minusA) := by
  rcases i with _ | cap <;> rcases k with _ | _ | _ | k <;> simp [Φ] at h <;> subst h <;> simp

/-- Every literal of `Φ` has a variable as its argument. -/
theorem varArgs_Φ : VarArgs Φ := by
  intro i k x h
  rcases clause_literal h with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, rfl⟩ <;> exact ⟨_, rfl⟩

theorem literal_Φ {δ : Interaction Cl} {o : Occurrence} {x : Literal Sym}
    (h : δ.literal Φ o = some x) :
    (δ.instances[o.inst]? = some .p ∧
        ((o.pos = 0 ∧ x = plusB) ∨ (o.pos = 1 ∧ x = minusB) ∨ (o.pos = 2 ∧ x = plusA))) ∨
      ((∃ cap, δ.instances[o.inst]? = some (.cap cap)) ∧ o.pos = 0 ∧ x = minusA) := by
  obtain ⟨i, hi, hk⟩ := item_eq_some.1 (literal_eq_some.1 h)
  rcases clause_literal hk with ⟨rfl, h'⟩ | ⟨⟨cap, rfl⟩, h0, rfl⟩
  · exact Or.inl ⟨hi, h'⟩
  · exact Or.inr ⟨⟨cap, hi⟩, h0, rfl⟩

/-! ## The first stage, on `{b}` -/

/-- The completions of the first stage: `+b(x)` and `−b(x)` are required, and the literals with
the symbol `a` are not. -/
structure FirstOK (c : Completion) : Prop where
  plusB : c.Requires Φ onlyB plusB
  minusB : c.Requires Φ onlyB minusB
  plusA : ¬ c.Requires Φ onlyB plusA
  minusA : ¬ c.Requires Φ onlyB minusA

theorem firstOK_maximal : FirstOK .maximal where
  plusB := ⟨rfl, .p, 1, minusB, rfl, complementary_plusB_minusB⟩
  minusB := ⟨rfl, .p, 0, plusB, rfl, complementary_plusB_minusB.symm⟩
  plusA h := absurd (show Sym.a = Sym.b from h.1) (by decide)
  minusA h := absurd (show Sym.a = Sym.b from h.1) (by decide)

theorem firstOK_closed : FirstOK .closed where
  plusB := rfl
  minusB := rfl
  plusA h := absurd (show Sym.a = Sym.b from h) (by decide)
  minusA h := absurd (show Sym.a = Sym.b from h) (by decide)

/-- In an admissible interaction over `Φ` on `{b}`, every link joins positions `0` and `1` of
instances of `p`. -/
theorem link_first {δ : Interaction Cl} (h : δ.Admissible Φ onlyB) {l : Link}
    (hl : l ∈ δ.links) :
    (δ.instances[l.1.inst]? = some .p ∧ δ.instances[l.2.inst]? = some .p) ∧
      ((l.1.pos = 0 ∧ l.2.pos = 1) ∨ (l.1.pos = 1 ∧ l.2.pos = 0)) := by
  obtain ⟨x, y, hx, hy, hA, hxy⟩ := h.complementary l hl
  rcases literal_Φ hx with ⟨h₁, ⟨p₁, rfl⟩ | ⟨p₁, rfl⟩ | ⟨p₁, rfl⟩⟩ | ⟨-, -, rfl⟩ <;>
    rcases literal_Φ hy with ⟨h₂, ⟨p₂, rfl⟩ | ⟨p₂, rfl⟩ | ⟨p₂, rfl⟩⟩ | ⟨-, -, rfl⟩
  all_goals first
    | exact ⟨⟨h₁, h₂⟩, Or.inl ⟨p₁, p₂⟩⟩
    | exact ⟨⟨h₁, h₂⟩, Or.inr ⟨p₁, p₂⟩⟩
    | (simp [onlyB, plusA, minusA] at hA; done)
    | (simp [Literal.Complementary, plusB, minusB, plusA, minusA] at hxy; done)

section First

variable {c : Completion}

/-- In an accepted interaction over `Φ` on `{b}`, positions `0` and `1` of every instance of `p`
are linked. -/
theorem first_linked (hok : FirstOK c) {δ : Interaction Cl} (h : δ.Accepted Φ onlyB c) {m : Nat}
    (hm : δ.instances[m]? = some .p) :
    (⟨m, 0⟩ : Occurrence) ∈ δ.endpoints ∧ (⟨m, 1⟩ : Occurrence) ∈ δ.endpoints :=
  ⟨h.complete ⟨m, 0⟩ plusB (by simp [literal, item, hm, Φ]) hok.plusB,
    h.complete ⟨m, 1⟩ minusB (by simp [literal, item, hm, Φ]) hok.minusB⟩

/-- Every instance is an instance of `p`. -/
def AllP (δ : Interaction Cl) : Prop :=
  ∀ m < δ.instances.length, δ.instances[m]? = some .p

/-- **An admissible interaction over `Φ` on `{b}` has only instances of `p`, or is a single
cap.** Caps have no literal with the symbol `b`, so no link reaches them. -/
theorem first_cases {δ : Interaction Cl} (h : δ.Admissible Φ onlyB) :
    AllP δ ∨ ∃ cap, δ = single (Cl.cap cap) := by
  by_cases hall : AllP δ
  · exact Or.inl hall
  · right
    obtain ⟨a, ha, hna⟩ : ∃ a < δ.instances.length, δ.instances[a]? ≠ some .p :=
      Classical.byContradiction fun hne => hall fun m hm =>
        Classical.byContradiction fun hm' => hne ⟨m, hm, hm'⟩
    have hnp : ∀ m < δ.instances.length, δ.instances[m]? ≠ some .p := by
      intro m hm
      refine mem_of_closed (S := fun n => δ.instances[n]? ≠ some .p) h.connected ?_ ha hna hm
      intro l hl
      obtain ⟨⟨h₁, h₂⟩, -⟩ := link_first h hl
      show δ.instances[l.1.inst]? ≠ some .p ↔ δ.instances[l.2.inst]? ≠ some .p
      rw [h₁, h₂]
    have hl : δ.links = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
      hnp _ (h.inst_lt_of_mem_links hl).1 (link_first h hl).1.1
    obtain ⟨s, rfl⟩ := h.eq_single hl
    cases s with
    | p => exact (hnp 0 (by simp) rfl).elim
    | cap cap => exact ⟨cap, rfl⟩

/-- **The interactions over `Φ` with only instances of `p` are cycles.** -/
theorem isomorphic_cycle (hok : FirstOK c) {δ : Interaction Cl} (h : δ.Accepted Φ onlyB c)
    (hp : AllP δ) : Isomorphic (cycleAt .p δ.instances.length) δ := by
  have hadm := h.admissible
  exact isomorphic_cycleAt hp (fun l hl => (link_first hadm hl).2)
    (fun l hl => hadm.inst_lt_of_mem_links hl) (fun m hm => first_linked hok h (hp m hm))
    hadm.disjoint hadm.connected hadm.nonempty

/-- The loop: one instance of `p`, its `+b(x)` linked to its `−b(x)`. -/
theorem loop_accepted (hok : FirstOK c) : (loopAt Cl.p).Accepted Φ onlyB c := by
  have hadm : (loopAt Cl.p).Admissible Φ onlyB :=
    { nonempty := by simp [loopAt]
      complementary := by
        intro l hl
        simp only [loopAt, List.mem_singleton] at hl
        subst hl
        exact ⟨plusB, minusB, rfl, rfl, rfl, complementary_plusB_minusB⟩
      disjoint := by decide
      connected := loopAt_connected _ }
  refine ⟨hadm, solvable_of_varArgs varArgs_Φ _, fun o a ha hreq => ?_⟩
  have hinst : o.inst = 0 := by
    have := inst_lt_of_literal_eq_some ha
    simp only [loopAt, List.length_singleton] at this
    omega
  rcases literal_Φ ha with ⟨-, ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, rfl⟩
  · rw [Occurrence.eq_mk hinst hp]
    decide
  · rw [Occurrence.eq_mk hinst hp]
    decide
  · exact absurd hreq hok.plusA
  · exact absurd hreq hok.minusA

/-- **The cycles of instances of `p` are accepted.** -/
theorem cycle_accepted (hok : FirstOK c) {k : Nat} (hk : 0 < k) :
    (cycleAt Cl.p k).Accepted Φ onlyB c :=
  cycleAt_accepted (loop_accepted hok) hk

/-- **A cap alone is accepted.** -/
theorem cap_accepted (hok : FirstOK c) (cap : Cap) : (single (Cl.cap cap)).Accepted Φ onlyB c :=
  single_accepted fun k a hk => by
    rcases clause_literal hk with ⟨h, -⟩ | ⟨-, -, rfl⟩
    · exact nomatch h
    · exact hok.minusA

/-- In an accepted interaction over `Φ` with only instances of `p`, the unlinked occurrences are
the positions `2`. -/
theorem mem_unlinked_first (hok : FirstOK c) {δ : Interaction Cl} (h : δ.Accepted Φ onlyB c)
    (hp : AllP δ) {o : Occurrence} :
    o ∈ δ.unlinked Φ ↔ o.inst < δ.instances.length ∧ o.pos = 2 := by
  constructor
  · intro ho
    obtain ⟨⟨x, hx⟩, hn⟩ := mem_unlinked_iff.1 ho
    have hlt := inst_lt_of_item_eq_some hx
    refine ⟨hlt, ?_⟩
    obtain ⟨i, hi, hk⟩ := item_eq_some.1 hx
    rw [hp _ hlt, Option.some.injEq] at hi
    subst hi
    have hpos : o.pos < 3 := by
      have := (List.getElem?_eq_some_iff.1 hk).1
      simpa [Φ] using this
    have h01 := first_linked hok h (hp _ hlt)
    rcases (by omega : o.pos = 0 ∨ o.pos = 1 ∨ o.pos = 2) with h0 | h1 | h2
    · exact (hn (by rw [Occurrence.eq_mk rfl h0]; exact h01.1)).elim
    · exact (hn (by rw [Occurrence.eq_mk rfl h1]; exact h01.2)).elim
    · exact h2
  · rintro ⟨hlt, h2⟩
    have hlit : δ.literal Φ o = some plusA := by
      rw [Occurrence.eq_mk rfl h2]
      simp [literal, item, hp _ hlt, Φ]
    refine mem_unlinked_iff.2 ⟨⟨_, literal_eq_some.1 hlit⟩, fun hmem => ?_⟩
    obtain ⟨l, hl, hlo⟩ := mem_endpoints.1 hmem
    obtain ⟨-, hpos⟩ := link_first h.admissible hl
    rcases hlo with rfl | rfl <;> omega

/-- **The resolvent of an accepted interaction over `Φ` with `k` instances of `p` is `k` literals
`+a(w)`**, each with a variable as its argument. -/
theorem resolvent_first (hok : FirstOK c) {δ : Interaction Cl} (h : δ.Accepted Φ onlyB c)
    (hp : AllP δ) :
    (δ.resolvent Φ).length = δ.instances.length ∧
      ∀ x ∈ δ.resolvent Φ, ∃ w, x = .literal ⟨.pos, .a, .var w⟩ := by
  constructor
  · have hperm : (δ.unlinked Φ).Perm
        ((List.range δ.instances.length).map fun m => (⟨m, 2⟩ : Occurrence)) := by
      refine (List.perm_ext_iff_of_nodup unlinked_nodup ?_).2 fun o => ?_
      · rw [List.Nodup, List.pairwise_map]
        exact List.Pairwise.imp (fun hab e => hab (congrArg Occurrence.inst e)) List.nodup_range
      · rw [mem_unlinked_first hok h hp]
        simp only [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨hlt, h2⟩
          exact ⟨o.inst, hlt, (Occurrence.eq_mk rfl h2).symm⟩
        · rintro ⟨m, hm, rfl⟩
          exact ⟨hm, rfl⟩
    rw [resolvent, length_resolventWith, hperm.length_eq, List.length_map, List.length_range]
  · intro x hx
    obtain ⟨μ, hμ, hvar⟩ := unifier_var_of_varArgs varArgs_Φ δ
    rw [resolvent, hμ, Option.getD_some] at hx
    obtain ⟨o, ho, y, hy, rfl⟩ := mem_resolventWith.1 hx
    obtain ⟨hlt, h2⟩ := (mem_unlinked_first hok h hp).1 ho
    rw [Occurrence.eq_mk rfl h2] at hy
    have hy' : y = .literal plusA := by
      simp only [item, hp _ hlt, Option.bind_some, Φ, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hy
      exact hy.symm
    subst hy'
    obtain ⟨u, hu⟩ := hvar (slot o.inst 1)
    exact ⟨u, by simp [Item.rename, Item.subst, Literal.subst, plusA, hu]⟩

/-- **The resolvent of a cap alone is the cap, renamed.** -/
theorem resolvent_single_cap (cap : Cap) :
    ∃ u, (single (Cl.cap cap)).resolvent Φ =
      [.literal ⟨.neg, .a, .var u⟩, .term (.pair (.symbol cap.sym) (.var u))] := by
  obtain ⟨μ, hμ, hvar⟩ := unifier_var_of_varArgs varArgs_Φ (single (Cl.cap cap))
  obtain ⟨u, hu⟩ := hvar (slot 0 0)
  refine ⟨u, ?_⟩
  rw [resolvent, hμ, Option.getD_some, resolventWith_single]
  simp [Φ, minusA, Item.rename, Item.subst, Literal.subst, hu]

/-- The class of the cycle of `k ≥ 1` instances of `p`. -/
noncomputable def cycleClass (hok : FirstOK c) (k : Nat) (hk : 0 < k) : Execution Φ onlyB c :=
  Execution.mk Φ onlyB c (cycleAt .p k) (cycle_accepted hok hk)

/-- The class of the 2-cycle. -/
noncomputable def κ₂ (hok : FirstOK c) : Execution Φ onlyB c :=
  cycleClass hok 2 (by decide)

/-- The class of a cap alone. -/
noncomputable def κCap (hok : FirstOK c) (cap : Cap) : Execution Φ onlyB c :=
  Execution.mk Φ onlyB c (single (Cl.cap cap)) (cap_accepted hok cap)

/-- The representative of the class of a cap alone is the cap alone. -/
theorem rep_κCap (hok : FirstOK c) (cap : Cap) :
    Execution.rep Φ onlyB c (κCap hok cap) = single (Cl.cap cap) :=
  eq_single_of_isomorphic (Execution.isomorphic_rep Φ onlyB c _ (cap_accepted hok cap))

/-- **Every class of the first stage is the class of a cap alone, or has only instances of
`p`.** -/
theorem class_cases (hok : FirstOK c) (κ : Execution Φ onlyB c) :
    AllP (Execution.rep Φ onlyB c κ) ∨ ∃ cap, κ = κCap hok cap := by
  rcases first_cases (Execution.rep_accepted Φ onlyB c κ).admissible with hp | ⟨cap, hcap⟩
  · exact Or.inl hp
  · refine Or.inr ⟨cap, Execution.eq_mk_of_isomorphic (cap_accepted hok cap) ?_⟩
    rw [hcap]
    exact Isomorphic.refl _

/-- **A class with only instances of `p` is the class of the cycle with as many instances.** -/
theorem eq_cycleClass (hok : FirstOK c) (κ : Execution Φ onlyB c)
    (hp : AllP (Execution.rep Φ onlyB c κ)) {k : Nat}
    (hk : (Execution.rep Φ onlyB c κ).instances.length = k) (hk' : 0 < k) :
    κ = cycleClass hok k hk' := by
  subst hk
  exact Execution.eq_mk_of_isomorphic _
    (isomorphic_cycle hok (Execution.rep_accepted Φ onlyB c κ) hp).symm

theorem length_rep_κ₂ (hok : FirstOK c) :
    (Execution.rep Φ onlyB c (κ₂ hok)).instances.length = 2 := by
  obtain ⟨e⟩ := Execution.isomorphic_rep Φ onlyB c (cycleAt .p 2) (cycle_accepted hok (by decide))
  have e' := e.instances_length_eq
  rw [cycleAt_length] at e'
  exact e'.symm

theorem κCap_ne (hok : FirstOK c) : κCap hok .d ≠ κCap hok .e := fun h => by
  have := isomorphic_single_iff.1 ((Execution.mk_eq_mk_iff _ _).1 h)
  exact nomatch this

theorem κ₂_ne_κCap (hok : FirstOK c) (cap : Cap) : κ₂ hok ≠ κCap hok cap := fun h => by
  obtain ⟨e⟩ := (Execution.mk_eq_mk_iff _ _).1 h
  have := e.instances_length_eq
  simp [cycleAt_length] at this

theorem allP_rep_κ₂ (hok : FirstOK c) : AllP (Execution.rep Φ onlyB c (κ₂ hok)) := by
  rcases class_cases hok (κ₂ hok) with hp | ⟨cap, h⟩
  · exact hp
  · exact absurd h (κ₂_ne_κCap hok cap)

theorem not_allP_single (cap : Cap) : ¬ AllP (single (Cl.cap cap)) := fun h => by
  have := h 0 (by simp)
  simp at this

end First

/-! ## The staged programme and the direct programme -/

/-- **The staged programme**: the resolvent of each class of the first stage, and no other clause
(`Staging.noRest`). -/
noncomputable abbrev T (c : Completion) : Empty ⊕ Execution Φ onlyB c → Clause Sym :=
  staged noRest Φ (Execution.rep Φ onlyB c)

/-- **The direct programme**: `Φ`, indexed by `Empty ⊕ Cl` as the direct programme of a staging
with no other clause. -/
abbrev D : Empty ⊕ Cl → Clause Sym :=
  direct noRest Φ

/-- Every literal of the staged programme has a variable as its argument. -/
theorem varArgs_T {c : Completion} : VarArgs (T c) := by
  rintro (e | κ) k x h
  · exact e.elim
  · exact resolvent_varArgs varArgs_Φ _ (List.mem_of_getElem? h)

/-- Every literal of the direct programme has a variable as its argument. -/
theorem varArgs_D : VarArgs D := by
  rintro (e | i) k x h
  · exact e.elim
  · exact varArgs_Φ i k x h

section Staged

variable {c : Completion}

/-- A staged clause from a class with only instances of `p`: a piece. -/
def Piece (s : Empty ⊕ Execution Φ onlyB c) : Prop :=
  ∃ κ, s = .inr κ ∧ AllP (Execution.rep Φ onlyB c κ)

/-- The width of a staged clause: the number of instances of the representative of its class. -/
noncomputable def width : Empty ⊕ Execution Φ onlyB c → Nat
  | .inl _ => 0
  | .inr κ => (Execution.rep Φ onlyB c κ).instances.length

/-- **A piece of width `k` is `k` literals `+a(w)`.** -/
theorem staged_piece (hok : FirstOK c) {κ : Execution Φ onlyB c}
    (hp : AllP (Execution.rep Φ onlyB c κ)) :
    (T c (.inr κ)).length = width (.inr κ) ∧
      ∀ x ∈ T c (.inr κ), ∃ w, x = .literal ⟨.pos, .a, .var w⟩ :=
  resolvent_first hok (Execution.rep_accepted Φ onlyB c κ) hp

/-- **The staged clause of a cap is the cap, renamed.** -/
theorem staged_cap (hok : FirstOK c) (cap : Cap) :
    ∃ u, T c (.inr (κCap hok cap)) =
      [.literal ⟨.neg, .a, .var u⟩, .term (.pair (.symbol cap.sym) (.var u))] := by
  show ∃ u, (Execution.rep Φ onlyB c (κCap hok cap)).resolvent Φ = _
  rw [rep_κCap]
  exact resolvent_single_cap cap

/-- **The staged clause of the 2-cycle is two literals `+a(w)`.** -/
theorem staged_κ₂ (hok : FirstOK c) :
    ∃ w₀ w₁, T c (.inr (κ₂ hok)) =
      [.literal ⟨.pos, .a, .var w₀⟩, .literal ⟨.pos, .a, .var w₁⟩] := by
  obtain ⟨hlen, hall⟩ := staged_piece hok (allP_rep_κ₂ hok)
  have h2 := hlen.trans (length_rep_κ₂ hok)
  obtain ⟨x₀, x₁, hT⟩ : ∃ x₀ x₁, T c (.inr (κ₂ hok)) = [x₀, x₁] := by
    generalize T c (.inr (κ₂ hok)) = l at h2
    match l, h2 with
    | [x₀, x₁], _ => exact ⟨x₀, x₁, rfl⟩
  obtain ⟨w₀, hw₀⟩ := hall x₀ (by rw [hT]; simp)
  obtain ⟨w₁, hw₁⟩ := hall x₁ (by rw [hT]; simp)
  exact ⟨w₀, w₁, by rw [hT, hw₀, hw₁]⟩

theorem staged_cases (hok : FirstOK c) (s : Empty ⊕ Execution Φ onlyB c) :
    Piece s ∨ ∃ cap, s = .inr (κCap hok cap) := by
  rcases s with e | κ
  · exact e.elim
  · rcases class_cases hok κ with hp | ⟨cap, rfl⟩
    · exact Or.inl ⟨κ, rfl, hp⟩
    · exact Or.inr ⟨cap, rfl⟩

theorem not_piece_cap (hok : FirstOK c) (cap : Cap) :
    ¬ Piece (.inr (κCap hok cap) : Empty ⊕ Execution Φ onlyB c) := by
  rintro ⟨κ, h, hp⟩
  obtain rfl := Sum.inr.inj h
  rw [rep_κCap] at hp
  exact not_allP_single cap hp

/-- **The literals of the staged programme.** -/
theorem staged_literal (hok : FirstOK c) {s : Empty ⊕ Execution Φ onlyB c} {k : Nat}
    {x : Literal Sym} (h : (T c s)[k]? = some (.literal x)) :
    (Piece s ∧ k < width s ∧ ∃ w, x = ⟨.pos, .a, .var w⟩) ∨
      ((∃ cap, s = .inr (κCap hok cap)) ∧ k = 0 ∧ ∃ u, x = ⟨.neg, .a, .var u⟩) := by
  rcases staged_cases hok s with ⟨κ, rfl, hp⟩ | ⟨cap, rfl⟩
  · left
    obtain ⟨hlen, hall⟩ := staged_piece hok hp
    refine ⟨⟨κ, rfl, hp⟩, ?_, ?_⟩
    · rw [← hlen]
      exact (List.getElem?_eq_some_iff.1 h).1
    · obtain ⟨w, hw⟩ := hall _ (List.mem_of_getElem? h)
      exact ⟨w, Item.literal.inj hw⟩
  · right
    obtain ⟨u, hu⟩ := staged_cap hok cap
    rw [hu] at h
    rcases k with _ | _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at h
      exact ⟨⟨cap, rfl⟩, rfl, u, h.symm⟩
    · simp at h
    · simp at h

theorem literal_staged (hok : FirstOK c) {ε : Interaction (Empty ⊕ Execution Φ onlyB c)}
    {o : Occurrence} {x : Literal Sym} (h : ε.literal (T c) o = some x) :
    ((∃ s, ε.instances[o.inst]? = some s ∧ Piece s ∧ o.pos < width s) ∧
        ∃ w, x = ⟨.pos, .a, .var w⟩) ∨
      ((∃ cap, ε.instances[o.inst]? = some (.inr (κCap hok cap))) ∧ o.pos = 0 ∧
        ∃ u, x = ⟨.neg, .a, .var u⟩) := by
  obtain ⟨s, hs, hk⟩ := item_eq_some.1 (literal_eq_some.1 h)
  rcases staged_literal hok hk with ⟨hP, hw, hx⟩ | ⟨⟨cap, rfl⟩, h0, hx⟩
  · exact Or.inl ⟨⟨s, hs, hP, hw⟩, hx⟩
  · exact Or.inr ⟨⟨cap, hs⟩, h0, hx⟩

end Staged

/-! ## The two settings -/

/-- The completions of the second stage: every literal with the symbol `a` and a variable as its
argument is required. -/
def StagedOK (c : Completion) : Prop :=
  ∀ x : Literal Sym, x.symbol = .a → (∃ w, x.arg = .var w) → c.Requires (T c) aAndB x

theorem stagedOK_maximal : StagedOK .maximal := by
  intro x hx hw
  refine ⟨Or.inl hx, ?_⟩
  cases hs : x.sign with
  | pos =>
    obtain ⟨u, hu⟩ := staged_cap firstOK_maximal .d
    refine ⟨.inr (κCap firstOK_maximal .d), 0, ⟨.neg, .a, .var u⟩, by rw [hu]; rfl, ?_⟩
    exact Literal.complementary_of_vars (by rw [hs]; simp) hx hw ⟨u, rfl⟩
  | neg =>
    obtain ⟨w₀, w₁, hT⟩ := staged_κ₂ firstOK_maximal
    refine ⟨.inr (κ₂ firstOK_maximal), 0, ⟨.pos, .a, .var w₀⟩, by rw [hT]; rfl, ?_⟩
    exact Literal.complementary_of_vars (by rw [hs]; simp) hx hw ⟨w₀, rfl⟩

theorem stagedOK_closed : StagedOK .closed :=
  fun _ hx _ => Or.inl hx

/-- The completions of the direct execution: every literal of `Φ` is required. -/
def DirectOK (c : Completion) : Prop :=
  ∀ x, (x = plusB ∨ x = minusB ∨ x = plusA ∨ x = minusA) → c.Requires D aAndB x

theorem directOK_maximal : DirectOK .maximal := by
  rintro x (rfl | rfl | rfl | rfl)
  · exact ⟨Or.inr rfl, .inr .p, 1, minusB, rfl, complementary_plusB_minusB⟩
  · exact ⟨Or.inr rfl, .inr .p, 0, plusB, rfl, complementary_plusB_minusB.symm⟩
  · exact ⟨Or.inl rfl, .inr (.cap .d), 0, minusA, rfl, complementary_plusA_minusA⟩
  · exact ⟨Or.inl rfl, .inr .p, 2, plusA, rfl, complementary_plusA_minusA.symm⟩

theorem directOK_closed : DirectOK .closed := by
  rintro x (rfl | rfl | rfl | rfl)
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- **The two settings**: structural maximality in both stages and in the direct execution, or
closure in all three. -/
structure Setting (c : Completion) : Prop where
  first : FirstOK c
  staged : StagedOK c
  direct : DirectOK c

theorem Setting.maximal : Setting .maximal :=
  ⟨firstOK_maximal, stagedOK_maximal, directOK_maximal⟩

theorem Setting.closed : Setting .closed :=
  ⟨firstOK_closed, stagedOK_closed, directOK_closed⟩

/-! ## The direct execution -/

section Direct

variable {c : Completion}

theorem literal_direct {δ : Interaction (Empty ⊕ Cl)} {o : Occurrence} {x : Literal Sym}
    (h : δ.literal D o = some x) :
    (δ.instances[o.inst]? = some (.inr .p) ∧
        ((o.pos = 0 ∧ x = plusB) ∨ (o.pos = 1 ∧ x = minusB) ∨ (o.pos = 2 ∧ x = plusA))) ∨
      ((∃ cap, δ.instances[o.inst]? = some (.inr (.cap cap))) ∧ o.pos = 0 ∧ x = minusA) := by
  obtain ⟨s, hs, hk⟩ := item_eq_some.1 (literal_eq_some.1 h)
  rcases s with e | i
  · exact e.elim
  · rcases clause_literal (i := i) hk with ⟨rfl, h'⟩ | ⟨⟨cap, rfl⟩, h0, rfl⟩
    · exact Or.inl ⟨hs, h'⟩
    · exact Or.inr ⟨⟨cap, hs⟩, h0, rfl⟩

/-- **The direct class of `[d(u), e(v)]`**: the 2-cycle of instances of `p`, its first `+a(y)`
capped by `[−a(z), d(z)]` and its second by `[−a(z), e(z)]`. -/
def U₀ : Interaction (Empty ⊕ Cl) :=
  cappedPair (.inr .p) (.inr (.cap .d)) (.inr (.cap .e))

theorem unlinked_U₀ : U₀.unlinked D = [⟨2, 1⟩, ⟨3, 1⟩] := by
  decide

theorem U₀_accepted : U₀.Accepted D aAndB c := by
  have hadm : U₀.Admissible D aAndB :=
    { nonempty := by simp [U₀, cappedPair]
      complementary := by
        intro l hl
        simp only [U₀, cappedPair, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact ⟨plusB, minusB, rfl, rfl, Or.inr rfl, complementary_plusB_minusB⟩
        · exact ⟨plusB, minusB, rfl, rfl, Or.inr rfl, complementary_plusB_minusB⟩
        · exact ⟨plusA, minusA, rfl, rfl, Or.inl rfl, complementary_plusA_minusA⟩
        · exact ⟨plusA, minusA, rfl, rfl, Or.inl rfl, complementary_plusA_minusA⟩
      disjoint := by decide
      connected := by
        intro n hn
        simp only [U₀, cappedPair, List.length_cons, List.length_nil] at hn
        have h01 : U₀.Reaches 0 1 :=
          .single ⟨(⟨0, 0⟩, ⟨1, 1⟩), by simp [U₀, cappedPair], Or.inl ⟨rfl, rfl⟩⟩
        match n, hn with
        | 0, _ => exact .refl 0
        | 1, _ => exact h01
        | 2, _ => exact .single ⟨(⟨0, 2⟩, ⟨2, 0⟩), by simp [U₀, cappedPair], Or.inl ⟨rfl, rfl⟩⟩
        | 3, _ => exact h01.tail ⟨(⟨1, 2⟩, ⟨3, 0⟩), by simp [U₀, cappedPair], Or.inl ⟨rfl, rfl⟩⟩ }
  refine ⟨hadm, solvable_of_varArgs varArgs_D _, complete_of_unlinked fun o ho a ha => ?_⟩
  rw [unlinked_U₀] at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> simp [literal, item, U₀, cappedPair, direct, Φ] at ha

theorem resolvent_U₀ : DE (U₀.resolvent D) := by
  rw [resolvent, resolventWith_of_unlinked_pair unlinked_U₀ rfl rfl]
  exact Clause.TwoTerms.of_pair ((Headed.subst ⟨_, rfl⟩ _).subst _)
    ((Headed.subst ⟨_, rfl⟩ _).subst _)

/-- **Every accepted interaction over the direct programme with the resolvent `[d(u), e(v)]` is the
capped 2-cycle.** -/
theorem isomorphic_U₀ (hok : DirectOK c) {δ : Interaction (Empty ⊕ Cl)}
    (h : δ.Accepted D aAndB c) (hE : DE (δ.resolvent D)) : Isomorphic U₀ δ := by
  have hadm := h.admissible
  have hlit : ∀ o x, δ.literal D o = some x → o ∈ δ.endpoints := by
    intro o x hx
    refine h.complete o x hx (hok x ?_)
    rcases literal_direct hx with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hterm : ∀ o t, δ.item D o = some (.term t) →
      (δ.instances[o.inst]? = some (.inr (.cap .d)) ∧ o.pos = 1 ∧ Headed .d t) ∨
        (δ.instances[o.inst]? = some (.inr (.cap .e)) ∧ o.pos = 1 ∧ Headed .e t) := by
    intro o t ht
    obtain ⟨s, hs, hk⟩ := item_eq_some.1 ht
    rcases o with ⟨n, k⟩
    rcases s with e | _ | cap
    · exact e.elim
    · rcases k with _ | _ | _ | k <;> simp [direct, Φ] at hk
    · rcases k with _ | _ | k
      · simp [direct, Φ] at hk
      · simp only [direct, Sum.elim_inr, Φ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Item.term.injEq] at hk
        cases cap
        · exact Or.inl ⟨hs, rfl, _, hk.symm⟩
        · exact Or.inr ⟨hs, rfl, _, hk.symm⟩
      · simp [direct, Φ] at hk
  obtain ⟨md, me, hmd, hme, hud, hue⟩ := caps_of_twoTerms (fun _ ρ ht => ht.subst ρ)
    (fun _ ρ ht => ht.subst ρ) (fun _ ht => ht.not_e) (by decide) hadm hlit hterm
    (by rintro s (rfl | rfl) <;> exact ⟨_, rfl⟩) hE
  refine isomorphic_cappedPair (by decide) (by decide) (by decide) ?_ ?_ ?_ hmd hme hud hue
    (fun l hl => (hadm.inst_lt_of_mem_links hl).1) hadm.disjoint hadm.connected
  · intro l hl
    obtain ⟨x, y, hx, hy, -, hxy⟩ := hadm.complementary l hl
    rcases literal_direct hx with
      ⟨h₁, ⟨p₁, rfl⟩ | ⟨p₁, rfl⟩ | ⟨p₁, rfl⟩⟩ | ⟨⟨k₁, h₁⟩, p₁, rfl⟩ <;>
      rcases literal_direct hy with
        ⟨h₂, ⟨p₂, rfl⟩ | ⟨p₂, rfl⟩ | ⟨p₂, rfl⟩⟩ | ⟨⟨k₂, h₂⟩, p₂, rfl⟩
    all_goals first
      | exact Or.inl (Or.inl ⟨h₁, p₁, h₂, p₂⟩)
      | exact Or.inr (Or.inl ⟨h₂, p₂, h₁, p₁⟩)
      | exact Or.inl (Or.inr ⟨h₁, p₁, by cases k₂ <;> simp [h₂], p₂⟩)
      | exact Or.inr (Or.inr ⟨h₂, p₂, by cases k₁ <;> simp [h₁], p₁⟩)
      | (simp [Literal.Complementary, plusB, minusB, plusA, minusA] at hxy; done)
  · intro m hm j hj
    match j, hj with
    | 0, _ => exact hlit ⟨m, 0⟩ plusB (by simp [literal, item, hm, direct, Φ])
    | 1, _ => exact hlit ⟨m, 1⟩ minusB (by simp [literal, item, hm, direct, Φ])
    | 2, _ => exact hlit ⟨m, 2⟩ plusA (by simp [literal, item, hm, direct, Φ])
  · intro m hm
    rcases hm with hm | hm
    · exact hlit ⟨m, 0⟩ minusA (by simp [literal, item, hm, direct, Φ])
    · exact hlit ⟨m, 0⟩ minusA (by simp [literal, item, hm, direct, Φ])

/-- **The direct execution has exactly one class with the resolvent `[d(u), e(v)]`**: the capped
2-cycle. -/
theorem direct_classes (hok : DirectOK c) : Execution.ListsClasses D aAndB c DE [U₀] where
  accepted δ hδ := by
    rw [List.mem_singleton] at hδ
    subst hδ
    exact U₀_accepted
  resolvent δ hδ := by
    rw [List.mem_singleton] at hδ
    subst hδ
    exact resolvent_U₀
  pairwise := List.pairwise_singleton _ _
  complete δ hδ hE := ⟨U₀, List.mem_singleton_self _, (isomorphic_U₀ hok hδ hE).symm⟩

end Direct

/-! ## The staged execution -/

section StagedClasses

variable {c : Completion}

/-- **A staged class of `[d(u), e(v)]`**: the resolvent of the 2-cycle, its position `0` capped by
the staged `[−a(z), d(z)]` and its position `1` by the staged `[−a(z), e(z)]`. -/
noncomputable def S₁ (hok : FirstOK c) : Interaction (Empty ⊕ Execution Φ onlyB c) :=
  capped (.inr (κ₂ hok)) (.inr (κCap hok .d)) (.inr (κCap hok .e))

/-- **The other staged class of `[d(u), e(v)]`**: position `0` capped by the staged `[−a(z), e(z)]`
and position `1` by the staged `[−a(z), d(z)]`. -/
noncomputable def S₂ (hok : FirstOK c) : Interaction (Empty ⊕ Execution Φ onlyB c) :=
  capped (.inr (κ₂ hok)) (.inr (κCap hok .e)) (.inr (κCap hok .d))

theorem unlinked_capped (hok : FirstOK c) (u v : Cap) :
    (capped (.inr (κ₂ hok)) (.inr (κCap hok u)) (.inr (κCap hok v))).unlinked (T c) =
      [⟨1, 1⟩, ⟨2, 1⟩] := by
  rw [unlinked_congr
    (P' := fun _ : Empty ⊕ Execution Φ onlyB c => ([.term (.symbol .d), .term (.symbol .d)] :
      Clause Sym)) ?_]
  · rfl
  · intro s hs
    simp only [capped, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · obtain ⟨w₀, w₁, h⟩ := staged_κ₂ hok
      rw [h]
      rfl
    · obtain ⟨w, h⟩ := staged_cap hok u
      rw [h]
      rfl
    · obtain ⟨w, h⟩ := staged_cap hok v
      rw [h]
      rfl

theorem capped_accepted (hs : Setting c) (u v : Cap) :
    (capped (.inr (κ₂ hs.first)) (.inr (κCap hs.first u)) (.inr (κCap hs.first v))).Accepted
      (T c) aAndB c := by
  have hok := hs.first
  obtain ⟨w₀, w₁, hw⟩ := staged_κ₂ hok
  obtain ⟨u₀, hu⟩ := staged_cap hok u
  obtain ⟨v₀, hv⟩ := staged_cap hok v
  have hadm : (capped (.inr (κ₂ hok)) (.inr (κCap hok u)) (.inr (κCap hok v))).Admissible (T c)
      aAndB :=
    { nonempty := by simp [capped]
      complementary := by
        intro l hl
        simp only [capped, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · refine ⟨⟨.pos, .a, .var w₀⟩, ⟨.neg, .a, .var u₀⟩, ?_, ?_, Or.inl rfl,
            Literal.complementary_of_vars (by simp) rfl ⟨_, rfl⟩ ⟨_, rfl⟩⟩
          · simp [literal, item, capped, hw]
          · simp [literal, item, capped, hu]
        · refine ⟨⟨.pos, .a, .var w₁⟩, ⟨.neg, .a, .var v₀⟩, ?_, ?_, Or.inl rfl,
            Literal.complementary_of_vars (by simp) rfl ⟨_, rfl⟩ ⟨_, rfl⟩⟩
          · simp [literal, item, capped, hw]
          · simp [literal, item, capped, hv]
      disjoint := by
        show (([(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩)] : List Link).flatMap
          fun l => [l.1, l.2]).Nodup
        decide
      connected := by
        intro n hn
        simp only [capped, List.length_cons, List.length_nil] at hn
        match n, hn with
        | 0, _ => exact .refl 0
        | 1, _ => exact .single ⟨(⟨0, 0⟩, ⟨1, 0⟩), by simp [capped], Or.inl ⟨rfl, rfl⟩⟩
        | 2, _ => exact .single ⟨(⟨0, 1⟩, ⟨2, 0⟩), by simp [capped], Or.inl ⟨rfl, rfl⟩⟩ }
  refine ⟨hadm, solvable_of_varArgs varArgs_T _, complete_of_unlinked fun o ho a ha => ?_⟩
  rw [unlinked_capped hok] at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · simp [literal, item, capped, hu] at ha
  · simp [literal, item, capped, hv] at ha

theorem resolvent_capped (hok : FirstOK c) (u v : Cap) :
    ∃ t t', Headed u.sym t ∧ Headed v.sym t' ∧
      (capped (.inr (κ₂ hok)) (.inr (κCap hok u)) (.inr (κCap hok v))).resolvent (T c) =
        [.term t, .term t'] := by
  obtain ⟨u₀, hu⟩ := staged_cap hok u
  obtain ⟨v₀, hv⟩ := staged_cap hok v
  rw [resolvent, resolventWith_of_unlinked_pair (unlinked_capped hok u v)
    (x₁ := .term (.pair (.symbol u.sym) (.var u₀))) (x₂ := .term (.pair (.symbol v.sym) (.var v₀)))
    (by simp [item, capped, hu]) (by simp [item, capped, hv])]
  exact ⟨_, _, (Headed.subst ⟨_, rfl⟩ _).subst _, (Headed.subst ⟨_, rfl⟩ _).subst _, rfl⟩

/-- **Every accepted staged interaction with the resolvent `[d(u), e(v)]` is one of the two capped
pieces.** -/
theorem isomorphic_staged (hs : Setting c) {ε : Interaction (Empty ⊕ Execution Φ onlyB c)}
    (h : ε.Accepted (T c) aAndB c) (hE : DE (ε.resolvent (T c))) :
    Isomorphic (S₁ hs.first) ε ∨ Isomorphic (S₂ hs.first) ε := by
  have hok := hs.first
  have hadm := h.admissible
  have hlit : ∀ o x, ε.literal (T c) o = some x → o ∈ ε.endpoints := by
    intro o x hx
    rcases literal_staged hok hx with ⟨-, w, rfl⟩ | ⟨-, -, u, rfl⟩
    · exact h.complete o _ hx (hs.staged _ rfl ⟨w, rfl⟩)
    · exact h.complete o _ hx (hs.staged _ rfl ⟨u, rfl⟩)
  have hterm : ∀ o t, ε.item (T c) o = some (.term t) →
      (ε.instances[o.inst]? = some (.inr (κCap hok .d)) ∧ o.pos = 1 ∧ Headed .d t) ∨
        (ε.instances[o.inst]? = some (.inr (κCap hok .e)) ∧ o.pos = 1 ∧ Headed .e t) := by
    intro o t ht
    obtain ⟨s, hs', hk⟩ := item_eq_some.1 ht
    rcases staged_cases hok s with ⟨κ, rfl, hp⟩ | ⟨cap, rfl⟩
    · obtain ⟨-, hall⟩ := staged_piece hok hp
      obtain ⟨w, hw⟩ := hall _ (List.mem_of_getElem? hk)
      exact nomatch hw
    · obtain ⟨u, hu⟩ := staged_cap hok cap
      rw [hu] at hk
      rcases o with ⟨n, k⟩
      rcases k with _ | _ | k
      · simp at hk
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Item.term.injEq] at hk
        cases cap
        · exact Or.inl ⟨hs', rfl, _, hk.symm⟩
        · exact Or.inr ⟨hs', rfl, _, hk.symm⟩
      · simp at hk
  have hcap : ∀ s, (s = .inr (κCap hok .d) ∨ s = .inr (κCap hok .e)) →
      ∃ t, (T c s)[1]? = some (.term t) := by
    rintro s (rfl | rfl)
    · obtain ⟨u, hu⟩ := staged_cap hok .d
      exact ⟨_, by rw [hu]; rfl⟩
    · obtain ⟨u, hu⟩ := staged_cap hok .e
      exact ⟨_, by rw [hu]; rfl⟩
  obtain ⟨md, me, hmd, hme, hud, hue⟩ := caps_of_twoTerms (fun _ ρ ht => ht.subst ρ)
    (fun _ ρ ht => ht.subst ρ) (fun _ ht => ht.not_e) (fun h => κCap_ne hok (Sum.inr.inj h))
    hadm hlit hterm hcap hE
  have hlink : ∀ l ∈ ε.links,
      PieceKind ε Piece width (.inr (κCap hok .d)) (.inr (κCap hok .e)) l.1 l.2 ∨
        PieceKind ε Piece width (.inr (κCap hok .d)) (.inr (κCap hok .e)) l.2 l.1 := by
    intro l hl
    obtain ⟨x, y, hx, hy, -, hxy⟩ := hadm.complementary l hl
    rcases literal_staged hok hx with ⟨h₁, w₁, rfl⟩ | ⟨⟨k₁, h₁⟩, p₁, u₁, rfl⟩ <;>
      rcases literal_staged hok hy with ⟨h₂, w₂, rfl⟩ | ⟨⟨k₂, h₂⟩, p₂, u₂, rfl⟩
    · exact absurd hxy (by simp [Literal.Complementary])
    · exact Or.inl ⟨h₁, by cases k₂ <;> simp [h₂], p₂⟩
    · exact Or.inr ⟨h₂, by cases k₁ <;> simp [h₁], p₁⟩
    · exact absurd hxy (by simp [Literal.Complementary])
  have hcovw : ∀ m s, ε.instances[m]? = some s → Piece s → ∀ j < width s,
      (⟨m, j⟩ : Occurrence) ∈ ε.endpoints := by
    rintro m s hm ⟨κ, rfl, hp⟩ j hj
    obtain ⟨hlen, hall⟩ := staged_piece hok hp
    have hj' : j < (T c (.inr κ)).length := by rw [hlen]; exact hj
    obtain ⟨w, hw⟩ := hall _ (List.getElem_mem hj')
    refine hlit ⟨m, j⟩ ⟨.pos, .a, .var w⟩ ?_
    simp only [literal, item, hm, Option.bind_some, List.getElem?_eq_getElem hj', hw]
    rfl
  have hcovc : ∀ m, ε.instances[m]? = some (.inr (κCap hok .d)) ∨
      ε.instances[m]? = some (.inr (κCap hok .e)) → (⟨m, 0⟩ : Occurrence) ∈ ε.endpoints := by
    intro m hm
    rcases hm with hm | hm
    · obtain ⟨u, hu⟩ := staged_cap hok .d
      exact hlit ⟨m, 0⟩ ⟨.neg, .a, .var u⟩ (by simp [literal, item, hm, hu])
    · obtain ⟨u, hu⟩ := staged_cap hok .e
      exact hlit ⟨m, 0⟩ ⟨.neg, .a, .var u⟩ (by simp [literal, item, hm, hu])
  obtain ⟨w, ⟨κ, rfl, hp⟩, hw, hiso⟩ := isomorphic_capped (Piece := Piece) (width := width)
    (not_piece_cap hok .d) (not_piece_cap hok .e) (fun h => κCap_ne hok (Sum.inr.inj h)) hlink
    hcovw hcovc hmd hme hud hue (fun l hl => (hadm.inst_lt_of_mem_links hl).1) hadm.disjoint
    hadm.connected
  have hκ : κ = κ₂ hok := eq_cycleClass hok κ hp hw (by decide)
  subst hκ
  exact hiso

/-- **The staged execution has exactly two classes with the resolvent `[d(u), e(v)]`**: the
resolvent of the 2-cycle capped by the staged caps in either order. -/
theorem staged_classes (hs : Setting c) :
    Execution.ListsClasses (T c) aAndB c DE [S₁ hs.first, S₂ hs.first] where
  accepted ε hε := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hε
    rcases hε with rfl | rfl
    · exact capped_accepted hs _ _
    · exact capped_accepted hs _ _
  resolvent ε hε := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hε
    rcases hε with rfl | rfl
    · obtain ⟨t, t', ht, ht', h⟩ := resolvent_capped hs.first .d .e
      rw [S₁, h]
      exact Clause.TwoTerms.of_pair ht ht'
    · obtain ⟨t, t', ht, ht', h⟩ := resolvent_capped hs.first .e .d
      rw [S₂, h]
      exact Clause.TwoTerms.of_pair_swap ht' ht
  pairwise := List.pairwise_pair.2 (capped_not_isomorphic
    (fun h => κ₂_ne_κCap hs.first .d (Sum.inr.inj h))
    (fun h => κ₂_ne_κCap hs.first .e (Sum.inr.inj h))
    (fun h => κCap_ne hs.first (Sum.inr.inj h)))
  complete ε hε hE := by
    rcases isomorphic_staged hs hε hE with h | h
    · exact ⟨_, List.mem_cons_self .., h.symm⟩
    · exact ⟨_, by simp, h.symm⟩

/-! ## Expansion -/

/-- **The expansion of a staged class of `[d(u), e(v)]` is a direct class of `[d(u), e(v)]`**:
`Staging.expand_spec` gives admissibility, solvability and the resolvent, and a resolvent without
literals leaves no literal unlinked. -/
theorem expand_accepted {ε : Interaction (Empty ⊕ Execution Φ onlyB c)}
    (h : ε.Accepted (T c) aAndB c) (hE : DE (ε.resolvent (T c))) :
    (expand Φ (Execution.rep Φ onlyB c) ε).Accepted D aAndB c ∧
      DE ((expand Φ (Execution.rep Φ onlyB c) ε).resolvent D) := by
  obtain ⟨hadm, hsolv, hvar⟩ := expand_spec (fun _ h => Or.inr h) h.admissible
    (fun κ => (Execution.rep_accepted Φ onlyB c κ).admissible)
    (fun κ => (Execution.rep_accepted Φ onlyB c κ).solvable) h.solvable
  have hE' : DE ((expand Φ (Execution.rep Φ onlyB c) ε).resolvent D) :=
    Clause.TwoTerms.of_variant (fun _ ρ ht => ht.subst ρ) (fun _ ρ ht => ht.subst ρ) hvar hE
  exact ⟨⟨hadm, hsolv, complete_of_linked fun _ _ ha =>
    mem_endpoints_of_noLiteral hE'.noLiteral ha⟩, hE'⟩

/-- **Expansion is not injective on classes**: the two staged classes of `[d(u), e(v)]` are not
isomorphic, but their expansions are, both being the capped 2-cycle. -/
theorem expand_not_injective (hs : Setting c) :
    Isomorphic (expand Φ (Execution.rep Φ onlyB c) (S₁ hs.first))
        (expand Φ (Execution.rep Φ onlyB c) (S₂ hs.first)) ∧
      ¬ Isomorphic (S₁ hs.first) (S₂ hs.first) := by
  have hS := staged_classes hs
  have hU := direct_classes hs.direct
  obtain ⟨h₁, v₁⟩ := expand_accepted (hS.accepted _ (List.mem_cons_self ..))
    (hS.resolvent _ (List.mem_cons_self ..))
  obtain ⟨h₂, v₂⟩ := expand_accepted (hS.accepted (S₂ hs.first) (by simp))
    (hS.resolvent (S₂ hs.first) (by simp))
  obtain ⟨δ₁, hδ₁, i₁⟩ := hU.complete _ h₁ v₁
  obtain ⟨δ₂, hδ₂, i₂⟩ := hU.complete _ h₂ v₂
  rw [List.mem_singleton] at hδ₁ hδ₂
  subst hδ₁ hδ₂
  exact ⟨i₁.trans i₂.symm, List.pairwise_pair.1 hS.pairwise⟩

end StagedClasses

/-! ## The two settings -/

/-- **Structural maximality on `{a, b}`: one direct class of `[d(u), e(v)]`.** -/
theorem direct_maximal : Execution.ListsClasses D aAndB .maximal DE [U₀] :=
  direct_classes directOK_maximal

/-- **Closure on `{a, b}`: one direct class of `[d(u), e(v)]`.** -/
theorem direct_closed : Execution.ListsClasses D aAndB .closed DE [U₀] :=
  direct_classes directOK_closed

/-- **Structural maximality, first on `{b}` and then on `{a, b}`: two staged classes of
`[d(u), e(v)]`.** -/
theorem staged_maximal :
    Execution.ListsClasses (T .maximal) aAndB .maximal DE
      [S₁ firstOK_maximal, S₂ firstOK_maximal] :=
  staged_classes Setting.maximal

/-- **Closure, first on `{b}` and then on `{a, b}`: two staged classes of `[d(u), e(v)]`.** -/
theorem staged_closed :
    Execution.ListsClasses (T .closed) aAndB .closed DE [S₁ firstOK_closed, S₂ firstOK_closed] :=
  staged_classes Setting.closed

end WitnessSymmetryBySymbols

end Examples

end TranscendentalSyntax
