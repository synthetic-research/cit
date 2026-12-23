import TranscendentalSyntax.Execution.Labelled.Embedding

/-!
# Labels at work: a context against the execution of a module

This module computes the paper's Example `ex:enriched`, item 1 (F48): the label of an exposed
value keeps it from being executed alone.

The module is `Ψ = [-c(X), +e(X)] ⊎ [+c(a)]`, with `c` private and `e` public. Its execution
`Exh_P(Ψ)` has one labelled clause, `[(+e(a) | +e(X))]`: the value `+e(a)` labelled by
the literal `+e(X)` it instantiates, and the requirement that `{+e(X)}` presents, the literals
`-e(t)` (`LabelsAtWork.hidden`). The context is `T = [-e(b)] ⊎ [d]`, where `d` is a term
(`LabelsAtWork.context`). All symbols are selected in the final execution.

* **Only `[d]`.** An interaction of `Exh_P(Ψ) ⊎ ι(T)` is accepted exactly when it is the single
  instance of `[d]` (`LabelsAtWork.accepted_iff`). A link would join `+e(a)` and `-e(b)`,
  whose arguments do not unify; without links, an interaction has one instance; alone, the label
  `+e(X)` and the literal `-e(b)` are each complementary to a label of the union, so each is
  required, by the representation invariant, and must be linked. So the execution has one
  class (`LabelsAtWork.class_eq_dClass`), and its residual is `[d]`
  (`LabelsAtWork.residual_dClass`).
* **Labels matter.** With the label forgotten, the single instance of `[+e(a)]` is accepted
  against the context (`LabelsAtWork.plain_value_accepted`): `+e(a)` is complementary to no
  literal of the union. This is the class `[+e(a)]` that plain staging keeps, where the paper
  notes that plain staging gives `{[+e(a)], [-e(b)], [d]}`.

Source: the paper's Example `ex:enriched`, item 1 (F48), and its Figure `fig:labels`. As in the
paper's appendix, `Exh_P(Ψ)` is given as the paper computes it by hand: its computation from
`Ψ` is not proved here. The paper's comparison `Ex(Ψ ⊎ T) = {[d]}` is proved, for the same
clauses over that module's symbols, by `Examples.Eligibility.direct_maximal` and
`Examples.Eligibility.resolvent_direct_d`.
-/

namespace TranscendentalSyntax

namespace LabelsAtWork

/-- The symbols of the example: `c` and `e` head literals, and `a`, `b` and `d` are
constants. -/
inductive Sym where
  | c
  | e
  | a
  | b
  | d
  deriving DecidableEq

/-- `+e(a)`. -/
def eA : Literal Sym := ⟨.pos, .e, .symbol .a⟩

/-- `+e(X)`. -/
def eX : Literal Sym := ⟨.pos, .e, .var 0⟩

/-- `-e(b)`. -/
def eB : Literal Sym := ⟨.neg, .e, .symbol .b⟩

/-- The labelled item `(+e(a) | +e(X))`: the value `+e(a)`, labelled by the literal `+e(X)` it
instantiates. -/
def exposed : LabelledItem Sym where
  value := .literal eA
  label := .literal eX
  isInstance := ⟨fun _ => .symbol .a, rfl⟩

/-- The execution `Exh_P(Ψ)` of `Ψ = [-c(X), +e(X)] ⊎ [+c(a)]` for `P = {c}`, as the
paper computes it: one labelled clause `[(+e(a) | +e(X))]`, and the requirement that its label
and `{+e(X)}` present, the requirement of Paper I's pruned form. -/
def hidden : Programme Unit Sym :=
  Programme.presented (fun _ => [exposed]) fun x => x = eX

/-- The context `T = [-e(b)] ⊎ [d]`, where `d` is a term. -/
def context : Bool → Clause Sym
  | false => [.literal eB]
  | true => [.term (.symbol .d)]

/-- The union `Exh_P(Ψ) ⊎ ι(T)`. -/
def object : Programme (Unit ⊕ Bool) Sym :=
  hidden.union (Programme.embed context)

/-- The interaction with one instance, of `[d]`, and no link. -/
def dInteraction : Interaction (Unit ⊕ Bool) := ⟨[.inr true], []⟩

theorem values_inl (u : Unit) : object.values (.inl u) = [.literal eA] := rfl

theorem values_inr_false : object.values (.inr false) = [.literal eB] := rfl

theorem values_inr_true : object.values (.inr true) = [.term (.symbol .d)] := rfl

theorem labels_inl (u : Unit) : object.labels (.inl u) = [.literal eX] := rfl

theorem labels_inr_false : object.labels (.inr false) = [.literal eB] := rfl

theorem labels_inr_true : object.labels (.inr true) = [.term (.symbol .d)] := rfl

/-- The literal values of the union are `+e(a)` and `-e(b)`. -/
theorem literal_values {δ : Interaction (Unit ⊕ Bool)} {o : Occurrence} {x : Literal Sym}
    (h : δ.literal object.values o = some x) : x = eA ∨ x = eB := by
  obtain ⟨s, -, hx⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp h)
  have hmem := List.mem_of_getElem? hx
  rcases s with u | _ | _
  · rw [values_inl] at hmem
    simp at hmem
    exact Or.inl hmem
  · rw [values_inr_false] at hmem
    simp at hmem
    exact Or.inr hmem
  · rw [values_inr_true] at hmem
    simp at hmem

/-- An accepted interaction has no link: a link would join `+e(a)` and `-e(b)`, whose
arguments do not unify. -/
theorem links_eq_nil {A : Sym → Prop} {δ : Interaction (Unit ⊕ Bool)}
    (h : object.Accepted A δ) : δ.links = [] := by
  cases hl : δ.links with
  | nil => rfl
  | cons l rest =>
      exfalso
      have hmem : l ∈ δ.links := by
        rw [hl]
        exact List.mem_cons_self ..
      obtain ⟨x, y, hx, hy, -, hc⟩ := h.admissible.complementary l hmem
      obtain ⟨ρ, hρ⟩ := h.solvable
      have heq := hρ _ (Interaction.mem_equations_of_mem_links hmem
        (s := x.arg.rename (slot l.1.inst)) (t := y.arg.rename (slot l.2.inst))
        (by simp [Interaction.argument, hx]) (by simp [Interaction.argument, hy]))
      rcases literal_values hx with rfl | rfl <;> rcases literal_values hy with rfl | rfl
      · exact hc.1 rfl
      · simp [eA, eB, Term.rename] at heq
      · simp [eA, eB, Term.rename] at heq
      · exact hc.1 rfl

/-- An accepted interaction has one instance: it has no link, and it is connected. -/
theorem instances_eq {A : Sym → Prop} {δ : Interaction (Unit ⊕ Bool)}
    (h : object.Accepted A δ) : ∃ s, δ.instances = [s] := by
  have hl := links_eq_nil h
  have hreach : ∀ n m, δ.Reaches n m → n = m := by
    intro n m hr
    induction hr with
    | refl => rfl
    | tail _ hadj _ =>
        obtain ⟨l, hl', -⟩ := hadj
        rw [hl] at hl'
        cases hl'
  match hδ : δ.instances with
  | [] => exact absurd hδ h.admissible.nonempty
  | [s] => exact ⟨s, rfl⟩
  | s :: t :: rest =>
      have h1 : 1 < δ.instances.length := by
        rw [hδ]
        simp
      exact absurd (hreach 0 1 (h.admissible.connected 1 h1)) (by decide)

/-- A literal label of an instance alone, complementary to a label, is required, so it keeps
the instance from being accepted alone. -/
private theorem not_accepted_alone {s : Unit ⊕ Bool} {x y : Literal Sym}
    (hx : object.labels s = [.literal x]) (hy : object.IsLabel y)
    (hxy : x.Complementary y) :
    ¬ object.Accepted (fun _ => True) ⟨[s], []⟩ := by
  intro h
  have hlit : (⟨[s], []⟩ : Interaction (Unit ⊕ Bool)).literal object.labels ⟨0, 0⟩ = some x := by
    simp [Interaction.literal, Interaction.item, hx, Item.literal?]
  have hend := h.complete ⟨0, 0⟩ x hlit ⟨trivial, Programme.requirement_of_isLabel hy hxy⟩
  simp [Interaction.endpoints] at hend

/-- **The accepted interactions.** Against the context, an interaction of `Exh_P(Ψ) ⊎ ι(T)`
is accepted exactly when it is the single instance of `[d]`. -/
theorem accepted_iff {δ : Interaction (Unit ⊕ Bool)} :
    object.Accepted (fun _ => True) δ ↔ δ = dInteraction := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := instances_eq h
    have hl := links_eq_nil h
    obtain ⟨insts, links⟩ := δ
    simp only at hs hl
    subst hs hl
    rcases s with u | _ | _
    · refine absurd h (not_accepted_alone (labels_inl u) (y := eB)
        ⟨.inr false, by rw [labels_inr_false]; simp⟩ ?_)
      exact ⟨by decide, rfl, fun _ => .symbol .b, Term.var, rfl⟩
    · refine absurd h (not_accepted_alone labels_inr_false (y := eX)
        ⟨.inl (), by rw [labels_inl]; simp⟩ ?_)
      exact ⟨by decide, rfl, Term.var, fun _ => .symbol .b, rfl⟩
    · rfl
  · rintro rfl
    refine ⟨⟨by simp [dInteraction], by simp [dInteraction], by simp [dInteraction,
      Interaction.endpoints], ?_⟩, ⟨Term.var, ?_⟩, ?_⟩
    · intro n hn
      have : n = 0 := by simpa [dInteraction] using hn
      subst this
      exact .refl 0
    · intro e he
      simp [Interaction.equations, dInteraction] at he
    · intro o x hx
      exfalso
      obtain ⟨s, hs, hx⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp hx)
      have hs' : s = .inr true := by
        simp [dInteraction, List.getElem?_eq_some_iff] at hs
        exact hs.2.symm
      subst hs'
      rw [labels_inr_true] at hx
      have := List.mem_of_getElem? hx
      simp at this

theorem dAccepted : object.Accepted (fun _ => True) dInteraction :=
  accepted_iff.mpr rfl

/-- **Only `[d]`** (the paper's Example `ex:enriched`, item 1). The execution of
`Exh_P(Ψ) ⊎ ι(T)`, with all symbols selected, has one class: that of `[d]` alone. -/
theorem class_eq_dClass (κ : ProgrammeExecution object (fun _ => True)) :
    κ = ProgrammeExecution.mk object _ dInteraction dAccepted := by
  obtain ⟨δ, hδ, rfl⟩ := ProgrammeExecution.exists_mk object _ κ
  have h := accepted_iff.mp hδ
  subst h
  rfl

/-- The residual of the one class is `[d]`. -/
theorem residual_dClass (κ : ProgrammeExecution object (fun _ => True)) :
    ProgrammeExecution.residual object _ κ = [LabelledItem.self (.term (.symbol .d))] := by
  have h := accepted_iff.mp (ProgrammeExecution.rep_accepted object _ κ)
  unfold ProgrammeExecution.residual Programme.residual
  rw [h]
  rfl

/-- The union with the label forgotten: `[+e(a)]` as a plain clause, against the context. -/
def plainProgramme : Unit ⊕ Bool → Clause Sym :=
  Sum.elim (fun _ => [.literal eA]) context

/-- The interaction with one instance, of `[+e(a)]`, and no link. -/
def eAInteraction : Interaction (Unit ⊕ Bool) := ⟨[.inl ()], []⟩

/-- **Labels matter.** With the label forgotten, the single instance of `[+e(a)]` is accepted
against the context: `+e(a)` is complementary to no literal of the union. -/
theorem plain_value_accepted :
    eAInteraction.Accepted plainProgramme (fun _ => True) .maximal := by
  refine Programme.accepted_embed.mp ⟨⟨by simp [eAInteraction], by simp [eAInteraction],
    by simp [eAInteraction, Interaction.endpoints], ?_⟩, ⟨Term.var, ?_⟩, ?_⟩
  · intro n hn
    have : n = 0 := by simpa [eAInteraction] using hn
    subst this
    exact .refl 0
  · intro e he
    simp [Interaction.equations, eAInteraction] at he
  · intro o x hx hlink
    exfalso
    obtain ⟨s, hs, hx⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp hx)
    have hs' : s = .inl () := by
      simp [eAInteraction, List.getElem?_eq_some_iff] at hs
      exact hs.2.symm
    subst hs'
    have hxa : x = eA := by
      have := List.mem_of_getElem? hx
      simpa [Programme.embed_labels, plainProgramme] using this
    subst hxa
    obtain ⟨y, ⟨t, ht⟩, hc⟩ := Programme.requirement_embed.mp hlink.2
    have hy' : y = eA ∨ y = eB := by
      rcases t with u | _ | _
      · simp [plainProgramme] at ht
        exact Or.inl ht
      · simp [plainProgramme, context] at ht
        exact Or.inr ht
      · simp [plainProgramme, context] at ht
    rcases hy' with rfl | rfl
    · exact hc.1 rfl
    · obtain ⟨-, -, ρ, τ, he⟩ := hc
      simp [eA, eB] at he

end LabelsAtWork

end TranscendentalSyntax
