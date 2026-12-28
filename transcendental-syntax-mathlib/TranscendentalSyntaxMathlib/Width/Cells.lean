import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntaxMathlib.Unification.UnifierHeight
import TranscendentalSyntaxMathlib.Width.Rounds

/-!
# Clashes, walks of the cell graph, and ground unifiers

Lemma 7.1 "Clashes and cycles" (RES-071) of Paper IV (Resources), Section 7.1 ("Cells and
heights"), part (2): a matching `Γ` has a ground unifier under which every argument on `R` of
every instance has height at most `d` exactly when it has no clash and no walk of `d + 1` edges in
its cell graph starts at the cell of such an argument. The cells are the classes of `∼`
(`Related`, `Width/Rounds.lean`); the cell graph has an edge from the cell of each pair to the
cell of each of its children.

* **Ground unifiers within a height** (`HasGroundUnifier`): the condition of Definition 7.2
  (RES-072) on one matching, so that `H_d` asks it of every matching
  (`satisfiesHeight_iff_hasGroundUnifier`). One within a height is one within every larger height
  (`HasGroundUnifier.mono`); a solvable matching has one within some height
  (`exists_hasGroundUnifier_of_solvable`); isomorphic matchings have the same ones, up to the
  renaming of the variables of each instance (`HasGroundUnifier.of_iso`).
* **The largest height on `R`** (`heightOnRAt`, `maxHeightOnR`, `height_le_maxHeightOnR`): the
  largest height under a substitution of an argument on `R` of an instance, linked or not, which
  bounds each of them. The least height of a matching (`Width/StepCycleDecision.lean`) and Lean's
  bound of the contraction (`Width/ContractionBound.lean`) are read off it.
* **Clashes and walks** (`Clash`, `WalkFrom`): a clash is a cell with two different symbols, or a
  symbol and a pair; `WalkFrom p n` says that a walk of `n` edges of the cell graph starts at the
  cell of `p`. Walks depend only on the cell (`WalkFrom.of_related`), shorten
  (`WalkFrom.of_add`), and climb from a place to the argument of its occurrence
  (`WalkFrom.to_root`).
* **A unifier is constant on cells** (`Related.subst_eq`), so a clash leaves a matching unsolvable
  (`Clash.not_solvable`), and a walk of `n` edges from the cell of a place gives its term a value
  of height at least `n` under every unifier (`WalkFrom.le_height`).
* **Values of cells** (`cellValue`, the paper's proof of the converse): with a symbol `z` in the
  place of the paper's `nil`, a cell takes its symbol, or the pair of the values of the children
  of one of its pairs, or `z` when it holds only variables; the recursion runs on a fuel. With no
  clash the value depends only on the cell (`cellValue_congr`) and, once the fuel exceeds the
  length of the walks from the cell, not on the fuel (`cellValue_add`). It is ground
  (`absent_cellValue`), of height at most the length of the walks from the cell
  (`height_cellValue_le`), and it is the value of every term of the cell under the substitution
  that sends each variable to the value of its cell (`subst_cellSubst`).
* **Lemma 7.1(2)** (`hasGroundUnifier_of_not_clash`, `hasGroundUnifier_iff`).

Uses, from the core: `Clause`, `Interaction` with `literal`, `links`, `equations`, `Solvable`,
`occurrences`, `Interaction.solves_equations_iff`, `Interaction.argument_eq_some`,
`Interaction.mem_occurrences_iff`, `Interaction.literal_eq_some`,
`Interaction.inst_lt_of_literal_eq_some`, `Interaction.Iso` with `Iso.solves_rename` and
`Iso.literal_relabel`; `FiniteUnification.Solves`, `compose`, `Solves.compose`; `Term` with
`rename` and `subst`, `Term.Absent`, `Term.subst_pair`, `Term.subst_rename`; `Literal` with `arg`
and `symbol`; `ProtectedFork.height`; `slot`, `renameSlots`, `renameSlots_slot`, `Occurrence`
with `inst`, `Occurrence.relabel`, `Occurrence.relabel_inst`. From this package:
`Width/Rounds.lean` (`Place`, `Place.child`, `TermAt`, `TermAt.unique`, `TermAt.child`,
`IsPlace`, `OnR`, `SameNode`, `Base`, `Related`, `related_places`, `sameNode_related`,
`IsMatching.base_link`, `subtermAt`, `subtermAt_cons_eq_some`), `Width/Matchings.lean`
(`IsMatching`, `SatisfiesHeight`, `le_foldr_max`) and `Unification/UnifierHeight.lean`
(`absent_subst_symbol`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- **A ground unifier within height `d`** of one interaction (the condition of Definition 7.2,
RES-072, on one matching): a unifier of its equations whose values are ground, under which every
argument on `R` of every instance, linked or not, has height at most `d`. -/
def HasGroundUnifier (P : ι → Clause Symbol) (R : Symbol → Prop)
    (Γ : TranscendentalSyntax.Interaction ι) (d : Nat) : Prop :=
  ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
    ∀ o a, Γ.literal P o = some a → R a.symbol →
      height ((a.arg.rename (slot o.inst)).subst σ) ≤ d

/-- `H_d` asks for a ground unifier within height `d` of every matching. -/
theorem satisfiesHeight_iff_hasGroundUnifier {P : ι → Clause Symbol} {R : Symbol → Prop}
    {d : Nat} : SatisfiesHeight P R d ↔ ∀ Γ, IsMatching P R Γ → HasGroundUnifier P R Γ d :=
  Iff.rfl

section GroundUnifiers

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- A ground unifier within a height is one within every larger height. -/
theorem HasGroundUnifier.mono {Γ : TranscendentalSyntax.Interaction ι} {d d' : Nat}
    (h : HasGroundUnifier P R Γ d) (hd : d ≤ d') : HasGroundUnifier P R Γ d' :=
  let ⟨σ, hσ, hg, hh⟩ := h
  ⟨σ, hσ, hg, fun o a ho hR => Nat.le_trans (hh o a ho hR) hd⟩

/-- **A solvable matching has a ground unifier within some height**: send every variable of the
values of a unifier to the symbol `z`, and take the largest height of an argument on `R`. -/
theorem exists_hasGroundUnifier_of_solvable (z : Symbol) {Γ : TranscendentalSyntax.Interaction ι}
    (hs : Γ.Solvable P) : ∃ d, HasGroundUnifier P R Γ d := by
  obtain ⟨θ, hθ⟩ := hs
  let σ : Nat → Term Symbol := compose θ fun _ => .symbol z
  let hts : List Nat := (Γ.occurrences P).map fun o =>
    ((Γ.literal P o).map fun a => height ((a.arg.rename (slot o.inst)).subst σ)).getD 0
  refine ⟨hts.foldr max 0, σ, hθ.compose _, fun x y => Unifiers.absent_subst_symbol z y (θ x), ?_⟩
  intro o a ha _
  refine le_foldr_max (List.mem_map.mpr ⟨o, ?_, by simp [ha]⟩)
  exact Interaction.mem_occurrences_iff.mpr ⟨_, Interaction.literal_eq_some.mp ha⟩

/-- **Isomorphic matchings have the same ground unifiers**, up to the renaming of the variables of
each instance to those of its image, within the same height. -/
theorem HasGroundUnifier.of_iso {Γ Γ' : TranscendentalSyntax.Interaction ι}
    (e : Interaction.Iso Γ Γ') {d : Nat} (h : HasGroundUnifier P R Γ' d) :
    HasGroundUnifier P R Γ d := by
  obtain ⟨σ, hσ, hg, hh⟩ := h
  refine ⟨fun v => σ (renameSlots e.toFun v), e.solves_rename P hσ, fun x y => hg _ y, ?_⟩
  intro o a ha hR
  have hlt := Interaction.inst_lt_of_literal_eq_some ha
  have h' := hh (o.relabel e.toFun) a (by rw [e.literal_relabel P hlt]; exact ha) hR
  rw [Term.subst_rename] at h' ⊢
  simpa only [renameSlots_slot, Occurrence.relabel_inst] using h'

end GroundUnifiers

/-! ## The largest height on `R` -/

section HeightsOnR

variable (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]

/-- The height under `μ` of the argument at the occurrence `o` of `Γ`, when `o` holds a literal
whose symbol is in `R`, and `0` otherwise. -/
def heightOnRAt (Γ : TranscendentalSyntax.Interaction ι) (μ : Nat → Term Symbol) (o : Occurrence) :
    Nat :=
  match Γ.literal P o with
  | some a => if R a.symbol then height ((a.arg.rename (slot o.inst)).subst μ) else 0
  | none => 0

/-- The largest height under `μ` of an argument on `R` of an instance of `Γ`, linked or not. -/
def maxHeightOnR (Γ : TranscendentalSyntax.Interaction ι) (μ : Nat → Term Symbol) : Nat :=
  ((Γ.occurrences P).map (heightOnRAt P R Γ μ)).foldr max 0

variable {P R}

/-- At an occurrence of a literal on `R`, `heightOnRAt` is the height of its argument under `μ`. -/
theorem heightOnRAt_of_literal {Γ : TranscendentalSyntax.Interaction ι} {μ : Nat → Term Symbol}
    {o : Occurrence} {a : Literal Symbol} (ha : Γ.literal P o = some a) (hR : R a.symbol) :
    heightOnRAt P R Γ μ o = height ((a.arg.rename (slot o.inst)).subst μ) := by
  simp [heightOnRAt, ha, hR]

/-- **Every argument on `R` of an instance of `Γ` has height under `μ` at most
`maxHeightOnR`.** -/
theorem height_le_maxHeightOnR {Γ : TranscendentalSyntax.Interaction ι} {μ : Nat → Term Symbol}
    {o : Occurrence} {a : Literal Symbol} (ha : Γ.literal P o = some a) (hR : R a.symbol) :
    height ((a.arg.rename (slot o.inst)).subst μ) ≤ maxHeightOnR P R Γ μ := by
  rw [← heightOnRAt_of_literal ha hR]
  exact le_foldr_max (List.mem_map.mpr
    ⟨o, Interaction.mem_occurrences_iff.mpr ⟨_, Interaction.literal_eq_some.mp ha⟩, rfl⟩)

end HeightsOnR

section Cells

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}

/-! ## A unifier is constant on cells -/

/-- **A unifier is constant on cells**: under a unifier of the equations of `Γ`, the terms at two
related places take one value. -/
theorem Related.subst_eq {σ : Nat → Term Symbol} (hσ : Solves (Γ.equations P) σ)
    {p q : Place} (h : Related P R Γ p q) :
    ∀ {s t : Term Symbol}, TermAt P R Γ p s → TermAt P R Γ q t → s.subst σ = t.subst σ := by
  induction h with
  | base hb =>
    intro s t hs ht
    rcases hb with ⟨hl, -, -⟩ | (rfl | ⟨v, hp, hq⟩)
    · obtain ⟨a, ha, -, hs⟩ := hs
      obtain ⟨b, hb, -, ht⟩ := ht
      simp only [subtermAt, Option.some.injEq] at hs ht
      exact Interaction.solves_equations_iff.mp hσ _ hl s t
        (Interaction.argument_eq_some.mpr ⟨a, ha, hs⟩)
        (Interaction.argument_eq_some.mpr ⟨b, hb, ht⟩)
    · rw [hs.unique ht]
    · rw [hs.unique hp, ht.unique hq]
  | child b _ hp hq ih =>
    intro s t hs ht
    have e := ih hp hq
    simp only [Term.subst_pair, Term.pair.injEq] at e
    rw [hs.unique (hp.child b), ht.unique (hq.child b)]
    cases b
    · simpa using e.1
    · simpa using e.2
  | refl =>
    intro s t hs ht
    rw [hs.unique ht]
  | symm _ ih =>
    intro s t hs ht
    exact (ih ht hs).symm
  | trans h₁ _ ih₁ ih₂ =>
    intro s t hs ht
    rcases related_places h₁ with rfl | ⟨-, u, hu⟩
    · exact ih₂ hs ht
    · exact (ih₁ hs hu).trans (ih₂ hu ht)

/-! ## Clashes -/

variable (P R Γ) in
/-- **A clash** (Paper IV, Section 7.1): a cell that holds two different symbols, or a symbol and
a pair. -/
def Clash : Prop :=
  ∃ p q a, Related P R Γ p q ∧ TermAt P R Γ p (.symbol a) ∧
    ((∃ b, b ≠ a ∧ TermAt P R Γ q (.symbol b)) ∨ ∃ l r, TermAt P R Γ q (.pair l r))

/-- A clash leaves the interaction unsolvable. -/
theorem Clash.not_solvable (h : Clash P R Γ) : ¬ Γ.Solvable P := by
  rintro ⟨σ, hσ⟩
  obtain ⟨p, q, a, hpq, hp, (⟨b, hb, hq⟩ | ⟨l, r, hq⟩)⟩ := h
  · have e := hpq.subst_eq hσ hp hq
    simp only [Term.subst_symbol, Term.symbol.injEq] at e
    exact hb e.symm
  · have e := hpq.subst_eq hσ hp hq
    simp at e

/-- With no clash, the symbols of one cell are one symbol. -/
theorem symbol_eq_of_not_clash (hc : ¬ Clash P R Γ) {p q : Place} (h : Related P R Γ p q)
    {a b : Symbol} (hp : TermAt P R Γ p (.symbol a)) (hq : TermAt P R Γ q (.symbol b)) :
    b = a := by
  by_contra hne
  exact hc ⟨p, q, a, h, hp, Or.inl ⟨b, hne, hq⟩⟩

/-- With no clash, a cell with a symbol holds no pair. -/
theorem not_pair_of_not_clash (hc : ¬ Clash P R Γ) {p q : Place} (h : Related P R Γ p q)
    {a : Symbol} (hp : TermAt P R Γ p (.symbol a)) {l r : Term Symbol} :
    ¬ TermAt P R Γ q (.pair l r) :=
  fun hq => hc ⟨p, q, a, h, hp, Or.inr ⟨l, r, hq⟩⟩

/-! ## Walks of the cell graph -/

variable (P R Γ) in
/-- **Walks of the cell graph** (Paper IV, Section 7.1): `WalkFrom p n` when a walk of `n` edges
starts at the cell of `p`, an edge going from the cell of a pair to the cell of one of its
children. -/
def WalkFrom : Place → Nat → Prop
  | _, 0 => True
  | p, n + 1 => ∃ q l r b, Related P R Γ p q ∧ TermAt P R Γ q (.pair l r) ∧
      WalkFrom (q.child b) n

/-- Walks depend only on the cell. -/
theorem WalkFrom.of_related {p p' : Place} (h : Related P R Γ p p') :
    ∀ {n : Nat}, WalkFrom P R Γ p' n → WalkFrom P R Γ p n
  | 0, _ => trivial
  | _ + 1, ⟨q, l, r, b, hq, hpair, hw⟩ => ⟨q, l, r, b, h.trans hq, hpair, hw⟩

/-- A walk of `n + 1` edges begins with a walk of `n` edges. -/
theorem WalkFrom.of_succ : ∀ {n : Nat} {p : Place}, WalkFrom P R Γ p (n + 1) → WalkFrom P R Γ p n
  | 0, _, _ => trivial
  | _ + 1, _, ⟨q, l, r, b, hq, hpair, hw⟩ => ⟨q, l, r, b, hq, hpair, WalkFrom.of_succ hw⟩

/-- A walk of `n + k` edges begins with a walk of `n` edges. -/
theorem WalkFrom.of_add {p : Place} {n : Nat} :
    ∀ {k : Nat}, WalkFrom P R Γ p (n + k) → WalkFrom P R Γ p n
  | 0, h => h
  | _ + 1, h => WalkFrom.of_add (WalkFrom.of_succ h)

/-- A walk from the cell of a pair's child gives one more edge from the cell of the pair. -/
theorem WalkFrom.of_child {p : Place} {l r : Term Symbol} (hp : TermAt P R Γ p (.pair l r))
    (b : Bool) {n : Nat} (h : WalkFrom P R Γ (p.child b) n) : WalkFrom P R Γ p (n + 1) :=
  ⟨p, l, r, b, .refl p, hp, h⟩

/-- **A walk climbs to the argument**: a walk from a place gives a walk, longer by the depth of
the place, from the argument of its occurrence. -/
theorem WalkFrom.to_root : ∀ {α : Address} {o : Occurrence} {n : Nat},
    IsPlace P R Γ ⟨o, α⟩ → WalkFrom P R Γ ⟨o, α⟩ n → WalkFrom P R Γ ⟨o, []⟩ (n + α.length)
  | [], _, _, _, h => h
  | b :: α, o, n, ⟨s, a, ha, hR, hs⟩, h => by
    obtain ⟨l, r, hα, -⟩ := subtermAt_cons_eq_some.mp hs
    have hpair : TermAt P R Γ ⟨o, α⟩ (.pair l r) := ⟨a, ha, hR, hα⟩
    have ih := WalkFrom.to_root hpair.isPlace (WalkFrom.of_child hpair b h)
    simp only [List.length_cons]
    rwa [show n + (α.length + 1) = n + 1 + α.length by omega]

/-- **A walk gives height**: under a unifier, the term at a place from whose cell a walk of `n`
edges starts takes a value of height at least `n`. -/
theorem WalkFrom.le_height {σ : Nat → Term Symbol} (hσ : Solves (Γ.equations P) σ) :
    ∀ {n : Nat} {p : Place} {s : Term Symbol}, WalkFrom P R Γ p n → TermAt P R Γ p s →
      n ≤ height (s.subst σ)
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, _, _, ⟨q, l, r, b, hpq, hq, hw⟩, hs => by
    have e := hpq.subst_eq hσ hs hq
    have ih := WalkFrom.le_height hσ hw (hq.child b)
    rw [e, Term.subst_pair]
    change _ ≤ 1 + max (height (l.subst σ)) (height (r.subst σ))
    have hl := Nat.le_max_left (height (l.subst σ)) (height (r.subst σ))
    have hr := Nat.le_max_right (height (l.subst σ)) (height (r.subst σ))
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at ih
      omega
    · simp only [↓reduceIte] at ih
      omega

/-! ## Values of cells -/

open Classical in
variable (P R Γ) in
/-- **The value of a cell**, with the fuel `k` (the paper's proof of Lemma 7.1, converse): the
symbol of the cell, if it holds one; otherwise the pair of the values of the children of one of
its pairs, if it holds one; otherwise `z`, the paper's `nil`. -/
noncomputable def cellValue (z : Symbol) : Nat → Place → Term Symbol
  | 0, _ => .symbol z
  | k + 1, p =>
    if h : ∃ a q, Related P R Γ p q ∧ TermAt P R Γ q (.symbol a) then .symbol (Classical.choose h)
    else if h' : ∃ q l r, Related P R Γ p q ∧ TermAt P R Γ q (.pair l r) then
      .pair (cellValue z k ((Classical.choose h').child false))
        (cellValue z k ((Classical.choose h').child true))
    else .symbol z

/-- The value of a cell with a symbol is that symbol, when there is no clash. -/
theorem cellValue_succ_symbol (hc : ¬ Clash P R Γ) (z : Symbol) (k : Nat) {p q : Place}
    (h : Related P R Γ p q) {a : Symbol} (hq : TermAt P R Γ q (.symbol a)) :
    cellValue P R Γ z (k + 1) p = .symbol a := by
  have hex : ∃ a q, Related P R Γ p q ∧ TermAt P R Γ q (.symbol a) := ⟨a, q, h, hq⟩
  rw [cellValue, dite_eq_left hex]
  obtain ⟨q', hq', hsym⟩ := Classical.choose_spec hex
  rw [symbol_eq_of_not_clash hc (h.symm.trans hq') hq hsym]

/-- The value of a cell with a pair is the pair of the values of the children of one of its pairs,
when there is no clash. -/
theorem cellValue_succ_pair (hc : ¬ Clash P R Γ) (z : Symbol) (k : Nat) {p q : Place}
    (h : Related P R Γ p q) {l r : Term Symbol} (hq : TermAt P R Γ q (.pair l r)) :
    ∃ q' l' r', Related P R Γ p q' ∧ TermAt P R Γ q' (.pair l' r') ∧
      cellValue P R Γ z (k + 1) p =
        .pair (cellValue P R Γ z k (q'.child false)) (cellValue P R Γ z k (q'.child true)) := by
  have hno : ¬ ∃ a q, Related P R Γ p q ∧ TermAt P R Γ q (.symbol a) := by
    rintro ⟨a, q', hq', hsym⟩
    exact not_pair_of_not_clash hc (hq'.symm.trans h) hsym hq
  have hex : ∃ q l r, Related P R Γ p q ∧ TermAt P R Γ q (.pair l r) := ⟨q, l, r, h, hq⟩
  obtain ⟨l', r', hq', hpair⟩ := Classical.choose_spec hex
  refine ⟨_, l', r', hq', hpair, ?_⟩
  rw [cellValue, dite_eq_right hno, dite_eq_left hex]

/-- The value of a cell with neither a symbol nor a pair is `z`. -/
theorem cellValue_succ_none (z : Symbol) (k : Nat) {p : Place}
    (hs : ¬ ∃ a q, Related P R Γ p q ∧ TermAt P R Γ q (.symbol a))
    (hpair : ¬ ∃ q l r, Related P R Γ p q ∧ TermAt P R Γ q (.pair l r)) :
    cellValue P R Γ z (k + 1) p = .symbol z := by
  rw [cellValue, dite_eq_right hs, dite_eq_right hpair]

/-- **The value depends only on the cell**, when there is no clash. -/
theorem cellValue_congr (hc : ¬ Clash P R Γ) (z : Symbol) :
    ∀ (k : Nat) {p p' : Place}, Related P R Γ p p' →
      cellValue P R Γ z k p = cellValue P R Γ z k p'
  | 0, _, _, _ => rfl
  | k + 1, p, p', h => by
    by_cases hs : ∃ a q, Related P R Γ p q ∧ TermAt P R Γ q (.symbol a)
    · obtain ⟨a, q, hq, hsym⟩ := hs
      rw [cellValue_succ_symbol hc z k hq hsym, cellValue_succ_symbol hc z k (h.symm.trans hq) hsym]
    by_cases hpair : ∃ q l r, Related P R Γ p q ∧ TermAt P R Γ q (.pair l r)
    · obtain ⟨q, l, r, hq, hqp⟩ := hpair
      obtain ⟨q₁, l₁, r₁, h₁, hp₁, e₁⟩ := cellValue_succ_pair hc z k hq hqp
      obtain ⟨q₂, l₂, r₂, h₂, hp₂, e₂⟩ := cellValue_succ_pair hc z k (h.symm.trans hq) hqp
      have h₁₂ : Related P R Γ q₁ q₂ := h₁.symm.trans (h.trans h₂)
      rw [e₁, e₂, cellValue_congr hc z k (.child false h₁₂ hp₁ hp₂),
        cellValue_congr hc z k (.child true h₁₂ hp₁ hp₂)]
    have hs' : ¬ ∃ a q, Related P R Γ p' q ∧ TermAt P R Γ q (.symbol a) :=
      fun ⟨a, q, hq, hsym⟩ => hs ⟨a, q, h.trans hq, hsym⟩
    have hpair' : ¬ ∃ q l r, Related P R Γ p' q ∧ TermAt P R Γ q (.pair l r) :=
      fun ⟨q, l, r, hq, hqp⟩ => hpair ⟨q, l, r, h.trans hq, hqp⟩
    rw [cellValue_succ_none z k hs hpair, cellValue_succ_none z k hs' hpair']

/-- The values of cells are ground. -/
theorem absent_cellValue (z : Symbol) :
    ∀ (k : Nat) (p : Place) (y : Nat), Term.Absent y (cellValue P R Γ z k p)
  | 0, _, _ => trivial
  | k + 1, p, y => by
    rw [cellValue]
    split_ifs
    · trivial
    · exact ⟨absent_cellValue z k _ y, absent_cellValue z k _ y⟩
    · trivial

/-- **The height of a value** is at most the length of the walks from the cell. -/
theorem height_cellValue_le (z : Symbol) :
    ∀ (k : Nat) {n : Nat} {p : Place}, ¬ WalkFrom P R Γ p (n + 1) →
      height (cellValue P R Γ z k p) ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, n, p, hw => by
    rw [cellValue]
    split_ifs with hs hpair
    · exact Nat.zero_le _
    · obtain ⟨l, r, hq, hqp⟩ := Classical.choose_spec hpair
      cases n with
      | zero => exact absurd ⟨_, l, r, false, hq, hqp, trivial⟩ hw
      | succ n =>
        have hb : ∀ b, ¬ WalkFrom P R Γ ((Classical.choose hpair).child b) (n + 1) :=
          fun b hb => hw ⟨_, l, r, b, hq, hqp, hb⟩
        have h0 := height_cellValue_le z k (hb false)
        have h1 := height_cellValue_le z k (hb true)
        change 1 + max _ _ ≤ n + 1
        omega
    · exact Nat.zero_le _

/-- **The value does not depend on the fuel** once the fuel is longer than the walks from the
cell. -/
theorem cellValue_succ (z : Symbol) :
    ∀ (k : Nat) {p : Place}, ¬ WalkFrom P R Γ p k →
      cellValue P R Γ z (k + 1) p = cellValue P R Γ z k p
  | 0, _, hw => absurd trivial hw
  | k + 1, p, hw => by
    rw [cellValue, cellValue]
    split_ifs with hs hpair
    · rfl
    · obtain ⟨l, r, hq, hqp⟩ := Classical.choose_spec hpair
      have hb : ∀ b, ¬ WalkFrom P R Γ ((Classical.choose hpair).child b) k :=
        fun b hb => hw ⟨_, l, r, b, hq, hqp, hb⟩
      rw [cellValue_succ z k (hb false), cellValue_succ z k (hb true)]
    · rfl

/-- The value does not depend on the fuel beyond the walks from the cell. -/
theorem cellValue_add (z : Symbol) {k : Nat} {p : Place} (hw : ¬ WalkFrom P R Γ p k) :
    ∀ j, cellValue P R Γ z (k + j) p = cellValue P R Γ z k p
  | 0 => rfl
  | j + 1 => by
    rw [← Nat.add_assoc, cellValue_succ z (k + j) (fun h => hw (WalkFrom.of_add h))]
    exact cellValue_add z hw j

open Classical in
variable (P R Γ) in
/-- The substitution that sends each variable of a place to the value of its cell, with the fuel
`K`, and every other variable to `z`. -/
noncomputable def cellSubst (z : Symbol) (K : Nat) : Nat → Term Symbol := fun x =>
  if h : ∃ p, TermAt P R Γ p (.var x) then cellValue P R Γ z K (Classical.choose h)
  else .symbol z

/-- The substitution of values of cells is ground. -/
theorem absent_cellSubst (z : Symbol) (K x y : Nat) : Term.Absent y (cellSubst P R Γ z K x) := by
  rw [cellSubst]
  split_ifs
  · exact absent_cellValue z K _ y
  · trivial

/-- **The value of every term is the value of its cell**: when there is no clash, under the
substitution of values of cells with the fuel `K`, the term at a place from whose cell no walk of
`k ≤ K` edges starts takes the value of its cell. -/
theorem subst_cellSubst (hc : ¬ Clash P R Γ) (z : Symbol) {K : Nat} :
    ∀ (s : Term Symbol) {p : Place} {k : Nat}, TermAt P R Γ p s → k ≤ K →
      ¬ WalkFrom P R Γ p k → s.subst (cellSubst P R Γ z K) = cellValue P R Γ z k p
  | .var x, p, k, hs, hk, hw => by
    have hex : ∃ p, TermAt P R Γ p (.var x) := ⟨p, hs⟩
    have hsame : SameNode P R Γ (Classical.choose hex) p :=
      Or.inr ⟨x, Classical.choose_spec hex, hs⟩
    rw [Term.subst_var, cellSubst, dite_eq_left hex,
      cellValue_congr hc z K (sameNode_related hsame)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact cellValue_add z hw j
  | .symbol a, p, k, hs, _, hw => by
    cases k with
    | zero => exact absurd trivial hw
    | succ k => rw [Term.subst_symbol, cellValue_succ_symbol hc z k (.refl p) hs]
  | .pair l r, p, k, hs, hk, hw => by
    cases k with
    | zero => exact absurd trivial hw
    | succ k =>
      obtain ⟨q, l', r', hq, hqp, e⟩ := cellValue_succ_pair hc z k (.refl p) hs
      have hb : ∀ b, ¬ WalkFrom P R Γ (p.child b) k := fun b h => hw (WalkFrom.of_child hs b h)
      have hl := subst_cellSubst hc z (K := K) l (k := k) (hs.child false) (by omega) (hb false)
      have hr := subst_cellSubst hc z (K := K) r (k := k) (hs.child true) (by omega) (hb true)
      rw [e, Term.subst_pair, hl, hr, cellValue_congr hc z k (.child false (.symm hq) hqp hs),
        cellValue_congr hc z k (.child true (.symm hq) hqp hs)]

/-! ## Lemma 7.1(2) -/

/-- **Lemma 7.1(2), the converse** (RES-071; the paper's proof gives each cell a value along the
cell graph): a matching with no clash, from the cell of whose arguments on `R` no walk of `d + 1`
edges starts, has a ground unifier within height `d`. The symbol `z` plays the paper's `nil`. -/
theorem hasGroundUnifier_of_not_clash (z : Symbol) (hΓ : IsMatching P R Γ) (hc : ¬ Clash P R Γ)
    {d : Nat} (hw : ∀ o, OnR P R Γ o → ¬ WalkFrom P R Γ ⟨o, []⟩ (d + 1)) :
    HasGroundUnifier P R Γ d := by
  refine ⟨cellSubst P R Γ z (d + 1), ?_, absent_cellSubst z (d + 1), ?_⟩
  · rw [Interaction.solves_equations_iff]
    intro l hl s t hs ht
    obtain ⟨a, b, ha, hb, hR, hab⟩ := hΓ.partners l hl
    have hRb : R b.symbol := hab.2.1 ▸ hR
    obtain ⟨a', ha', rfl⟩ := Interaction.argument_eq_some.mp hs
    obtain ⟨b', hb', rfl⟩ := Interaction.argument_eq_some.mp ht
    rw [ha] at ha'
    rw [hb] at hb'
    cases ha'
    cases hb'
    have hroot₁ : TermAt P R Γ ⟨l.1, []⟩ (a.arg.rename (slot l.1.inst)) := ⟨a, ha, hR, rfl⟩
    have hroot₂ : TermAt P R Γ ⟨l.2, []⟩ (b.arg.rename (slot l.2.inst)) := ⟨b, hb, hRb, rfl⟩
    rw [subst_cellSubst hc z _ hroot₁ le_rfl (hw l.1 ⟨a, ha, hR⟩),
      subst_cellSubst hc z _ hroot₂ le_rfl (hw l.2 ⟨b, hb, hRb⟩)]
    exact cellValue_congr hc z (d + 1) (.base (hΓ.base_link (show (l.1, l.2) ∈ Γ.links from hl)))
  · intro o a ha hR
    have hroot : TermAt P R Γ ⟨o, []⟩ (a.arg.rename (slot o.inst)) := ⟨a, ha, hR, rfl⟩
    rw [subst_cellSubst hc z _ hroot le_rfl (hw o ⟨a, ha, hR⟩)]
    exact height_cellValue_le z (d + 1) (hw o ⟨a, ha, hR⟩)

/-- **Lemma 7.1(2)** (RES-071): a matching has a ground unifier under which every argument on `R`
of every instance has height at most `d` exactly when it has no clash and no walk of `d + 1` edges
in its cell graph starts at the cell of such an argument. The symbol `z` plays the paper's `nil`;
a symbol is needed, as without one no substitution is ground. -/
theorem hasGroundUnifier_iff (z : Symbol) (hΓ : IsMatching P R Γ) {d : Nat} :
    HasGroundUnifier P R Γ d ↔
      ¬ Clash P R Γ ∧ ∀ o, OnR P R Γ o → ¬ WalkFrom P R Γ ⟨o, []⟩ (d + 1) := by
  constructor
  · rintro ⟨σ, hσ, -, hh⟩
    refine ⟨fun hc => hc.not_solvable ⟨σ, hσ⟩, fun o ⟨a, ha, hR⟩ hw => ?_⟩
    have h₁ : d + 1 ≤ height ((a.arg.rename (slot o.inst)).subst σ) :=
      hw.le_height hσ (⟨a, ha, hR, rfl⟩ : TermAt P R Γ ⟨o, []⟩ _)
    have h₂ := hh o a ha hR
    omega
  · rintro ⟨hc, hw⟩
    exact hasGroundUnifier_of_not_clash z hΓ hc hw

end Cells

end Matchings
end Contraction
