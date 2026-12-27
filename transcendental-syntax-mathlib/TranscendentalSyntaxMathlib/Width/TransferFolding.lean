import TranscendentalSyntax.Width.Patterns.FinitePatterns
import TranscendentalSyntaxMathlib.Width.GradedDecision
import TranscendentalSyntaxMathlib.Width.StepCycleDecision
import TranscendentalSyntaxMathlib.Width.TransferRuns

/-!
# Folding a matching along its transfers

The common part of the proofs of rows 9 and 12 of Table 5 of Theorem 7.12, "Decidable fragments"
(RES-082), of Paper IV (Resources), Section 7.7 (Appendix A.6, "Rows 9 and 12: transfers"): a
matching in which one occurrence on `R` reaches every instance at a full position has, under (H),
a ground unifier within a height computed from the clauses.

* **Leaves and addresses** (`vars_subset_of_subtermAt`, `symbols_subset_of_subtermAt`,
  `exists_subtermAt_of_mem_occurrences`, `exists_subtermAt_of_mem_symbols`,
  `exists_leaf_of_height`, `eq_on_vars_of_subst_eq`, `addressesBelow`): the variables and symbols
  of a term sit at its addresses, and a term has a leaf as deep as its height.
* **The bounded transfers, listed** (`transferList`, `mem_transferList`,
  `ReachedTransfer.mem_transferList`): the transfers whose leaves are bounded as in `LeafBound`,
  at addresses shorter than `2|P|`, reading addresses shorter than `2|P|` and writing symbols
  of the arguments on `R`, are terms over a finite alphabet of height less than `2|P|`, which the
  core's enumeration of terms lists; so, under (H), `transferList` is a finite list that contains
  every transfer reached, in the role of the paper's `𝒯`, whose symbols are those of `P`.
* **Full positions and turns** (`FullPosition`, `turnTransfer_ne_var`,
  `ReachedTransfer.exists_turn`): the transfer of a turn has no variable leaf when the argument
  that the turn leaves holds every variable of the next one, and then, along a solvable
  matching, the turn is composed: the composite exists along the route; from a full position,
  whose argument holds every variable of the arguments on `R` of its index, every turn is
  composed. An entered occurrence is the start or is entered along its link
  (`ReachedTransfer.eq_or_linked_of_down`), and each instance with an occurrence reached has one
  entered (`ReachedTransfer.exists_down`).
* **The classes and the folded equations** (`TransferClass`, `transferClassesOf`,
  `foldedEquationsOf`, `transferBoundOf`): a listed class is an index with a position on `R` and
  a listed transfer, or an index alone (the classes that instances get have full positions); the
  folded equations join two arguments on `R` of two listed classes, renamed apart by their places
  in the list. `transferBoundOf P R idx` is the largest height `h` of an argument on `R` plus the
  number of pairs of the folded equations.
* **Folding** (`exists_unifier_of_reached`, `satisfiesHeight_of_reached`): under (H), when an
  occurrence `o₀` reaches every instance with a position on `R` at a full position, the instances
  of one class have the same values on their arguments on `R`, as the transfer computes the value
  at the full position from the value at `o₀`. The matching folded along the classes is solvable,
  its different equations are listed folded equations, and a principal unifier of them gives the
  matching a ground unifier within height `transferBoundOf P R idx`
  (`Principal.height_subst_le_pairs`).
  So `P` satisfies `H_d` for that `d` when every connected matching with a link has such an
  occurrence.

The proof is not the paper's at one point: folding takes the place of the part *Compression* of
the proof of row 9. Here *folding* names the identification of the instances of one class; it is
not the paper's Folding of Section 7.4 (Lemma "Folding"), which rows 9 and 12 do not use. The
paper writes, for each matching, equations over names of transfers, entries and pairs of an index
and its transfers, all in one finite set, and bounds the heights by Lemma 7.1(2), through the
number of nodes of that set, which gives `d_9(P)` and `d_12(P)`. Here the copies of the variables
are those of one instance of each class, and the bound is `transferBoundOf P R idx`, the largest
height of an argument on `R` plus the number of pairs of the folded equations; it is computed
from the clauses, one bound for both rows, and is not the paper's `d_9(P)` or `d_12(P)`.

Uses, from the core: `Interaction` with `equations`, `argument`, `literal`, `Linked`;
`Interaction.mem_equations`, `Term.subst_congr`, `Term.subst_comp`, `Term.subst_rename`,
`Term.subst_pair`, `Term.subst_var`, `Term.vars`, `Term.Absent`, `renameSlots`, `renameSlots_slot`,
`slot`, `ResourceOverlay.occurrences`, `GroundBasis.symbols`, `ResourceAlphabet.enumerate`,
`ResourceAlphabet.enumerate_complete`. From Mathlib: `List.dedup`, `List.subperm_of_subset`,
`List.Perm.flatMap_right`, `List.Sublist.flatMap`, `List.idxOf_inj`, `Fintype.ofList`. From this
package: `Width/TransferRuns.lean` (`ReachedTransfer`, `ReachedTransfer.positionOn`,
`ReachedTransfer.apply_eq`, `ReachedTransfer.leafBound`, `LeafBound`), `Width/Transfers.lean`
(`Transfer`, `Transfer.exists_andThen`, `turnTransfer`, `apply_turnTransfer`, `turnTransfer_var`,
`exists_firstPlace`), `Width/AddressAutomaton.lean` (`Direction`, `argument_of_literalAt`,
`subtermAt_pair_append`), `Width/Matchings.lean` (`IsMatching`, `Connected`, `SatisfiesH`,
`SatisfiesHeight`), `Width/GradedDecision.lean` (`heightBound`, `heightsAtMost_heightBound`),
`Width/StepCycleDecision.lean` (`positionList`, `mem_positionList`, `sizeOnROf`, `sizeOnROf_eq`),
`Width/RouteHeights.lean` (`satisfiesHeight_of_connected`, `height_rename_subst_symbol`),
`Unification/CutHeights.lean` (`exists_principal_of_solvable`, `Principal.height_subst_le_pairs`),
`Unification/UnifierHeight.lean` (`Unifiers.systemPairs`, `Unifiers.height_subst_symbol`,
`Unifiers.absent_subst_symbol`), `Width/WalkMatchings.lean` (`IsMatching.partners_of_linked`),
`Width/ShiftGradedClauses.lean` (`mem_of_literalAt`), `Width/RouteFlows.lean` (`literalAt`, `argAt`,
`PositionOn`, `exists_of_literal_eq_some`), `Width/CycleRankOne.lean` (`argAt_of_literalAt`) and
`Width/Rounds.lean` (`Address`, `subtermAt`, `subtermAt_cons_eq_some`, `height_rename`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification GroundBasis
open AddressAutomaton

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Leaves and addresses -/

section Leaves

/-- The variables of a subterm are variables of the term (for a variable leaf, this is
`mem_vars_of_subtermAt` of `Width/OneSidedSharingDecision.lean`, which is not imported here). -/
theorem vars_subset_of_subtermAt {t : Term Symbol} :
    ∀ {ω : Address} {u : Term Symbol}, subtermAt t ω = some u → ∀ y ∈ u.vars, y ∈ t.vars
  | [], u, h, y, hy => by
    obtain rfl : t = u := Option.some.inj (h : some t = some u)
    exact hy
  | b :: ω, u, h, y, hy => by
    obtain ⟨l, r, hlr, rfl⟩ := subtermAt_cons_eq_some.mp h
    refine vars_subset_of_subtermAt hlr y ?_
    cases b <;> simp_all [Term.vars]

/-- The symbols of a subterm are symbols of the term. -/
theorem symbols_subset_of_subtermAt {t : Term Symbol} :
    ∀ {ω : Address} {u : Term Symbol}, subtermAt t ω = some u → ∀ c ∈ symbols u, c ∈ symbols t
  | [], u, h, c, hc => by
    obtain rfl : t = u := Option.some.inj (h : some t = some u)
    exact hc
  | b :: ω, u, h, c, hc => by
    obtain ⟨l, r, hlr, rfl⟩ := subtermAt_cons_eq_some.mp h
    refine symbols_subset_of_subtermAt hlr c ?_
    cases b <;> simp_all [symbols]

/-- A variable that occurs in a term sits at an address of it. -/
theorem exists_subtermAt_of_mem_occurrences {x : Nat} :
    ∀ {t : Term Symbol}, x ∈ ResourceOverlay.occurrences t → ∃ ω, subtermAt t ω = some (.var x)
  | .var y, h => by
    simp only [ResourceOverlay.occurrences, List.mem_singleton] at h
    subst h
    exact ⟨[], rfl⟩
  | .symbol _, h => by simp [ResourceOverlay.occurrences] at h
  | .pair l r, h => by
    simp only [ResourceOverlay.occurrences, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨ω, hω⟩ := exists_subtermAt_of_mem_occurrences h
      exact ⟨ω ++ [false], by simpa [subtermAt_pair_append] using hω⟩
    · obtain ⟨ω, hω⟩ := exists_subtermAt_of_mem_occurrences h
      exact ⟨ω ++ [true], by simpa [subtermAt_pair_append] using hω⟩

/-- A symbol of a term sits at an address of it. -/
theorem exists_subtermAt_of_mem_symbols {c : Symbol} :
    ∀ {t : Term Symbol}, c ∈ symbols t → ∃ ω, subtermAt t ω = some (.symbol c)
  | .var _, h => by simp [symbols] at h
  | .symbol a, h => by
    simp only [symbols, List.mem_singleton] at h
    subst h
    exact ⟨[], rfl⟩
  | .pair l r, h => by
    simp only [symbols, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨ω, hω⟩ := exists_subtermAt_of_mem_symbols h
      exact ⟨ω ++ [false], by simpa [subtermAt_pair_append] using hω⟩
    · obtain ⟨ω, hω⟩ := exists_subtermAt_of_mem_symbols h
      exact ⟨ω ++ [true], by simpa [subtermAt_pair_append] using hω⟩

/-- **A deepest leaf**: every term has a leaf, a variable or a symbol, at an address as long as
its height. -/
theorem exists_leaf_of_height : ∀ t : Term Symbol,
    ∃ ω x, subtermAt t ω = some x ∧ (∀ l r, x ≠ .pair l r) ∧ ω.length = height t
  | .var y => ⟨[], .var y, rfl, (fun _ _ h => nomatch h), rfl⟩
  | .symbol c => ⟨[], .symbol c, rfl, (fun _ _ h => nomatch h), rfl⟩
  | .pair l r => by
    have hh : height (Term.pair l r) = 1 + max (height l) (height r) := rfl
    rcases le_total (height r) (height l) with h | h
    · obtain ⟨ω, x, hx, hp, hω⟩ := exists_leaf_of_height l
      refine ⟨ω ++ [false], x, by simpa [subtermAt_pair_append] using hx, hp, ?_⟩
      rw [hh, Nat.max_eq_left h, List.length_append, hω, List.length_singleton]
      omega
    · obtain ⟨ω, x, hx, hp, hω⟩ := exists_leaf_of_height r
      refine ⟨ω ++ [true], x, by simpa [subtermAt_pair_append] using hx, hp, ?_⟩
      rw [hh, Nat.max_eq_right h, List.length_append, hω, List.length_singleton]
      omega

/-- Two substitutions that give a term one value give each of its variables one value. -/
theorem eq_on_vars_of_subst_eq {σ τ : Nat → Term Symbol} :
    ∀ {t : Term Symbol}, t.subst σ = t.subst τ → ∀ y ∈ t.vars, σ y = τ y
  | .var x, h, y, hy => by
    simp only [Term.vars, List.mem_singleton] at hy
    subst hy
    simpa [Term.subst_var] using h
  | .symbol _, _, y, hy => by simp [Term.vars] at hy
  | .pair a b, h, y, hy => by
    simp only [Term.subst_pair, Term.pair.injEq] at h
    simp only [Term.vars, List.mem_append] at hy
    rcases hy with hy | hy
    · exact eq_on_vars_of_subst_eq h.1 y hy
    · exact eq_on_vars_of_subst_eq h.2 y hy

/-- **The addresses shorter than `n`**, listed. -/
def addressesBelow : Nat → List Address
  | 0 => []
  | n + 1 => [] :: (addressesBelow n).flatMap fun α => [false :: α, true :: α]

/-- `addressesBelow n` lists the addresses shorter than `n`. -/
theorem mem_addressesBelow : ∀ {n : Nat} {α : Address}, α ∈ addressesBelow n ↔ α.length < n
  | 0, α => by simp [addressesBelow]
  | n + 1, [] => by simp [addressesBelow]
  | n + 1, b :: α => by
    have ih : α ∈ addressesBelow n ↔ α.length < n := mem_addressesBelow
    simp only [addressesBelow, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap,
      List.cons.injEq, List.length_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨β, hβ, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> exact Nat.succ_lt_succ (ih.mp hβ)
    · intro h
      exact ⟨α, ih.mpr (by omega), by cases b <;> simp⟩

end Leaves

/-! ## The bounded transfers, listed -/

section Enumeration

variable [DecidableEq ι] (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
  (idx : List ι)

/-- **The symbols of the arguments on `R`**, listed from the clauses of the indices in `idx`. -/
def symbolsOnROf : List Symbol :=
  idx.flatMap fun j => (positionList P R j).flatMap fun p => symbols (argAt P j p)

/-- **The letters of the bounded transfers**: the symbols of the arguments on `R`, to write, and
the addresses shorter than `2|P|`, to read. -/
def transferAlphabet : List (Symbol ⊕ Address) :=
  (symbolsOnROf P R idx).map Sum.inl ++ (addressesBelow (2 * sizeOnROf P R idx)).map Sum.inr

/-- **The bounded transfers**, listed: the terms without variables over `transferAlphabet`, of
height at most `2|P| - 1`, by the core's enumeration of terms. Under (H) it contains every transfer
reached, in the role of the paper's `𝒯`, whose symbols are those of `P`. -/
def transferList : List (Transfer Symbol) :=
  ResourceAlphabet.enumerate (transferAlphabet P R idx) 0 (2 * sizeOnROf P R idx - 1)

variable {P R idx}

omit [DecidableEq ι] in
/-- A symbol of an argument on `R` is listed in `symbolsOnROf`, when `idx` lists every index. -/
theorem mem_symbolsOnROf (hidx : ∀ j, j ∈ idx) {j : ι} {p : Nat} {ω : Address} {c : Symbol}
    (hp : PositionOn P R j p) (hc : subtermAt (argAt P j p) ω = some (.symbol c)) :
    c ∈ symbolsOnROf P R idx :=
  List.mem_flatMap.mpr ⟨j, hidx j, List.mem_flatMap.mpr ⟨p, mem_positionList.mpr hp,
    symbols_subset_of_subtermAt hc c (by simp [symbols])⟩⟩

/-- **The bounded transfers are listed**: a transfer whose leaves are bounded (`LeafBound`) is
listed in `transferList`, when `idx` lists every index. -/
theorem mem_transferList [Fintype ι] (hidx : ∀ j, j ∈ idx) {F : Transfer Symbol}
    (hF : ∀ ω x, subtermAt F ω = some x → LeafBound P R ω x) : F ∈ transferList P R idx := by
  unfold transferList transferAlphabet
  rw [sizeOnROf_eq hidx]
  apply ResourceAlphabet.enumerate_complete
  · intro a ha
    obtain ⟨ω, hω⟩ := exists_subtermAt_of_mem_symbols ha
    have hb := hF ω _ hω
    cases a with
    | inl c =>
      obtain ⟨-, j, p, ω', hp, hc⟩ := hb
      exact List.mem_append_left _ (List.mem_map_of_mem (mem_symbolsOnROf hidx hp hc))
    | inr α =>
      exact List.mem_append_right _ (List.mem_map_of_mem (mem_addressesBelow.mpr hb.2))
  · intro x hx
    obtain ⟨ω, hω⟩ := exists_subtermAt_of_mem_occurrences hx
    exact False.elim (hF ω _ hω)
  · obtain ⟨ω, x, hx, hp, hω⟩ := exists_leaf_of_height F
    rw [← hω]
    have hb := hF ω x hx
    rcases x with _ | (c | α) | _
    · exact False.elim hb
    · exact Nat.le_sub_one_of_lt hb.1
    · exact Nat.le_sub_one_of_lt hb.1
    · exact absurd rfl (hp _ _)

/-- **The transfers reached lie in a finite list** (the proof of row 9, part *Bounded transfers*,
with `transferList` in the role of the paper's set `𝒯`): under (H), every transfer reached from
an occurrence on `R` of a matching is listed in `transferList`, when `idx` lists every index, as
its leaves are bounded (`ReachedTransfer.leafBound`). -/
theorem ReachedTransfer.mem_transferList [Fintype ι] (hH : SatisfiesH P R) (hidx : ∀ j, j ∈ idx)
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) {o₀ : Occurrence} {j₀ : ι}
    (hj₀ : Γ.instances[o₀.inst]? = some j₀) (hp₀ : PositionOn P R j₀ o₀.pos) {d : Direction}
    {o : Occurrence} {F : Transfer Symbol} (h : ReachedTransfer P R Γ o₀ d o F) :
    F ∈ transferList P R idx := by
  obtain ⟨j, hj, -⟩ := h.positionOn hΓ ⟨j₀, hj₀, hp₀⟩
  exact Matchings.mem_transferList hidx fun _ _ hx => h.leafBound hH hΓ hj₀ hp₀ hj hx

end Enumeration

/-! ## Full positions and turns -/

section Turns

/-- **A full position** of `j`: a position on `R` whose argument contains every variable of the
arguments on `R` of `j`. Every turn from it is composed (`ReachedTransfer.exists_turn`). -/
def FullPosition (P : ι → Clause Symbol) (R : Symbol → Prop) (j : ι) (p : Nat) : Prop :=
  PositionOn P R j p ∧ ∀ q, PositionOn P R j q → ∀ y ∈ (argAt P j q).vars, y ∈ (argAt P j p).vars

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {o₀ : Occurrence}

/-- **A turn transfer without variable leaves** (the proof of row 9, part *Transfers*): when every
variable of `t'` is a variable of `t`, the transfer from `t` to `t'` has no variable leaf, as a
variable leaf is a variable of `t'` without a place in `t` (`turnTransfer_var`), and every
variable of `t` has one (`exists_firstPlace`). Then it computes `t'[θ]` from `t[θ]`
(`apply_turnTransfer`). -/
theorem turnTransfer_ne_var {t t' : Term Symbol} (h : ∀ y ∈ t'.vars, y ∈ t.vars) :
    ∀ ω y, subtermAt (turnTransfer t t') ω ≠ some (.var y) := by
  intro ω y hy
  obtain ⟨hy', hf⟩ := turnTransfer_var hy
  obtain ⟨ω', hω'⟩ := exists_firstPlace (h y (vars_subset_of_subtermAt hy' y (by
    simp [Term.vars])))
  rw [hf] at hω'
  exact nomatch hω'

/-- **A turn is composed when the argument it leaves holds the variables of the next one**: along
a solvable matching, from an occurrence entered at `p`, a route turns to every other position `q`
on `R` of its instance whose argument has its variables in that of `p`. -/
theorem ReachedTransfer.exists_turn (hΓ : IsMatching P R Γ)
    (h₀ : ∃ j₀, Γ.instances[o₀.inst]? = some j₀ ∧ PositionOn P R j₀ o₀.pos)
    {θ : Nat → Term Symbol} (hθ : Solves (Γ.equations P) θ) {v₀ : Term Symbol}
    (hv₀ : (Γ.argument P o₀).map (·.subst θ) = some v₀) {n p q : Nat} {j : ι}
    {F : Transfer Symbol} (h : ReachedTransfer P R Γ o₀ .down ⟨n, p⟩ F)
    (hj : Γ.instances[n]? = some j) (hq : PositionOn P R j q) (hne : q ≠ p)
    (hvars : ∀ y ∈ (argAt P j q).vars, y ∈ (argAt P j p).vars) :
    ∃ F', ReachedTransfer P R Γ o₀ .up ⟨n, q⟩ F' := by
  obtain ⟨j₁, hj₁, a, ha, -⟩ := h.positionOn hΓ h₀
  obtain rfl : j₁ = j := Option.some.inj (hj₁.symm.trans hj)
  have hF := h.apply_eq hΓ h₀ hθ hv₀
  rw [argument_of_literalAt (o := ⟨n, p⟩) hj₁ ha, ← argAt_of_literalAt ha] at hF
  simp only [Option.map_some, Term.subst_rename] at hF
  have hG : Transfer.apply (turnTransfer (argAt P j₁ p) (argAt P j₁ q))
      ((argAt P j₁ p).subst fun x => θ (slot n x)) =
        some ((argAt P j₁ q).subst fun x => θ (slot n x)) := by
    exact apply_turnTransfer _ (turnTransfer_ne_var hvars)
  obtain ⟨H, hH, -⟩ := Transfer.exists_andThen hF hG
  exact ⟨H, .turn h hj₁ hq hne hH⟩

/-- **An instance reached is entered**: when an occurrence of an instance is reached, one of its
occurrences is reached entered (`↓`): the start, the end of a link, or the occurrence that a turn
leaves. -/
theorem ReachedTransfer.exists_down {d : Direction} {o : Occurrence} {F : Transfer Symbol}
    (h : ReachedTransfer P R Γ o₀ d o F) :
    ∃ p F', ReachedTransfer P R Γ o₀ .down ⟨o.inst, p⟩ F' := by
  cases h with
  | start => exact ⟨o₀.pos, _, .start .down⟩
  | @link _ _ F h' hl => exact ⟨o.pos, F, .link h' hl⟩
  | @turn _ p _ _ F _ h' => exact ⟨p, F, h'⟩

/-- **An entered occurrence is the start, or is entered along its link** from an occurrence
reached to be left (`↑`). -/
theorem ReachedTransfer.eq_or_linked_of_down {o : Occurrence} {F : Transfer Symbol}
    (h : ReachedTransfer P R Γ o₀ .down o F) :
    o = o₀ ∨ ∃ o' F', Γ.Linked o' o ∧ ReachedTransfer P R Γ o₀ .up o' F' := by
  cases h with
  | start => exact Or.inl rfl
  | @link o₁ _ F h' hl => exact Or.inr ⟨o₁, F, hl, h'⟩

end Turns

/-! ## The classes of the instances, and the folded equations -/

section Classes

/-- **The classes of the instances**: an index, with no more, for an instance with no position on
`R`; or an index, a full position of it and a bounded transfer, for an instance whose occurrence at
that position is reached with that transfer. -/
abbrev TransferClass (ι : Type u) (Symbol : Type v) := ι × Option (Nat × Transfer Symbol)

variable [DecidableEq ι] [DecidableEq Symbol] (P : ι → Clause Symbol) (R : Symbol → Prop)
  [DecidablePred R] (idx : List ι)

/-- **The classes, listed** from the clauses of the indices in `idx`: each index alone, and each
index with each of its positions on `R`, full or not, and each transfer of `transferList`. -/
def transferClassesOf : List (TransferClass ι Symbol) :=
  idx.dedup.flatMap fun j => (j, none) :: (positionList P R j).flatMap fun p =>
    (transferList P R idx).map fun F => (j, some (p, F))

/-- **The folded equations, listed**: for two listed classes and a position on `R` of the index of
each, the equation between the two arguments, renamed apart by the places of the classes in the
list. The different equations of a folded matching are among them. -/
def foldedEquationsOf : List (Equation Symbol) :=
  (transferClassesOf P R idx).flatMap fun a => (transferClassesOf P R idx).flatMap fun b =>
    (positionList P R a.1).flatMap fun q => (positionList P R b.1).map fun q' =>
      ((argAt P a.1 q).rename (slot ((transferClassesOf P R idx).idxOf a)),
        (argAt P b.1 q').rename (slot ((transferClassesOf P R idx).idxOf b)))

/-- **The bound of rows 9 and 12 computed here**, from the clauses of the indices in `idx`: the
largest height `h` of an argument on `R`, plus the number of pairs of the listed folded equations.
It is not the paper's `d_9(P)` or `d_12(P)`. -/
def transferBoundOf : Nat :=
  heightBound P R idx + (Unifiers.systemPairs (foldedEquationsOf P R idx)).length

variable {P R idx}

omit [DecidableEq Symbol] in
/-- An index without a transfer is a listed class. -/
theorem mem_transferClassesOf_none (hidx : ∀ j, j ∈ idx) (j : ι) :
    ((j, none) : TransferClass ι Symbol) ∈ transferClassesOf P R idx :=
  List.mem_flatMap.mpr ⟨j, List.mem_dedup.mpr (hidx j), List.mem_cons_self⟩

omit [DecidableEq Symbol] in
/-- An index, a position on `R` of it and a listed transfer form a listed class. -/
theorem mem_transferClassesOf_some (hidx : ∀ j, j ∈ idx) {j : ι} {p : Nat} {F : Transfer Symbol}
    (hp : PositionOn P R j p) (hF : F ∈ transferList P R idx) :
    ((j, some (p, F)) : TransferClass ι Symbol) ∈ transferClassesOf P R idx :=
  List.mem_flatMap.mpr ⟨j, List.mem_dedup.mpr (hidx j), List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨p, mem_positionList.mpr hp, List.mem_map_of_mem hF⟩)⟩

/-- The equation between two arguments on `R` of two listed classes is a listed folded
equation. -/
theorem mem_foldedEquationsOf {a b : TransferClass ι Symbol}
    (ha : a ∈ transferClassesOf P R idx) (hb : b ∈ transferClassesOf P R idx) {q q' : Nat}
    (hq : PositionOn P R a.1 q) (hq' : PositionOn P R b.1 q') :
    ((argAt P a.1 q).rename (slot ((transferClassesOf P R idx).idxOf a)),
      (argAt P b.1 q').rename (slot ((transferClassesOf P R idx).idxOf b))) ∈
        foldedEquationsOf P R idx :=
  List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr
    ⟨q, mem_positionList.mpr hq, List.mem_map.mpr ⟨q', mem_positionList.mpr hq', rfl⟩⟩⟩⟩

omit [DecidableEq ι] [DecidableEq Symbol] in
/-- A list of different equations among those of a list has at most its pairs. -/
theorem length_systemPairs_le {E L : List (Equation Symbol)} (hE : E.Nodup) (h : E ⊆ L) :
    (Unifiers.systemPairs E).length ≤ (Unifiers.systemPairs L).length := by
  obtain ⟨l, hperm, hsub⟩ := List.subperm_of_subset hE h
  unfold Unifiers.systemPairs
  rw [← (hperm.flatMap_right _).length_eq]
  exact (hsub.flatMap _).length_le

omit [DecidableEq ι] [DecidableEq Symbol] [DecidablePred R] in
/-- **The arguments of a link of a matching**: each equation of a matching is that of a link
between two occurrences at positions on `R`, between their arguments (the form, with indices and
`argAt`, of `exists_link_of_mem_equations` of `Width/PureArguments.lean`, not imported here). -/
theorem IsMatching.exists_link_arguments {Γ : TranscendentalSyntax.Interaction ι}
    (hΓ : IsMatching P R Γ) {e : Equation Symbol} (he : e ∈ Γ.equations P) :
    ∃ l ∈ Γ.links, ∃ j j' : ι, Γ.instances[l.1.inst]? = some j ∧
      Γ.instances[l.2.inst]? = some j' ∧ PositionOn P R j l.1.pos ∧ PositionOn P R j' l.2.pos ∧
      e.1 = (argAt P j l.1.pos).rename (slot l.1.inst) ∧
      e.2 = (argAt P j' l.2.pos).rename (slot l.2.inst) := by
  obtain ⟨l, hl, h₁, h₂⟩ := Interaction.mem_equations.mp he
  obtain ⟨a, b, ha, hb, hR, hc⟩ := hΓ.partners_of_linked (Or.inl hl)
  obtain ⟨j, hj, hja⟩ := exists_of_literal_eq_some ha
  obtain ⟨j', hj', hjb⟩ := exists_of_literal_eq_some hb
  refine ⟨l, hl, j, j', hj, hj', ⟨a, hja, hR⟩, ⟨b, hjb, hc.2.1 ▸ hR⟩, ?_, ?_⟩
  · rw [argument_of_literalAt hj hja] at h₁
    rw [argAt_of_literalAt hja]
    exact (Option.some.inj h₁).symm
  · rw [argument_of_literalAt hj' hjb] at h₂
    rw [argAt_of_literalAt hjb]
    exact (Option.some.inj h₂).symm

end Classes

/-! ## Folding -/

section Folding

variable [DecidableEq ι] [DecidableEq Symbol] {P : ι → Clause Symbol} {R : Symbol → Prop}
  [DecidablePred R] {idx : List ι}

/-- **Folding** (in place of the paper's part *Compression* of the proof of row 9; not the paper's
Folding of Section 7.4): under (H), a matching in which an occurrence `o₀` on `R` reaches, at a
full position, every instance with a position on `R`, by a route with its transfer, has a ground
unifier under which every argument on `R` has height at most `transferBoundOf`. The instances with
one index, one full position and one transfer at it have the same values on their arguments on
`R` under a unifier `θ` of the matching, as the transfer computes the value at the full position
from the value at `o₀`. The matching folded along these classes is solved by `θ` read at one of
the instances of each class, and a principal unifier of its different equations, which are listed
folded equations, raises every argument by at most the number of their pairs. -/
theorem exists_unifier_of_reached (hH : SatisfiesH P R) (hidx : ∀ j, j ∈ idx) (z : Symbol)
    {Γ : TranscendentalSyntax.Interaction ι} (hΓ : IsMatching P R Γ) {o₀ : Occurrence} {j₀ : ι}
    (hj₀ : Γ.instances[o₀.inst]? = some j₀) (hp₀ : PositionOn P R j₀ o₀.pos)
    (hreach : ∀ n j, Γ.instances[n]? = some j → (∀ p, ¬ PositionOn P R j p) ∨
      ∃ p d F, FullPosition P R j p ∧ ReachedTransfer P R Γ o₀ d ⟨n, p⟩ F) :
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst σ) ≤ transferBoundOf P R idx := by
  let _ : Fintype ι := Fintype.ofList idx hidx
  obtain ⟨θ, hθ⟩ := hH Γ hΓ
  obtain ⟨a₀, ha₀, -⟩ := id hp₀
  have hv₀ : (Γ.argument P o₀).map (·.subst θ) =
      some ((a₀.arg.rename (slot o₀.inst)).subst θ) := by
    rw [argument_of_literalAt hj₀ ha₀]
    rfl
  have h₀ : ∃ j, Γ.instances[o₀.inst]? = some j ∧ PositionOn P R j o₀.pos := ⟨j₀, hj₀, hp₀⟩
  -- The class of each instance.
  have hcls : ∀ n, ∃ c : TransferClass ι Symbol, ∀ j, Γ.instances[n]? = some j →
      c ∈ transferClassesOf P R idx ∧ c.1 = j ∧ (c.2 = none → ∀ p, ¬ PositionOn P R j p) ∧
        ∀ p F, c.2 = some (p, F) →
          FullPosition P R j p ∧ ∃ d, ReachedTransfer P R Γ o₀ d ⟨n, p⟩ F := by
    intro n
    cases hn : Γ.instances[n]? with
    | none => exact ⟨(j₀, none), fun j h => nomatch h⟩
    | some j =>
      rcases hreach n j hn with hno | ⟨p, d, F, hfull, hF⟩
      · refine ⟨(j, none), fun j' hj' => ?_⟩
        obtain rfl : j = j' := Option.some.inj hj'
        exact ⟨mem_transferClassesOf_none hidx j, rfl, fun _ => hno, fun p F h => nomatch h⟩
      · refine ⟨(j, some (p, F)), fun j' hj' => ?_⟩
        obtain rfl : j = j' := Option.some.inj hj'
        refine ⟨mem_transferClassesOf_some hidx hfull.1 (mem_transferList hidx
          fun ω x hx => hF.leafBound hH hΓ hj₀ hp₀ hn hx), rfl, (fun h => nomatch h),
          fun p' F' h => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨hfull, d, hF⟩
  choose cls hcls using hcls
  -- The instances of one class have the same values on their arguments on `R`.
  have hval : ∀ n m j q, Γ.instances[n]? = some j → Γ.instances[m]? = some j →
      cls n = cls m → PositionOn P R j q →
        ((argAt P j q).rename (slot n)).subst θ = ((argAt P j q).rename (slot m)).subst θ := by
    intro n m j q hn hm hnm hq
    obtain ⟨-, -, hnone, hsome⟩ := hcls n j hn
    obtain ⟨-, -, -, hsome'⟩ := hcls m j hm
    cases hc : (cls n).2 with
    | none => exact absurd hq (hnone hc q)
    | some pF =>
      obtain ⟨p, F⟩ := pF
      obtain ⟨hfull, d, hF⟩ := hsome p F hc
      obtain ⟨-, d', hF'⟩ := hsome' p F (by rw [← hnm]; exact hc)
      obtain ⟨a, ha, -⟩ := hfull.1
      have e₁ := hF.apply_eq hΓ h₀ hθ hv₀
      have e₂ := hF'.apply_eq hΓ h₀ hθ hv₀
      rw [argument_of_literalAt (o := ⟨n, p⟩) hn ha] at e₁
      rw [argument_of_literalAt (o := ⟨m, p⟩) hm ha] at e₂
      simp only [Option.map_some] at e₁ e₂
      have e := Option.some.inj (e₁.symm.trans e₂)
      rw [Term.subst_rename, Term.subst_rename] at e ⊢
      apply Term.subst_congr
      intro y hy
      have hy' := hfull.2 q hq y hy
      rw [argAt_of_literalAt ha] at hy'
      exact eq_on_vars_of_subst_eq e y hy'
  -- One instance of each class.
  let k : Nat → Nat := fun n => (transferClassesOf P R idx).idxOf (cls n)
  have hrep : ∀ c, ∃ m, ∀ n, n < Γ.instances.length → k n = c →
      m < Γ.instances.length ∧ k m = c := by
    intro c
    by_cases h : ∃ n, n < Γ.instances.length ∧ k n = c
    · obtain ⟨n, hn, hk⟩ := h
      exact ⟨n, fun _ _ _ => ⟨hn, hk⟩⟩
    · exact ⟨0, fun n hn hk => absurd ⟨n, hn, hk⟩ h⟩
  choose g hg using hrep
  have hrepr : ∀ n j, Γ.instances[n]? = some j →
      Γ.instances[g (k n)]? = some j ∧ cls (g (k n)) = cls n := by
    intro n j hn
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hn
    obtain ⟨hlt', hk⟩ := hg (k n) n hlt rfl
    have hj'' : Γ.instances[g (k n)]? = some Γ.instances[g (k n)] :=
      List.getElem?_eq_getElem hlt'
    obtain ⟨hmem'', hfst'', -⟩ := hcls _ _ hj''
    obtain ⟨-, hfst, -⟩ := hcls n j hn
    have hc : cls (g (k n)) = cls n := (List.idxOf_inj hmem'').mp hk
    refine ⟨?_, hc⟩
    rw [hj'', ← hfst'', hc, hfst]
  -- The folded matching, solved by `θ` read at one instance of each class.
  let θ' : Nat → Term Symbol := fun v => θ (renameSlots g v)
  let E : List (Equation Symbol) :=
    (Γ.equations P).map fun e => (e.1.rename (renameSlots k), e.2.rename (renameSlots k))
  have key : ∀ (n : Nat) (j : ι) (q : Nat), Γ.instances[n]? = some j → PositionOn P R j q →
      (((argAt P j q).rename (slot n)).rename (renameSlots k)).subst θ' =
        ((argAt P j q).rename (slot n)).subst θ := by
    intro n j q hn hq
    obtain ⟨hn', hc⟩ := hrepr n j hn
    rw [← hval (g (k n)) n j q hn' hn hc hq]
    simp only [θ', Term.subst_rename, renameSlots_slot]
  have hE : Solves E θ' := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    obtain ⟨l, -, j, j', hj, hj', hp, hp', e1, e2⟩ := hΓ.exists_link_arguments he
    have h := hθ e he
    rw [e1, e2] at h
    show (e.1.rename (renameSlots k)).subst θ' = (e.2.rename (renameSlots k)).subst θ'
    rw [e1, e2, key _ j _ hj hp, key _ j' _ hj' hp']
    exact h
  -- A principal unifier of its different equations.
  obtain ⟨μ, hμ⟩ := Unifiers.exists_principal_of_solvable (E := E.dedup)
    ⟨θ', fun e he => hE e (List.mem_dedup.mp he)⟩
  have hμΓ : Solves (Γ.equations P) fun v => μ (renameSlots k v) := by
    intro e he
    have h := hμ.1 _ (List.mem_dedup.mpr (List.mem_map_of_mem
      (f := fun e : Equation Symbol => (e.1.rename (renameSlots k), e.2.rename (renameSlots k)))
      he))
    simpa only [Term.subst_rename] using h
  -- The different folded equations are listed folded equations.
  have hsub : E.dedup ⊆ foldedEquationsOf P R idx := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp he')
    obtain ⟨l, -, j, j', hj, hj', hp, hp', e1, e2⟩ := hΓ.exists_link_arguments he
    obtain ⟨hmem, hfst, -⟩ := hcls _ j hj
    obtain ⟨hmem', hfst', -⟩ := hcls _ j' hj'
    have hm := mem_foldedEquationsOf (q := l.1.pos) (q' := l.2.pos) hmem hmem'
      (by rw [hfst]; exact hp) (by rw [hfst']; exact hp')
    rw [hfst, hfst'] at hm
    simp only [e1, e2, Term.rename, Term.subst_comp, Term.subst_var, renameSlots_slot]
    simpa only [Term.rename, Term.subst_comp, Term.subst_var] using hm
  refine ⟨compose (fun v => μ (renameSlots k v)) fun _ => .symbol z, hμΓ.compose _,
    fun x y => Unifiers.absent_subst_symbol z y _, fun o a ha hR => ?_⟩
  obtain ⟨i, -, hia⟩ := exists_of_literal_eq_some ha
  have e : height ((a.arg.rename (slot o.inst)).subst
      (compose (fun v => μ (renameSlots k v)) fun _ => .symbol z)) =
        height ((a.arg.rename (slot (k o.inst))).subst μ) := by
    show height (Term.subst (fun x => Term.subst (fun _ => Term.symbol z)
      (μ (renameSlots k x))) _) = _
    rw [← Term.subst_comp, Unifiers.height_subst_symbol, Term.subst_rename, Term.subst_rename]
    simp only [renameSlots_slot]
  rw [e]
  refine (Unifiers.Principal.height_subst_le_pairs hμ _).trans ?_
  rw [height_rename]
  show _ ≤ heightBound P R idx + _
  exact Nat.add_le_add (heightsAtMost_heightBound hidx i a (mem_of_literalAt hia) hR)
    (length_systemPairs_le (List.nodup_dedup E) hsub)

/-- **A matching without links** has the ground unifier that sends every variable to `z`, under
which every argument keeps its height. -/
theorem exists_unifier_of_links_eq_nil (hidx : ∀ j, j ∈ idx) (z : Symbol)
    {Γ : TranscendentalSyntax.Interaction ι} (hl : Γ.links = []) :
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst σ) ≤ transferBoundOf P R idx := by
  refine ⟨fun _ => .symbol z, fun e he => ?_, fun _ _ => trivial, fun o a ha hR => ?_⟩
  · obtain ⟨l, hl', -⟩ := Interaction.mem_equations.mp he
    rw [hl] at hl'
    exact absurd hl' List.not_mem_nil
  · rw [height_rename_subst_symbol]
    obtain ⟨i, -, hia⟩ := exists_of_literal_eq_some ha
    exact (heightsAtMost_heightBound hidx i a (mem_of_literalAt hia) hR).trans
      (Nat.le_add_right _ _)

/-- **`H_d` from routes** (rows 9 and 12): under (H), when every connected matching with a link
has an occurrence `o₀` on `R` that reaches every instance with a position on `R` at a full
position, `P` satisfies `H_d` for `d = transferBoundOf P R idx`. -/
theorem satisfiesHeight_of_reached (hH : SatisfiesH P R) (hidx : ∀ j, j ∈ idx) (z : Symbol)
    (h : ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ → Connected Γ →
      Γ.links ≠ [] → ∃ o₀ j₀, Γ.instances[o₀.inst]? = some j₀ ∧ PositionOn P R j₀ o₀.pos ∧
        ∀ n j, Γ.instances[n]? = some j → (∀ p, ¬ PositionOn P R j p) ∨
          ∃ p d F, FullPosition P R j p ∧ ReachedTransfer P R Γ o₀ d ⟨n, p⟩ F) :
    SatisfiesHeight P R (transferBoundOf P R idx) := by
  refine satisfiesHeight_of_connected z fun Γ hΓ hc => ?_
  by_cases hl : Γ.links = []
  · exact exists_unifier_of_links_eq_nil hidx z hl
  · obtain ⟨o₀, j₀, hj₀, hp₀, hreach⟩ := h Γ hΓ hc hl
    exact exists_unifier_of_reached hH hidx z hΓ hj₀ hp₀ hreach

end Folding

end Matchings
end Contraction
