import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Execution.Readings
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022

/-!
# Constellations, unions and executions as constellations, in ES2022's words

The compositional statements of ES2022 and of Eng's thesis compare constellations built from
unions and executions. This module gives the three operations and the two readings in which the
statements are compared.

* The **union** `Φ ⊎ Φ′` of two constellations (`union`): the family indexed by the disjoint sum of
  their index types. ES2022 writes `Φ + Φ′` for constellations and `Φ ⊎ Φ′` in its statements; a
  constellation is a family, so equal stars at different indices stay distinct (Definition 2.6 and
  p. 17: "The purpose of defining constellations as multiset (actually indexed families) is to allow a
  quantitative analysis in the normal form").
* The **empty constellation** `∅` (`empty`), indexed by the empty type.
* The **execution as a constellation** `Ex_A(Φ)` (`ex`): one star for each class of correct saturated
  diagrams, the actualisation of the class's representative. ES2022's Definition 2.27 defines
  `Ex_A(Φ)` as the set of actualisations of correct saturated diagrams; the paper presents it as a
  constellation with one star for each class (its Definition 2.11, `def:execution`, item 1, F7), and
  as a set of entries (item 2, F8). `Ex(Φ)` is the execution on all colours (`allColours`).
* **The two readings** (`Same`). An equality `Φ = Φ′` between constellations, as the statements write
  it, is read as the same entries (`Reading.entries`, the paper's `≃_E`) or as the same entries with
  the same multiplicities (`Reading.counts`, `≃_#`), the paper's Definition 2.13 (`def:readings`). A
  star is compared as the clause of the items of its rays (`programme`), up to `Clause.Variant`: up to
  renaming and reordering. The readings are those of `Execution/Readings.lean`.

What is proved: each reading is an equivalence relation (`Same.refl`, `Same.symm`, `Same.trans`),
the counts reading implies the entries reading (`Same.entries`), and the execution of a constellation
as a constellation agrees, in both readings, with the library's execution of the translated programme
when the selection is closed under `op` (`Execution.matching`, `same_ex_iff`).
-/

namespace TranscendentalSyntax

namespace ES2022

universe u v v' v''

variable {Symbol : Type u}

/-! ## Union, the empty constellation and execution -/

/-- The union `Φ ⊎ Φ′` of two constellations: the stars of `Φ` at the indices `inl i` and those of
`Φ′` at `inr i′`. -/
def union {ι : Type v} {ι' : Type v'} (Φ : ι → Star Symbol) (Φ' : ι' → Star Symbol) :
    ι ⊕ ι' → Star Symbol :=
  Sum.elim Φ Φ'

@[simp] theorem union_inl {ι : Type v} {ι' : Type v'} (Φ : ι → Star Symbol)
    (Φ' : ι' → Star Symbol) (i : ι) : union Φ Φ' (.inl i) = Φ i := rfl

@[simp] theorem union_inr {ι : Type v} {ι' : Type v'} (Φ : ι → Star Symbol)
    (Φ' : ι' → Star Symbol) (i : ι') : union Φ Φ' (.inr i) = Φ' i := rfl

/-- The empty constellation `∅`. -/
def empty : Empty → Star Symbol :=
  Empty.elim

/-- All colours: the selection of `Ex(Φ)`, written without a subscript. -/
def allColours : Colour Symbol → Prop :=
  fun _ => True

theorem allColours_opClosed : OpClosed (allColours (Symbol := Symbol)) :=
  fun _ _ => trivial

/-- The union `A ∪ B` of two selections. -/
def Colour.union (A B : Colour Symbol → Prop) : Colour Symbol → Prop :=
  fun c => A c ∨ B c

theorem OpClosed.union {A B : Colour Symbol → Prop} (hA : OpClosed A) (hB : OpClosed B) :
    OpClosed (Colour.union A B) := by
  rintro c (h | h)
  · exact Or.inl (hA c h)
  · exact Or.inr (hB c h)

/-- Two selections are disjoint: no colour is in both. -/
def Colour.Disjoint (A B : Colour Symbol → Prop) : Prop :=
  ∀ c, A c → B c → False

/-- The execution `Ex_A(Φ)` as a constellation (ES2022, Definition 2.27; the paper's
Definition 2.11, item 1, F7): indexed by the classes of correct saturated diagrams on `A` over `Φ`,
each with the actualisation of its representative. -/
noncomputable def ex [DecidableEq Symbol] {ι : Type v} (Φ : ι → Star Symbol)
    (A : Colour Symbol → Prop) : Execution Φ A → Star Symbol :=
  Execution.actualisation Φ A

/-! ## The two readings -/

/-- The two readings of an equality between constellations (the paper's Definition 2.13,
`def:readings`). -/
inductive Reading where
  /-- The same set of entries, `≃_E`. -/
  | entries
  /-- The same entries with the same multiplicities, `≃_#`. -/
  | counts
  deriving DecidableEq, Repr

namespace Reading

variable {κ : Type v} {κ' : Type v'} {κ'' : Type v''}

/-- A reading between two families of clauses: `Readings.SameClauses` for `entries`, and
`Readings.SameCounts` for `counts`. -/
def Holds : Reading → (κ → Clause Symbol) → (κ' → Clause Symbol) → Prop
  | .entries, F, F' => Readings.SameClauses F F'
  | .counts, F, F' => Readings.SameCounts F F'

theorem Holds.refl (r : Reading) (F : κ → Clause Symbol) : r.Holds F F := by
  cases r
  · exact Readings.SameClauses.refl _
  · exact Readings.SameCounts.refl _

theorem Holds.symm {r : Reading} {F : κ → Clause Symbol} {F' : κ' → Clause Symbol}
    (h : r.Holds F F') : r.Holds F' F := by
  cases r
  · exact Readings.SameClauses.symm h
  · exact Readings.SameCounts.symm h

theorem Holds.trans {r : Reading} {F : κ → Clause Symbol} {F' : κ' → Clause Symbol}
    {F'' : κ'' → Clause Symbol} (h : r.Holds F F') (h' : r.Holds F' F'') : r.Holds F F'' := by
  cases r
  · exact Readings.SameClauses.trans h h'
  · exact Readings.SameCounts.trans h h'

/-- Two families with a matching are equal in both readings. -/
theorem Holds.of_matching (r : Reading) {F : κ → Clause Symbol} {F' : κ' → Clause Symbol}
    (m : Readings.Matching F F') : r.Holds F F' := by
  cases r
  · exact Readings.SameCounts.sameClauses ⟨m⟩
  · exact ⟨m⟩

/-- The counts reading implies the entries reading. -/
theorem Holds.entries {F : κ → Clause Symbol} {F' : κ' → Clause Symbol}
    (h : Reading.counts.Holds F F') : Reading.entries.Holds F F' :=
  Readings.SameCounts.sameClauses h

end Reading

/-- Two constellations are equal in a reading: in `entries`, each star of either is, up to
renaming and reordering, a star of the other; in `counts`, mutually inverse maps between their
indices match each star with such a star of the other. -/
def Same {ι : Type v} {ι' : Type v'} (r : Reading) (Φ : ι → Star Symbol)
    (Φ' : ι' → Star Symbol) : Prop :=
  r.Holds (programme Φ) (programme Φ')

namespace Same

variable {ι : Type v} {ι' : Type v'} {ι'' : Type v''}

theorem refl (r : Reading) (Φ : ι → Star Symbol) : Same r Φ Φ :=
  Reading.Holds.refl r _

theorem symm {r : Reading} {Φ : ι → Star Symbol} {Φ' : ι' → Star Symbol} (h : Same r Φ Φ') :
    Same r Φ' Φ :=
  Reading.Holds.symm h

theorem trans {r : Reading} {Φ : ι → Star Symbol} {Φ' : ι' → Star Symbol}
    {Φ'' : ι'' → Star Symbol} (h : Same r Φ Φ') (h' : Same r Φ' Φ'') : Same r Φ Φ'' :=
  Reading.Holds.trans h h'

/-- The counts reading implies the entries reading. -/
theorem entries {Φ : ι → Star Symbol} {Φ' : ι' → Star Symbol} (h : Same .counts Φ Φ') :
    Same .entries Φ Φ' :=
  Reading.Holds.entries h

/-- A difference in entries is a difference in both readings. -/
theorem not_of_not_entries {Φ : ι → Star Symbol} {Φ' : ι' → Star Symbol}
    (h : ¬ Same .entries Φ Φ') (r : Reading) : ¬ Same r Φ Φ' := by
  cases r
  · exact h
  · exact fun h' => h h'.entries

end Same

/-- Two constellations have the same entries when each star of either has a variant among the
stars of the other. -/
theorem same_entries_iff {ι : Type v} {ι' : Type v'} {Φ : ι → Star Symbol}
    {Φ' : ι' → Star Symbol} :
    Same .entries Φ Φ' ↔
      (∀ i, ∃ i', Clause.Variant (programme Φ i) (programme Φ' i')) ∧
        ∀ i', ∃ i, Clause.Variant (programme Φ' i') (programme Φ i) :=
  Iff.rfl

/-! ## ES2022's execution and the library's -/

namespace Execution

variable [DecidableEq Symbol] {ι : Type v} {Φ : ι → Star Symbol} {A : Colour Symbol → Prop}

/-- For a selection closed under `op`, the classes of ES2022's execution and of the library's
execution of the translated programme on the underlying symbols, for structural maximality, match,
with variant stars (`toExecution`, `actualisation_variant_resolvent`). -/
noncomputable def matching (hA : OpClosed A) :
    Readings.Matching (programme (ex Φ A))
      (_root_.TranscendentalSyntax.Execution.resolvent (programme Φ) (underlyingSymbols A)
        .maximal) where
  toFun := toExecution hA
  invFun := ofExecution hA
  left_inv := ofExecution_toExecution hA
  right_inv := toExecution_ofExecution hA
  variant κ := actualisation_variant_resolvent hA κ

end Execution

/-- For a selection closed under `op`, ES2022's execution as a constellation is equal, in a reading,
to a constellation `Ψ` exactly when the library's execution of the translated programme on the
underlying symbols, for structural maximality, is: its resolvents are, in that reading, the stars
of `Ψ`. -/
theorem same_ex_iff [DecidableEq Symbol] {ι : Type v} {ι' : Type v'} {Φ : ι → Star Symbol}
    {A : Colour Symbol → Prop} (hA : OpClosed A) (r : Reading) (Ψ : ι' → Star Symbol) :
    Same r (ex Φ A) Ψ ↔
      r.Holds (_root_.TranscendentalSyntax.Execution.resolvent (programme Φ)
        (underlyingSymbols A) .maximal) (programme Ψ) :=
  ⟨fun h => Reading.Holds.trans (Reading.Holds.of_matching r (Execution.matching hA).symm) h,
    fun h => Reading.Holds.trans (Reading.Holds.of_matching r (Execution.matching hA)) h⟩

end ES2022

end TranscendentalSyntax
