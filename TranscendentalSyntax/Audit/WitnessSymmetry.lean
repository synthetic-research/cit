import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Staging.StagingBySymbols
import TranscendentalSyntax.Examples.Tools.Classes
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Examples.Staging.WitnessSymmetryBySymbols
import TranscendentalSyntax.Execution.Readings
import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Audit.Sharing
import TranscendentalSyntax.Audit.Staging
import TranscendentalSyntax.Audit.Statements
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022

/-!
# Colour bracketing by witness symmetry: ES2022's Theorem 3.18 and Lemma 3.17, and the thesis's
Theorem 64.10 and Lemma 64.9, fail on counts

The witness is the paper's constellation of colour bracketing by witness symmetry (Section
`sec:mechanisms`), whose programme `Examples/Staging/WitnessSymmetryBySymbols.lean` executes:

  `Φ = [+b(x), −b(x), +a(y)] ⊎ [−a(z), d(z)] ⊎ [−a(z), e(z)]`,

read as an ES2022 constellation (`ΦW`), in which `d(z)` and `e(z)` are uncoloured rays. The
selections are `A = {±a}` and `B = {±b}`, both closed under `op` and disjoint: the archive's
"A = {a} and B = {b}". The entry compared is `[d(u), e(v)]`, one ray headed by `d` and one headed
by `e` in either order (`DE`); variants keep this form (`de_variant`).

* The translated programme of `Ex_B(Φ)` corresponds to the library's staged programme `T`
  (`exB`). Every literal of `T` has the symbol `a`, so `T` accepts on `{a}` what it accepts on
  `{a, b}` (`staged_accepted_iff`), where it has exactly two classes with the entry `[d(u), e(v)]`
  (`Examples.WitnessSymmetryBySymbols.staged_maximal`).
* The translated programme of `Φ` corresponds to the library's direct programme `D` (`directΦW`),
  which has exactly one class with that entry on `{a, b}`
  (`Examples.WitnessSymmetryBySymbols.direct_maximal`).
* **Counting the classes of one form** (`Execution.ListsClasses.length_eq_of_sameCounts`):
  executions with the same counts have as many classes whose resolvent has a property kept by
  variants. So the staged and the direct executions do not have the same counts
  (`not_sameCounts`).

So:

* **ES2022's Theorem 3.18** (Confluence, p. 29) fails on counts: `Ex_{A∪B}(Φ)` has one class with
  the entry `[d(u), e(v)]` and `Ex_A(Ex_B(Φ))` two (`not_theorem318_counts`, F17). So does the
  thesis's **Theorem 64.10** (p. 304) (`not_theorem6410_counts`). The premise
  `Φ ⋒_{A∪B} ∅ = ∅` holds (`noSharedVariables_empty`).
* At `Φ′ = ∅`, **ES2022's Lemma 3.17** (p. 28) fails on counts: `Ex_{A∪B}(Ex_B(Φ) ⊎ ∅)` has two
  classes with that entry and `Ex_{A∪B}(Φ ⊎ ∅)` one (`not_lemma317_counts`, F18, the witness by
  witness symmetry). So does the thesis's **Lemma 64.9** (p. 302) (`not_lemma649_counts`), whose
  premise holds since `∅` shares no ray (`noSharedRays_empty`).

Each is refuted for the selections closed under `op`, which the printed statements imply
(`Theorem318.opClosed`, `Theorem6410.opClosed`, `Lemma317.opClosed`, `Lemma649.opClosed`). ES2022's
execution on a selection closed under `op` matches the library's execution with structural
maximality (`Execution.matching`). Nothing is claimed here about sets of entries.

Sources. The paper, Section 3.2 (`sec:mechanisms`): "Another constellation has two staged classes
that expand to one class, through an automorphism of a 2-cycle: witness symmetry"; its Table
`tab:audit`, in the rows of Lemma 3.17 ("the colour-bracketing witnesses above: instantiation,
witness symmetry", at `Φ′ = ∅`) and of Theorem 3.18 ("instantiation; witness symmetry"); and items
F17 ("The witness of colour bracketing by witness symmetry, as a failure of ES2022's Theorem 3.18")
and F18 ("The two witnesses of colour bracketing, by instantiation and by witness symmetry, as
failures of ES2022's Lemma 3.17 at `Φ′ = ∅`"), whose witness by instantiation is
`ColourBracketing.not_lemma317`. The archive's counterparts are
`MultiplicityCounterexample.theorem3_18_fails` and `MultiplicityCounterexample.lemma3_17_fails`
(`Calibration/MultiplicityCounterexample.lean`), which count "at least two" staged occurrences;
here both counts are exact.
-/

namespace TranscendentalSyntax

universe u u' v

/-! ## Counting the classes of one form -/

namespace Execution

variable {ι : Type u} {ι' : Type u'} {Symbol : Type v} [DecidableEq Symbol]
  {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
  {P' : ι' → Clause Symbol} {A' : Symbol → Prop} {c' : Completion}
  {E : Clause Symbol → Prop}

/-- A list of classes carries over to a selection and a completion that accept the same
interactions. -/
theorem ListsClasses.of_accepted_iff {A₀ : Symbol → Prop} {c₀ : Completion}
    (hacc : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A₀ c₀)
    {L : List (Interaction ι)} (h : ListsClasses P A c E L) : ListsClasses P A₀ c₀ E L where
  accepted δ hδ := (hacc δ).mp (h.accepted δ hδ)
  resolvent := h.resolvent
  pairwise := h.pairwise
  complete δ hδ hE := h.complete δ ((hacc δ).mpr hδ) hE

/-- **The classes of one form, without repetition.** When `L` lists the classes whose resolvent has
a property `E` kept by variants, the classes of the execution with that property form a list
without repetition of the length of `L`. -/
theorem ListsClasses.exists_classes (hE : ∀ r r', Clause.Variant r r' → E r → E r')
    {L : List (Interaction ι)} (h : ListsClasses P A c E L) :
    ∃ K : List (Execution P A c), K.Nodup ∧ K.length = L.length ∧
      ∀ κ, E (Execution.resolvent P A c κ) ↔ κ ∈ K := by
  refine ⟨L.pmap (fun δ hδ => Execution.mk P A c δ (h.accepted δ hδ)) fun _ hδ => hδ, ?_,
    by simp, fun κ => ?_⟩
  · unfold List.Nodup
    exact h.pairwise.pmap _ (by
      intro _ _ _ _ hni heq
      exact hni ((mk_eq_mk_iff _ _).1 heq))
  · rw [List.mem_pmap]
    constructor
    · intro hv
      obtain ⟨δ, hδ, hiso⟩ := h.complete _ (rep_accepted P A c κ) hv
      exact ⟨δ, hδ, (eq_mk_of_isomorphic _ hiso).symm⟩
    · rintro ⟨δ, hδ, rfl⟩
      exact hE _ _ (resolvent_mk_variant _).symm (h.resolvent δ hδ)

/-- **Counting classes of one form.** Two executions with the same counts have as many classes
whose resolvent has a property kept by variants: two lists of these classes have the same
length. -/
theorem ListsClasses.length_eq_of_sameCounts (hE : ∀ r r', Clause.Variant r r' → E r → E r')
    (hs : SameCounts P A c P' A' c') {L : List (Interaction ι)} {L' : List (Interaction ι')}
    (h : ListsClasses P A c E L) (h' : ListsClasses P' A' c' E L') : L.length = L'.length := by
  obtain ⟨K, hK, hlen, hmem⟩ := h.exists_classes hE
  obtain ⟨K', hK', hlen', hmem'⟩ := h'.exists_classes hE
  obtain ⟨m⟩ := hs
  have hmap : (K.map m.toFun).Nodup :=
    hK.map m.toFun fun _ _ hne heq => hne (m.toFun_injective heq)
  rw [← hlen, ← hlen', ← List.length_map (f := m.toFun)]
  refine ((List.perm_ext_iff_of_nodup hmap hK').mpr fun κ' => ?_).length_eq
  constructor
  · intro hκ'
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.mp hκ'
    exact (hmem' _).mp (hE _ _ (m.variant κ) ((hmem κ).mpr hκ))
  · intro hκ'
    have hE' : E (Execution.resolvent P A c (m.invFun κ')) :=
      hE _ _ (m.symm.variant κ') ((hmem' κ').mpr hκ')
    exact List.mem_map.mpr ⟨m.invFun κ', (hmem _).mp hE', m.right_inv κ'⟩

end Execution

namespace ES2022

namespace WitnessSymmetry

open Examples.WitnessSymmetryBySymbols
open TranscendentalSyntax.Execution (Correspondence rep)

/-! ## The witness -/

/-- The constellation `[+b(x), −b(x), +a(y)] ⊎ [−a(z), d(z)] ⊎ [−a(z), e(z)]`. -/
def ΦW : Cl → Star Sym :=
  constellation Φ

theorem programme_ΦW : programme ΦW = Φ :=
  programme_constellation Φ

/-- The colours of symbol `b`. -/
def bColours : Colour Sym → Prop :=
  fun c => c.symbol = .b

/-- The colours of symbol `a`. -/
def aColours : Colour Sym → Prop :=
  fun c => c.symbol = .a

theorem bColours_opClosed : OpClosed bColours :=
  fun _ h => h

theorem aColours_opClosed : OpClosed aColours :=
  fun _ h => h

theorem disjoint : Colour.Disjoint aColours bColours := by
  rintro c (h : c.symbol = .a) (h' : c.symbol = .b)
  rw [h] at h'
  cases h'

theorem underlyingSymbols_bColours : underlyingSymbols bColours = onlyB :=
  funext fun s => propext ⟨fun ⟨_, hc, he⟩ => by subst he; exact hc, fun h => ⟨⟨.pos, s⟩, h, rfl⟩⟩

theorem underlyingSymbols_ab : underlyingSymbols (Colour.union aColours bColours) = aAndB :=
  funext fun s => propext ⟨fun ⟨_, hc, he⟩ => by subst he; exact hc,
    fun h => ⟨⟨.pos, s⟩, h, rfl⟩⟩

/-- Variants keep the form `[d(u), e(v)]`. -/
theorem de_variant (r r' : Clause Sym) (hv : Clause.Variant r r') (h : DE r) : DE r' :=
  Clause.TwoTerms.of_variant (fun _ ρ ht => ht.subst ρ) (fun _ ρ ht => ht.subst ρ) hv.symm h

/-! ## The two sides -/

/-- The staged programme accepts on `S` what it accepts on `{a, b}`, when `S` contains `a`: every
literal of the staged programme has the symbol `a`. -/
theorem staged_accepted_iff {S : Sym → Prop} (ha : S .a)
    (δ : Interaction (Empty ⊕ _root_.TranscendentalSyntax.Execution Φ onlyB .maximal)) :
    δ.Accepted (T .maximal) aAndB .maximal ↔ δ.Accepted (T .maximal) S .maximal :=
  Interaction.accepted_iff_of_symbols (fun _ _ _ hk => by
    rcases staged_literal firstOK_maximal hk with ⟨-, -, w, rfl⟩ | ⟨-, -, u, rfl⟩
    · exact ⟨fun _ => ha, fun _ => Or.inl rfl⟩
    · exact ⟨fun _ => ha, fun _ => Or.inl rfl⟩) .maximal δ

/-- The direct programme accepts on `S` what it accepts on `{a, b}`, when `S` contains `a` and
`b`. -/
theorem direct_accepted_iff {S : Sym → Prop} (ha : S .a) (hb : S .b)
    (δ : Interaction (Empty ⊕ Cl)) :
    δ.Accepted D aAndB .maximal ↔ δ.Accepted D S .maximal :=
  Interaction.accepted_iff_of_symbols (fun i _ _ hk => by
    rcases i with e | i
    · exact e.elim
    · rcases clause_literal (i := i) hk with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, rfl⟩
      · exact ⟨fun _ => hb, fun _ => Or.inr rfl⟩
      · exact ⟨fun _ => hb, fun _ => Or.inr rfl⟩
      · exact ⟨fun _ => ha, fun _ => Or.inl rfl⟩
      · exact ⟨fun _ => ha, fun _ => Or.inl rfl⟩) .maximal δ

/-- **The staged and the direct executions do not have the same counts**, on a selection `S` of
the staged programme that contains `a` and a selection `S'` of the direct programme that contains
`a` and `b`: two classes with the entry `[d(u), e(v)]` against one. -/
theorem not_sameCounts {S S' : Sym → Prop} (ha : S .a) (ha' : S' .a) (hb' : S' .b) :
    ¬ Execution.SameCounts (T .maximal) S .maximal D S' .maximal := fun hs => by
  have h := Execution.ListsClasses.length_eq_of_sameCounts de_variant hs
    (staged_maximal.of_accepted_iff (staged_accepted_iff ha))
    (direct_maximal.of_accepted_iff (direct_accepted_iff ha' hb'))
  simp at h

/-- The translated programme of `Ex_B(Φ)` corresponds to the staged programme `T`. -/
noncomputable def exB (S : Sym → Prop) (c : Completion) :
    Correspondence (programme (ex ΦW bColours)) (T .maximal) S c :=
  (exCorrespondence bColours_opClosed programme_ΦW underlyingSymbols_bColours S c).trans
    (emptyStagedCorrespondence Φ (rep Φ onlyB .maximal) S c).symm

/-- The translated programme of `Φ` corresponds to the direct programme `D`. -/
def directΦW (S : Sym → Prop) (c : Completion) : Correspondence (programme ΦW) D S c :=
  (correspondenceOfEq programme_ΦW S c).trans (Staging.directCorrespondence Φ S c)

/-! ## Theorem 3.18 and Theorem 64.10 -/

/-- **ES2022's Theorem 3.18 fails on counts for selections closed under `op`** (F17), with
`A = {±a}` and `B = {±b}`: `Ex_{A∪B}(Φ)` has one class with the entry `[d(u), e(v)]` and
`Ex_A(Ex_B(Φ))` two. -/
theorem not_theorem318_counts : ¬ Theorem318.{0, 0} Sym .opClosed .counts := fun h => by
  have h₁ := (same_ex_ex_iff (aColours_opClosed.union bColours_opClosed) aColours_opClosed
    .counts).mp (h Cl ΦW aColours bColours aColours_opClosed bColours_opClosed disjoint
      (noSharedVariables_empty ΦW _)).2
  have h₂ := ((Reading.Holds.of_correspondence .counts (directΦW _ .maximal)).symm.trans h₁).trans
    (Reading.Holds.of_correspondence .counts (exB _ .maximal))
  exact not_sameCounts ⟨⟨.pos, .a⟩, rfl, rfl⟩ ⟨⟨.pos, .a⟩, Or.inl rfl, rfl⟩
    ⟨⟨.pos, .b⟩, Or.inr rfl, rfl⟩ (Reading.Holds.symm h₂)

/-- **The thesis's Theorem 64.10 fails on counts for selections closed under `op`.** -/
theorem not_theorem6410_counts : ¬ Theorem6410.{0, 0} Sym .opClosed .counts := fun h =>
  not_theorem318_counts (theorem6410_iff_theorem318.mp h)

/-! ## Lemma 3.17 and Lemma 64.9, at `Φ′ = ∅` -/

/-- `Ex_b(Φ) ⊎ ∅` is the staged programme `T`. -/
noncomputable def exBEmpty (S : Sym → Prop) (c : Completion) :
    Correspondence (programme (union (ex ΦW bColours) empty)) (T .maximal) S c :=
  exUnionCorrespondence bColours_opClosed programme_ΦW programme_empty underlyingSymbols_bColours
    S c

/-- `Φ ⊎ ∅` is the direct programme `D`. -/
def ΦWEmpty (S : Sym → Prop) (c : Completion) :
    Correspondence (programme (union ΦW empty)) D S c :=
  ((unionCorrespondence programme_ΦW programme_empty S c).trans
    (sumEmptyCorrespondence Φ S c)).trans (Staging.directCorrespondence Φ S c)

/-- The two sides of Lemma 3.17 do not have the same counts for `Φ`, `Φ′ = ∅`, `A = {±a}` and
`B = {±b}`. -/
theorem lemma317_sides :
    ¬ Same .counts (preExecution ΦW empty aColours bColours)
      (ex (union ΦW empty) (Colour.union aColours bColours)) :=
  not_same_counts_of_correspondences (aColours_opClosed.union bColours_opClosed)
    underlyingSymbols_ab (exBEmpty _ .maximal) (ΦWEmpty _ .maximal)
    (not_sameCounts (Or.inl rfl) (Or.inl rfl) (Or.inr rfl))

/-- **ES2022's Lemma 3.17 fails on counts at `Φ′ = ∅` for selections closed under `op`** (F18,
the witness by witness symmetry). -/
theorem not_lemma317_counts : ¬ Lemma317.{0, 0} Sym .opClosed .counts := fun h =>
  lemma317_sides (h Cl Empty ΦW empty aColours bColours aColours_opClosed bColours_opClosed
    (noSharedVariables_empty ΦW _))

/-- **The thesis's Lemma 64.9 fails on counts at `Φ′ = ∅` for selections closed under `op`.** -/
theorem not_lemma649_counts : ¬ Lemma649.{0, 0} Sym .opClosed .counts := fun h =>
  lemma317_sides (h Cl Empty ΦW empty aColours bColours aColours_opClosed bColours_opClosed
    (noSharedRays_empty ΦW _))

end WitnessSymmetry

end ES2022

end TranscendentalSyntax
