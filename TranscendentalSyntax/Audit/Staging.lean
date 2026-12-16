import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Examples.Tools.Classes
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Execution.Readings
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Audit.Orthogonality
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022
import TranscendentalSyntax.Sources.Tests.Roots
import TranscendentalSyntax.Sources.Tests.Orthogonality

/-!
# Executions inside unions, as staged programmes

ES2022's compositional statements execute a constellation, put the stars of its execution next to
another constellation, and execute again: `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′)` (Lemma 3.17),
`Ex_A(Φ₁ ⊎ Ex_A(Φ₂ ⊎ Φ₃))` (Theorem 5.20). For a selection closed under `op`, this module carries
such constellations to the library's staged programmes (`Staging/Staging`), whose executions
the examples of `Examples/` compute.

* **Two executions** are equal in a reading exactly when the library's executions of the translated
  programmes are (`same_ex_ex_iff`). Programmes that correspond (`Execution.Correspondence`) have
  executions equal in both readings (`Reading.Holds.of_correspondence`).
* **An execution next to a constellation.** The translated programme of `Φ′ ⊎ Ex_A(Φ)` corresponds
  to the staged programme of `Φ′` and `Φ`, which puts the resolvent of each class of `Φ` next to
  `Φ′` (`unionExCorrespondence`); so does that of `Ex_A(Φ) ⊎ Φ′` (`exUnionCorrespondence`). A
  correspondence of first stages gives one of staged programmes (`stagedCorrespondence`). The
  translated programme of `Ex_A(Φ)` alone corresponds to the resolvents of the classes of `Φ`
  (`exCorrespondence`), and the empty constellation adds no clause (`programme_empty`,
  `sumEmptyCorrespondence`, `emptyStagedCorrespondence`).
* **Failures.** Two executions whose programmes correspond to programmes with different executions
  on sets differ in both readings (`not_same_of_correspondences`), and on counts when the
  executions differ on counts (`not_same_counts_of_correspondences`). An execution with a class
  differs in both readings from one without (`not_same_of_accepted`).
* **Tests.** ⊥fin and ⊥1 read, in each reading, the library's test of any programme that
  corresponds to the translated union (`orthogonal_fin_counts_iff_of` and its companions). ⊥R
  implies ⊥1, as does ⊥R with the roots as printed (`Orthogonal.one_of_roots`,
  `Orthogonal.one_of_printedRoots`). ⊥R holds when every class has a variant of the roots as
  its resolvent, on sets (`orthogonal_roots_entries_of`) and, with one class, on counts
  (`orthogonal_roots_counts_of`). The roots have no literal (`rootsFrom_noLiteral`), so ⊥R fails in
  both readings when a class has a literal in its resolvent (`not_orthogonal_roots_of_literal`). A
  corresponding programme with one class gives ⊥1 in both readings (`orthogonal_one_of_oneClass`,
  `orthogonal_one_of_listing`); one with neither one class nor one resolvent refutes it in both
  (`not_orthogonal_one_of`), as does a listing with two classes whose resolvents differ in length
  (`not_orthogonal_one_of_listing`).

No source states these results: they translate ES2022's statements for the examples.
-/

namespace TranscendentalSyntax

namespace ES2022

open TranscendentalSyntax.Execution (Correspondence resolvent rep)

universe u v v' v'' w w'

variable {Symbol : Type u} [DecidableEq Symbol]

/-! ## Readings of executions -/

/-- Corresponding programmes have executions equal in both readings. -/
theorem Reading.Holds.of_correspondence (r : Reading) {ι : Type v} {ι' : Type v'}
    {P : ι → Clause Symbol} {Q : ι' → Clause Symbol} {A : Symbol → Prop} {c : Completion}
    (C : Correspondence P Q A c) : r.Holds (resolvent P A c) (resolvent Q A c) := by
  cases r
  · exact C.sameResolvents
  · exact C.sameCounts

/-- For selections closed under `op`, two of ES2022's executions are equal in a reading exactly when
the library's executions of the translated programmes, on the underlying symbols, for structural
maximality, are. -/
theorem same_ex_ex_iff {ι : Type v} {ι' : Type v'} {Φ : ι → Star Symbol} {Ψ : ι' → Star Symbol}
    {A B : Colour Symbol → Prop} (hA : OpClosed A) (hB : OpClosed B) (r : Reading) :
    Same r (ex Φ A) (ex Ψ B) ↔
      r.Holds (resolvent (programme Φ) (underlyingSymbols A) .maximal)
        (resolvent (programme Ψ) (underlyingSymbols B) .maximal) := by
  rw [same_ex_iff hA r (ex Ψ B)]
  exact ⟨fun h => h.trans (Reading.Holds.of_matching r (Execution.matching hB)),
    fun h => h.trans (Reading.Holds.of_matching r (Execution.matching hB)).symm⟩

/-! ## Correspondences -/

/-- Equal programmes correspond. -/
def correspondenceOfEq {ι : Type v} {P Q : ι → Clause Symbol} (h : P = Q) (A : Symbol → Prop)
    (c : Completion) : Correspondence P Q A c :=
  h ▸ Correspondence.refl P A c

/-- The translated programme of `Φ ⊎ Φ′`. -/
def unionCorrespondence {ι : Type v} {ι' : Type v'} {Φ : ι → Star Symbol}
    {Φ' : ι' → Star Symbol} {P : ι → Clause Symbol} {P' : ι' → Clause Symbol}
    (hP : programme Φ = P) (hP' : programme Φ' = P') (A : Symbol → Prop) (c : Completion) :
    Correspondence (programme (union Φ Φ')) (Sum.elim P P') A c :=
  correspondenceOfEq (by rw [programme_union, hP, hP']) A c

/-- **`Φ′ ⊎ Ex_A(Φ)` is a staged programme**: the translated programme of `Φ′`, next to the
resolvent of each class of the translated programme of `Φ`. -/
noncomputable def unionExCorrespondence {ι : Type v} {ι' : Type v'} {Φ : ι → Star Symbol}
    {Φ' : ι' → Star Symbol} {A : Colour Symbol → Prop} (hA : OpClosed A) {P : ι → Clause Symbol}
    {P' : ι' → Clause Symbol} {S : Symbol → Prop} (hP : programme Φ = P)
    (hP' : programme Φ' = P') (hS : underlyingSymbols A = S) (A' : Symbol → Prop)
    (c' : Completion) :
    Correspondence (programme (union Φ' (ex Φ A))) (Staging.staged P' P (rep P S .maximal))
      A' c' := by
  subst hP hP' hS
  exact Correspondence.reindexVariant (Sum.map id (Execution.toExecution hA))
    (Sum.map id (Execution.ofExecution hA))
    (fun i => by cases i <;> simp [Execution.ofExecution_toExecution])
    (fun i => by cases i <;> simp [Execution.toExecution_ofExecution])
    (fun i => by
      cases i with
      | inl x => exact Clause.Variant.refl _
      | inr κ => exact (Execution.matching hA).variant κ)
    A' c'

/-- **`Ex_A(Φ) ⊎ Φ′` is a staged programme**, as `Φ′ ⊎ Ex_A(Φ)` is. -/
noncomputable def exUnionCorrespondence {ι : Type v} {ι' : Type v'} {Φ : ι → Star Symbol}
    {Φ' : ι' → Star Symbol} {A : Colour Symbol → Prop} (hA : OpClosed A) {P : ι → Clause Symbol}
    {P' : ι' → Clause Symbol} {S : Symbol → Prop} (hP : programme Φ = P)
    (hP' : programme Φ' = P') (hS : underlyingSymbols A = S) (A' : Symbol → Prop)
    (c' : Completion) :
    Correspondence (programme (union (ex Φ A) Φ')) (Staging.staged P' P (rep P S .maximal))
      A' c' := by
  subst hP hP' hS
  exact Correspondence.reindexVariant
    (Sum.elim (fun κ => Sum.inr (Execution.toExecution hA κ)) Sum.inl)
    (Sum.elim Sum.inr (fun κ => Sum.inl (Execution.ofExecution hA κ)))
    (fun i => by cases i <;> simp [Execution.ofExecution_toExecution])
    (fun i => by cases i <;> simp [Execution.toExecution_ofExecution])
    (fun i => by
      cases i with
      | inl κ => exact (Execution.matching hA).variant κ
      | inr x => exact Clause.Variant.refl _)
    A' c'

/-- **`Ex_A(Φ)` is the programme of the resolvents** of the classes of the translated programme of
`Φ`. -/
noncomputable def exCorrespondence {ι : Type v} {Φ : ι → Star Symbol} {A : Colour Symbol → Prop}
    (hA : OpClosed A) {P : ι → Clause Symbol} {S : Symbol → Prop} (hP : programme Φ = P)
    (hS : underlyingSymbols A = S) (A' : Symbol → Prop) (c' : Completion) :
    Correspondence (programme (ex Φ A)) (fun κ => (rep P S .maximal κ).resolvent P) A' c' := by
  subst hP hS
  exact Correspondence.reindexVariant (Execution.toExecution hA) (Execution.ofExecution hA)
    (Execution.ofExecution_toExecution hA) (Execution.toExecution_ofExecution hA)
    (fun κ => (Execution.matching hA).variant κ) A' c'

omit [DecidableEq Symbol] in
theorem programme_empty : programme (empty (Symbol := Symbol)) = Empty.elim :=
  funext fun e => e.elim

/-- A programme next to nothing is the programme. -/
def sumEmptyCorrespondence {ι : Type v} (P : ι → Clause Symbol) (A : Symbol → Prop)
    (c : Completion) : Correspondence (Sum.elim P (Empty.elim : Empty → Clause Symbol)) P A c :=
  Correspondence.reindex (Sum.elim id Empty.elim) Sum.inl
    (fun | .inl _ => rfl | .inr e => e.elim)
    (fun _ => rfl)
    (fun | .inl _ => rfl | .inr e => e.elim)
    A c

/-- A staged programme that keeps nothing is the programme of the resolvents of the first stage. -/
def emptyStagedCorrespondence {ι : Type v} {K : Type w} (P : ι → Clause Symbol)
    (rp : K → Interaction ι) (A : Symbol → Prop) (c : Completion) :
    Correspondence (Staging.staged (Empty.elim : Empty → Clause Symbol) P rp)
      (fun k => (rp k).resolvent P) A c :=
  Correspondence.reindex (Sum.elim Empty.elim id) Sum.inr
    (fun | .inl e => e.elim | .inr _ => rfl)
    (fun _ => rfl)
    (fun | .inl e => e.elim | .inr _ => rfl)
    A c

/-- **A correspondence of first stages gives one of staged programmes**: the classes of the first
stages correspond, with variant resolvents. -/
noncomputable def stagedCorrespondence {ι : Type v} {ι₀ : Type v'} {ι' : Type v''}
    {P : ι → Clause Symbol} {Q : ι₀ → Clause Symbol} {A : Symbol → Prop} {c : Completion}
    (C : Correspondence P Q A c) (P' : ι' → Clause Symbol) (A' : Symbol → Prop)
    (c' : Completion) :
    Correspondence (Staging.staged P' P (rep P A c)) (Staging.staged P' Q (rep Q A c)) A' c' :=
  Correspondence.reindexVariant (Sum.map id C.execution) (Sum.map id C.executionInv)
    (fun i => by cases i <;> simp [Correspondence.executionInv_execution])
    (fun i => by cases i <;> simp [Correspondence.execution_executionInv])
    (fun i => by
      cases i with
      | inl x => exact Clause.Variant.refl _
      | inr κ => exact (C.resolvent_execution κ).symm)
    A' c'

/-! ## Failures of equalities -/

section Failures

variable {ι : Type v} {ι' : Type v'} {X : ι → Star Symbol} {Y : ι' → Star Symbol}
  {U : Colour Symbol → Prop} {κ₁ : Type w} {κ₂ : Type w'} {Q₁ : κ₁ → Clause Symbol}
  {Q₂ : κ₂ → Clause Symbol} {S : Symbol → Prop}

/-- Two executions on a selection closed under `op` differ in both readings when their translated
programmes correspond to programmes whose executions differ on sets. -/
theorem not_same_of_correspondences (hU : OpClosed U) (hS : underlyingSymbols U = S)
    (C₁ : Correspondence (programme X) Q₁ S .maximal)
    (C₂ : Correspondence (programme Y) Q₂ S .maximal)
    (h : ¬ Execution.SameResolvents Q₁ S .maximal Q₂ S .maximal) (r : Reading) :
    ¬ Same r (ex X U) (ex Y U) := by
  subst hS
  refine Same.not_of_not_entries (fun h' => h ?_) r
  exact ((Reading.Holds.of_correspondence .entries C₁).symm.trans
    ((same_ex_ex_iff hU hU .entries).mp h')).trans (Reading.Holds.of_correspondence .entries C₂)

/-- Two executions on a selection closed under `op` differ on counts when their translated
programmes correspond to programmes whose executions differ on counts. -/
theorem not_same_counts_of_correspondences (hU : OpClosed U) (hS : underlyingSymbols U = S)
    (C₁ : Correspondence (programme X) Q₁ S .maximal)
    (C₂ : Correspondence (programme Y) Q₂ S .maximal)
    (h : ¬ Execution.SameCounts Q₁ S .maximal Q₂ S .maximal) :
    ¬ Same .counts (ex X U) (ex Y U) := by
  subst hS
  intro h'
  exact h (((Reading.Holds.of_correspondence .counts C₁).symm.trans
    ((same_ex_ex_iff hU hU .counts).mp h')).trans (Reading.Holds.of_correspondence .counts C₂))

/-- **An execution with a class differs from one without**, in both readings: the translated
programme of `X` has an accepted interaction on the underlying symbols of `U`, and that of `Y` has
none on those of `V`. -/
theorem not_same_of_accepted {V : Colour Symbol → Prop} (hU : OpClosed U) (hV : OpClosed V)
    {δ : Interaction ι} (hδ : δ.Accepted (programme X) (underlyingSymbols U) .maximal)
    (hY : ∀ δ' : Interaction ι', ¬ δ'.Accepted (programme Y) (underlyingSymbols V) .maximal)
    (r : Reading) : ¬ Same r (ex X U) (ex Y V) := by
  refine Same.not_of_not_entries (fun h => ?_) r
  obtain ⟨κ', -⟩ := (same_entries_iff.mp h).1
    (Execution.ofExecution hU (_root_.TranscendentalSyntax.Execution.mk _ _ _ δ hδ))
  exact hY _ (_root_.TranscendentalSyntax.Execution.rep_accepted _ _ _
    (Execution.toExecution hV κ'))

end Failures

/-! ## Tests -/

section Tests

variable {ι₁ : Type v} {ι₂ : Type v'} {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol}
  {A : Colour Symbol → Prop} {κ : Type w} {Q : κ → Clause Symbol} {S : Symbol → Prop}

/-- ⊥fin on counts reads the library's count of any programme that corresponds to the union. -/
theorem orthogonal_fin_counts_iff_of (hA : OpClosed A) (hS : underlyingSymbols A = S)
    (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal) :
    Orthogonal .counts .fin A Φ₁ Φ₂ ↔ Execution.FiniteClasses Q S .maximal := by
  subst hS
  rw [orthogonal_fin_counts_iff hA]
  show Execution.FiniteClasses (Sum.elim (programme Φ₁) (programme Φ₂)) _ _ ↔ _
  rw [← programme_union]
  exact C.finiteClasses_iff

/-- ⊥fin on sets reads the library's resolvents of any programme that corresponds to the union. -/
theorem orthogonal_fin_entries_iff_of (hA : OpClosed A) (hS : underlyingSymbols A = S)
    (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal) :
    Orthogonal .entries .fin A Φ₁ Φ₂ ↔ Execution.FiniteResolvents Q S .maximal := by
  subst hS
  rw [orthogonal_fin_entries_iff hA]
  show Execution.FiniteResolvents (Sum.elim (programme Φ₁) (programme Φ₂)) _ _ ↔ _
  rw [← programme_union]
  exact C.finiteResolvents_iff

/-- ⊥1 on counts reads the library's count of any programme that corresponds to the union. -/
theorem orthogonal_one_counts_iff_of (hA : OpClosed A) (hS : underlyingSymbols A = S)
    (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal) :
    Orthogonal .counts .one A Φ₁ Φ₂ ↔ Execution.OneClass Q S .maximal := by
  subst hS
  rw [orthogonal_one_counts_iff hA]
  show Execution.OneClass (Sum.elim (programme Φ₁) (programme Φ₂)) _ _ ↔ _
  rw [← programme_union]
  exact C.oneClass_iff

/-- ⊥1 on sets reads the library's resolvents of any programme that corresponds to the union. -/
theorem orthogonal_one_entries_iff_of (hA : OpClosed A) (hS : underlyingSymbols A = S)
    (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal) :
    Orthogonal .entries .one A Φ₁ Φ₂ ↔ Execution.OneResolvent Q S .maximal := by
  subst hS
  rw [orthogonal_one_entries_iff hA]
  show Execution.OneResolvent (Sum.elim (programme Φ₁) (programme Φ₂)) _ _ ↔ _
  rw [← programme_union]
  exact C.oneResolvent_iff

/-- ⊥R implies ⊥1, in each reading. -/
theorem Orthogonal.one_of_roots {r : Reading} (h : Orthogonal r .roots A Φ₁ Φ₂) :
    Orthogonal r .one A Φ₁ Φ₂ := by
  obtain ⟨_, -, h⟩ := h
  exact h.single

/-- ⊥R with the roots as printed implies ⊥1, in each reading. -/
theorem Orthogonal.one_of_printedRoots {r : Reading} (h : Orthogonal r .printedRoots A Φ₁ Φ₂) :
    Orthogonal r .one A Φ₁ Φ₂ := by
  obtain ⟨_, -, h⟩ := h
  exact h.single

/-- **⊥R on sets holds** when the union has a class, and every class of a programme that corresponds
to the union has, up to variants, the resolvent `ρ`, a variant of the roots of the union over a list
that names its clauses with terms. -/
theorem orthogonal_roots_entries_of (hA : OpClosed A) (hS : underlyingSymbols A = S)
    (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal) {ρ : Clause Symbol}
    (hρ : Execution.ResolventsAre Q S .maximal [ρ]) (L : List (ι₁ ⊕ ι₂))
    (hL : ListsTerms (Sum.elim (programme Φ₁) (programme Φ₂)) L)
    (hroots : Clause.Variant ρ (_root_.TranscendentalSyntax.roots
      (Sum.elim (programme Φ₁) (programme Φ₂)) L)) :
    Orthogonal .entries .roots A Φ₁ Φ₂ := by
  subst hS
  rw [orthogonal_roots_entries_iff hA]
  have h := C.resolventsAre hρ
  rw [programme_union] at h
  refine ⟨L, hL, ?_, fun δ hδ => ?_⟩
  · obtain ⟨δ, hδ, -⟩ := h.2 ρ (List.mem_singleton_self ρ)
    exact ⟨δ, hδ⟩
  · obtain ⟨ρ', hρ', hv⟩ := h.1 δ hδ
    rw [List.mem_singleton] at hρ'
    subst hρ'
    exact hv.trans hroots

/-- **⊥R on counts holds** when a programme that corresponds to the union has one class, whose
resolvent is, up to variants, `ρ`, a variant of the roots of the union over a list that names its
clauses with terms. -/
theorem orthogonal_roots_counts_of (hA : OpClosed A) (hS : underlyingSymbols A = S)
    (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal)
    (hone : Execution.OneClass Q S .maximal) {ρ : Clause Symbol}
    (hρ : Execution.ResolventsAre Q S .maximal [ρ]) (L : List (ι₁ ⊕ ι₂))
    (hL : ListsTerms (Sum.elim (programme Φ₁) (programme Φ₂)) L)
    (hroots : Clause.Variant ρ (_root_.TranscendentalSyntax.roots
      (Sum.elim (programme Φ₁) (programme Φ₂)) L)) :
    Orthogonal .counts .roots A Φ₁ Φ₂ := by
  subst hS
  rw [orthogonal_roots_counts_iff hA]
  have h := C.resolventsAre hρ
  have hone' := C.symm.oneClass_iff.mp hone
  rw [programme_union] at h hone'
  obtain ⟨δ, hδ, hall⟩ := hone'
  refine ⟨L, hL, δ, hδ, hall, ?_⟩
  obtain ⟨ρ', hρ', hv⟩ := h.1 δ hδ
  rw [List.mem_singleton] at hρ'
  subst hρ'
  exact hv.trans hroots

/-- **⊥1 holds in both readings** when a programme that corresponds to the union has one class. -/
theorem orthogonal_one_of_oneClass (r : Reading) (hA : OpClosed A)
    (hS : underlyingSymbols A = S) (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal)
    (h : Execution.OneClass Q S .maximal) : Orthogonal r .one A Φ₁ Φ₂ := by
  cases r with
  | entries => exact (orthogonal_one_entries_iff_of hA hS C).mpr h.oneResolvent
  | counts => exact (orthogonal_one_counts_iff_of hA hS C).mpr h

/-- **⊥1 fails in both readings** when a programme that corresponds to the union has neither one
class nor one resolvent. -/
theorem not_orthogonal_one_of (r : Reading) (hA : OpClosed A) (hS : underlyingSymbols A = S)
    (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal)
    (hc : ¬ Execution.OneClass Q S .maximal) (hr : ¬ Execution.OneResolvent Q S .maximal) :
    ¬ Orthogonal r .one A Φ₁ Φ₂ := by
  cases r with
  | entries => exact fun h => hr ((orthogonal_one_entries_iff_of hA hS C).mp h)
  | counts => exact fun h => hc ((orthogonal_one_counts_iff_of hA hS C).mp h)

/-- Two listed classes whose resolvents have different lengths refute exactly one resolvent. -/
theorem not_oneResolvent_of_lengths {K : Type w'}
    (L : _root_.TranscendentalSyntax.Execution.Listing Q S .maximal K) {k k' : K}
    (h : ((L.classes k).resolvent Q).length ≠ ((L.classes k').resolvent Q).length) :
    ¬ Execution.OneResolvent Q S .maximal := by
  rintro ⟨δ, -, hall⟩
  exact h (((hall _ (L.accepted k)).length_eq).trans ((hall _ (L.accepted k')).length_eq).symm)

/-- **⊥1 holds in both readings** when a programme that corresponds to the union has a listing with
one class. -/
theorem orthogonal_one_of_listing (r : Reading) (hA : OpClosed A) (hS : underlyingSymbols A = S)
    (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal) {K : Type w'}
    (L : _root_.TranscendentalSyntax.Execution.Listing Q S .maximal K) (k₀ : K)
    (hk : ∀ k, k = k₀) : Orthogonal r .one A Φ₁ Φ₂ := by
  cases r with
  | entries => exact (orthogonal_one_entries_iff_of hA hS C).mpr (L.oneClass k₀ hk).oneResolvent
  | counts => exact (orthogonal_one_counts_iff_of hA hS C).mpr (L.oneClass k₀ hk)

/-- **⊥1 fails in both readings** when a programme that corresponds to the union has a listing with
two classes whose resolvents have different lengths. -/
theorem not_orthogonal_one_of_listing (r : Reading) (hA : OpClosed A)
    (hS : underlyingSymbols A = S) (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal)
    {K : Type w'} (L : _root_.TranscendentalSyntax.Execution.Listing Q S .maximal K) {k k' : K}
    (h : ((L.classes k).resolvent Q).length ≠ ((L.classes k').resolvent Q).length) :
    ¬ Orthogonal r .one A Φ₁ Φ₂ := by
  cases r with
  | entries =>
      rw [orthogonal_one_entries_iff_of hA hS C]
      exact not_oneResolvent_of_lengths L h
  | counts =>
      rw [orthogonal_one_counts_iff_of hA hS C]
      refine L.not_oneClass (k := k) (k' := k') fun e => h ?_
      rw [e]

omit [DecidableEq Symbol] in
/-- The roots are terms only. -/
theorem rootsFrom_noLiteral {ι : Type v} (P : ι → Clause Symbol) :
    ∀ (n : Nat) (L : List ι), (_root_.TranscendentalSyntax.rootsFrom P n L).NoLiteral
  | _, [] => fun _ h => absurd h List.not_mem_nil
  | n, i :: L => fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hterm := (List.mem_filter.1 hy).2
      cases y with
      | term t => rfl
      | literal a => cases hterm
    · exact rootsFrom_noLiteral P (n + 1) L x hx

/-- **⊥R fails in both readings** when a programme that corresponds to the union has an accepted
interaction whose resolvent has a literal: the roots are terms only (`rootsFrom_noLiteral`), and a
variant of a clause without literals has none. -/
theorem not_orthogonal_roots_of_literal (r : Reading) (hA : OpClosed A)
    (hS : underlyingSymbols A = S) (C : Correspondence (programme (union Φ₁ Φ₂)) Q S .maximal)
    {δ : Interaction κ} (hδ : δ.Accepted Q S .maximal) (hlit : ¬ (δ.resolvent Q).NoLiteral) :
    ¬ Orthogonal r .roots A Φ₁ Φ₂ := by
  intro h
  have he : Orthogonal .entries .roots A Φ₁ Φ₂ := by
    cases r with
    | entries => exact h
    | counts =>
      obtain ⟨L, hL, hs⟩ := h
      exact ⟨L, hL, hs.entries⟩
  subst hS
  rw [orthogonal_roots_entries_iff hA] at he
  obtain ⟨L, -, -, hall⟩ := he
  rw [← programme_union] at hall
  exact hlit (((C.resolvent_invFun δ hδ).symm.trans (hall _ (C.accepted_invFun δ hδ))).noLiteral
    (rootsFrom_noLiteral _ 0 L))

end Tests

end ES2022

end TranscendentalSyntax
