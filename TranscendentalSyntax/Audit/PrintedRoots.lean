import TranscendentalSyntax.Examples.Tools.Classes
import TranscendentalSyntax.Interactions.Slots
import TranscendentalSyntax.Sources.Tests.Roots

/-!
# ⊥R with the roots as printed

ES2022's ⊥R (`Sources/Tests/Roots.lean`) compares the resolvent of the one class of a union with its
roots, the terms of its clauses. There the clauses are renamed apart: the terms of the `n`-th listed
clause are renamed by `slot n` (`roots`). The old library read the roots *as printed*: the terms of
the listed clauses, joined in order, with their variables as written. This module states ⊥R in that
reading, kept for comparison, and proves that the two readings agree when the terms are ground.

* **The roots as printed** (`printedRoots P L`): the terms of the clauses at the indices of `L`, in
  order, not renamed. A term of a listed clause is in them (`mem_printedRoots`); in the roots, it
  is renamed by `slot n` for the clause at position `n` of the list (`mem_roots`).
* **The shapes of ⊥R's conditions, for any clause `η`.** Exactly one class, whose resolvent is a
  variant of `η` (`Execution.OneClassWith`); some accepted interaction, and the resolvent of each a
  variant of `η` (`Execution.OneResolventWith`). ⊥R's conditions are these shapes at the roots
  (`Execution.rootsClass_iff_oneClassWith`, `Execution.rootsResolvent_iff_oneResolventWith`). One
  class and the resolvent of an accepted interaction give the first shape
  (`Execution.oneClassWith_of_oneClass`); counts imply sets
  (`Execution.OneClassWith.oneResolventWith`); both shapes depend on `η` only up to variants
  (`Execution.OneClassWith.of_variant`, `Execution.OneResolventWith.of_variant`).
* **⊥R with the roots as printed**, on counts (`Orthogonal.PrintedRoots`) and on sets
  (`Orthogonal.PrintedRootsSets`): `Orthogonal.Roots` and `Orthogonal.RootsSets`, over the same
  lists (`ListsTerms`), with the printed roots in place of the roots. Counts imply sets
  (`Orthogonal.PrintedRoots.sets`), and each implies ⊥1 in its reading
  (`Orthogonal.PrintedRoots.oneClass`, `Orthogonal.PrintedRootsSets.oneResolvent`).
* **Ground agreement.** When every term of every clause of a programme is ground (`GroundTerms`),
  its roots as printed are its roots renamed apart, over every list (`printedRoots_eq_roots`). So
  for two programmes with ground terms the two readings of ⊥R are equivalent, on counts and on sets,
  for every selection of symbols and every completion (`Orthogonal.printedRoots_iff_roots`,
  `Orthogonal.printedRootsSets_iff_rootsSets`).
* **Which programmes have ground terms.** Those whose clauses no substitution changes
  (`groundTerms_of_subst_eq`), those without terms (`groundTerms_of_terms_eq_nil`), unions of two
  (`GroundTerms.sum_elim`), and the resolvents of a programme with ground terms
  (`groundTerms_resolventWith`, `Interaction.groundTerms_resolvent`): each term of a resolvent is a
  term of a clause, renamed and substituted. So the programme of the resolvents of the classes of an
  execution, which staging puts in place of the first stage, has ground terms when the executed
  programme has (`Execution.groundTerms_resolvent`).

* **The roots of clause by clause variants.** When each clause of `P` is an instance of the clause
  of `P′` at the same index, the roots of `P` over any list are an instance of those of `P′`
  (`instanceOf_roots`): the substitution of the clause at position `n`, renamed by `slot n`, acts
  on its terms in the roots, and the slots of different positions do not meet
  (`rootsFrom_subst_perm`). So the roots of clause by clause variants are variants
  (`variant_roots`).
* **⊥R renamed apart does not depend on the presentation.** It is a condition on the union, and it
  transfers along every bijection of the indices of the union that carries each clause to a
  variant, on counts and on sets (`Orthogonal.Roots.reindex`, `Orthogonal.RootsSets.reindex`;
  both ways, `Orthogonal.roots_of_reindex`, `Orthogonal.rootsSets_of_reindex`). The list is
  carried along (`ListsTerms.map`), the roots over it stay variants (`roots_map`, `variant_roots`),
  and the classes are carried by a correspondence of executions
  (`Execution.Correspondence.reindexVariant`, `Execution.Correspondence.rootsClass`,
  `Execution.Correspondence.rootsResolvent`). So ⊥R is symmetric (`Orthogonal.roots_comm`,
  `Orthogonal.rootsSets_comm`) and unchanged when each clause is replaced by a variant
  (`Orthogonal.roots_of_variant`, `Orthogonal.rootsSets_of_variant`), as ⊥fin and ⊥1 are
  (`Sources/Tests/Orthogonality.lean`).

When terms have variables the readings can differ: `Audit/RootsPresentation.lean` gives two
presentations of one programme, clause by clause variants of each other, whose printed roots are
not variants and that ⊥R as printed tells apart, while ⊥R renamed apart, which does not depend on
the presentation, fails for both.

Sources. ES2022, Definition 5.1: "`Roots(Φ)` is the star of uncoloured rays in `Φ`". ES2022 takes
each star up to renaming of its variables (Section 2.1) and does not say how the variables of
different stars are kept apart in `Roots`. The reading as printed is that of the old library's
`TranscendentalSyntax/RootsOrthogonality.lean` (`OrthogonalRoots`, `OrthogonalRootsClasses`), at the
archive tag `pre-reconstruction`. The review of the reconstruction asked to keep the renamed-apart
reading and to prove that the two agree when the roots are ground.
-/

namespace TranscendentalSyntax

universe u u' v

variable {ι : Type u} {Symbol : Type v}

/-! ## The roots as printed -/

/-- The roots as printed: the terms of the clauses at the indices of a list, in order, not
renamed. -/
def printedRoots (P : ι → Clause Symbol) : List ι → Clause Symbol
  | [] => []
  | i :: L => (P i).terms ++ printedRoots P L

@[simp] theorem printedRoots_nil (P : ι → Clause Symbol) : printedRoots P [] = [] := rfl

@[simp] theorem printedRoots_cons (P : ι → Clause Symbol) (i : ι) (L : List ι) :
    printedRoots P (i :: L) = (P i).terms ++ printedRoots P L := rfl

/-- The printed roots are the terms of the listed clauses. -/
theorem mem_printedRoots {P : ι → Clause Symbol} {L : List ι} {x : Item Symbol} :
    x ∈ printedRoots P L ↔ ∃ i ∈ L, x ∈ (P i).terms := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [printedRoots_cons, List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨j, List.mem_cons_self, h⟩
      · exact ⟨i, List.mem_cons_of_mem _ hi, h⟩
    · rintro ⟨i, hi, h⟩
      rcases List.mem_cons.1 hi with rfl | hi
      · exact Or.inl h
      · exact Or.inr ⟨i, hi, h⟩

theorem mem_rootsFrom {P : ι → Clause Symbol} {i : ι} {x : Item Symbol} (hx : x ∈ (P i).terms) :
    ∀ (m : Nat) (L : List ι) (n : Nat), L[n]? = some i →
      x.rename (slot (m + n)) ∈ rootsFrom P m L
  | _, [], _, h => by simp at h
  | m, j :: L, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [rootsFrom, Nat.add_zero]
    exact List.mem_append_left _ (List.mem_map_of_mem hx)
  | m, j :: L, n + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [rootsFrom, show m + (n + 1) = m + 1 + n by omega]
    exact List.mem_append_right _ (mem_rootsFrom hx (m + 1) L n h)

/-- A term of the clause at position `n` of the list is in the roots, renamed by `slot n`. -/
theorem mem_roots {P : ι → Clause Symbol} {L : List ι} {n : Nat} {i : ι} (hn : L[n]? = some i)
    {x : Item Symbol} (hx : x ∈ (P i).terms) : x.rename (slot n) ∈ roots P L := by
  have h := mem_rootsFrom hx 0 L n hn
  rwa [Nat.zero_add] at h

/-! ## Ground terms -/

namespace Item

/-- A substitution keeps a term a term and a literal a literal. -/
theorem isTerm_subst (x : Item Symbol) (ρ : Nat → Term Symbol) : (x.subst ρ).isTerm = x.isTerm := by
  cases x <;> rfl

end Item

namespace Clause

/-- A clause that no substitution changes is ground. -/
theorem ground_of_subst_eq {c : Clause Symbol} (h : ∀ ρ : Nat → Term Symbol, c.subst ρ = c) :
    c.Ground := by
  intro x hx ρ
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
  have h' := congrArg (·[k]?) (h ρ)
  simp only [Clause.subst, List.getElem?_map, hk, Option.map_some, Option.some.injEq] at h'
  exact h'

/-- The terms of a ground clause are ground. -/
theorem Ground.terms {c : Clause Symbol} (h : c.Ground) : c.terms.Ground :=
  fun x hx => h x (List.mem_filter.1 hx).1

/-- Renaming leaves a ground clause unchanged. -/
theorem Ground.map_rename {η : Clause Symbol} (hη : η.Ground) (f : Nat → Nat) :
    η.map (Item.rename f) = η := by
  conv => rhs; rw [← List.map_id η]
  exact List.map_congr_left fun x hx => hη x hx _

end Clause

/-- Every term of every clause of the programme is ground: no substitution changes it. -/
def GroundTerms (P : ι → Clause Symbol) : Prop :=
  ∀ i, (P i).terms.Ground

/-- A programme whose clauses no substitution changes has ground terms. -/
theorem groundTerms_of_subst_eq {P : ι → Clause Symbol}
    (h : ∀ i (ρ : Nat → Term Symbol), (P i).subst ρ = P i) : GroundTerms P :=
  fun i => (Clause.ground_of_subst_eq (h i)).terms

/-- A programme without terms has ground terms. -/
theorem groundTerms_of_terms_eq_nil {P : ι → Clause Symbol} (h : ∀ i, (P i).terms = []) :
    GroundTerms P := fun i x hx => by
  rw [h i] at hx
  cases hx

/-- The union of two programmes with ground terms has ground terms. -/
theorem GroundTerms.sum_elim {ι' : Type u'} {P₁ : ι → Clause Symbol} {P₂ : ι' → Clause Symbol}
    (h₁ : GroundTerms P₁) (h₂ : GroundTerms P₂) : GroundTerms (Sum.elim P₁ P₂)
  | .inl i => h₁ i
  | .inr i => h₂ i

/-- **Resolvents keep ground terms.** Each term of a resolvent is a term of a clause, renamed and
substituted, which leaves a ground term unchanged. -/
theorem groundTerms_resolventWith {P : ι → Clause Symbol} (hP : GroundTerms P)
    (δ : Interaction ι) (μ : Nat → Term Symbol) : (δ.resolventWith P μ).terms.Ground := by
  intro x hx ρ
  obtain ⟨hmem, hterm⟩ := List.mem_filter.1 hx
  obtain ⟨o, -, y, hy, rfl⟩ := Interaction.mem_resolventWith.1 hmem
  obtain ⟨i, -, hk⟩ := Interaction.item_eq_some.1 hy
  have hyt : y ∈ (P i).terms := by
    refine List.mem_filter.2 ⟨List.mem_of_getElem? hk, ?_⟩
    rw [Item.rename, Item.isTerm_subst, Item.isTerm_subst] at hterm
    exact hterm
  have hg := hP i y hyt
  rw [Item.rename, hg, hg, hg]

theorem Interaction.groundTerms_resolvent [DecidableEq Symbol] {P : ι → Clause Symbol}
    (hP : GroundTerms P) (δ : Interaction ι) : (δ.resolvent P).terms.Ground :=
  groundTerms_resolventWith hP δ _

/-- **Staging keeps ground terms.** The resolvents of the classes of an execution of a programme
with ground terms form a programme with ground terms. -/
theorem Execution.groundTerms_resolvent [DecidableEq Symbol] {P : ι → Clause Symbol}
    (hP : GroundTerms P) (A : Symbol → Prop) (c : Completion) :
    GroundTerms (Execution.resolvent P A c) :=
  fun κ => Interaction.groundTerms_resolvent hP (Execution.rep P A c κ)

/-! ## Ground agreement -/

theorem rootsFrom_eq_printedRoots {P : ι → Clause Symbol} (hP : GroundTerms P) :
    ∀ (n : Nat) (L : List ι), rootsFrom P n L = printedRoots P L
  | _, [] => rfl
  | n, i :: L => by
    rw [rootsFrom, printedRoots_cons, (hP i).map_rename, rootsFrom_eq_printedRoots hP (n + 1) L]

/-- **Ground agreement.** When every term of every clause is ground, the roots as printed are the
roots renamed apart. -/
theorem printedRoots_eq_roots {P : ι → Clause Symbol} (hP : GroundTerms P) (L : List ι) :
    printedRoots P L = roots P L :=
  (rootsFrom_eq_printedRoots hP 0 L).symm

/-! ## The roots of clause by clause variants -/

/-- The terms of an instance of a clause are the instances of its terms. -/
theorem Clause.terms_subst (ρ : Nat → Term Symbol) (c : Clause Symbol) :
    (c.subst ρ).terms = c.terms.map (Item.subst ρ) := by
  simp [Clause.terms, Clause.subst, List.filter_map, Function.comp_def, Item.isTerm_subst]

/-- Renaming by `slot n` and then substituting `θ` is substituting `ρ` and then renaming by
`slot n`, when `θ` sends `slot n y` to `ρ y` renamed by `slot n`. -/
theorem Item.rename_slot_subst {x : Item Symbol} {θ ρ : Nat → Term Symbol} {n : Nat}
    (h : ∀ y, θ (slot n y) = (ρ y).rename (slot n)) :
    (x.rename (slot n)).subst θ = (x.subst ρ).rename (slot n) := by
  rw [Item.rename, Item.rename, Item.subst_comp, Item.subst_comp]
  exact congrArg (fun σ => Item.subst σ x) (funext h)

/-- The roots from position `n`, with the substitution of the clause at each position renamed by
its slot, are a permutation of the roots of the instances. -/
theorem rootsFrom_subst_perm {P P' : ι → Clause Symbol} {ρ : ι → Nat → Term Symbol}
    (hρ : ∀ i, ((P i).subst (ρ i)).Perm (P' i)) {θ : Nat → Term Symbol} :
    ∀ (n : Nat) (L : List ι), (∀ k i, L[k]? = some i → ∀ y,
        θ (slot (n + k) y) = (ρ i y).rename (slot (n + k))) →
      ((rootsFrom P n L).subst θ).Perm (rootsFrom P' n L)
  | _, [], _ => List.Perm.refl _
  | n, i :: L, h => by
    rw [rootsFrom, rootsFrom, Clause.subst, List.map_append]
    refine List.Perm.append ?_ (rootsFrom_subst_perm hρ (n + 1) L fun k j hk y => ?_)
    · have h₀ : ∀ y, θ (slot n y) = (ρ i y).rename (slot n) := fun y => h 0 i rfl y
      rw [List.map_map]
      have e : (P i).terms.map (Item.subst θ ∘ Item.rename (slot n)) =
          ((P i).subst (ρ i)).terms.map (Item.rename (slot n)) := by
        rw [Clause.terms_subst, List.map_map]
        exact List.map_congr_left fun x _ => Item.rename_slot_subst h₀
      rw [e]
      exact ((hρ i).filter Item.isTerm).map _
    · have e := h (k + 1) j hk y
      rwa [show n + (k + 1) = n + 1 + k by omega] at e

/-- **Clause by clause instances have instance roots.** If each clause of `P` is an instance of the
clause of `P′` at the same index, then over any list the roots of `P` are an instance of the roots
of `P′`: the substitution of the clause at position `n` of the list, renamed by `slot n`, acts on
the terms of that clause in the roots. -/
theorem instanceOf_roots {P P' : ι → Clause Symbol} (h : ∀ i, Clause.InstanceOf (P i) (P' i))
    (L : List ι) : Clause.InstanceOf (roots P L) (roots P' L) := by
  let ρ : ι → Nat → Term Symbol := fun i => Classical.choose (h i)
  have hρ : ∀ i, ((P i).subst (ρ i)).Perm (P' i) := fun i => Classical.choose_spec (h i)
  refine ⟨fun v => match unslot v with
    | some (n, y) => match L[n]? with
      | some i => (ρ i y).rename (slot n)
      | none => .var v
    | none => .var v, rootsFrom_subst_perm hρ 0 L fun k i hk y => ?_⟩
  simp [unslot_slot, hk]

/-- **Clause by clause variants have variant roots.** If each clause of `P` is a variant of the
clause of `P′` at the same index, then over any list the roots of `P` and of `P′` are variants. -/
theorem variant_roots {P P' : ι → Clause Symbol} (h : ∀ i, Clause.Variant (P i) (P' i))
    (L : List ι) : Clause.Variant (roots P L) (roots P' L) :=
  ⟨instanceOf_roots (fun i => (h i).1) L, instanceOf_roots (fun i => (h i).2) L⟩

/-! ## The shapes of ⊥R's conditions, for any clause -/

namespace Execution

variable [DecidableEq Symbol] (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion)

/-- Exactly one class, whose resolvent is a variant of `η`: the shape of ⊥R's condition on counts,
for any clause. -/
def OneClassWith (η : Clause Symbol) : Prop :=
  ∃ δ : Interaction ι, δ.Accepted P A c ∧
    (∀ δ' : Interaction ι, δ'.Accepted P A c → δ.Isomorphic δ') ∧
    Clause.Variant (δ.resolvent P) η

/-- Some accepted interaction, and the resolvent of each is a variant of `η`: the shape of ⊥R's
condition on sets, for any clause. -/
def OneResolventWith (η : Clause Symbol) : Prop :=
  (∃ δ : Interaction ι, δ.Accepted P A c) ∧
    ∀ δ : Interaction ι, δ.Accepted P A c → Clause.Variant (δ.resolvent P) η

variable {P A c}

/-- ⊥R's condition on counts is the shape at the roots. -/
theorem rootsClass_iff_oneClassWith {L : List ι} :
    RootsClass P A c L ↔ OneClassWith P A c (roots P L) :=
  Iff.rfl

/-- ⊥R's condition on sets is the shape at the roots. -/
theorem rootsResolvent_iff_oneResolventWith {L : List ι} :
    RootsResolvent P A c L ↔ OneResolventWith P A c (roots P L) :=
  Iff.rfl

theorem OneClassWith.oneClass {η : Clause Symbol} (h : OneClassWith P A c η) : OneClass P A c := by
  obtain ⟨δ, hδ, hall, -⟩ := h
  exact ⟨δ, hδ, hall⟩

/-- Counts imply sets. -/
theorem OneClassWith.oneResolventWith {η : Clause Symbol} (h : OneClassWith P A c η) :
    OneResolventWith P A c η := by
  obtain ⟨δ, hδ, hall, hv⟩ := h
  refine ⟨⟨δ, hδ⟩, fun δ' hδ' => ?_⟩
  obtain ⟨e⟩ := hall δ' hδ'
  exact (e.resolvent_variant P).symm.trans hv

theorem OneResolventWith.oneResolvent {η : Clause Symbol} (h : OneResolventWith P A c η) :
    OneResolvent P A c := by
  obtain ⟨⟨δ, hδ⟩, hall⟩ := h
  exact ⟨δ, hδ, fun δ' hδ' => (hall δ' hδ').trans (hall δ hδ).symm⟩

/-- On counts, the shape is one class together with the shape on sets. -/
theorem oneClassWith_iff {η : Clause Symbol} :
    OneClassWith P A c η ↔ OneClass P A c ∧ OneResolventWith P A c η := by
  constructor
  · intro h
    exact ⟨h.oneClass, h.oneResolventWith⟩
  · rintro ⟨⟨δ, hδ, hall⟩, -, hres⟩
    exact ⟨δ, hδ, hall, hres δ hδ⟩

/-- One class, and an accepted interaction whose resolvent is a variant of `η`. -/
theorem oneClassWith_of_oneClass (h : OneClass P A c) {δ : Interaction ι} (hδ : δ.Accepted P A c)
    {η : Clause Symbol} (hv : Clause.Variant (δ.resolvent P) η) : OneClassWith P A c η := by
  obtain ⟨δ₀, hδ₀, hall⟩ := h
  obtain ⟨e⟩ := hall δ hδ
  exact ⟨δ₀, hδ₀, hall, (e.resolvent_variant P).trans hv⟩

theorem OneClassWith.of_variant {η η' : Clause Symbol} (h : OneClassWith P A c η)
    (hv : Clause.Variant η η') : OneClassWith P A c η' := by
  obtain ⟨δ, hδ, hall, hη⟩ := h
  exact ⟨δ, hδ, hall, hη.trans hv⟩

theorem OneResolventWith.of_variant {η η' : Clause Symbol} (h : OneResolventWith P A c η)
    (hv : Clause.Variant η η') : OneResolventWith P A c η' :=
  ⟨h.1, fun δ hδ => (h.2 δ hδ).trans hv⟩

end Execution

/-! ## ⊥R with the roots as printed -/

namespace Orthogonal

variable {ι₁ : Type u} {ι₂ : Type u'} [DecidableEq Symbol]

/-- ⊥R on counts with the roots as printed: over a list that names, once each, the clauses of the
union with a term, the union has exactly one class, and its resolvent is a variant of the printed
roots. -/
def PrintedRoots (P₁ : ι₁ → Clause Symbol) (P₂ : ι₂ → Clause Symbol) (A : Symbol → Prop)
    (c : Completion) : Prop :=
  ∃ L : List (ι₁ ⊕ ι₂), ListsTerms (Sum.elim P₁ P₂) L ∧
    Execution.OneClassWith (Sum.elim P₁ P₂) A c (printedRoots (Sum.elim P₁ P₂) L)

/-- ⊥R on sets with the roots as printed: over a list that names, once each, the clauses of the
union with a term, the union has an accepted interaction, and the resolvent of each is a variant of
the printed roots. -/
def PrintedRootsSets (P₁ : ι₁ → Clause Symbol) (P₂ : ι₂ → Clause Symbol) (A : Symbol → Prop)
    (c : Completion) : Prop :=
  ∃ L : List (ι₁ ⊕ ι₂), ListsTerms (Sum.elim P₁ P₂) L ∧
    Execution.OneResolventWith (Sum.elim P₁ P₂) A c (printedRoots (Sum.elim P₁ P₂) L)

variable {P₁ : ι₁ → Clause Symbol} {P₂ : ι₂ → Clause Symbol} {A : Symbol → Prop} {c : Completion}

theorem PrintedRoots.sets (h : PrintedRoots P₁ P₂ A c) : PrintedRootsSets P₁ P₂ A c := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL, h.oneResolventWith⟩

theorem PrintedRoots.oneClass (h : PrintedRoots P₁ P₂ A c) : OneClass P₁ P₂ A c := by
  obtain ⟨L, -, h⟩ := h
  exact h.oneClass

theorem PrintedRootsSets.oneResolvent (h : PrintedRootsSets P₁ P₂ A c) :
    OneResolvent P₁ P₂ A c := by
  obtain ⟨L, -, h⟩ := h
  exact h.oneResolvent

/-- **The readings agree on counts when the terms are ground.** -/
theorem printedRoots_iff_roots (h₁ : GroundTerms P₁) (h₂ : GroundTerms P₂) :
    PrintedRoots P₁ P₂ A c ↔ Roots P₁ P₂ A c := by
  refine exists_congr fun L => and_congr_right fun _ => ?_
  rw [printedRoots_eq_roots (h₁.sum_elim h₂)]
  exact Execution.rootsClass_iff_oneClassWith.symm

/-- **The readings agree on sets when the terms are ground.** -/
theorem printedRootsSets_iff_rootsSets (h₁ : GroundTerms P₁) (h₂ : GroundTerms P₂) :
    PrintedRootsSets P₁ P₂ A c ↔ RootsSets P₁ P₂ A c := by
  refine exists_congr fun L => and_congr_right fun _ => ?_
  rw [printedRoots_eq_roots (h₁.sum_elim h₂)]
  exact Execution.rootsResolvent_iff_oneResolventWith.symm

end Orthogonal

/-! ## ⊥R renamed apart does not depend on the presentation -/

universe w w'

/-- An instance of a clause with no term has no term. -/
theorem Clause.InstanceOf.terms_eq_nil {c c' : Clause Symbol} (h : Clause.InstanceOf c c')
    (hc : c.terms = []) : c'.terms = [] := by
  obtain ⟨ρ, hρ⟩ := h
  have hs : (c.subst ρ).filter Item.isTerm = [] := by
    show (c.subst ρ).terms = []
    rw [Clause.terms_subst, hc]
    rfl
  have hp := hρ.filter Item.isTerm
  rw [hs] at hp
  exact hp.symm.eq_nil

/-- The roots over a list of indices carried by `e` are the roots, over the list, of the clauses
at the carried indices. -/
theorem rootsFrom_map {ι' : Type u'} (Q : ι' → Clause Symbol) (e : ι → ι') :
    ∀ (n : Nat) (L : List ι), rootsFrom Q n (L.map e) = rootsFrom (fun i => Q (e i)) n L
  | _, [] => rfl
  | n, i :: L => by simp only [List.map_cons, rootsFrom, rootsFrom_map Q e (n + 1) L]

theorem roots_map {ι' : Type u'} (Q : ι' → Clause Symbol) (e : ι → ι') (L : List ι) :
    roots Q (L.map e) = roots (fun i => Q (e i)) L :=
  rootsFrom_map Q e 0 L

/-- A list that names, once each, the clauses of `P` with a term, carried by a bijection of indices
that carries each clause of `P` to a variant in `Q`, names those of `Q`. -/
theorem ListsTerms.map {ι' : Type u'} {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
    {e : ι → ι'} {e' : ι' → ι} (he : ∀ i, e' (e i) = i) (he' : ∀ k, e (e' k) = k)
    (hv : ∀ i, Clause.Variant (P i) (Q (e i))) {L : List ι} (h : ListsTerms P L) :
    ListsTerms Q (L.map e) := by
  have hinj : ∀ a b, e a = e b → a = b := fun a b hab => by rw [← he a, hab, he b]
  refine ⟨List.Pairwise.map e (fun a b hab hab' => hab (hinj a b hab')) h.nodup, ?_⟩
  intro k hk
  have hP : (P (e' k)).terms ≠ [] := fun hP => hk (by
    have h₀ := (hv (e' k)).1.terms_eq_nil hP
    rwa [he'] at h₀)
  exact List.mem_map.2 ⟨e' k, h.mem _ hP, he' k⟩

namespace Execution.Correspondence

variable [DecidableEq Symbol] {ι' : Type u'} {P : ι → Clause Symbol} {Q : ι' → Clause Symbol}
  {A : Symbol → Prop} {c : Completion}

/-- ⊥R's condition on counts transfers along a correspondence, from one list to another whose roots
are a variant. -/
theorem rootsClass (C : Correspondence P Q A c) {L : List ι} {L' : List ι'}
    (hv : Clause.Variant (roots P L) (roots Q L')) (h : RootsClass P A c L) :
    RootsClass Q A c L' := by
  obtain ⟨δ, hδ, hall, hη⟩ := h
  refine ⟨C.toFun δ, C.accepted_toFun δ hδ, fun δ' hδ' => ?_, ?_⟩
  · have hi := C.accepted_invFun δ' hδ'
    exact (C.isomorphic_toFun _ _ hδ hi (hall _ hi)).trans (C.toFun_invFun δ' hδ')
  · exact (C.resolvent_toFun δ hδ).trans (hη.trans hv)

/-- ⊥R's condition on sets transfers along a correspondence, from one list to another whose roots
are a variant. -/
theorem rootsResolvent (C : Correspondence P Q A c) {L : List ι} {L' : List ι'}
    (hv : Clause.Variant (roots P L) (roots Q L')) (h : RootsResolvent P A c L) :
    RootsResolvent Q A c L' := by
  obtain ⟨⟨δ, hδ⟩, hall⟩ := h
  refine ⟨⟨C.toFun δ, C.accepted_toFun δ hδ⟩, fun δ' hδ' => ?_⟩
  have hi := C.accepted_invFun δ' hδ'
  exact (C.resolvent_invFun δ' hδ').symm.trans ((hall _ hi).trans hv)

end Execution.Correspondence

namespace Orthogonal

variable {ι₁ : Type u} {ι₂ : Type u'} {κ₁ : Type w} {κ₂ : Type w'}
  {P₁ : ι₁ → Clause Symbol} {P₂ : ι₂ → Clause Symbol} {Q₁ : κ₁ → Clause Symbol}
  {Q₂ : κ₂ → Clause Symbol}

/-- The inverse of a reindexing that carries each clause to a variant does too. -/
theorem variant_symm_of_reindex {e : ι₁ ⊕ ι₂ → κ₁ ⊕ κ₂} {e' : κ₁ ⊕ κ₂ → ι₁ ⊕ ι₂}
    (he' : ∀ y, e (e' y) = y)
    (hv : ∀ x, Clause.Variant (Sum.elim P₁ P₂ x) (Sum.elim Q₁ Q₂ (e x))) (y : κ₁ ⊕ κ₂) :
    Clause.Variant (Sum.elim Q₁ Q₂ y) (Sum.elim P₁ P₂ (e' y)) := by
  have h := (hv (e' y)).symm
  rwa [he'] at h

variable [DecidableEq Symbol] {A : Symbol → Prop} {c : Completion}

/-- **⊥R on counts transfers along a reindexing of the union**: a bijection `e` of the indices of
the unions that carries each clause to a variant. A clause may change sides. -/
theorem Roots.reindex (e : ι₁ ⊕ ι₂ → κ₁ ⊕ κ₂) (e' : κ₁ ⊕ κ₂ → ι₁ ⊕ ι₂)
    (he : ∀ x, e' (e x) = x) (he' : ∀ y, e (e' y) = y)
    (hv : ∀ x, Clause.Variant (Sum.elim P₁ P₂ x) (Sum.elim Q₁ Q₂ (e x)))
    (h : Roots P₁ P₂ A c) : Roots Q₁ Q₂ A c := by
  obtain ⟨L, hL, hR⟩ := h
  refine ⟨L.map e, hL.map he he' hv,
    (Execution.Correspondence.reindexVariant e e' he he' hv A c).rootsClass ?_ hR⟩
  rw [roots_map]
  exact variant_roots hv L

/-- **⊥R on sets transfers along a reindexing of the union.** -/
theorem RootsSets.reindex (e : ι₁ ⊕ ι₂ → κ₁ ⊕ κ₂) (e' : κ₁ ⊕ κ₂ → ι₁ ⊕ ι₂)
    (he : ∀ x, e' (e x) = x) (he' : ∀ y, e (e' y) = y)
    (hv : ∀ x, Clause.Variant (Sum.elim P₁ P₂ x) (Sum.elim Q₁ Q₂ (e x)))
    (h : RootsSets P₁ P₂ A c) : RootsSets Q₁ Q₂ A c := by
  obtain ⟨L, hL, hR⟩ := h
  refine ⟨L.map e, hL.map he he' hv,
    (Execution.Correspondence.reindexVariant e e' he he' hv A c).rootsResolvent ?_ hR⟩
  rw [roots_map]
  exact variant_roots hv L

/-- **⊥R on counts does not depend on the presentation**: it holds before a reindexing of the union
that carries each clause to a variant exactly when it holds after. -/
theorem roots_of_reindex (e : ι₁ ⊕ ι₂ → κ₁ ⊕ κ₂) (e' : κ₁ ⊕ κ₂ → ι₁ ⊕ ι₂)
    (he : ∀ x, e' (e x) = x) (he' : ∀ y, e (e' y) = y)
    (hv : ∀ x, Clause.Variant (Sum.elim P₁ P₂ x) (Sum.elim Q₁ Q₂ (e x))) :
    Roots P₁ P₂ A c ↔ Roots Q₁ Q₂ A c :=
  ⟨Roots.reindex e e' he he' hv, Roots.reindex e' e he' he (variant_symm_of_reindex he' hv)⟩

/-- **⊥R on sets does not depend on the presentation.** -/
theorem rootsSets_of_reindex (e : ι₁ ⊕ ι₂ → κ₁ ⊕ κ₂) (e' : κ₁ ⊕ κ₂ → ι₁ ⊕ ι₂)
    (he : ∀ x, e' (e x) = x) (he' : ∀ y, e (e' y) = y)
    (hv : ∀ x, Clause.Variant (Sum.elim P₁ P₂ x) (Sum.elim Q₁ Q₂ (e x))) :
    RootsSets P₁ P₂ A c ↔ RootsSets Q₁ Q₂ A c :=
  ⟨RootsSets.reindex e e' he he' hv,
    RootsSets.reindex e' e he' he (variant_symm_of_reindex he' hv)⟩

/-- ⊥R on counts is symmetric. -/
theorem roots_comm : Roots P₁ P₂ A c ↔ Roots P₂ P₁ A c :=
  roots_of_reindex Sum.swap Sum.swap Sum.swap_swap Sum.swap_swap fun x => by
    cases x <;> exact Clause.Variant.refl _

/-- ⊥R on sets is symmetric. -/
theorem rootsSets_comm : RootsSets P₁ P₂ A c ↔ RootsSets P₂ P₁ A c :=
  rootsSets_of_reindex Sum.swap Sum.swap Sum.swap_swap Sum.swap_swap fun x => by
    cases x <;> exact Clause.Variant.refl _

/-- ⊥R on counts is unchanged when each clause of both sides is replaced by a variant. -/
theorem roots_of_variant {R₁ : ι₁ → Clause Symbol} {R₂ : ι₂ → Clause Symbol}
    (h₁ : ∀ i, Clause.Variant (P₁ i) (R₁ i)) (h₂ : ∀ i, Clause.Variant (P₂ i) (R₂ i)) :
    Roots P₁ P₂ A c ↔ Roots R₁ R₂ A c :=
  roots_of_reindex id id (fun _ => rfl) (fun _ => rfl) fun
    | .inl i => h₁ i
    | .inr i => h₂ i

/-- ⊥R on sets is unchanged when each clause of both sides is replaced by a variant. -/
theorem rootsSets_of_variant {R₁ : ι₁ → Clause Symbol} {R₂ : ι₂ → Clause Symbol}
    (h₁ : ∀ i, Clause.Variant (P₁ i) (R₁ i)) (h₂ : ∀ i, Clause.Variant (P₂ i) (R₂ i)) :
    RootsSets P₁ P₂ A c ↔ RootsSets R₁ R₂ A c :=
  rootsSets_of_reindex id id (fun _ => rfl) (fun _ => rfl) fun
    | .inl i => h₁ i
    | .inr i => h₂ i

end Orthogonal

end TranscendentalSyntax
