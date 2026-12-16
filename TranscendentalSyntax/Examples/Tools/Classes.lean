import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntax.Execution.Invariance
import TranscendentalSyntax.Execution.Readings
import TranscendentalSyntax.Execution.Trees
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Interactions.Transfer

/-!
# Counting the classes of an example

Tools for the worked examples of `Examples/`, which count the classes of an execution that have a
given resolvent and identify them up to isomorphism.

* **Lists of classes** (`Execution.ListsClasses P A c E L`): the accepted interactions of the list
  `L` represent, each exactly once, the classes of the execution of `P` on `A` with the completion
  `c` whose resolvent satisfies `E`. Two such lists have the same length
  (`Execution.ListsClasses.length_eq`). So "exactly `n` classes with resolvent `η`" is the existence
  of such a list of length `n` for `E = (Clause.Variant · η)` (`Execution.ListsClasses.exactlyWith`
  turns it into `Execution.ExactlyWith`), and "exactly `n` classes" the case `E = fun _ => True`
  (`Execution.ListsClasses.oneClass` relates `n = 1` to `Execution.OneClass`).
  A list for a weaker property restricts to one for a stronger property that is invariant under
  variants (`Execution.ListsClasses.restrict`). For `E = fun _ => True`, a list is a listing of
  `Examples/Tools/Listing.lean` by its positions (`Execution.ListsClasses.listing`), and a listing by
  `Fin n` gives a list (`Execution.Listing.listsClasses`).
* **The class of a representative.** A class whose representative is isomorphic to an accepted
  interaction is the class of that interaction (`Execution.eq_mk_of_isomorphic`).
* **Ground clauses** (`Clause.Ground`): no substitution changes them, and a clause is a variant of a
  ground clause exactly when it is a permutation of it (`Clause.variant_iff_perm_of_ground`).
* **Resolvents without literals.** A variant of a clause without literals has none
  (`Clause.Variant.noLiteral`). When a resolvent has no literal, every occurrence that holds a
  literal is linked (`Interaction.mem_endpoints_of_noLiteral`), and an interaction that links every
  literal is complete for every completion (`Interaction.complete_of_linked`).
* **Items of a resolvent.** Each item of a resolvent is shown by an unlinked occurrence
  (`Interaction.mem_resolventWith`), and an occurrence holding a term is never linked in an
  admissible interaction (`Interaction.Admissible.not_mem_endpoints_of_term`).
* **Links.** Under a solution, linked arguments are equal (`Interaction.Linked.subst_eq`).
* **Closed sets of instances.** An interaction without links has one instance
  (`Interaction.length_eq_one_of_links_nil`), and an interaction isomorphic to one instance is that
  instance (`Interaction.eq_single_of_isomorphic`).
* **Two terms** (`Clause.TwoTerms F G`): a clause that is, up to order, a term satisfying `F` and
  one satisfying `G`. Variants keep it when substitution keeps `F` and `G`
  (`Clause.TwoTerms.of_variant`). **Two caps** (`Interaction.caps_of_twoTerms`): if every literal
  is linked and every term sits at position `1` of an instance of `sf`, satisfying `F`, or of `sg`,
  satisfying `G`, and no term satisfies both, then a resolvent of two such terms comes from
  exactly one instance of `sf` and one of `sg`.

The general facts about interactions that these tools use are in `Interactions/`: links at an
occurrence (`Interactions/Occurrences.lean`), closed sets of instances
(`Interactions/Connectivity.lean`) and isomorphisms from a list of instances
(`Interactions/Isomorphism.lean`).

No source statement is proved here.
-/

namespace TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Lists of length two -/

/-- **In a list of length two that contains two different elements, every element is one of
them.** -/
theorem List.eq_or_eq_of_length_eq_two {α : Type _} {l : List α} (hl : l.length = 2)
    {x y z : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) (hz : z ∈ l) : z = x ∨ z = y := by
  match l, hl with
  | [p, q], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp_all

/-! ## Ground clauses and clauses without literals -/

namespace Clause

/-- A clause is *ground* when no substitution changes any of its items. -/
def Ground (η : Clause Symbol) : Prop :=
  ∀ x ∈ η, ∀ ρ : Nat → Term Symbol, x.subst ρ = x

theorem Ground.subst_eq {η : Clause Symbol} (hη : η.Ground) (ρ : Nat → Term Symbol) :
    η.subst ρ = η := by
  unfold subst
  conv => rhs; rw [← List.map_id η]
  exact List.map_congr_left fun x hx => hη x hx ρ

/-- Renaming and then substituting leaves a ground clause unchanged. -/
theorem Ground.map_rename_subst {η : Clause Symbol} (hη : η.Ground) (f : Nat → Nat)
    (μ : Nat → Term Symbol) : η.map (fun x => (x.rename f).subst μ) = η := by
  conv => rhs; rw [← List.map_id η]
  refine List.map_congr_left fun x hx => ?_
  rw [Item.rename, Item.subst_comp]
  exact hη x hx _

/-- **A clause is a variant of a ground clause exactly when it is a permutation of it.** -/
theorem variant_iff_perm_of_ground {r η : Clause Symbol} (hη : η.Ground) :
    Variant r η ↔ r.Perm η := by
  refine ⟨fun h => ?_, Variant.of_perm⟩
  obtain ⟨ρ, hρ⟩ := h.2
  rw [hη.subst_eq ρ] at hρ
  exact hρ.symm

/-- A variant of a ground clause with one item is that clause. -/
theorem eq_of_variant_singleton {r : Clause Symbol} {x : Item Symbol} (hx : Ground [x])
    (h : Variant r [x]) : r = [x] :=
  List.perm_singleton.1 ((variant_iff_perm_of_ground hx).1 h)

/-- A clause *has no literal* when each of its items is a term. -/
def NoLiteral (r : Clause Symbol) : Prop :=
  ∀ x ∈ r, x.literal? = none

/-- **A variant of a clause with no literal has no literal.** -/
theorem Variant.noLiteral {r η : Clause Symbol} (h : Variant r η) (hη : η.NoLiteral) :
    r.NoLiteral := by
  obtain ⟨ρ, hρ⟩ := h.2
  intro x hx
  have hx' : x ∈ η.map (Item.subst ρ) := hρ.symm.subset hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
  rw [Item.literal?_subst, hη y hy]
  rfl

/-- The clause is, up to order, two terms: one satisfying `F` and one satisfying `G`. For
instance, one term headed by `d` and one headed by `e`. -/
def TwoTerms (F G : Term Symbol → Prop) (r : Clause Symbol) : Prop :=
  ∃ t t', F t ∧ G t' ∧ r.Perm [.term t, .term t']

theorem TwoTerms.noLiteral {F G : Term Symbol → Prop} {r : Clause Symbol} (h : TwoTerms F G r) :
    r.NoLiteral := by
  obtain ⟨t, t', -, -, hp⟩ := h
  intro x hx
  have hx' := hp.subset hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
  rcases hx' with rfl | rfl <;> rfl

theorem TwoTerms.of_pair {F G : Term Symbol → Prop} {t t' : Term Symbol} (h : F t) (h' : G t') :
    TwoTerms F G [.term t, .term t'] :=
  ⟨t, t', h, h', List.Perm.refl _⟩

theorem TwoTerms.of_pair_swap {F G : Term Symbol → Prop} {t t' : Term Symbol} (h : F t)
    (h' : G t') : TwoTerms F G [.term t', .term t] :=
  ⟨t, t', h, h', List.Perm.swap _ _ _⟩

/-- **Two terms, kept by variants**, when `F` and `G` are kept by substitution. -/
theorem TwoTerms.of_variant {F G : Term Symbol → Prop} (hF : ∀ t ρ, F t → F (t.subst ρ))
    (hG : ∀ t ρ, G t → G (t.subst ρ)) {r r' : Clause Symbol} (h : Variant r r')
    (h' : TwoTerms F G r') : TwoTerms F G r := by
  obtain ⟨t, t', hFt, hGt', hp⟩ := h'
  obtain ⟨σ, hσ⟩ := h.2
  refine ⟨t.subst σ, t'.subst σ, hF _ _ hFt, hG _ _ hGt', hσ.symm.trans ?_⟩
  exact hp.map (Item.subst σ)

end Clause

/-! ## Lists of classes -/

namespace Execution

/-- **The classes with a given property of the resolvent, listed once each.** The accepted
interactions of `L` have resolvents with the property `E`, no two of them are isomorphic, and every
accepted interaction whose resolvent has the property `E` is isomorphic to one of them. So `L` has
one member in each class of the execution of `P` on `A` with the completion `c` whose resolvent has
the property `E`. -/
structure ListsClasses [DecidableEq Symbol] (P : ι → Clause Symbol) (A : Symbol → Prop)
    (c : Completion) (E : Clause Symbol → Prop) (L : List (Interaction ι)) : Prop where
  accepted : ∀ δ ∈ L, δ.Accepted P A c
  resolvent : ∀ δ ∈ L, E (δ.resolvent P)
  pairwise : L.Pairwise fun δ δ' => ¬ Interaction.Isomorphic δ δ'
  complete : ∀ δ : Interaction ι, δ.Accepted P A c → E (δ.resolvent P) →
    ∃ δ' ∈ L, Interaction.Isomorphic δ δ'

variable [DecidableEq Symbol] {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
  {E : Clause Symbol → Prop}

theorem ListsClasses.length_le {L L' : List (Interaction ι)} (h : ListsClasses P A c E L)
    (h' : ListsClasses P A c E L') : L.length ≤ L'.length := by
  have hex : ∀ i, i < L.length → ∃ j, j < L'.length ∧
      ∀ δ δ', L[i]? = some δ → L'[j]? = some δ' → Interaction.Isomorphic δ δ' := by
    intro i hi
    have hmem : L[i] ∈ L := List.getElem_mem hi
    obtain ⟨δ', hδ', hiso⟩ := h'.complete _ (h.accepted _ hmem) (h.resolvent _ hmem)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hδ'
    refine ⟨j, hj, fun δ₁ δ₂ h₁ h₂ => ?_⟩
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h₁
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at h₂
    subst h₁ h₂
    exact hiso
  let f : Nat → Nat := fun i => if hi : i < L.length then Classical.choose (hex i hi) else 0
  have hf : ∀ i (hi : i < L.length), f i < L'.length ∧ ∀ δ δ', L[i]? = some δ →
      L'[f i]? = some δ' → Interaction.Isomorphic δ δ' := by
    intro i hi
    simp only [f, hi, ↓reduceDIte]
    exact Classical.choose_spec (hex i hi)
  refine le_of_injective_below f (fun i hi => (hf i hi).1) fun i hi i' hi' hii' => ?_
  have hlt := (hf i hi).1
  have hδ' : L'[f i]? = some L'[f i] := List.getElem?_eq_getElem hlt
  have e₁ := (hf i hi).2 L[i] L'[f i] (List.getElem?_eq_getElem hi) hδ'
  have e₂ := (hf i' hi').2 L[i'] L'[f i] (List.getElem?_eq_getElem hi') (by rw [← hii']; exact hδ')
  have hiso : Interaction.Isomorphic L[i] L[i'] := e₁.trans e₂.symm
  have hpw := List.pairwise_iff_getElem.1 h.pairwise
  rcases Nat.lt_trichotomy i i' with hlt' | heq | hgt
  · exact absurd hiso (hpw i i' hi hi' hlt')
  · exact heq
  · exact absurd hiso.symm (hpw i' i hi' hi hgt)

/-- **Two lists of the classes with a property have the same length**: the number of such classes
is well defined. -/
theorem ListsClasses.length_eq {L L' : List (Interaction ι)} (h : ListsClasses P A c E L)
    (h' : ListsClasses P A c E L') : L.length = L'.length :=
  Nat.le_antisymm (h.length_le h') (h'.length_le h)

/-- A list of all classes with one member is exactly one class. -/
theorem ListsClasses.oneClass {δ : Interaction ι} (h : ListsClasses P A c (fun _ => True) [δ]) :
    OneClass P A c := by
  refine ⟨δ, h.accepted δ (List.mem_singleton_self δ), fun δ' hδ' => ?_⟩
  obtain ⟨δ'', hδ'', hiso⟩ := h.complete δ' hδ' trivial
  rw [List.mem_singleton] at hδ''
  subst hδ''
  exact hiso.symm

/-- **Restricting a list of classes.** From a list of the classes with a property `E`, the sublist
of those with a stronger property `E'` that is invariant under variants lists the classes with
`E'`. -/
theorem ListsClasses.restrict {L L' : List (Interaction ι)} (h : ListsClasses P A c E L)
    {E' : Clause Symbol → Prop} (hE' : ∀ r r', Clause.Variant r r' → E' r → E' r')
    (hEE' : ∀ r, E' r → E r) (hsub : L'.Sublist L) (hin : ∀ δ ∈ L', E' (δ.resolvent P))
    (hout : ∀ δ ∈ L, E' (δ.resolvent P) → δ ∈ L') : ListsClasses P A c E' L' where
  accepted δ hδ := h.accepted δ (hsub.subset hδ)
  resolvent := hin
  pairwise := h.pairwise.sublist hsub
  complete δ hδ hE := by
    obtain ⟨δ', hδ', ⟨e⟩⟩ := h.complete δ hδ (hEE' _ hE)
    exact ⟨δ', hout δ' hδ' (hE' _ _ (e.resolvent_variant P) hE), ⟨e⟩⟩

/-- **A list of all the classes is a listing**, by the positions of the list. -/
def ListsClasses.listing {L : List (Interaction ι)} (h : ListsClasses P A c (fun _ => True) L) :
    Listing P A c (Fin L.length) where
  classes k := L[k]
  accepted k := h.accepted _ (List.getElem_mem k.2)
  distinct k k' hk := by
    have hp := List.pairwise_iff_getElem.1 h.pairwise
    rcases Nat.lt_trichotomy k k' with hlt | heq | hlt
    · exact absurd hk (hp k k' k.2 k'.2 hlt)
    · exact Fin.ext heq
    · exact absurd hk.symm (hp k' k k'.2 k.2 hlt)
  exhaustive δ hδ := by
    obtain ⟨δ', hδ', hiso⟩ := h.complete δ hδ trivial
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hδ'
    exact ⟨⟨k, hk⟩, hiso⟩

/-- **A listing by `Fin n` gives a list of all the classes.** -/
theorem Listing.listsClasses {n : Nat} (l : Listing P A c (Fin n)) :
    ListsClasses P A c (fun _ => True) (List.ofFn l.classes) where
  accepted δ hδ := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hδ
    exact l.accepted k
  resolvent _ _ := trivial
  pairwise := List.pairwise_iff_getElem.2 fun i j _ _ hij hk => by
    simp only [List.getElem_ofFn] at hk
    have := congrArg Fin.val (l.distinct _ _ hk)
    simp only at this
    omega
  complete δ hδ _ := by
    obtain ⟨k, hk⟩ := l.exhaustive δ hδ
    exact ⟨l.classes k, List.mem_ofFn.2 ⟨k, rfl⟩, hk⟩

omit [DecidableEq Symbol] in
/-- **The class of a representative.** If the representative of a class is isomorphic to an
accepted interaction, the class is the class of that interaction. -/
theorem eq_mk_of_isomorphic {κ : Execution P A c} {δ : Interaction ι} (h : δ.Accepted P A c)
    (hiso : Interaction.Isomorphic (rep P A c κ) δ) : κ = mk P A c δ h := by
  have hκ : κ = mk P A c (rep P A c κ) (rep_accepted P A c κ) := (mk_out P A c κ).symm
  rw [hκ]
  exact (mk_eq_mk_iff _ _).2 hiso

/-- **A list of the classes with a resolvent counts them.** When `L` lists the classes whose
resolvent is a variant of `η`, exactly `L.length` classes have such a resolvent. -/
theorem ListsClasses.exactlyWith {η : Clause Symbol} {L : List (Interaction ι)}
    (h : ListsClasses P A c (Clause.Variant · η) L) : ExactlyWith P A c η L.length := by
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
      exact (resolvent_mk_variant _).trans (h.resolvent δ hδ)

end Execution

/-! ## Interactions -/

namespace Interaction

open FiniteUnification

/-! ### Items of a resolvent and literals that must be linked -/

/-- **Each item of a resolvent is shown by an unlinked occurrence.** -/
theorem mem_resolventWith {P : ι → Clause Symbol} {δ : Interaction ι} {μ : Nat → Term Symbol}
    {x : Item Symbol} :
    x ∈ δ.resolventWith P μ ↔ ∃ o ∈ δ.unlinked P, ∃ y, δ.item P o = some y ∧
      x = (y.rename (slot o.inst)).subst μ := by
  unfold resolventWith
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨o, ho, y, hy, rfl⟩
  · rintro ⟨o, ho, y, hy, rfl⟩
    exact ⟨o, ho, by rw [hy]; rfl⟩

/-- **When a resolvent has no literal, every occurrence that holds a literal is linked.** -/
theorem mem_endpoints_of_noLiteral {P : ι → Clause Symbol} {δ : Interaction ι}
    {μ : Nat → Term Symbol} (h : (δ.resolventWith P μ).NoLiteral) {o : Occurrence}
    {a : Literal Symbol} (ho : δ.literal P o = some a) : o ∈ δ.endpoints := by
  refine Classical.byContradiction fun hn => ?_
  have hitem := literal_eq_some.1 ho
  have hunl : o ∈ δ.unlinked P := mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some hitem, hn⟩
  have hmem : ((Item.literal a).rename (slot o.inst)).subst μ ∈ δ.resolventWith P μ :=
    mem_resolventWith.2 ⟨o, hunl, _, hitem, rfl⟩
  have := h _ hmem
  simp [Item.rename, Item.subst] at this

/-- **An interaction that links every literal is complete**, for every completion. -/
theorem complete_of_linked {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
    {δ : Interaction ι} (h : ∀ o a, δ.literal P o = some a → o ∈ δ.endpoints) :
    δ.Complete P A c :=
  fun o a ho _ => h o a ho

/-- **An occurrence holding a term is not linked** in an admissible interaction. -/
theorem Admissible.not_mem_endpoints_of_term {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Admissible P A) {o : Occurrence} {t : Term Symbol}
    (ho : δ.item P o = some (.term t)) : o ∉ δ.endpoints := fun hmem => by
  obtain ⟨a, ha⟩ := h.exists_literal hmem
  rw [literal_eq_some, ho] at ha
  cases ha

/-- **An interaction is complete when no unlinked occurrence holds a literal**, for every
completion. -/
theorem complete_of_unlinked {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
    {δ : Interaction ι} (h : ∀ o ∈ δ.unlinked P, ∀ a, δ.literal P o ≠ some a) :
    δ.Complete P A c := by
  intro o a ha _
  refine Classical.byContradiction fun hn => h o ?_ a ha
  exact mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some (literal_eq_some.1 ha), hn⟩

/-- **A linked literal has a complementary literal in the programme.** -/
theorem Admissible.hasPartner {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι}
    (h : δ.Admissible P A) {o : Occurrence} (ho : o ∈ δ.endpoints) {x : Literal Symbol}
    (hx : δ.literal P o = some x) : HasPartner P x := by
  obtain ⟨l, hl, hol⟩ := mem_endpoints.1 ho
  obtain ⟨a, b, ha, hb, -, hab⟩ := h.complementary l hl
  rcases hol with rfl | rfl
  · rw [hx, Option.some.injEq] at ha
    subst ha
    obtain ⟨j, -, hj⟩ := item_eq_some.1 (literal_eq_some.1 hb)
    exact ⟨j, _, b, hj, hab⟩
  · rw [hx, Option.some.injEq] at hb
    subst hb
    obtain ⟨j, -, hj⟩ := item_eq_some.1 (literal_eq_some.1 ha)
    exact ⟨j, _, a, hj, hab.symm⟩

/-- **With ground arguments, every admissible interaction is solvable**: complementary literals
with ground arguments have equal arguments, so every equation is trivial. -/
theorem Admissible.solvable_of_ground {P : ι → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction ι} (h : δ.Admissible P A)
    (hg : ∀ (i : ι) (k : Nat) (x : Literal Symbol), (P i)[k]? = some (.literal x) →
      ∀ ρ : Nat → Term Symbol, x.arg.subst ρ = x.arg) :
    δ.Solvable P := by
  have ground : ∀ {o : Occurrence} {x : Literal Symbol}, δ.literal P o = some x →
      ∀ ρ : Nat → Term Symbol, x.arg.subst ρ = x.arg := by
    intro o x hx
    obtain ⟨i, -, hi⟩ := item_eq_some.1 (literal_eq_some.1 hx)
    exact hg i _ x hi
  refine ⟨Term.var, fun e he => ?_⟩
  obtain ⟨l, hl, hs, ht⟩ := mem_equations.1 he
  obtain ⟨a, b, ha, hb, -, -, -, ρ, τ, hab⟩ := h.complementary l hl
  simp only [argument, ha, hb, Option.map_some, Option.some.injEq] at hs ht
  rw [← hs, ← ht, Term.rename, Term.rename, ground ha, ground hb, ← ground ha ρ, hab, ground hb]

/-- The occurrences of an interaction depend only on the lengths of the clauses of its
instances. -/
theorem occurrences_congr {P P' : ι → Clause Symbol} {δ : Interaction ι}
    (h : ∀ s ∈ δ.instances, (P s).length = (P' s).length) :
    δ.occurrences P = δ.occurrences P' := by
  unfold occurrences
  congr 1
  funext n
  cases hn : δ.instances[n]? with
  | none => rfl
  | some s => simp only [h s (List.mem_of_getElem? hn)]

theorem unlinked_congr {P P' : ι → Clause Symbol} {δ : Interaction ι}
    (h : ∀ s ∈ δ.instances, (P s).length = (P' s).length) :
    δ.unlinked P = δ.unlinked P' := by
  unfold unlinked
  rw [occurrences_congr h]

/-! ### Links -/

/-- **A link with an end at a linked pair is that pair**, in one order or the other. -/
theorem eq_of_linked_of_mem {δ : Interaction ι} (hnd : δ.endpoints.Nodup) {l : Link}
    (hl : l ∈ δ.links) {o o' : Occurrence} (h : δ.Linked o o') (ho : o = l.1 ∨ o = l.2) :
    (l.1 = o ∧ l.2 = o') ∨ (l.1 = o' ∧ l.2 = o) := by
  rcases h with h | h
  · have := link_eq_of_mem hnd hl h ho (Or.inl rfl)
    subst this
    exact Or.inl ⟨rfl, rfl⟩
  · have := link_eq_of_mem hnd hl h ho (Or.inr rfl)
    subst this
    exact Or.inr ⟨rfl, rfl⟩

/-- **Under a solution, the arguments of two linked literals are equal.** -/
theorem Linked.subst_eq {P : ι → Clause Symbol} {δ : Interaction ι} {o o' : Occurrence}
    (hl : δ.Linked o o') {s t : Term Symbol} (hs : δ.argument P o = some s)
    (ht : δ.argument P o' = some t) {ρ : Nat → Term Symbol} (hρ : Solves (δ.equations P) ρ) :
    s.subst ρ = t.subst ρ := by
  rcases hl with hl | hl
  · exact hρ _ (mem_equations_of_mem_links hl hs ht)
  · exact (hρ _ (mem_equations_of_mem_links hl ht hs)).symm

/-! ### Closed sets of instances -/

/-- A set of instances is closed when every occurrence linked to one of its instances is at one
of its instances. -/
theorem closed_of_linked {δ : Interaction ι} {S : Nat → Prop}
    (h : ∀ o o', δ.Linked o o' → S o.inst → S o'.inst) : ∀ l ∈ δ.links, S l.1.inst ↔ S l.2.inst :=
  fun _ hl => ⟨h _ _ (Or.inl hl), h _ _ (Or.inr hl)⟩

/-- **A connected interaction without links has one instance.** -/
theorem length_eq_one_of_links_nil {δ : Interaction ι} (hne : δ.instances ≠ [])
    (hc : ∀ m < δ.instances.length, δ.Reaches 0 m) (hl : δ.links = []) :
    δ.instances.length = 1 := by
  have hpos := List.length_pos_iff.2 hne
  have hS : ∀ l ∈ δ.links, (l.1.inst = 0 ↔ l.2.inst = 0) := by
    intro l h
    rw [hl] at h
    cases h
  have := fun (hm : 1 < δ.instances.length) =>
    mem_of_closed (S := fun m => m = 0) hc hS hpos rfl hm
  omega

/-- **A connected interaction without links is a single instance.** -/
theorem eq_singleton_of_links_nil {δ : Interaction ι} (hne : δ.instances ≠ [])
    (hc : ∀ m < δ.instances.length, δ.Reaches 0 m) (hl : δ.links = []) :
    ∃ s, δ = ⟨[s], []⟩ := by
  obtain ⟨s, hs⟩ := List.length_eq_one_iff.1 (length_eq_one_of_links_nil hne hc hl)
  refine ⟨s, ?_⟩
  cases δ
  simp_all

/-! ### Single instances -/

theorem unlinked_single (P : ι → Clause Symbol) (s : ι) :
    (single s).unlinked P = (List.range (P s).length).map fun k => ⟨0, k⟩ := by
  simp [single, unlinked, occurrences, endpoints]

private theorem filterMap_range_getElem? {α β : Type _} (g : α → β) :
    ∀ l : List α, (List.range l.length).filterMap (fun k => l[k]?.map g) = l.map g
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero, Option.map_some, List.map_cons]
    congr 1
    refine Eq.trans ?_ (filterMap_range_getElem? g l)
    congr 1

/-- **The resolvent of a single instance** renames and substitutes each item of its clause. -/
theorem resolventWith_single (P : ι → Clause Symbol) (s : ι) (μ : Nat → Term Symbol) :
    (single s).resolventWith P μ = (P s).map fun x => (x.rename (slot 0)).subst μ := by
  rw [resolventWith, unlinked_single, List.filterMap_map]
  exact filterMap_range_getElem? (fun x => (x.rename (slot 0)).subst μ) (P s)

/-- **The resolvent of a single instance of a ground clause is the clause.** -/
theorem resolventWith_single_of_ground {P : ι → Clause Symbol} {s : ι} (h : (P s).Ground)
    (μ : Nat → Term Symbol) : (single s).resolventWith P μ = P s := by
  rw [resolventWith_single]
  exact h.map_rename_subst _ _

theorem resolvent_single_of_ground [DecidableEq Symbol] {P : ι → Clause Symbol} {s : ι}
    (h : (P s).Ground) : (single s).resolvent P = P s :=
  resolventWith_single_of_ground h _

/-- **Two single instances are isomorphic exactly when they have the same label.** -/
theorem isomorphic_single_iff {s s' : ι} : Isomorphic (single s) (single s') ↔ s = s' := by
  constructor
  · rintro ⟨e⟩
    have h0 := e.toFun_lt 0 (by simp [single])
    have hl := e.label 0 (by simp [single])
    simp only [single, List.length_singleton, Nat.lt_one_iff] at h0
    simp only [single, h0, List.getElem?_cons_zero, Option.some.injEq] at hl
    exact hl.symm
  · rintro rfl
    exact Isomorphic.refl _

/-- **An admissible interaction without links is a single instance.** -/
theorem Admissible.eq_single {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι}
    (h : δ.Admissible P A) (hl : δ.links = []) : ∃ s, δ = single s :=
  eq_singleton_of_links_nil h.nonempty h.connected hl

/-- **No two literals of the programme can be linked**: then an admissible interaction has no
link. -/
theorem Admissible.links_eq_nil {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι}
    (h : δ.Admissible P A)
    (hP : ∀ (i : ι) (k : Nat) (j : ι) (k' : Nat) (a b : Literal Symbol),
      (P i)[k]? = some (Item.literal a) →
      (P j)[k']? = some (Item.literal b) → A a.symbol → ¬ a.Complementary b) :
    δ.links = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun l hl => ?_
  obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
  obtain ⟨i, -, hi⟩ := item_eq_some.1 (literal_eq_some.1 ha)
  obtain ⟨j, -, hj⟩ := item_eq_some.1 (literal_eq_some.1 hb)
  exact hP _ _ _ _ _ _ hi hj hA hab

/-! ### Interactions determined by a few links -/

/-- **Instances determined by their links.** Let the distinct instances `xs` of `δ` carry the links
`L` (an end at `⟨i, k⟩` standing for position `k` of the `i`-th instance of `xs`), and let every end
of a link of `δ` at one of these instances be an end of a link of `L`. Then, with disjoint links,
the instances `xs` are closed under links, so in a connected interaction they are all the
instances. -/
theorem mem_of_local {δ : Interaction ι} (xs : List Nat) (L : List Link)
    (hin : ∀ l ∈ L, l.1.inst < xs.length ∧ l.2.inst < xs.length)
    (hfwd : ∀ l ∈ L, δ.Linked (l.1.relabel (listMap xs)) (l.2.relabel (listMap xs)))
    (hlocal : ∀ o o', δ.Linked o o' → o.inst ∈ xs →
      ∃ l ∈ L, o = l.1.relabel (listMap xs) ∨ o = l.2.relabel (listMap xs))
    (hnd : δ.endpoints.Nodup) (hc : ∀ m < δ.instances.length, δ.Reaches 0 m)
    {a : Nat} (ha : a ∈ xs) (ha' : a < δ.instances.length) :
    ∀ m < δ.instances.length, m ∈ xs := by
  have hmem : ∀ i < xs.length, listMap xs i ∈ xs := fun i hi => by
    rw [listMap_of_lt hi]
    exact List.getElem_mem hi
  intro m hm
  refine mem_of_closed hc (S := (· ∈ xs)) (closed_of_linked fun o o' h ho => ?_) ha' ha hm
  obtain ⟨l, hl, h₀ | h₀⟩ := hlocal o o' h ho
  · have hl' : δ.Linked o (l.2.relabel (listMap xs)) := by
      rw [h₀]
      exact hfwd l hl
    rw [Linked.eq_of_linked hnd h hl']
    exact hmem _ (hin l hl).2
  · have hl' : δ.Linked o (l.1.relabel (listMap xs)) := by
      rw [h₀]
      exact (hfwd l hl).symm
    rw [Linked.eq_of_linked hnd h hl']
    exact hmem _ (hin l hl).1

/-- **An isomorphism from a few links.** If the distinct instances `xs` of `δ` have, in order, the
labels of the instances of `δ₀`, the links of `δ₀` go to links of `δ`, and every end of a link of
`δ` at one of these instances is the image of an end of a link of `δ₀`, then, with disjoint links
and connected, `δ₀` is isomorphic to `δ`. -/
theorem isomorphic_of_local {δ₀ δ : Interaction ι} (xs : List Nat)
    (hlen : xs.length = δ₀.instances.length) (hxs : xs.Nodup) (hne : xs ≠ [])
    (hlabel : ∀ i < xs.length, δ.instances[listMap xs i]? = δ₀.instances[i]?)
    (hin : ∀ l ∈ δ₀.links, l.1.inst < xs.length ∧ l.2.inst < xs.length)
    (hfwd : ∀ l ∈ δ₀.links, δ.Linked (l.1.relabel (listMap xs)) (l.2.relabel (listMap xs)))
    (hlocal : ∀ o o', δ.Linked o o' → o.inst ∈ xs →
      ∃ l ∈ δ₀.links, o = l.1.relabel (listMap xs) ∨ o = l.2.relabel (listMap xs))
    (hinδ : ∀ l ∈ δ.links, l.1.inst < δ.instances.length)
    (hnd : δ.endpoints.Nodup) (hc : ∀ m < δ.instances.length, δ.Reaches 0 m) :
    Isomorphic δ₀ δ := by
  have h0 : 0 < xs.length := List.length_pos_iff.2 hne
  have ha : listMap xs 0 ∈ xs := by
    rw [listMap_of_lt h0]
    exact List.getElem_mem h0
  have ha' : listMap xs 0 < δ.instances.length := by
    have h := hlabel 0 h0
    rw [List.getElem?_eq_getElem (by omega : 0 < δ₀.instances.length)] at h
    exact (List.getElem?_eq_some_iff.1 h).1
  have hcover := mem_of_local xs δ₀.links hin hfwd hlocal hnd hc ha ha'
  refine isomorphic_of_instances xs hlen hxs hcover hlabel hin hfwd fun l hl => ?_
  obtain ⟨l₀, hl₀, h₀ | h₀⟩ := hlocal l.1 l.2 (Or.inl hl) (hcover _ (hinδ l hl))
  · exact ⟨l₀, hl₀, eq_of_linked_of_mem hnd hl (hfwd l₀ hl₀) (Or.inl h₀.symm)⟩
  · exact ⟨l₀, hl₀, (eq_of_linked_of_mem hnd hl (hfwd l₀ hl₀).symm (Or.inl h₀.symm)).symm⟩

/-! ### One instance -/

/-- **An interaction isomorphic to a single instance is that single instance.** -/
theorem eq_single_of_isomorphic {s : ι} {δ : Interaction ι} (h : Isomorphic (single s) δ) :
    δ = single s := by
  obtain ⟨e⟩ := h
  have hlen : δ.instances.length = 1 := by
    have := e.instances_length_eq
    simpa [single] using this.symm
  have hl : δ.links = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    rcases e.links_bwd l hl with h | h <;> simp [single] at h
  have h0 : e.toFun 0 = 0 := by
    have := e.toFun_lt 0 (by simp [single])
    omega
  have hlab := e.label 0 (by simp [single])
  rw [h0] at hlab
  obtain ⟨x, hx⟩ : ∃ x, δ.instances = [x] := by
    match hδ : δ.instances, hlen with
    | [x], _ => exact ⟨x, rfl⟩
  rw [hx] at hlab
  simp only [single, List.getElem?_cons_zero, Option.some.injEq] at hlab
  cases δ
  simp only at hx hl
  subst hx hl hlab
  rfl

/-- **Isomorphisms keep a common label.** -/
theorem labels_of_isomorphic {δ δ' : Interaction ι} {i₀ : ι} (h : Isomorphic δ δ')
    (hl : ∀ m < δ.instances.length, δ.instances[m]? = some i₀) :
    ∀ m < δ'.instances.length, δ'.instances[m]? = some i₀ := by
  obtain ⟨e⟩ := h
  intro m hm
  rw [← e.symm.label m hm]
  exact hl _ (e.symm.toFun_lt m hm)

/-- **The resolvent of two unlinked occurrences.** -/
theorem resolventWith_of_unlinked_pair {P : ι → Clause Symbol} {δ : Interaction ι}
    {o₁ o₂ : Occurrence} (hu : δ.unlinked P = [o₁, o₂]) {x₁ x₂ : Item Symbol}
    (h₁ : δ.item P o₁ = some x₁) (h₂ : δ.item P o₂ = some x₂) (μ : Nat → Term Symbol) :
    δ.resolventWith P μ =
      [(x₁.rename (slot o₁.inst)).subst μ, (x₂.rename (slot o₂.inst)).subst μ] := by
  simp only [resolventWith, hu, List.filterMap_cons, List.filterMap_nil, h₁, h₂, Option.map_some]

/-! ### Two caps -/

/-- **Two caps.** Let `F` and `G` be properties of terms that substitution keeps and no term has
both. Let every literal of an admissible interaction be linked, and every term occur at position
`1` of an instance of `sf`, satisfying `F`, or of `sg`, satisfying `G`, where position `1` of
`sf` and of `sg` holds a term. If the resolvent is a term satisfying `F` and one satisfying `G`,
then `sf` and `sg` have exactly one instance each. -/
theorem caps_of_twoTerms {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι}
    {μ : Nat → Term Symbol} {F G : Term Symbol → Prop} (hF : ∀ t ρ, F t → F (t.subst ρ))
    (hG : ∀ t ρ, G t → G (t.subst ρ)) (hFG : ∀ t, F t → ¬ G t) {sf sg : ι} (hne : sf ≠ sg)
    (hδ : δ.Admissible P A) (hlit : ∀ o x, δ.literal P o = some x → o ∈ δ.endpoints)
    (hterm : ∀ o t, δ.item P o = some (.term t) →
      (δ.instances[o.inst]? = some sf ∧ o.pos = 1 ∧ F t) ∨
        (δ.instances[o.inst]? = some sg ∧ o.pos = 1 ∧ G t))
    (hcap : ∀ s, (s = sf ∨ s = sg) → ∃ t, (P s)[1]? = some (.term t))
    (hres : Clause.TwoTerms F G (δ.resolventWith P μ)) :
    ∃ mf mg : Nat, δ.instances[mf]? = some sf ∧ δ.instances[mg]? = some sg ∧
      (∀ m : Nat, δ.instances[m]? = some sf → m = mf) ∧
      (∀ m : Nat, δ.instances[m]? = some sg → m = mg) := by
  obtain ⟨t, t', hFt, hGt', hp⟩ := hres
  have hlen : (δ.unlinked P).length = 2 := by
    rw [← length_resolventWith P δ μ, hp.length_eq]
    rfl
  -- an item of the resolvent comes from a term at a cap
  have hsrc : ∀ x ∈ δ.resolventWith P μ, ∃ o ∈ δ.unlinked P, ∃ t₀, x = .term
      ((t₀.subst fun y => .var (slot o.inst y)).subst μ) ∧
      ((δ.instances[o.inst]? = some sf ∧ o.pos = 1 ∧ F t₀) ∨
        (δ.instances[o.inst]? = some sg ∧ o.pos = 1 ∧ G t₀)) := by
    intro x hx
    obtain ⟨o, ho, y, hy, rfl⟩ := mem_resolventWith.1 hx
    obtain ⟨-, hn⟩ := mem_unlinked_iff.1 ho
    cases y with
    | literal a => exact absurd (hlit o a (literal_eq_some.2 hy)) hn
    | term t₀ => exact ⟨o, ho, t₀, rfl, hterm o t₀ hy⟩
  have hmem : ∀ z ∈ [Item.term t, Item.term t'], z ∈ δ.resolventWith P μ := fun z hz =>
    hp.symm.subset hz
  obtain ⟨of, hof, tf, htf, hcf⟩ := hsrc _ (hmem _ (List.mem_cons_self ..))
  obtain ⟨og, hog, tg, htg, hcg⟩ := hsrc _ (hmem (Item.term t') (by simp))
  simp only [Item.term.injEq] at htf htg
  -- `of` is at `sf` and `og` at `sg`
  obtain ⟨hlf, hpf⟩ : δ.instances[of.inst]? = some sf ∧ of.pos = 1 := by
    rcases hcf with ⟨h₁, h₂, -⟩ | ⟨-, -, hg⟩
    · exact ⟨h₁, h₂⟩
    · exact absurd (htf ▸ hG _ _ (hG _ _ hg)) (hFG _ hFt)
  obtain ⟨hlg, hpg⟩ : δ.instances[og.inst]? = some sg ∧ og.pos = 1 := by
    rcases hcg with ⟨-, -, hf⟩ | ⟨h₁, h₂, -⟩
    · exact absurd hGt' (hFG _ (htg ▸ hF _ _ (hF _ _ hf)))
    · exact ⟨h₁, h₂⟩
  have hfg : of ≠ og := fun h => hne (Option.some.inj (hlf.symm.trans (h ▸ hlg)))
  -- every instance of `sf` or `sg` has its position `1` unlinked
  have hunl : ∀ (m : Nat) (s : ι), δ.instances[m]? = some s → (s = sf ∨ s = sg) →
      (⟨m, 1⟩ : Occurrence) ∈ δ.unlinked P := by
    intro m s hm hs
    obtain ⟨t₁, ht₁⟩ := hcap s hs
    have hi : δ.item P ⟨m, 1⟩ = some (.term t₁) := item_eq_some.2 ⟨s, hm, ht₁⟩
    exact mem_unlinked_iff.2 ⟨⟨_, hi⟩, hδ.not_mem_endpoints_of_term hi⟩
  refine ⟨of.inst, og.inst, hlf, hlg, fun m hm => ?_, fun m hm => ?_⟩
  · rcases List.eq_or_eq_of_length_eq_two hlen hof hog hfg (hunl m sf hm (Or.inl rfl)) with
      h | h
    · exact congrArg Occurrence.inst h
    · have := congrArg Occurrence.inst h
      simp only at this
      rw [this, hlg] at hm
      exact absurd (Option.some.inj hm) (Ne.symm hne)
  · rcases List.eq_or_eq_of_length_eq_two hlen hof hog hfg (hunl m sg hm (Or.inr rfl)) with
      h | h
    · have := congrArg Occurrence.inst h
      simp only at this
      rw [this, hlf] at hm
      exact absurd (Option.some.inj hm) hne
    · exact congrArg Occurrence.inst h

end Interaction

end TranscendentalSyntax
