import TranscendentalSyntax.Execution.Degree
import TranscendentalSyntax.Sources.Tests.Orthogonality
import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Execution.Readings

/-!
# Listing the classes of small executions

Tools to compute the executions of the small programmes of `Examples/`.

* **One instance, two linked instances.** `Interaction.single i` is one instance of `i` with no
  link; `Interaction.pair i j k k'` is an instance of `i` and one of `j`, linked from position `k`
  of the first to position `k'` of the second. Their admissibility, solvability and completeness
  reduce to conditions on the two clauses (`single_complete_iff`, `pair_admissible`,
  `pair_solvable`, `pair_complete`). A pair is isomorphic to the same pair taken in the other order
  (`pair_isomorphic_swap`); otherwise these interactions are isomorphic only when their instances
  are (`single_isomorphic_single`, `not_pair_isomorphic_single`, `pair_isomorphic_pair`).
* **Classification** (`Admissible.single_or_pair`). When the required literals of every clause
  occurring in an admissible interaction are at one position (`Interaction.RequiredAt`), the
  interaction is one instance with no link, or it is isomorphic to a pair linked at those
  positions. This is `Admissible.shape_of_degree_le_one` of `Execution/Degree.lean`, with the
  positions.
* **Clauses without variables.** When no substitution changes the clauses of a programme, the
  resolvent of an interaction is its unlinked items, with no unifier to compute
  (`resolvent_eq_of_ground`).
* **Listings** (`Execution.Listing`). A list of the classes of an execution by a type `K`: one
  accepted interaction for each element of `K`, pairwise not isomorphic, every accepted interaction
  isomorphic to one of them. A listing gives mutually inverse maps between `K` and the execution
  (`Listing.mkClass`, `Listing.classOf`), the observations on counts (`Listing.finiteClasses`,
  `Listing.oneClass`, `Listing.not_oneClass`) and on sets (`Listing.resolventsAre`, where
  `Execution.ResolventsAre` says which clauses, up to variants, are the resolvents).
* **Changing the selection and the completion.** Two selections of symbols that agree on the
  symbols of the literals of a programme accept the same interactions
  (`Interaction.accepted_iff_of_symbols`). When two selections and completions accept the same
  interactions, a listing for one is a listing for the other, with the same resolvents
  (`Listing.change`, `ResolventsAre.change`).
* **The two readings**, those of `Execution/Readings.lean` (`Execution.SameCounts`,
  `Execution.SameResolvents`). Two listings whose classes correspond with variant resolvents give
  the same counts (`Listing.sameCounts`), two listings with no injection between their index types
  do not (`Listing.not_sameCounts`), and two executions whose resolvents are the clauses of one list
  have the same resolvents (`ResolventsAre.sameResolvents`). Two programmes that correspond are
  equal in both readings (`Correspondence.sameCounts`, `Correspondence.sameResolvents`).
* **The symbols of the examples** (`Examples.Sym`): literals `+s` and `−s` with the constant
  `nil` as argument stand for the paper's nullary colours (`Examples.pos`, `Examples.neg`). When
  no literal of a programme has a partner, its classes are its clauses alone
  (`Examples.lonelyListing`).
* **Staging** (`Listing.stagedCorrespondence`). The staged programme (`Staging.staged`, with the
  representatives the execution fixes) puts the resolvents of the classes of a first programme
  next to a second programme. Given a listing of the
  first execution, the staged programme corresponds to an explicit programme, the second one next
  to one clause for each listed class (`Execution.Correspondence.reindexVariant`), so that its
  execution can be computed in turn.

No source statement is proved here. `SameCounts` and `SameResolvents` are the paper's `≃_#` and
`≃_E` (Definition 2.13, `def:readings`). The staged programme is the paper's `Ψ' ⊎ Ex(Ψ)`
(Section 3, Definition 3.1, `def:bracketing`), with the first stage presented as one clause for
each class (Definition 2.11, `def:execution`, item F7).
-/

namespace TranscendentalSyntax

universe u u' v w

variable {ι : Type u} {Symbol : Type v}

private theorem eq_of_map_eq_self {α : Type _} {f : α → α} :
    ∀ {l : List α}, l.map f = l → ∀ x ∈ l, f x = x
  | [], _, _, hx => absurd hx List.not_mem_nil
  | a :: l, h, x, hx => by
    rw [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact eq_of_map_eq_self h.2 x hx

namespace Interaction

/-! ## One instance, and two linked instances -/

/-- One instance of `i`, with no link. -/
def single (i : ι) : Interaction ι where
  instances := [i]
  links := []

/-- An instance of `i` and an instance of `j`, linked from position `k` of the first to position
`k'` of the second. -/
def pair (i j : ι) (k k' : Nat) : Interaction ι where
  instances := [i, j]
  links := [(⟨0, k⟩, ⟨1, k'⟩)]

@[simp] theorem single_instances (i : ι) : (single i).instances = [i] := rfl
@[simp] theorem single_links (i : ι) : (single i).links = [] := rfl
@[simp] theorem pair_instances (i j : ι) (k k' : Nat) : (pair i j k k').instances = [i, j] := rfl
@[simp] theorem pair_links (i j : ι) (k k' : Nat) :
    (pair i j k k').links = [(⟨0, k⟩, ⟨1, k'⟩)] := rfl

theorem pair_endpoints (i j : ι) (k k' : Nat) :
    (pair i j k k').endpoints = [⟨0, k⟩, ⟨1, k'⟩] := rfl

section Single

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion} {i : ι}

theorem single_admissible (P : ι → Clause Symbol) (A : Symbol → Prop) (i : ι) :
    (single i).Admissible P A where
  nonempty := by simp
  complementary := by simp
  disjoint := by simp [endpoints]
  connected := by
    intro n hn
    have hn : n = 0 := by simp at hn; omega
    subst hn
    exact Reaches.refl 0

theorem single_solvable (P : ι → Clause Symbol) (i : ι) : (single i).Solvable P :=
  ⟨Term.var, by simp [equations, FiniteUnification.Solves]⟩

theorem single_complete_iff :
    (single i).Complete P A c ↔
      ∀ (k : Nat) (a : Literal Symbol), (P i)[k]? = some (Item.literal a) → ¬ c.Requires P A a := by
  constructor
  · intro h k a hk hreq
    have := h ⟨0, k⟩ a (literal_eq_some.2 (item_eq_some.2 ⟨i, rfl, hk⟩)) hreq
    simp [endpoints] at this
  · intro h o a ho hreq
    obtain ⟨j, hj, hk⟩ := item_eq_some.1 (literal_eq_some.1 ho)
    have hji : j = i := List.mem_singleton.1 (List.mem_of_getElem? hj)
    subst hji
    exact absurd hreq (h o.pos a hk)

theorem single_accepted
    (h : ∀ (k : Nat) (a : Literal Symbol), (P i)[k]? = some (Item.literal a) → ¬ c.Requires P A a) :
    (single i).Accepted P A c :=
  ⟨single_admissible P A i, single_solvable P i, single_complete_iff.2 h⟩

theorem single_not_accepted {k : Nat} {a : Literal Symbol} (hk : (P i)[k]? = some (Item.literal a))
    (hreq : c.Requires P A a) : ¬ (single i).Accepted P A c :=
  fun h => single_complete_iff.1 h.complete k a hk hreq

end Single

section Pair

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion} {i j : ι} {k k' : Nat}
  {a b : Literal Symbol}

theorem pair_literal_left (ha : (P i)[k]? = some (.literal a)) :
    (pair i j k k').literal P ⟨0, k⟩ = some a :=
  literal_eq_some.2 (item_eq_some.2 ⟨i, rfl, ha⟩)

theorem pair_literal_right (hb : (P j)[k']? = some (.literal b)) :
    (pair i j k k').literal P ⟨1, k'⟩ = some b :=
  literal_eq_some.2 (item_eq_some.2 ⟨j, rfl, hb⟩)

theorem pair_admissible (ha : (P i)[k]? = some (.literal a)) (hb : (P j)[k']? = some (.literal b))
    (hA : A a.symbol) (hab : a.Complementary b) : (pair i j k k').Admissible P A where
  nonempty := by simp
  complementary := by
    intro l hl
    simp only [pair_links, List.mem_singleton] at hl
    subst hl
    exact ⟨a, b, pair_literal_left ha, pair_literal_right hb, hA, hab⟩
  disjoint := by simp [pair_endpoints]
  connected := by
    intro n hn
    have hn : n < 2 := by simpa using hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact Reaches.refl 0
    · exact Reaches.single ⟨_, List.mem_singleton_self _, Or.inl ⟨rfl, rfl⟩⟩

theorem pair_equations (ha : (P i)[k]? = some (.literal a)) (hb : (P j)[k']? = some (.literal b)) :
    (pair i j k k').equations P = [(a.arg.rename (slot 0), b.arg.rename (slot 1))] := by
  have h₁ : (pair i j k k').argument P ⟨0, k⟩ = some (a.arg.rename (slot 0)) := by
    simp [argument, pair_literal_left ha]
  have h₂ : (pair i j k k').argument P ⟨1, k'⟩ = some (b.arg.rename (slot 1)) := by
    simp [argument, pair_literal_right hb]
  simp [equations, h₁, h₂]

theorem pair_solvable (ha : (P i)[k]? = some (.literal a)) (hb : (P j)[k']? = some (.literal b))
    (μ : Nat → Term Symbol)
    (hμ : (a.arg.rename (slot 0)).subst μ = (b.arg.rename (slot 1)).subst μ) :
    (pair i j k k').Solvable P := by
  refine ⟨μ, fun e he => ?_⟩
  rw [pair_equations ha hb, List.mem_singleton] at he
  subst he
  exact hμ

theorem pair_complete
    (hi : ∀ k₀ a, (P i)[k₀]? = some (.literal a) → c.Requires P A a → k₀ = k)
    (hj : ∀ k₀ a, (P j)[k₀]? = some (.literal a) → c.Requires P A a → k₀ = k') :
    (pair i j k k').Complete P A c := by
  intro o a ho hreq
  obtain ⟨x, hx, hk⟩ := item_eq_some.1 (literal_eq_some.1 ho)
  obtain ⟨n, p⟩ := o
  rw [pair_endpoints]
  match n, hx with
  | 0, hx =>
    simp only [pair_instances, List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    simp [hi p a hk hreq]
  | 1, hx =>
    simp only [pair_instances, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hx
    subst hx
    simp [hj p a hk hreq]
  | n + 2, hx => simp at hx

/-- A required literal that no link reaches makes an interaction incomplete. -/
theorem not_complete_of_not_mem_endpoints {δ : Interaction ι} {o : Occurrence}
    (ho : δ.literal P o = some a) (hreq : c.Requires P A a) (hne : o ∉ δ.endpoints) :
    ¬ δ.Complete P A c :=
  fun h => hne (h o a ho hreq)

end Pair

/-! ## Isomorphisms of single instances and pairs -/

/-- The two instances of a pair, exchanged. -/
def pairSwap (i j : ι) (k k' : Nat) : Iso (pair i j k k') (pair j i k' k) where
  toFun n := if n = 0 then 1 else 0
  invFun n := if n = 0 then 1 else 0
  toFun_lt n _ := by split <;> simp
  invFun_lt n _ := by split <;> simp
  left_inv n hn := by
    have hn : n < 2 := by simpa using hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  right_inv n hn := by
    have hn : n < 2 := by simpa using hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  label n hn := by
    have hn : n < 2 := by simpa using hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  links_fwd l hl := by
    simp only [pair_links, List.mem_singleton] at hl
    subst hl
    exact Or.inr (by simp [Occurrence.relabel])
  links_bwd l hl := by
    simp only [pair_links, List.mem_singleton] at hl
    subst hl
    exact Or.inr (by simp [Occurrence.relabel])

theorem pair_isomorphic_swap (i j : ι) (k k' : Nat) :
    (pair i j k k').Isomorphic (pair j i k' k) :=
  ⟨pairSwap i j k k'⟩

/-- A pair whose link is written from the second instance to the first. -/
def pairReverse (i j : ι) (k k' : Nat) : Interaction ι where
  instances := [i, j]
  links := [(⟨1, k'⟩, ⟨0, k⟩)]

/-- The direction in which a link is written does not matter. -/
def pairReverseIso (i j : ι) (k k' : Nat) : Iso (pairReverse i j k k') (pair i j k k') where
  toFun := id
  invFun := id
  toFun_lt _ h := h
  invFun_lt _ h := h
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  label _ _ := rfl
  links_fwd l hl := by
    simp only [pairReverse, List.mem_singleton] at hl
    subst hl
    exact Or.inr (by simp [Occurrence.relabel])
  links_bwd l hl := by
    simp only [pair_links, List.mem_singleton] at hl
    subst hl
    exact Or.inr (by simp [pairReverse, Occurrence.relabel])

theorem Iso.getElem?_toFun {δ δ' : Interaction ι} (e : Iso δ δ') {n : Nat} {i : ι}
    (h : δ.instances[n]? = some i) : δ'.instances[e.toFun n]? = some i := by
  have hn : n < δ.instances.length := by
    rcases Nat.lt_or_ge n δ.instances.length with hn | hn
    · exact hn
    · rw [List.getElem?_eq_none hn] at h
      cases h
  rw [e.label n hn, h]

theorem single_isomorphic_single {i j : ι} (h : (single i).Isomorphic (single j)) : i = j := by
  obtain ⟨e⟩ := h
  have h₁ := e.getElem?_toFun (n := 0) (i := i) rfl
  have h₀ : e.toFun 0 = 0 := by
    have := e.toFun_lt 0 (by simp)
    simp at this
    omega
  rw [h₀] at h₁
  simpa using h₁.symm

theorem not_pair_isomorphic_single {i j l : ι} {k k' : Nat} :
    ¬ (pair i j k k').Isomorphic (single l) := by
  rintro ⟨e⟩
  have h₀ := e.toFun_lt 0 (by simp)
  have h₁ := e.toFun_lt 1 (by simp)
  have l₀ := e.left_inv 0 (by simp)
  have l₁ := e.left_inv 1 (by simp)
  simp only [single_instances, List.length_singleton] at h₀ h₁
  rw [show e.toFun 0 = 0 by omega] at l₀
  rw [show e.toFun 1 = 0 by omega] at l₁
  omega

theorem pair_isomorphic_pair {i j i' j' : ι} {k k' l l' : Nat}
    (h : (pair i j k k').Isomorphic (pair i' j' l l')) :
    (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  obtain ⟨e⟩ := h
  have h₀ := e.toFun_lt 0 (by simp)
  have h₁ := e.toFun_lt 1 (by simp)
  have l₀ := e.left_inv 0 (by simp)
  have l₁ := e.left_inv 1 (by simp)
  have g₀ := e.getElem?_toFun (n := 0) (i := i) rfl
  have g₁ := e.getElem?_toFun (n := 1) (i := j) rfl
  simp only [pair_instances, List.length_cons, List.length_nil] at h₀ h₁
  rcases (by omega : e.toFun 0 = 0 ∨ e.toFun 0 = 1) with e₀ | e₀ <;>
    rcases (by omega : e.toFun 1 = 0 ∨ e.toFun 1 = 1) with e₁ | e₁
  · rw [e₀] at l₀
    rw [e₁] at l₁
    omega
  · rw [e₀] at g₀
    rw [e₁] at g₁
    simp at g₀ g₁
    exact Or.inl ⟨g₀.symm, g₁.symm⟩
  · rw [e₀] at g₀
    rw [e₁] at g₁
    simp at g₀ g₁
    exact Or.inr ⟨g₀.symm, g₁.symm⟩
  · rw [e₀] at l₀
    rw [e₁] at l₁
    omega

/-! ## Classification -/

section Classification

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι} (p : ι → Nat)

/-- The required literals of every clause occurring in the interaction are at position `p i`:
each of its selected literals with a complementary literal in the programme, which structural
maximality requires (`Completion.Requires`), is at `p i`. -/
def RequiredAt (P : ι → Clause Symbol) (A : Symbol → Prop) (δ : Interaction ι) : Prop :=
  ∀ i ∈ δ.instances, ∀ k a, (P i)[k]? = some (.literal a) → A a.symbol → HasPartner P a →
    k = p i

theorem Admissible.pos_eq_of_mem_endpoints (h : δ.Admissible P A) (hp : RequiredAt p P A δ)
    {o : Occurrence} (ho : o ∈ δ.endpoints) {i : ι} (hi : δ.instances[o.inst]? = some i) :
    o.pos = p i := by
  obtain ⟨a, ha, hA, hpart⟩ := h.hasPartner_of_mem_endpoints ho
  obtain ⟨j, hj, hk⟩ := item_eq_some.1 (literal_eq_some.1 ha)
  rw [hi, Option.some.injEq] at hj
  subst hj
  exact hp i (List.mem_of_getElem? hi) o.pos a hk hA hpart

theorem Admissible.degree_le_one_of_requiredAt (h : δ.Admissible P A) (hp : RequiredAt p P A δ)
    {n : Nat} (hn : n < δ.instances.length) : δ.degree n ≤ 1 := by
  have hi : δ.instances[n]? = some δ.instances[n] := List.getElem?_eq_getElem hn
  refine degree_le_length (ks := [p δ.instances[n]]) h.disjoint fun o ho hon => ?_
  rw [List.mem_singleton]
  exact h.pos_eq_of_mem_endpoints p hp ho (hon ▸ hi)

/-- **Classification.** When the required literals of every clause occurring in an admissible
interaction are at one position, the interaction is one instance with no link, or it is
isomorphic to two instances linked at those positions, whose literals there are complementary. -/
theorem Admissible.single_or_pair (h : δ.Admissible P A) (hp : RequiredAt p P A δ) :
    (∃ i, δ = single i) ∨
      ∃ i j a b, δ.Isomorphic (pair i j (p i) (p j)) ∧ (P i)[p i]? = some (.literal a) ∧
        (P j)[p j]? = some (.literal b) ∧ A a.symbol ∧ a.Complementary b := by
  have hdeg := fun n hn => h.degree_le_one_of_requiredAt p hp (n := n) hn
  rcases h.shape_of_degree_le_one hdeg with ⟨hlen, hlinks⟩ | ⟨hlen, l, hlinks, hends⟩
  · left
    obtain ⟨insts, links⟩ := δ
    simp only at hlen hlinks
    subst hlinks
    match insts, hlen with
    | [i], _ => exact ⟨i, rfl⟩
  · right
    have hl : l ∈ δ.links := by rw [hlinks]; exact List.mem_singleton_self l
    obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
    have e₁ : l.1 ∈ δ.endpoints := mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩
    have e₂ : l.2 ∈ δ.endpoints := mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩
    obtain ⟨insts, links⟩ := δ
    simp only at hlen hlinks hl ha hb e₁ e₂ hp h
    subst hlinks
    match insts, hlen with
    | [i, j], _ =>
      obtain ⟨⟨n₁, k₁⟩, ⟨n₂, k₂⟩⟩ := l
      simp only at hends
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hk₁ := h.pos_eq_of_mem_endpoints p hp e₁ (i := i) rfl
        have hk₂ := h.pos_eq_of_mem_endpoints p hp e₂ (i := j) rfl
        simp only at hk₁ hk₂
        subst hk₁ hk₂
        obtain ⟨x, hx, hxa⟩ := item_eq_some.1 (literal_eq_some.1 ha)
        obtain ⟨y, hy, hyb⟩ := item_eq_some.1 (literal_eq_some.1 hb)
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy
        subst hx hy
        exact ⟨i, j, a, b, ⟨Iso.refl _⟩, hxa, hyb, hA, hab⟩
      · have hk₁ := h.pos_eq_of_mem_endpoints p hp e₁ (i := j) rfl
        have hk₂ := h.pos_eq_of_mem_endpoints p hp e₂ (i := i) rfl
        simp only at hk₁ hk₂
        subst hk₁ hk₂
        obtain ⟨x, hx, hxa⟩ := item_eq_some.1 (literal_eq_some.1 ha)
        obtain ⟨y, hy, hyb⟩ := item_eq_some.1 (literal_eq_some.1 hb)
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy
        subst hx hy
        exact ⟨i, j, b, a, ⟨pairReverseIso i j (p i) (p j)⟩, hyb, hxa, hab.2.1 ▸ hA, hab.symm⟩

end Classification

/-! ## Clauses without variables -/

section Ground

variable {P : ι → Clause Symbol}

/-- When no substitution changes the clauses of a programme, the resolvent with any substitution
is the same. -/
theorem resolventWith_eq_of_ground (hg : ∀ i ρ, (P i).subst ρ = P i) (δ : Interaction ι)
    (μ ν : Nat → Term Symbol) : δ.resolventWith P μ = δ.resolventWith P ν := by
  have hitem : ∀ o x, δ.item P o = some x → ∀ (f : Nat → Nat) (μ : Nat → Term Symbol),
      (x.rename f).subst μ = x := by
    intro o x hx f μ
    obtain ⟨i, -, hk⟩ := item_eq_some.1 hx
    have hmem := List.mem_of_getElem? hk
    rw [Item.rename, Item.subst_comp]
    exact eq_of_map_eq_self (hg i _) x hmem
  unfold resolventWith
  congr 1
  funext o
  cases hx : δ.item P o with
  | none => rfl
  | some x =>
    simp only [Option.map_some, hitem o x hx]

/-- When no substitution changes the clauses of a programme, the resolvent of an interaction is its
unlinked items, renamed by nothing: no unifier needs computing. -/
theorem resolvent_eq_of_ground [DecidableEq Symbol] (hg : ∀ i ρ, (P i).subst ρ = P i)
    (δ : Interaction ι) : δ.resolvent P = δ.resolventWith P Term.var :=
  resolventWith_eq_of_ground hg δ _ _

end Ground

/-! ## Changing the selected symbols -/

/-- **Selections that agree on the literals.** Two selections of symbols that agree on the symbol of
every literal of a programme accept the same interactions, under any completion. -/
theorem accepted_iff_of_symbols {P : ι → Clause Symbol} {A A' : Symbol → Prop}
    (h : ∀ i (k : Nat) (a : Literal Symbol), (P i)[k]? = some (Item.literal a) →
      (A a.symbol ↔ A' a.symbol))
    (c : Completion) (δ : Interaction ι) : δ.Accepted P A c ↔ δ.Accepted P A' c := by
  have hlit : ∀ {o : Occurrence} {a : Literal Symbol}, δ.literal P o = some a →
      (A a.symbol ↔ A' a.symbol) := fun ho => by
    obtain ⟨i, -, hk⟩ := item_eq_some.1 (literal_eq_some.1 ho)
    exact h i _ _ hk
  have hreq : ∀ {o : Occurrence} {a : Literal Symbol}, δ.literal P o = some a →
      (c.Requires P A a ↔ c.Requires P A' a) := fun ho => by
    cases c with
    | all => exact Iff.rfl
    | closed => exact hlit ho
    | maximal => exact and_congr_left' (hlit ho)
  have hadm : ∀ {B B' : Symbol → Prop},
      (∀ {o : Occurrence} {a : Literal Symbol}, δ.literal P o = some a → B a.symbol → B' a.symbol) →
      δ.Admissible P B → δ.Admissible P B' := fun hBB' hδ =>
    { hδ with
      complementary := fun l hl => by
        obtain ⟨a, b, ha, hb, hB, hab⟩ := hδ.complementary l hl
        exact ⟨a, b, ha, hb, hBB' ha hB, hab⟩ }
  exact ⟨fun hδ => ⟨hadm (fun ho => (hlit ho).1) hδ.admissible, hδ.solvable,
      fun o a ho hr => hδ.complete o a ho ((hreq ho).2 hr)⟩,
    fun hδ => ⟨hadm (fun ho => (hlit ho).2) hδ.admissible, hδ.solvable,
      fun o a ho hr => hδ.complete o a ho ((hreq ho).1 hr)⟩⟩

end Interaction

namespace Execution

/-! ## Listings -/

/-- A listing of the classes of an execution by a type `K`: one accepted interaction for each
element of `K`, pairwise not isomorphic, and every accepted interaction isomorphic to one of them.
-/
structure Listing (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion) (K : Type w) where
  classes : K → Interaction ι
  accepted : ∀ k, (classes k).Accepted P A c
  distinct : ∀ k k', (classes k).Isomorphic (classes k') → k = k'
  exhaustive : ∀ δ : Interaction ι, δ.Accepted P A c → ∃ k, δ.Isomorphic (classes k)

/-- The resolvents of an execution are, up to variants, the clauses of `rs`: the resolvent of each
accepted interaction is a variant of a clause of `rs`, and each clause of `rs` is a variant of the
resolvent of an accepted interaction. This is the execution read as a set. -/
def ResolventsAre [DecidableEq Symbol] (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion)
    (rs : List (Clause Symbol)) : Prop :=
  (∀ δ : Interaction ι, δ.Accepted P A c → ∃ r ∈ rs, Clause.Variant (δ.resolvent P) r) ∧
    ∀ r ∈ rs, ∃ δ : Interaction ι, δ.Accepted P A c ∧ Clause.Variant (δ.resolvent P) r

theorem ResolventsAre.oneResolvent [DecidableEq Symbol] {P : ι → Clause Symbol}
    {A : Symbol → Prop} {c : Completion} {r : Clause Symbol} (h : ResolventsAre P A c [r]) :
    OneResolvent P A c := by
  obtain ⟨δ, hδ, hv⟩ := h.2 r (List.mem_singleton_self r)
  refine ⟨δ, hδ, fun δ' hδ' => ?_⟩
  obtain ⟨r', hr', hv'⟩ := h.1 δ' hδ'
  rw [List.mem_singleton] at hr'
  subst hr'
  exact hv'.trans hv.symm

namespace Listing

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion} {K : Type w}
  (L : Listing P A c K)

/-- The class of the interaction listed at `k`. -/
def mkClass (k : K) : Execution P A c :=
  Execution.mk P A c (L.classes k) (L.accepted k)

theorem mkClass_injective : Function.Injective L.mkClass := fun k k' h =>
  L.distinct k k' ((mk_eq_mk_iff (L.accepted k) (L.accepted k')).1 h)

theorem mkClass_surjective : Function.Surjective L.mkClass := by
  intro κ
  induction κ using Quotient.inductionOn with
  | h δ =>
    obtain ⟨k, hk⟩ := L.exhaustive δ.1 δ.2
    exact ⟨k, Quotient.sound hk.symm⟩

/-- The index of a class in the listing. -/
noncomputable def classOf (κ : Execution P A c) : K :=
  Classical.choose (L.mkClass_surjective κ)

theorem mkClass_classOf (κ : Execution P A c) : L.mkClass (L.classOf κ) = κ :=
  Classical.choose_spec (L.mkClass_surjective κ)

theorem classOf_mkClass (k : K) : L.classOf (L.mkClass k) = k :=
  L.mkClass_injective (L.mkClass_classOf _)

theorem resolvent_mkClass [DecidableEq Symbol] (k : K) :
    Clause.Variant (resolvent P A c (L.mkClass k)) ((L.classes k).resolvent P) :=
  resolvent_mk_variant (L.accepted k)

include L in
/-- Finitely many listed classes. -/
theorem finiteClasses (ks : List K) (hks : ∀ k, k ∈ ks) : FiniteClasses P A c :=
  ⟨ks.map L.classes, fun δ hδ =>
    let ⟨k, hk⟩ := L.exhaustive δ hδ
    ⟨_, List.mem_map_of_mem (hks k), hk⟩⟩

include L in
/-- One listed class. -/
theorem oneClass (k₀ : K) (h : ∀ k, k = k₀) : OneClass P A c :=
  ⟨L.classes k₀, L.accepted k₀, fun δ hδ =>
    let ⟨k, hk⟩ := L.exhaustive δ hδ
    (h k ▸ hk).symm⟩

include L in
/-- Two different listed classes. -/
theorem not_oneClass {k k' : K} (hne : k ≠ k') : ¬ OneClass P A c := by
  rintro ⟨δ, -, hall⟩
  exact hne (L.distinct k k' ((hall _ (L.accepted k)).symm.trans (hall _ (L.accepted k'))))

/-- The execution read as a set: each listed class has a resolvent that is a variant of a clause of
`rs`, and each clause of `rs` is a variant of the resolvent of a listed class. -/
theorem resolventsAre [DecidableEq Symbol] (rs : List (Clause Symbol))
    (h₁ : ∀ k, ∃ r ∈ rs, Clause.Variant ((L.classes k).resolvent P) r)
    (h₂ : ∀ r ∈ rs, ∃ k, Clause.Variant ((L.classes k).resolvent P) r) :
    ResolventsAre P A c rs := by
  refine ⟨fun δ hδ => ?_, fun r hr => ?_⟩
  · obtain ⟨k, ⟨e⟩⟩ := L.exhaustive δ hδ
    obtain ⟨r, hr, hv⟩ := h₁ k
    exact ⟨r, hr, (e.resolvent_variant P).trans hv⟩
  · obtain ⟨k, hk⟩ := h₂ r hr
    exact ⟨L.classes k, L.accepted k, hk⟩

end Listing

/-- On sets, one resolvent: every listed class has a resolvent that is a variant of the resolvent of
the class listed at `k₀`. -/
theorem Listing.oneResolvent [DecidableEq Symbol] {P : ι → Clause Symbol} {A : Symbol → Prop}
    {c : Completion} {K : Type w} (L : Listing P A c K) (k₀ : K)
    (hr : ∀ k, Clause.Variant ((L.classes k).resolvent P) ((L.classes k₀).resolvent P)) :
    OneResolvent P A c := by
  refine ⟨L.classes k₀, L.accepted k₀, fun δ hδ => ?_⟩
  obtain ⟨k, ⟨e⟩⟩ := L.exhaustive δ hδ
  exact (e.resolvent_variant P).trans (hr k)

/-- A listing carries along a correspondence of executions. -/
def Listing.transfer [DecidableEq Symbol] {ι' : Type u'} {P : ι → Clause Symbol}
    {Q : ι' → Clause Symbol} {A : Symbol → Prop} {c : Completion} {K : Type w}
    (L : Listing Q A c K) (C : Correspondence P Q A c) : Listing P A c K where
  classes k := C.invFun (L.classes k)
  accepted k := C.accepted_invFun _ (L.accepted k)
  distinct k k' h := by
    refine L.distinct k k' ?_
    have h' := C.isomorphic_toFun _ _ (C.accepted_invFun _ (L.accepted k))
      (C.accepted_invFun _ (L.accepted k')) h
    exact (C.toFun_invFun _ (L.accepted k)).symm.trans (h'.trans (C.toFun_invFun _ (L.accepted k')))
  exhaustive δ hδ := by
    obtain ⟨k, hk⟩ := L.exhaustive _ (C.accepted_toFun δ hδ)
    refine ⟨k, (C.invFun_toFun δ hδ).symm.trans ?_⟩
    exact C.isomorphic_invFun _ _ (C.accepted_toFun δ hδ) (L.accepted k) hk

theorem Listing.resolvent_transfer [DecidableEq Symbol] {ι' : Type u'} {P : ι → Clause Symbol}
    {Q : ι' → Clause Symbol} {A : Symbol → Prop} {c : Completion} {K : Type w}
    (L : Listing Q A c K) (C : Correspondence P Q A c) (k : K) :
    Clause.Variant (((L.transfer C).classes k).resolvent P) ((L.classes k).resolvent Q) :=
  C.resolvent_invFun _ (L.accepted k)

/-- **Changing the selection and the completion.** A listing for one selection and completion is
one for another that accepts the same interactions. -/
def Listing.change {P : ι → Clause Symbol} {A A' : Symbol → Prop} {c c' : Completion} {K : Type w}
    (L : Listing P A c K) (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A' c') :
    Listing P A' c' K where
  classes := L.classes
  accepted k := (h _).1 (L.accepted k)
  distinct := L.distinct
  exhaustive δ hδ := L.exhaustive δ ((h δ).2 hδ)

/-- The resolvents stay the same under a change of selection and completion that accepts the same
interactions. -/
theorem ResolventsAre.change [DecidableEq Symbol] {P : ι → Clause Symbol} {A A' : Symbol → Prop}
    {c c' : Completion} {rs : List (Clause Symbol)} (hr : ResolventsAre P A c rs)
    (h : ∀ δ : Interaction ι, δ.Accepted P A c ↔ δ.Accepted P A' c') : ResolventsAre P A' c' rs :=
  ⟨fun δ hδ => hr.1 δ ((h δ).2 hδ), fun r hr' => by
    obtain ⟨δ, hδ, hv⟩ := hr.2 r hr'
    exact ⟨δ, (h δ).1 hδ, hv⟩⟩

/-! ## The two readings

The readings are those of `Execution/Readings.lean`: the same resolvents
(`Execution.SameResolvents`, the paper's `≃_E`) and the same counts (`Execution.SameCounts`, `≃_#`).
-/

/-- Two listings whose classes correspond, with variant resolvents, give the same counts. -/
theorem Listing.sameCounts [DecidableEq Symbol] {ι' : Type u'} {P : ι → Clause Symbol}
    {A : Symbol → Prop} {c : Completion} {P' : ι' → Clause Symbol} {A' : Symbol → Prop}
    {c' : Completion} {K : Type w} {K' : Type w} (L : Listing P A c K) (L' : Listing P' A' c' K')
    (g : K → K') (g' : K' → K) (hg'g : ∀ k, g' (g k) = k) (hgg' : ∀ k', g (g' k') = k')
    (hres : ∀ k, Clause.Variant ((L'.classes (g k)).resolvent P') ((L.classes k).resolvent P)) :
    SameCounts P A c P' A' c' := by
  refine sameCounts_iff_exists_bijective.2
    ⟨fun κ => L'.mkClass (g (L.classOf κ)), fun κ κ' h => ?_, fun κ' => ?_, fun κ => ?_⟩
  · have h' := congrArg (fun κ => g' (L'.classOf κ)) h
    simp only [L'.classOf_mkClass, hg'g] at h'
    rw [← L.mkClass_classOf κ, ← L.mkClass_classOf κ', h']
  · refine ⟨L.mkClass (g' (L'.classOf κ')), ?_⟩
    simp only [L.classOf_mkClass, hgg', L'.mkClass_classOf]
  · have h₁ := L'.resolvent_mkClass (g (L.classOf κ))
    have h₂ := L.resolvent_mkClass (L.classOf κ)
    rw [L.mkClass_classOf] at h₂
    exact (h₁.trans ((hres _).trans h₂.symm)).symm

/-- Two listings with no injection between their index types give different counts. -/
theorem Listing.not_sameCounts [DecidableEq Symbol] {ι' : Type u'} {P : ι → Clause Symbol}
    {A : Symbol → Prop} {c : Completion} {P' : ι' → Clause Symbol} {A' : Symbol → Prop}
    {c' : Completion} {K : Type w} {K' : Type w} (L : Listing P A c K) (L' : Listing P' A' c' K')
    (h : ∀ g : K → K', ¬ Function.Injective g) : ¬ SameCounts P A c P' A' c' := by
  intro hs
  obtain ⟨F, hF, -, -⟩ := sameCounts_iff_exists_bijective.1 hs
  refine h (fun k => L'.classOf (F (L.mkClass k))) fun k k' hk => ?_
  have h' := congrArg L'.mkClass hk
  simp only [L'.mkClass_classOf] at h'
  exact L.mkClass_injective (hF h')

/-- The resolvents carry along a correspondence of executions. -/
theorem Correspondence.resolventsAre [DecidableEq Symbol] {ι' : Type u'} {P : ι → Clause Symbol}
    {Q : ι' → Clause Symbol} {A : Symbol → Prop} {c : Completion} {rs : List (Clause Symbol)}
    (C : Correspondence P Q A c) (h : ResolventsAre Q A c rs) : ResolventsAre P A c rs := by
  refine ⟨fun δ hδ => ?_, fun r hr => ?_⟩
  · obtain ⟨r, hr, hv⟩ := h.1 _ (C.accepted_toFun δ hδ)
    exact ⟨r, hr, (C.resolvent_toFun δ hδ).symm.trans hv⟩
  · obtain ⟨δ, hδ, hv⟩ := h.2 r hr
    exact ⟨C.invFun δ, C.accepted_invFun δ hδ, (C.resolvent_invFun δ hδ).trans hv⟩

/-- Two executions whose resolvents are, up to variants, the clauses of one list have the same
resolvents. -/
theorem ResolventsAre.sameResolvents [DecidableEq Symbol] {ι' : Type u'} {P : ι → Clause Symbol}
    {A : Symbol → Prop} {c : Completion} {P' : ι' → Clause Symbol} {A' : Symbol → Prop}
    {c' : Completion} {rs : List (Clause Symbol)} (h : ResolventsAre P A c rs)
    (h' : ResolventsAre P' A' c' rs) : SameResolvents P A c P' A' c' := by
  refine sameResolvents_iff.2 ⟨fun δ hδ => ?_, fun δ' hδ' => ?_⟩
  · obtain ⟨r, hr, hv⟩ := h.1 δ hδ
    obtain ⟨δ', hδ', hv'⟩ := h'.2 r hr
    exact ⟨δ', hδ', hv.trans hv'.symm⟩
  · obtain ⟨r, hr, hv⟩ := h'.1 δ' hδ'
    obtain ⟨δ, hδ, hv'⟩ := h.2 r hr
    exact ⟨δ, hδ, hv.trans hv'.symm⟩

/-- Two programmes that correspond have the same counts. -/
theorem Correspondence.sameCounts [DecidableEq Symbol] {ι' : Type u'} {P : ι → Clause Symbol}
    {Q : ι' → Clause Symbol} {A : Symbol → Prop} {c : Completion} (C : Correspondence P Q A c) :
    SameCounts P A c Q A c :=
  sameCounts_iff_exists_bijective.2 ⟨C.execution, C.execution_injective, C.execution_surjective,
    fun κ => (C.resolvent_execution κ).symm⟩

/-- Two programmes that correspond have the same resolvents. -/
theorem Correspondence.sameResolvents [DecidableEq Symbol] {ι' : Type u'}
    {P : ι → Clause Symbol} {Q : ι' → Clause Symbol} {A : Symbol → Prop} {c : Completion}
    (C : Correspondence P Q A c) : SameResolvents P A c Q A c :=
  sameResolvents_iff.2
    ⟨fun δ hδ => ⟨C.toFun δ, C.accepted_toFun δ hδ, (C.resolvent_toFun δ hδ).symm⟩,
      fun δ' hδ' => ⟨C.invFun δ', C.accepted_invFun δ' hδ', (C.resolvent_invFun δ' hδ').symm⟩⟩

/-! ## Staging -/

/-- **Staged programmes made explicit.** Take the staged programme of `Staging/Staging.lean`
with the representatives that the execution of `Ψ` fixes: the clauses of `P'`, next to the
resolvent of each class of `Ψ`. Given a listing of the classes of `Ψ`, and for each listed class a
variant `r k` of its resolvent, the staged programme corresponds to the explicit programme
`Sum.elim P' r`, for any selection and completion of the second stage. -/
noncomputable def Listing.stagedCorrespondence [DecidableEq Symbol] {ι' : Type u'}
    {Ψ : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion} {K : Type w}
    (L : Listing Ψ A c K) (P' : ι' → Clause Symbol) (r : K → Clause Symbol)
    (hr : ∀ k, Clause.Variant ((L.classes k).resolvent Ψ) (r k)) (A' : Symbol → Prop)
    (c' : Completion) :
    Correspondence (Staging.staged P' Ψ (rep Ψ A c)) (Sum.elim P' r) A' c' :=
  Correspondence.reindexVariant (Sum.map id L.classOf) (Sum.map id L.mkClass)
    (fun x => by cases x <;> simp [Listing.mkClass_classOf])
    (fun x => by cases x <;> simp [Listing.classOf_mkClass])
    (fun x => by
      cases x with
      | inl i => exact Clause.Variant.refl _
      | inr κ =>
        have h := L.resolvent_mkClass (L.classOf κ)
        rw [L.mkClass_classOf] at h
        exact h.trans (hr _))
    A' c'

end Execution

/-! ## The symbols of the examples -/

namespace Examples

/-- The symbols of the examples. Every literal has the constant `nil` as its argument, so that a
literal with symbol `s` stands for the paper's nullary colour `s`; the other symbols are the
paper's colours and constants. -/
inductive Sym where
  | nil
  | a
  | b
  | b'
  | c
  | d
  | e
  | p
  deriving DecidableEq, Repr

/-- The literal with sign `σ` and symbol `s`, whose argument is `nil`. -/
def lit (σ : Sign) (s : Sym) : Literal Sym :=
  ⟨σ, s, .symbol .nil⟩

/-- The literal `+s`. -/
def pos (s : Sym) : Item Sym :=
  .literal (lit .pos s)

/-- The literal `−s`. -/
def neg (s : Sym) : Item Sym :=
  .literal (lit .neg s)

/-- The constant `s`, as a term of a clause. -/
def const (s : Sym) : Item Sym :=
  .term (.symbol s)

/-- Two literals of the examples are complementary exactly when their signs differ and their
symbols agree. -/
theorem lit_complementary_iff {σ σ' : Sign} {s s' : Sym} :
    (lit σ s).Complementary (lit σ' s') ↔ σ ≠ σ' ∧ s = s' :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Term.var, Term.var, rfl⟩⟩

/-- Every symbol is selected. -/
def all : Sym → Prop :=
  fun _ => True

/-- The literals of a programme have no partner when no two literals of a list `ls`, which
contains every literal of the programme, have opposite signs and the same symbol. -/
theorem no_partner {ι : Type u} {P : ι → Clause Sym} (ls : List (Literal Sym))
    (hls : ∀ i, ∀ b ∈ (P i).filterMap Item.literal?, b ∈ ls)
    (h : ∀ a ∈ ls, ∀ b ∈ ls, ¬ (a.sign ≠ b.sign ∧ a.symbol = b.symbol)) {i : ι} {k : Nat}
    {a : Literal Sym} (hk : (P i)[k]? = some (.literal a)) : ¬ HasPartner P a := by
  rintro ⟨j, k', b, hk', hab⟩
  have ha : a ∈ ls := hls i a (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hk, rfl⟩)
  have hb : b ∈ ls := hls j b (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hk', rfl⟩)
  exact h a ha b hb ⟨hab.1, hab.2.1⟩

/-- When no literal has a partner, no literal is required: `RequiredAt` holds at any positions. -/
theorem requiredAt_of_no_partner {ι : Type u} {P : ι → Clause Sym} {A : Sym → Prop}
    {δ : Interaction ι} (p : ι → Nat)
    (h : ∀ i (k : Nat) (a : Literal Sym), (P i)[k]? = some (Item.literal a) → ¬ HasPartner P a) :
    Interaction.RequiredAt p P A δ :=
  fun i _ k a hk _ hpart => absurd hpart (h i k a hk)

/-- **Programmes without partners.** When no literal has a partner, the classes are the clauses
alone, one for each index. -/
def lonelyListing {ι : Type u} {P : ι → Clause Sym} {A : Sym → Prop}
    (h : ∀ i (k : Nat) (a : Literal Sym), (P i)[k]? = some (Item.literal a) → ¬ HasPartner P a) :
    Execution.Listing P A .maximal ι where
  classes i := Interaction.single i
  accepted _ := Interaction.single_accepted fun _ _ hk hreq => h _ _ _ hk hreq.2
  distinct _ _ e := Interaction.single_isomorphic_single e
  exhaustive δ hδ := by
    rcases hδ.admissible.single_or_pair (fun _ => 0) (requiredAt_of_no_partner _ h) with
      ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
    · exact ⟨i, ⟨Interaction.Iso.refl _⟩⟩
    · exact absurd ⟨j, _, b, hb, hab⟩ (h _ _ _ ha)

/-- A literal has no complementary literal in a programme when no literal of the list `ls`, which
contains every literal of the programme, has the other sign and the same symbol. Both conditions
can be checked by `decide`. -/
theorem not_hasPartner {ι : Type u} {P : ι → Clause Sym} {a : Literal Sym}
    (ls : List (Literal Sym)) (hls : ∀ i, ∀ b ∈ (P i).filterMap Item.literal?, b ∈ ls)
    (h : ∀ b ∈ ls, ¬ (a.sign ≠ b.sign ∧ a.symbol = b.symbol)) : ¬ HasPartner P a := by
  rintro ⟨i, k, b, hk, hab⟩
  have hb : b ∈ (P i).filterMap Item.literal? :=
    List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hk, rfl⟩
  exact h b (hls i b hb) ⟨hab.1, hab.2.1⟩

end Examples

end TranscendentalSyntax
