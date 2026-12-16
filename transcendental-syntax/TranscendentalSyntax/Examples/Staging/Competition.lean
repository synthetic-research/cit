import TranscendentalSyntax.Examples.Staging.Consumption

/-!
# Competition

Every symbol is selected, and the completion is structural maximality. A literal with partners on
both sides of a union may link to either side in the union, while executing one side first commits
it to its partners there.

* **On counts** (the right bracketing of the triple `𝒜' = ([−c] + [+c], [+c] + [−c], ∅)`). The
  union `[−c] + [+c] + [+c] + [−c]` has four classes, one for each pairing of a `+c` with a `−c`,
  all with resolvent `[]` (`OnCounts.Union.listing`). `[+c] + [−c]` executes first to one class
  with resolvent `[]` (`Examples.Pair.listing`), and the staged programme corresponds to the
  explicit programme `[−c] + [+c] + []` (`OnCounts.Staged.staged`), which has two classes, both with
  resolvent `[]` (`OnCounts.Staged.listing`). So the direct and the staged execution are equal on
  sets and not on counts (`OnCounts.sameResolvents`, `OnCounts.not_sameCounts`). The left bracketing
  executes the union first, then nothing: its staged programme corresponds to four empty clauses
  (`OnCounts.LeftStaged.staged`), with four classes (`OnCounts.LeftStaged.listing`), so the two
  bracketings differ on counts and associativity fails (`OnCounts.bracketings_differ`).
* **On sets.** With `Ψ = [+c, d] + [−c]` and `Ψ' = [−c, a] + [+c]`, the union has four classes,
  with resolvents `[d]`, `[d, a]`, `[]` and `[a]` (`OnSets.Union.listing`,
  `OnSets.Union.resolventsAre`).
  `Ψ` executes first to one class with resolvent `[d]` (`OnSets.First.listing`), and the staged
  programme corresponds to `[−c, a] + [+c] + [d]` (`OnSets.Staged.staged`), with two classes, with
  resolvents `[a]` and `[d]` (`OnSets.Staged.listing`, `OnSets.Staged.resolventsAre`). The direct
  and the staged execution differ on sets (`OnSets.not_sameResolvents`).

The theorems compare the direct and the staged programmes of `Staging/Staging.lean`
(`Staging.direct`, and `Staging.staged` with the representatives the execution of the first stage
fixes). The direct programme is the union up to the order of its clauses (`OnCounts.direct`,
`OnSets.direct`). Equal on sets is `Execution.SameResolvents` and equal on counts is
`Execution.SameCounts`, the two readings of `Execution/Readings.lean`.

Sources. The paper's Example 3.4 (`ex:competition`), items (1) and (2), which are also the first
two rows of Table `tab:irredundance` (Proposition `prop:irredundance`, the rows where (Sep) fails);
the triple `𝒜'` is item F10. The paper states item (1) as "The union has four classes, one for each
pairing of a `+c` with a `−c`, all with entry `[ ]`. Since `Ex(Ψ) = [ ]`, the staged execution has
two classes, `[ ]` and the pair inside `Ψ'`. So `U ≃_E S` but `U ≄_# S`", and item (2) as
"`Ex(Ψ) = [d]`, `S = {[d], [a]}`, and `U = {[ ], [d], [a], [d, a]}`, one entry for each pairing".
Uncoloured constants are terms of the clauses.
-/

namespace TranscendentalSyntax

namespace Examples

open Interaction Execution

namespace Competition

/-- No function from a type with three different elements to a type whose elements are among two
is injective. -/
theorem not_injective_of_three {α β : Type} (g : α → β) {a₁ a₂ a₃ : α} (h₁₂ : a₁ ≠ a₂)
    (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (hβ : ∀ x y z : β, x = y ∨ x = z ∨ y = z) :
    ¬ Function.Injective g := by
  intro hg
  rcases hβ (g a₁) (g a₂) (g a₃) with h | h | h
  · exact h₁₂ (hg h)
  · exact h₁₃ (hg h)
  · exact h₂₃ (hg h)

namespace OnCounts

namespace Union

/-- `[−c] + [+c] + [+c] + [−c]`. -/
inductive Idx where
  | n₁
  | p₁
  | p₂
  | n₂
  deriving DecidableEq, Repr

/-- The union of the triple `𝒜'`. -/
def P : Idx → Clause Sym
  | .n₁ => [neg .c]
  | .p₁ => [pos .c]
  | .p₂ => [pos .c]
  | .n₂ => [neg .c]

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem linkableAt (δ : Interaction Idx) : LinkableAt (fun _ => 0) P all δ := by
  intro i _ k a hk _ _
  cases k with
  | zero => rfl
  | succ k => cases i <;> simp [P] at hk

/-- The four classes: each `+c` linked to each `−c`. -/
inductive Cls where
  | p₁n₁
  | p₁n₂
  | p₂n₁
  | p₂n₂
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction Idx
  | .p₁n₁ => pair .p₁ .n₁ 0 0
  | .p₁n₂ => pair .p₁ .n₂ 0 0
  | .p₂n₁ => pair .p₂ .n₁ 0 0
  | .p₂n₂ => pair .p₂ .n₂ 0 0

theorem accepted_pair {i j : Idx} (hi : P i = [pos .c]) (hj : P j = [neg .c]) :
    (pair i j 0 0).Accepted P all .maximal :=
  ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) (by rw [hi]; rfl) (by rw [hj]; rfl)
      trivial (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    pair_solvable (a := lit .pos .c) (b := lit .neg .c) (by rw [hi]; rfl) (by rw [hj]; rfl)
      Term.var rfl,
    pair_complete
      (fun k₀ _ hk _ => by
        cases k₀ with
        | zero => rfl
        | succ k =>
          rw [hi] at hk
          simp at hk)
      (fun k₀ _ hk _ => by
        cases k₀ with
        | zero => rfl
        | succ k =>
          rw [hj] at hk
          simp at hk)⟩

theorem accepted (k : Cls) : (classes k).Accepted P all .maximal := by
  cases k <;> exact accepted_pair rfl rfl

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair _ (linkableAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · exfalso
    cases i
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.p₁) (k := 0) rfl) h
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.n₁) (k := 0) rfl) h
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.n₁) (k := 0) rfl) h
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.p₁) (k := 0) rfl) h
  · cases i <;> cases j <;> simp [P, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab <;>
      first
      | exact ⟨.p₁n₁, hiso⟩
      | exact ⟨.p₁n₂, hiso⟩
      | exact ⟨.p₂n₁, hiso⟩
      | exact ⟨.p₂n₂, hiso⟩
      | exact ⟨.p₁n₁, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
      | exact ⟨.p₁n₂, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
      | exact ⟨.p₂n₁, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
      | exact ⟨.p₂n₂, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k' <;>
    first
    | rfl
    | (exfalso; rcases pair_isomorphic_pair h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases h₁ <;> cases h₂)

/-- **Four classes**, all with resolvent `[]`. -/
def listing : Listing P all .maximal Cls :=
  ⟨classes, accepted, distinct, exhaustive⟩

theorem resolvent (k : Cls) : (classes k).resolvent P = [] := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

theorem resolventsAre : ResolventsAre P all .maximal [[]] :=
  listing.resolventsAre [[]]
    (fun k => ⟨[], List.mem_singleton_self _, by
      show Clause.Variant ((classes k).resolvent P) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => ⟨.p₁n₁, by
      rw [List.mem_singleton] at hr
      subst hr
      show Clause.Variant ((classes .p₁n₁).resolvent P) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)

end Union

namespace Staged

/-- The explicit staged programme `[−c] + [+c] + []`: the first programme of the triple, then one
clause for the class of `[+c] + [−c]`. -/
def Q : Pair.Idx ⊕ Unit → Clause Sym :=
  Sum.elim Pair.P (fun _ => [])

/-- The staged programme of the right bracketing, `[+c] + [−c]` next to the execution of
`[+c] + [−c]`, corresponds to `Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged Pair.P Pair.P (rep Pair.P all .maximal)) Q all .maximal :=
  Pair.listing.stagedCorrespondence Pair.P (fun _ => [])
    (fun _ => by
      show Clause.Variant ((pair Pair.Idx.x Pair.Idx.y 0 0).resolvent Pair.P) []
      rw [Pair.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

theorem ground (i : Pair.Idx ⊕ Unit) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i with
  | inl i => cases i <;> rfl
  | inr u => rfl

theorem linkableAt (δ : Interaction (Pair.Idx ⊕ Unit)) : LinkableAt (fun _ => 0) Q all δ := by
  intro i _ k a hk _ _
  cases k with
  | zero => rfl
  | succ k =>
    cases i with
    | inl i => cases i <;> simp [Q, Pair.P] at hk
    | inr u => simp [Q] at hk

/-- The two classes: the pair inside the first programme, and the empty clause alone. -/
inductive Cls where
  | link
  | empty
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction (Pair.Idx ⊕ Unit)
  | .link => pair (.inl .x) (.inl .y) 0 0
  | .empty => single (.inr ())

theorem accepted (k : Cls) : (classes k).Accepted Q all .maximal := by
  cases k
  · exact ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl rfl trivial
        (lit_complementary_iff.2 ⟨by decide, rfl⟩),
      pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl rfl Term.var rfl,
      pair_complete
        (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [Q, Pair.P] at hk)
        (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [Q, Pair.P] at hk)⟩
  · exact single_accepted fun k _ hk _ => by simp [Q] at hk

theorem exhaustive (δ : Interaction (Pair.Idx ⊕ Unit)) (h : δ.Accepted Q all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair _ (linkableAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · cases i with
    | inl i =>
      exfalso
      cases i
      · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
          (j := Sum.inl Pair.Idx.y) (k := 0) rfl) h
      · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
          (j := Sum.inl Pair.Idx.x) (k := 0) rfl) h
    | inr u => exact ⟨.empty, ⟨Iso.refl _⟩⟩
  · rcases i with i | u <;> rcases j with j | u'
    · cases i <;> cases j <;> simp [Q, Pair.P, pos, neg] at ha hb <;> subst ha hb <;>
        simp [lit_complementary_iff] at hab <;>
        first
        | exact ⟨.link, hiso⟩
        | exact ⟨.link, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
    · simp [Q] at hb
    · simp [Q] at ha
    · simp [Q] at ha

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k' <;>
    first
    | rfl
    | exact absurd h not_pair_isomorphic_single
    | exact absurd h.symm not_pair_isomorphic_single

/-- **Two classes**, both with resolvent `[]`. -/
def listing : Listing Q all .maximal Cls :=
  ⟨classes, accepted, distinct, exhaustive⟩

theorem resolvent (k : Cls) : (classes k).resolvent Q = [] := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

theorem resolventsAre : ResolventsAre Q all .maximal [[]] :=
  listing.resolventsAre [[]]
    (fun k => ⟨[], List.mem_singleton_self _, by
      show Clause.Variant ((classes k).resolvent Q) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => ⟨.empty, by
      rw [List.mem_singleton] at hr
      subst hr
      show Clause.Variant ((classes .empty).resolvent Q) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)

end Staged

/-- The direct programme, `[+c] + [−c]` next to `[+c] + [−c]`, is the union, up to the order of
its clauses. -/
def direct : Correspondence (Staging.direct Pair.P Pair.P) Union.P all .maximal :=
  Correspondence.reindex
    (fun | .inl .x => .p₁ | .inl .y => .n₁ | .inr .x => .p₂ | .inr .y => .n₂)
    (fun | .p₁ => .inl .x | .n₁ => .inl .y | .p₂ => .inr .x | .n₂ => .inr .y)
    (fun i => by rcases i with i | i <;> cases i <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by rcases i with i | i <;> cases i <;> rfl)
    all .maximal

/-- **Equal on sets**: the direct and the staged programme both have the resolvents `{[]}`. -/
theorem sameResolvents :
    SameResolvents (Staging.direct Pair.P Pair.P) all .maximal
      (Staging.staged Pair.P Pair.P (rep Pair.P all .maximal)) all .maximal :=
  (direct.resolventsAre Union.resolventsAre).sameResolvents
    (Staged.staged.resolventsAre Staged.resolventsAre)

/-- **Not equal on counts**: four classes against two. -/
theorem not_sameCounts :
    ¬ SameCounts (Staging.direct Pair.P Pair.P) all .maximal
      (Staging.staged Pair.P Pair.P (rep Pair.P all .maximal)) all .maximal :=
  (Union.listing.transfer direct).not_sameCounts (Staged.listing.transfer Staged.staged) fun g =>
    not_injective_of_three g (a₁ := .p₁n₁) (a₂ := .p₁n₂) (a₃ := .p₂n₁) (by decide) (by decide)
      (by decide) fun x y z => by cases x <;> cases y <;> cases z <;> simp

/-! #### The left bracketing of `𝒜'`: the union first, then nothing -/

namespace LeftStaged

/-- The explicit staged programme of the left bracketing: one empty clause for each class of the
union `[−c] + [+c] + [+c] + [−c]`, next to the empty programme. -/
def Q : Empty ⊕ Union.Cls → Clause Sym :=
  Sum.elim Empty.elim (fun _ => [])

/-- The staged programme of the left bracketing, nothing next to the execution of the union,
corresponds to `Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged Empty.elim Union.P (rep Union.P all .maximal)) Q all .maximal :=
  Union.listing.stagedCorrespondence Empty.elim (fun _ => [])
    (fun k => by
      show Clause.Variant ((Union.classes k).resolvent Union.P) []
      rw [Union.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

theorem noPartner (i : Empty ⊕ Union.Cls) (k : Nat) (a : Literal Sym)
    (hk : (Q i)[k]? = some (.literal a)) : ¬ HasPartner Q a := by
  cases i with
  | inl e => exact e.elim
  | inr _ => simp [Q] at hk

/-- **Four classes**, one for each class of the union. -/
def listing : Listing Q all .maximal (Empty ⊕ Union.Cls) :=
  lonelyListing noPartner

end LeftStaged

/-- **Associativity fails**: the left bracketing of `𝒜'` has four classes and the right one two. -/
theorem bracketings_differ :
    ¬ SameCounts (Staging.staged Empty.elim Union.P (rep Union.P all .maximal)) all .maximal
      (Staging.staged Pair.P Pair.P (rep Pair.P all .maximal)) all .maximal :=
  (LeftStaged.listing.transfer LeftStaged.staged).not_sameCounts
    (Staged.listing.transfer Staged.staged) fun g =>
      not_injective_of_three g (a₁ := .inr .p₁n₁) (a₂ := .inr .p₁n₂) (a₃ := .inr .p₂n₁)
        (by simp) (by simp) (by simp) fun x y z => by cases x <;> cases y <;> cases z <;> simp

end OnCounts


namespace OnSets

namespace Union

/-- `[+c, d] + [−c] + [−c, a] + [+c]`. -/
inductive Idx where
  | pd
  | n
  | na
  | p
  deriving DecidableEq, Repr

/-- The union `Ψ + Ψ'`, with `Ψ = [+c, d] + [−c]` and `Ψ' = [−c, a] + [+c]`. -/
def P : Idx → Clause Sym
  | .pd => [pos .c, const .d]
  | .n => [neg .c]
  | .na => [neg .c, const .a]
  | .p => [pos .c]

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem head (i : Idx) {k : Nat} {a : Literal Sym} (hk : (P i)[k]? = some (.literal a)) :
    k = 0 := by
  rcases k with _ | _ | k
  · rfl
  · cases i <;> simp [P, const] at hk
  · cases i <;> simp [P] at hk

theorem linkableAt (δ : Interaction Idx) : LinkableAt (fun _ => 0) P all δ :=
  fun i _ _ _ hk _ _ => head i hk

/-- The four classes: each `+c` linked to each `−c`. -/
inductive Cls where
  | dn
  | dna
  | pn
  | pna
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction Idx
  | .dn => pair .pd .n 0 0
  | .dna => pair .pd .na 0 0
  | .pn => pair .p .n 0 0
  | .pna => pair .p .na 0 0

/-- Their resolvents. -/
def res : Cls → Clause Sym
  | .dn => [const .d]
  | .dna => [const .d, const .a]
  | .pn => []
  | .pna => [const .a]

theorem accepted (k : Cls) : (classes k).Accepted P all .maximal := by
  cases k <;>
    exact ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl rfl trivial
        (lit_complementary_iff.2 ⟨by decide, rfl⟩),
      pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl rfl Term.var rfl,
      pair_complete (fun _ _ hk _ => head _ hk) (fun _ _ hk _ => head _ hk)⟩

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair _ (linkableAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · exfalso
    cases i
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.n) (k := 0) rfl) h
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.p) (k := 0) rfl) h
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.p) (k := 0) rfl) h
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.n) (k := 0) rfl) h
  · cases i <;> cases j <;> simp [P, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab <;>
      first
      | exact ⟨.dn, hiso⟩
      | exact ⟨.dna, hiso⟩
      | exact ⟨.pn, hiso⟩
      | exact ⟨.pna, hiso⟩
      | exact ⟨.dn, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
      | exact ⟨.dna, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
      | exact ⟨.pn, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
      | exact ⟨.pna, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k' <;>
    first
    | rfl
    | (exfalso; rcases pair_isomorphic_pair h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases h₁ <;> cases h₂)

/-- **Four classes**, with resolvents `[d]`, `[d, a]`, `[]` and `[a]`. -/
def listing : Listing P all .maximal Cls :=
  ⟨classes, accepted, distinct, exhaustive⟩

theorem resolvent (k : Cls) : (classes k).resolvent P = res k := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

/-- On sets, the union is `{[], [d], [a], [d, a]}`. -/
theorem resolventsAre :
    ResolventsAre P all .maximal [[], [const .d], [const .a], [const .d, const .a]] :=
  listing.resolventsAre _
    (fun k => ⟨res k, by cases k <;> simp [res], by
      show Clause.Variant ((classes k).resolvent P) (res k)
      rw [resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hv : ∀ k, Clause.Variant ((listing.classes k).resolvent P) (res k) := fun k => by
        show Clause.Variant ((classes k).resolvent P) (res k)
        rw [resolvent]
        exact Clause.Variant.refl _
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨.pn, hv .pn⟩
      · exact ⟨.dn, hv .dn⟩
      · exact ⟨.pna, hv .pna⟩
      · exact ⟨.dna, hv .dna⟩)

end Union

namespace First

/-- `Ψ = [+c, d] + [−c]`. -/
inductive Idx where
  | pd
  | n
  deriving DecidableEq, Repr

/-- The programme executed first. -/
def P : Idx → Clause Sym
  | .pd => [pos .c, const .d]
  | .n => [neg .c]

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem head (i : Idx) {k : Nat} {a : Literal Sym} (hk : (P i)[k]? = some (.literal a)) :
    k = 0 := by
  rcases k with _ | _ | k
  · rfl
  · cases i <;> simp [P, const] at hk
  · cases i <;> simp [P] at hk

theorem accepted : (pair Idx.pd Idx.n 0 0).Accepted P all .maximal :=
  ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl rfl trivial
      (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl rfl Term.var rfl,
    pair_complete (fun _ _ hk _ => head _ hk) (fun _ _ hk _ => head _ hk)⟩

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    δ.Isomorphic (pair Idx.pd Idx.n 0 0) := by
  rcases h.admissible.single_or_pair _ (fun i _ _ _ hk _ _ => head i hk) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · cases i
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.n) (k := 0) rfl))
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.pd) (k := 0) rfl))
  · cases i <;> cases j <;> simp [P, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab
    · exact hiso
    · exact hiso.trans (pair_isomorphic_swap _ _ _ _)

/-- **One class**, with resolvent `[d]`. -/
def listing : Listing P all .maximal Unit where
  classes _ := pair Idx.pd Idx.n 0 0
  accepted _ := accepted
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), exhaustive δ h⟩

theorem resolvent : (pair Idx.pd Idx.n 0 0).resolvent P = [const .d] := by
  rw [resolvent_eq_of_ground ground]
  rfl

end First

namespace Staged

/-- `Ψ' = [−c, a] + [+c]`. -/
inductive Idx where
  | na
  | p
  deriving DecidableEq, Repr

/-- The programme executed second. -/
def P' : Idx → Clause Sym
  | .na => [neg .c, const .a]
  | .p => [pos .c]

/-- The explicit staged programme `[−c, a] + [+c] + [d]`: `Ψ'`, then one clause for the class of
`Ψ`. -/
def Q : Idx ⊕ Unit → Clause Sym :=
  Sum.elim P' (fun _ => [const .d])

/-- The staged programme, `Ψ'` next to the execution of `Ψ`, corresponds to `Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged P' First.P (rep First.P all .maximal)) Q all .maximal :=
  First.listing.stagedCorrespondence P' (fun _ => [const .d])
    (fun _ => by
      show Clause.Variant ((pair First.Idx.pd First.Idx.n 0 0).resolvent First.P) [const .d]
      rw [First.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

theorem ground (i : Idx ⊕ Unit) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i with
  | inl i => cases i <;> rfl
  | inr u => rfl

theorem head (i : Idx ⊕ Unit) {k : Nat} {a : Literal Sym} (hk : (Q i)[k]? = some (.literal a)) :
    k = 0 := by
  rcases k with _ | _ | k
  · rfl
  · cases i with
    | inl i => cases i <;> simp [Q, P', const] at hk
    | inr u => simp [Q] at hk
  · cases i with
    | inl i => cases i <;> simp [Q, P'] at hk
    | inr u => simp [Q] at hk

/-- The two classes: the link inside `Ψ'`, and `[d]` alone. -/
inductive Cls where
  | link
  | d
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction (Idx ⊕ Unit)
  | .link => pair (.inl .p) (.inl .na) 0 0
  | .d => single (.inr ())

/-- Their resolvents. -/
def res : Cls → Clause Sym
  | .link => [const .a]
  | .d => [const .d]

theorem accepted (k : Cls) : (classes k).Accepted Q all .maximal := by
  cases k
  · exact ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl rfl trivial
        (lit_complementary_iff.2 ⟨by decide, rfl⟩),
      pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl rfl Term.var rfl,
      pair_complete (fun _ _ hk _ => head _ hk) (fun _ _ hk _ => head _ hk)⟩
  · exact single_accepted fun k _ hk _ => by
      rcases k with _ | k <;> simp [Q, const] at hk

theorem exhaustive (δ : Interaction (Idx ⊕ Unit)) (h : δ.Accepted Q all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair _ (fun i _ _ _ hk _ _ => head i hk) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · cases i with
    | inl i =>
      exfalso
      cases i
      · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
          (j := Sum.inl Idx.p) (k := 0) rfl) h
      · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
          (j := Sum.inl Idx.na) (k := 0) rfl) h
    | inr u => exact ⟨.d, ⟨Iso.refl _⟩⟩
  · rcases i with i | u <;> rcases j with j | u'
    · cases i <;> cases j <;> simp [Q, P', pos, neg] at ha hb <;> subst ha hb <;>
        simp [lit_complementary_iff] at hab <;>
        first
        | exact ⟨.link, hiso⟩
        | exact ⟨.link, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
    · simp [Q, const] at hb
    · simp [Q, const] at ha
    · simp [Q, const] at ha

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k' <;>
    first
    | rfl
    | exact absurd h not_pair_isomorphic_single
    | exact absurd h.symm not_pair_isomorphic_single

/-- **Two classes**, with resolvents `[a]` and `[d]`. -/
def listing : Listing Q all .maximal Cls :=
  ⟨classes, accepted, distinct, exhaustive⟩

theorem resolvent (k : Cls) : (classes k).resolvent Q = res k := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

/-- On sets, the staged execution is `{[d], [a]}`. -/
theorem resolventsAre : ResolventsAre Q all .maximal [[const .d], [const .a]] :=
  listing.resolventsAre _
    (fun k => ⟨res k, by cases k <;> simp [res], by
      show Clause.Variant ((classes k).resolvent Q) (res k)
      rw [resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hv : ∀ k, Clause.Variant ((listing.classes k).resolvent Q) (res k) := fun k => by
        show Clause.Variant ((classes k).resolvent Q) (res k)
        rw [resolvent]
        exact Clause.Variant.refl _
      rcases hr with rfl | rfl
      · exact ⟨.d, hv .d⟩
      · exact ⟨.link, hv .link⟩)

end Staged

/-- The direct programme, `Ψ'` next to `Ψ`, is the union, up to the order of its clauses. -/
def direct : Correspondence (Staging.direct Staged.P' First.P) Union.P all .maximal :=
  Correspondence.reindex
    (fun | .inl .na => .na | .inl .p => .p | .inr .pd => .pd | .inr .n => .n)
    (fun | .na => .inl .na | .p => .inl .p | .pd => .inr .pd | .n => .inr .n)
    (fun i => by rcases i with i | i <;> cases i <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by rcases i with i | i <;> cases i <;> rfl)
    all .maximal

/-- **Different on sets**: the direct programme has the resolvent `[]`, and no class of the staged
execution has a variant of it. -/
theorem not_sameResolvents :
    ¬ SameResolvents (Staging.direct Staged.P' First.P) all .maximal
      (Staging.staged Staged.P' First.P (rep First.P all .maximal)) all .maximal := by
  intro h
  obtain ⟨h, -⟩ := sameResolvents_iff.1 (direct.symm.sameResolvents.trans h)
  obtain ⟨δ', hδ', hv⟩ := h _ (Union.listing.accepted .pn)
  obtain ⟨r, hr, hv'⟩ := (Staged.staged.resolventsAre Staged.resolventsAre).1 δ' hδ'
  have h₀ : Clause.Variant [] ((Union.listing.classes .pn).resolvent Union.P) := by
    show Clause.Variant [] ((Union.classes .pn).resolvent Union.P)
    rw [Union.resolvent]
    exact Clause.Variant.refl _
  have hlen := (h₀.trans (hv.trans hv')).length_eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp at hlen

end OnSets

end Competition

end Examples

end TranscendentalSyntax
