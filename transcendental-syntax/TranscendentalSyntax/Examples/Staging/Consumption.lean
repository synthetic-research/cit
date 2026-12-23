import TranscendentalSyntax.Examples.Tools.Listing

/-!
# Consumption: `[+c] + [−c] + [−c]` and the triple 𝒜

Every symbol is selected, and the completion is structural maximality, as in the paper's
examples. Each execution is listed: its classes, pairwise not isomorphic, every accepted
interaction isomorphic to one of them, and the resolvent of each.

* **Two readings** (`Pair`, `Three`). `[+c] + [−c]` has one class, with resolvent `[]`
  (`Pair.oneClass`). `[+c] + [−c] + [−c]` has two classes, `[+c]` linked to either `[−c]`, both
  with resolvent `[]` (`Three.listing`, `Three.not_oneClass`). As sets of resolvents both
  executions are `{[]}` (`Pair.resolventsAre`, `Three.resolventsAre`).
* **The triple 𝒜 = ([−c], [+c] + [−c], G)**, with `G = [+b, +b']`.
  * The union `[−c] + [+c] + [−c] + G` has three classes, with resolvents `[]`, `[]` and `G`
    (`TripleA.Union.listing`).
  * Right bracketing: `[+c] + [−c] + G` executes first, to two classes with resolvents `[]` and
    `G` (`TripleA.Right.listing`). The staged programme corresponds to the explicit programme
    `[−c] + [] + G` (`TripleA.RightStaged.staged`), which has three classes, with resolvents
    `[−c]`, `[]` and `G` (`TripleA.RightStaged.listing`). So the right bracketing is unfaithful
    on sets: `[−c]` is a resolvent of the staged execution and of no class of the union
    (`TripleA.right_unfaithful`).
  * Left bracketing: `[−c] + [+c] + [−c]` executes first; up to the order of its clauses it is
    `Three`, with two classes, both with resolvent `[]`. The staged programme corresponds to
    `G + [] + []` (`TripleA.LeftStaged.staged`), which has three classes, with resolvents `G`,
    `[]` and `[]` (`TripleA.LeftStaged.listing`). These classes correspond to those of the union,
    with the same resolvents, so the left bracketing is faithful on counts
    (`TripleA.left_faithful`).
  * So the two bracketings differ on sets, and associativity fails
    (`TripleA.bracketings_differ`).

* **Lost eligibility by consumption** (`Consumed`): `[−c]` next to `[+c] + [−c]`, the right
  bracketing of 𝒜 without `G`. The direct programme is `Three` up to the order of its clauses
  (`Consumed.direct`), so its resolvents are `{[]}`. The staged programme corresponds to
  `[−c] + []` (`Consumed.staged`), whose literals have no partner: two classes, `[−c]` alone and
  `[]` alone (`Consumed.listing`). The two executions differ on sets
  (`Consumed.not_sameResolvents`).

The theorems compare the direct and the staged programmes of `Staging/Staging.lean`
(`Staging.direct`, and `Staging.staged` with the representatives the execution of the first stage
fixes). The direct programme of each bracketing is the union up to the order of its clauses
(`TripleA.directRight`, `TripleA.directLeft`). Equal on sets is `Execution.SameResolvents` and equal
on counts is `Execution.SameCounts`, the two readings of `Execution/Readings.lean`.

Sources. The paper's Example 2.14 (`ex:readings`): "`Ex([+c] ⊎ [−c] ⊎ [−c])` has two classes,
`[+c] −c− [−c]` with either copy of `[−c]`, both with entry `[ ]`. As a set of entries it is
`{[ ]}`, like `Ex([+c] ⊎ [−c])`; counting classes, it is `[ ] ⊎ [ ]`." The paper's Example 3.2
(`ex:tripleA`, item F10) and its table: the union has three classes, the right bracketing gives
`[−c] ⊎ [ ] ⊎ G` and the left one `[ ] ⊎ [ ] ⊎ G`; "the left bracketing is faithful even on
counts, the right one not even on sets". Example 3.5(1) (`ex:eligibility`, consumption): "`Ψ =
[+c] ⊎ [−c]` and `Ψ' = [−c]`. […] `Ex(Ψ) = [ ]`, so `S = {[ ], [−c]}`, while `U = {[ ]}`, from
two classes". The paper's nullary colours are literals here, whose argument is the
constant `nil`.
-/

namespace TranscendentalSyntax

namespace Examples

open Interaction Execution

/-- On all symbols, under structural maximality, a literal of `lit σ s` is required as soon as the
programme has a literal of the other sign on `s`. -/
theorem requires_lit {ι : Type} {P : ι → Clause Sym} {σ σ' : Sign} {s : Sym} (hσ : σ ≠ σ') {j : ι}
    {k : Nat} (hj : (P j)[k]? = some (.literal (lit σ' s))) :
    Completion.maximal.Requires P all (lit σ s) :=
  ⟨trivial, j, k, _, hj, lit_complementary_iff.2 ⟨hσ, rfl⟩⟩

namespace Pair

/-- `[+c] + [−c]`. -/
inductive Idx where
  | x
  | y
  deriving DecidableEq, Repr

/-- The programme `[+c] + [−c]`. -/
def P : Idx → Clause Sym
  | .x => [pos .c]
  | .y => [neg .c]

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem requiredAt (δ : Interaction Idx) : RequiredAt (fun _ => 0) P all δ := by
  intro i _ k a hk _ _
  cases k with
  | zero => rfl
  | succ k => cases i <;> simp [P] at hk

theorem accepted : (pair Idx.x Idx.y 0 0).Accepted P all .maximal :=
  ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl rfl trivial
      (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl rfl Term.var rfl,
    pair_complete
      (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [P] at hk)
      (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [P] at hk)⟩

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    δ.Isomorphic (pair Idx.x Idx.y 0 0) := by
  rcases h.admissible.single_or_pair _ (requiredAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · cases i
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.y) (k := 0) rfl))
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.x) (k := 0) rfl))
  · cases i <;> cases j <;> simp [P, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab
    · exact hiso
    · exact hiso.trans (pair_isomorphic_swap _ _ _ _)

/-- **One class.** -/
def listing : Listing P all .maximal Unit where
  classes _ := pair Idx.x Idx.y 0 0
  accepted _ := accepted
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), exhaustive δ h⟩

theorem resolvent : (pair Idx.x Idx.y 0 0).resolvent P = [] := by
  rw [resolvent_eq_of_ground ground]
  rfl

theorem oneClass : OneClass P all .maximal :=
  listing.oneClass () fun _ => rfl

theorem resolventsAre : ResolventsAre P all .maximal [[]] :=
  listing.resolventsAre [[]]
    (fun _ => ⟨[], List.mem_singleton_self _, by
      show Clause.Variant ((pair Idx.x Idx.y 0 0).resolvent P) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => ⟨(), by
      rw [List.mem_singleton] at hr
      subst hr
      show Clause.Variant ((pair Idx.x Idx.y 0 0).resolvent P) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)

end Pair


namespace Three

/-- `[+c] + [−c] + [−c]`. -/
inductive Idx where
  | x
  | y₁
  | y₂
  deriving DecidableEq, Repr

/-- The programme `[+c] + [−c] + [−c]`. -/
def P : Idx → Clause Sym
  | .x => [pos .c]
  | .y₁ => [neg .c]
  | .y₂ => [neg .c]

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem requiredAt (δ : Interaction Idx) : RequiredAt (fun _ => 0) P all δ := by
  intro i _ k a hk _ _
  cases k with
  | zero => rfl
  | succ k => cases i <;> simp [P] at hk

/-- The two classes: `[+c]` linked to the first `[−c]`, or to the second. -/
inductive Cls where
  | one
  | two
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction Idx
  | .one => pair .x .y₁ 0 0
  | .two => pair .x .y₂ 0 0

theorem accepted_pair {j : Idx} (hj : P j = [neg .c]) :
    (pair Idx.x j 0 0).Accepted P all .maximal :=
  ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl (by rw [hj]; rfl) trivial
      (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl (by rw [hj]; rfl) Term.var rfl,
    pair_complete
      (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [P] at hk)
      (fun k₀ _ hk _ => by
        cases k₀ with
        | zero => rfl
        | succ k =>
          rw [hj] at hk
          simp at hk)⟩

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair _ (requiredAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · exfalso
    cases i
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.y₁) (k := 0) rfl) h
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.x) (k := 0) rfl) h
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.x) (k := 0) rfl) h
  · cases i <;> cases j <;> simp [P, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab <;>
      first
      | exact ⟨.one, hiso⟩
      | exact ⟨.two, hiso⟩
      | exact ⟨.one, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
      | exact ⟨.two, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k'
  · rfl
  · rcases pair_isomorphic_pair h with ⟨-, h⟩ | ⟨h, -⟩ <;> cases h
  · rcases pair_isomorphic_pair h with ⟨-, h⟩ | ⟨h, -⟩ <;> cases h
  · rfl

/-- **Two classes.** -/
def listing : Listing P all .maximal Cls where
  classes := classes
  accepted k := by
    cases k
    · exact accepted_pair rfl
    · exact accepted_pair rfl
  distinct := distinct
  exhaustive := exhaustive

theorem resolvent (k : Cls) : (classes k).resolvent P = [] := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

theorem not_oneClass : ¬ OneClass P all .maximal :=
  listing.not_oneClass (k := .one) (k' := .two) (by decide)

/-- On sets, the execution is `{[]}`. -/
theorem resolventsAre : ResolventsAre P all .maximal [[]] :=
  listing.resolventsAre [[]]
    (fun k => ⟨[], List.mem_singleton_self _, by
      show Clause.Variant ((classes k).resolvent P) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => ⟨.one, by
      rw [List.mem_singleton] at hr
      subst hr
      show Clause.Variant ((classes .one).resolvent P) []
      rw [resolvent]
      exact Clause.Variant.refl _⟩)

theorem oneResolvent : OneResolvent P all .maximal :=
  resolventsAre.oneResolvent

end Three

/-- **Two readings.** `[+c] + [−c]` and `[+c] + [−c] + [−c]` have the same resolvents, `{[]}`,
but one has one class and the other two. -/
theorem readings : SameResolvents Pair.P all .maximal Three.P all .maximal ∧
    ¬ SameCounts Pair.P all .maximal Three.P all .maximal := by
  constructor
  · refine sameResolvents_iff.2 ⟨fun δ hδ => ?_, fun δ' hδ' => ?_⟩
    · obtain ⟨r, hr, hv⟩ := Pair.resolventsAre.1 δ hδ
      rw [List.mem_singleton] at hr
      subst hr
      refine ⟨Three.classes .one, Three.listing.accepted .one, ?_⟩
      rw [Three.resolvent]
      exact hv
    · obtain ⟨r, hr, hv⟩ := Three.resolventsAre.1 δ' hδ'
      rw [List.mem_singleton] at hr
      subst hr
      refine ⟨pair Pair.Idx.x Pair.Idx.y 0 0, Pair.accepted, ?_⟩
      rw [Pair.resolvent]
      exact hv
  · intro hs
    obtain ⟨F, -, hsurj, -⟩ := sameCounts_iff_exists_bijective.1 hs
    obtain ⟨κ₁, h₁⟩ := hsurj (Three.listing.mkClass .one)
    obtain ⟨κ₂, h₂⟩ := hsurj (Three.listing.mkClass .two)
    have hκ : κ₁ = κ₂ := by
      rw [← Pair.listing.mkClass_classOf κ₁, ← Pair.listing.mkClass_classOf κ₂]
    rw [hκ, h₂] at h₁
    exact absurd (Three.listing.mkClass_injective h₁) (by decide)


namespace TripleA

/-- `G = [+b, +b']`, whose literals have no partner in any programme of the triple. -/
def G : Clause Sym :=
  [pos .b, pos .b']

/-- Every literal of the programmes of the triple. -/
def lits : List (Literal Sym) :=
  [lit .neg .c, lit .pos .c, lit .pos .b, lit .pos .b']

/-! ### The union `[−c] + [+c] + [−c] + G` -/

namespace Union

/-- `[−c] + [+c] + [−c] + G`. -/
inductive Idx where
  | y₁
  | x
  | y₂
  | g
  deriving DecidableEq, Repr

/-- The union of the triple. -/
def P : Idx → Clause Sym
  | .y₁ => [neg .c]
  | .x => [pos .c]
  | .y₂ => [neg .c]
  | .g => G

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem mem_lits (i : Idx) : ∀ b ∈ (P i).filterMap Item.literal?, b ∈ lits := by
  cases i <;> decide

theorem noPartner_G {k : Nat} {a : Literal Sym} (hk : G[k]? = some (.literal a)) :
    ¬ HasPartner P a := by
  rcases k with _ | _ | k <;> simp [G, pos] at hk <;> subst hk <;>
    exact not_hasPartner lits mem_lits (by decide)

theorem requiredAt (δ : Interaction Idx) : RequiredAt (fun _ => 0) P all δ := by
  intro i _ k a hk _ hpart
  cases k with
  | zero => rfl
  | succ k =>
    exfalso
    cases i
    · simp [P] at hk
    · simp [P] at hk
    · simp [P] at hk
    · exact noPartner_G hk hpart

/-- The three classes: `[+c]` linked to the first `[−c]` or to the second, and `G` alone. -/
inductive Cls where
  | one
  | two
  | inert
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction Idx
  | .one => pair .x .y₁ 0 0
  | .two => pair .x .y₂ 0 0
  | .inert => single .g

/-- Their resolvents. -/
def res : Cls → Clause Sym
  | .one => []
  | .two => []
  | .inert => G

theorem accepted_pair {j : Idx} (hj : P j = [neg .c]) :
    (pair Idx.x j 0 0).Accepted P all .maximal :=
  ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl (by rw [hj]; rfl) trivial
      (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl (by rw [hj]; rfl) Term.var rfl,
    pair_complete
      (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [P] at hk)
      (fun k₀ _ hk _ => by
        cases k₀ with
        | zero => rfl
        | succ k =>
          rw [hj] at hk
          simp at hk)⟩

theorem accepted (k : Cls) : (classes k).Accepted P all .maximal := by
  cases k
  · exact accepted_pair rfl
  · exact accepted_pair rfl
  · exact single_accepted fun _ _ hk hreq => noPartner_G hk hreq.2

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair _ (requiredAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · cases i
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.x) (k := 0) rfl))
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.y₁) (k := 0) rfl))
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.x) (k := 0) rfl))
    · exact ⟨.inert, ⟨Iso.refl _⟩⟩
  · cases i <;> cases j <;> simp [P, G, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab <;>
      first
      | exact ⟨.one, hiso⟩
      | exact ⟨.two, hiso⟩
      | exact ⟨.one, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
      | exact ⟨.two, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k' <;>
    first
    | rfl
    | exact absurd h not_pair_isomorphic_single
    | exact absurd h.symm not_pair_isomorphic_single
    | (exfalso; rcases pair_isomorphic_pair h with ⟨-, h⟩ | ⟨h, -⟩ <;> cases h)

/-- **Three classes**, with resolvents `[]`, `[]` and `G`. -/
def listing : Listing P all .maximal Cls :=
  ⟨classes, accepted, distinct, exhaustive⟩

theorem resolvent (k : Cls) : (classes k).resolvent P = res k := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

/-- On sets, the union is `{[], G}`. -/
theorem resolventsAre : ResolventsAre P all .maximal [[], G] :=
  listing.resolventsAre _
    (fun k => ⟨res k, by cases k <;> simp [res], by
      show Clause.Variant ((classes k).resolvent P) (res k)
      rw [resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨.one, by
          show Clause.Variant ((classes .one).resolvent P) []
          rw [resolvent]
          exact Clause.Variant.refl _⟩
      · exact ⟨.inert, by
          show Clause.Variant ((classes .inert).resolvent P) G
          rw [resolvent]
          exact Clause.Variant.refl _⟩)

end Union

/-! ### The right bracketing: `[+c] + [−c] + G` first -/

namespace Right

/-- `[+c] + [−c] + G`. -/
inductive Idx where
  | x
  | y
  | g
  deriving DecidableEq, Repr

/-- The programme executed first in the right bracketing. -/
def P : Idx → Clause Sym
  | .x => [pos .c]
  | .y => [neg .c]
  | .g => G

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem mem_lits (i : Idx) : ∀ b ∈ (P i).filterMap Item.literal?, b ∈ lits := by
  cases i <;> decide

theorem noPartner_G {k : Nat} {a : Literal Sym} (hk : G[k]? = some (.literal a)) :
    ¬ HasPartner P a := by
  rcases k with _ | _ | k <;> simp [G, pos] at hk <;> subst hk <;>
    exact not_hasPartner lits mem_lits (by decide)

theorem requiredAt (δ : Interaction Idx) : RequiredAt (fun _ => 0) P all δ := by
  intro i _ k a hk _ hpart
  cases k with
  | zero => rfl
  | succ k =>
    exfalso
    cases i
    · simp [P] at hk
    · simp [P] at hk
    · exact noPartner_G hk hpart

/-- The two classes: the link, and `G` alone. -/
inductive Cls where
  | link
  | inert
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction Idx
  | .link => pair .x .y 0 0
  | .inert => single .g

/-- Their resolvents. -/
def res : Cls → Clause Sym
  | .link => []
  | .inert => G

theorem accepted (k : Cls) : (classes k).Accepted P all .maximal := by
  cases k
  · exact ⟨pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl rfl trivial
        (lit_complementary_iff.2 ⟨by decide, rfl⟩),
      pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl rfl Term.var rfl,
      pair_complete
        (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [P] at hk)
        (fun k₀ _ hk _ => by cases k₀ with | zero => rfl | succ k => simp [P] at hk)⟩
  · exact single_accepted fun _ _ hk hreq => noPartner_G hk hreq.2

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair _ (requiredAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · cases i
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.y) (k := 0) rfl))
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .c) (by decide)
        (j := Idx.x) (k := 0) rfl))
    · exact ⟨.inert, ⟨Iso.refl _⟩⟩
  · cases i <;> cases j <;> simp [P, G, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab <;>
      first
      | exact ⟨.link, hiso⟩
      | exact ⟨.link, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k' <;>
    first
    | rfl
    | exact absurd h not_pair_isomorphic_single
    | exact absurd h.symm not_pair_isomorphic_single

/-- **Two classes**, with resolvents `[]` and `G`. -/
def listing : Listing P all .maximal Cls :=
  ⟨classes, accepted, distinct, exhaustive⟩

theorem resolvent (k : Cls) : (classes k).resolvent P = res k := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

end Right

/-! ### The right bracketing, second stage: `[−c] + [] + G` -/

namespace RightStaged

/-- The explicit staged programme `[−c] + [] + G`: the first programme of the triple, then one
clause for each class of `Right`. -/
def Q : Unit ⊕ Right.Cls → Clause Sym :=
  Sum.elim (fun _ => [neg .c]) Right.res

/-- The staged programme of the right bracketing, `[−c]` next to the execution of
`[+c] + [−c] + G`, corresponds to `Q`. -/
noncomputable def staged :
    Correspondence
      (Staging.staged (fun _ : Unit => [neg .c]) Right.P (rep Right.P all .maximal)) Q all
      .maximal :=
  Right.listing.stagedCorrespondence (fun _ => [neg .c]) Right.res
    (fun k => by
      show Clause.Variant ((Right.classes k).resolvent Right.P) (Right.res k)
      rw [Right.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

theorem ground (i : Unit ⊕ Right.Cls) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i with
  | inl u => rfl
  | inr k => cases k <;> rfl

theorem noPartner {i : Unit ⊕ Right.Cls} {k : Nat} {a : Literal Sym}
    (hk : (Q i)[k]? = some (.literal a)) : ¬ HasPartner Q a :=
  no_partner [lit .neg .c, lit .pos .b, lit .pos .b']
    (fun i => by
      cases i with
      | inl u =>
        cases u
        decide
      | inr k => cases k <;> decide)
    (by decide) hk

/-- The three classes: each clause alone. -/
inductive Cls where
  | lone
  | empty
  | inert
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction (Unit ⊕ Right.Cls)
  | .lone => single (.inl ())
  | .empty => single (.inr .link)
  | .inert => single (.inr .inert)

/-- Their resolvents. -/
def res : Cls → Clause Sym
  | .lone => [neg .c]
  | .empty => []
  | .inert => G

theorem exhaustive (δ : Interaction (Unit ⊕ Right.Cls)) (h : δ.Accepted Q all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair (fun _ => 0)
      (requiredAt_of_no_partner _ fun _ _ _ hk => noPartner hk) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · rcases i with ⟨⟩ | k
    · exact ⟨.lone, ⟨Iso.refl _⟩⟩
    · cases k
      · exact ⟨.empty, ⟨Iso.refl _⟩⟩
      · exact ⟨.inert, ⟨Iso.refl _⟩⟩
  · exact absurd ⟨j, _, b, hb, hab⟩ (noPartner ha)

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k' <;>
    first
    | rfl
    | (have h' := single_isomorphic_single h; cases h')

theorem accepted (k : Cls) : (classes k).Accepted Q all .maximal := by
  cases k <;> exact single_accepted fun _ _ hk hreq => noPartner hk hreq.2

/-- **Three classes**, with resolvents `[−c]`, `[]` and `G`. -/
def listing : Listing Q all .maximal Cls :=
  ⟨classes, accepted, distinct, exhaustive⟩

theorem resolvent (k : Cls) : (classes k).resolvent Q = res k := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

end RightStaged

/-- The direct programme of the right bracketing, `[−c]` next to `[+c] + [−c] + G`, is the union,
up to the order of its clauses. -/
def directRight :
    Correspondence (Staging.direct (fun _ : Unit => [neg .c]) Right.P) Union.P all .maximal :=
  Correspondence.reindex
    (fun | .inl () => .y₁ | .inr .x => .x | .inr .y => .y₂ | .inr .g => .g)
    (fun | .y₁ => .inl () | .x => .inr .x | .y₂ => .inr .y | .g => .inr .g)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    all .maximal

/-- **The right bracketing is unfaithful on sets.** A class of the staged execution has the
resolvent `[−c]`, a variant of the resolvent of no accepted interaction of the union. -/
theorem right_unfaithful :
    ¬ SameResolvents
      (Staging.staged (fun _ : Unit => [neg .c]) Right.P (rep Right.P all .maximal)) all
      .maximal (Staging.direct (fun _ : Unit => [neg .c]) Right.P) all .maximal := by
  intro h
  obtain ⟨h, -⟩ := sameResolvents_iff.1 (h.trans directRight.sameResolvents)
  obtain ⟨δ, hδ, hv⟩ := h _ ((RightStaged.listing.transfer RightStaged.staged).accepted .lone)
  have h₁ := RightStaged.listing.resolvent_transfer RightStaged.staged .lone
  rw [show RightStaged.listing.classes .lone = RightStaged.classes .lone from rfl,
    RightStaged.resolvent] at h₁
  obtain ⟨k, ⟨e⟩⟩ := Union.listing.exhaustive δ hδ
  have h₂ := e.resolvent_variant Union.P
  rw [show Union.listing.classes k = Union.classes k from rfl, Union.resolvent] at h₂
  have hlen := (h₁.symm.trans (hv.trans h₂)).length_eq
  cases k <;> simp [RightStaged.res, Union.res, G] at hlen

/-! ### The left bracketing: `[−c] + [+c] + [−c]` first -/

namespace LeftStaged

/-- The explicit staged programme `G + [] + []`: the third programme of the triple, then one
clause for each class of `Three`, the first stage `[+c] + [−c] + [−c]`. -/
def Q : Unit ⊕ Three.Cls → Clause Sym :=
  Sum.elim (fun _ => G) (fun _ => [])

/-- The staged programme of the left bracketing, `G` next to the execution of
`[+c] + [−c] + [−c]`, corresponds to `Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged (fun _ : Unit => G) Three.P (rep Three.P all .maximal)) Q all
      .maximal :=
  Three.listing.stagedCorrespondence (fun _ => G) (fun _ => [])
    (fun k => by
      show Clause.Variant ((Three.classes k).resolvent Three.P) []
      rw [Three.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

theorem ground (i : Unit ⊕ Three.Cls) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i with
  | inl u => rfl
  | inr k => cases k <;> rfl

theorem noPartner {i : Unit ⊕ Three.Cls} {k : Nat} {a : Literal Sym}
    (hk : (Q i)[k]? = some (.literal a)) : ¬ HasPartner Q a :=
  no_partner [lit .pos .b, lit .pos .b']
    (fun i => by
      cases i with
      | inl u =>
        cases u
        decide
      | inr k => cases k <;> decide)
    (by decide) hk

/-- The three classes: each clause alone. -/
inductive Cls where
  | inert
  | one
  | two
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction (Unit ⊕ Three.Cls)
  | .inert => single (.inl ())
  | .one => single (.inr .one)
  | .two => single (.inr .two)

theorem exhaustive (δ : Interaction (Unit ⊕ Three.Cls)) (h : δ.Accepted Q all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair (fun _ => 0)
      (requiredAt_of_no_partner _ fun _ _ _ hk => noPartner hk) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · rcases i with ⟨⟩ | k
    · exact ⟨.inert, ⟨Iso.refl _⟩⟩
    · cases k
      · exact ⟨.one, ⟨Iso.refl _⟩⟩
      · exact ⟨.two, ⟨Iso.refl _⟩⟩
  · exact absurd ⟨j, _, b, hb, hab⟩ (noPartner ha)

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k' <;>
    first
    | rfl
    | (have h' := single_isomorphic_single h; cases h')

theorem accepted (k : Cls) : (classes k).Accepted Q all .maximal := by
  cases k <;> exact single_accepted fun _ _ hk hreq => noPartner hk hreq.2

/-- **Three classes**, with resolvents `G`, `[]` and `[]`. -/
def listing : Listing Q all .maximal Cls :=
  ⟨classes, accepted, distinct, exhaustive⟩

/-- The class of each listed interaction of the union. -/
def ofUnion : Union.Cls → Cls
  | .one => .one
  | .two => .two
  | .inert => .inert

/-- Its inverse. -/
def toUnion : Cls → Union.Cls
  | .one => .one
  | .two => .two
  | .inert => .inert

theorem resolvent (k : Union.Cls) : (classes (ofUnion k)).resolvent Q = Union.res k := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

end LeftStaged

/-- The direct programme of the left bracketing, `G` next to `[+c] + [−c] + [−c]`, is the union,
up to the order of its clauses. -/
def directLeft : Correspondence (Staging.direct (fun _ : Unit => G) Three.P) Union.P all .maximal :=
  Correspondence.reindex
    (fun | .inl () => .g | .inr .x => .x | .inr .y₁ => .y₁ | .inr .y₂ => .y₂)
    (fun | .g => .inl () | .x => .inr .x | .y₁ => .inr .y₁ | .y₂ => .inr .y₂)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    all .maximal

/-- **The left bracketing is faithful on counts**: the classes of the staged execution correspond to
those of the direct one, with the same resolvents. -/
theorem left_faithful :
    SameCounts (Staging.direct (fun _ : Unit => G) Three.P) all .maximal
      (Staging.staged (fun _ : Unit => G) Three.P (rep Three.P all .maximal)) all .maximal :=
  directLeft.sameCounts.trans <|
    Union.listing.sameCounts (LeftStaged.listing.transfer LeftStaged.staged) LeftStaged.ofUnion
      LeftStaged.toUnion (fun k => by cases k <;> rfl) (fun k => by cases k <;> rfl)
      (fun k => by
        refine (LeftStaged.listing.resolvent_transfer LeftStaged.staged _).trans ?_
        show Clause.Variant ((LeftStaged.classes (LeftStaged.ofUnion k)).resolvent LeftStaged.Q)
          ((Union.classes k).resolvent Union.P)
        rw [LeftStaged.resolvent, Union.resolvent]
        exact Clause.Variant.refl _)

/-- **Associativity fails**: the two bracketings of the triple differ on sets. -/
theorem bracketings_differ :
    ¬ SameResolvents
      (Staging.staged (fun _ : Unit => [neg .c]) Right.P (rep Right.P all .maximal)) all .maximal
      (Staging.staged (fun _ : Unit => G) Three.P (rep Three.P all .maximal)) all .maximal :=
  fun h => right_unfaithful <| h.trans <| left_faithful.sameResolvents.symm.trans <|
    directLeft.sameResolvents.trans directRight.sameResolvents.symm

end TripleA


/-! ### Lost eligibility by consumption: `[−c]` next to `[+c] + [−c]` -/

namespace Consumed

/-- The direct programme, `[−c]` next to `[+c] + [−c]`, is `Three`, up to the order of its
clauses. -/
def direct :
    Correspondence (Staging.direct (fun _ : Unit => [neg .c]) Pair.P) Three.P all .maximal :=
  Correspondence.reindex
    (fun | .inl () => .y₁ | .inr .x => .x | .inr .y => .y₂)
    (fun | .y₁ => .inl () | .x => .inr .x | .y₂ => .inr .y)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    all .maximal

/-- The explicit staged programme `[−c] + []`: `[−c]`, then one clause for the class of
`[+c] + [−c]`. -/
def Q : Unit ⊕ Unit → Clause Sym :=
  Sum.elim (fun _ => [neg .c]) (fun _ => [])

/-- The staged programme, `[−c]` next to the execution of `[+c] + [−c]`, corresponds to `Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged (fun _ : Unit => [neg .c]) Pair.P (rep Pair.P all .maximal))
      Q all .maximal :=
  Pair.listing.stagedCorrespondence (fun _ => [neg .c]) (fun _ => [])
    (fun _ => by
      show Clause.Variant ((pair Pair.Idx.x Pair.Idx.y 0 0).resolvent Pair.P) []
      rw [Pair.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

theorem ground (i : Unit ⊕ Unit) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i <;> rfl

theorem noPartner (i : Unit ⊕ Unit) (k : Nat) (a : Literal Sym)
    (hk : (Q i)[k]? = some (.literal a)) : ¬ HasPartner Q a :=
  no_partner [lit .neg .c]
    (fun i => by
      cases i with
      | inl u =>
        cases u
        decide
      | inr u =>
        cases u
        decide)
    (by decide) hk

/-- **Two classes**, `[−c]` alone and `[]` alone: `[−c]` has lost its partner. -/
def listing : Listing Q all .maximal (Unit ⊕ Unit) :=
  lonelyListing noPartner

theorem resolvent (i : Unit ⊕ Unit) : (single i).resolvent Q = Q i := by
  rw [resolvent_eq_of_ground ground]
  cases i <;> rfl

/-- **Different on sets**: `[−c]` is a resolvent of the staged execution, and every class of the
direct one has the resolvent `[]`. -/
theorem not_sameResolvents :
    ¬ SameResolvents
      (Staging.staged (fun _ : Unit => [neg .c]) Pair.P (rep Pair.P all .maximal)) all .maximal
      (Staging.direct (fun _ : Unit => [neg .c]) Pair.P) all .maximal := by
  intro h
  obtain ⟨h, -⟩ := sameResolvents_iff.1 (h.trans direct.sameResolvents)
  obtain ⟨δ, hδ, hv⟩ := h _ ((listing.transfer staged).accepted (.inl ()))
  have h₁ := listing.resolvent_transfer staged (.inl ())
  rw [show listing.classes (.inl ()) = single (.inl ()) from rfl, resolvent] at h₁
  obtain ⟨k, ⟨e⟩⟩ := Three.listing.exhaustive δ hδ
  have h₂ := e.resolvent_variant Three.P
  rw [show Three.listing.classes k = Three.classes k from rfl, Three.resolvent] at h₂
  have hlen := (h₁.symm.trans (hv.trans h₂)).length_eq
  simp [Q] at hlen

end Consumed

end Examples

end TranscendentalSyntax
