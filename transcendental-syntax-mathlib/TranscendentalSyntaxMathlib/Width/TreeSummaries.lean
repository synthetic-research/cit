import Mathlib.Data.List.Sections
import TranscendentalSyntaxMathlib.Width.HeightDecision
import TranscendentalSyntaxMathlib.Width.TreeCoverings
import TranscendentalSyntaxMathlib.Width.TreeGluing

/-!
# Summaries of tree matchings

Proposition 7.5(2) (RES-075) of Paper IV (Resources), Section 7.2 ("Small witnesses"), for all
finite programmes: whether `P` satisfies `H_d` on `R` is decidable (`summaryCheck_iff`,
`decideSatisfiesHeight`). The proof is the printed one (Appendix A.6): the summaries of the tree
matchings are computed from the leaves up, and by Proposition 7.5(1) (`Width/TreeCoverings.lean`)
`H_d` holds exactly when none is empty.

* **The alphabet and the tuples** (`summaryAlphabet`, `rootTuple`): the symbols of the arguments
  of the clauses, with a symbol `z` in the place of the paper's `nil`; a ground unifier within
  height `d` stays one when every other symbol of its values is replaced by `z`
  (`AddressTree.FamilyWithin.project`). The paper summarises the root of a tree by the assignments
  of its variables; here, by the values of its arguments on `R` under them, `z` at its other
  positions (`rootTuple`), which are what the links of the root ask of them.
* **Summaries** (`Summary`, `IsRootTuple`): an index, the positions of its instance at which
  children are linked, and tuples of the root. The tuples of the root of a tree are those of its
  families within height `d` (`IsRootTuple`).
* **Single instances** (`startTuples`, the paper's `Θ_j`): the candidate tuples, of ground values
  within height `d` over the alphabet at the positions on `R`, whose equations are solvable
  (`rootTuple_mem_startTuples`, `exists_of_mem_startTuples`).
* **Joining a child** (`attachSummary`, `attachAll`): the tuples of a parent that agree, at the
  position of a new link, with a tuple of a child at its own position. The paper joins all the
  children of a root at once; here they are joined one at a time, each at a position of the root
  not yet used, by a link to a position of the root of the child not used by its own children.
* **The summaries of all trees** (`treeSummaries`), by saturation from the single instances.
  Every summary is realised by a tree whose root tuples it contains (`realised_of_mem`, through
  `AddressTree.attach`); and every well-formed tree whose links join partners has a summary whose
  tuples are root tuples of the tree (`exists_mem_treeSummaries`, by induction on the number of
  addresses, through `AddressTree.remove` and `AddressTree.sub`).

Uses, from the core: `Term.subst`, `Term.subst_comp`, `Term.Absent`, `Term.rename`;
`ResourceAlphabet.Over`, `ResourceAlphabet.project`, `ResourceAlphabet.project_subst`,
`ResourceAlphabet.enumerate`; `GroundBasis.symbols`; `slot`. From Mathlib: `List.sections`,
`List.mem_sections`, `List.forall₂_iff_get`. From this package:
`Width/HeightDecision.lean` (`saturate`, `subset_saturate`, `forall_mem_saturate`,
`mem_saturate_of_mem`, `solvableB`, `solvableB_iff`, `subst_of_ground`, `groundValues`,
`mem_groundValues`, `height_project`, `absent_project`, `over_project`),
`Width/GroundRoutes.lean` (`GroundWithin`, `absent_subst_of_ground`), `Width/TreeGluing.lean`,
`Width/TreeCoverings.lean` (`exists_treeCovering_of_not_satisfiesHeight`),
`Width/AddressTrees.lean` (`AddressTree.WellFormed.isMatching`,
`AddressTree.WellFormed.hasGroundUnifier_iff`, `AddressTree.FamilyWithin`),
`Width/Matchings.lean` (`complementary_iff_solvable`, `SatisfiesHeight`, `le_foldr_max`) and
`Width/RouteFlows.lean` (`literalAt`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification ResourceAlphabet GroundBasis

universe u v w

/-- **A summary**: an index, the positions of its instance at which children are linked, and a set
of tuples of the root. -/
abbrev Summary (κ : Type u) (Sym : Type v) : Type (max u v) :=
  κ × Finset Nat × Finset (List (Term Sym))

variable {ι : Type u} {Symbol : Type v}

/-! ## Positions and symbols -/

/-- A position that holds a literal is a position of the clause. -/
theorem lt_length_of_literalAt {P : ι → Clause Symbol} {j : ι} {p : Nat} {a : Literal Symbol}
    (h : literalAt P j p = some a) : p < (P j).length := by
  by_contra hp
  rw [literalAt, List.getElem?_eq_none (Nat.le_of_not_lt hp)] at h
  cases h

/-- A term over `S` is unchanged when the symbols outside `S` are replaced. -/
theorem project_of_over [DecidableEq Symbol] {S : List Symbol} {c : Symbol} :
    ∀ {t : Term Symbol}, Over S t → project S c t = t
  | .var _, _ => rfl
  | .symbol a, h => by
    have ha : a ∈ S := h a (List.mem_singleton_self a)
    simp [project, ha]
  | .pair a b, h => by
    rw [project, project_of_over (fun s hs => h s (List.mem_append_left _ hs)),
      project_of_over (fun s hs => h s (List.mem_append_right _ hs))]

/-- A term over `S`, under a substitution whose values are over `S`, is over `S`. -/
theorem over_subst {S : List Symbol} {θ : Nat → Term Symbol} (hθ : ∀ x, Over S (θ x)) :
    ∀ {t : Term Symbol}, Over S t → Over S (t.subst θ)
  | .var x, _ => hθ x
  | .symbol _, h => h
  | .pair a b, h => fun s hs => by
    change s ∈ symbols (a.subst θ) ++ symbols (b.subst θ) at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact over_subst hθ (fun s hs => h s (List.mem_append_left _ hs)) s hs
    · exact over_subst hθ (fun s hs => h s (List.mem_append_right _ hs)) s hs

/-- **Projected families**: a family within height `d` stays one when every symbol outside `S` of
its values is replaced by `c`, when the arguments of the clauses are over `S`. -/
theorem AddressTree.FamilyWithin.project [DecidableEq Symbol] {P : ι → Clause Symbol}
    {R : Symbol → Prop} {S : List Symbol} {α : Type w} {T : AddressTree ι α}
    {d : Nat} {F : List α → Nat → Term Symbol}
    (hS : ∀ j p a, literalAt P j p = some a → Over S a.arg) (h : FamilyWithin P R T d F)
    (c : Symbol) : FamilyWithin P R T d (fun a x => ResourceAlphabet.project S c (F a x)) where
  ground a x y := (absent_project S c y _).mpr (h.ground a x y)
  links {_ _} hw {_ _} hb hb' := by
    rw [← project_subst S c _ _ (hS _ _ _ hb), ← project_subst S c _ _ (hS _ _ _ hb'),
      h.links hw hb hb']
  heights {_} ha {_ _} hb hR := by
    rw [← project_subst S c _ _ (hS _ _ _ hb), height_project]
    exact h.heights ha hb hR

section Summaries

variable [DecidableEq Symbol] (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
  (z : Symbol)

/-! ## The alphabet and the tuples -/

/-- **The alphabet of the decision**: `z`, in the place of the paper's `nil`, and the symbols of
the arguments of the clauses of the indices in `idx`. -/
def summaryAlphabet (idx : List ι) : List Symbol :=
  z :: idx.flatMap fun j => (List.range (P j).length).flatMap fun p =>
    match literalAt P j p with
    | some a => symbols a.arg
    | none => []

omit [DecidableEq Symbol] in
/-- The arguments of the clauses of the indices in `idx` are over the alphabet. -/
theorem over_summaryAlphabet {idx : List ι} {j : ι} (hj : j ∈ idx) {p : Nat}
    {a : Literal Symbol} (h : literalAt P j p = some a) : Over (summaryAlphabet P z idx) a.arg :=
  fun s hs => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, hj, List.mem_flatMap.mpr
    ⟨p, List.mem_range.mpr (lt_length_of_literalAt h), by rw [h]; exact hs⟩⟩)

/-- The value at the position `p` of the index `j` under `θ`: the argument of a literal on `R`
under `θ`, and `z` elsewhere. -/
def rootEntry (j : ι) (θ : Nat → Term Symbol) (p : Nat) : Term Symbol :=
  match literalAt P j p with
  | some a => if R a.symbol then a.arg.subst θ else .symbol z
  | none => .symbol z

/-- **The tuple of the root** under `θ`: the value at each position of the index `j`. -/
def rootTuple (j : ι) (θ : Nat → Term Symbol) : List (Term Symbol) :=
  (List.range (P j).length).map (rootEntry P R z j θ)

variable {P R z}

omit [DecidableEq Symbol] in
theorem length_rootTuple {j : ι} {θ : Nat → Term Symbol} :
    (rootTuple P R z j θ).length = (P j).length := by
  simp [rootTuple]

omit [DecidableEq Symbol] in
theorem getElem?_rootTuple_of_literalAt {j : ι} {θ : Nat → Term Symbol} {p : Nat}
    {a : Literal Symbol} (h : literalAt P j p = some a) (hR : R a.symbol) :
    (rootTuple P R z j θ)[p]? = some (a.arg.subst θ) := by
  simp [rootTuple, List.getElem?_range (lt_length_of_literalAt h), rootEntry, h, hR]

variable (P R z)

/-! ## Single instances -/

section Start

variable (S : List Symbol) (d : Nat)

/-- The values allowed at the position `p` of the index `j`: the ground values within height `d`
over `S` at a position on `R`, and `z` elsewhere. -/
def rootChoices (j : ι) (p : Nat) : List (Term Symbol) :=
  match literalAt P j p with
  | some a => if R a.symbol then enumerate S 0 d else [.symbol z]
  | none => [.symbol z]

/-- **The candidate tuples** of the index `j`. -/
def rootCandidates (j : ι) : Finset (List (Term Symbol)) :=
  ((List.range (P j).length).map (rootChoices P R z S d j)).sections.toFinset

/-- The equations that a tuple asks of the arguments on `R` of the index `j`. -/
def rootEquations (j : ι) (v : List (Term Symbol)) : List (Equation Symbol) :=
  (List.range (P j).length).filterMap fun p =>
    match literalAt P j p, v[p]? with
    | some a, some g => if R a.symbol then some (a.arg, g) else none
    | _, _ => none

/-- **The tuples of single instances** (the paper's `Θ_j`): the candidate tuples whose equations
are solvable. -/
def startTuples (j : ι) : Finset (List (Term Symbol)) :=
  (rootCandidates P R z S d j).filter fun v => solvableB (rootEquations P R j v) = true

variable {P R z S d}

theorem mem_rootCandidates {j : ι} {v : List (Term Symbol)} :
    v ∈ rootCandidates P R z S d j ↔
      v.length = (P j).length ∧ ∀ p (h : p < v.length), v[p] ∈ rootChoices P R z S d j p := by
  rw [rootCandidates, List.mem_toFinset, List.mem_sections, List.forall₂_iff_get]
  simp only [List.length_map, List.length_range, List.get_eq_getElem, List.getElem_map,
    List.getElem_range]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun p hp => h p hp (hl ▸ hp)⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun p hp _ => h p hp⟩

omit [DecidableEq Symbol] in
theorem mem_rootEquations_of {j : ι} {v : List (Term Symbol)} {p : Nat} {a : Literal Symbol}
    {g : Term Symbol} (ha : literalAt P j p = some a) (hR : R a.symbol) (hg : v[p]? = some g) :
    (a.arg, g) ∈ rootEquations P R j v :=
  List.mem_filterMap.mpr ⟨p, List.mem_range.mpr (lt_length_of_literalAt ha), by simp [ha, hg, hR]⟩

omit [DecidableEq Symbol] in
theorem exists_of_mem_rootEquations {j : ι} {v : List (Term Symbol)} {e : Equation Symbol}
    (he : e ∈ rootEquations P R j v) :
    ∃ p a g, literalAt P j p = some a ∧ R a.symbol ∧ v[p]? = some g ∧ e = (a.arg, g) := by
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp he
  split at hp
  · rename_i a g ha hg
    by_cases hR : R a.symbol
    · simp only [hR, ↓reduceIte, Option.some.injEq] at hp
      exact ⟨p, a, g, ha, hR, hg, hp.symm⟩
    · simp [hR] at hp
  · cases hp

/-- **The tuple of a ground substitution over `S` within height `d` is a tuple of a single
instance.** -/
theorem rootTuple_mem_startTuples {j : ι} {θ : Nat → Term Symbol}
    (hS : ∀ p a, literalAt P j p = some a → Over S a.arg) (hg : ∀ x y, Term.Absent y (θ x))
    (hθ : ∀ x, Over S (θ x))
    (hd : ∀ p a, literalAt P j p = some a → R a.symbol → height (a.arg.subst θ) ≤ d) :
    rootTuple P R z j θ ∈ startTuples P R z S d j := by
  refine Finset.mem_filter.mpr ⟨mem_rootCandidates.mpr ⟨length_rootTuple, fun p hp => ?_⟩, ?_⟩
  · simp only [rootTuple, List.getElem_map, List.getElem_range]
    unfold rootEntry rootChoices
    cases ha : literalAt P j p with
    | none => exact List.mem_singleton_self _
    | some a =>
      dsimp only
      split_ifs with hR
      · have hm := (mem_groundValues (S := S) (d := d)).mpr
          ⟨⟨fun y => absent_subst_of_ground hg y a.arg, hd p a ha hR⟩, over_subst hθ (hS p a ha)⟩
        rwa [groundValues, List.mem_toFinset] at hm
      · exact List.mem_singleton_self _
  · rw [solvableB_iff]
    refine ⟨θ, fun e he => ?_⟩
    obtain ⟨p, a, g, ha, hR, hg', rfl⟩ := exists_of_mem_rootEquations he
    rw [getElem?_rootTuple_of_literalAt ha hR, Option.some.injEq] at hg'
    subst hg'
    exact (subst_of_ground (fun y => absent_subst_of_ground hg y a.arg) θ).symm

/-- **Every tuple of a single instance is the tuple of a ground substitution over `S` within
height `d`**: a solution of its equations, with its symbols outside `S` and its variables replaced
by `z`. -/
theorem exists_of_mem_startTuples {j : ι} {v : List (Term Symbol)} (hz : z ∈ S)
    (hS : ∀ p a, literalAt P j p = some a → Over S a.arg) (hv : v ∈ startTuples P R z S d j) :
    ∃ θ : Nat → Term Symbol, (∀ x y, Term.Absent y (θ x)) ∧ (∀ x, Over S (θ x)) ∧
      (∀ p a, literalAt P j p = some a → R a.symbol → height (a.arg.subst θ) ≤ d) ∧
      v = rootTuple P R z j θ := by
  obtain ⟨hc, hs⟩ := Finset.mem_filter.mp hv
  obtain ⟨hl, hch⟩ := mem_rootCandidates.mp hc
  obtain ⟨ρ, hρ⟩ := (solvableB_iff _).mp hs
  obtain ⟨θ, hθ⟩ : ∃ θ : Nat → Term Symbol,
      ∀ x, θ x = project S z ((ρ x).subst fun _ => .symbol z) := ⟨_, fun _ => rfl⟩
  have hθg : ∀ x y, Term.Absent y (θ x) := fun x y => by
    rw [hθ]
    exact (absent_project S z y _).mpr
      (absent_subst_of_ground (σ := fun _ => .symbol z) (fun _ _ => trivial) y (ρ x))
  have key : ∀ p a (hp : p < v.length), literalAt P j p = some a → R a.symbol →
      a.arg.subst θ = v[p] ∧ GroundWithin d v[p] := by
    intro p a hp ha hR
    have hmem := hch p hp
    simp only [rootChoices, ha, hR, ↓reduceIte] at hmem
    have hgv : GroundWithin d v[p] ∧ Over S v[p] := by
      rw [← mem_groundValues, groundValues, List.mem_toFinset]
      exact hmem
    have he := hρ _ (mem_rootEquations_of ha hR (List.getElem?_eq_getElem hp))
    dsimp only at he
    rw [subst_of_ground hgv.1.1] at he
    refine ⟨?_, hgv.1⟩
    calc a.arg.subst θ = a.arg.subst fun x => project S z ((ρ x).subst fun _ => .symbol z) :=
          congrArg a.arg.subst (funext hθ)
      _ = project S z ((a.arg.subst ρ).subst fun _ => .symbol z) := by
          rw [Term.subst_comp, project_subst S z _ _ (hS p a ha)]
      _ = v[p] := by rw [he, subst_of_ground hgv.1.1, project_of_over hgv.2]
  refine ⟨θ, hθg, fun x => by rw [hθ]; exact over_project hz _, fun p a ha hR => ?_, ?_⟩
  · have hp : p < v.length := hl ▸ lt_length_of_literalAt ha
    rw [(key p a hp ha hR).1]
    exact (key p a hp ha hR).2.2
  · refine List.ext_getElem (by rw [hl, length_rootTuple]) fun p hp _ => ?_
    simp only [rootTuple, List.getElem_map, List.getElem_range]
    have hmem := hch p hp
    unfold rootEntry
    unfold rootChoices at hmem
    cases ha : literalAt P j p with
    | none =>
      rw [ha] at hmem
      exact List.mem_singleton.mp hmem
    | some a =>
      rw [ha] at hmem
      dsimp only at hmem ⊢
      split_ifs at hmem ⊢ with hR
      · exact (key p a hp ha hR).1.symm
      · exact List.mem_singleton.mp hmem

end Start

/-! ## Joining children -/

/-- Whether the positions `r` of `j` and `r'` of `j'` hold partners on `R`. -/
def linkB (j : ι) (r : Nat) (j' : ι) (r' : Nat) : Bool :=
  match literalAt P j r, literalAt P j' r' with
  | some a, some b => decide (R a.symbol ∧ a.sign ≠ b.sign ∧ a.symbol = b.symbol) &&
      solvableB [(a.arg.rename (slot 0), b.arg.rename (slot 1))]
  | _, _ => false

variable {P R} in
/-- **Partners are decided by the unifier**. -/
theorem linkB_iff {j j' : ι} {r r' : Nat} :
    linkB P R j r j' r' = true ↔ ∃ a b, literalAt P j r = some a ∧ literalAt P j' r' = some b ∧
      R a.symbol ∧ a.Complementary b := by
  unfold linkB
  cases literalAt P j r with
  | none => simp
  | some a =>
    cases literalAt P j' r' with
    | none => simp
    | some b =>
      dsimp only
      rw [Bool.and_eq_true, decide_eq_true_eq, solvableB_iff]
      constructor
      · rintro ⟨⟨hR, hs, hf⟩, ρ, hρ⟩
        exact ⟨a, b, rfl, rfl, hR, (complementary_iff_solvable a b).mpr ⟨hs, hf, ρ, hρ⟩⟩
      · rintro ⟨a', b', ha, hb, hR, hc⟩
        cases ha
        cases hb
        obtain ⟨hs, hf, ρ, hρ⟩ := (complementary_iff_solvable a b).mp hc
        exact ⟨⟨hR, hs, hf⟩, ρ, hρ⟩

/-- The pairs of positions of the roots of `j` and `j'` that hold partners on `R`. -/
def linkPositions (j j' : ι) : Finset (Nat × Nat) :=
  ((Finset.range (P j).length) ×ˢ (Finset.range (P j').length)).filter fun rr =>
    linkB P R j rr.1 j' rr.2 = true

/-- **Joining a child**: the summary `y` of a child joined to the summary `x` of a parent, by a
link from the position `rr.1` of the root of the parent to the position `rr.2` of the root of the
child; the tuples of the parent that agree at `rr.1` with a tuple of the child at `rr.2`. -/
def attachSummary (x y : Summary ι Symbol) (rr : Nat × Nat) : Summary ι Symbol :=
  (x.1, insert rr.1 x.2.1, x.2.2.filter fun v => ∃ v' ∈ y.2.2, v[rr.1]? = v'[rr.2]?)

variable [DecidableEq ι]

/-- **One round of joining**: every summary of `s` joined to every summary of `s`, at two free
positions that hold partners. -/
def attachAll (s : Finset (Summary ι Symbol)) : Finset (Summary ι Symbol) :=
  s.biUnion fun x => s.biUnion fun y =>
    ((linkPositions P R x.1 y.1).filter fun rr => rr.1 ∉ x.2.1 ∧ rr.2 ∉ y.2.1).image
      (attachSummary x y)

/-! ## The summaries of all trees -/

section Saturation

variable (S : List Symbol) (d : Nat) (idx : List ι)

/-- The largest number of positions of an index of `idx`. -/
def maxPositions : Nat :=
  (idx.map fun j => (P j).length).foldr max 0

/-- The candidate tuples of the indices of `idx`. -/
def allCandidates : Finset (List (Term Symbol)) :=
  idx.toFinset.biUnion (rootCandidates P R z S d)

/-- Whether a summary has its index in `idx`, its positions below `maxPositions` and its tuples
among the candidates. -/
def summaryIn (x : Summary ι Symbol) : Bool :=
  decide (x.1 ∈ idx.toFinset ∧ x.2.1 ⊆ Finset.range (maxPositions P idx) ∧
    x.2.2 ⊆ allCandidates P R z S d idx)

/-- **The summaries of the trees**: the summaries of the single instances, joined until nothing
new appears; at most `|idx| 2^L 2^C` summaries pass `summaryIn`, for `L` positions and `C`
candidate tuples. -/
def treeSummaries : Finset (Summary ι Symbol) :=
  saturate (summaryIn P R z S d idx)
    (idx.toFinset.card * (2 ^ maxPositions P idx * 2 ^ (allCandidates P R z S d idx).card))
    (attachAll P R) (idx.toFinset.image fun j => (j, ∅, startTuples P R z S d j))

variable {P R z S d idx}

omit [DecidableEq Symbol] [DecidableEq ι] in
theorem length_le_maxPositions {j : ι} (hj : j ∈ idx) : (P j).length ≤ maxPositions P idx :=
  le_foldr_max (List.mem_map_of_mem hj)

/-- The summaries that pass `summaryIn` are at most `|idx| 2^L 2^C` in number, which stops the
saturation. -/
theorem card_le_of_summaryIn (s : Finset (Summary ι Symbol))
    (hs : ∀ x ∈ s, summaryIn P R z S d idx x = true) :
    s.card ≤
      idx.toFinset.card * (2 ^ maxPositions P idx * 2 ^ (allCandidates P R z S d idx).card) := by
  have hU : s ⊆ idx.toFinset ×ˢ ((Finset.range (maxPositions P idx)).powerset ×ˢ
      (allCandidates P R z S d idx).powerset) := fun x hx => by
    have h := of_decide_eq_true (hs x hx)
    exact Finset.mem_product.mpr
      ⟨h.1, Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr h.2.1, Finset.mem_powerset.mpr h.2.2⟩⟩
  have hc := Finset.card_le_card hU
  rwa [Finset.card_product, Finset.card_product, Finset.card_powerset, Finset.card_powerset,
    Finset.card_range] at hc

theorem summaryIn_start :
    ∀ x ∈ idx.toFinset.image (fun j => (j, ∅, startTuples P R z S d j)),
      summaryIn P R z S d idx x = true := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  exact decide_eq_true ⟨hj, Finset.empty_subset _,
    (Finset.filter_subset _ _).trans (Finset.subset_biUnion_of_mem _ hj)⟩

theorem summaryIn_treeSummaries :
    ∀ x ∈ treeSummaries P R z S d idx, summaryIn P R z S d idx x = true :=
  forall_mem_saturate _ _ _ _ (fun _ _ _ _ hk => hk) _ summaryIn_start

variable (P R z S d) in
/-- `v` is **a tuple of the root of `T`**: the tuple of the root under a family of `T` within
height `d` whose values are over `S`. -/
def IsRootTuple {α : Type w} [DecidableEq α] (T : AddressTree ι α) (v : List (Term Symbol)) :
    Prop :=
  ∃ F, AddressTree.FamilyWithin P R T d F ∧ (∀ a x, Over S (F a x)) ∧
    v = rootTuple P R z (T.label []) (F [])

variable (P R z S d) in
/-- **A summary realised by a step tree**: a well-formed step tree whose links join partners, of
the index of the summary at its root, whose root children are linked at positions of the
summary, and whose root tuples are tuples of the summary. -/
def Realised (x : Summary ι Symbol) : Prop :=
  ∃ T : AddressTree ι Nat, T.WellFormed ∧ T.Partners P R ∧ T.IsStepTree ∧ T.label [] = x.1 ∧
    (∀ y, [y] ∈ T.addresses → y ∈ x.2.1) ∧ ∀ v, IsRootTuple P R z S d T v → v ∈ x.2.2

/-! ## Every summary is realised by a tree -/

omit [DecidableEq ι] in
/-- A single instance realises the summary of its index. -/
theorem realised_start (hS : ∀ j p a, literalAt P j p = some a → Over S a.arg) (j : ι) :
    Realised P R z S d (j, ∅, startTuples P R z S d j) := by
  refine ⟨AddressTree.single j, AddressTree.single_wellFormed j,
    AddressTree.single_partners P R j, AddressTree.single_isStepTree j, rfl,
    fun y hy => by simp [AddressTree.single] at hy, ?_⟩
  rintro v ⟨F, hF, hFS, rfl⟩
  exact rootTuple_mem_startTuples (hS j) (fun x y => hF.ground [] x y) (hFS [])
    (fun p a ha hR => hF.heights (List.mem_singleton_self _) ha hR)

omit [DecidableEq ι] in
/-- Attaching the tree of a child to the tree of a parent realises the joined summary. -/
theorem realised_attach {x y : Summary ι Symbol} (hx : Realised P R z S d x)
    (hy : Realised P R z S d y) {rr : Nat × Nat} (hrr : rr ∈ linkPositions P R x.1 y.1)
    (h₁ : rr.1 ∉ x.2.1) (h₂ : rr.2 ∉ y.2.1) : Realised P R z S d (attachSummary x y rr) := by
  obtain ⟨T, hT, hp, hs, hl, hU, hV⟩ := hx
  obtain ⟨T', hT', hp', hs', hl', hU', hV'⟩ := hy
  obtain ⟨b, b', hbx, hby, hR, hc⟩ := linkB_iff.mp (Finset.mem_filter.mp hrr).2
  have hR' : R b'.symbol := hc.2.1 ▸ hR
  have hr : [rr.1] ∉ T.addresses := fun h => h₁ (hU _ h)
  have hr' : ∀ {w}, [w] ∈ T'.addresses → w ≠ rr.2 := fun h e => h₂ (e ▸ hU' _ h)
  have hb : literalAt P (T.label []) rr.1 = some b := by rw [hl]; exact hbx
  have hb' : literalAt P (T'.label []) rr.2 = some b' := by rw [hl']; exact hby
  refine ⟨T.attach T' rr.1 rr.2, hT.attach hT' hs hs' hr hr',
    AddressTree.Partners.attach hT hs hs' hr hp hp' ⟨b, b', hb, hb', hR, hc⟩,
    AddressTree.isStepTree_attach, by rw [AddressTree.attach_label_nil]; exact hl,
    fun w hw => ?_, ?_⟩
  · rcases AddressTree.singleton_mem_attach hw with hw | rfl
    · exact Finset.mem_insert_of_mem (hU w hw)
    · exact Finset.mem_insert_self _ _
  · rintro v ⟨F, hF, hFS, rfl⟩
    have hFl := hF.of_attach_left hT hs hr
    have hFr := hF.of_attach_right hs'
    rw [AddressTree.attach_label_nil, hl]
    refine Finset.mem_filter.mpr ⟨hV _ ⟨F, hFl, hFS, congrArg (rootTuple P R z · (F [])) hl.symm⟩,
      rootTuple P R z y.1 (F [rr.1]), hV' _ ⟨_, hFr, fun a x => hFS _ x,
        congrArg (rootTuple P R z · (F [rr.1])) hl'.symm⟩, ?_⟩
    rw [getElem?_rootTuple_of_literalAt hbx hR, getElem?_rootTuple_of_literalAt hby hR',
      hF.attach_link hT' hb hb']

/-- **Every summary is realised by a tree** whose root tuples it contains. -/
theorem realised_of_mem (hS : ∀ j p a, literalAt P j p = some a → Over S a.arg) :
    ∀ x ∈ treeSummaries P R z S d idx, Realised P R z S d x := by
  refine forall_mem_saturate _ _ _ _ (fun s hs x hx _ => ?_) _ fun x hx => ?_
  · obtain ⟨x₀, hx₀, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨x₁, hx₁, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨rr, hrr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hrr, h₁, h₂⟩ := Finset.mem_filter.mp hrr
    exact realised_attach (hs x₀ hx₀) (hs x₁ hx₁) hrr h₁ h₂
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact realised_start hS j

/-! ## Every tree has a summary -/

/-- **Every tree has its summary**: for a well-formed address tree whose links join partners,
some summary has the index of its root, positions at which children of its root are linked, and
only tuples of its root. -/
theorem exists_mem_treeSummaries (hidx : ∀ j, j ∈ idx) (hz : z ∈ S)
    (hS : ∀ j p a, literalAt P j p = some a → Over S a.arg) {α : Type w} [DecidableEq α] :
    ∀ (n : Nat) (T : AddressTree ι α), T.addresses.length ≤ n → T.WellFormed →
      T.Partners P R → ∃ x ∈ treeSummaries P R z S d idx, x.1 = T.label [] ∧
        (∀ p ∈ x.2.1, ∃ y, [y] ∈ T.addresses ∧ T.down [y] = p) ∧
        ∀ v ∈ x.2.2, IsRootTuple P R z S d T v
  | 0, T, hn, hT, _ => absurd hn (by have := List.length_pos_of_mem hT.root_mem; omega)
  | n + 1, T, hn, hT, hp => by
    by_cases hy : ∃ y, [y] ∈ T.addresses
    · obtain ⟨y, hy⟩ := hy
      obtain ⟨x₀, hx₀, hl₀, hU₀, hV₀⟩ := exists_mem_treeSummaries hidx hz hS n (T.remove y)
        (by have := AddressTree.length_remove_lt hy; omega) (hT.remove y) (hp.remove y)
      obtain ⟨x₁, hx₁, hl₁, hU₁, hV₁⟩ := exists_mem_treeSummaries hidx hz hS n (T.sub y)
        (by have := AddressTree.length_sub_lt hT hy; omega) (hT.sub y) (hp.sub y)
      obtain ⟨b, b', hb, hb', hR, hc⟩ := hp hy
      have hR' : R b'.symbol := hc.2.1 ▸ hR
      have hb₀ : literalAt P x₀.1 (T.down [y]) = some b := by rw [hl₀]; exact hb
      have hb₁ : literalAt P x₁.1 (T.up [y]) = some b' := by rw [hl₁]; exact hb'
      have hrr : (T.down [y], T.up [y]) ∈ linkPositions P R x₀.1 x₁.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (lt_length_of_literalAt hb₀),
            Finset.mem_range.mpr (lt_length_of_literalAt hb₁)⟩,
          linkB_iff.mpr ⟨b, b', hb₀, hb₁, hR, hc⟩⟩
      have h₁ : T.down [y] ∉ x₀.2.1 := fun h => by
        obtain ⟨w, hw, e⟩ := hU₀ _ h
        obtain ⟨hw, hne⟩ := AddressTree.mem_remove.mp hw
        have hwy : w = y := hT.siblings hw hy e
        subst hwy
        exact hne rfl
      have h₂ : T.up [y] ∉ x₁.2.1 := fun h => by
        obtain ⟨w, hw, e⟩ := hU₁ _ h
        obtain ⟨-, hw⟩ := (AddressTree.mem_sub.mp hw).resolve_left (List.cons_ne_nil w [])
        exact hT.apart (t := []) hw e
      have hk₀ := of_decide_eq_true (summaryIn_treeSummaries x₀ hx₀)
      refine ⟨attachSummary x₀ x₁ (T.down [y], T.up [y]), ?_, hl₀, ?_, ?_⟩
      · refine mem_saturate_of_mem _ _ _ card_le_of_summaryIn _ summaryIn_start
          (Finset.mem_biUnion.mpr ⟨x₀, hx₀, Finset.mem_biUnion.mpr ⟨x₁, hx₁,
            Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hrr, h₁, h₂⟩, rfl⟩⟩⟩)
          (decide_eq_true ⟨hk₀.1, Finset.insert_subset (Finset.mem_range.mpr
            ((lt_length_of_literalAt hb₀).trans_le
              (length_le_maxPositions (hidx _)))) hk₀.2.1,
            (Finset.filter_subset _ _).trans hk₀.2.2⟩)
      · intro p hp'
        rcases Finset.mem_insert.mp hp' with rfl | hp'
        · exact ⟨y, hy, rfl⟩
        · obtain ⟨w, hw, e⟩ := hU₀ p hp'
          exact ⟨w, (AddressTree.mem_remove.mp hw).1, e⟩
      · intro v hv
        obtain ⟨hv, v', hv', he⟩ := Finset.mem_filter.mp hv
        obtain ⟨F₀, hF₀, hF₀S, rfl⟩ := hV₀ v hv
        obtain ⟨F₁, hF₁, hF₁S, rfl⟩ := hV₁ v' hv'
        have he' : (rootTuple P R z (T.label []) (F₀ []))[T.down [y]]? =
            (rootTuple P R z (T.label [y]) (F₁ []))[T.up [y]]? := he
        refine ⟨AddressTree.glueFamily y F₀ F₁, hF₀.glue hF₁ fun {c c'} hc₁ hc₂ => ?_,
          fun a x => ?_, ?_⟩
        · rw [hb] at hc₁
          cases hc₁
          rw [hb'] at hc₂
          cases hc₂
          rw [getElem?_rootTuple_of_literalAt hb hR, getElem?_rootTuple_of_literalAt hb' hR']
            at he'
          exact Option.some.inj he'
        · unfold AddressTree.glueFamily
          split
          · exact hF₁S _ x
          · exact hF₀S _ x
        · rw [AddressTree.glueFamily_nil]
          rfl
    · have hall : ∀ a ∈ T.addresses, a = [] := fun a ha =>
        Classical.byContradiction fun hne => hy (hT.exists_singleton ha hne)
      refine ⟨(T.label [], ∅, startTuples P R z S d (T.label [])),
        subset_saturate _ _ _ _ (Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (hidx _), rfl⟩),
        rfl, fun p hp => absurd hp (Finset.notMem_empty p), fun v hv => ?_⟩
      obtain ⟨θ, hθg, hθS, hθd, rfl⟩ := exists_of_mem_startTuples hz (hS _) hv
      refine ⟨fun _ => θ, ⟨fun _ => hθg, fun hw => absurd (hall _ hw) (List.cons_ne_nil _ _),
        fun {a} ha {p b} hb hR => ?_⟩, fun _ => hθS, rfl⟩
      rw [hall a ha] at hb
      exact hθd p b hb hR

end Saturation

/-! ## Proposition 7.5(2) -/

/-- **The check of `H_d`**: every summary of the trees, over the alphabet of the programme, has a
tuple. It computes from `P`, `R`, `z`, `idx` and `d`. -/
def summaryCheck (idx : List ι) (d : Nat) : Bool :=
  decide (∀ x ∈ treeSummaries P R z (summaryAlphabet P z idx) d idx, x.2.2.Nonempty)

/-- **The check of `H_d` is correct** (Proposition 7.5(2), RES-075, of Paper IV at main 1bc4e5e9,
for all finite programmes): when `idx` lists every index, `summaryCheck` passes exactly when `P`
satisfies `H_d` on `R`. The symbol `z` plays the paper's `nil`. -/
theorem summaryCheck_iff {idx : List ι} (hidx : ∀ j, j ∈ idx) (d : Nat) :
    summaryCheck P R z idx d = true ↔ SatisfiesHeight P R d := by
  have hz : z ∈ summaryAlphabet P z idx := List.mem_cons_self
  have hS : ∀ j p a, literalAt P j p = some a → Over (summaryAlphabet P z idx) a.arg :=
    fun j _ _ ha => over_summaryAlphabet P z (hidx j) ha
  rw [summaryCheck, decide_eq_true_iff]
  constructor
  · intro hc
    by_contra h
    obtain ⟨T, hT, hp, hF⟩ := exists_treeCovering_of_not_satisfiesHeight z h
    obtain ⟨x, hx, -, -, hV⟩ := exists_mem_treeSummaries hidx hz hS _ T le_rfl hT hp
    obtain ⟨v, hv⟩ := hc x hx
    obtain ⟨F, hF', -, -⟩ := hV v hv
    exact hF ⟨F, hF'⟩
  · intro h x hx
    obtain ⟨T, hT, hp, -, -, -, hV⟩ := realised_of_mem hS x hx
    obtain ⟨F, hF⟩ := hT.hasGroundUnifier_iff.mp (h _ (hT.isMatching hp))
    exact ⟨_, hV _ ⟨_, hF.project hS z, fun _ _ => over_project hz _, rfl⟩⟩

/-- **`H_d` is decidable** for a finite programme, with its indices listed in `idx`
(Proposition 7.5(2), RES-075, of Paper IV at main 1bc4e5e9): by `summaryCheck`, through
`decidable_of_iff`. -/
def decideSatisfiesHeight {idx : List ι} (hidx : ∀ j, j ∈ idx) (d : Nat) :
    Decidable (SatisfiesHeight P R d) :=
  decidable_of_iff _ (summaryCheck_iff P R z hidx d)

end Summaries

end Matchings
end Contraction
