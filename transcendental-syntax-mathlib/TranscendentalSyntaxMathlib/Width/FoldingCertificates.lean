import TranscendentalSyntaxMathlib.Width.AddressPumping
import TranscendentalSyntaxMathlib.Width.Folding
import TranscendentalSyntaxMathlib.Width.ForcedLabels
import TranscendentalSyntaxMathlib.Width.SitePaths

/-!
# Folding certificates

Proposition 7.9, "Folding certificates" (RES-079), of Paper IV (Resources) at main c21fa109,
Section 7.4 ("Folding"), with its proof in Appendix A.6: a finite programme `P` violates (H) on
`R` exactly when the address automaton has one of the following runs.
* **(A)** (`IsRunA`): a run from `((r, ω, ↑), Λ)` to `((r', ω', ↓), Λ)` whose route folding
  accepts from the singletons, where `t_r|_ω` and `t_{r'}|_{ω'}` are two different symbols, or a
  symbol and a pair.
* **(B)** (`IsRunB`): a closed run from a situation with the stack `Λ` to one with a nonempty
  stack, whose route folding accepts when its first and last visits are required to share an
  instance.

* **If** (`IsRunA.not_satisfiesH`, `IsRunB.not_satisfiesH`): folding gives a matching that
  realises the run (Lemma 7.8, `accepts_iff`). Under a unifier, all the situations of the run
  denote one term (Lemma 7.7(1), `Realises.denote_eq`). For (A), the two ends denote terms with
  different labels (`Realises.not_solvable_of_labels`); for (B), the last situation denotes, as a
  proper subterm, the term that the first one denotes (`Realises.not_solvable_of_closed`).
* **Only if** (`exists_isRunA_or_isRunB`): take a matching that is not solvable. By Lemma A.29
  (`solvable_iff_forced`), either some site has two different labels forced at it, or the sites
  at which a label is forced have unbounded depth.
  - In the first case, a path joins two labelled sites with different labels, and Lemma A.30
    (`exists_realises_down_of_path`) gives a run between them that the matching realises; folding
    accepts its route (`isRunA_of_realises`).
  - In the second case, Lemma A.30 (`exists_realises_root_of_path`) gives a realised run from
    the empty stack to a stack of at least `n_Γ` letters. Two of the last situations with the
    stack lengths up to `n_Γ` have one instance and one state, and the segment between them,
    without the bottom of its stacks, is a run (B) (`exists_isRunB_of_realises`,
    `isRunB_of_realises`).
* **Proposition 7.9** (`not_satisfiesH_iff`).

**Readings.** The symbols are of any type, and the clauses carry no weights; the paper's
programme is over the infinite set of symbols of Paper III, whatever its weights. A unifier need
not be ground: where the paper's proof takes a ground unifier, any unifier gives the same
contradiction. A route is the list of the steps of the visits of the run (`visitSteps`), and its
partitions are given by relations on the visits; in (B), the first and last visits are related.
For the paper's `n_Γ`, the number of triples of an instance, a place and a direction, the bound
used is the number of instances times `2|P|`, twice the number of places on `R` of all the
indices (`card_states_le`). In the second case, the paper first takes a labelled site joined to
sites of every depth; one forced site deep enough is enough here.

Uses, from the core: `Interaction` with `instances`, `literal` and `Solvable`, `Occurrence` with
`inst` and `pos`, `Clause`, `Literal.arg`, `Term` with its constructors, `rename` and `subst`,
`slot`. From this package: `Width/AddressAutomaton.lean` (`Direction.up`, `Direction.down`,
`State` with `index`, `pos`, `addr` and `dir`, `Situation` with `state` and `stack`, `IsRun`,
`IsRun.atPlace`, `Realises` with `index`, `visit` and `link`, `IsClosed`, `denote`,
`Realises.denote_eq`, `states`, `mem_states`, `card_states_le`, `subtermAt_append`,
`subtermAt_rename_subst`), `Width/AddressPumping.lean` (`dropBottom`, `Transition.dropBottom`,
`lastAt`, `IsRun.lastAt_spec`, `IsRun.lastAt_lt_lastAt`, `IsRun.le_length_of_lastAt_le`),
`Width/RunMatchings.lean` (`visitOf`, `visitOf_zero`, `visitSteps`, `firstOf`, `firstOf_zero`),
`Width/RunRoutes.lean` (`IsRun.isRoute_visitSteps`, `Realises.realisesRoute`,
`RealisesRoute.realises`, `Realises.eq_firstOf`), `Width/Folding.lean` (`Accepts`,
`accepts_iff`), `Width/SiteGraphs.lean` (`SiteLabel`, `labelOf`, `labelOf_subst`,
`LabelledSite`, `SiteMove`, `SiteMove.symm`, `ForcedAt`), `Width/ForcedLabels.lean`
(`solvable_iff_forced`), `Width/SitePaths.lean` (`exists_realises_down_of_path`,
`exists_realises_root_of_path`), `Width/RouteFlows.lean` (`argAt`, `literal_eq_literalAt`),
`Width/CycleRankOne.lean` (`argAt_of_literalAt`, `sizeOnR`), `Width/TreeCoverings.lean`
(`subtermAt_rename`), `Width/Rounds.lean` (`Address`, `subtermAt`, `length_add_height_le`) and
`Width/Matchings.lean` (`IsMatching`, `SatisfiesH`). From Mathlib: `Fintype`,
`Relation.ReflTransGen` with `refl`, `tail`, `head` and `trans`, `Set.MapsTo`, `Finset.card`,
`Finset.range`, `Finset.mem_range`, `Finset.card_range`, the product of finsets (`×ˢ`),
`Finset.mem_product`, `Finset.card_product`, `Finset.mem_coe`,
`Finset.exists_ne_map_eq_of_card_lt_of_maps_to`, `le_rfl`, `LE.le.trans`, `LT.lt.le`. From
Lean's library, besides the rules of equality and of the connectives: `congrArg`, `Prod.mk.inj`,
`Classical.byContradiction`, `Option.some.injEq`, `Option.map_eq_some_iff`, `List.length`,
`List.take`, `List.getElem?_eq_some_iff`, `List.reverse_nil`, `List.nil_append`,
`List.length_reverse`, `List.length_nil`, `List.length_take`, `List.take_zero`,
`List.eq_nil_of_length_eq_zero`, `Nat.zero_le`, `Nat.add_zero`, `Nat.sub_self`,
`Nat.add_sub_of_le`, `Nat.le_of_lt`, `Nat.lt_of_not_le`, `Nat.lt_or_gt_of_ne`,
`Nat.mul_le_mul_left`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Labelled sites -/

section Sites

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}

/-- A renaming keeps the label of a term. -/
theorem labelOf_rename (f : Nat → Nat) (u : Term Symbol) : labelOf (u.rename f) = labelOf u := by
  cases u with
  | var _ => rfl
  | symbol _ => rfl
  | pair _ _ => rfl

/-- A site has one label. -/
theorem LabelledSite.label_eq {t : Occurrence × Address} {ℓ ℓ' : SiteLabel Symbol}
    (h : LabelledSite P R Γ t ℓ) (h' : LabelledSite P R Γ t ℓ') : ℓ = ℓ' := by
  obtain ⟨u, ⟨a, ha, -, hu⟩, hl⟩ := h
  obtain ⟨u', ⟨a', ha', -, hu'⟩, hl'⟩ := h'
  rw [ha, Option.some.injEq] at ha'
  subst ha'
  rw [hu, Option.some.injEq] at hu'
  subst hu'
  rw [hl, Option.some.injEq] at hl'
  exact hl'

/-- **The place of a labelled site, read in the clause**: at the index `j` of its instance, the
argument of its position has at its address a subterm with its label. -/
theorem LabelledSite.exists_argAt {o : Occurrence} {ω : Address} {ℓ : SiteLabel Symbol} {j : ι}
    (h : LabelledSite P R Γ (o, ω) ℓ) (hj : Γ.instances[o.inst]? = some j) :
    ∃ u, subtermAt (argAt P j o.pos) ω = some u ∧ labelOf u = some ℓ := by
  obtain ⟨u, ⟨a, ha, -, hu⟩, hl⟩ := h
  change Γ.literal P o = some a at ha
  change subtermAt (a.arg.rename (slot o.inst)) ω = some u at hu
  rw [literal_eq_literalAt hj] at ha
  rw [subtermAt_rename] at hu
  obtain ⟨u₀, hu₀, rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [labelOf_rename] at hl
  exact ⟨u₀, by rw [argAt_of_literalAt ha]; exact hu₀, hl⟩

end Sites

namespace AddressAutomaton

/-! ## The two kinds of runs -/

section Runs

variable (P : ι → Clause Symbol) (R : Symbol → Prop)

/-- **A run (A)** (Proposition 7.9): a run from `((r, ω, ↑), Λ)` to `((r', ω', ↓), Λ)` whose
route folding accepts, from the singletons, where `t_r|_ω` and `t_{r'}|_{ω'}` have different
labels: two different symbols, or a symbol and a pair. -/
def IsRunA (s : Nat → Situation ι) (n : Nat) : Prop :=
  IsRun P R s n ∧ (s 0).stack = [] ∧ (s 0).state.dir = .up ∧ (s n).stack = [] ∧
    (s n).state.dir = .down ∧
    (∃ u u' ℓ ℓ', subtermAt (argAt P (s 0).state.index (s 0).state.pos) (s 0).state.addr = some u ∧
      subtermAt (argAt P (s n).state.index (s n).state.pos) (s n).state.addr = some u' ∧
      labelOf u = some ℓ ∧ labelOf u' = some ℓ' ∧ ℓ ≠ ℓ') ∧
    Accepts (visitSteps s n) fun _ _ => False

/-- **A run (B)** (Proposition 7.9): a closed run from a situation with the empty stack to one
with a nonempty stack, whose route folding accepts when its first and last visits are required to
share an instance. -/
def IsRunB (s : Nat → Situation ι) (n : Nat) : Prop :=
  IsRun P R s n ∧ (s 0).stack = [] ∧ IsClosed s n ∧ (s n).stack ≠ [] ∧
    Accepts (visitSteps s n) fun a b => a = 0 ∧ b = visitOf s n

end Runs

/-! ## If: the runs show that (H) fails -/

section If

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {s : Nat → Situation ι} {n : Nat}

/-- A situation with the empty stack, given an instance, denotes the subterm at its place of the
argument, renamed by the instance and substituted. -/
theorem denote_of_stack_nil (θ : Nat → Term Symbol) (γ : Nat) {x : Situation ι}
    (hx : x.stack = []) {u : Term Symbol}
    (hu : subtermAt (argAt P x.state.index x.state.pos) x.state.addr = some u) :
    denote P θ γ x = some ((u.rename (slot γ)).subst θ) := by
  simp only [denote, hx, List.reverse_nil, List.nil_append]
  exact subtermAt_rename_subst (slot γ) θ hu

/-- **The ends of a run (A) show that the matching is not solvable**: under a unifier, the first
and last situations would denote one term (Lemma 7.7(1)), whose label would be both labels. -/
theorem Realises.not_solvable_of_labels (hs : IsRun P R s n) {γ : Nat → Nat}
    (h : Realises Γ s n γ) (h₀ : (s 0).stack = []) (hn : (s n).stack = [])
    {u u' : Term Symbol} {ℓ ℓ' : SiteLabel Symbol}
    (hu : subtermAt (argAt P (s 0).state.index (s 0).state.pos) (s 0).state.addr = some u)
    (hu' : subtermAt (argAt P (s n).state.index (s n).state.pos) (s n).state.addr = some u')
    (hl : labelOf u = some ℓ) (hl' : labelOf u' = some ℓ') (hne : ℓ ≠ ℓ') :
    ¬ Γ.Solvable P := by
  rintro ⟨θ, hθ⟩
  have hd := Realises.denote_eq hs h hθ n le_rfl
  rw [denote_of_stack_nil θ (γ n) hn hu', denote_of_stack_nil θ (γ 0) h₀ hu,
    Option.some.injEq] at hd
  have h₁ : labelOf ((u'.rename (slot (γ n))).subst θ) = some ℓ' :=
    labelOf_subst θ (by rw [labelOf_rename]; exact hl')
  have h₂ : labelOf ((u.rename (slot (γ 0))).subst θ) = some ℓ :=
    labelOf_subst θ (by rw [labelOf_rename]; exact hl)
  rw [hd, h₂, Option.some.injEq] at h₁
  exact hne h₁

/-- **A closed run that pumps shows that the matching is not solvable**: a closed run from the
empty stack to a nonempty one, its first and last situations given one instance. Under a unifier,
the last situation would denote, as a proper subterm, the term that the first one denotes. -/
theorem Realises.not_solvable_of_closed (hs : IsRun P R s n) {γ : Nat → Nat}
    (h : Realises Γ s n γ) (hγ : γ n = γ 0) (hc : IsClosed s n) (h₀ : (s 0).stack = [])
    (hn : (s n).stack ≠ []) : ¬ Γ.Solvable P := by
  rintro ⟨θ, hθ⟩
  have hd := Realises.denote_eq hs h hθ n le_rfl
  obtain ⟨-, u, hu⟩ := hs.atPlace 0 (Nat.zero_le _)
  rw [denote_of_stack_nil θ (γ 0) h₀ hu] at hd
  have hv := subtermAt_rename_subst (slot (γ 0)) θ hu
  simp only [denote, hγ, show (s n).state = (s 0).state from hc] at hd
  rw [subtermAt_append, hv] at hd
  -- a term equal to one of its subterms, at an address as long as the last stack
  have hlen := length_add_height_le hd
  simp only [List.length_reverse] at hlen
  exact hn (List.eq_nil_of_length_eq_zero (by omega))

/-- **A run (A) shows that (H) fails** (Proposition 7.9, if): folding gives a matching that
realises it (Lemma 7.8), and that matching is not solvable. -/
theorem IsRunA.not_satisfiesH (h : IsRunA P R s n) : ¬ SatisfiesH P R := by
  obtain ⟨hs, h₀, -, hn, -, ⟨u, u', ℓ, ℓ', hu, hu', hl, hl', hne⟩, hacc⟩ := h
  obtain ⟨Γ, δ, hΓ, hr, -⟩ := (accepts_iff hs.isRoute_visitSteps).mp hacc
  exact fun hH => (hr.realises hs).not_solvable_of_labels hs h₀ hn hu hu' hl hl' hne (hH Γ hΓ)

/-- **A run (B) shows that (H) fails** (Proposition 7.9, if): folding gives a matching that
realises it with its first and last visits given one instance (Lemma 7.8), and that matching is
not solvable. -/
theorem IsRunB.not_satisfiesH (h : IsRunB P R s n) : ¬ SatisfiesH P R := by
  obtain ⟨hs, h₀, hc, hn, hacc⟩ := h
  obtain ⟨Γ, δ, hΓ, hr, hB⟩ := (accepts_iff hs.isRoute_visitSteps).mp hacc
  have hγ : δ (visitOf s n) = δ (visitOf s 0) := by
    rw [visitOf_zero]
    exact (hB 0 (visitOf s n) ⟨rfl, rfl⟩).symm
  exact fun hH => (hr.realises hs).not_solvable_of_closed hs hγ hc h₀ hn (hH Γ hΓ)

end If

/-! ## Only if: the runs of a matching that is not solvable -/

section OnlyIf

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}

/-- **A realised run between two labelled sites with different labels is a run (A)**
(proof of Proposition 7.9). -/
theorem isRunA_of_realises (hΓ : IsMatching P R Γ) {s : Nat → Situation ι} {n : Nat}
    {γ : Nat → Nat} (hs : IsRun P R s n) (h : Realises Γ s n γ) {o₀ o : Occurrence}
    {ω₀ ω : Address} {ℓ ℓ' : SiteLabel Symbol} {j₀ j : ι}
    (h₀ : s 0 = ⟨⟨j₀, o₀.pos, ω₀, .up⟩, []⟩) (hγ₀ : γ 0 = o₀.inst)
    (hn : s n = ⟨⟨j, o.pos, ω, .down⟩, []⟩) (hγn : γ n = o.inst)
    (hl₀ : LabelledSite P R Γ (o₀, ω₀) ℓ) (hl : LabelledSite P R Γ (o, ω) ℓ') (hne : ℓ ≠ ℓ') :
    IsRunA P R s n := by
  have hj₀ : Γ.instances[o₀.inst]? = some j₀ := by
    rw [← hγ₀, h.index 0 (Nat.zero_le _)]
    simp [h₀]
  have hj : Γ.instances[o.inst]? = some j := by
    rw [← hγn, h.index n le_rfl]
    simp [hn]
  obtain ⟨u, hu, hlu⟩ := hl₀.exists_argAt hj₀
  obtain ⟨u', hu', hlu'⟩ := hl.exists_argAt hj
  refine ⟨hs, by simp [h₀], by simp [h₀], by simp [hn], by simp [hn],
    ⟨u, u', ℓ, ℓ', by rw [h₀]; exact hu, by rw [hn]; exact hu', hlu, hlu', hne⟩, ?_⟩
  exact (accepts_iff hs.isRoute_visitSteps).mpr
    ⟨Γ, _, hΓ, h.realisesRoute hs, fun _ _ hf => hf.elim⟩

/-- **A realised segment that pumps gives a run (B)** (proof of Proposition 7.9): let two
situations `a < b` of a realised run have one state and one instance, the stack `L` letters at
`a` and more at `b`, and no stack with fewer than `L` letters in between. Then the segment
between them, without the bottom `L` letters of its stacks, is a run (B). -/
theorem isRunB_of_realises (hΓ : IsMatching P R Γ) {s : Nat → Situation ι} {n : Nat}
    {γ : Nat → Nat} (hs : IsRun P R s n) (h : Realises Γ s n γ) {a b L : Nat} (hab : a < b)
    (hb : b ≤ n) (hst : (s b).state = (s a).state) (hγ : γ b = γ a)
    (hL : ∀ k, a ≤ k → k ≤ b → L ≤ (s k).stack.length) (ha : (s a).stack.length = L)
    (hbL : L < (s b).stack.length) :
    IsRunB P R (fun k => dropBottom L (s (a + k))) (b - a) := by
  have hr : IsRun P R (fun k => dropBottom L (s (a + k))) (b - a) :=
    ⟨hs.atPlace a (by omega), fun k hk => (hs.2 (a + k) (by omega)).dropBottom
      (hL _ (by omega) (by omega)) (hL _ (by omega) (by omega))⟩
  have hreal : Realises Γ (fun k => dropBottom L (s (a + k))) (b - a) fun k => γ (a + k) :=
    ⟨fun k hk => h.index (a + k) (by omega), fun k hk hc => h.visit (a + k) (by omega) hc,
      fun k hk hc => h.link (a + k) (by omega) hc⟩
  have hend : a + (b - a) = b := Nat.add_sub_of_le hab.le
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · show (s (a + 0)).stack.take ((s (a + 0)).stack.length - L) = []
    rw [Nat.add_zero, ha, Nat.sub_self, List.take_zero]
  · show (s (a + (b - a))).state = (s (a + 0)).state
    rw [hend, Nat.add_zero]
    exact hst
  · show (s (a + (b - a))).stack.take ((s (a + (b - a))).stack.length - L) ≠ []
    rw [hend]
    intro hnil
    have hl := congrArg List.length hnil
    rw [List.length_take] at hl
    simp only [List.length_nil] at hl
    omega
  · refine (accepts_iff hr.isRoute_visitSteps).mpr ⟨Γ, _, hΓ, hreal.realisesRoute hr, ?_⟩
    rintro x y ⟨rfl, rfl⟩
    show γ (a + firstOf _ 0) = γ (a + firstOf _ (visitOf _ (b - a)))
    rw [firstOf_zero, ← hreal.eq_firstOf le_rfl]
    show γ (a + 0) = γ (a + (b - a))
    rw [hend, Nat.add_zero, hγ]

variable [Fintype ι]

/-- **A realised run that pumps gives a run (B)** (proof of Proposition 7.9): if a run that a
matching realises goes from the empty stack to a stack with at least as many letters as the
number of instances of the matching times `2|P|`, then some segment of it, without the bottom of
its stacks, is a run (B). -/
theorem exists_isRunB_of_realises (hΓ : IsMatching P R Γ) {s : Nat → Situation ι} {n : Nat}
    {γ : Nat → Nat} (hs : IsRun P R s n) (h : Realises Γ s n γ) (h₀ : (s 0).stack = [])
    (hlen : Γ.instances.length * (2 * sizeOnR P R) ≤ (s n).stack.length) :
    ∃ s' n', IsRunB P R s' n' := by
  classical
  generalize hN : Γ.instances.length * (2 * sizeOnR P R) = N at hlen
  have h0 : (s 0).stack.length = 0 := congrArg List.length h₀
  have hrange : ∀ m, m ≤ N → (s 0).stack.length ≤ m ∧ m ≤ (s n).stack.length :=
    fun m hm => ⟨by omega, by omega⟩
  -- the instance and the state of the last situation with `m` letters
  have hmaps : Set.MapsTo (fun m => (γ (lastAt s 0 n m), (s (lastAt s 0 n m)).state))
      (Finset.range (N + 1) : Set Nat)
      ((Finset.range Γ.instances.length ×ˢ states P R : Finset (Nat × State ι)) :
        Set (Nat × State ι)) := by
    intro m hm
    have hm' : m ≤ N := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp hm)
      omega
    obtain ⟨-, h₂, -⟩ := hs.lastAt_spec (Nat.zero_le n) le_rfl (hrange m hm').1 (hrange m hm').2
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
    · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp (h.index _ h₂)
      exact hlt
    · exact mem_states (hs.atPlace _ h₂)
  have hcard : (Finset.range Γ.instances.length ×ˢ states P R).card <
      (Finset.range (N + 1)).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have := Nat.mul_le_mul_left Γ.instances.length (card_states_le (P := P) (R := R))
    omega
  obtain ⟨m, hm, m', hm', hne, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  -- the segment between the last situations of the two lengths
  have key : ∀ m m', m < m' → m' ≤ N →
      (γ (lastAt s 0 n m), (s (lastAt s 0 n m)).state) =
        (γ (lastAt s 0 n m'), (s (lastAt s 0 n m')).state) → ∃ s' n', IsRunB P R s' n' := by
    intro m m' hmm hm' hfe
    have hm : m ≤ N := by omega
    obtain ⟨hγ, hst⟩ := Prod.mk.inj hfe
    obtain ⟨-, -, ha⟩ := hs.lastAt_spec (Nat.zero_le n) le_rfl (hrange m hm).1 (hrange m hm).2
    obtain ⟨-, hb₂, hb⟩ := hs.lastAt_spec (Nat.zero_le n) le_rfl (hrange m' hm').1
      (hrange m' hm').2
    have hlt := hs.lastAt_lt_lastAt (Nat.zero_le n) le_rfl (hrange m hm).1 hmm (hrange m' hm').2
    exact ⟨_, _, isRunB_of_realises hΓ hs h hlt hb₂ hst.symm hγ.symm
      (fun k hk hk' => hs.le_length_of_lastAt_le (Nat.zero_le n) le_rfl (hrange m hm).1
        (hrange m hm).2 hk (hk'.trans hb₂)) ha (by omega)⟩
  have hm₁ := Finset.mem_range.mp hm
  have hm₁' := Finset.mem_range.mp hm'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact key m m' hlt (by omega) hfe
  · exact key m' m hlt (by omega) hfe.symm

/-- **The runs of a matching that is not solvable** (Proposition 7.9, only if): the address
automaton has a run (A) or a run (B). -/
theorem exists_isRunA_or_isRunB (hΓ : IsMatching P R Γ) (h : ¬ Γ.Solvable P) :
    (∃ s n, IsRunA P R s n) ∨ ∃ s n, IsRunB P R s n := by
  classical
  have hn : ¬ ((∀ t ℓ ℓ', ForcedAt P R Γ t ℓ → ForcedAt P R Γ t ℓ' → ℓ = ℓ') ∧
      ∃ n, ∀ t ℓ, ForcedAt P R Γ t ℓ → t.2.length ≤ n) := fun h' =>
    h ((solvable_iff_forced hΓ).mpr h')
  by_cases hU : ∀ t ℓ ℓ', ForcedAt P R Γ t ℓ → ForcedAt P R Γ t ℓ' → ℓ = ℓ'
  · -- the sites at which a label is forced have unbounded depth
    have hB : ¬ ∃ n, ∀ t ℓ, ForcedAt P R Γ t ℓ → t.2.length ≤ n := fun hb => hn ⟨hU, hb⟩
    obtain ⟨t, ℓ, ht, hlen⟩ : ∃ t ℓ, ForcedAt P R Γ t ℓ ∧
        Γ.instances.length * (2 * sizeOnR P R) ≤ t.2.length := by
      by_contra hc
      exact hB ⟨Γ.instances.length * (2 * sizeOnR P R), fun t ℓ ht =>
        Nat.le_of_lt (Nat.lt_of_not_le fun hle => hc ⟨t, ℓ, ht, hle⟩)⟩
    obtain ⟨⟨o₀, ω₀⟩, h₀, hp⟩ := ht
    obtain ⟨o, ω⟩ := t
    obtain ⟨j₀, j, d, s, n, γ, hs, hr, hs₀, -, hsn, -⟩ := exists_realises_root_of_path hΓ h₀ hp
    refine Or.inr (exists_isRunB_of_realises hΓ hs hr (by rw [hs₀]) ?_)
    rw [hsn]
    simpa using hlen
  · -- two different labels are forced at one site
    obtain ⟨t, ℓ, ℓ', ht, ht', hne⟩ : ∃ t ℓ ℓ', ForcedAt P R Γ t ℓ ∧ ForcedAt P R Γ t ℓ' ∧
        ℓ ≠ ℓ' := by
      by_contra hc
      exact hU fun t ℓ ℓ' h h' => Classical.byContradiction fun hne => hc ⟨t, ℓ, ℓ', h, h', hne⟩
    obtain ⟨⟨o₀, ω₀⟩, h₀, hp⟩ := ht
    obtain ⟨⟨o₁, ω₁⟩, h₁, hp₁⟩ := ht'
    -- the moves go both ways, so paths do
    have hrev : ∀ {x y}, Relation.ReflTransGen (SiteMove P R Γ) x y →
        Relation.ReflTransGen (SiteMove P R Γ) y x := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hm ih => exact Relation.ReflTransGen.head hm.symm ih
    have hpath := hp.trans (hrev hp₁)
    have hne' : (o₁, ω₁) ≠ (o₀, ω₀) := by
      intro he
      rw [he] at h₁
      exact hne (h₀.label_eq h₁)
    obtain ⟨j₀, j, s, n, γ, hs, hr, hs₀, hγ₀, hsn, hγn⟩ :=
      exists_realises_down_of_path hΓ h₀ hpath h₁ hne'
    exact Or.inl ⟨s, n, isRunA_of_realises hΓ hs hr hs₀ hγ₀ hsn hγn h₀ h₁ hne⟩

/-- **Proposition 7.9** ("Folding certificates", RES-079): a finite programme violates (H) on `R`
exactly when the address automaton has a run (A) or a run (B). -/
theorem not_satisfiesH_iff :
    ¬ SatisfiesH P R ↔ (∃ s n, IsRunA P R s n) ∨ ∃ s n, IsRunB P R s n := by
  constructor
  · intro h
    obtain ⟨Γ, hΓ, hns⟩ : ∃ Γ, IsMatching P R Γ ∧ ¬ Γ.Solvable P := by
      by_contra hc
      exact h fun Γ hΓ => Classical.byContradiction fun hs => hc ⟨Γ, hΓ, hs⟩
    exact exists_isRunA_or_isRunB hΓ hns
  · rintro (⟨s, n, h⟩ | ⟨s, n, h⟩)
    · exact h.not_satisfiesH
    · exact h.not_satisfiesH

end OnlyIf

end AddressAutomaton
end Matchings
end Contraction
