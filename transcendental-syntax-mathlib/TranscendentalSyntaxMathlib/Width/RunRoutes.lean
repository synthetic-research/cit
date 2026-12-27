import TranscendentalSyntaxMathlib.Width.RunMatchings

/-!
# The routes of the runs of the address automaton

Paper IV (Resources) at main 2318641a, Section 7.4 ("Folding"), the paragraph before
Lemma 7.8 ("Folding", RES-078): a run with internal switches must be folded before it means
anything, and folding reads only the route of the run.

* **Routes** (`IsRoute`, `HalfCrossing`, `IsPathWalk.isRoute`): a route of `n` visits is a list
  `W` of `n` steps, an index each, read as the visits of a run. Crossing `k`, for `k + 1 < n`,
  joins the port `(k, r)`, where `r` is the exit of `W[k]`, the position at which visit `k` is
  left, to the port `(k + 1, r')`, where `r'` is the entry of `W[k+1]`, the position at which
  visit `k + 1` is entered; `r` and `r'` are partners. The entry of the first step and the exit of
  the last one are not read. `HalfCrossing W a p b q` reads each crossing both ways: from visit
  `a` at the position `p` to visit `b` at the position `q`. A path of steps is a route.
* **Realisation** (`RealisesRoute`, `RealisesRoute.linked`): a matching realises a route when each
  visit is given an instance of its index so that each crossing follows a link between the
  occurrences of its ports; read both ways, a crossing then follows a link.
* **The route of a run** (`IsRun.isRoute_visitSteps`, `Realises.realisesRoute`,
  `RealisesRoute.realises`, `IsRun.exists_realises_iff`): the steps of the visits of a run form
  its route, and a matching realises a run exactly when it realises its route, each situation
  given the instance of its visit. So folding may read the route alone.

Uses, from the core: `Interaction` with `instances`, `Linked` and `Linked.symm`;
`Literal.Complementary`. From this package: `Width/AddressAutomaton.lean` (`Situation`, `IsRun`,
`Realises`, `Transition.crossing_spec`), `Width/RunMatchings.lean` (`IsPathWalk`, `visitOf`,
`visitOf_mono`, `visitOf_succ_of_crossing`, `visitOf_succ_of_not_crossing`, `visitOf_firstOf`,
`visit_induction`, `firstOf`, `firstOf_le`, `firstOf_spec`, `crossing_out_of_visit`,
`visitSteps`, `length_visitSteps`, `getElem?_visitSteps`,
`eq_of_getElem?_visitSteps`, `IsRun.visitStep_crossing`, `IsRun.index_eq_firstOf`),
`Width/WalkMatchings.lean` (`Step`, `exitAt`, `entryAt`, `exitAt_eq`, `entryAt_eq`) and
`Width/RouteFlows.lean` (`literalAt`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

namespace AddressAutomaton

/-! ## Routes -/

/-- **A route** of `P` on `R` (Section 7.4, before Lemma 7.8): a list of steps, read as the
visits of a run, whose crossings join partners: the exit of each step, the position at which its
visit is left, is a partner of the entry of the next one, the position at which the next visit is
entered. -/
def IsRoute (P : ι → Clause Symbol) (R : Symbol → Prop) (W : List (Step ι)) : Prop :=
  ∀ k s s', W[k]? = some s → W[k + 1]? = some s' →
    ∃ a b, literalAt P s.index s.exit = some a ∧ literalAt P s'.index s'.entry = some b ∧
      R a.symbol ∧ a.Complementary b

/-- **The crossings of a route, read both ways** (Section 7.4, before Lemma 7.8): crossing `k`
meets visit `k` at the exit of its step and leads to visit `k + 1` at the entry of its step; read
backwards, it meets visit `k + 1` there and leads back. -/
def HalfCrossing (W : List (Step ι)) (a p b q : Nat) : Prop :=
  (b = a + 1 ∧ b < W.length ∧ p = exitAt W a ∧ q = entryAt W b) ∨
    (a = b + 1 ∧ a < W.length ∧ p = entryAt W a ∧ q = exitAt W b)

/-- A crossing read one way is read backwards the other way. -/
theorem HalfCrossing.symm {W : List (Step ι)} {a p b q : Nat} (h : HalfCrossing W a p b q) :
    HalfCrossing W b q a p := by
  rcases h with ⟨rfl, hb, rfl, rfl⟩ | ⟨rfl, ha, rfl, rfl⟩
  · exact Or.inr ⟨rfl, hb, rfl, rfl⟩
  · exact Or.inl ⟨rfl, ha, rfl, rfl⟩

/-- Both ends of a crossing are visits. -/
theorem HalfCrossing.lt {W : List (Step ι)} {a p b q : Nat} (h : HalfCrossing W a p b q) :
    a < W.length ∧ b < W.length := by
  rcases h with ⟨rfl, hb, -, -⟩ | ⟨rfl, ha, -, -⟩ <;> omega

/-- **A path of steps is a route.** -/
theorem IsPathWalk.isRoute {P : ι → Clause Symbol} {R : Symbol → Prop} {W : List (Step ι)}
    (h : IsPathWalk P R W) : IsRoute P R W :=
  h.partners

/-- **A matching realises a route** (Section 7.4, before Lemma 7.8, as it realises a run): each
visit `k` is given an instance `γ k` of its index, so that each crossing follows a link between
the occurrences of its two ports. -/
structure RealisesRoute (Γ : TranscendentalSyntax.Interaction ι) (W : List (Step ι))
    (γ : Nat → Nat) : Prop where
  /-- Each visit is given an instance of its index. -/
  index : ∀ k < W.length, Γ.instances[γ k]? = W[k]?.map Step.index
  /-- Each crossing follows a link. -/
  link : ∀ k, k + 1 < W.length → Γ.Linked ⟨γ k, exitAt W k⟩ ⟨γ (k + 1), entryAt W (k + 1)⟩

/-- Read both ways, a crossing of a realised route follows a link. -/
theorem RealisesRoute.linked {Γ : TranscendentalSyntax.Interaction ι} {W : List (Step ι)}
    {γ : Nat → Nat} (h : RealisesRoute Γ W γ) {a p b q : Nat} (hc : HalfCrossing W a p b q) :
    Γ.Linked ⟨γ a, p⟩ ⟨γ b, q⟩ := by
  rcases hc with ⟨rfl, hb, rfl, rfl⟩ | ⟨rfl, ha, rfl, rfl⟩
  · exact h.link a hb
  · exact (h.link b ha).symm

/-! ## The route of a run -/

section Runs

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {s : Nat → Situation ι} {n : Nat}

/-- **The route of a run**: the steps of its visits form a route, as each crossing joins
partners. -/
theorem IsRun.isRoute_visitSteps (hs : IsRun P R s n) : IsRoute P R (visitSteps s n) := by
  intro k st st' h h'
  obtain ⟨hk, rfl⟩ := eq_of_getElem?_visitSteps h
  obtain ⟨hk', rfl⟩ := eq_of_getElem?_visitSteps h'
  obtain ⟨c, -, hcn, hcross, hv⟩ :=
    crossing_out_of_visit (s := s) (show k < visitOf s n by omega)
  obtain ⟨hi₁, he₁, hi₂, he₂⟩ := hs.visitStep_crossing hcn hcross
  rw [hv] at hi₁ he₁ hi₂ he₂
  obtain ⟨-, -, -, a, a', ha, ha', hR, hco⟩ := (hs.2 c hcn).crossing_spec hcross
  exact ⟨a, a', by rw [hi₁, he₁]; exact ha, by rw [hi₂, he₂]; exact ha', hR, hco⟩

/-- Along its visit, a situation of a realised run has the instance of the first situation of
the visit. -/
theorem Realises.eq_firstOf {Γ : TranscendentalSyntax.Interaction ι} {γ : Nat → Nat}
    (h : Realises Γ s n γ) {i : Nat} (hi : i ≤ n) : γ i = γ (firstOf s (visitOf s i)) :=
  visit_induction (Q := fun k => γ k = γ (firstOf s (visitOf s i))) (firstOf_le rfl)
    (visitOf_firstOf ⟨i, rfl⟩).symm rfl fun k _ hk hc e => (h.visit k (by omega) hc).trans e

/-- **A matching that realises a run realises its route**, each visit given the instance of its
first situation. -/
theorem Realises.realisesRoute (hs : IsRun P R s n) {Γ : TranscendentalSyntax.Interaction ι}
    {γ : Nat → Nat} (h : Realises Γ s n γ) :
    RealisesRoute Γ (visitSteps s n) fun k => γ (firstOf s k) where
  index k hk := by
    rw [length_visitSteps] at hk
    obtain ⟨hle, -⟩ := firstOf_spec (s := s) (show k ≤ visitOf s n by omega)
    show Γ.instances[γ (firstOf s k)]? = _
    rw [h.index _ hle, getElem?_visitSteps (by omega)]
    rfl
  link k hk := by
    rw [length_visitSteps] at hk
    obtain ⟨c, hc, hcn, hcross, hv⟩ :=
      crossing_out_of_visit (s := s) (show k < visitOf s n by omega)
    obtain ⟨-, he₁, -, he₂⟩ := hs.visitStep_crossing hcn hcross
    rw [hv] at he₁ he₂
    show Γ.Linked ⟨γ (firstOf s k), _⟩ ⟨γ (firstOf s (k + 1)), _⟩
    rw [exitAt_eq (getElem?_visitSteps (by omega)), entryAt_eq (getElem?_visitSteps (by omega)),
      he₁, he₂, ← hc, ← hv, ← h.eq_firstOf hcn.le]
    exact h.link c hcn hcross

/-- **A matching that realises the route of a run realises the run**, each situation given
the instance of its visit. -/
theorem RealisesRoute.realises (hs : IsRun P R s n) {Γ : TranscendentalSyntax.Interaction ι}
    {δ : Nat → Nat} (h : RealisesRoute Γ (visitSteps s n) δ) :
    Realises Γ s n fun i => δ (visitOf s i) where
  index i hi := by
    have hk : visitOf s i ≤ visitOf s n := visitOf_mono hi
    show Γ.instances[δ (visitOf s i)]? = _
    rw [h.index _ (by rw [length_visitSteps]; omega), getElem?_visitSteps hk]
    exact congrArg some (hs.index_eq_firstOf hi).symm
  visit i _ hc := by
    show δ (visitOf s (i + 1)) = δ (visitOf s i)
    rw [visitOf_succ_of_not_crossing hc]
  link i hi hc := by
    have hv := visitOf_succ_of_crossing hc
    have hle : visitOf s (i + 1) ≤ visitOf s n := visitOf_mono (by omega)
    obtain ⟨-, he₁, -, he₂⟩ := hs.visitStep_crossing hi hc
    have hl := h.link (visitOf s i) (by rw [length_visitSteps]; omega)
    rw [exitAt_eq (getElem?_visitSteps (by omega)), entryAt_eq (getElem?_visitSteps (by omega)),
      he₁, he₂] at hl
    show Γ.Linked ⟨δ (visitOf s i), _⟩ ⟨δ (visitOf s (i + 1)), _⟩
    rw [hv]
    exact hl

/-- **Folding may read the route alone** (Section 7.4, before Lemma 7.8): a matching realises a
run exactly when it realises the route of the run. -/
theorem IsRun.exists_realises_iff (hs : IsRun P R s n) {Γ : TranscendentalSyntax.Interaction ι} :
    (∃ γ, Realises Γ s n γ) ↔ ∃ δ, RealisesRoute Γ (visitSteps s n) δ :=
  ⟨fun ⟨_, h⟩ => ⟨_, h.realisesRoute hs⟩, fun ⟨_, h⟩ => ⟨_, h.realises hs⟩⟩

end Runs

end AddressAutomaton

end Matchings
end Contraction
