import TranscendentalSyntaxMathlib.Width.ReachedSites
import TranscendentalSyntaxMathlib.Width.SiteGraphs

/-!
# Paths and runs

Lemma A.30, "Paths and runs" (RES-115), of Paper IV (Resources) at main 2318641a, Appendix A.6
("Forced labels"): let a path of the site graph of a matching `Γ` join a labelled site
`((γ₀, r₀), ω₀)` to a site `((γ, r), ω)`. Then `Γ` realises a run of the address automaton from
`((r₀, ω₀, ↑), Λ)`, in a visit given `γ₀`, to a situation `((r, Λ, ·), ω)`, in a visit given `γ`.
If `((γ, r), ω)` is labelled too and is not `((γ₀, r₀), ω₀)`, then `Γ` also realises a run from
`((r₀, ω₀, ↑), Λ)` to `((r, ω, ↓), Λ)`. The site graph is in `Width/SiteGraphs.lean`.

* **Realised runs** (`RealisedPath.exists_realises`): a realised path from a labelled start is a
  run realised by `Γ` (`Realises`), with the instances of its first and last situations.
* **Sites reached from the start** (`ReachedFrom.of_path`): the sites reached from the start at a
  labelled site pass along the moves of the site graph (`ReachedFrom.of_linked`,
  `ReachedFrom.of_varPlaceOn`, in `Width/ReachedSites.lean`), so every site that a path joins to
  the labelled site is reached from its start.
* **To the root** (`ReachedFrom.exists_root`): a reached site has a realised path to the root of
  its occurrence, with its address on the stack: by ascents from a state `↑`; from a state `↓`, by
  the crossing through which its occurrence was entered (`RealisedPath.down_cases`).
* **Down to a labelled site** (`ReachedFrom.exists_down`): a labelled site other than the start is
  reached at a state `↓`, as a state `↑` ascends from the start or from a place of a variable
  (`RealisedPath.up_cases`); descents then lead to its place.
* **Lemma A.30** (`exists_realises_root_of_path`, `exists_realises_down_of_path`), with the sites
  on `R`, as in Section 7 of the paper.
* **A variant with the sites at every position** (`path_on_of_path`): a path of the site graph for
  the predicate true, from a labelled site to a site on `R`, is a path of the site graph on `R`. Two
  sharing moves in a row, through a position off `R`, make one sharing move, or none, as the places
  of variables are leaves; a position off `R` has no link. Then Lemma A.30 holds for this site
  graph when the last site is on `R` (`exists_realises_root_of_path_everywhere`,
  `exists_realises_down_of_path_everywhere`).

**Reading.** The paper's proof takes a shortest path and reads its moves as transitions; here the
sites reached from the start are closed under the moves, which gives the run without shortening
the path. The automaton has states only at places on `R`, so in the variant the first sentence
asks the last site to be on `R`; in the second sentence the last site, labelled, is on `R`, as the
last move is a link move.

**Addresses** are read from the place up to the root, as in `Width/Rounds.lean`: the situation
`((r, Λ, ·), ω)` has the stack `ω.reverse`, and `((r, ω, ↓), Λ)` the place `ω`.

Uses, from the core: `Interaction` with `instances` and `literal`, `slot`, `Term.rename`. From
this package: `Width/ReachedSites.lean` (`RealisedStep`, `RealisedPath`, `IsStart`, `ReachedFrom`,
`RealisedPath.inv`, `RealisedPath.down_cases`, `RealisedPath.up_cases`, `RealisedPath.ascend`,
`RealisedPath.descend`, `exists_isStart_of_labelled`, `ReachedFrom.of_linked`,
`ReachedFrom.of_varPlaceOn`, `eq_of_var_of_var`), `Width/SiteGraphs.lean` (`SiteLabel`,
`LabelledSite`, `SiteMove`, `LabelledSite.not_share`, `TermAt.of_onR`),
`Width/AddressAutomaton.lean` (`Situation`, `Transition.crossing`, `IsRun`, `Realises`, `PlaceOn`,
`subtermAt_append`, `eq_nil_of_subtermAt_eq_some`), `Width/PrunedUnifiers.lean` (`VarPlaceOn`),
`Width/WalkMatchings.lean` (`IsMatching.partners_of_linked`), `Width/Rounds.lean` (`Address`,
`subtermAt`), `Width/RouteFlows.lean` (`literalAt`, `argAt`, `PositionOn`,
`literal_eq_literalAt`), `Width/CycleRankOne.lean` (`argAt_of_literalAt`),
`Width/TreeCoverings.lean` (`subtermAt_rename`) and `Width/Matchings.lean` (`IsMatching`). From
Mathlib: `Relation.ReflTransGen` with `tail`, `cases_head` and `cases_tail`.
-/

namespace Contraction
namespace Matchings
namespace AddressAutomaton

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Realised runs -/

section Runs

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {c₀ : Nat × Situation ι}

/-- **A realised path is a realised run** (Section 7.3, after Definition 7.6): a realised path from
a labelled start is a run that `Γ` realises, its first and last situations given the instances of
the ends of the path. -/
theorem RealisedPath.exists_realises (h₀ : IsStart P R Γ c₀) {c : Nat × Situation ι}
    (h : RealisedPath P R Γ c₀ c) :
    ∃ s n γ, IsRun P R s n ∧ Realises Γ s n γ ∧ s 0 = c₀.2 ∧ γ 0 = c₀.1 ∧ s n = c.2 ∧
      γ n = c.1 := by
  induction h with
  | refl =>
    obtain ⟨hi, -, -, hp, u, hu, -⟩ := h₀
    exact ⟨fun _ => c₀.2, 0, fun _ => c₀.1,
      ⟨⟨hp, u, hu⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      ⟨fun _ _ => hi, fun i hi => absurd hi (Nat.not_lt_zero i),
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩, rfl, rfl, rfl, rfl⟩
  | @tail b c _ hs ih =>
    obtain ⟨s, n, γ, hrun, hreal, h0, hγ0, hn, hγn⟩ := ih
    obtain ⟨ht, hi, hv, hl⟩ := hs
    refine ⟨fun i => if i ≤ n then s i else c.2, n + 1, fun i => if i ≤ n then γ i else c.1,
      ⟨by simpa using hrun.1, fun i hi' => ?_⟩,
      ⟨fun i hi' => ?_, fun i hi' hc => ?_, fun i hi' hc => ?_⟩, by simp [h0], by simp [hγ0],
      by simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte],
      by simp only [show ¬ (n + 1 ≤ n) by omega, ↓reduceIte]⟩
    · by_cases hin : i < n
      · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceIte]
        exact hrun.2 i hin
      · have hi'' : i = n := by omega
        rw [hi'']
        simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega]
        rw [hn]
        exact ht
    · by_cases hin : i ≤ n
      · simp only [hin, ↓reduceIte]
        exact hreal.index i hin
      · simp only [hin, ↓reduceIte]
        exact hi
    · by_cases hin : i < n
      · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceIte] at hc ⊢
        exact hreal.visit i hin hc
      · have hi'' : i = n := by omega
        rw [hi''] at hc ⊢
        simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega] at hc ⊢
        rw [hn] at hc
        rw [hγn]
        exact hv hc
    · by_cases hin : i < n
      · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceIte] at hc ⊢
        exact hreal.link i hin hc
      · have hi'' : i = n := by omega
        rw [hi''] at hc ⊢
        simp only [le_refl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega] at hc ⊢
        rw [hn] at hc
        rw [hn, hγn]
        exact hl hc

end Runs

/-! ## The sites reached from the start at a labelled site -/

section Reached

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {c₀ : Nat × Situation ι}

/-- A labelled site gives a labelled start at its place, at a state `↑`, with the empty stack. -/
theorem exists_isStart_of_labelledSite {o : Occurrence} {ω : Address} {ℓ : SiteLabel Symbol}
    (h : LabelledSite P R Γ (o, ω) ℓ) : ∃ j, IsStart P R Γ (o.inst, ⟨⟨j, o.pos, ω, .up⟩, []⟩) :=
  let ⟨_, ⟨_, ha, hR, hu⟩, hl⟩ := h
  exists_isStart_of_labelled ha hR hu fun x hx => by
    rw [hx] at hl
    exact nomatch hl

/-- **The sites reached from a start pass along paths** of the site graph. -/
theorem ReachedFrom.of_path (hΓ : IsMatching P R Γ) (h₀ : IsStart P R Γ c₀)
    {s s' : Occurrence × Address} (h : ReachedFrom P R Γ c₀ s.1 s.2)
    (hp : Relation.ReflTransGen (SiteMove P R Γ) s s') : ReachedFrom P R Γ c₀ s'.1 s'.2 := by
  induction hp with
  | refl => exact h
  | tail _ hm ih =>
    cases hm with
    | link hl => exact ReachedFrom.of_linked hΓ h₀ ih hl
    | share ζ ht ht' _ => exact ReachedFrom.of_varPlaceOn h₀ ih ht ht'

/-- **To the root** (proof of Lemma A.30): a site reached from a start has a realised path to the
root of its occurrence, with its address on the stack. From a state `↑`, ascend; from a state `↓`,
take the crossing through which the occurrence was entered. -/
theorem ReachedFrom.exists_root (hΓ : IsMatching P R Γ) (h₀ : IsStart P R Γ c₀) {o : Occurrence}
    {ω : Address} (h : ReachedFrom P R Γ c₀ o ω) :
    ∃ j d, RealisedPath P R Γ c₀ (o.inst, ⟨⟨j, o.pos, [], d⟩, ω.reverse⟩) := by
  obtain ⟨j, α, d, ξ, hr, rfl⟩ := h
  obtain ⟨hj, hpl⟩ := RealisedPath.inv h₀ hr
  change Γ.instances[o.inst]? = some j at hj
  cases d with
  | up =>
    have hpl' : PlaceOn P R j o.pos α := hpl
    have h' := RealisedPath.ascend hj α hpl' hr
    exact ⟨j, .up, by simpa only [List.reverse_append, List.reverse_reverse] using h'⟩
  | down =>
    obtain ⟨o', j', hl, hr'⟩ := RealisedPath.down_cases h₀ hr rfl
    obtain ⟨hj', -⟩ := RealisedPath.inv h₀ hr'
    change Γ.instances[o'.inst]? = some j' at hj'
    obtain ⟨a, b, ha, hb, hR, hc⟩ := hΓ.partners_of_linked hl
    have ha' : literalAt P j' o'.pos = some a := by
      rw [← literal_eq_literalAt hj']
      exact ha
    have hb' : literalAt P j o.pos = some b := by
      rw [← literal_eq_literalAt hj]
      exact hb
    have hstep : RealisedStep P R Γ
        (o'.inst, ⟨⟨j', o'.pos, [], .up⟩, (ξ.reverse ++ α).reverse⟩)
        (o.inst, ⟨⟨j, o.pos, [], .down⟩, (ξ.reverse ++ α).reverse⟩) :=
      ⟨.crossing ha' hb' hR hc, hj, fun hnc => (hnc ⟨rfl, rfl⟩).elim, fun _ => hl⟩
    exact ⟨j, .down, Relation.ReflTransGen.tail hr' hstep⟩

/-- **Down to a labelled site** (proof of Lemma A.30): a labelled site reached from a start, other
than the site of the start, has a realised path to its place, at a state `↓`, with the empty
stack. It is reached at a state `↓`, as a state `↑` lies on the first ascent from the start, or
ascends from a place of a variable, above which no site is labelled. -/
theorem ReachedFrom.exists_down (h₀ : IsStart P R Γ c₀) {o : Occurrence} {ω : Address}
    {ℓ : SiteLabel Symbol} (h : ReachedFrom P R Γ c₀ o ω) (hl : LabelledSite P R Γ (o, ω) ℓ)
    (hne : (o, ω) ≠ (⟨c₀.1, c₀.2.state.pos⟩, c₀.2.state.addr)) :
    ∃ j, RealisedPath P R Γ c₀ (o.inst, ⟨⟨j, o.pos, ω, .down⟩, []⟩) := by
  obtain ⟨j, α, d, ξ, hr, rfl⟩ := h
  obtain ⟨hj, hpl⟩ := RealisedPath.inv h₀ hr
  change Γ.instances[o.inst]? = some j at hj
  have hp : PositionOn P R j o.pos := hpl.1
  obtain ⟨u, ⟨a, ha, -, hu⟩, hlab⟩ := hl
  change Γ.literal P o = some a at ha
  change subtermAt (a.arg.rename (slot o.inst)) (ξ.reverse ++ α) = some u at hu
  have ha' : literalAt P j o.pos = some a := by
    rw [← literal_eq_literalAt hj]
    exact ha
  rw [subtermAt_rename, ← argAt_of_literalAt ha'] at hu
  obtain ⟨u₀, hu₀, rfl⟩ := Option.map_eq_some_iff.mp hu
  cases d with
  | down =>
    have hr' : RealisedPath P R Γ c₀ (o.inst, ⟨⟨j, o.pos, α, .down⟩, ξ ++ []⟩) := by
      simpa using hr
    exact ⟨j, RealisedPath.descend hj hp ξ hu₀ hr'⟩
  | up =>
    rcases RealisedPath.up_cases h₀ hr rfl with
      ⟨h₁, -, h₃, h₄⟩ | ⟨p, ω₁, ω₂, ζ, y, -, -, hy₂, -, hsite⟩
    · refine absurd ?_ hne
      obtain ⟨γ, q⟩ := o
      change γ = c₀.1 at h₁
      change q = c₀.2.state.pos at h₃
      change ξ.reverse ++ α = c₀.2.state.addr at h₄
      rw [h₁, h₃, h₄]
    · change subtermAt (argAt P j o.pos) ω₂ = some (.var y) at hy₂
      change ξ.reverse ++ α = ζ.reverse ++ ω₂ at hsite
      rw [hsite, subtermAt_append, hy₂] at hu₀
      change subtermAt (Term.var y) ζ.reverse = some u₀ at hu₀
      have hζ : ζ.reverse = [] := eq_nil_of_subtermAt_eq_some rfl hu₀
      rw [hζ] at hu₀
      cases hu₀
      exact nomatch hlab

/-- **Lemma A.30, first sentence** ("Paths and runs", RES-115): if a path of the site graph of a
matching joins a labelled site `(o₀, ω₀)` to a site `(o, ω)`, then the matching realises a run
from `((r₀, ω₀, ↑), Λ)`, given the instance of `o₀`, to `((r, Λ, d), ω)`, given the instance of
`o`, for some direction `d`. -/
theorem exists_realises_root_of_path (hΓ : IsMatching P R Γ) {o₀ o : Occurrence}
    {ω₀ ω : Address} {ℓ : SiteLabel Symbol} (h₀ : LabelledSite P R Γ (o₀, ω₀) ℓ)
    (hp : Relation.ReflTransGen (SiteMove P R Γ) (o₀, ω₀) (o, ω)) :
    ∃ j₀ j d s n γ, IsRun P R s n ∧ Realises Γ s n γ ∧
      s 0 = ⟨⟨j₀, o₀.pos, ω₀, .up⟩, []⟩ ∧ γ 0 = o₀.inst ∧
      s n = ⟨⟨j, o.pos, [], d⟩, ω.reverse⟩ ∧ γ n = o.inst := by
  obtain ⟨j₀, hs⟩ := exists_isStart_of_labelledSite h₀
  have hr : ReachedFrom P R Γ (o₀.inst, ⟨⟨j₀, o₀.pos, ω₀, .up⟩, []⟩) o ω :=
    ReachedFrom.of_path hΓ hs (s := (o₀, ω₀)) ⟨j₀, ω₀, .up, [], .refl, by simp⟩ hp
  obtain ⟨j, d, hr'⟩ := hr.exists_root hΓ hs
  obtain ⟨s, n, γ, hrun, hreal, h0, hγ0, hn, hγn⟩ := hr'.exists_realises hs
  exact ⟨j₀, j, d, s, n, γ, hrun, hreal, h0, hγ0, hn, hγn⟩

/-- **Lemma A.30, second sentence** ("Paths and runs", RES-115): if moreover `(o, ω)` is labelled
and is not `(o₀, ω₀)`, the matching realises a run from `((r₀, ω₀, ↑), Λ)` to `((r, ω, ↓), Λ)`,
given the instances of `o₀` and `o`. -/
theorem exists_realises_down_of_path (hΓ : IsMatching P R Γ) {o₀ o : Occurrence}
    {ω₀ ω : Address} {ℓ ℓ' : SiteLabel Symbol} (h₀ : LabelledSite P R Γ (o₀, ω₀) ℓ)
    (hp : Relation.ReflTransGen (SiteMove P R Γ) (o₀, ω₀) (o, ω))
    (h : LabelledSite P R Γ (o, ω) ℓ') (hne : (o, ω) ≠ (o₀, ω₀)) :
    ∃ j₀ j s n γ, IsRun P R s n ∧ Realises Γ s n γ ∧
      s 0 = ⟨⟨j₀, o₀.pos, ω₀, .up⟩, []⟩ ∧ γ 0 = o₀.inst ∧
      s n = ⟨⟨j, o.pos, ω, .down⟩, []⟩ ∧ γ n = o.inst := by
  obtain ⟨j₀, hs⟩ := exists_isStart_of_labelledSite h₀
  have hr : ReachedFrom P R Γ (o₀.inst, ⟨⟨j₀, o₀.pos, ω₀, .up⟩, []⟩) o ω :=
    ReachedFrom.of_path hΓ hs (s := (o₀, ω₀)) ⟨j₀, ω₀, .up, [], .refl, by simp⟩ hp
  obtain ⟨j, hr'⟩ := hr.exists_down hs h hne
  obtain ⟨s, n, γ, hrun, hreal, h0, hγ0, hn, hγn⟩ := hr'.exists_realises hs
  exact ⟨j₀, j, s, n, γ, hrun, hreal, h0, hγ0, hn, hγn⟩

end Reached

/-! ## A variant: the sites at every position -/

section Everywhere

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}

/-- **The site graph at every position, between sites on `R`**: a path of the site graph for the
predicate true, from a labelled site to a site on `R`, starts on `R` and is a path of the site
graph on `R`. Along the path, a site off `R` follows a sharing move from a site on `R`, as it has
no link; the sharing move after it starts at the same place of the same variable, as the places
of variables are leaves, and the two make one sharing move, or none. -/
theorem path_on_of_path (hΓ : IsMatching P R Γ) {s₀ s : Occurrence × Address}
    {ℓ : SiteLabel Symbol} (h₀ : LabelledSite P (fun _ => True) Γ s₀ ℓ)
    (hp : Relation.ReflTransGen (SiteMove P (fun _ => True) Γ) s₀ s)
    (hs : ∃ a, Γ.literal P s.1 = some a ∧ R a.symbol) :
    LabelledSite P R Γ s₀ ℓ ∧ Relation.ReflTransGen (SiteMove P R Γ) s₀ s := by
  by_cases h₀R : ∃ a, Γ.literal P s₀.1 = some a ∧ R a.symbol
  · refine ⟨let ⟨u, hu, hl⟩ := h₀; ⟨u, hu.of_onR h₀R, hl⟩, ?_⟩
    suffices key : ∀ s, Relation.ReflTransGen (SiteMove P (fun _ => True) Γ) s₀ s →
        ((∃ a, Γ.literal P s.1 = some a ∧ R a.symbol) ∧
          Relation.ReflTransGen (SiteMove P R Γ) s₀ s) ∨
        ∃ x t t' ζ, Relation.ReflTransGen (SiteMove P R Γ) s₀ (t.1, ζ ++ t.2) ∧
          VarPlaceOn P R Γ x t ∧ VarPlaceOn P (fun _ => True) Γ x t' ∧
          ¬ (∃ a, Γ.literal P t'.1 = some a ∧ R a.symbol) ∧ s = (t'.1, ζ ++ t'.2) by
      rcases key s hp with ⟨-, h⟩ | ⟨x, t, t', ζ, -, -, -, hn, rfl⟩
      · exact h
      · exact absurd hs hn
    intro s hs'
    induction hs' with
    | refl => exact Or.inl ⟨h₀R, .refl⟩
    | tail _ hm ih =>
      rcases ih with ⟨hR, hpath⟩ | ⟨x, t, t', ζ, hpath, htR, ht', hn, hseq⟩
      · cases hm with
        | link hl =>
          obtain ⟨a, b, -, hb, hRa, hc⟩ := hΓ.partners_of_linked hl
          exact Or.inl ⟨⟨b, hb, hc.2.1 ▸ hRa⟩, hpath.tail (.link hl)⟩
        | @share x t t' ζ ht ht' hne =>
          have htR : VarPlaceOn P R Γ x t := TermAt.of_onR ht hR
          by_cases ht'R : ∃ a, Γ.literal P t'.1 = some a ∧ R a.symbol
          · exact Or.inl ⟨ht'R, hpath.tail (.share ζ htR (TermAt.of_onR ht' ht'R) hne)⟩
          · exact Or.inr ⟨x, t, t', ζ, hpath, htR, ht', ht'R, rfl⟩
      · cases hm with
        | link hl =>
          obtain ⟨a, b, ha, -, hRa, -⟩ := hΓ.partners_of_linked hl
          obtain ⟨h₁, -⟩ := Prod.mk.inj hseq
          rw [h₁] at ha
          exact absurd ⟨a, ha, hRa⟩ hn
        | @share x' u u' ζ' hu hu' _ =>
          obtain ⟨h₁, h₂⟩ := Prod.mk.inj hseq
          obtain ⟨a, ha, -, hx⟩ := ht'
          obtain ⟨a', ha', -, hx'⟩ := hu
          change Γ.literal P t'.1 = some a at ha
          change Γ.literal P u.1 = some a' at ha'
          change subtermAt (a.arg.rename (slot t'.1.inst)) t'.2 = some (.var x) at hx
          change subtermAt (a'.arg.rename (slot u.1.inst)) u.2 = some (.var x') at hx'
          rw [h₁, ha, Option.some.injEq] at ha'
          subst ha'
          rw [h₁] at hx'
          obtain ⟨h₃, h₄⟩ := eq_of_var_of_var hx hx' h₂.symm
          have hxx : x = x' := by
            rw [← h₃, hx] at hx'
            exact Term.var.inj (Option.some.inj hx')
          subst hxx
          subst h₄
          have htR' : ∃ a, Γ.literal P t.1 = some a ∧ R a.symbol :=
            let ⟨a, ha, hR, _⟩ := htR
            ⟨a, ha, hR⟩
          by_cases hut : u' = t
          · subst hut
            exact Or.inl ⟨htR', hpath⟩
          · by_cases hu'R : ∃ a, Γ.literal P u'.1 = some a ∧ R a.symbol
            · exact Or.inl ⟨hu'R,
                hpath.tail (.share ζ htR (TermAt.of_onR hu' hu'R) (Ne.symm hut))⟩
            · exact Or.inr ⟨x, t, u', ζ, hpath, htR, hu', hu'R, rfl⟩
  · -- a labelled site off `R` has no move: no link, and no sharing move
    exfalso
    rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨s₁, hm, -⟩
    · exact h₀R hs
    · cases hm with
      | link hl =>
        obtain ⟨a, b, ha, -, hRa, -⟩ := hΓ.partners_of_linked hl
        exact h₀R ⟨a, ha, hRa⟩
      | share ζ ht _ _ => exact h₀.not_share ht

/-- **Lemma A.30, first sentence, with the sites at every position** (a variant of "Paths and
runs", RES-115): for a path that ends at a site on `R`, as the automaton has no state off `R`. -/
theorem exists_realises_root_of_path_everywhere (hΓ : IsMatching P R Γ) {o₀ o : Occurrence}
    {ω₀ ω : Address} {ℓ : SiteLabel Symbol} (h₀ : LabelledSite P (fun _ => True) Γ (o₀, ω₀) ℓ)
    (hp : Relation.ReflTransGen (SiteMove P (fun _ => True) Γ) (o₀, ω₀) (o, ω))
    (hR : ∃ a, Γ.literal P o = some a ∧ R a.symbol) :
    ∃ j₀ j d s n γ, IsRun P R s n ∧ Realises Γ s n γ ∧
      s 0 = ⟨⟨j₀, o₀.pos, ω₀, .up⟩, []⟩ ∧ γ 0 = o₀.inst ∧
      s n = ⟨⟨j, o.pos, [], d⟩, ω.reverse⟩ ∧ γ n = o.inst :=
  let ⟨h₀', hp'⟩ := path_on_of_path hΓ h₀ hp hR
  exists_realises_root_of_path hΓ h₀' hp'

/-- **Lemma A.30, second sentence, with the sites at every position** (a variant of "Paths and
runs", RES-115). The last site, labelled and not the first, is on `R`: the last move ends at a
labelled site, so it is not a sharing move, and links join sites on `R`. -/
theorem exists_realises_down_of_path_everywhere (hΓ : IsMatching P R Γ) {o₀ o : Occurrence}
    {ω₀ ω : Address} {ℓ ℓ' : SiteLabel Symbol} (h₀ : LabelledSite P (fun _ => True) Γ (o₀, ω₀) ℓ)
    (hp : Relation.ReflTransGen (SiteMove P (fun _ => True) Γ) (o₀, ω₀) (o, ω))
    (h : LabelledSite P (fun _ => True) Γ (o, ω) ℓ') (hne : (o, ω) ≠ (o₀, ω₀)) :
    ∃ j₀ j s n γ, IsRun P R s n ∧ Realises Γ s n γ ∧
      s 0 = ⟨⟨j₀, o₀.pos, ω₀, .up⟩, []⟩ ∧ γ 0 = o₀.inst ∧
      s n = ⟨⟨j, o.pos, ω, .down⟩, []⟩ ∧ γ n = o.inst := by
  have hR : ∃ a, Γ.literal P o = some a ∧ R a.symbol := by
    rcases Relation.ReflTransGen.cases_tail hp with he | ⟨c, -, hm⟩
    · exact absurd he hne
    · cases hm with
      | link hl =>
        obtain ⟨a, b, -, hb, hRa, hc⟩ := hΓ.partners_of_linked hl
        exact ⟨b, hb, hc.2.1 ▸ hRa⟩
      | share ζ _ ht' _ => exact (h.not_share ht').elim
  obtain ⟨h₀', hp'⟩ := path_on_of_path hΓ h₀ hp hR
  have h' : LabelledSite P R Γ (o, ω) ℓ' := let ⟨u, hu, hl⟩ := h; ⟨u, hu.of_onR hR, hl⟩
  exact exists_realises_down_of_path hΓ h₀' hp' h' hne

end Everywhere

end AddressAutomaton
end Matchings
end Contraction
