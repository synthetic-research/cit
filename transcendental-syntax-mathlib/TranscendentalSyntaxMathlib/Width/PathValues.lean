import TranscendentalSyntaxMathlib.Width.RoutePowers

/-!
# The values of a path under a principal unifier

Being placed in Paper IV (Resources) Section 7.9 ("Two positions per index"), the proof of
Proposition "Route flows"(1) (RES-130) bounds the values that a principal unifier of a matching
gives to the arguments of its instances by the flows of routes. This module proves the facts of
that proof that concern paths alone, for paths with fresh scopes (each flow renamed apart from the
others), as the paths read off matchings are:

* **The symbols of a flow** (`over_of_flowOf`): a flow of a path whose terms are over a list of
  symbols `S` is over `S`; sending the symbols outside `S` to one of `S` keeps the pairs that the
  path realizes (`realizes_project`).
* **The ends of a path** (`height_ends_le`): under a principal unifier of the equations of a path,
  its first and last terms take values no higher than the two arguments of its flow, of which
  they are a renaming.
* **The first value of a cycle** (`height_first_of_closing`): under a principal unifier of the
  equations of a path together with the equation that closes it, the first term takes a value of
  height at most the number of pairs of the two arguments of a flow `[u, u']` of the path. As
  placed, "the argument of the instance of `s_i` at its first position takes the common value of
  `u` and `u'`", whose height `Unification/UnifierHeight.lean` bounds.
* **The value at a link** (`height_link_le`): under a principal unifier of the equations of a path
  `q` followed by a path `r`, the first term of `r` takes a value of height at most the number of
  pairs of the right argument of a flow of `q` and of the left argument of a flow of `r`. These
  two arguments, renamed apart (`flowOf_rename_slot`), have a common value (`closes_link`), and
  the value at the link is no higher than any of their common values
  (`height_link_le_of_value`): a solution with a given value at the link
  (`solves_of_realizes_append`) merges solutions of the two parts, as the core's
  `solves_of_realizes` does. The least common value bounds it by the number of pairs.

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `realizes`,
`allRules`, `allAbsent`, `freshScopes`, `congr_on`, `realizes_of_solves`, `solves_of_realizes`,
`height_le_subst`; `ResourceAlphabet.Over`, `project`, `project_subst`, `project_instance`;
`GroundBasis.Instance`, `Variant`; `FiniteUnification.Solves`, `solves_cons_iff`, `Principal`,
`FactorsThrough.subst_eq`; `Term.subst_congr_of_absent`, `Term.rename`, `Term.subst_rename`;
`slot`, `unslot`, `unslot_slot`. From this package: `Width/DisjointFlows.lean` (`appendPath`,
`realizes_appendPath`, `allAbsent_appendPath`, `realizes_iff_instance`),
`Width/DisjointProducts.lean` (`instance_iff_of_variant`), `Width/SharedValues.lean` (`FlowOf`,
`realizes_of_flowOf`), `Width/ClosingRotation.lean` (`Closes`), `Width/GradedFiniteness.lean`
(`over_pair`), `Width/WordMatchings.lean` (`variant_rename_slot`), `Width/RoutePowers.lean`
(`exists_closing_value`) and `Unification/UnifierHeight.lean` (`pairNodes`,
`length_pairNodes_subst_var`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ProtectedFork FiniteUnification ResourceAlphabet
  GroundBasis

universe u
variable {Symbol : Type u}

/-! ## The symbols of a flow -/

/-- Sending the symbols outside `S` to `c` keeps the pairs that a path over `S` realizes. -/
theorem realizes_project [DecidableEq Symbol] {S : List Symbol} (c : Symbol) :
    ∀ {p : Path Symbol}, p.allRules (fun a b => Over S (.pair a b)) →
      ∀ {x y : Term Symbol}, p.realizes x y → p.realizes (project S c x) (project S c y)
  | .one a b, h, _, _, hr => by
    obtain ⟨ρ, ha, hb⟩ := hr
    obtain ⟨hA, hB⟩ := over_pair.mp h
    refine ⟨fun z => project S c (ρ z), ?_, ?_⟩
    · rw [← ha, project_subst S c a ρ hA]
    · rw [← hb, project_subst S c b ρ hB]
  | .cons a b p, h, _, _, hr => by
    obtain ⟨ρ, ha, hp⟩ := hr
    obtain ⟨hA, hB⟩ := over_pair.mp h.1
    refine ⟨fun z => project S c (ρ z), ?_, ?_⟩
    · rw [← ha, project_subst S c a ρ hA]
    · rw [← project_subst S c b ρ hB]
      exact realizes_project c h.2 hp

/-- **A flow of a path over `S` is over `S`**: the principal product of the flows of a path adds
no symbol. -/
theorem over_of_flowOf {S : List Symbol} {c : Symbol} (hc : c ∈ S) {p : Path Symbol}
    (hp : p.allRules fun a b => Over S (.pair a b)) {a b : Term Symbol} (h : FlowOf p a b) :
    Over S (.pair a b) := by
  classical
  obtain ⟨τ, hτ⟩ := (h _ _).mpr (realizes_project c hp (realizes_of_flowOf h))
  exact project_instance S c hc (.pair a b) τ hτ

/-! ## The ends of a path and the first value of a cycle -/

/-- **The ends of a path.** Under a principal unifier of the equations of a path with fresh
scopes, its first and last terms take values no higher than the two arguments of a flow of the
path. -/
theorem height_ends_le {p : Path Symbol} (hs : p.freshScopes) {θ : Nat → Term Symbol}
    (hθ : Principal p.equations θ) {a b : Term Symbol} (hf : FlowOf p a b) :
    height (p.first.subst θ) ≤ height a ∧ height (p.last.subst θ) ≤ height b := by
  obtain ⟨τ, hτ⟩ := (realizes_iff_instance p hs hθ a b).mp (realizes_of_flowOf hf)
  rw [Term.subst_pair] at hτ
  obtain ⟨h₁, h₂⟩ := Term.pair.inj hτ
  exact ⟨h₁ ▸ height_le_subst τ _, h₂ ▸ height_le_subst τ _⟩

/-- **The first value of a cycle** (being placed in Paper IV Section 7.9, proof of Proposition
"Route flows"(1), RES-130). Under a principal unifier of the equations of a path with fresh scopes
together with the equation that closes it, the first term of the path takes a value of height at
most the number of pairs of the two arguments of a flow `[u, u']` of the path: the common value of
`u` and `u'` under a principal unifier of `u ≐ u'` gives another solution, of which the value of
the first term is an instance. -/
theorem height_first_of_closing {p : Path Symbol} (hs : p.freshScopes) {θ : Nat → Term Symbol}
    (hθ : Principal ((p.last, p.first) :: p.equations) θ) {u u' : Term Symbol}
    (hf : FlowOf p u u') :
    height (p.first.subst θ) ≤
      (Unifiers.pairNodes u).length + (Unifiers.pairNodes u').length := by
  obtain ⟨hl, hθs⟩ := (solves_cons_iff _ _ _ θ).mp hθ.1
  have hr := Path.realizes_of_solves p θ hθs
  rw [hl] at hr
  obtain ⟨τ, hτ⟩ := (hf _ _).mpr hr
  rw [Term.subst_pair] at hτ
  have hc : Closes u u' := ⟨τ, (Term.pair.inj hτ).1.trans (Term.pair.inj hτ).2.symm⟩
  obtain ⟨v, hv, hK, -⟩ := exists_closing_value hc
  obtain ⟨ρ, hρ, h₁, h₂⟩ := Path.solves_of_realizes p hs ((hf v v).mp hv)
  have hρc : Solves ((p.last, p.first) :: p.equations) ρ :=
    (solves_cons_iff _ _ _ ρ).mpr ⟨h₂.trans h₁.symm, hρ⟩
  obtain ⟨σ, hσ⟩ := hθ.2 ρ hρc
  have h := height_le_subst σ (p.first.subst θ)
  rw [← FactorsThrough.subst_eq hσ, h₁] at h
  exact h.trans hK

/-! ## The value at a link -/

/-- **Solving a path followed by a path, with a given value at the link**: with fresh scopes, a
pair `(x, w)` of `q` and a pair `(w, y)` of `r` come from one solution of the equations of `q`
followed by `r`, under which the first term of `r` takes the value `w`. -/
theorem solves_of_realizes_append {r : Path Symbol} :
    ∀ {q : Path Symbol}, (appendPath q r).freshScopes → ∀ {x w y : Term Symbol},
      q.realizes x w → r.realizes w y →
      ∃ ρ : Nat → Term Symbol, Solves (appendPath q r).equations ρ ∧
        q.first.subst ρ = x ∧ r.first.subst ρ = w ∧ r.last.subst ρ = y
  | .one a b, hs, x, w, y, hq, hr => by
    obtain ⟨hd, hrs⟩ := hs
    obtain ⟨ρ, ha, hb⟩ := hq
    obtain ⟨σ, hσ, hf, hl⟩ := Path.solves_of_realizes r hrs hr
    classical
    let ν : Nat → Term Symbol := fun z => if Term.Absent z (.pair a b) then σ z else ρ z
    have hna : a.subst ν = a.subst ρ := Term.subst_congr_of_absent fun z hz => by
      have hn : ¬ Term.Absent z (.pair a b) := fun he => hz he.1
      simp [ν, hn]
    have hnb : b.subst ν = b.subst ρ := Term.subst_congr_of_absent fun z hz => by
      have hn : ¬ Term.Absent z (.pair a b) := fun he => hz he.2
      simp [ν, hn]
    have hnt : ∀ z, ¬ r.allAbsent z → ν z = σ z := fun z hz => by
      have he : Term.Absent z (.pair a b) :=
        Classical.byContradiction fun hn => hz (hd z hn)
      simp [ν, he]
    obtain ⟨hnf, hnl, hns⟩ := r.congr_on hnt
    refine ⟨ν, ?_, hna.trans ha, hnf.trans hf, hnl.trans hl⟩
    exact (solves_cons_iff b r.first r.equations ν).mpr
      ⟨hnb.trans (hb.trans (hf.symm.trans hnf.symm)), hns.mpr hσ⟩
  | .cons a b q, hs, x, w, y, hq, hr => by
    obtain ⟨hd, hqs⟩ := hs
    obtain ⟨ρ, ha, hq'⟩ := hq
    obtain ⟨σ, hσ, hf, hm, hl⟩ := solves_of_realizes_append hqs hq' hr
    classical
    let ν : Nat → Term Symbol := fun z => if Term.Absent z (.pair a b) then σ z else ρ z
    have hna : a.subst ν = a.subst ρ := Term.subst_congr_of_absent fun z hz => by
      have hn : ¬ Term.Absent z (.pair a b) := fun he => hz he.1
      simp [ν, hn]
    have hnb : b.subst ν = b.subst ρ := Term.subst_congr_of_absent fun z hz => by
      have hn : ¬ Term.Absent z (.pair a b) := fun he => hz he.2
      simp [ν, hn]
    have hnt : ∀ z, ¬ (appendPath q r).allAbsent z → ν z = σ z := fun z hz => by
      have he : Term.Absent z (.pair a b) :=
        Classical.byContradiction fun hn => hz (hd z hn)
      simp [ν, he]
    have hnr : ∀ z, ¬ r.allAbsent z → ν z = σ z := fun z hz =>
      hnt z fun h => hz ((allAbsent_appendPath q r z).mp h).2
    obtain ⟨hnf, -, hns⟩ := (appendPath q r).congr_on hnt
    obtain ⟨hrf, hrl, -⟩ := r.congr_on hnr
    refine ⟨ν, ?_, hna.trans ha, hrf.trans hm, hrl.trans hl⟩
    rw [first_appendPath] at hnf
    refine (solves_cons_iff b (appendPath q r).first (appendPath q r).equations ν).mpr
      ⟨hnb.trans (hf.symm.trans ?_), hns.mpr hσ⟩
    rw [first_appendPath]
    exact hnf.symm

/-- Renaming the variables of a flow by the slot of an instance keeps it a flow of the path. -/
theorem flowOf_rename_slot {p : Path Symbol} {a b : Term Symbol} (h : FlowOf p a b) (n : Nat) :
    FlowOf p (a.rename (slot n)) (b.rename (slot n)) := fun x y =>
  (instance_iff_of_variant (variant_rename_slot n a b)).trans (h x y)

theorem length_pairNodes_rename (f : Nat → Nat) (t : Term Symbol) :
    (Unifiers.pairNodes (t.rename f)).length = (Unifiers.pairNodes t).length :=
  Unifiers.length_pairNodes_subst_var f t

/-- **The two arguments at a link close**: under a solution of the equations of a path `q`
followed by a path `r`, the right argument `b` of a flow `[a, b]` of `q` and the left argument
`c` of a flow `[c, e]` of `r`, renamed apart, have a common value. -/
theorem closes_link {q r : Path Symbol} {θ : Nat → Term Symbol}
    (hθ : Solves (appendPath q r).equations θ) {a b c e : Term Symbol} (hq : FlowOf q a b)
    (hr : FlowOf r c e) : Closes (b.rename (slot 0)) (c.rename (slot 1)) := by
  obtain ⟨w, hqw, hrw⟩ := (realizes_appendPath q r _ _).mp (Path.realizes_of_solves _ θ hθ)
  obtain ⟨τ₁, hτ₁⟩ := (flowOf_rename_slot hq 0 _ _).mpr hqw
  obtain ⟨τ₂, hτ₂⟩ := (flowOf_rename_slot hr 1 _ _).mpr hrw
  rw [Term.subst_pair] at hτ₁ hτ₂
  classical
  let τ : Nat → Term Symbol := fun z =>
    if (unslot z).map Prod.fst = some 0 then τ₁ z else τ₂ z
  have hb : (b.rename (slot 0)).subst τ = (b.rename (slot 0)).subst τ₁ := by
    simp only [Term.subst_rename]
    congr 1
    funext y
    simp [τ, unslot_slot]
  have hc : (c.rename (slot 1)).subst τ = (c.rename (slot 1)).subst τ₂ := by
    simp only [Term.subst_rename]
    congr 1
    funext y
    simp [τ, unslot_slot]
  exact ⟨τ, by rw [hb, hc, (Term.pair.inj hτ₁).2, (Term.pair.inj hτ₂).1]⟩

/-- **The value at a link, from a common value**: under a principal unifier of the equations of
a path `q` followed by a path `r`, with fresh scopes, the first term of `r` takes a value no
higher than any common value `v` of the right argument `b` of a flow `[a, b]` of `q` and of the
left argument `c` of a flow `[c, e]` of `r`, renamed apart: `v` is the value at the link of a
solution (`solves_of_realizes_append`), an instance of the principal one. -/
theorem height_link_le_of_value {q r : Path Symbol} (hs : (appendPath q r).freshScopes)
    {θ : Nat → Term Symbol} (hθ : Principal (appendPath q r).equations θ)
    {a b c e : Term Symbol} (hq : FlowOf q a b) (hr : FlowOf r c e) {v : Term Symbol}
    (hv : Instance (.pair v v) (.pair (b.rename (slot 0)) (c.rename (slot 1)))) :
    height (r.first.subst θ) ≤ height v := by
  obtain ⟨μ, hμ⟩ := hv
  rw [Term.subst_pair] at hμ
  obtain ⟨hμb, hμc⟩ := Term.pair.inj hμ
  have hqv : q.realizes ((a.rename (slot 0)).subst μ) v :=
    (flowOf_rename_slot hq 0 _ _).mp ⟨μ, by rw [Term.subst_pair, hμb]⟩
  have hrv : r.realizes v ((e.rename (slot 1)).subst μ) :=
    (flowOf_rename_slot hr 1 _ _).mp ⟨μ, by rw [Term.subst_pair, hμc]⟩
  obtain ⟨ρ, hρ, -, hρm, -⟩ := solves_of_realizes_append hs hqv hrv
  obtain ⟨σ, hσ⟩ := hθ.2 ρ hρ
  have h := height_le_subst σ (r.first.subst θ)
  rwa [← FactorsThrough.subst_eq hσ, hρm] at h

/-- **The value at a link** (being placed in Paper IV Section 7.9, proof of Proposition "Route
flows"(1), RES-130). Under a principal unifier of the equations of a path `q` followed by a path
`r`, with fresh scopes, the first term of `r` takes a value of height at most the number of pairs
of the right argument `b` of a flow `[a, b]` of `q` and of the left argument `c` of a flow
`[c, e]` of `r`: that of the common value of `b` and `c`, renamed apart. -/
theorem height_link_le {q r : Path Symbol} (hs : (appendPath q r).freshScopes)
    {θ : Nat → Term Symbol} (hθ : Principal (appendPath q r).equations θ)
    {a b c e : Term Symbol} (hq : FlowOf q a b) (hr : FlowOf r c e) :
    height (r.first.subst θ) ≤
      (Unifiers.pairNodes b).length + (Unifiers.pairNodes c).length := by
  obtain ⟨v, hv, hK, -⟩ := exists_closing_value (closes_link hθ.1 hq hr)
  rw [length_pairNodes_rename, length_pairNodes_rename] at hK
  exact (height_link_le_of_value hs hθ hq hr hv).trans hK

end GradedFlows
end Contraction
