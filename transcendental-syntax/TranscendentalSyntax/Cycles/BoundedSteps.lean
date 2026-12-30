import TranscendentalSyntax.Cycles.States
import TranscendentalSyntax.Terms.Symbols
import TranscendentalSyntax.Terms.Unification.Addresses
import TranscendentalSyntax.Width.Chains.Composition

/-!
# The steps of a rule stay among the bounded ground terms

Lemma 5.4 (RES-047), "A finite set of ground terms", of Paper IV (Resources) at main 34894def,
the second sentence of part (1): if `g ∈ K`, then `g' ∈ K`, for every step `(g, g')` of a
balanced rule (`step_bounded_balanced`). Here `K` is the set of the ground terms of height at
most `h` whose symbols lie in `S` (`Truncation.BoundedGround S h`, with the height
`ProtectedFork.height`, in edges: `boundedGround_iff`), and a step of the rule `(t, t')` is a
pair `(t[θ], t'[θ])`. So every step of a rule from a state of `K` is a step between states
(`exists_step`, with the core's `Truncation.State` and `Truncation.Step`). The paper's `K` is
the case where `h` is the largest height of an argument of the rules and `S` holds the symbols
of these arguments and `nil`: the lemma takes the two facts about `t'` that this choice gives as
hypotheses.

A balanced rule is the core's `ResourceClosure.balancedFlow` (Paper IV, Definition 2.3). Of the
balance, the proof needs only that each occurrence of a variable in `t'` has an occurrence of
that variable in `t` at least as deep (`step_bounded`, the general form), which the equal
profiles of the two arguments give, at the same depth (`exists_subtermAt?_of_profile`). The
proof follows the paper's, with addresses read from the root. A variable `y` of `t'` at the
depth `d` sits at an address `π` of `t` of length at least `d`, so `y[θ]` is the subterm of
`g = t[θ]` at `π` (`Term.subtermAt?_subst`), of height at most `h - |π| ≤ h - d` with its
symbols in `S` (`boundedGround_subtermAt?`, `boundedGround_mono`). Hence `t'[θ]` has height at
most `h`, with its symbols in `S`: the paper bounds the depth of each symbol of `t'[θ]`, and
here the same bound is proved by induction on `t'` (`boundedGround_subst`).

Relatives: `ResourcePath.depthOK` and `ResourcePath.balancedRule` (`Width/Chains/Height.lean`) state
equal depths through one assignment of depths to the variables of both arguments, and
`ResourceClosure.measure_depth` and `ResourceClosure.profile_of_balanced`
(`Width/Chains/Closure.lean`) turn such an assignment, with the same occurrences up to order, into
equal profiles. `ResourcePath.clip_step` (`Width/Chains/Height.lean`) cuts the two ends of a step of
a balanced rule at a height and gets a step of the same rule, as the paper's truncation does in part
(2), and the core proves part (2) with its own truncation, in `Truncation.localSolves_iff_bounded`
(`Cycles/Truncation.lean`).

Uses, from the core: `Term` with `var`, `symbol`, `pair`, `subst` and `vars`; `Term.subtermAt?`,
`Term.subtermAt?_subst`; `ProtectedFork.height`; `GroundBasis.symbols`;
`Truncation.BoundedGround` with `symbol` and `pair`, `Truncation.State`, `Truncation.Step`;
`ResourceClosure.measure`, `ResourceClosure.Profile`, `ResourceClosure.balancedFlow`.
-/

namespace TranscendentalSyntax
namespace CyclicWord

open Truncation

universe u v
variable {Symbol : Type v}

/-- The set `K` as the paper defines it: `BoundedGround S h g` holds exactly when `g` has no
variable, has height at most `h` (`ProtectedFork.height`, in edges), and has its symbols in `S`. -/
theorem boundedGround_iff {S : Symbol → Prop} :
    ∀ {g : Term Symbol} {h : Nat}, BoundedGround S h g ↔
      g.vars = [] ∧ ProtectedFork.height g ≤ h ∧ ∀ a ∈ GroundBasis.symbols g, S a := by
  intro g
  induction g with
  | var x =>
    intro h
    constructor
    · intro hg
      cases hg
    · rintro ⟨hv, -, -⟩
      simp [Term.vars] at hv
  | symbol a =>
    intro h
    constructor
    · intro hg
      cases hg with
      | symbol _ _ ha => exact ⟨rfl, Nat.zero_le _, by simpa [GroundBasis.symbols] using ha⟩
    · rintro ⟨-, -, hs⟩
      exact BoundedGround.symbol h a (hs a (by simp [GroundBasis.symbols]))
  | pair l r ihl ihr =>
    intro h
    constructor
    · intro hg
      cases hg with
      | pair hl hr =>
        obtain ⟨hvl, hhl, hsl⟩ := ihl.mp hl
        obtain ⟨hvr, hhr, hsr⟩ := ihr.mp hr
        refine ⟨by simp [Term.vars, hvl, hvr], ?_, ?_⟩
        · have hm := Nat.max_le.mpr ⟨hhl, hhr⟩
          simp only [ProtectedFork.height]
          omega
        · intro a ha
          simp only [GroundBasis.symbols, List.mem_append] at ha
          exact ha.elim (hsl a) (hsr a)
    · rintro ⟨hv, hh, hs⟩
      simp [Term.vars] at hv
      simp only [ProtectedFork.height] at hh
      have h₁ := Nat.le_max_left (ProtectedFork.height l) (ProtectedFork.height r)
      have h₂ := Nat.le_max_right (ProtectedFork.height l) (ProtectedFork.height r)
      cases h with
      | zero => omega
      | succ h =>
        exact BoundedGround.pair
          (ihl.mpr ⟨hv.1, by omega,
            fun a ha => hs a (List.mem_append_left (GroundBasis.symbols r) ha)⟩)
          (ihr.mpr ⟨hv.2, by omega,
            fun a ha => hs a (List.mem_append_right (GroundBasis.symbols l) ha)⟩)

/-- The set `K` grows with the height bound: a term of `K` for the bound `h` lies in `K` for every
bound `h' ≥ h`. -/
theorem boundedGround_mono {S : Symbol → Prop} {h h' : Nat} {g : Term Symbol}
    (hg : BoundedGround S h g) (hh : h ≤ h') : BoundedGround S h' g := by
  obtain ⟨hv, hgh, hs⟩ := boundedGround_iff.1 hg
  exact boundedGround_iff.2 ⟨hv, Nat.le_trans hgh hh, hs⟩

/-- The subterm at an address `π` of a ground term of height at most `h` with its symbols in `S`
has `|π| ≤ h`, height at most `h - |π|`, and its symbols in `S`. -/
theorem boundedGround_subtermAt? {S : Symbol → Prop} {u : Term Symbol} :
    ∀ {π : List Bool} {h : Nat} {g : Term Symbol}, BoundedGround S h g →
      g.subtermAt? π = some u → π.length ≤ h ∧ BoundedGround S (h - π.length) u := by
  intro π
  induction π with
  | nil =>
    intro h g hg hu
    obtain rfl := Option.some.inj hu
    exact ⟨Nat.zero_le _, by simpa using hg⟩
  | cons b π ih =>
    intro h g hg hu
    cases g with
    | var _ => simp [Term.subtermAt?] at hu
    | symbol _ => simp [Term.subtermAt?] at hu
    | pair l r =>
      cases hg with
      | pair hl hr =>
        cases b with
        | false =>
          obtain ⟨h₁, h₂⟩ := ih hl hu
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          simpa only [List.length_cons, Nat.add_sub_add_right] using h₂
        | true =>
          obtain ⟨h₁, h₂⟩ := ih hr hu
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          simpa only [List.length_cons, Nat.add_sub_add_right] using h₂

/-- If `t` has height at most `h` with its symbols in `S`, and each variable `y` of `t` at an
address `π` has `θ y` ground, of height at most `h - |π|`, with its symbols in `S`, then `t[θ]`
is ground, of height at most `h`, with its symbols in `S`. -/
theorem boundedGround_subst {S : Symbol → Prop} {θ : Nat → Term Symbol} :
    ∀ {t : Term Symbol} {h : Nat}, ProtectedFork.height t ≤ h →
      (∀ a ∈ GroundBasis.symbols t, S a) →
      (∀ π y, t.subtermAt? π = some (.var y) → BoundedGround S (h - π.length) (θ y)) →
      BoundedGround S h (t.subst θ) := by
  intro t
  induction t with
  | var y =>
    intro h _ _ hv
    show BoundedGround S h (θ y)
    simpa using hv [] y rfl
  | symbol a =>
    intro h _ hs _
    exact BoundedGround.symbol h a (hs a (by simp [GroundBasis.symbols]))
  | pair l r ihl ihr =>
    intro h hh hs hv
    simp only [ProtectedFork.height] at hh
    cases h with
    | zero => omega
    | succ h =>
      have hm : max (ProtectedFork.height l) (ProtectedFork.height r) ≤ h := by omega
      show BoundedGround S (h + 1) (.pair (l.subst θ) (r.subst θ))
      refine BoundedGround.pair
        (ihl (Nat.le_trans (Nat.le_max_left _ _) hm)
          (fun a ha => hs a (List.mem_append_left (GroundBasis.symbols r) ha))
          fun π y hy => ?_)
        (ihr (Nat.le_trans (Nat.le_max_right _ _) hm)
          (fun a ha => hs a (List.mem_append_right (GroundBasis.symbols l) ha))
          fun π y hy => ?_)
      · simpa only [List.length_cons, Nat.add_sub_add_right] using hv (false :: π) y hy
      · simpa only [List.length_cons, Nat.add_sub_add_right] using hv (true :: π) y hy

/-- The general form of the second sentence of Lemma 5.4(1): a step of a rule from `K` stays in
`K`. Let `(t, t')` be a rule such that each occurrence of a variable in `t'` has an occurrence of
that variable in `t` at least as deep, as in a balanced rule, with `t'` of height at most `h` and
its symbols in `S`. If `t[θ]` is ground, of height at most `h`, with its symbols in `S`, then so
is `t'[θ]`. -/
theorem step_bounded {S : Symbol → Prop} {h : Nat} {t t' : Term Symbol}
    {θ : Nat → Term Symbol}
    (hd : ∀ π' y, t'.subtermAt? π' = some (.var y) →
      ∃ π, t.subtermAt? π = some (.var y) ∧ π'.length ≤ π.length)
    (hh : ProtectedFork.height t' ≤ h) (hs : ∀ a ∈ GroundBasis.symbols t', S a)
    (hg : BoundedGround S h (t.subst θ)) :
    BoundedGround S h (t'.subst θ) := by
  refine boundedGround_subst hh hs fun π' y hy => ?_
  obtain ⟨π, hπ, hl⟩ := hd π' y hy
  exact boundedGround_mono (boundedGround_subtermAt? hg (Term.subtermAt?_subst θ hπ)).2
    (Nat.sub_le_sub_left hl h)

/-- Every step of a rule `R i` from a state of `K` is a step between states, when the rule has
the three hypotheses of `step_bounded`: each occurrence of a variable in its output `(R i).2`
has an occurrence of that variable in its input `(R i).1` at least as deep (`hd`), its output
has height at most `h` (`hh`), and the symbols of its output lie in `S` (`hs`). Then if the input
of `R i` under `θ` is the state `s`, its output under `θ` is a state `s'` with
`Step R S h i s s'`. -/
theorem exists_step {ι : Type u} (R : ι → Term Symbol × Term Symbol) {S : Symbol → Prop}
    {h : Nat} (i : ι)
    (hd : ∀ π' y, (R i).2.subtermAt? π' = some (.var y) →
      ∃ π, (R i).1.subtermAt? π = some (.var y) ∧ π'.length ≤ π.length)
    (hh : ProtectedFork.height (R i).2 ≤ h) (hs : ∀ a ∈ GroundBasis.symbols (R i).2, S a)
    (s : State S h) {θ : Nat → Term Symbol} (hθ : (R i).1.subst θ = s.val) :
    ∃ s' : State S h, Step R S h i s s' ∧ s'.val = (R i).2.subst θ := by
  have hg : BoundedGround S h ((R i).1.subst θ) := by
    rw [hθ]
    exact s.property
  exact ⟨⟨(R i).2.subst θ, step_bounded hd hh hs hg⟩, ⟨θ, hθ, rfl⟩, rfl⟩

/-! ## Balanced rules -/

/-- A variable `y` at an address `π` of `t` adds `f y (d + |π|)` to the measure of `t` at the
depth `d` (`ResourceClosure.measure`). -/
theorem le_measure_of_subtermAt? (f : Nat → Nat → Nat) {y : Nat} :
    ∀ {π : List Bool} {t : Term Symbol} {d : Nat}, t.subtermAt? π = some (.var y) →
      f y (d + π.length) ≤ ResourceClosure.measure f d t := by
  intro π
  induction π with
  | nil =>
    intro t d ht
    obtain rfl := Option.some.inj ht
    exact Nat.le_refl _
  | cons b π ih =>
    intro t d ht
    cases t with
    | var _ => simp [Term.subtermAt?] at ht
    | symbol _ => simp [Term.subtermAt?] at ht
    | pair l r =>
      simp only [List.length_cons, ResourceClosure.measure]
      rw [show d + (π.length + 1) = d + 1 + π.length by omega]
      cases b with
      | false => exact Nat.le_trans (ih (t := l) (d := d + 1) ht) (Nat.le_add_right _ _)
      | true => exact Nat.le_trans (ih (t := r) (d := d + 1) ht) (Nat.le_add_left _ _)

/-- A term whose measure at the depth `d` is not zero has a variable `x` at an address `π` with
`f x (d + |π|) ≠ 0`. -/
theorem exists_subtermAt?_of_measure (f : Nat → Nat → Nat) :
    ∀ {t : Term Symbol} {d : Nat}, ResourceClosure.measure f d t ≠ 0 →
      ∃ π x, t.subtermAt? π = some (.var x) ∧ f x (d + π.length) ≠ 0 := by
  intro t
  induction t with
  | var x =>
    intro d h
    exact ⟨[], x, rfl, h⟩
  | symbol _ =>
    intro d h
    exact absurd rfl h
  | pair l r ihl ihr =>
    intro d h
    by_cases hl : ResourceClosure.measure f (d + 1) l = 0
    · have hr : ResourceClosure.measure f (d + 1) r ≠ 0 := by
        intro hr
        apply h
        show ResourceClosure.measure f (d + 1) l + ResourceClosure.measure f (d + 1) r = 0
        rw [hl, hr]
      obtain ⟨π, x, hπ, hx⟩ := ihr hr
      refine ⟨true :: π, x, hπ, ?_⟩
      rw [List.length_cons, show d + (π.length + 1) = d + 1 + π.length by omega]
      exact hx
    · obtain ⟨π, x, hπ, hx⟩ := ihl hl
      refine ⟨false :: π, x, hπ, ?_⟩
      rw [List.length_cons, show d + (π.length + 1) = d + 1 + π.length by omega]
      exact hx

/-- In two terms with the same variables at the same depths (`ResourceClosure.Profile`), a
variable of the second at an address `π'` occurs in the first at an address of the same length,
its depth. -/
theorem exists_subtermAt?_of_profile {t t' : Term Symbol} (hp : ResourceClosure.Profile t t')
    {π' : List Bool} {y : Nat} (hy : t'.subtermAt? π' = some (.var y)) :
    ∃ π, t.subtermAt? π = some (.var y) ∧ π.length = π'.length := by
  have hle := le_measure_of_subtermAt?
    (fun x e => 1 - ((x - y) + (y - x) + (e - π'.length) + (π'.length - e))) (d := 0) hy
  rw [← hp _] at hle
  obtain ⟨π, x, hπ, hx⟩ := exists_subtermAt?_of_measure
    (fun x e => 1 - ((x - y) + (y - x) + (e - π'.length) + (π'.length - e))) (t := t) (d := 0)
    (by omega)
  obtain rfl : x = y := by omega
  exact ⟨π, hπ, by omega⟩

/-- **Lemma 5.4(1) (RES-047)**, its second sentence, for a balanced rule `(t, t')` (Paper IV,
Definition 2.3, `ResourceClosure.balancedFlow`) with `t'` of height at most `h` and its symbols
in `S`: if `t[θ]` lies in `K`, then so does `t'[θ]`. -/
theorem step_bounded_balanced {S : Symbol → Prop} {h : Nat} {t t' : Term Symbol}
    {θ : Nat → Term Symbol} (hb : ResourceClosure.balancedFlow t t')
    (hh : ProtectedFork.height t' ≤ h) (hs : ∀ a ∈ GroundBasis.symbols t', S a)
    (hg : BoundedGround S h (t.subst θ)) :
    BoundedGround S h (t'.subst θ) := by
  obtain ⟨-, -, hp⟩ := hb
  refine step_bounded (fun _ _ hy => ?_) hh hs hg
  obtain ⟨π, hπ, hl⟩ := exists_subtermAt?_of_profile hp hy
  exact ⟨π, hπ, Nat.le_of_eq hl.symm⟩

end CyclicWord
end TranscendentalSyntax
