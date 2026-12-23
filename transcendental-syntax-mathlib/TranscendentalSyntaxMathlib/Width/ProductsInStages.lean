import TranscendentalSyntaxMathlib.Width.PathReversal
import TranscendentalSyntax.Width.Chains.PathClosure
import TranscendentalSyntax.Ground.Basis

/-!
# Products in stages

Lemma 2.6 (RES-007), "Products in stages", of Paper IV (Resources) at main 1bc4e5e9: for flows
`E_1, …, E_n` as in Definition 2.4 (RES-005), with `n ≥ 2`, the principal product is defined
exactly when the principal product `F` of `E_1, …, E_{n-1}` is defined and the principal product
of `F` and `E_n` is defined, and then the two products are equal. Here the path `p` holds
`E_1, …, E_{n-1}` and `E_n = [c, e]` comes last (`Residuals.addLast p c e`); `μ'` is a principal
unifier of the equations of `p`, so that `F = [p.first[μ'], p.last[μ']]`.

* Step 1 of the paper's proof: `μ'` sends the variables of `E_n` injectively to variables that
  do not occur in `F`, so `E_n[μ']` is a copy of `E_n` renamed apart from `F`, and the product of
  `F` and `E_n` may be computed with it (`stage_renames`, `stage_fresh`). The core has the first
  half (`Principal.var_of_unused`, `Principal.injective_unused`); the second half is new: a
  principal unifier puts the variables of the unused variables in no image of a used one
  (`principal_unused_absent`).
* "Defined exactly when" (`stages_defined_iff`), from the core's
  `Principal.solvable_append_iff`.
* "The two products are equal": `μ'` followed by a principal unifier `τ` of the equation of `F`
  and `E_n[μ']` is a principal unifier of all the equations, with the same product
  (`stages_product`), from the core's `Principal.compose_append`; every other principal unifier
  gives a renaming of it (`stages_variant`), since products are defined up to renaming.

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `allAbsent` and
`freshScopes`; `FiniteUnification.Principal`, `Solves`, `Unused`, `compose`, `transform`,
`Principal.solvable_append_iff`, `Principal.compose_append`, `Principal.var_of_unused`,
`Principal.injective_unused`, `solves_append_iff`; `ResourceClosure.principal_exists`,
`principal_mutual`, `subst_eq_on_occ`; `Term.subst_congr_of_absent`, `Term.Absent`;
`GroundBasis.Variant`. From this package: `Width/PathReversal.lean` (`addLast`, `first_addLast`,
`last_addLast`, `equations_addLast`, `allAbsent_addLast`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure FiniteUnification Residuals

universe u
variable {Symbol : Type u}

/-! ## Variables of instances -/

/-- A variable is absent from an instance exactly when it is absent from the image of every
variable of the term. -/
theorem absent_subst_iff (σ : Nat → Term Symbol) (w : Nat) :
    ∀ t : Term Symbol, Term.Absent w (t.subst σ) ↔ ∀ z, ¬ Term.Absent z t → Term.Absent w (σ z)
  | .var y => by
    constructor
    · intro h z hz
      have hzy : z = y := Classical.byContradiction fun hn => hz fun h' => hn h'.symm
      subst hzy
      exact h
    · intro h
      exact h y fun hy => hy rfl
  | .symbol _ => by
    constructor
    · intro _ z hz
      exact absurd trivial hz
    · intro _
      trivial
  | .pair a b => by
    change (Term.Absent w (a.subst σ) ∧ Term.Absent w (b.subst σ)) ↔
      ∀ z, ¬ (Term.Absent z a ∧ Term.Absent z b) → Term.Absent w (σ z)
    rw [absent_subst_iff σ w a, absent_subst_iff σ w b]
    constructor
    · rintro ⟨ha, hb⟩ z hz
      by_cases hza : Term.Absent z a
      · exact hb z fun hzb => hz ⟨hza, hzb⟩
      · exact ha z hza
    · intro h
      exact ⟨fun z hz => h z fun hh => hz hh.1, fun z hz => h z fun hh => hz hh.2⟩

/-- **The images of unused variables are fresh.** A principal unifier `μ` sends a variable `x`
that the equations do not use to a variable `w` that occurs in no image `μ z` of a variable `z`
that they use. -/
theorem principal_unused_absent {eqs : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (hm : Principal eqs μ) {x w z : Nat} (hx : Unused x eqs) (hw : μ x = .var w)
    (hz : ¬ Unused z eqs) : Term.Absent w (μ z) := by
  classical
  apply Classical.byContradiction
  intro hocc
  let ρ : Nat → Term Symbol := fun y => if y = x then .pair (.var w) (.var w) else μ y
  have hagree : ∀ e ∈ eqs, ∀ t, (t = e.1 ∨ t = e.2) → t.subst ρ = t.subst μ := by
    intro e he t ht
    refine Term.subst_congr_of_absent fun v hv => ?_
    have hvx : v ≠ x := by
      rintro rfl
      rcases ht with rfl | rfl
      · exact hv (hx e he).1
      · exact hv (hx e he).2
    simp only [ρ, hvx, ↓reduceIte]
  have hρ : Solves eqs ρ := by
    intro e he
    rw [hagree e he e.1 (Or.inl rfl), hagree e he e.2 (Or.inr rfl)]
    exact hm.1 e he
  obtain ⟨θ, hθ⟩ := hm.2 ρ hρ
  have hzx : z ≠ x := fun h => hz (h ▸ hx)
  have hfix : (μ z).subst θ = μ z := by
    have h := hθ z
    simp only [ρ, hzx, ↓reduceIte] at h
    exact h.symm
  have hθw : θ w = .var w := subst_eq_on_occ hfix w hocc
  have h := hθ x
  simp only [ρ, ↓reduceIte, hw, Term.subst_var, hθw] at h
  cases h

/-! ## The paths of the lemma -/

/-- A variable absent from every flow of a path is unused by its equations. -/
theorem unused_of_allAbsent {x : Nat} : ∀ {p : Path Symbol}, p.allAbsent x → Unused x p.equations
  | .one _ _, _ => fun _ he => by simp [Path.equations] at he
  | .cons _ b p, ⟨_, hb, hp⟩ => fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hb, absent_first hp⟩
    · exact unused_of_allAbsent hp e he
where
  absent_first : ∀ {p : Path Symbol}, p.allAbsent x → Term.Absent x p.first
    | .one _ _, h => h.1
    | .cons _ _ _, h => h.1

/-- With fresh scopes, the path in front of a last flow has fresh scopes, and none of its
variables occurs in the last flow. -/
theorem freshScopes_of_addLast {c e : Term Symbol} :
    ∀ {p : Path Symbol}, (addLast p c e).freshScopes →
      p.freshScopes ∧ ∀ x, ¬ Term.Absent x (.pair c e) → p.allAbsent x
  | .one a b, hs => by
    refine ⟨trivial, fun x hx => ?_⟩
    apply Classical.byContradiction
    intro hab
    have hab' : ¬ Term.Absent x (.pair a b) := fun h => hab h
    exact hx (hs.1 x hab')
  | .cons a b p, hs => by
    obtain ⟨hd, hs'⟩ := hs
    obtain ⟨hp, hlast⟩ := freshScopes_of_addLast hs'
    refine ⟨⟨fun x hx => ((allAbsent_addLast p c e x).mp (hd x hx)).1, hp⟩, fun x hx => ?_⟩
    refine ⟨?_, ?_, hlast x hx⟩ <;>
    · apply Classical.byContradiction
      intro hn
      have hab : ¬ Term.Absent x (.pair a b) := fun h => hn (by first | exact h.1 | exact h.2)
      obtain ⟨-, hc, he⟩ := (allAbsent_addLast p c e x).mp (hd x hab)
      exact hx ⟨hc, he⟩

/-- The path of two flows `F = [p.first[μ'], p.last[μ']]` and `E_n[μ'] = [c[μ'], e[μ']]`, whose
principal product is "the principal product of `F` and `E_n`" of Lemma 2.6. -/
def stagePath (p : Path Symbol) (c e : Term Symbol) (μ' : Nat → Term Symbol) : Path Symbol :=
  .cons (p.first.subst μ') (p.last.subst μ') (.one (c.subst μ') (e.subst μ'))

/-- **Lemma 2.6 (RES-007), Step 1, the copy is a renaming** (Paper IV (Resources) at main
1bc4e5e9): a principal unifier `μ'` of the equations of `p` sends the variables of the last flow
`[c, e]` injectively to variables. -/
theorem stage_renames {p : Path Symbol} {c e : Term Symbol} (hs : (addLast p c e).freshScopes)
    {μ' : Nat → Term Symbol} (hμ' : Principal p.equations μ') :
    (∀ x, ¬ Term.Absent x (.pair c e) → ∃ w, μ' x = .var w) ∧
      ∀ x y, ¬ Term.Absent x (.pair c e) → ¬ Term.Absent y (.pair c e) → μ' x = μ' y → x = y := by
  obtain ⟨-, hlast⟩ := freshScopes_of_addLast hs
  obtain ⟨θ, hθ⟩ := hμ'.var_of_unused
  refine ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
  · obtain ⟨w, hw, -⟩ := hθ x (unused_of_allAbsent (hlast x hx))
    exact ⟨w, hw⟩
  · exact hμ'.injective_unused (unused_of_allAbsent (hlast x hx))
      (unused_of_allAbsent (hlast y hy)) hxy

/-- **Lemma 2.6 (RES-007), Step 1, the copy is renamed apart** (Paper IV (Resources) at main
1bc4e5e9): no variable of `F = [p.first[μ'], p.last[μ']]` occurs in `E_n[μ'] = [c[μ'], e[μ']]`,
so the path of `F` and `E_n[μ']` has fresh scopes. -/
theorem stage_fresh {p : Path Symbol} {c e : Term Symbol} (hs : (addLast p c e).freshScopes)
    {μ' : Nat → Term Symbol} (hμ' : Principal p.equations μ') :
    (stagePath p c e μ').freshScopes := by
  obtain ⟨-, hlast⟩ := freshScopes_of_addLast hs
  -- the image of a variable of the last flow is absent from the image of a variable of `p`
  have key : ∀ x z w, ¬ Term.Absent x (.pair c e) → ¬ p.allAbsent z → μ' x = .var w →
      Term.Absent w (μ' z) := by
    intro x z w hx hz hw
    have hux := unused_of_allAbsent (hlast x hx)
    have hzx : z ≠ x := fun h => hz (h ▸ hlast x hx)
    by_cases huz : Unused z p.equations
    · obtain ⟨θ, hθ⟩ := hμ'.var_of_unused
      obtain ⟨w', hw', -⟩ := hθ z huz
      rw [hw']
      intro hww
      apply hzx
      exact hμ'.injective_unused huz hux (hw'.trans (hww ▸ hw.symm))
    · exact principal_unused_absent hμ' hux hw huz
  -- a variable of the first or last argument of `p` is a variable of `p`
  have hfirst : ∀ z, ¬ Term.Absent z p.first → ¬ p.allAbsent z := by
    intro z hz hp
    exact hz (unused_of_allAbsent.absent_first hp)
  have hlastp : ∀ z, ¬ Term.Absent z p.last → ¬ p.allAbsent z := by
    intro z hz hp
    exact hz (absent_last hp)
  refine ⟨fun v hv => ?_, trivial⟩
  -- `v` occurs in `F`; show it is absent from `c[μ']` and `e[μ']`
  have habs : ∀ t : Term Symbol, (∀ x, ¬ Term.Absent x t → ¬ Term.Absent x (.pair c e)) →
      Term.Absent v (t.subst μ') := by
    intro t ht
    rw [absent_subst_iff]
    intro x hx
    obtain ⟨w, hw⟩ := (stage_renames hs hμ').1 x (ht x hx)
    rw [hw]
    rintro rfl
    apply hv
    constructor
    · rw [absent_subst_iff]
      exact fun z hz => key x z w (ht x hx) (hfirst z hz) hw
    · rw [absent_subst_iff]
      exact fun z hz => key x z w (ht x hx) (hlastp z hz) hw
  exact ⟨habs c fun x hx h => hx h.1, habs e fun x hx h => hx h.2⟩
where
  absent_last : ∀ {p : Path Symbol} {z : Nat}, p.allAbsent z → Term.Absent z p.last
    | .one _ _, _, h => h.2
    | .cons _ _ p, _, h => absent_last (p := p) h.2.2

/-- **Lemma 2.6 (RES-007), "defined exactly when"** (Paper IV (Resources) at main 1bc4e5e9): the
principal product of `p` followed by `[c, e]` is defined exactly when the principal product `F`
of `p` is defined and the principal product of `F` and `[c, e]`, computed with the copy
`E_n[μ']`, is defined. -/
theorem stages_defined_iff (p : Path Symbol) (c e : Term Symbol) :
    (∃ ρ, Solves (addLast p c e).equations ρ) ↔
      ∃ μ', Principal p.equations μ' ∧ ∃ ν, Solves (stagePath p c e μ').equations ν := by
  rw [equations_addLast]
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := h
    obtain ⟨μ', hμ'⟩ := principal_exists ⟨ρ, ((solves_append_iff _ _ ρ).mp hρ).1⟩
    exact ⟨μ', hμ', (hμ'.solvable_append_iff (E₂ := [(p.last, c)])).mp ⟨ρ, hρ⟩⟩
  · rintro ⟨μ', hμ', h⟩
    exact (hμ'.solvable_append_iff (E₂ := [(p.last, c)])).mpr h

/-- **Lemma 2.6 (RES-007), "the two products are equal"** (Paper IV (Resources) at main
1bc4e5e9): if `μ'` is a principal unifier of the equations of `p` and `τ` one of the equation of
`F` and `E_n[μ']`, then `μ'` followed by `τ` is a principal unifier of all the equations, and the
principal product of `p` followed by `[c, e]` that it gives is the product of `F` and `E_n[μ']`
that `τ` gives. -/
theorem stages_product (p : Path Symbol) (c e : Term Symbol) {μ' τ : Nat → Term Symbol}
    (hμ' : Principal p.equations μ') (hτ : Principal (stagePath p c e μ').equations τ) :
    Principal (addLast p c e).equations (compose μ' τ) ∧
      (addLast p c e).first.subst (compose μ' τ) = (stagePath p c e μ').first.subst τ ∧
      (addLast p c e).last.subst (compose μ' τ) = (stagePath p c e μ').last.subst τ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [equations_addLast]
    exact hμ'.compose_append (E₂ := [(p.last, c)]) hτ
  · rw [first_addLast]
    exact (Term.subst_comp μ' τ p.first).symm
  · rw [last_addLast]
    exact (Term.subst_comp μ' τ e).symm

/-- **Lemma 2.6 (RES-007), for every principal unifier** (Paper IV (Resources) at main
1bc4e5e9): products are defined up to renaming, and every principal unifier of all the
equations gives a renaming of the product in stages. -/
theorem stages_variant (p : Path Symbol) (c e : Term Symbol) {μ μ' τ : Nat → Term Symbol}
    (hμ : Principal (addLast p c e).equations μ) (hμ' : Principal p.equations μ')
    (hτ : Principal (stagePath p c e μ').equations τ) :
    GroundBasis.Variant
      (.pair ((addLast p c e).first.subst μ) ((addLast p c e).last.subst μ))
      (.pair ((stagePath p c e μ').first.subst τ) ((stagePath p c e μ').last.subst τ)) := by
  obtain ⟨hw, hf, hl⟩ := stages_product p c e hμ' hτ
  obtain ⟨θ, σ, h₁, h₂⟩ :=
    principal_mutual hμ hw (.pair (addLast p c e).first (addLast p c e).last)
  rw [← hf, ← hl]
  exact ⟨⟨σ, h₂⟩, ⟨θ, h₁⟩⟩

end GradedFlows
end Contraction
