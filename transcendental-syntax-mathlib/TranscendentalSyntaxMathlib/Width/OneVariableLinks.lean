import TranscendentalSyntaxMathlib.Width.CycleRankOne
import TranscendentalSyntaxMathlib.Width.OneVariableTerms
import TranscendentalSyntaxMathlib.Width.RouteFlows
import TranscendentalSyntaxMathlib.Width.ShiftGradedClauses

/-!
# The links of row 6: free links, bounded links and letters

Paper IV (Resources), Appendix A.6, "Row 6: one variable", the parts *Links* and the definition
of the letters, for the programmes of row 6 of Table 5 of Theorem 7.12 (RES-082): each argument on
`R` has at most one variable, which may occur several times (`OneVariable`).

* **Arguments read in `y`** (`argY`, `varAt`, `subst_rename_eq`): the argument at a position on
  `R` is read in `y` (`OneVarTerm.ofTerm`), and its variable is `varAt`. Under a substitution `σ`,
  the argument of an occurrence of the instance `n` is `argY[σ (slot n x)/y]`, for its variable
  `x`.
* **Free links** (`IsFree`, `subst_eq_iff_of_mul_eq`): the link from a position `r` to a position
  `r'`, whose arguments have a variable, is *free* with `φ` when `t_{r'} = t_r φ` in `y`. The
  solutions of its equation are then exactly those with `y_r = φ[y_{r'}]`, by injectivity.
* **Other links are bounded** (`height_le_of_not_mul_eq`, `height_le_of_not_hasVar`): when the
  link is free in neither direction, every solution gives its two variables values of height at
  most `3h`, for `h` a bound of the heights of the arguments on `R`; a variable linked to a ground
  argument gets a value of height at most `h`.
* **Letters** (`factorsOf`, `IsLetter`): the irreducible factors of a chosen factorisation of each
  free `φ` of a link between partners, two positions on `R` whose literals are complementary. A
  letter is irreducible, of height at most `h` (`IsLetter.irreducible`, `IsLetter.height_le`), and a
  free `φ` has at most `h` letters, of product `φ`. Two different letters have common values of
  height at most `3h` (`IsLetter.height_subst_le`).
* **The links of a matching** (`link_subst_eq`): a solution of a matching of `P` on `R` solves, at
  each link, the equation of the two arguments read in `y`, with the values of their variables.

**Differences from the paper.** The paper classifies a link by a principal unifier of its equation:
*free* when it binds one variable to a one-variable term in the other, *fixed* when it binds both to
ground terms, which are then its only solution. Here a link is free when one argument is the product
of the other by a term in `y`, and otherwise two lemmas of the Lean proof, the comparison from the
root and equal values at one argument (`Width/OneVariableTerms.lean`), bound every solution by `3h`,
with no unifier: the threshold of the low values is a height, `3h`, where the paper's `m_6` bounds
sizes through the common values of letters and the values of fixed links. The factorisation into
letters is chosen, not shown to be unique.

Uses, from the core: `Clause`, `FiniteUnification.Solves`, `Item.literal`, `ProtectedFork.height`,
`slot`; `Interaction` with `argument_eq_some`, `equations`, `instances`, `links` and
`solves_equations_iff`; `Literal` with `arg`, `Complementary` and `symbol`; `Occurrence` with `inst`
and `pos`; `Term` with `pair`, `rename`, `subst`, `subst_pair`, `subst_rename`, `symbol`, `var` and
`vars`. From this package: `Width/CycleRankOne.lean` (`argAt_of_literalAt`), `Width/Matchings.lean`
(`HeightsAtMost`, `IsMatching` and `IsMatching.partners`), `Width/OneVariableTerms.lean`
(`OneVarTerm` with `eq_or_subst_eq`, `exists_factors`, `HasVar`, `hasVar_mul_iff`, `height`,
`height_le_of_subst_eq_subst`, `height_mul_le`, `height_subst_le`, `height_subst_le_of_irreducible`,
`height_subst_of_not_hasVar`, `Irreducible`, `Irreducible.hasVar`, `Irreducible.ne_var`, `IsSub`,
`IsSub.height_le`, `le_height_mul`, `le_height_subst`, `length_le_height_prod`, `mul`, `mul_var`,
`pair`, `prod`, `subst`, `subst_injective`, `subst_mul`, `subst_pair`, `symbol`, `termHeight_pair`
and `var`), `Width/RouteFlows.lean` (`argAt`, `literal_eq_literalAt`, `literalAt` and `PositionOn`)
and `Width/ShiftGradedClauses.lean` (`mem_of_literalAt`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}

namespace OneVarTerm

/-! ## Terms of the library in one variable -/

/-- **A term read in `y`**: each variable becomes `y`. For a term whose variables are all `x`,
`t[ρ]` is `(ofTerm t)[ρ x/y]` (`subst_ofTerm`). -/
def ofTerm : Term Symbol → OneVarTerm Symbol
  | .var _ => .var
  | .symbol a => .symbol a
  | .pair a b => .pair (ofTerm a) (ofTerm b)

/-- **A term whose variables are all `x`**, under a substitution `ρ`, is the term read in `y`
with `ρ x` put in. -/
theorem subst_ofTerm (ρ : Nat → Term Symbol) {x : Nat} :
    ∀ {t : Term Symbol}, (∀ x' ∈ t.vars, x' = x) → t.subst ρ = (ofTerm t).subst (ρ x)
  | .var x', h => by
    rw [h x' (by simp [Term.vars])]
    rfl
  | .symbol _, _ => rfl
  | .pair a b, h => by
    rw [Term.subst_pair, ofTerm, subst_pair,
      subst_ofTerm ρ (fun x' hx => h x' (by simp [Term.vars, hx])),
      subst_ofTerm ρ (fun x' hx => h x' (by simp [Term.vars, hx]))]

/-- A term read in `y` has its height. -/
theorem height_ofTerm : ∀ t : Term Symbol, (ofTerm t).height = ProtectedFork.height t
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair a b => by rw [ofTerm, height, height_ofTerm a, height_ofTerm b, termHeight_pair]

/-- `y` occurs in a term read in `y` exactly when the term has a variable. -/
theorem hasVar_ofTerm_iff : ∀ t : Term Symbol, (ofTerm t).HasVar ↔ t.vars ≠ []
  | .var _ => by simp [ofTerm, HasVar, Term.vars]
  | .symbol _ => by simp [ofTerm, HasVar, Term.vars]
  | .pair a b => by
    change (ofTerm a).HasVar ∨ (ofTerm b).HasVar ↔ a.vars ++ b.vars ≠ []
    rw [hasVar_ofTerm_iff a, hasVar_ofTerm_iff b]
    constructor
    · rintro (h | h) he
      · exact h (List.append_eq_nil_iff.mp he).1
      · exact h (List.append_eq_nil_iff.mp he).2
    · intro h
      by_cases ha : a.vars = []
      · exact Or.inr fun hb => h (by rw [ha, hb]; rfl)
      · exact Or.inl ha

/-! ## Free and bounded links, in `y` -/

/-- **A free link**: if `u' = u φ` and `y` occurs in `u`, then `u[g/y] = u'[g'/y]` exactly when
`g = φ[g'/y]`. -/
theorem subst_eq_iff_of_mul_eq {u u' φ : OneVarTerm Symbol} (hu : u.HasVar) (hf : u' = u.mul φ)
    (g g' : Term Symbol) : u.subst g = u'.subst g' ↔ g = φ.subst g' := by
  rw [hf, subst_mul]
  exact ⟨fun h => subst_injective hu h, fun h => by rw [h]⟩

/-- One case of the bounded links: `u[g/y] = u'[g'/y]` with `g = s[g'/y]` for a subterm `s` of
`u'`, when `u'` is not the product of `u` by a term in `y`. -/
theorem height_le_of_not_mul_eq_aux {u u' : OneVarTerm Symbol} {k : Nat} (hu : u.height ≤ k)
    (hu' : u'.height ≤ k) (hv' : u'.HasVar) (hnf : ∀ φ, u' ≠ u.mul φ) {g g' : Term Symbol}
    (h : u.subst g = u'.subst g') {s : OneVarTerm Symbol} (hs : IsSub s u')
    (hg : g = s.subst g') :
    ProtectedFork.height g ≤ 3 * k ∧ ProtectedFork.height g' ≤ 3 * k := by
  have hsk := hs.height_le
  by_cases hsv : s.HasVar
  · have he : (u.mul s).subst g' = u'.subst g' := by rw [subst_mul, ← hg, h]
    have hne : u.mul s ≠ u' := fun e => hnf s e.symm
    have hg' := height_le_of_subst_eq_subst he hne
    have hm := height_mul_le s u
    have hs' := height_subst_le g' s
    rw [← hg] at hs'
    omega
  · have hg' : ProtectedFork.height g = s.height := by
      rw [hg]
      exact height_subst_of_not_hasVar g' hsv
    have h₁ := le_height_subst g' hv'
    have h₂ := height_subst_le g u
    rw [← h] at h₁
    omega

/-- **The bounded links** (Paper IV, Appendix A.6, row 6, *Links*): if neither of `u` and `u'`,
both with `y`, is the product of the other by a term in `y`, every solution of `u[g/y] = u'[g'/y]`
has `g` and `g'` of height at most `3k`, for `k` a bound of the heights of `u` and `u'`. -/
theorem height_le_of_not_mul_eq {u u' : OneVarTerm Symbol} {k : Nat} (hu : u.height ≤ k)
    (hu' : u'.height ≤ k) (hv : u.HasVar) (hv' : u'.HasVar) (hnf : ∀ φ, u' ≠ u.mul φ)
    (hnf' : ∀ φ, u ≠ u'.mul φ) {g g' : Term Symbol} (h : u.subst g = u'.subst g') :
    ProtectedFork.height g ≤ 3 * k ∧ ProtectedFork.height g' ≤ 3 * k := by
  rcases eq_or_subst_eq u u' h with he | ⟨s, hs, -, hg⟩ | ⟨s, hs, -, hg⟩
  · exact absurd (by rw [he, mul_var]) (hnf .var)
  · exact height_le_of_not_mul_eq_aux hu hu' hv' hnf h hs hg
  · have := height_le_of_not_mul_eq_aux hu' hu hv hnf' h.symm hs hg
    exact ⟨this.2, this.1⟩

/-- **A variable linked to a ground argument** gets a value of at most its height. -/
theorem height_le_of_not_hasVar {u u' : OneVarTerm Symbol} (hv : u.HasVar) (hv' : ¬ u'.HasVar)
    {g g' : Term Symbol} (h : u.subst g = u'.subst g') : ProtectedFork.height g ≤ u'.height := by
  have h₁ := le_height_subst g hv
  rw [h, height_subst_of_not_hasVar g' hv'] at h₁
  exact h₁

/-! ## Letters -/

/-- **Factors of a one-variable term**: irreducible terms of at most its height, at most its
height of them, whose product it is when it has `y` (`exists_factors`); for a term without `y`,
the empty list does. -/
theorem exists_factorsOf (φ : OneVarTerm Symbol) : ∃ l : List (OneVarTerm Symbol),
    (φ.HasVar → prod l = φ) ∧ l.length ≤ φ.height ∧
      ∀ ψ ∈ l, ψ.Irreducible ∧ ψ.height ≤ φ.height := by
  by_cases h : φ.HasVar
  · obtain ⟨l, hl, hψ⟩ := exists_factors φ h
    have hlen := length_le_height_prod (l := l) fun ψ hψ' =>
      ⟨(hψ ψ hψ').1.hasVar, (hψ ψ hψ').1.ne_var⟩
    rw [hl] at hlen
    exact ⟨l, fun _ => hl, hlen, hψ⟩
  · exact ⟨[], fun h' => absurd h' h, Nat.zero_le _, fun ψ hψ => by simp at hψ⟩

/-- **The factors chosen** for a one-variable term (`exists_factorsOf`). -/
noncomputable def factorsOf (φ : OneVarTerm Symbol) : List (OneVarTerm Symbol) :=
  Classical.choose (exists_factorsOf φ)

/-- The chosen factors of a one-variable term with `y` have it as product. -/
theorem prod_factorsOf {φ : OneVarTerm Symbol} (h : φ.HasVar) : prod (factorsOf φ) = φ :=
  (Classical.choose_spec (exists_factorsOf φ)).1 h

/-- The chosen factors are irreducible, of height at most that of the term. -/
theorem irreducible_of_mem_factorsOf {φ ψ : OneVarTerm Symbol} (h : ψ ∈ factorsOf φ) :
    ψ.Irreducible ∧ ψ.height ≤ φ.height :=
  (Classical.choose_spec (exists_factorsOf φ)).2.2 ψ h

/-- A one-variable term has at most its height of chosen factors. -/
theorem length_factorsOf_le (φ : OneVarTerm Symbol) : (factorsOf φ).length ≤ φ.height :=
  (Classical.choose_spec (exists_factorsOf φ)).2.1

end OneVarTerm

open OneVarTerm

/-! ## Row 6 and its arguments read in `y` -/

section Programme

variable (P : ι → Clause Symbol) (R : Symbol → Prop)

/-- **Row 6 of Table 5** (Theorem 7.12, RES-082, Paper IV Section 7.7): each argument on `R` has
at most one variable, which may occur several times. -/
def OneVariable : Prop :=
  ∀ j (a : Literal Symbol), Item.literal a ∈ P j → R a.symbol →
    ∀ x ∈ a.arg.vars, ∀ x' ∈ a.arg.vars, x = x'

/-- **The variable of the argument** at the position `p` of `j`: its first variable, and `0` when
it has none. -/
def varAt (j : ι) (p : Nat) : Nat :=
  ((argAt P j p).vars.head?).getD 0

/-- **The argument** at the position `p` of `j`, read in `y`. -/
def argY (j : ι) (p : Nat) : OneVarTerm Symbol :=
  ofTerm (argAt P j p)

/-- **A free link** (Paper IV, Appendix A.6, row 6, *Links*): from the position `p` of `j` to the
position `p'` of `j'`, free with `φ` when `t_{p'} = t_p φ` in `y`; the variable at `p` is then `φ`
of the variable at `p'`. -/
def IsFree (j : ι) (p : Nat) (j' : ι) (p' : Nat) (φ : OneVarTerm Symbol) : Prop :=
  argY P j' p' = (argY P j p).mul φ

/-- **A letter** (Paper IV, Appendix A.6, row 6): a chosen factor of the term of a free link
between partners, two positions on `R` whose literals are complementary and whose arguments have a
variable. -/
def IsLetter (φ : OneVarTerm Symbol) : Prop :=
  ∃ j p j' p' ψ, PositionOn P R j p ∧ PositionOn P R j' p' ∧
    (∃ a b, literalAt P j p = some a ∧ literalAt P j' p' = some b ∧ a.Complementary b) ∧
    (argY P j p).HasVar ∧ (argY P j' p').HasVar ∧ IsFree P j p j' p' ψ ∧ φ ∈ factorsOf ψ

end Programme

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **Each variable of an argument on `R` is its variable `varAt`**, in row 6. -/
theorem eq_varAt (hP : OneVariable P R) {j : ι} {p : Nat} {a : Literal Symbol}
    (ha : literalAt P j p = some a) (hR : R a.symbol) : ∀ x ∈ a.arg.vars, x = varAt P j p := by
  intro x hx
  cases hv : a.arg.vars with
  | nil => rw [hv] at hx; cases hx
  | cons x₀ l =>
    have h₀ : varAt P j p = x₀ := by simp [varAt, argAt_of_literalAt ha, hv]
    rw [h₀]
    exact hP j a (mem_of_literalAt ha) hR x hx x₀ (by rw [hv]; exact List.mem_cons_self)

/-- **The argument of an occurrence under a substitution**, in row 6: the argument of the literal
`a` at the position `p` of `j`, renamed for the instance `n`, is `argY[σ (slot n x)/y]` for its
variable `x = varAt P j p`. -/
theorem subst_rename_eq (hP : OneVariable P R) {j : ι} {p : Nat} {a : Literal Symbol}
    (ha : literalAt P j p = some a) (hR : R a.symbol) (n : Nat) (σ : Nat → Term Symbol) :
    (a.arg.rename (slot n)).subst σ = (argY P j p).subst (σ (slot n (varAt P j p))) := by
  rw [Term.subst_rename, argY, argAt_of_literalAt ha]
  exact subst_ofTerm (fun x => σ (slot n x)) (eq_varAt hP ha hR)

/-- The argument on `R` at a position, read in `y`, has at most the height bound. -/
theorem height_argY_le_of_literalAt {h : Nat} (hH : HeightsAtMost P R h) {j : ι} {p : Nat}
    {a : Literal Symbol} (ha : literalAt P j p = some a) (hR : R a.symbol) :
    (argY P j p).height ≤ h := by
  rw [argY, height_ofTerm, argAt_of_literalAt ha]
  exact hH j a (mem_of_literalAt ha) hR

/-- The argument at a position on `R` has at most the height bound. -/
theorem PositionOn.height_argY_le {h : Nat} (hH : HeightsAtMost P R h) {j : ι} {p : Nat}
    (hp : PositionOn P R j p) : (argY P j p).height ≤ h := by
  obtain ⟨a, ha, hR⟩ := hp
  exact height_argY_le_of_literalAt hH ha hR

/-! ## Letters of row 6 -/

/-- A letter is irreducible. -/
theorem IsLetter.irreducible {φ : OneVarTerm Symbol} (h : IsLetter P R φ) : φ.Irreducible := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hφ⟩ := h
  exact (irreducible_of_mem_factorsOf hφ).1

/-- The term of a free link from an argument with `y` has at most the height of the second
argument. -/
theorem IsFree.height_le {j j' : ι} {p p' : Nat} {ψ : OneVarTerm Symbol}
    (hv : (argY P j p).HasVar) (hf : IsFree P j p j' p' ψ) : ψ.height ≤ (argY P j' p').height := by
  rw [hf]
  exact le_height_mul ψ hv

/-- The term of a free link to an argument with `y` has `y`. -/
theorem IsFree.hasVar {j j' : ι} {p p' : Nat} {ψ : OneVarTerm Symbol}
    (hv' : (argY P j' p').HasVar) (hf : IsFree P j p j' p' ψ) : ψ.HasVar := by
  rw [IsFree] at hf
  rw [hf] at hv'
  exact ((hasVar_mul_iff ψ _).mp hv').2

/-- A letter has at most the height bound. -/
theorem IsLetter.height_le {h : Nat} (hH : HeightsAtMost P R h) {φ : OneVarTerm Symbol}
    (hl : IsLetter P R φ) : φ.height ≤ h := by
  obtain ⟨_, _, _, _, ψ, _, hp', _, hv, _, hf, hφ⟩ := hl
  exact Nat.le_trans (irreducible_of_mem_factorsOf hφ).2
    (Nat.le_trans (hf.height_le hv) (hp'.height_argY_le hH))

/-- **Common values of letters** (Paper IV, Appendix A.6, row 6): two different letters have
common values of height at most `3h`. -/
theorem IsLetter.height_subst_le {h : Nat} (hH : HeightsAtMost P R h) {φ φ' : OneVarTerm Symbol}
    (hl : IsLetter P R φ) (hl' : IsLetter P R φ') (hne : φ ≠ φ') {g g' : Term Symbol}
    (he : φ.subst g = φ'.subst g') : ProtectedFork.height (φ.subst g) ≤ 3 * h :=
  height_subst_le_of_irreducible hl.irreducible hl'.irreducible hne he (hl.height_le hH)
    (hl'.height_le hH)

/-! ## The links of a matching -/

/-- **The equation of a link of a matching** (Paper IV, Appendix A.6, row 6): a solution `σ` of
a matching of `P` on `R` in row 6 equates, at each link from an occurrence `o` of an instance of
`j` to an occurrence `o'` of an instance of `j'`, the two arguments read in `y`, with the values
of their variables. -/
theorem link_subst_eq (hP : OneVariable P R) {Γ : TranscendentalSyntax.Interaction ι}
    (hΓ : IsMatching P R Γ) {σ : Nat → Term Symbol} (hσ : Solves (Γ.equations P) σ)
    {o o' : Occurrence} (hl : (o, o') ∈ Γ.links) {j j' : ι} (hj : Γ.instances[o.inst]? = some j)
    (hj' : Γ.instances[o'.inst]? = some j') :
    (argY P j o.pos).subst (σ (slot o.inst (varAt P j o.pos))) =
      (argY P j' o'.pos).subst (σ (slot o'.inst (varAt P j' o'.pos))) := by
  obtain ⟨a, b, ha, hb, hR, hc⟩ := hΓ.partners _ hl
  have hR' : R b.symbol := hc.2.1 ▸ hR
  have ha' := ha
  have hb' := hb
  rw [literal_eq_literalAt hj] at ha'
  rw [literal_eq_literalAt hj'] at hb'
  have hs := Interaction.solves_equations_iff.mp hσ _ hl _ _
    (Interaction.argument_eq_some.mpr ⟨a, ha, rfl⟩) (Interaction.argument_eq_some.mpr ⟨b, hb, rfl⟩)
  rw [subst_rename_eq hP ha' hR, subst_rename_eq hP hb' hR'] at hs
  exact hs

end Matchings
end Contraction
