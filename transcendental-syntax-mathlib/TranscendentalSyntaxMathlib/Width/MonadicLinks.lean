import TranscendentalSyntax.Terms.Unification.TotalExecutableUnifier
import TranscendentalSyntaxMathlib.Width.GradedDecision
import TranscendentalSyntaxMathlib.Width.MarkedTrees
import TranscendentalSyntaxMathlib.Width.MonadicLevels
import TranscendentalSyntaxMathlib.Width.OneVariableLinks

/-!
# The links of row 7: monadic unifiers

Paper IV (Resources), Theorem 7.12 *Decidable fragments* (RES-082), row 7 of its Table 5, and the
opening and part *Gains* of its proof in Appendix A.6, "Rows 7 and 8: marked contexts": the
bindings of the unifier of a pair of partners, and the marking scheme of the proof.

* **The pair and its unifier** (`pairEquation`, `pairUnifier`): for literals `b` at `r` and `b'`
  at `r'`, the equation `t_r ≐ t_{r'}` with the variable `y` of `t_r` renamed `slot 0 y` (the side
  `false`) and that of `t_{r'}` renamed `slot 1 y` (the side `true`), also for two positions of one
  index; the core's executable unifier (`TotalExecutableUnifier.solve`) gives a principal unifier
  when it succeeds. Two literals with one symbol and opposite signs are partners exactly when it
  succeeds (`pairUnifier_isSome_iff`): the paper's partners have a solvable equation, and what the
  unifier returns solves it.
* **Solutions factor through the unifier** (`eq_subst_of_derivation`): every solution `σ` has
  `σ v = μ(v)[σ]`. So two sides that solve the link of a pair give each variable the value of its
  binding (`sideValuation_eq_subst`), and two sides that agree with the bindings solve the link
  (`solves_of_sideVars`). For partners, the variables of a binding are variables of the pair
  (`mem_sideVars_of_mem_vars`).
* **Monadic unifiers** (`MonadicPair`, `Monadic`): the condition of row 7, read on the core's
  unifier of each ordered pair of partners: each variable of the pair is bound to a ground term
  (a *fixed* binding) or to a term with exactly one variable, possibly repeated, that is, read in
  `y`, a product of letters of `L` (a *free* binding).
* **The scheme** (`freeEdge`, `freeEdges`, `monadicScheme`): the local vertices of an index are the
  variables of its arguments on `R`, with no local edges; the link edges of a pair are its free
  bindings, from the variable of the term to the bound variable, with the level of the term as
  the gain forward and its opposite back, both directions allowed.
* **Values along the links** (`freeEdge_values`, `pick_gain`, `value_of_ground`): when two sides
  solve the link of a pair with a monadic unifier, the value at the bound end of a free edge is a
  word of letters, of the length of its gain, applied to the value at its other end; so the gain
  of a chosen free edge is the difference of the levels of the values at its ends; and a fixed
  binding gives its ground term.

**Readings.** The letters are an argument `L`: any list of one-variable terms other than `y`
without common values (`OneVarTerm.Letters`), over which the free terms factor. That the paper's
letters, the irreducible factors of these terms, are such a list, how they are found, and that
they are unique, stay by hand. The condition is read on the core's unifier of each ordered pair of
partners; that it does not depend on the principal unifier chosen, and the sentence on pure terms,
stay by hand. A variable that the unifier leaves alone is bound to nothing. A renaming `v ↦ v'` is
a binding to a term with exactly one variable, with the empty word, of level `0`. Both match "a
ground term or a term with exactly one variable" of the printed row 7.

Uses, from the core: `Clause`, `FiniteUnification.compose`, `FiniteUnification.Derivation`,
`FiniteUnification.Derivation.eliminate`, `FiniteUnification.Derivation.empty`,
`FiniteUnification.Derivation.orient`, `FiniteUnification.Derivation.pair`,
`FiniteUnification.Derivation.principal`, `FiniteUnification.Derivation.reflexive`,
`FiniteUnification.Equation`, `FiniteUnification.pivot_factor`, `FiniteUnification.Solves`,
`FiniteUnification.solves_congr`, `FiniteUnification.solves_cons_iff`,
`FiniteUnification.solves_flip_iff`, `FiniteUnification.solves_pair_iff`,
`FiniteUnification.solves_transform_iff`, `FiniteUnification.transform`, `ProtectedFork.height`,
`slot`, `slot_injective`, `slot_succ`, `TotalExecutableUnifier.solve`,
`TotalUnification.Result.impossible`, `TotalUnification.Result.solved`, `unslot`, `unslot_slot`;
`Literal` with `arg`, `Complementary`, `sign` and `symbol`; `Term` with `mem_vars_subst`, `pair`,
`pair.injEq`, `rename`, `single`, `subst`, `subst_comp`, `subst_congr`, `subst_id`, `subst_pair`,
`subst_rename`, `symbol`, `var` and `vars`. From this package: `Width/GradedDecision.lean`
(`argumentsOnR`), `Width/MarkedTrees.lean` (`MarkingScheme` with `linkEdges`, `localEdges` and
`vertices`; `SchemeEdge` with `bwd`, `dst`, `fwd`, `pick` and `src`), `Width/Matchings.lean`
(`complementary_iff_solvable`), `Width/MonadicLevels.lean` (`OneVarTerm.Letters`,
`OneVarTerm.levelIn`, `OneVarTerm.levelIn_prod`, `OneVarTerm.levelOf` and
`OneVarTerm.levelOf_subst_prod`), `Width/OneVariableLinks.lean` (`OneVarTerm.ofTerm` and
`OneVarTerm.subst_ofTerm`), `Width/OneVariableTerms.lean` (`OneVarTerm` with `prod`, `subst` and
`termHeight_pair`) and `Width/RouteFlows.lean` (`literalAt`). From Mathlib: `List.dedup`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification OneVarTerm

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Slots and sides -/

/-- **A slot read back is the slot**: when `unslot w = some (n, x)`, `w` is `slot n x`. -/
theorem slot_of_unslot : ∀ {w n x : Nat}, unslot w = some (n, x) → slot n x = w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro n x h
    rw [unslot] at h
    by_cases h0 : w = 0
    · simp [h0] at h
    · by_cases h1 : w % 2 = 1
      · simp only [h0, h1, ↓reduceDIte, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [slot, Nat.pow_zero, Nat.one_mul]
        omega
      · simp only [h0, h1, ↓reduceDIte, ↓reduceIte] at h
        obtain ⟨⟨n', x'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [slot_succ, ih (w / 2) (by omega) h']
        omega

/-- **The variable `y` of the side `s`** of a pair, renamed apart: `slot 0 y` on the side `false`,
the side of `r`, and `slot 1 y` on the side `true`, the side of `r'`. -/
def sideVar (s : Bool) (y : Nat) : Nat := slot s.toNat y

/-- Two variables of the sides of a pair are equal only when their sides and names are. -/
theorem sideVar_injective {s s' : Bool} {y y' : Nat} (h : sideVar s y = sideVar s' y') :
    s = s' ∧ y = y' := by
  obtain ⟨h₁, h₂⟩ := slot_injective h
  refine ⟨?_, h₂⟩
  cases s <;> cases s' <;> simp_all

/-- A variable of a side reads back as its side and name. -/
theorem unslot_sideVar (s : Bool) (y : Nat) : unslot (sideVar s y) = some (s.toNat, y) :=
  unslot_slot _ _

/-- **The variables of a pair**, with their sides, each once: those of `t_r` on the side `false`
and those of `t_{r'}` on the side `true`. -/
def sideVars (b b' : Literal Symbol) : List (Bool × Nat) :=
  (b.arg.vars.map (false, ·) ++ b'.arg.vars.map (true, ·)).dedup

/-- The variables of a pair are those of the argument of each side. -/
theorem mem_sideVars {b b' : Literal Symbol} {u : Bool × Nat} :
    u ∈ sideVars b b' ↔ u.2 ∈ (if u.1 then b'.arg else b.arg).vars := by
  obtain ⟨s, y⟩ := u
  cases s <;> simp [sideVars]

/-- The variables of a renamed term are the renamed variables. -/
theorem mem_vars_rename_slot {t : Term Symbol} {n w : Nat} :
    w ∈ (t.rename (slot n)).vars ↔ ∃ y ∈ t.vars, slot n y = w := by
  simp only [Term.rename, Term.mem_vars_subst, Term.vars, List.mem_singleton]
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩⟩

/-- **The equation of a pair** of literals, renamed apart: `t_r ≐ t_{r'}` with the variable `y` of
`t_r` renamed `slot 0 y` and that of `t_{r'}` renamed `slot 1 y`, also for two positions of one
index. -/
def pairEquation (b b' : Literal Symbol) : List (Equation Symbol) :=
  [(b.arg.rename (slot 0), b'.arg.rename (slot 1))]

/-- Each variable of the equation of a pair is the variable of a side. -/
theorem exists_sideVars_of_mem {b b' : Literal Symbol} {w : Nat}
    (hw : w ∈ (b.arg.rename (slot 0)).vars ∨ w ∈ (b'.arg.rename (slot 1)).vars) :
    ∃ u ∈ sideVars b b', sideVar u.1 u.2 = w := by
  rcases hw with hw | hw
  · obtain ⟨y, hy, rfl⟩ := mem_vars_rename_slot.mp hw
    exact ⟨(false, y), mem_sideVars.mpr hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := mem_vars_rename_slot.mp hw
    exact ⟨(true, y), mem_sideVars.mpr hy, rfl⟩

/-! ## Solutions factor through a derivation -/

/-- **A derivation's unifier binds every solution**: a solution `σ` of the equations has
`σ v = μ(v)[σ]` for every variable `v`, as `σ` is `μ` followed by `σ`. -/
theorem eq_subst_of_derivation {eqs : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (h : Derivation eqs μ) :
    ∀ {σ : Nat → Term Symbol}, Solves eqs σ → ∀ w, σ w = (μ w).subst σ := by
  induction h with
  | empty => intro σ _ w; rfl
  | reflexive t rest ih => exact fun hσ => ih ((solves_cons_iff _ _ _ _).mp hσ).2
  | orient t x rest ih => exact fun hσ => ih ((solves_flip_iff t x _ _).mp hσ)
  | pair a b c d rest ih => exact fun hσ => ih ((solves_pair_iff a b c d _ _).mp hσ)
  | @eliminate x rhs eqs ν habsent rest ih =>
    intro σ hσ w
    obtain ⟨hhead, htail⟩ := (solves_cons_iff _ _ _ σ).mp hσ
    have hx : σ x = rhs.subst σ := by simpa using hhead
    have htr : Solves (transform (Term.single x rhs) eqs) σ :=
      (solves_transform_iff eqs _ σ).mpr ((solves_congr eqs (pivot_factor x rhs σ hx)).mp htail)
    calc σ w = (Term.single x rhs w).subst σ := pivot_factor x rhs σ hx w
      _ = (Term.single x rhs w).subst fun w' => (ν w').subst σ :=
          congrArg (fun ρ => (Term.single x rhs w).subst ρ) (funext fun w' => ih htr w')
      _ = (compose (Term.single x rhs) ν w).subst σ := (Term.subst_comp ν σ _).symm

/-- A term whose substitutions agree is substituted alike at each of its variables. -/
theorem eq_of_subst_eq {σ σ' : Nat → Term Symbol} :
    ∀ {t : Term Symbol} {w : Nat}, w ∈ t.vars → t.subst σ = t.subst σ' → σ w = σ' w
  | .var x, w, hw, h => by
    simp only [Term.vars, List.mem_singleton] at hw
    subst hw
    simpa using h
  | .symbol _, _, hw, _ => by simp [Term.vars] at hw
  | .pair a b, w, hw, h => by
    simp only [Term.subst_pair, Term.pair.injEq] at h
    simp only [Term.vars, List.mem_append] at hw
    rcases hw with hw | hw
    · exact eq_of_subst_eq hw h.1
    · exact eq_of_subst_eq hw h.2

/-! ## Valuations of the two sides -/

/-- **The valuation of the two sides** of a link: `ρ s y` for the variable `y` of the side `s`. -/
def sideValuation (ρ : Bool → Nat → Term Symbol) (w : Nat) : Term Symbol :=
  match unslot w with
  | some (0, y) => ρ false y
  | some (1, y) => ρ true y
  | _ => .var w

/-- The valuation of the two sides at the variable `y` of the side `s` is `ρ s y`. -/
@[simp] theorem sideValuation_sideVar (ρ : Bool → Nat → Term Symbol) (s : Bool) (y : Nat) :
    sideValuation ρ (sideVar s y) = ρ s y := by
  cases s <;> simp [sideValuation, sideVar]

/-- **Two sides solve the link** exactly when their valuation solves the equation of the pair. -/
theorem solves_pairEquation_iff {b b' : Literal Symbol} (ρ : Bool → Nat → Term Symbol) :
    Solves (pairEquation b b') (sideValuation ρ) ↔
      b.arg.subst (ρ false) = b'.arg.subst (ρ true) := by
  have e₀ : (b.arg.rename (slot 0)).subst (sideValuation ρ) = b.arg.subst (ρ false) := by
    rw [Term.subst_rename]
    exact Term.subst_congr fun y _ => sideValuation_sideVar ρ false y
  have e₁ : (b'.arg.rename (slot 1)).subst (sideValuation ρ) = b'.arg.subst (ρ true) := by
    rw [Term.subst_rename]
    exact Term.subst_congr fun y _ => sideValuation_sideVar ρ true y
  constructor
  · intro h
    have h' := ((solves_cons_iff _ _ _ _).mp h).1
    rwa [e₀, e₁] at h'
  · intro h
    refine (solves_cons_iff _ _ _ _).mpr ⟨?_, fun e he => absurd he List.not_mem_nil⟩
    rw [e₀, e₁]
    exact h

/-! ## The core's unifier of a pair -/

section Unifier

variable [DecidableEq Symbol]

/-- **The core's unifier of a pair**: the principal unifier that the core's executable unifier
(`TotalExecutableUnifier.solve`) finds for the equation of the pair, when it finds one. -/
def pairUnifier (b b' : Literal Symbol) : Option (Nat → Term Symbol) :=
  match TotalExecutableUnifier.solve (pairEquation b b') with
  | .solved μ _ => some μ
  | .impossible _ => none

/-- A unifier that the core finds comes with a derivation. -/
theorem derivation_of_pairUnifier {b b' : Literal Symbol} {μ : Nat → Term Symbol}
    (h : pairUnifier b b' = some μ) : Derivation (pairEquation b b') μ := by
  unfold pairUnifier at h
  cases hs : TotalExecutableUnifier.solve (pairEquation b b') with
  | solved μ' c =>
    rw [hs] at h
    cases h
    exact c
  | impossible r =>
    rw [hs] at h
    cases h

/-- **Partners are the pairs that the core's unifier solves**: two literals with one symbol and
opposite signs are partners exactly when the core's unifier succeeds on the equation of their pair,
renamed apart. Partners have a solvable equation, by the paper's definition, so the unifier finds
one; and what it finds solves the equation (`Derivation.principal`). -/
theorem pairUnifier_isSome_iff {b b' : Literal Symbol} (hs : b.sign ≠ b'.sign)
    (hf : b.symbol = b'.symbol) : (pairUnifier b b').isSome ↔ b.Complementary b' := by
  rw [complementary_iff_solvable]
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := Option.isSome_iff_exists.mp h
    exact ⟨hs, hf, μ, (derivation_of_pairUnifier hμ).principal.1⟩
  · rintro ⟨-, -, ρ, hρ⟩
    unfold pairUnifier
    cases hr : TotalExecutableUnifier.solve (pairEquation b b') with
    | solved μ _ => rfl
    | impossible r => exact absurd hρ (r ρ)

/-- **The core's unifier solves every pair of partners.** -/
theorem exists_pairUnifier {b b' : Literal Symbol} (h : b.Complementary b') :
    ∃ μ, pairUnifier b b' = some μ :=
  Option.isSome_iff_exists.mp ((pairUnifier_isSome_iff h.1 h.2.1).mpr h)

/-- **The core's unifier binds every solution of a link**: when two sides solve the link of a pair,
each variable has the value of its binding. -/
theorem sideValuation_eq_subst {b b' : Literal Symbol} {μ : Nat → Term Symbol}
    (hμ : pairUnifier b b' = some μ) {ρ : Bool → Nat → Term Symbol}
    (hρ : b.arg.subst (ρ false) = b'.arg.subst (ρ true)) (w : Nat) :
    sideValuation ρ w = (μ w).subst (sideValuation ρ) :=
  eq_subst_of_derivation (derivation_of_pairUnifier hμ) ((solves_pairEquation_iff ρ).mpr hρ) w

/-- **Two sides that agree with the bindings solve the link**: when each variable of the pair has
the value of its binding under the core's unifier, the two sides solve the link. -/
theorem solves_of_sideVars {b b' : Literal Symbol} {μ : Nat → Term Symbol}
    (hμ : pairUnifier b b' = some μ) {ρ : Bool → Nat → Term Symbol}
    (h : ∀ u ∈ sideVars b b', ρ u.1 u.2 = (μ (sideVar u.1 u.2)).subst (sideValuation ρ)) :
    b.arg.subst (ρ false) = b'.arg.subst (ρ true) := by
  rw [← solves_pairEquation_iff]
  have hb : ∀ w, (w ∈ (b.arg.rename (slot 0)).vars ∨ w ∈ (b'.arg.rename (slot 1)).vars) →
      sideValuation ρ w = (μ w).subst (sideValuation ρ) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := exists_sideVars_of_mem hw
    rw [sideValuation_sideVar]
    exact h u hu
  have e := ((solves_cons_iff _ _ _ μ).mp (derivation_of_pairUnifier hμ).principal.1).1
  refine (solves_cons_iff _ _ _ _).mpr ⟨?_, fun e he => absurd he List.not_mem_nil⟩
  calc (b.arg.rename (slot 0)).subst (sideValuation ρ)
      = ((b.arg.rename (slot 0)).subst μ).subst (sideValuation ρ) := by
        rw [Term.subst_comp]
        exact Term.subst_congr fun w hw => hb w (Or.inl hw)
    _ = ((b'.arg.rename (slot 1)).subst μ).subst (sideValuation ρ) := by rw [e]
    _ = (b'.arg.rename (slot 1)).subst (sideValuation ρ) := by
        rw [Term.subst_comp]
        exact (Term.subst_congr fun w hw => hb w (Or.inr hw)).symm

/-- **The variables of a binding are variables of the pair**, for partners: changing a solution at
another variable would keep it a solution, and change the value of the bound variable. -/
theorem mem_sideVars_of_mem_vars {b b' : Literal Symbol} (hc : b.Complementary b')
    {μ : Nat → Term Symbol} (hμ : pairUnifier b b' = some μ) {u : Bool × Nat}
    (hu : u ∈ sideVars b b') {w : Nat} (hw : w ∈ (μ (sideVar u.1 u.2)).vars) :
    ∃ u' ∈ sideVars b b', sideVar u'.1 u'.2 = w := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨-, -, σ, hσ⟩ := (complementary_iff_solvable b b').mp hc
  have hw' : ∀ x, (x ∈ (b.arg.rename (slot 0)).vars ∨ x ∈ (b'.arg.rename (slot 1)).vars) →
      x ≠ w := by
    intro x hx e
    obtain ⟨u', hu', hx'⟩ := exists_sideVars_of_mem hx
    exact hne ⟨u', hu', hx'.trans e⟩
  let σ' : Nat → Term Symbol := fun x => if x = w then .pair (σ w) (σ w) else σ x
  have hagree : ∀ t : Term Symbol, (∀ x ∈ t.vars, x ≠ w) → t.subst σ' = t.subst σ :=
    fun t ht => Term.subst_congr fun x hx => ite_eq_right (ht x hx)
  have hσ' : Solves (pairEquation b b') σ' := by
    have e := ((solves_cons_iff _ _ _ σ).mp hσ).1
    refine (solves_cons_iff _ _ _ _).mpr ⟨?_, fun e he => absurd he List.not_mem_nil⟩
    rw [hagree _ fun x hx => hw' x (Or.inl hx), hagree _ fun x hx => hw' x (Or.inr hx)]
    exact e
  have hv : sideVar u.1 u.2 ≠ w := fun e => hne ⟨u, hu, e⟩
  have h₁ := eq_subst_of_derivation (derivation_of_pairUnifier hμ) hσ (sideVar u.1 u.2)
  have h₂ := eq_subst_of_derivation (derivation_of_pairUnifier hμ) hσ' (sideVar u.1 u.2)
  have h₃ : σ' (sideVar u.1 u.2) = σ (sideVar u.1 u.2) := ite_eq_right hv
  have h₄ : (μ (sideVar u.1 u.2)).subst σ = (μ (sideVar u.1 u.2)).subst σ' := by
    rw [← h₁, ← h₂, h₃]
  have h₅ := eq_of_subst_eq hw h₄
  have h₆ : σ' w = .pair (σ w) (σ w) := ite_eq_left rfl
  rw [h₆] at h₅
  have h₇ := congrArg ProtectedFork.height h₅
  rw [termHeight_pair] at h₇
  omega

end Unifier

/-! ## Monadic unifiers -/

section Monadic

/-- **The bindings of a monadic unifier** of a pair: the unifier `μ` binds each variable of the pair
to a ground term, or to a term with exactly one variable, possibly repeated, which, read in `y`, is
a product of letters of `L`. A variable that `μ` leaves alone is such a term, with the empty
product. -/
def MonadicPair (L : List (OneVarTerm Symbol)) (b b' : Literal Symbol) (μ : Nat → Term Symbol) :
    Prop :=
  ∀ u ∈ sideVars b b', (μ (sideVar u.1 u.2)).vars = [] ∨
    ((∀ w ∈ (μ (sideVar u.1 u.2)).vars, ∀ w' ∈ (μ (sideVar u.1 u.2)).vars, w = w') ∧
      ∃ ws : List (OneVarTerm Symbol), (∀ φ ∈ ws, φ ∈ L) ∧ prod ws = ofTerm (μ (sideVar u.1 u.2)))

variable [DecidableEq Symbol]

/-- **Row 7, monadic unifiers** (Theorem 7.12, RES-082, row 7 of its Table 5), for the letters `L`:
for each ordered pair of partners `(r, r')`, the core's unifier of `t_r ≐ t_{r'}`, renamed apart,
binds each variable of the pair to a ground term or to a term with exactly one variable that is a
product of letters. That no two letters have a common value is `OneVarTerm.Letters L`. -/
def Monadic (P : ι → Clause Symbol) (R : Symbol → Prop) (L : List (OneVarTerm Symbol)) : Prop :=
  ∀ {j : ι} {p : Nat} {j' : ι} {p' : Nat} {b b' : Literal Symbol} {μ : Nat → Term Symbol},
    literalAt P j p = some b → literalAt P j' p' = some b' → R b.symbol → b.Complementary b' →
      pairUnifier b b' = some μ → MonadicPair L b b' μ

/-- **The free binding of the variable `u`** of a pair, as a link edge of the scheme of row 7:
when the unifier `μ` binds `u` to a term other than `u` with a variable, the edge from the side and
name of the first variable of the term to `u`, with the level of the term as its gain forward and
its opposite back. -/
def freeEdge (L : List (OneVarTerm Symbol)) (μ : Nat → Term Symbol) (u : Bool × Nat) :
    Option (SchemeEdge (Bool × Nat)) :=
  if μ (sideVar u.1 u.2) = .var (sideVar u.1 u.2) then none
  else match (μ (sideVar u.1 u.2)).vars.head? with
    | none => none
    | some w => match unslot w with
      | some (i, y') => if i ≤ 1 then
          some ⟨(decide (i = 1), y'), u, some (levelIn L (ofTerm (μ (sideVar u.1 u.2))) : Int),
            some (-(levelIn L (ofTerm (μ (sideVar u.1 u.2))) : Int))⟩ else none
      | none => none

/-- **The free edges of a pair**: the free bindings of its variables. -/
def freeEdges (L : List (OneVarTerm Symbol)) (μ : Nat → Term Symbol) (b b' : Literal Symbol) :
    List (SchemeEdge (Bool × Nat)) :=
  (sideVars b b').filterMap (freeEdge L μ)

/-- **The link edges of row 7 between two positions**: the free edges of the pair of their literals
under the core's unifier; none when a position holds no literal or the unifier fails. -/
def pairEdgesOf (L : List (OneVarTerm Symbol)) :
    Option (Literal Symbol) → Option (Literal Symbol) → List (SchemeEdge (Bool × Nat))
  | some b, some b' => match pairUnifier b b' with
    | some μ => freeEdges L μ b b'
    | none => []
  | _, _ => []

/-- **The marking scheme of row 7** (proof of row 7, *Gains*): the local vertices of an index are
the variables of its arguments on `R`, with no local edges; the link edges of a pair of positions
are the free bindings of the core's unifier of their literals, allowed in both directions. -/
def monadicScheme (P : ι → Clause Symbol) (R : Symbol → Prop) [DecidablePred R]
    (L : List (OneVarTerm Symbol)) : MarkingScheme ι Nat where
  vertices j := (argumentsOnR P R j).flatMap Term.vars
  localEdges _ := []
  linkEdges j p j' p' := pairEdgesOf L (literalAt P j p) (literalAt P j' p')

variable {L : List (OneVarTerm Symbol)}

/-- The free edges of a pair are the free bindings of its variables. -/
theorem mem_freeEdges {μ : Nat → Term Symbol} {b b' : Literal Symbol}
    {e : SchemeEdge (Bool × Nat)} :
    e ∈ freeEdges L μ b b' ↔ ∃ u ∈ sideVars b b', freeEdge L μ u = some e := by
  simp [freeEdges, List.mem_filterMap]

/-- The link edges of two positions holding literals with a unifier are its free edges. -/
theorem pairEdgesOf_some {b b' : Literal Symbol} {μ : Nat → Term Symbol}
    (hμ : pairUnifier b b' = some μ) : pairEdgesOf L (some b) (some b') = freeEdges L μ b b' := by
  simp only [pairEdgesOf, hμ]

/-- The first variable of a list of variables is one of them. -/
theorem mem_of_head?_eq_some {l : List Nat} {w : Nat} (h : l.head? = some w) : w ∈ l := by
  cases l with
  | nil => cases h
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self

/-- **A free edge**: the unifier binds its end `dst` to a term other than `dst`, whose first
variable is its end `src`, and its gains are the level of the term and its opposite. -/
theorem freeEdge_eq_some {μ : Nat → Term Symbol} {u : Bool × Nat} {e : SchemeEdge (Bool × Nat)}
    (h : freeEdge L μ u = some e) :
    μ (sideVar u.1 u.2) ≠ .var (sideVar u.1 u.2) ∧ e.dst = u ∧
      (μ (sideVar u.1 u.2)).vars.head? = some (sideVar e.src.1 e.src.2) ∧
      e.fwd = some (levelIn L (ofTerm (μ (sideVar u.1 u.2))) : Int) ∧
      e.bwd = some (-(levelIn L (ofTerm (μ (sideVar u.1 u.2))) : Int)) := by
  unfold freeEdge at h
  by_cases h0 : μ (sideVar u.1 u.2) = .var (sideVar u.1 u.2)
  · simp only [h0, ↓reduceIte] at h
    cases h
  · simp only [h0, ↓reduceIte] at h
    cases hh : (μ (sideVar u.1 u.2)).vars.head? with
    | none =>
      simp only [hh] at h
      cases h
    | some w =>
      cases hs : unslot w with
      | none =>
        simp only [hh, hs] at h
        cases h
      | some q =>
        obtain ⟨i, y'⟩ := q
        by_cases hi : i ≤ 1
        · simp only [hh, hs, hi, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hw : sideVar (decide (i = 1)) y' = w := by
            rw [← slot_of_unslot hs]
            unfold sideVar
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
          exact ⟨h0, rfl, by rw [hw], rfl, rfl⟩
        · simp only [hh, hs, hi, ↓reduceIte] at h
          cases h

/-- **Every free binding is an edge**, for partners: a variable of the pair that the unifier binds
to a term other than itself with a variable has its free edge. -/
theorem exists_freeEdge {b b' : Literal Symbol} (hc : b.Complementary b') {μ : Nat → Term Symbol}
    (hμ : pairUnifier b b' = some μ) {u : Bool × Nat} (hu : u ∈ sideVars b b')
    (hv : μ (sideVar u.1 u.2) ≠ .var (sideVar u.1 u.2)) (hne : (μ (sideVar u.1 u.2)).vars ≠ []) :
    ∃ e, freeEdge L μ u = some e := by
  obtain ⟨w, ws, hws⟩ := List.exists_cons_of_ne_nil hne
  have hw : w ∈ (μ (sideVar u.1 u.2)).vars := by rw [hws]; exact List.mem_cons_self
  obtain ⟨⟨s', y'⟩, -, rfl⟩ := mem_sideVars_of_mem_vars hc hμ hu hw
  have hs : (freeEdge L μ u).isSome := by
    simp only [freeEdge, hv, ↓reduceIte, hws, List.head?_cons, unslot_sideVar, Bool.toNat_le,
      Option.isSome_some]
  exact Option.isSome_iff_exists.mp hs

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **The values along a free edge**: when two sides solve the link of a pair of partners whose
unifier is monadic, the value at the bound end `dst` of a free edge is a word of letters applied to
the value at its end `src`; the length of the word is the gain forward, and its opposite the gain
back; both ends are variables of the pair. -/
theorem freeEdge_values (hL : Letters L) {b b' : Literal Symbol} (hc : b.Complementary b')
    {μ : Nat → Term Symbol} (hμ : pairUnifier b b' = some μ) (hM : MonadicPair L b b' μ)
    {e : SchemeEdge (Bool × Nat)} (he : e ∈ freeEdges L μ b b') :
    ∃ ws : List (OneVarTerm Symbol), (∀ φ ∈ ws, φ ∈ L) ∧ e.fwd = some (ws.length : Int) ∧
      e.bwd = some (-(ws.length : Int)) ∧ e.src ∈ sideVars b b' ∧ e.dst ∈ sideVars b b' ∧
      ∀ ρ : Bool → Nat → Term Symbol, b.arg.subst (ρ false) = b'.arg.subst (ρ true) →
        ρ e.dst.1 e.dst.2 = (prod ws).subst (ρ e.src.1 e.src.2) := by
  obtain ⟨u, hu, hfe⟩ := mem_freeEdges.mp he
  obtain ⟨-, hdst, hhead, hfwd, hbwd⟩ := freeEdge_eq_some hfe
  have hsrc := mem_of_head?_eq_some hhead
  rcases hM u hu with hg | ⟨hone, ws, hws, hprod⟩
  · rw [hg] at hsrc
    exact absurd hsrc List.not_mem_nil
  · have hlev : levelIn L (ofTerm (μ (sideVar u.1 u.2))) = ws.length := by
      rw [← hprod, levelIn_prod hL hws]
    obtain ⟨u', hu', he'⟩ := mem_sideVars_of_mem_vars hc hμ hu hsrc
    obtain ⟨h₁, h₂⟩ := sideVar_injective he'
    have hsrc' : e.src = u' := Prod.ext h₁.symm h₂.symm
    refine ⟨ws, hws, by rw [hfwd, hlev], by rw [hbwd, hlev], hsrc' ▸ hu', hdst ▸ hu, ?_⟩
    intro ρ hρ
    have hall : ∀ x ∈ (μ (sideVar u.1 u.2)).vars, x = sideVar e.src.1 e.src.2 :=
      fun x hx => hone x hx _ hsrc
    have h₃ := sideValuation_eq_subst hμ hρ (sideVar u.1 u.2)
    rw [sideValuation_sideVar, subst_ofTerm _ hall, sideValuation_sideVar, ← hprod] at h₃
    rw [hdst]
    exact h₃

/-- **The gain of a chosen free edge is the difference of levels**: when two sides solve the link
of a pair of partners whose unifier is monadic, a free edge chosen in a direction gains the level
of the value at its end minus that at its start. -/
theorem pick_gain (hL : Letters L) {b b' : Literal Symbol} (hc : b.Complementary b')
    {μ : Nat → Term Symbol} (hμ : pairUnifier b b' = some μ) (hM : MonadicPair L b b' μ)
    {e : SchemeEdge (Bool × Nat)} (he : e ∈ freeEdges L μ b b') {ρ : Bool → Nat → Term Symbol}
    (hρ : b.arg.subst (ρ false) = b'.arg.subst (ρ true)) {d : Option Bool}
    {E : (Bool × Nat) × (Bool × Nat) × Int} (hE : e.pick d = some E) :
    E.2.2 = (levelOf L (ρ E.2.1.1 E.2.1.2) : Int) - levelOf L (ρ E.1.1 E.1.2) := by
  obtain ⟨ws, hws, hfwd, hbwd, -, -, hval⟩ := freeEdge_values hL hc hμ hM he
  have hlev := levelOf_subst_prod hL hws (ρ e.src.1 e.src.2)
  rw [← hval ρ hρ] at hlev
  match d, hE with
  | some true, hE =>
    simp only [SchemeEdge.pick, hfwd, Option.map_some, Option.some.injEq] at hE
    subst hE
    simp only [hlev]
    omega
  | some false, hE =>
    simp only [SchemeEdge.pick, hbwd, Option.map_some, Option.some.injEq] at hE
    subst hE
    simp only [hlev]
    omega
  | none, hE => exact absurd hE (by simp [SchemeEdge.pick])

/-- **Both directions of a free edge are allowed.** -/
theorem freeEdge_allowed {b b' : Literal Symbol} {μ : Nat → Term Symbol}
    {e : SchemeEdge (Bool × Nat)} (he : e ∈ freeEdges L μ b b') :
    e.fwd ≠ none ∧ e.bwd ≠ none := by
  obtain ⟨u, -, hfe⟩ := mem_freeEdges.mp he
  obtain ⟨-, -, -, hfwd, hbwd⟩ := freeEdge_eq_some hfe
  exact ⟨by rw [hfwd]; simp, by rw [hbwd]; simp⟩

/-- **A fixed binding fixes the value**: when two sides solve the link of a pair, a variable of the
pair that the unifier binds to a ground term has that term as its value. -/
theorem value_of_ground {b b' : Literal Symbol} {μ : Nat → Term Symbol}
    (hμ : pairUnifier b b' = some μ) {u : Bool × Nat} (hg : (μ (sideVar u.1 u.2)).vars = [])
    {ρ : Bool → Nat → Term Symbol} (hρ : b.arg.subst (ρ false) = b'.arg.subst (ρ true)) :
    ρ u.1 u.2 = μ (sideVar u.1 u.2) := by
  have h := sideValuation_eq_subst hμ hρ (sideVar u.1 u.2)
  rw [sideValuation_sideVar] at h
  rw [h]
  calc (μ (sideVar u.1 u.2)).subst (sideValuation ρ) = (μ (sideVar u.1 u.2)).subst Term.var :=
        Term.subst_congr fun x hx => by simp [hg] at hx
    _ = μ (sideVar u.1 u.2) := Term.subst_id _

end Monadic

end Matchings
end Contraction
