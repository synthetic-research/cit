import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ParameterPermutations

/-!
# Grounding over a finite universe

Paper II (Algebra) at main 53df42cb, Proposition 6.12(1) (ALG-083), *Counts over a finite
universe*, in part, and Corollary 6.9(3) (ALG-080), *Grounding and counts*. A programme `X` is
*flat* when every principal unifier of the equations of a solvable interaction over `X` sends each
variable to a variable or a constant (`LabelledProgramme.Flat`), and a *finite universe* for `X`
is a finite nonempty set `U` of constants that contains the constants of its values
(`LabelledProgramme.IsFiniteUniverse`). Proposition 6.12(1) says that Theorem 6.7, Proposition 6.8
and Corollary 6.9(1) and (3) hold with `U`, `Gr_U`, `X^{gr,U}` and `Sol_U` in place of `Herb`,
`Gr`, `X^gr` and `Sol`, except two parts that hold only when `U` has at least two elements. For a
flat programme and a finite universe, this module proves, with `U`, the parts of Proposition 6.8
that mention `Herb`, items (1) and (2) and the clause of item (4) on `Sol(h)`, and Theorem 6.7(3);
and Corollary 6.9(3), over `Herb` and with `U`. Theorem 6.7(1) and (2) with `U` hold for every set
`U` of ground terms (`groundInteractions_isomorphism_of_subset`, `Grounding.lean`). Item (3) and
the clauses on `μ_h` of item (4) of Proposition 6.8 do not mention `Herb`: with `U` they are the
statements of `HiddenParameters.lean` and `ParameterPermutations.lean`.

**Reading.** As in Theorem 6.7 and Proposition 6.8 (`HiddenParameters.lean`), positions lie in an
infinite type, `res(Γ)` is read with Lean's principal unifier `θ` of `E(Γ)`
(`LabelledProgramme.unifier`), a ground solution is kept by its components `σ_v`, and residuals are
compared by their values at their positions. The constants of a value are the symbols `a` of the
subterms `.symbol a` of its argument (`Term.constants`). An interaction over `X` is a family with a
set of links (`LabelledProgramme.IsInteraction`), solvable when its equations have a solution.
Lean's equations take one equation from every link, the paper's `E(Γ)` only from the links between
dual values; so flatness quantifies over the interactions admissible on every symbol
(`LabelledProgramme.Admissible`), whose equations are the paper's, and this gives the paper's notion
(`LabelledProgramme.Flat`). `Sol_U(Γ)` is the set of the ground solutions with values in `U`; read
with values in `Herb`, they are the ground solutions in `Sol(Γ)` with values in `U`
(`inclusionSubsts`, `isGroundSolution_inclusionSubsts_iff`), and `Sol_U(h)` is `Sol(h)` on them
(`inclusionSubsts_groundSolutions_map`). Corollary 6.9(3) is proved for every requirement set `R`;
the paper's `Int_B` is `Int_{B,R}` for `R = Req(X)`, which `X^gr` keeps. It compares the degree
`n(Γ)` of each object of `Int_{B,R}`, and its residual read on its positions
(`PlacedLabelledList.onPositions`): its positions, with its value and its label at each.

**Equality kinds.** Corollary 6.9(3) is an equality of sets of pairs `(degree, residual)`. The
bijections of Proposition 6.8(1) and (2) are equivalences of types; `Sol_U(h)(θν) = θ'(ν ∘ μ_h⁻¹)`
is an equality of ground solutions, kept by their components.

**Proof route.** The paper's. A constant that a principal unifier `θ` of a list of equations `E`
gives to a variable occurs in `E` (`Term.mem_constants_of_principal`): otherwise replacing it by a
variable in every term `x[θ]` gives a unifier of `E` (`Term.replaceConstant_subst`) that does not
factor through `θ`, since a substitution keeps a constant; the paper's fresh variable can be any
variable. The constants of `E(Γ)` are constants of the values of `X`, so they lie in `U`; so, by
flatness, `θν` maps `Var_Γ` into `U` exactly when `ν` maps `Par(Γ)` into `U`
(`parametersSubst_mem_iff`). The bijection of Proposition 6.8(1) over `Herb` (`parametersEquiv`)
then restricts to the maps into `U`, and Proposition 6.8(2), Theorem 6.7(3) and the clause on
`Sol(h)` follow from their versions over `Herb`, with `U` not empty for "onto". Corollary 6.9(3)
is Theorem 6.7(1), the isomorphism `∫ Sol_U ≅ Int_{B,R}(X^{gr,U})`, which keeps degrees, with
Theorem 6.7(3) (`degree_residual_grounding_eq`).

* `Term.constants`, `Term.replaceConstant` and `Term.replaceConstant_subst`: the constants of a
  term, and their replacement; `Term.mem_constants_of_principal`: the fresh-variable argument.
* `LabelledProgramme.Flat` and `LabelledProgramme.IsFiniteUniverse`; `Admissible.mono` and
  `admissible_univ`: an accepted interaction is admissible on every symbol;
  `IsFiniteUniverse.symbol_mem_of_unifier`: a constant that `θ` gives to a variable lies in `U`;
  `LabelledProgramme.parametersSubst_mem_iff`: **flatness**.
* `LabelledProgramme.parametersEquivOfFlat`: **Proposition 6.8(1) with `U`**;
  `residualGroundSubstOfFlat`, `residualGroundSubstOfFlat_surjective` and
  `residualGroundSubstOfFlatFibreEquiv`: **Proposition 6.8(2) with `U`**;
  `groundSolutions_map_parametersEquivOfFlat`: **the clause of Proposition 6.8(4) on `Sol(h)` with
  `U`**; `groundInteractions_residuals_of_flat`: **Theorem 6.7(3) with `U`**.
* `LabelledProgramme.degree_residual_grounding`: **Corollary 6.9(3)**, when there is a symbol;
  `degree_residual_grounding_of_flat`: **Corollary 6.9(3) with `U`**.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`Item.rename_of_vars_eq_nil` and `Item.subst_of_vars_eq_nil` (`GroundConfigurations.lean`);
`groundTerms`, `substOn_of_mem`, `PlacedLabelledList.valueVars`, `groundInstance`, and
`LabelledProgramme.grounding`, `groundSubsts`, `solutionSubst`, `groundValue`, `groundValue_vars`,
`value_subst_solutionSubst`, `IsGroundSolution`, `groundSolutions`, `groundFamily`,
`groundInteractions`, `groundInteractionsInverse` and `groundInteractions_isomorphism_of_subset`
(`Grounding.lean`); `LabelledProgramme.occurrenceVars`, `mem_occurrenceVars`,
`pair_mem_occurrenceVars`, `parameters`, `mem_parameters`, `hiddenParameters`,
`mem_hiddenParameters`, `valueVars_residual_subset`, `parametersSubst`, `solutionOfParameters`,
`parametersEquiv`, `exists_solutionSubst_eq_subst`, `residualGroundSubst`,
`residualGroundSubst_item`, `residualGroundSubst_surjective` and
`groundResidual_item_eq_groundInstance` (`HiddenParameters.lean`); `LabelledProgramme` with
`toGroupoidOver` and `toProgramme` (`LabelledProgrammes.lean`); `Item.arg` and `Item.arg_subst`
(`Matching.lean`); `LabelledProgramme.parameterBijection`, `pairs_eq_image` and
`groundSolutions_map_parametersEquiv` (`ParameterPermutations.lean`); `PlacedList.positions` and
`PlacedList.item` (`PlacedConfiguration.lean`); `PlacedList.mem_equations` and
`PlacedList.principal_unifier` (`PlacedContraction.lean`); `Label`, and `PlacedLabelledList` with
`values` and `label` (`PlacedLabelledConfiguration.lean`); `LabelledProgramme.InteractionGroupoid`,
`interactions` and `solvable_of_mem` (`ProgrammeExecutions.lean`); and
`IndexedFamily.instanceCode`, `LabelledProgramme.list`, `value`, `equations`, `Solvable`,
`IsInteraction`, `Admissible`, `unifier`, `place`, `residual`, `residual_item` and
`mem_residual_positions` (`ProgrammeInteractions.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `pairSupport` (`ContractionSystem.lean`);
`GroupoidOver.FamPos` (`PlacedFamilies.lean`); and the field `Programme.toGroupoidOver`
(`WeightedStaging.lean`). From `TranscendentalSyntaxMathlib/Algebra/`:
`IndexedFamily.MarkedPairs.pairs` (`FamilyComponents.lean`); `GroupoidOver.degree`
(`GroupoidsOver.lean`); and `IndexedFamily` with `member` (`IndexedFamilies.lean`).
The core declarations used are `FiniteUnification.Equation`, `FiniteUnification.Principal`,
`FiniteUnification.Solves`, `Item`, `Item.rename`, `Item.subst`, `Item.subst_comp`,
`Item.subst_congr`, `Term`, `Term.pair`, `Term.subst`, `Term.subst_pair`, `Term.subst_symbol`,
`Term.subst_var`, `Term.symbol`, `Term.var` and `Term.vars`. The lists give the declarations that
the code writes; the module's terms also contain others, which are not listed: instances, fields
and constructors that Lean fills in, the core's `Term.brecOn.eq` and `Term.ctorIdx`, which Lean's
structural recursion and case analysis on terms use, and declarations in the statements of those
listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open TranscendentalSyntax CategoryTheory FiniteUnification

universe u v u' v'

/-! ## Constants of terms -/

section Constants

variable {Symbol : Type u}

/-- The constants of a term: the symbols `a` of its subterms `.symbol a`. The core's
`TranscendentalSyntax.GroundBasis.symbols` (`Ground/Basis.lean`) is the same function; the imports
of this folder do not reach the core's `Ground` folder. -/
def Term.constants : Term Symbol → List Symbol
  | .var _ => []
  | .symbol a => [a]
  | .pair t t' => Term.constants t ++ Term.constants t'

/-- Renaming the variables of a term keeps its constants. -/
theorem Term.constants_subst_var (f : ℕ → ℕ) :
    ∀ t : Term Symbol, Term.constants (t.subst fun x => .var (f x)) = Term.constants t
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair t t' => by
    rw [Term.subst_pair, Term.constants, Term.constants, Term.constants_subst_var f t,
      Term.constants_subst_var f t']

/-- The term with the constant `a` replaced by the term `r`. The package's
`Contraction.GradedFlows.replaceSymbol` (`Width/WordStates.lean`) is the same function; the
imports of this folder do not reach the folder `Width`. -/
def Term.replaceConstant [DecidableEq Symbol] (a : Symbol) (r : Term Symbol) :
    Term Symbol → Term Symbol
  | .var x => .var x
  | .symbol b => if b = a then r else .symbol b
  | .pair t t' => .pair (Term.replaceConstant a r t) (Term.replaceConstant a r t')

/-- Replacing a constant that a term avoids commutes with substituting into the term: the
statement of `Contraction.GradedFlows.replaceSymbol_subst`. -/
theorem Term.replaceConstant_subst [DecidableEq Symbol] (a : Symbol) (r : Term Symbol)
    (ρ : ℕ → Term Symbol) :
    ∀ t : Term Symbol, a ∉ Term.constants t →
      Term.replaceConstant a r (t.subst ρ) = t.subst fun x => Term.replaceConstant a r (ρ x)
  | .var _, _ => rfl
  | .symbol b, h => by
    have hb : b ≠ a := fun e => h (by rw [e, Term.constants]; exact List.mem_singleton_self a)
    simp only [Term.subst_symbol, Term.replaceConstant, hb, ↓reduceIte]
  | .pair t t', h => by
    rw [Term.constants, List.mem_append, not_or] at h
    rw [Term.subst_pair, Term.subst_pair, Term.replaceConstant,
      Term.replaceConstant_subst a r ρ t h.1, Term.replaceConstant_subst a r ρ t' h.2]

/-- **The fresh-variable argument** (Paper II, the proof of Proposition 6.12(1)): a constant that a
principal unifier `θ` of a list of equations gives to a variable occurs in the equations.
Otherwise `θ` with that constant replaced by a variable in every term `x[θ]` still unifies the
equations, and it does not factor through `θ`, since a substitution keeps a constant; so `θ`
would not be principal. Any variable will do: the argument needs no fresh one. -/
theorem Term.mem_constants_of_principal {E : List (Equation Symbol)} {θ : ℕ → Term Symbol}
    (hθ : Principal E θ) {y : ℕ} {a : Symbol} (hy : θ y = .symbol a) :
    ∃ e ∈ E, a ∈ Term.constants e.1 ∨ a ∈ Term.constants e.2 := by
  classical
  by_contra h
  have h' : ∀ e ∈ E, a ∉ Term.constants e.1 ∧ a ∉ Term.constants e.2 := fun e he =>
    not_or.1 fun h'' => h ⟨e, he, h''⟩
  have hs : Solves E fun x => Term.replaceConstant a (.var 0) (θ x) := fun e he => by
    rw [← Term.replaceConstant_subst a _ θ _ (h' e he).1,
      ← Term.replaceConstant_subst a _ θ _ (h' e he).2, hθ.1 e he]
  obtain ⟨σ, hσ⟩ := hθ.2 _ hs
  have hy' : Term.replaceConstant a (.var 0) (θ y) = (θ y).subst σ := hσ y
  simp only [hy, Term.subst_symbol, Term.replaceConstant, ↓reduceIte] at hy'
  cases hy'

end Constants

/-! ## Labelled lists read on their positions -/

namespace PlacedLabelledList

variable {Symbol : Type u} {Pos : Type v}

/-- A labelled list read on its positions: its positions, with its value and its label at each of
them. The items of a list on positions outside its positions play no part (`PlacedList`), and two
labelled lists that agree at their positions have the same reading (`onPositions_eq`). -/
def onPositions (L : PlacedLabelledList Symbol Pos) :
    (S : Finset Pos) × (S → Item Symbol × Item Symbol) :=
  ⟨L.values.positions, fun p => (L.values.item p, L.label p)⟩

/-- Two labelled lists with the same positions and the same values and labels there have the
same reading on their positions. -/
theorem onPositions_eq {L L' : PlacedLabelledList Symbol Pos}
    (hp : L.values.positions = L'.values.positions)
    (hi : ∀ p ∈ L.values.positions, L.values.item p = L'.values.item p)
    (hl : ∀ p ∈ L.values.positions, L.label p = L'.label p) :
    L.onPositions = L'.onPositions := by
  have key : ∀ (S S' : Finset Pos) (h : S = S') (f : S → Item Symbol × Item Symbol)
      (g : S' → Item Symbol × Item Symbol), (∀ p : S, f p = g ⟨p, h ▸ p.2⟩) →
      (⟨S, f⟩ : (S : Finset Pos) × (S → Item Symbol × Item Symbol)) = ⟨S', g⟩ := by
    rintro S _ rfl f g hfg
    exact congrArg (Sigma.mk S) (funext hfg)
  exact key _ _ hp _ _ fun p => Prod.ext (hi p p.2) (hl p p.2)

end PlacedLabelledList

/-! ## Flat programmes and finite universes (Section 6.2, before Proposition 6.12) -/

namespace LabelledProgramme

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {I : Type u'} [Groupoid.{v'} I] (X : LabelledProgramme k Symbol Pos I)

/-- **A flat programme** (Paper II, Section 6.2, before Proposition 6.12): every principal unifier
of the equations of a solvable interaction over `X` sends each variable to a variable or a
constant.

The paper takes the equations `E(Γ)` only from the links between dual values `f^s(t)` and
`f^{s̄}(u)`, while Lean's `equations` take one from every link. So `Flat` quantifies over the
interactions admissible on every symbol, whose links join complementary labels; this is the paper's
notion. Among solvable interactions, these are exactly the ones whose links all join dual values;
and for a solvable interaction in the paper's sense, `E(Γ)` is Lean's list of equations of the
interaction with the same instances and only its links between dual values, which is then admissible
on every symbol. Proof sketch: a value is an instance of its label, so complementary labels give
dual values; on a solvable link between dual values the two arguments unify, so the two labels, of
one symbol and opposite signs, have a common instance and are complementary. Dual values can have
labels that are not complementary, as `f^+(a)` and `f^-(b)` for distinct constants `a` and `b`, each
labelled by itself; but `a ≐ b` has no unifier, so no solvable interaction links them. -/
def Flat : Prop :=
  ∀ (F : IndexedFamily.{u', 0} I) (N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))),
    X.IsInteraction F N → X.Admissible Set.univ F N → X.Solvable F N → ∀ θ : ℕ → Term Symbol,
      Principal (X.equations F N) θ → ∀ y, (∃ x, θ y = .var x) ∨ ∃ a, θ y = .symbol a

/-- **A finite universe** for `X` (Paper II, Section 6.2, before Proposition 6.12): a finite
nonempty set of constants that contains the constants of the values of `X`. -/
structure IsFiniteUniverse (U : Set (Term Symbol)) : Prop where
  finite : U.Finite
  nonempty : U.Nonempty
  constant : ∀ t ∈ U, ∃ a, t = .symbol a
  symbol_mem : ∀ (x : I), ∀ r ∈ (X.list x).values.positions,
    ∀ a ∈ Term.constants (Item.arg ((X.list x).values.item r)), (.symbol a : Term Symbol) ∈ U

variable {X} {U : Set (Term Symbol)}

/-- The constants of a finite universe are ground terms. -/
theorem IsFiniteUniverse.subset_groundTerms (hU : X.IsFiniteUniverse U) :
    U ⊆ groundTerms Symbol := fun t ht => by
  obtain ⟨a, rfl⟩ := hU.constant t ht
  rfl

variable {F : IndexedFamily.{u', 0} I} {N : Finset (Sym2 (X.toProgramme.toGroupoidOver.FamPos F))}

/-- Admissibility on a set of symbols gives admissibility on every larger set. -/
theorem Admissible.mono {B B' : Set Symbol} (hB : B ⊆ B') (h : X.Admissible B F N) :
    X.Admissible B' F N := fun P hP o ho o' ho' hoo' =>
  ⟨(h P hP o ho o' ho' hoo').1, let ⟨f, hf, e⟩ := (h P hP o ho o' ho' hoo').2; ⟨f, hB hf, e⟩⟩

/-- A constant of the equations `E(Γ)` lies in a finite universe: the equations join the arguments
of values `e_o`, renamed copies of values of `X`, and renaming keeps constants. -/
theorem IsFiniteUniverse.symbol_mem_of_mem_equations (hU : X.IsFiniteUniverse U)
    {e : Equation Symbol} (he : e ∈ X.equations F N) {a : Symbol}
    (ha : a ∈ Term.constants e.1 ∨ a ∈ Term.constants e.2) : (.symbol a : Term Symbol) ∈ U := by
  obtain ⟨P, -, rfl⟩ := PlacedList.mem_equations.1 he
  have hv : ∀ o, a ∈ Term.constants (Item.arg (X.value F o)) → (.symbol a : Term Symbol) ∈ U :=
    fun o h => by
      rw [value, Item.rename, Item.arg_subst, Term.constants_subst_var] at h
      exact hU.symbol_mem _ _ o.2.2 a h
  rcases ha with ha | ha
  · exact hv _ ha
  · exact hv _ ha

/-- **A constant that `θ_Γ` gives to a variable lies in a finite universe**: by the fresh-variable
argument, with `θ_Γ` principal (`PlacedList.principal_unifier`), it occurs in `E(Γ)`, so it is a
constant of the values of `X`. -/
theorem IsFiniteUniverse.symbol_mem_of_unifier (hU : X.IsFiniteUniverse U) (hN : X.Solvable F N)
    {y : ℕ} {a : Symbol} (hy : X.unifier F N y = .symbol a) : (.symbol a : Term Symbol) ∈ U := by
  obtain ⟨e, he, ha⟩ := Term.mem_constants_of_principal (PlacedList.principal_unifier hN) hy
  exact hU.symbol_mem_of_mem_equations he ha

/-- **Flatness** (Paper II, the proof of Proposition 6.12(1)): for a flat programme, a finite
universe `U` and a solvable interaction `Γ` admissible on every symbol, as every accepted one is
(`admissible_univ`), the ground solution `θν` maps `Var_Γ` into `U` exactly when `ν` maps `Par(Γ)`
into `U`. Here `θ` is the principal unifier `θ_Γ` of `E(Γ)` with which Lean
reads `res(Γ)` (`LabelledProgramme.unifier`, principal by `PlacedList.principal_unifier`): flatness
makes each `y[θ]` a variable, which is a parameter, or a constant, which lies in `U` by the
fresh-variable argument. -/
theorem parametersSubst_mem_iff (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (hI : X.IsInteraction F N) (hA : X.Admissible Set.univ F N) (hN : X.Solvable F N)
    (ν : X.parameters F N → groundTerms Symbol) :
    (∀ y ∈ X.occurrenceVars F, X.parametersSubst ν y ∈ U) ↔ ∀ w, (ν w : Term Symbol) ∈ U := by
  constructor
  · intro h w
    obtain ⟨y, hy, hw⟩ := X.mem_parameters.1 w.2
    rcases hX F N hI hA hN (X.unifier F N) (PlacedList.principal_unifier hN) y with
      ⟨x, hx⟩ | ⟨a, ha⟩
    · rw [hx, Term.vars, List.mem_singleton] at hw
      have hy' := h y hy
      rw [parametersSubst, hx, Term.subst_var, ← hw, substOn_of_mem _ ν w.2] at hy'
      exact hy'
    · rw [ha, Term.vars] at hw
      exact absurd hw (List.not_mem_nil)
  · intro h y hy
    rcases hX F N hI hA hN (X.unifier F N) (PlacedList.principal_unifier hN) y with
      ⟨x, hx⟩ | ⟨a, ha⟩
    · have hx' : x ∈ X.parameters F N :=
        X.mem_parameters.2 ⟨y, hy, by rw [hx, Term.vars]; exact List.mem_singleton_self x⟩
      rw [parametersSubst, hx, Term.subst_var, substOn_of_mem _ ν hx']
      exact h _
    · rw [parametersSubst, ha, Term.subst_symbol]
      exact hU.symbol_mem_of_unifier hN ha

/-! ## Ground solutions with values in a set of ground terms -/

section Inclusion

variable (X) (U)

/-- A family of ground substitutions with values in a set `U` of ground terms, read with values
in `Herb`. -/
def inclusionSubsts (hU : U ⊆ groundTerms Symbol) (s : ∀ v, (X.groundSubsts U).obj (F.member v)) :
    ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) :=
  fun v y => ⟨s v y, hU (s v y).2⟩

/-- Read with values in `Herb`, families of ground substitutions with values in `U` are kept. -/
theorem inclusionSubsts_injective (hU : U ⊆ groundTerms Symbol) :
    Function.Injective (X.inclusionSubsts (F := F) U hU) := fun _ _ h =>
  funext fun v => funext fun y => by
    have e := congrArg Subtype.val (congrFun (congrFun h v) y)
    exact Subtype.ext e

/-- Read with values in `Herb`, a family of ground substitutions has the same substitution. -/
theorem solutionSubst_inclusionSubsts (hU : U ⊆ groundTerms Symbol)
    (s : ∀ v, (X.groundSubsts U).obj (F.member v)) :
    X.solutionSubst (groundTerms Symbol) F (X.inclusionSubsts U hU s) = X.solutionSubst U F s :=
  rfl

/-- Read with values in `Herb`, a ground solution with values in `U` is a ground solution:
`Sol_U(Γ)` is the set of the ground solutions with values in `U`. -/
theorem isGroundSolution_inclusionSubsts_iff (hU : U ⊆ groundTerms Symbol)
    (s : ∀ v, (X.groundSubsts U).obj (F.member v)) :
    X.IsGroundSolution (groundTerms Symbol) F N (X.inclusionSubsts U hU s) ↔
      X.IsGroundSolution U F N s :=
  Iff.rfl

end Inclusion

/-! ## Proposition 6.8(1) and (2) over a finite universe (Proposition 6.12(1)) -/

section FiniteUniverse

variable (hX : X.Flat) (hU : X.IsFiniteUniverse U) (hI : X.IsInteraction F N)
  (hA : X.Admissible Set.univ F N) (hN : X.Solvable F N)

include hX hU hI hA in
/-- The ground solution `θν` of a map `ν : Par(Γ) → Herb` has its values in `U` exactly when `ν`
has (flatness, `parametersSubst_mem_iff`). -/
theorem parametersEquiv_mem_iff (ν : X.parameters F N → groundTerms Symbol) :
    (∀ v y, ((X.parametersEquiv hN ν).1 v y : Term Symbol) ∈ U) ↔
      ∀ w, (ν w : Term Symbol) ∈ U := by
  rw [← parametersSubst_mem_iff hX hU hI hA hN ν]
  constructor
  · intro h y hy
    obtain ⟨v, y', hy', rfl⟩ := X.mem_occurrenceVars.1 hy
    exact h v ⟨y', hy'⟩
  · intro h v y
    exact h _ (X.pair_mem_occurrenceVars v y.2)

include hX hU hI hA in
/-- **Proposition 6.8(1) over a finite universe** (Proposition 6.12(1)): for a flat programme, a
finite universe `U` and a solvable interaction `Γ` admissible on every symbol, `ν ↦ θν` is a
bijection from the maps
`Par(Γ) → U` onto the ground solutions `Sol_U(Γ)` with values in `U`. It is the bijection of
`Herb` (`parametersEquiv`) on the maps with values in `U` (`parametersEquiv_mem_iff`). -/
noncomputable def parametersEquivOfFlat :
    (X.parameters F N → U) ≃
      {s : ∀ v, (X.groundSubsts U).obj (F.member v) // X.IsGroundSolution U F N s} :=
  let e₁ : (X.parameters F N → U) ≃
      {ν : X.parameters F N → groundTerms Symbol // ∀ w, (ν w : Term Symbol) ∈ U} :=
    { toFun := fun ν => ⟨fun w => ⟨ν w, hU.subset_groundTerms (ν w).2⟩, fun w => (ν w).2⟩
      invFun := fun ν w => ⟨ν.1 w, ν.2 w⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : {ν : X.parameters F N → groundTerms Symbol // ∀ w, (ν w : Term Symbol) ∈ U} ≃
      {s : {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
          X.IsGroundSolution (groundTerms Symbol) F N s} //
        ∀ v y, (s.1 v y : Term Symbol) ∈ U} :=
    (X.parametersEquiv hN).subtypeEquiv fun ν => (parametersEquiv_mem_iff hX hU hI hA hN ν).symm
  let e₃ : {s : {s : ∀ v, (X.groundSubsts (groundTerms Symbol)).obj (F.member v) //
          X.IsGroundSolution (groundTerms Symbol) F N s} //
        ∀ v y, (s.1 v y : Term Symbol) ∈ U} ≃
      {s : ∀ v, (X.groundSubsts U).obj (F.member v) // X.IsGroundSolution U F N s} :=
    { toFun := fun s => ⟨fun v y => ⟨s.1.1 v y, s.2 v y⟩, s.1.2⟩
      invFun := fun s =>
        ⟨⟨X.inclusionSubsts U hU.subset_groundTerms s.1, s.2⟩, fun v y => (s.1 v y).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e₁.trans (e₂.trans e₃)

/-- `θν`, for a map `ν : Par(Γ) → U`, read with values in `Herb`, is the ground solution of `ν`
read with values in `Herb`. -/
theorem inclusionSubsts_parametersEquivOfFlat (ν : X.parameters F N → U) :
    X.inclusionSubsts U hU.subset_groundTerms (parametersEquivOfFlat hX hU hI hA hN ν).1 =
      X.solutionOfParameters fun w => ⟨ν w, hU.subset_groundTerms (ν w).2⟩ :=
  rfl

/-- The map `ν : Par(Γ) → U` of a ground solution `σ = θν ∈ Sol_U(Γ)` is the map of `σ` read with
values in `Herb`. -/
theorem parametersEquivOfFlat_symm_coe
    (s : {s : ∀ v, (X.groundSubsts U).obj (F.member v) // X.IsGroundSolution U F N s})
    (w : X.parameters F N) :
    ((parametersEquivOfFlat hX hU hI hA hN).symm s w : Term Symbol) =
      (X.parametersEquiv hN).symm ⟨X.inclusionSubsts U hU.subset_groundTerms s.1, s.2⟩ w :=
  rfl

variable [Infinite Pos]

include hX hU hI hA hN in
/-- **The ground substitution `ε_Γ(σ)` of `res(Γ)`, over a finite universe** (Proposition 6.8(2)
with `U`): the restriction to `Par_res(Γ)` of the map `ν : Par(Γ) → U` with `σ = θν`. -/
noncomputable def residualGroundSubstOfFlat
    (s : {s : ∀ v, (X.groundSubsts U).obj (F.member v) // X.IsGroundSolution U F N s}) :
    (X.residual F N).valueVars → U :=
  fun w => (parametersEquivOfFlat hX hU hI hA hN).symm s ⟨w, X.valueVars_residual_subset w.2⟩

/-- Read with values in `Herb`, `ε_Γ(σ)` over a finite universe is `ε_Γ(σ)` over `Herb`. -/
theorem residualGroundSubstOfFlat_coe
    (s : {s : ∀ v, (X.groundSubsts U).obj (F.member v) // X.IsGroundSolution U F N s})
    (w : (X.residual F N).valueVars) :
    (residualGroundSubstOfFlat hX hU hI hA hN s w : Term Symbol) =
      X.residualGroundSubst hN ⟨X.inclusionSubsts U hU.subset_groundTerms s.1, s.2⟩ w :=
  rfl

/-- `ε_Γ(θν) = ν|Par_res(Γ)` over a finite universe. -/
theorem residualGroundSubstOfFlat_parametersEquivOfFlat (ν : X.parameters F N → U)
    (w : (X.residual F N).valueVars) :
    residualGroundSubstOfFlat hX hU hI hA hN (parametersEquivOfFlat hX hU hI hA hN ν) w =
      ν ⟨w, X.valueVars_residual_subset w.2⟩ := by
  rw [residualGroundSubstOfFlat, Equiv.symm_apply_apply]

/-- **Proposition 6.8(2) over a finite universe, its second clause**: `ε_Γ` is onto
`Gr_U(res(Γ))`, since `U` is not empty. -/
theorem residualGroundSubstOfFlat_surjective :
    Function.Surjective (residualGroundSubstOfFlat hX hU hI hA hN) := by
  intro ν'
  classical
  obtain ⟨u, hu⟩ := hU.nonempty
  refine ⟨parametersEquivOfFlat hX hU hI hA hN fun w =>
    if h : (w : ℕ) ∈ (X.residual F N).valueVars then ν' ⟨w, h⟩ else ⟨u, hu⟩, ?_⟩
  funext w
  rw [residualGroundSubstOfFlat_parametersEquivOfFlat]
  exact dite_eq_left w.2

/-- The maps `Par(Γ) → U` that extend a ground substitution `ν'` of `res(Γ)` are the maps on the
hidden parameters: the construction of `extensionsEquiv` (`HiddenParameters.lean`), which has
`Herb` in place of `U`. -/
noncomputable def extensionsEquivOfFlat (ν' : (X.residual F N).valueVars → U) :
    {ν : X.parameters F N → U //
      ∀ w : (X.residual F N).valueVars, ν ⟨w, X.valueVars_residual_subset w.2⟩ = ν' w} ≃
      (X.hiddenParameters F N → U) := by
  classical
  exact
  { toFun := fun ν w => ν.1 ⟨w, (X.mem_hiddenParameters.1 w.2).1⟩
    invFun := fun μ => ⟨fun w => if h : (w : ℕ) ∈ (X.residual F N).valueVars then ν' ⟨w, h⟩
        else μ ⟨w, X.mem_hiddenParameters.2 ⟨w.2, h⟩⟩, fun w => dite_eq_left w.2⟩
    left_inv := fun ν => by
      refine Subtype.ext (funext fun w => ?_)
      by_cases h : (w : ℕ) ∈ (X.residual F N).valueVars
      · exact (dite_eq_left h).trans (ν.2 ⟨w, h⟩).symm
      · exact dite_eq_right h
    right_inv := fun μ => funext fun w =>
      dite_eq_right (X.mem_hiddenParameters.1 w.2).2 }

/-- **Proposition 6.8(2) over a finite universe, its fibres**: the ground solutions `σ ∈ Sol_U(Γ)`
with `ε_Γ(σ) = ν'` are in bijection with the maps from the hidden parameters to `U`, so with
`U^{hid(Γ)}`. -/
noncomputable def residualGroundSubstOfFlatFibreEquiv (ν' : (X.residual F N).valueVars → U) :
    {s // residualGroundSubstOfFlat hX hU hI hA hN s = ν'} ≃
      (Fin (X.hiddenParameters F N).card → U) :=
  ((parametersEquivOfFlat hX hU hI hA hN).symm.subtypeEquiv fun _ => funext_iff).trans
    ((extensionsEquivOfFlat ν').trans
      (Equiv.arrowCongr (X.hiddenParameters F N).equivFin (Equiv.refl _)))

/-- **`res(Γ)[ε_Γ(σ)]` has the ground values of `σ`**, over a finite universe, at the positions of
the unlinked occurrences. -/
theorem residualGroundSubstOfFlat_item
    (s : {s : ∀ v, (X.groundSubsts U).obj (F.member v) // X.IsGroundSolution U F N s})
    {o : X.toProgramme.toGroupoidOver.FamPos F} (ho : o ∉ pairSupport N) :
    ((X.residual F N).groundInstance U
        (residualGroundSubstOfFlat hX hU hI hA hN s)).values.item (X.place F o) =
      X.groundValue U F s.1 o :=
  X.residualGroundSubst_item hN ⟨X.inclusionSubsts U hU.subset_groundTerms s.1, s.2⟩ ho

end FiniteUniverse

/-! ## Theorem 6.7(3) over a set of ground terms and over a finite universe -/

section Residuals

variable [Infinite Pos]

/-- The residual of `Γ^σ`, for `σ` with values in a set `U` of ground terms, has at the position of
each occurrence `o` the ground value of `σ` at `o`. `groundResidual_item` (`HiddenParameters.lean`)
is the case `U = Herb`, with the same proof. -/
theorem groundResidual_item_of_subset (hU : U ⊆ groundTerms Symbol)
    (s : ∀ v, (X.groundSubsts U).obj (F.member v)) (o : X.toProgramme.toGroupoidOver.FamPos F) :
    ((X.grounding U).residual (X.groundFamily U F s) N).values.item (X.place F o) =
      X.groundValue U F s o := by
  refine (residual_item (X := X.grounding U) (F := X.groundFamily U F s) (N := N) o).trans ?_
  show ((X.groundValue U F s o).rename (Nat.pair (F.instanceCode o.1))).subst _ = _
  rw [Item.rename_of_vars_eq_nil (X.groundValue_vars U hU F s o),
    Item.subst_of_vars_eq_nil (X.groundValue_vars U hU F s o)]

/-- **Theorem 6.7(3) over a finite universe** (Proposition 6.12(1)), for a flat programme, a finite
universe `U` and a solvable interaction `Γ` admissible on every symbol, read with Lean's principal
unifier `θ` of `E(Γ)`. Every ground solution `σ ∈ Sol_U(Γ)` is `θκ` for a substitution `κ`, on all
variables; `res(Γ^σ)` has the positions and the labels of `res(Γ)`, and at each position the value
of `res(Γ)` there under `κ`, which is that of `res(Γ)[ε_Γ(σ)]`; and every ground instance
`res(Γ)[ν']` with values in `U` is `res(Γ^σ)` for some `σ ∈ Sol_U(Γ)`. As over `Herb`
(`groundInteractions_residuals`), the equalities of residuals compare the values at the
positions. -/
theorem groundInteractions_residuals_of_flat (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (hI : X.IsInteraction F N) (hA : X.Admissible Set.univ F N) (hN : X.Solvable F N) :
    (∀ s : {s : ∀ v, (X.groundSubsts U).obj (F.member v) // X.IsGroundSolution U F N s},
      ∃ κ : ℕ → Term Symbol,
        (∀ x, X.solutionSubst U F s.1 x = (X.unifier F N x).subst κ) ∧
        ((X.grounding U).residual (X.groundFamily U F s.1) N).values.positions =
          (X.residual F N).values.positions ∧
        ((X.grounding U).residual (X.groundFamily U F s.1) N).label = (X.residual F N).label ∧
        ∀ q ∈ (X.residual F N).values.positions,
          ((X.grounding U).residual (X.groundFamily U F s.1) N).values.item q =
            ((X.residual F N).values.item q).subst κ) ∧
    (∀ s : {s : ∀ v, (X.groundSubsts U).obj (F.member v) // X.IsGroundSolution U F N s},
      ∀ q ∈ (X.residual F N).values.positions,
        ((X.grounding U).residual (X.groundFamily U F s.1) N).values.item q =
          ((X.residual F N).groundInstance U
            (residualGroundSubstOfFlat hX hU hI hA hN s)).values.item q) ∧
    ∀ ν' : (X.residual F N).valueVars → U,
      ∃ s : {s : ∀ v, (X.groundSubsts U).obj (F.member v) // X.IsGroundSolution U F N s},
        ∀ q ∈ (X.residual F N).values.positions,
          ((X.grounding U).residual (X.groundFamily U F s.1) N).values.item q =
            ((X.residual F N).groundInstance U ν').values.item q := by
  have h2 : ∀ s : {s : ∀ v, (X.groundSubsts U).obj (F.member v) // X.IsGroundSolution U F N s},
      ∀ q ∈ (X.residual F N).values.positions,
        ((X.grounding U).residual (X.groundFamily U F s.1) N).values.item q =
          ((X.residual F N).groundInstance U
            (residualGroundSubstOfFlat hX hU hI hA hN s)).values.item q := fun s q hq => by
    obtain ⟨o, ho, rfl⟩ := mem_residual_positions.1 hq
    rw [groundResidual_item_of_subset hU.subset_groundTerms,
      residualGroundSubstOfFlat_item hX hU hI hA hN s ho]
  refine ⟨fun s => ?_, h2, fun ν' => ?_⟩
  · obtain ⟨κ, hκ⟩ := X.exists_solutionSubst_eq_subst hN
      ((isGroundSolution_inclusionSubsts_iff X U hU.subset_groundTerms s.1).2 s.2)
    refine ⟨κ, hκ, rfl, rfl, fun q hq => ?_⟩
    obtain ⟨o, -, rfl⟩ := mem_residual_positions.1 hq
    rw [groundResidual_item_of_subset hU.subset_groundTerms, residual_item, Item.subst_comp,
      ← X.value_subst_solutionSubst U F s.1 o]
    exact Item.subst_congr fun x _ => hκ x
  · obtain ⟨s, rfl⟩ := residualGroundSubstOfFlat_surjective hX hU hI hA hN ν'
    exact ⟨s, h2 s⟩

end Residuals

/-! ## Proposition 6.8(4) over a finite universe: `Sol_U(h)` -/

section Permutations

variable [Infinite Pos] {B : Set Symbol} {R : Set (Label Symbol)}
  {Γ Γ' : X.InteractionGroupoid B R}

/-- An accepted interaction is admissible on every symbol. -/
theorem admissible_univ (Γ : X.InteractionGroupoid B R) :
    X.Admissible Set.univ Γ.obj Γ.val.1.pairs :=
  Γ.val.2.2.1.mono (Set.subset_univ B)

/-- **The inclusion `Sol_U(Γ) → Sol(Γ)` is natural**: `Sol_U(h)` is `Sol(h)` on the ground
solutions with values in `U`. -/
theorem inclusionSubsts_groundSolutions_map (hU : U ⊆ groundTerms Symbol) (h : Γ ⟶ Γ')
    (s : (X.groundSolutions U B R).obj Γ) :
    X.inclusionSubsts U hU ((X.groundSolutions U B R).map h s).1 =
      ((X.groundSolutions (groundTerms Symbol) B R).map h ⟨X.inclusionSubsts U hU s.1, s.2⟩).1 :=
  rfl

/-- **`Sol_U(h)(θν) = θ'(ν ∘ μ_h⁻¹)`** (Proposition 6.8(4) over a finite universe, Proposition
6.12(1)) for a flat programme, a finite universe `U` and an isomorphism `h : Γ → Γ'` of
`Int_{B,R}(X)`, an equality of ground solutions with values in `U`, kept by their components: by
the naturality of the inclusion, it is the clause over `Herb`
(`groundSolutions_map_parametersEquiv`). -/
theorem groundSolutions_map_parametersEquivOfFlat (hX : X.Flat) (hU : X.IsFiniteUniverse U)
    (h : Γ ⟶ Γ') (ν : X.parameters Γ.obj Γ.val.1.pairs → U) :
    (X.groundSolutions U B R).map h
        (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ) ν) =
      parametersEquivOfFlat hX hU Γ'.val.2.1 (admissible_univ Γ') (X.solvable_of_mem Γ')
        (ν ∘ (X.parameterBijection (X.pairs_eq_image h) (X.solvable_of_mem Γ)).symm) := by
  refine Subtype.ext (X.inclusionSubsts_injective U hU.subset_groundTerms ?_)
  refine (inclusionSubsts_groundSolutions_map hU.subset_groundTerms h _).trans ?_
  have e : (⟨X.inclusionSubsts U hU.subset_groundTerms
        (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ) ν).1,
        (parametersEquivOfFlat hX hU Γ.val.2.1 (admissible_univ Γ) (X.solvable_of_mem Γ) ν).2⟩ :
        (X.groundSolutions (groundTerms Symbol) B R).obj Γ) =
      X.parametersEquiv (X.solvable_of_mem Γ)
        fun w => ⟨ν w, hU.subset_groundTerms (ν w).2⟩ :=
    rfl
  refine (congrArg (fun s => ((X.groundSolutions (groundTerms Symbol) B R).map h s).1) e).trans ?_
  exact congrArg Subtype.val (X.groundSolutions_map_parametersEquiv h _)

end Permutations

/-! ## Corollary 6.9(3): degrees and residuals -/

section Corollary

variable [Infinite Pos] (B : Set Symbol) (R : Set (Label Symbol))

/-- The pairs of the degree and the residual, read on its positions, of the accepted interactions
over `X^{gr,U}`, for a set `U` of ground terms, are the pairs `(n(Γ), res(Γ)[ν])` for the accepted
interactions `Γ` over `X` and the ground substitutions `ν ∈ Gr_U(res(Γ))`, given, for each `Γ`, a
map `ε_Γ` onto `Gr_U(res(Γ))` with `res(Γ^σ) = res(Γ)[ε_Γ(σ)]` at the positions of `res(Γ)`. -/
theorem degree_residual_grounding_eq (hU : U ⊆ groundTerms Symbol)
    (ε : ∀ Γ : X.InteractionGroupoid B R, (X.groundSolutions U B R).obj Γ →
      (X.residual Γ.obj Γ.val.1.pairs).valueVars → U)
    (hε : ∀ (Γ : X.InteractionGroupoid B R) (σ : (X.groundSolutions U B R).obj Γ),
      ∀ q ∈ (X.residual Γ.obj Γ.val.1.pairs).values.positions,
      ((X.grounding U).residual (X.groundFamily U Γ.obj σ.1) Γ.val.1.pairs).values.item q =
        ((X.residual Γ.obj Γ.val.1.pairs).groundInstance U (ε Γ σ)).values.item q)
    (hs : ∀ Γ, Function.Surjective (ε Γ)) :
    {p | ∃ b : (X.grounding U).InteractionGroupoid B R,
        p = (((X.grounding U).interactions B R).toGroupoidOver.degree b,
          ((X.grounding U).residual b.obj b.val.1.pairs).onPositions)} =
      {p | ∃ (Γ : X.InteractionGroupoid B R)
          (ν : (X.residual Γ.obj Γ.val.1.pairs).valueVars → U),
        p = ((X.interactions B R).toGroupoidOver.degree Γ,
          ((X.residual Γ.obj Γ.val.1.pairs).groundInstance U ν).onPositions)} := by
  have key : ∀ (Γ : X.InteractionGroupoid B R) (σ : (X.groundSolutions U B R).obj Γ),
      ((X.grounding U).residual (X.groundFamily U Γ.obj σ.1) Γ.val.1.pairs).onPositions =
        ((X.residual Γ.obj Γ.val.1.pairs).groundInstance U (ε Γ σ)).onPositions :=
    fun Γ σ => PlacedLabelledList.onPositions_eq rfl (hε Γ σ) fun _ _ => rfl
  ext p
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, (X.groundInteractions U B R).obj a = b :=
      ⟨(X.groundInteractionsInverse U B R hU).obj b,
        Functor.congr_obj (X.groundInteractions_isomorphism_of_subset U B R hU).2.2.1 b⟩
    exact ⟨a.obj, ε a.obj a.val, Prod.ext rfl (key a.obj a.val)⟩
  · rintro ⟨Γ, ν, rfl⟩
    obtain ⟨σ, rfl⟩ := hs Γ ν
    exact ⟨(X.groundInteractions U B R).obj ((X.groundSolutions U B R).elementsMk Γ σ),
      Prod.ext rfl (key Γ σ).symm⟩

/-- **Corollary 6.9(3)**, when there is a symbol: the pairs of the degree and the residual of the
accepted interactions over `X^gr` on `B`, relative to `R`, are exactly the pairs
`(n(Γ), res(Γ)[ν])` for the accepted interactions `Γ` over `X` and the ground substitutions `ν`
of `res(Γ)`: an equality of sets of pairs, with each residual read on its positions. -/
theorem degree_residual_grounding [Nonempty Symbol] :
    {p | ∃ b : (X.grounding (groundTerms Symbol)).InteractionGroupoid B R,
        p = (((X.grounding (groundTerms Symbol)).interactions B R).toGroupoidOver.degree b,
          ((X.grounding (groundTerms Symbol)).residual b.obj b.val.1.pairs).onPositions)} =
      {p | ∃ (Γ : X.InteractionGroupoid B R)
          (ν : (X.residual Γ.obj Γ.val.1.pairs).valueVars → groundTerms Symbol),
        p = ((X.interactions B R).toGroupoidOver.degree Γ,
          ((X.residual Γ.obj Γ.val.1.pairs).groundInstance (groundTerms Symbol) ν).onPositions)} :=
  X.degree_residual_grounding_eq B R Set.Subset.rfl
    (fun Γ σ => X.residualGroundSubst (X.solvable_of_mem Γ) σ)
    (fun Γ σ _ hq => X.groundResidual_item_eq_groundInstance (X.solvable_of_mem Γ) σ hq)
    fun Γ => X.residualGroundSubst_surjective (X.solvable_of_mem Γ)

/-- **Corollary 6.9(3) over a finite universe** (Proposition 6.12(1)): for a flat programme and a
finite universe `U`, the pairs of the degree and the residual of the accepted interactions over
`X^{gr,U}` on `B`, relative to `R`, are exactly the pairs `(n(Γ), res(Γ)[ν])` for the accepted
interactions `Γ` over `X` and the ground substitutions `ν ∈ Gr_U(res(Γ))`: an equality of sets of
pairs, with each residual read on its positions. -/
theorem degree_residual_grounding_of_flat (hX : X.Flat) (hU : X.IsFiniteUniverse U) :
    {p | ∃ b : (X.grounding U).InteractionGroupoid B R,
        p = (((X.grounding U).interactions B R).toGroupoidOver.degree b,
          ((X.grounding U).residual b.obj b.val.1.pairs).onPositions)} =
      {p | ∃ (Γ : X.InteractionGroupoid B R)
          (ν : (X.residual Γ.obj Γ.val.1.pairs).valueVars → U),
        p = ((X.interactions B R).toGroupoidOver.degree Γ,
          ((X.residual Γ.obj Γ.val.1.pairs).groundInstance U ν).onPositions)} :=
  X.degree_residual_grounding_eq B R hU.subset_groundTerms
    (fun Γ σ => residualGroundSubstOfFlat hX hU Γ.val.2.1 (admissible_univ Γ)
      (X.solvable_of_mem Γ) σ)
    (fun Γ σ => (groundInteractions_residuals_of_flat hX hU Γ.val.2.1 (admissible_univ Γ)
      (X.solvable_of_mem Γ)).2.1 σ)
    fun Γ => residualGroundSubstOfFlat_surjective hX hU Γ.val.2.1 (admissible_univ Γ)
      (X.solvable_of_mem Γ)

end Corollary

end LabelledProgramme

end Contraction
