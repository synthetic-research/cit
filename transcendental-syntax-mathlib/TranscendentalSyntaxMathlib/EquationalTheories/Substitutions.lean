import TranscendentalSyntaxMathlib.EquationalTheories.Theories
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic

/-!
# Substitutions and unifiers modulo an equational theory

Paper II (Algebra) at main c21fa109, Section 3.6 (*Separating instances*), the paragraphs before
Definition 3.41 (ALG-191) and before Theorem 3.43 (ALG-200), on a finite set `V` of variables:

* a substitution of ranked terms (`RankedSubst`); on `V` only its values on `V` count, modulo
  `E`. The paper composes substitutions on the right: `θγ` is `θ` followed by `γ`
  (`RankedSubst.andThen`);
* the *new variables* of `θ` on `V`, those of the terms `xθ` for `x ∈ V`
  (`RankedSubst.newVars`);
* ground terms (`GroundRankedTerm`) and their classes modulo `E` (`EquationalTheory.Ground`), the
  values of ground substitutions; a ground substitution `η` on `V` is a map `V → E.Ground`, read
  through representatives (`EquationalTheory.rep`);
* unifiers (`Unifies`) and `Sol^V(S)`, the ground unifiers on `V` of a finite set `S` of
  equations, with values modulo `E` (`Sol`); finite sets of equations are lists;
* instances (`IsInstance`), equivalent unifiers (`Equivalent`), renamings `θ` and `θπ` for a map
  `π` injective on the new variables of `θ` (`Renaming`), and solved unifiers (`Solved`);
* the conditions (A1) (`FreshConstants`), (A3) (`GroundMatchingFinite`) and (A4)
  (`RenamingsOfEquivalent`); (A2) is `Regular` of `Theories`;
* the substitutions on `V` up to renaming (`RenamingClass`), the quotient by the renaming
  relation, which under (A2) is an equivalence (`renaming_equivalence`), so that two
  substitutions lie in one class exactly when they are renamings of each other
  (`mk_eq_mk_iff`). Being an instance passes to renamings (`Renaming.isInstance`).

The values of a substitution on `V` are taken modulo `E` by reading them through `=_E`: the
renaming relation identifies two substitutions whose values on `V` are related, and the notions
above read `θ` on `V` only. Under (A2) the new variables of the renaming `θπ` are the images of
those of `θ` (`newVars_eq_image`).

Uses, from the core (`Sources/RankedTerms.lean`): `RankedTerm` with `var`, `Equation`, `subst`
with `subst_var`, and `RespectsArity` with `respectsArity_subst`. From this package: from
`Terms.lean`, `vars` with `vars_var` and `mem_vars_subst`, `symbols`, `subst_subst`,
`subst_congr` and `subst_var_self`; from `Theories.lean`, `EquationalTheory` with `axioms`,
`Regular`, `Eqv` with `Eqv.refl`, `Eqv.symm`, `Eqv.trans` and `Eqv.vars_eq`, and `eqv_subst`.

From Mathlib, the main notions only: `Finset`, `Set.InjOn`, `Function.invFunOn`, `Quot`,
`Quotient`, `Setoid` and `Relation.EqvGen`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm

universe u
variable {Symbol : Type u} {ar : Symbol → ℕ}

/-- A substitution of ranked terms over the arities `ar`: a map from the variables to terms that
respect `ar`. -/
structure RankedSubst (ar : Symbol → ℕ) where
  /-- The value at each variable. -/
  toFun : ℕ → RankedTerm Symbol
  /-- The values respect the arities. -/
  respectsArity : ∀ x, RespectsArity ar (toFun x)

namespace RankedSubst

/-- A substitution acts as its map of variables to terms. -/
instance : CoeFun (RankedSubst ar) fun _ => ℕ → RankedTerm Symbol :=
  ⟨toFun⟩

/-- The map of a substitution given by its map. -/
@[simp] theorem coe_mk (f : ℕ → RankedTerm Symbol) (h : ∀ x, RespectsArity ar (f x)) :
    ⇑(⟨f, h⟩ : RankedSubst ar) = f :=
  rfl

/-- Substitutions with the same values are equal. -/
@[ext] theorem ext {θ θ' : RankedSubst ar} (h : ∀ x, θ x = θ' x) : θ = θ' := by
  cases θ
  cases θ'
  simp only [mk.injEq]
  exact funext h

/-- The identity substitution. -/
def id : RankedSubst ar :=
  ⟨RankedTerm.var, fun _ => trivial⟩

/-- `θγ`: the substitution `θ`, followed by `γ`. -/
def andThen (θ γ : RankedSubst ar) : RankedSubst ar :=
  ⟨fun x => subst γ (θ x), fun x => respectsArity_subst ar γ.respectsArity _ (θ.respectsArity x)⟩

/-- The renaming of the variables by `π`. -/
def rename (π : ℕ → ℕ) : RankedSubst ar :=
  ⟨fun x => .var (π x), fun _ => trivial⟩

/-- The identity sends each variable to itself. -/
@[simp] theorem coe_id : ⇑(id : RankedSubst ar) = RankedTerm.var :=
  rfl

/-- `θγ` sends `x` to `xθ` under `γ`. -/
@[simp] theorem andThen_apply (θ γ : RankedSubst ar) (x : ℕ) :
    θ.andThen γ x = subst γ (θ x) :=
  rfl

/-- The renaming by `π` sends `x` to the variable `π x`. -/
@[simp] theorem coe_rename (π : ℕ → ℕ) : ⇑(rename π : RankedSubst ar) = fun x => .var (π x) :=
  rfl

/-- The new variables on `V` of a substitution: the variables of the terms `x θ` for `x ∈ V`. -/
def newVars (V : Finset ℕ) (θ : ℕ → RankedTerm Symbol) : Finset ℕ :=
  V.biUnion fun x => vars (θ x)

/-- The new variables are the variables of the values on `V`. -/
theorem mem_newVars {V : Finset ℕ} {θ : ℕ → RankedTerm Symbol} {z : ℕ} :
    z ∈ newVars V θ ↔ ∃ x ∈ V, z ∈ vars (θ x) :=
  Finset.mem_biUnion

/-- The variables of a value on `V` are new variables. -/
theorem vars_subset_newVars {V : Finset ℕ} {θ : ℕ → RankedTerm Symbol} {x : ℕ} (hx : x ∈ V) :
    vars (θ x) ⊆ newVars V θ :=
  fun _ hz => mem_newVars.2 ⟨x, hx, hz⟩

end RankedSubst

open RankedSubst (newVars mem_newVars vars_subset_newVars)

/-- Ground ranked terms over the arities `ar`. -/
abbrev GroundRankedTerm (ar : Symbol → ℕ) : Type u :=
  {t : RankedTerm Symbol // RespectsArity ar t ∧ vars t = ∅}

namespace EquationalTheory

variable (E : EquationalTheory Symbol ar)

/-- Ground terms related by `=_E`. -/
def groundSetoid : Setoid (GroundRankedTerm ar) where
  r g h := E.Eqv g.1 h.1
  iseqv := ⟨fun g => Eqv.refl g.1, Eqv.symm, Eqv.trans⟩

/-- Ground ranked terms modulo `E`: the values of ground substitutions. -/
abbrev Ground : Type u :=
  Quotient E.groundSetoid

/-- The class modulo `E` of a ground ranked term. -/
def groundMk (t : RankedTerm Symbol) (ht : RespectsArity ar t) (hg : vars t = ∅) : E.Ground :=
  Quotient.mk E.groundSetoid ⟨t, ht, hg⟩

/-- The representatives of a ground substitution `γ` on `N`: a chosen ground term of the class
`γ z` at each `z ∈ N`, and the variable `z` elsewhere. -/
noncomputable def rep {N : Finset ℕ} (γ : N → E.Ground) : RankedSubst ar where
  toFun z := if h : z ∈ N then (Quotient.out (γ ⟨z, h⟩)).1 else .var z
  respectsArity z := by
    split
    · next h => exact (Quotient.out (γ ⟨z, h⟩)).2.1
    · trivial

/-- `θ` unifies the equations of `S` modulo `E`. -/
def Unifies (S : List (Equation Symbol)) (θ : ℕ → RankedTerm Symbol) : Prop :=
  ∀ e ∈ S, E.Eqv (subst θ e.1) (subst θ e.2)

/-- `Sol^V(S)`: the ground unifiers of `S` on `V`, with values modulo `E`. -/
def Sol (V : Finset ℕ) (S : List (Equation Symbol)) : Set (V → E.Ground) :=
  {η | E.Unifies S (E.rep η)}

/-- `θ'` is an instance of `θ` on `V`: `θ' =_E θγ` on `V` for a substitution `γ`. -/
def IsInstance (V : Finset ℕ) (θ' θ : RankedSubst ar) : Prop :=
  ∃ γ : RankedSubst ar, ∀ x ∈ V, E.Eqv (θ' x) (subst γ (θ x))

/-- `θ` and `θ'` are equivalent on `V`: each is an instance of the other. -/
def Equivalent (V : Finset ℕ) (θ θ' : RankedSubst ar) : Prop :=
  E.IsInstance V θ θ' ∧ E.IsInstance V θ' θ

/-- `θ'` is the renaming `θπ` of `θ` on `V`, modulo `E`, for a map `π` of variables that is
injective on the new variables of `θ`. -/
def Renaming (V : Finset ℕ) (θ θ' : RankedSubst ar) : Prop :=
  ∃ π : ℕ → ℕ, Set.InjOn π (newVars V θ) ∧
    ∀ x ∈ V, E.Eqv (θ' x) (subst (fun z => .var (π z)) (θ x))

/-- `θ` is solved on `V`: the variables of the terms `x θ`, for `x ∈ V`, are variables `y ∈ V`
with `y θ =_E y`. -/
def Solved (V : Finset ℕ) (θ : RankedSubst ar) : Prop :=
  ∀ x ∈ V, ∀ y ∈ vars (θ x), y ∈ V ∧ E.Eqv (θ y) (.var y)

/-- (A1): infinitely many constants occur in no axiom. -/
def FreshConstants : Prop :=
  {c : Symbol | ar c = 0 ∧ ∀ e ∈ E.axioms, c ∉ symbols e.1 ∧ c ∉ symbols e.2}.Infinite

/-- (A3): ground matching is finite. For ranked terms `t₁, …, tₙ` and ground terms
`g₁, …, gₙ`, finitely many ground substitutions `γ` of the variables of `t₁, …, tₙ`, with values
modulo `E`, have `tᵢ γ =_E gᵢ` for every `i`. -/
def GroundMatchingFinite : Prop :=
  ∀ (n : ℕ) (t g : Fin n → RankedTerm Symbol), (∀ i, RespectsArity ar (t i)) →
    (∀ i, RespectsArity ar (g i) ∧ vars (g i) = ∅) →
    Finite {γ : (Finset.univ.biUnion fun i => vars (t i)) → E.Ground //
      ∀ i, E.Eqv (subst (E.rep γ) (t i)) (g i)}

/-- (A4): equivalent unifiers are renamings of each other. -/
def RenamingsOfEquivalent : Prop :=
  ∀ (V : Finset ℕ) (θ θ' : RankedSubst ar), E.Equivalent V θ θ' → E.Renaming V θ θ'

/-- The substitutions on `V` up to renaming: the quotient by the renaming relation. -/
abbrev RenamingClass (V : Finset ℕ) : Type u :=
  Quot (E.Renaming V)

variable {E}

/-! ## Representatives of ground substitutions -/

/-- On `N`, the representative is the chosen ground term of the class. -/
theorem rep_of_mem {N : Finset ℕ} (γ : N → E.Ground) {z : ℕ} (h : z ∈ N) :
    E.rep γ z = (Quotient.out (γ ⟨z, h⟩)).1 :=
  dite_eq_left h

/-- Off `N`, the representative is the variable itself. -/
theorem rep_of_not_mem {N : Finset ℕ} (γ : N → E.Ground) {z : ℕ} (h : z ∉ N) :
    E.rep γ z = .var z :=
  dite_eq_right h

/-- On `N`, the representative is ground. -/
theorem vars_rep {N : Finset ℕ} (γ : N → E.Ground) {z : ℕ} (h : z ∈ N) :
    vars (E.rep γ z) = ∅ := by
  rw [rep_of_mem γ h]
  exact (Quotient.out (γ ⟨z, h⟩)).2.2

/-- A term whose variables have ground values is ground. -/
theorem vars_subst_rep {N : Finset ℕ} (γ : N → E.Ground) {t : RankedTerm Symbol}
    (ht : vars t ⊆ N) : vars (subst (E.rep γ) t) = ∅ := by
  ext x
  simp only [mem_vars_subst, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro y hy hx
  rw [vars_rep γ (ht hy)] at hx
  exact Finset.notMem_empty x hx

/-- The representative of a value is related to exactly the ground terms of its class. -/
theorem eqv_rep_iff {N : Finset ℕ} (γ : N → E.Ground) {z : ℕ} (h : z ∈ N)
    {t : RankedTerm Symbol} (ht : RespectsArity ar t) (hg : vars t = ∅) :
    E.Eqv (E.rep γ z) t ↔ γ ⟨z, h⟩ = E.groundMk t ht hg := by
  rw [rep_of_mem γ h, groundMk]
  constructor
  · intro he
    rw [← Quotient.out_eq (γ ⟨z, h⟩)]
    exact Quotient.sound he
  · intro he
    have h' : Quotient.mk E.groundSetoid (Quotient.out (γ ⟨z, h⟩)) =
        Quotient.mk E.groundSetoid ⟨t, ht, hg⟩ := by
      rw [Quotient.out_eq, he]
    exact Quotient.exact h'

/-- The representatives of two ground substitutions are related at two variables exactly when
their values there are equal. -/
theorem eqv_rep_rep_iff {N N' : Finset ℕ} (γ : N → E.Ground) (γ' : N' → E.Ground) {z z' : ℕ}
    (h : z ∈ N) (h' : z' ∈ N') : E.Eqv (E.rep γ z) (E.rep γ' z') ↔ γ ⟨z, h⟩ = γ' ⟨z', h'⟩ := by
  rw [eqv_rep_iff γ h ((E.rep γ').respectsArity z') (vars_rep γ' h')]
  have : E.groundMk (E.rep γ' z') ((E.rep γ').respectsArity z') (vars_rep γ' h') =
      γ' ⟨z', h'⟩ := by
    simp only [groundMk, rep_of_mem γ' h']
    exact Quotient.out_eq _
  rw [this]

/-- The representatives of a ground substitution, carried along an equality of domains. -/
theorem rep_congr {N N' : Finset ℕ} (hN : N = N') (γ : N → E.Ground) :
    E.rep γ = E.rep (fun z : N' => γ ⟨z.1, hN ▸ z.2⟩) := by
  subst hN
  rfl

/-! ## Instances and renamings -/

/-- A substitution is an instance of itself. -/
theorem IsInstance.refl (V : Finset ℕ) (θ : RankedSubst ar) : E.IsInstance V θ θ :=
  ⟨RankedSubst.id, fun x _ => by
    rw [RankedSubst.coe_id, subst_var_self]
    exact Eqv.refl _⟩

/-- An instance of an instance is an instance. -/
theorem IsInstance.trans {V : Finset ℕ} {θ θ' θ'' : RankedSubst ar}
    (h₁ : E.IsInstance V θ'' θ') (h₂ : E.IsInstance V θ' θ) : E.IsInstance V θ'' θ := by
  obtain ⟨γ', hγ'⟩ := h₁
  obtain ⟨γ, hγ⟩ := h₂
  refine ⟨γ.andThen γ', fun x hx => (hγ' x hx).trans ?_⟩
  have h := eqv_subst (hγ x hx) γ'.respectsArity
  rwa [subst_subst] at h

/-- A renaming of `θ` is an instance of `θ`. -/
theorem Renaming.isInstance {V : Finset ℕ} {θ θ' : RankedSubst ar} (h : E.Renaming V θ θ') :
    E.IsInstance V θ' θ := by
  obtain ⟨π, _, hπ⟩ := h
  exact ⟨RankedSubst.rename π, hπ⟩

/-- Under (A2), the new variables of the renaming `θπ` are the images of those of `θ`. -/
theorem newVars_eq_image (hE : E.Regular) {V : Finset ℕ} {θ θ' : RankedSubst ar} {π : ℕ → ℕ}
    (h : ∀ x ∈ V, E.Eqv (θ' x) (subst (fun z => .var (π z)) (θ x))) :
    newVars V θ' = (newVars V θ).image π := by
  ext w
  simp only [mem_newVars, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hw⟩
    rw [(h x hx).vars_eq hE, mem_vars_subst] at hw
    obtain ⟨z, hz, hwz⟩ := hw
    simp only [vars_var, Finset.mem_singleton] at hwz
    exact ⟨z, ⟨x, hx, hz⟩, hwz.symm⟩
  · rintro ⟨z, ⟨x, hx, hz⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [(h x hx).vars_eq hE, mem_vars_subst]
    exact ⟨z, hz, by simp⟩

/-- Under (A2), the renaming relation is an equivalence. -/
theorem renaming_equivalence (hE : E.Regular) (V : Finset ℕ) : Equivalence (E.Renaming V) where
  refl θ := ⟨fun z => z, fun _ _ _ _ h => h, fun x _ => by simpa using Eqv.refl (θ x)⟩
  symm := by
    rintro θ θ' ⟨π, hπ, h⟩
    have himg := newVars_eq_image hE h
    refine ⟨Function.invFunOn π (newVars V θ), ?_, fun x hx => ?_⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [Finset.mem_coe, himg, Finset.mem_image] at hw₁ hw₂
      obtain ⟨z₁, hz₁, rfl⟩ := hw₁
      obtain ⟨z₂, hz₂, rfl⟩ := hw₂
      rw [hπ.leftInvOn_invFunOn hz₁, hπ.leftInvOn_invFunOn hz₂] at heq
      rw [heq]
    · have h' := eqv_subst (h x hx) (RankedSubst.rename (ar := ar)
        (Function.invFunOn π (newVars V θ))).respectsArity
      have heq : subst (RankedSubst.rename (ar := ar) (Function.invFunOn π (newVars V θ)))
          (subst (fun z => .var (π z)) (θ x)) = θ x := by
        rw [subst_subst]
        conv_rhs => rw [← subst_var_self (θ x)]
        refine subst_congr fun z hz => ?_
        simp only [subst_var, RankedSubst.coe_rename]
        rw [hπ.leftInvOn_invFunOn (vars_subset_newVars hx hz)]
      rw [heq] at h'
      exact h'.symm
  trans := by
    rintro θ θ' θ'' ⟨π, hπ, h⟩ ⟨π', hπ', h'⟩
    have himg := newVars_eq_image hE h
    refine ⟨fun z => π' (π z), hπ'.comp hπ fun z hz => ?_, fun x hx => (h' x hx).trans ?_⟩
    · rw [Finset.mem_coe, himg]
      exact Finset.mem_image_of_mem π hz
    · have h'' := eqv_subst (h x hx) (RankedSubst.rename (ar := ar) π').respectsArity
      rw [subst_subst] at h''
      simpa only [subst_var, RankedSubst.coe_rename] using h''

/-- Under (A2), two substitutions lie in one renaming class exactly when they are renamings of
each other. -/
theorem mk_eq_mk_iff (hE : E.Regular) {V : Finset ℕ} {θ θ' : RankedSubst ar} :
    (Quot.mk _ θ : E.RenamingClass V) = Quot.mk _ θ' ↔ E.Renaming V θ θ' :=
  ⟨fun h => (renaming_equivalence hE V).eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

end EquationalTheory

end Contraction
