import TranscendentalSyntaxMathlib.Lists.AtOne.Cappings

/-!
# Cappings with one literal on a set, and tools for the packing

Paper III (Logic) at main 58454a2a: the tools that `Lists/AtOne/Cfg/PackingSizeLists.lean` uses
for the packing and the decoder of Definition 7.9 (LOG-095) and for Lemma 7.10 (LOG-096). The
packing and the decoder for one symbol, which this module held first, are superseded by that
module and by `Lists/AtOne/Cfg/PackingInterfaceMorphisms.lean`, and are removed.

* **Permuted lists.** A permutation of lists is a bijection of their positions
  (`CfgCodes.exists_equiv_get_of_perm`).
* **Arguments on a symbol.** The arguments of the literals on `a` of a list, in order
  (`CfgCodes.argsAt`, `CfgCodes.argsAt_eq_nil`, `CfgCodes.argsAt_ofFn`). The literals on `A` and
  the items off `A` of a renamed list are those of the list, renamed
  (`CfgCodes.literalsOn_map_rename`, `CfgCodes.offList_map_rename`); a variable of a renamed
  term is renamed (`CfgCodes.exists_eq_of_mem_vars_rename`), and the renamed and substituted
  items of a list have the symbols of its literals (`CfgCodes.exists_of_literal_mem_map`).
* **Cappings**: Lemma 5.42 (LOG-057) when each clause of `σ` has one literal on `A`. The
  execution `(σ + τ)_A` against clauses with one literal on `A` each is the sum, over the
  solvable cappings of a clause of `σ` by one of them, of the products of their weights
  (`Series.execution_add_caps₁`), with the capping of a list with one literal on `A` and its one
  equation (`CfgCodes.capEquation`, `CfgCodes.capping₁`, `CfgCodes.solvable_capping₁_iff`,
  `CfgCodes.exists_principal_of_solvable₁`, `CfgCodes.mk_resolvent_capping₁`).
* **Programmes.** A programme presents the sum over its indices of their weights at their lists
  (`Programme.series_apply_eq_tsum`, `Series.single_apply_eq_mul`), and a series with one
  positive literal on `b` in each clause is presented by its clauses read as that literal and
  the rest (`CfgCodes.oneHub`, `CfgCodes.presents_oneHub`).
* **Sums over fibres** (`CfgCodes.tsum_mul_fiber`, `CfgCodes.tsum_subtype_eq_ite`).

Package declarations used: `Series.execution_add_caps_of_presents`, `capLiteral`, `cappedClause`,
`capping`, `flatMap_finRange_eq_flatten_ofFn`, `mem_capping_equations`,
`mk_literalsOn_append_offList`, `mk_resolvent_capping`, `offList` (from
`Lists/AtOne/Cappings.lean`); `literalsOn`, `signedLiteral` (from `Lists/AtOne/Identity.lean`);
`Series.single` (from `Lists/AtOne/Scalars.lean`); `Programme`, `Programme.Presents`,
`Programme.clause`, `Programme.series`, `Programme.weight`, `Series`, `Series.execution`,
`Configuration.heads`, `Configuration.out` (from `Lists/AtOne/Series.lean`); `Configuration`,
`Configuration.mk` (from `Lists/ConfigurationAlgebra/Configuration.lean`).

Core declarations used: `Clause`, `FiniteUnification.Equation`, `FiniteUnification.Principal`,
`FiniteUnification.Solves`, `Interaction`, `Interaction.Solvable`, `Interaction.equations`,
`Interaction.resolvent`, `Interaction.solvable_iff_unifier`, `Interaction.unifier_principal`,
`Item`, `Item.literal`, `Item.rename`, `Item.subst`, `Item.term`, `Literal`, `Literal.arg`,
`Literal.subst`, `Literal.subst_symbol`, `Literal.symbol`, `Programme`, `Sign`, `Sign.pos`, `Term`,
`Term.pair`, `Term.rename`, `Term.subst`, `Term.symbol`, `Term.var`, `Term.vars`, `slot`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification
open Function (Embedding)
open scoped ENNReal

universe u

namespace CfgCodes

/-! ## Permuted lists -/

section PermIndex

variable {α : Type*}

/-- **A permutation of lists is a bijection of positions**: if `l₁ ~ l₂`, a bijection of the
positions sends each entry of `l₁` to an equal entry of `l₂`. -/
theorem exists_equiv_get_of_perm {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ π : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂.get (π i) = l₁.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨π, hπ⟩ := ih
    refine ⟨⟨Fin.cases 0 fun i => (π i).succ, Fin.cases 0 fun j => (π.symm j).succ,
      fun i => ?_, fun j => ?_⟩, fun i => ?_⟩
    · cases i using Fin.cases <;> simp
    · cases j using Fin.cases <;> simp
    · cases i using Fin.cases with
      | zero => rfl
      | succ i => simpa using hπ i
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => exact congrArg (List.get (x :: y :: l)) (Equiv.swap_apply_left _ _)
    | ⟨1, _⟩ => exact congrArg (List.get (x :: y :: l)) (Equiv.swap_apply_right _ _)
    | ⟨k + 2, hk⟩ =>
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨π₁, h₁⟩ := ih₁
    obtain ⟨π₂, h₂⟩ := ih₂
    exact ⟨π₁.trans π₂, fun i => (h₂ _).trans (h₁ i)⟩

end PermIndex

/-! ## Arguments on a symbol, and renaming -/

section Arguments

variable {Sym : Type u}

/-- The arguments of the literals on `a` of a list, in order. -/
noncomputable def argsAt (a : Sym) (K : Clause Sym) : List (Term Sym) :=
  (literalsOn ({a} : Set Sym) K).map Prod.snd

/-- The literals on `A` of a renamed list are those of the list, renamed. -/
theorem literalsOn_map_rename (A : Set Sym) (f : ℕ → ℕ) (K : Clause Sym) :
    literalsOn A (K.map (Item.rename f)) = (literalsOn A K).map fun q => (q.1, q.2.rename f) := by
  classical
  induction K with
  | nil => rfl
  | cons x K ih =>
    cases x with
    | term t => simpa [literalsOn, Item.rename, Item.subst] using ih
    | literal l =>
      by_cases hl : l.symbol ∈ A
      · have e1 : literalsOn A (Item.rename f (.literal l) :: K.map (Item.rename f)) =
            (⟨l.symbol, hl⟩, l.arg.rename f) :: literalsOn A (K.map (Item.rename f)) := by
          simp only [literalsOn, List.filterMap_cons, Item.rename, Item.subst,
            Literal.subst_symbol, hl, ↓reduceDIte]
          rfl
        have e2 : literalsOn A (.literal l :: K) = (⟨l.symbol, hl⟩, l.arg) :: literalsOn A K := by
          simp only [literalsOn, List.filterMap_cons, hl, ↓reduceDIte]
        rw [List.map_cons, e1, e2, ih, List.map_cons]
      · have e1 : literalsOn A (Item.rename f (.literal l) :: K.map (Item.rename f)) =
            literalsOn A (K.map (Item.rename f)) := by
          simp only [literalsOn, List.filterMap_cons, Item.rename, Item.subst,
            Literal.subst_symbol, hl, ↓reduceDIte]
        have e2 : literalsOn A (.literal l :: K) = literalsOn A K := by
          simp only [literalsOn, List.filterMap_cons, hl, ↓reduceDIte]
        rw [List.map_cons, e1, e2, ih]

/-- The items off `A` of a renamed list are those of the list, renamed. -/
theorem offList_map_rename (A : Set Sym) (f : ℕ → ℕ) (K : Clause Sym) :
    offList A (K.map (Item.rename f)) = (offList A K).map (Item.rename f) := by
  rw [offList, offList, List.filter_map]
  congr 1
  exact List.filter_congr fun x _ => by cases x <;> rfl

end Arguments

/-! ## Cappings of lists with one literal on `A` -/

section OneLiteral

variable {Sym : Type u} {A : Set Sym} {sgn : Sym → Sign} {I J : Type u}
  {ℓ : I → A × Term Sym} {B : I → Clause Sym} {c : J → A × Term Sym} {C : J → Clause Sym}

/-- The equation of the capping of a list whose one literal on `A` is `q` by a cap whose literal
on `A` is `q'`: their arguments, renamed by their instances `0` and `1`. -/
def capEquation (q q' : A × Term Sym) : Equation Sym :=
  (q.2.rename (slot 0), q'.2.rename (slot 1))

/-- The capping of a list with one literal on `A`, the `ℓ i`, by the cap `j`. -/
abbrev capping₁ (ℓ : I → A × Term Sym) (i : I) (j : J) : Interaction (I ⊕ J) :=
  capping (fun i => [ℓ i]) i fun _ => j

/-- The capping of a list with one literal on `A` has one equation. -/
theorem mem_capping₁_equations (i : I) (j : J) {e : Equation Sym} :
    e ∈ (capping₁ ℓ i j).equations (cappedClause A sgn (fun i => [ℓ i]) B c C) ↔
      e = capEquation (ℓ i) (c j) := by
  rw [mem_capping_equations]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain rfl : k = 0 := by simpa using hk
    rfl
  · rintro rfl
    exact ⟨0, by simp, rfl⟩

/-- Whether a substitution is a principal unifier of a list of equations depends only on its
members. -/
theorem principal_congr {eqs eqs' : List (Equation Sym)} (h : ∀ e, e ∈ eqs ↔ e ∈ eqs')
    {μ : ℕ → Term Sym} : Principal eqs μ ↔ Principal eqs' μ := by
  simp only [Principal, Solves, h]

/-- The principal unifiers of the capping of a list with one literal on `A` are those of its
equation. -/
theorem principal_capping₁_iff (i : I) (j : J) {μ : ℕ → Term Sym} :
    Principal ((capping₁ ℓ i j).equations (cappedClause A sgn (fun i => [ℓ i]) B c C)) μ ↔
      Principal [capEquation (ℓ i) (c j)] μ :=
  principal_congr fun _ => (mem_capping₁_equations i j).trans List.mem_singleton.symm

/-- The capping of a list with one literal on `A` is solvable exactly when its equation is. -/
theorem solvable_capping₁_iff (i : I) (j : J) :
    (capping₁ ℓ i j).Solvable (cappedClause A sgn (fun i => [ℓ i]) B c C) ↔
      ∃ μ : ℕ → Term Sym, (capEquation (ℓ i) (c j)).1.subst μ =
        (capEquation (ℓ i) (c j)).2.subst μ := by
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, hμ _ ((mem_capping₁_equations i j).2 rfl)⟩
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, fun e he => by rw [(mem_capping₁_equations i j).1 he]; exact hμ⟩

/-- A solvable capping of a list with one literal on `A` has a principal unifier. -/
theorem exists_principal_of_solvable₁ {i : I} {j : J}
    (h : (capping₁ ℓ i j).Solvable (cappedClause A sgn (fun i => [ℓ i]) B c C)) :
    ∃ μ, Principal [capEquation (ℓ i) (c j)] μ := by
  classical
  obtain ⟨μ, hμ⟩ := Interaction.solvable_iff_unifier.1 h
  exact ⟨μ, (principal_capping₁_iff i j).1 (Interaction.unifier_principal hμ)⟩

/-- **The residual of the capping of a list with one literal on `A`**, for a principal unifier
`μ` of its equation: the other items of the list and of the cap, renamed by their instances,
with `μ` applied. -/
theorem mk_resolvent_capping₁ [DecidableEq Sym] (i : I) (j : J) {μ : ℕ → Term Sym}
    (hμ : Principal [capEquation (ℓ i) (c j)] μ) :
    Configuration.mk ((capping₁ ℓ i j).resolvent (cappedClause A sgn (fun i => [ℓ i]) B c C)) =
      Configuration.mk ((B i).map (fun x => (x.rename (slot 0)).subst μ) ++
        (C j).map fun x => (x.rename (slot 1)).subst μ) := by
  rw [mk_resolvent_capping i (fun _ => j) ((principal_capping₁_iff i j).2 hμ),
    flatMap_finRange_eq_flatten_ofFn, List.ofFn_succ, List.ofFn_zero]
  simp

/-- **Cappings of lists with one literal on `A`** (Paper III at main 58454a2a, Lemma 5.42,
LOG-057, when each list of `σ` has one literal on `A`): `(σ + τ)_A` at `D` is the sum, over the
lists `i` and the caps `j` with the symbol of `ℓ i` whose capping is solvable with the residual
`D`, of `w i * w' j`. -/
theorem _root_.Contraction.AtOne.Series.execution_add_caps₁ [DecidableEq Sym]
    {σ τ : Series Sym} {w : I → ℝ≥0∞} {w' : J → ℝ≥0∞}
    (hσ : (⟨fun i => signedLiteral A sgn (ℓ i) :: B i, w⟩ : Programme Sym I).Presents σ)
    (hτ : (⟨fun j => capLiteral A sgn (c j) :: C j, w'⟩ : Programme Sym J).Presents τ)
    (hB : ∀ i a, Item.literal a ∈ B i → a.symbol ∉ A)
    (hC : ∀ j a, Item.literal a ∈ C j → a.symbol ∉ A) (D : Configuration Sym) :
    (σ + τ).execution A D =
      ∑' x : {x : I × J // (c x.2).1 = (ℓ x.1).1 ∧
          (capping₁ ℓ x.1 x.2).Solvable (cappedClause A sgn (fun i => [ℓ i]) B c C) ∧
          Configuration.mk ((capping₁ ℓ x.1 x.2).resolvent
            (cappedClause A sgn (fun i => [ℓ i]) B c C)) = D},
        w x.1.1 * w' x.1.2 := by
  rw [Series.execution_add_caps_of_presents (L := fun i => [ℓ i]) hσ hτ hB hC D]
  have hone : ∀ i, ∀ k k' : Fin [ℓ i].length, k = k' := fun i k k' =>
    Fin.ext (by have := k.2; have := k'.2; simp only [List.length_singleton] at *; omega)
  let z : ∀ i, Fin [ℓ i].length := fun i => ⟨0, by simp⟩
  let base : (Σ i, Fin [ℓ i].length → J) ≃ I × J :=
    { toFun := fun x => (x.1, x.2 (z x.1))
      invFun := fun y => ⟨y.1, fun _ => y.2⟩
      left_inv := fun x => Sigma.ext rfl (heq_of_eq (funext fun k => congrArg x.2 (hone _ _ _)))
      right_inv := fun _ => rfl }
  have hP : ∀ x : Σ i, Fin [ℓ i].length → J,
      ((∀ k, (c (x.2 k)).1 = ([ℓ x.1].get k).1) ∧
        (capping (fun i => [ℓ i]) x.1 x.2).Solvable (cappedClause A sgn (fun i => [ℓ i]) B c C) ∧
        Configuration.mk ((capping (fun i => [ℓ i]) x.1 x.2).resolvent
          (cappedClause A sgn (fun i => [ℓ i]) B c C)) = D) ↔
      ((c (base x).2).1 = (ℓ (base x).1).1 ∧
        (capping₁ ℓ (base x).1 (base x).2).Solvable
          (cappedClause A sgn (fun i => [ℓ i]) B c C) ∧
        Configuration.mk ((capping₁ ℓ (base x).1 (base x).2).resolvent
          (cappedClause A sgn (fun i => [ℓ i]) B c C)) = D) := by
    rintro ⟨i, κ⟩
    have hκ : κ = fun _ => κ (z i) := funext fun k => congrArg κ (hone i k (z i))
    change _ ↔ (c (κ (z i))).1 = (ℓ i).1 ∧ _
    conv_lhs => rw [hκ]
    refine and_congr ⟨fun h => h (z i), fun h k => ?_⟩ Iff.rfl
    rw [hone i k (z i)]
    exact h
  have hprod : ∀ x : Σ i, Fin [ℓ i].length → J, ∏ k, w' (x.2 k) = w' (x.2 (z x.1)) := by
    rintro ⟨i, κ⟩
    have : Subsingleton (Fin [ℓ i].length) := ⟨hone i⟩
    exact Fintype.prod_subsingleton _ (z i)
  exact (tsum_congr fun x => by rw [hprod]; rfl).trans
    ((base.subtypeEquiv hP).tsum_eq fun y => w y.1.1 * w' y.1.2)

end OneLiteral

/-! ## Programmes and series -/

section Presenting

variable {Sym : Type u}

/-- A programme presents, at `D`, the sum over its indices of their weights at their lists. -/
theorem _root_.Contraction.AtOne.Programme.series_apply_eq_tsum {I : Type*} (P : Programme Sym I)
    (D : Configuration Sym) :
    P.series D = ∑' i, Series.single (Configuration.mk (P.clause i)) (P.weight i) D := by
  classical
  refine (tsum_subtype {i | Configuration.mk (P.clause i) = D} P.weight).trans
    (tsum_congr fun i => ?_)
  by_cases h : Configuration.mk (P.clause i) = D
  · rw [Set.indicator_of_mem (show i ∈ {i | Configuration.mk (P.clause i) = D} from h)]
    simp [Series.single, h]
  · rw [Set.indicator_of_notMem (show i ∉ {i | Configuration.mk (P.clause i) = D} from h)]
    simp [Series.single, Ne.symm h]

/-- The series of one configuration with the weight `w` is `w` times that with the weight `1`. -/
theorem _root_.Contraction.AtOne.Series.single_apply_eq_mul (K : Configuration Sym) (w : ℝ≥0∞)
    (D : Configuration Sym) :
    Series.single K w D = w * Series.single K 1 D := by
  unfold Series.single
  split_ifs <;> simp

end Presenting

/-! ## Variables of renamed terms -/

section RenamedVariables

variable {Sym : Type u}

/-- A variable of a renamed term is renamed. -/
theorem exists_eq_of_mem_vars_rename {f : ℕ → ℕ} {t : Term Sym} {y : ℕ}
    (hy : y ∈ (t.rename f).vars) : ∃ x, y = f x := by
  induction t with
  | var x => exact ⟨x, by simpa [Term.rename, Term.vars] using hy⟩
  | symbol a => simp [Term.rename, Term.vars] at hy
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.rename, Term.subst, Term.vars, List.mem_append] at hy ih₁ ih₂
    exact hy.elim ih₁ ih₂

end RenamedVariables

/-! ## Arguments of lists of literals -/

section ListArguments

variable {Sym : Type u}

/-- A list with no literal on `a` has no argument on `a`. -/
theorem argsAt_eq_nil {a : Sym} {K : Clause Sym} (hK : ∀ l, Item.literal l ∈ K → l.symbol ≠ a) :
    argsAt a K = [] := by
  classical
  rw [argsAt, List.map_eq_nil_iff, literalsOn, List.filterMap_eq_nil_iff]
  intro x hx
  cases x with
  | term t => rfl
  | literal l =>
    show (if h : l.symbol ∈ ({a} : Set Sym) then _ else none) = none
    exact dite_eq_right (hK l hx)

/-- The arguments on `a` of the literals `a^s(u₁), …, a^s(uₙ)` are `u`. -/
theorem argsAt_ofFn (a : Sym) (s : Sign) {n : ℕ} (u : Fin n → Term Sym) :
    argsAt a (List.ofFn fun j => (.literal ⟨s, a, u j⟩ : Item Sym)) = List.ofFn u := by
  classical
  rw [argsAt, literalsOn, List.ofFn_eq_map, List.filterMap_map, List.ofFn_eq_map,
    List.map_filterMap, ← List.filterMap_eq_map']
  congr 1
  funext j
  simp

/-- The renamed and substituted items of a list have the symbols of its literals. -/
theorem exists_of_literal_mem_map {f : ℕ → ℕ} {μ : ℕ → Term Sym} {K : Clause Sym}
    {l : Literal Sym} (hl : Item.literal l ∈ K.map fun x => (x.rename f).subst μ) :
    ∃ l', Item.literal l' ∈ K ∧ l'.symbol = l.symbol := by
  obtain ⟨x, hx, he⟩ := List.mem_map.1 hl
  cases x with
  | term t => cases he
  | literal l' =>
    refine ⟨l', hx, ?_⟩
    cases he
    rfl

end ListArguments

/-! ## Series with one literal on `b` in each clause -/

section OneHub

variable {Sym : Type u}

/-- The literal on `b` of a clause of `τ` with one literal on `b`. -/
noncomputable def oneHub {b : Sym} {τ : Series Sym}
    (hτ : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (F : {F : Configuration Sym // τ F ≠ 0}) : ({b} : Set Sym) × Term Sym :=
  (literalsOn ({b} : Set Sym) F.1.out)[0]'(by rw [hτ F.1 F.2]; exact Nat.one_pos)

/-- The clauses of a series with one positive literal on `b` each, read as that literal and
their other items, present it. -/
theorem presents_oneHub {b : Sym} {τ : Series Sym}
    (hτ : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (hpos : ∀ F, τ F ≠ 0 → ∀ p ∈ F.heads, p.2 ∈ ({b} : Set Sym) → p.1 = .pos) :
    (⟨fun F => signedLiteral ({b} : Set Sym) (fun _ => Sign.pos) (oneHub hτ F) ::
        offList {b} F.1.out, fun F => τ F.1⟩ :
      Programme Sym {F : Configuration Sym // τ F ≠ 0}).Presents τ := by
  have hmk : ∀ F : {F : Configuration Sym // τ F ≠ 0},
      Configuration.mk (signedLiteral ({b} : Set Sym) (fun _ => Sign.pos) (oneHub hτ F) ::
        offList {b} F.1.out) = F.1 := by
    intro F
    have hl : literalsOn ({b} : Set Sym) F.1.out = [oneHub hτ F] :=
      List.eq_cons_of_length_one (hτ F.1 F.2)
    have := mk_literalsOn_append_offList (A := ({b} : Set Sym)) (fun _ => Sign.pos) (hpos F.1 F.2)
    rwa [hl] at this
  funext D
  rw [Programme.series_apply_eq_tsum]
  simp only [hmk]
  by_cases hD : τ D = 0
  · rw [hD]
    exact tsum_eq_zero_iff.2 fun F => by
      simp only [Series.single]
      split_ifs with h
      · exact absurd (h ▸ hD) F.2
      · rfl
  · rw [tsum_eq_single ⟨D, hD⟩ fun F hF => by
      simp only [Series.single]
      exact ite_eq_right fun h => hF (Subtype.ext h.symm)]
    simp [Series.single]

end OneHub

/-! ## Sums over fibres -/

section Fibres

variable {Sym : Type u}

/-- Regrouping a sum over configurations of sums over their fibres. -/
theorem tsum_mul_fiber {X Y : Type*} (P Q : X → Prop) (R : X → Y) (f : X → ℝ≥0∞)
    (h : Y → ℝ≥0∞) :
    ∑' y, (∑' x : {x // P x ∧ Q x ∧ R x = y}, f x) * h y =
      ∑' x : {x // P x ∧ Q x}, f x * h (R x) := by
  simp_rw [← ENNReal.tsum_mul_right]
  refine (tsum_sigma' (fun p : Σ y, {x // P x ∧ Q x ∧ R x = y} =>
    f p.2.1 * h p.1)).symm.trans ?_
  let e : (Σ y, {x // P x ∧ Q x ∧ R x = y}) ≃ {x // P x ∧ Q x} :=
    { toFun := fun p => ⟨p.2.1, p.2.2.1, p.2.2.2.1⟩
      invFun := fun x => ⟨R x.1, x.1, x.2.1, x.2.2, rfl⟩
      left_inv := fun ⟨y, x, hp, hq, hy⟩ => by subst hy; rfl
      right_inv := fun _ => rfl }
  refine (tsum_congr fun p => ?_).trans (e.tsum_eq fun x => f x.1 * h (R x.1))
  obtain ⟨y, x, hp, hq, rfl⟩ := p
  rfl

/-- A sum over a subtype is the sum of the function cut down to it. -/
theorem tsum_subtype_eq_ite {X : Type*} (P : X → Prop) [DecidablePred P] (f : X → ℝ≥0∞) :
    ∑' x : {x // P x}, f x = ∑' x, if P x then f x else 0 := by
  refine (tsum_subtype {x | P x} f).trans (tsum_congr fun x => ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

end Fibres

end CfgCodes

end Contraction.AtOne
