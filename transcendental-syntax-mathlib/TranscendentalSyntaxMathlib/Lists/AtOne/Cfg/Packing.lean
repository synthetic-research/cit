import TranscendentalSyntaxMathlib.Lists.AtOne.Cappings
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Encoders

/-!
# The packing and the decoder on series, for one symbol

Paper III (Logic) at main 58454a2a: the packing and the decoder of Definition 7.9 (LOG-095) on
series, and Lemma 7.10 (LOG-096) (1) and (2) for series, for `R = {a}` with the sign `s`. The
packing goes into a symbol `b` with the sign `+`, and `nil` is the symbol of the empty list. A
size list is one number `n`, and `G_n` is the group of the permutations of `n` points.

* **The packing** of a list on `a` into `b` (`CfgCodes.packList`): with `t` the arguments of its
  `n` literals on `a` and `L` its other items, `(1/n!) ∑_ξ [L, b⁺(c_n(t ξ))]`, over the
  permutations `ξ` of the `n` positions (`CfgCodes.packFun`). Another order of the list, or a
  renaming of its variables, keeps it (`CfgCodes.packList_perm`, `CfgCodes.packList_map_rename`),
  so it is the packing of a configuration (`CfgCodes.pack`, `CfgCodes.pack_mk`), as the remark
  after Definition 7.9 says; the packing of a series is `pk(σ) = ∑_E σ(E) pk(E)`
  (`CfgCodes.packSeries`).
* **The decoder** `dec = ∑_n [b⁻(c_n(y)), a^s(y₁), …, a^s(yₙ)]` (`CfgCodes.decSeries`).
* **Cappings**: Lemma 5.42 (LOG-057) when each clause of `σ` has one literal on `A`. The
  execution `(σ + τ)_A` against clauses with one literal on `A` each is the sum, over the
  solvable cappings of a clause of `σ` by one of them, of the products of their weights
  (`Series.execution_add_caps₁`).
* **Lemma 7.10 (1), for series**: when `σ` has no literal on `b` and its literals on `a` have the
  sign `s`, `(pk(σ) + dec)_{b} = σ` (`CfgCodes.execution_packSeries_add_decSeries`). A clause of
  `pk(σ)` meets a clause of `dec` on its one literal on `b`, the codes unify only for equal
  sizes, and decoding `[L, b⁺(c_n(t ξ))]` gives back the clause, once for each `ξ`, with the
  weight `σ(E)/n!` (`CfgCodes.capping_pack_dec_iff`, `CfgCodes.tsum_packIndex_eq`).
* **Lemma 7.10 (2), for series**: when each clause of `τ` has one literal on `b`, with the sign
  `+`, and none on `a`, `pk((τ + dec)_{b}) = (τ + symm)_{b}`, with the symmetriser onto a copy
  `b'` of `b` (`CfgCodes.packSeries_execution_decSeries`).

`Lists/AtOne/Cfg/PackingMorphisms.lean` reads these as morphisms of `Prog`.

Package declarations used: `Series.execution_add_caps`, `Series.execution_add_caps_of_presents`,
`capLiteral`, `cappedClause`, `capping`, `flatMap_finRange_eq_flatten_ofFn`,
`item_rename_subst_of_vars`, `mem_capping_equations`, `mem_heads_of_mem_out`,
`mk_literalsOn_append_offList`, `mk_map_rename_of_injective`, `mk_resolvent_capping`,
`not_mem_offList`, `offList` (from `Lists/AtOne/Cappings.lean`);
`CfgCodes.eq_of_subst_singleCode_eq`, `CfgCodes.principal_singleCode`, `CfgCodes.singleCode`,
`CfgCodes.subst_singleCode` (from `Lists/AtOne/Cfg/Codes.lean`); `CfgCodes.symmSeries` (from
`Lists/AtOne/Cfg/Encoders.lean`); `CfgSeries`, `CfgSeries.single`, `CfgSeries.smul_apply`,
`CfgSeries.sum_apply`, `CfgSeries.toSeries`, `CfgSeries.tsum_apply` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgWires.unifier`, `CfgWires.unifier_apply`,
`CfgWires.unifier_apply_of_not_mem` (from `Lists/AtOne/Cfg/Wires.lean`); `isOn`, `literalsOn`,
`signedLiteral` (from `Lists/AtOne/Identity.lean`); `Series.single` (from
`Lists/AtOne/Scalars.lean`); `Programme`, `Programme.Presents`, `Programme.clause`,
`Programme.series`, `Programme.weight`, `Series`, `Series.execution`, `Configuration.heads`,
`Configuration.mk_out`, `Configuration.out` (from `Lists/AtOne/Series.lean`); `Configuration`,
`Configuration.mk`, `Configuration.mk_eq_mk`, `Configuration.mk_map_rename`,
`Configuration.mk_perm`, `Variant` (from `Lists/ConfigurationAlgebra/Configuration.lean`);
`Solvable`, `equations` (from `Lists/ConfigurationAlgebra/Matching.lean`); `Interaction` (from
`Lists/Families/Interaction.lean`).

Core declarations used: `Clause`, `FiniteUnification.Equation`, `FiniteUnification.FactorsThrough`,
`FiniteUnification.Principal`, `FiniteUnification.Solves`, `Interaction`, `Interaction.Solvable`,
`Interaction.equations`, `Interaction.resolvent`, `Interaction.solvable_iff_unifier`,
`Interaction.unifier`, `Interaction.unifier_principal`, `Item`, `Item.literal`, `Item.rename`,
`Item.subst`, `Item.term`, `Item.vars`, `Literal`, `Literal.arg`, `Literal.sign`, `Literal.subst`,
`Literal.subst_symbol`, `Literal.symbol`, `Programme`, `Sign`, `Sign.neg`, `Sign.pos`, `Term`,
`Term.pair`, `Term.rename`, `Term.subst`, `Term.symbol`, `Term.var`, `Term.vars`, `slot`,
`slot_inj`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification CategoryTheory Contraction.Logic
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

/-! ## The packing of a list -/

section PackingLists

variable {Sym : Type u} (nil : Sym)

/-- The literal `b⁺(c_n(t))` of a packing, with the code of one list (Definition 7.9). -/
def packItem (b : Sym) {n : ℕ} (t : Fin n → Term Sym) : Item Sym :=
  .literal ⟨.pos, b, singleCode nil t⟩

/-- **The packing of `n` arguments and other items** (Paper III at main 58454a2a, Definition 7.9,
LOG-095, for one symbol): `(1/n!) ∑_ξ [L, b⁺(c_n(t ξ))]`, over the permutations `ξ` of the `n`
arguments `t`. -/
noncomputable def packFun (b : Sym) {n : ℕ} (t : Fin n → Term Sym) (L : Clause Sym) :
    Series Sym :=
  fun D => (n.factorial : ℝ≥0∞)⁻¹ *
    ∑ ξ : Equiv.Perm (Fin n), Series.single (Configuration.mk (packItem nil b (t ∘ ξ) :: L)) 1 D

/-- Renaming the arguments by a bijection of their positions keeps the packing. -/
theorem packFun_comp_equiv (b : Sym) {n m : ℕ} (e : Fin n ≃ Fin m) (t : Fin m → Term Sym)
    (L : Clause Sym) : packFun nil b (t ∘ e) L = packFun nil b t L := by
  have hnm : n = m := by simpa using Fintype.card_congr e
  subst hnm
  funext D
  simp only [packFun]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun ξ => rfl

/-- Permuting the other items keeps the packing. -/
theorem packFun_perm (b : Sym) {n : ℕ} (t : Fin n → Term Sym) {L L' : Clause Sym}
    (h : L.Perm L') : packFun nil b t L = packFun nil b t L' := by
  funext D
  simp only [packFun, Configuration.mk_perm (h.cons _)]

/-- Renaming the variables by a bijection keeps the packing. -/
theorem packFun_rename (b : Sym) (σ : Equiv.Perm ℕ) {n : ℕ} (t : Fin n → Term Sym)
    (L : Clause Sym) :
    packFun nil b (fun j => (t j).rename σ) (L.map (Item.rename σ)) = packFun nil b t L := by
  funext D
  simp only [packFun]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have h : packItem nil b ((fun j => (t j).rename σ) ∘ ξ) :: L.map (Item.rename σ) =
      (packItem nil b (t ∘ ξ) :: L).map (Item.rename σ) := by
    simp only [List.map_cons]
    congr 1
    show _ = Item.literal ⟨.pos, b, (singleCode nil (t ∘ ξ)).subst fun y => .var (σ y)⟩
    rw [subst_singleCode]
    rfl
  rw [h, Configuration.mk_map_rename]

/-- The arguments of the literals on `a` of a list, in order. -/
noncomputable def argsAt (a : Sym) (K : Clause Sym) : List (Term Sym) :=
  (literalsOn ({a} : Set Sym) K).map Prod.snd

/-- **The packing of a list** on `a` into `b` (Paper III at main 58454a2a, Definition 7.9,
LOG-095, for `R = {a}`): with `t` the arguments of its `n` literals on `a` and `L` its other
items, `(1/n!) ∑_ξ [L, b⁺(c_n(t ξ))]`. -/
noncomputable def packList (a b : Sym) (K : Clause Sym) : Series Sym :=
  packFun nil b (argsAt a K).get (offList ({a} : Set Sym) K)

/-- Permuting a list keeps its packing. -/
theorem packList_perm (a b : Sym) {K K' : Clause Sym} (h : K.Perm K') :
    packList nil a b K = packList nil a b K' := by
  have hargs : (argsAt a K).Perm (argsAt a K') := (h.filterMap _).map _
  obtain ⟨π, hπ⟩ := exists_equiv_get_of_perm hargs
  have ht : (argsAt a K').get ∘ π = (argsAt a K).get := funext hπ
  rw [packList, packList, ← ht, packFun_comp_equiv]
  exact packFun_perm nil b _ (h.filter _)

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

/-- Renaming the variables of a list by a bijection keeps its packing. -/
theorem packList_map_rename (a b : Sym) (σ : Equiv.Perm ℕ) (K : Clause Sym) :
    packList nil a b (K.map (Item.rename σ)) = packList nil a b K := by
  have hargs : argsAt a (K.map (Item.rename σ)) = (argsAt a K).map (Term.rename σ) := by
    rw [argsAt, argsAt, literalsOn_map_rename, List.map_map, List.map_map]
    rfl
  have hlen : (argsAt a (K.map (Item.rename σ))).length = (argsAt a K).length := by
    rw [hargs, List.length_map]
  have ht : (argsAt a (K.map (Item.rename σ))).get =
      (fun j => ((argsAt a K).get j).rename σ) ∘ finCongr hlen := by
    funext j
    simp only [Function.comp_apply, finCongr_apply, List.get_eq_getElem, Fin.val_cast]
    simp only [hargs, List.getElem_map]
  rw [packList, ht, packFun_comp_equiv, offList_map_rename, packFun_rename]
  rfl

/-- **The packing of a configuration** on `a` into `b` (Paper III at main 58454a2a,
Definition 7.9, LOG-095, for `R = {a}`): the packing of any of its lists (`pack_mk`). -/
noncomputable def pack (a b : Sym) (E : Configuration Sym) : Series Sym :=
  packList nil a b E.out

/-- **The packing does not depend on the list** (Paper III at main 58454a2a, the remark after
Definition 7.9: "another order of the literals on each `a_i` only permutes `G_n`, and a renaming
gives variants, so `pk_R(E)` is well defined"). -/
theorem pack_mk (a b : Sym) (K : Clause Sym) :
    pack nil a b (Configuration.mk K) = packList nil a b K := by
  obtain ⟨σ, hσ⟩ := Configuration.mk_eq_mk.1 (Configuration.mk_out (Configuration.mk K))
  rw [pack, ← packList_map_rename nil a b σ, packList_perm nil a b hσ]

end PackingLists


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

/-! ## The decoder, and the packing of a series -/

section Decoding

variable {Sym : Type u} (nil : Sym)

/-- Renaming the variables of the code of one list renames its terms. -/
theorem rename_singleCode (f : ℕ → ℕ) {n : ℕ} (t : Fin n → Term Sym) :
    (singleCode nil t).rename f = singleCode nil fun j => (t j).rename f :=
  subst_singleCode nil _ t

/-- The clause with `n` literals of the decoder of `{a}` with the sign `s` (Paper III at main
58454a2a, Definition 7.9, LOG-095): `[b⁻(c_n(y)), a^s(y₁), …, a^s(yₙ)]`, with `y_j` the variable
`j`. -/
def decClause (b a : Sym) (s : Sign) (n : ℕ) : Clause Sym :=
  .literal ⟨.neg, b, singleCode nil fun j : Fin n => .var j⟩ ::
    List.ofFn fun j : Fin n => .literal ⟨s, a, .var j⟩

/-- **The decoder** `dec(R)` of `R = {a}` with the sign `s` (Paper III at main 58454a2a,
Definition 7.9, LOG-095): `dec = ∑_n [b⁻(c_n(y)), a^s(y₁), …, a^s(yₙ)]`, read in `Sym`. -/
noncomputable def decSeries (b a : Sym) (s : Sign) : CfgSeries Sym :=
  ∑' n : ℕ, CfgSeries.single (Configuration.mk (decClause nil b a s n)) 1

/-- The literal `b⁻(c_n(y))` of the decoder clause with `n` literals, as a cap on `{b}`. -/
def decCap (b : Sym) (n : ULift.{u} ℕ) : ({b} : Set Sym) × Term Sym :=
  (⟨b, Set.mem_singleton b⟩, singleCode nil fun j : Fin n.down => .var j)

/-- The other items of the decoder clause with `n` literals: `a^s(y₁), …, a^s(yₙ)`. -/
def decRest (a : Sym) (s : Sign) (n : ULift.{u} ℕ) : Clause Sym :=
  List.ofFn fun j : Fin n.down => .literal ⟨s, a, .var j⟩

/-- The decoder clauses, read as caps on `{b}`, present the decoder. -/
theorem presents_decSeries (b a : Sym) (s : Sign) :
    (⟨fun n => capLiteral ({b} : Set Sym) (fun _ => Sign.pos) (decCap nil b n) :: decRest a s n,
      fun _ => 1⟩ : Programme Sym (ULift.{u} ℕ)).Presents
      (CfgSeries.toSeries (decSeries nil b a s)) := by
  funext D
  rw [Programme.series_apply_eq_tsum]
  simp only [decSeries, CfgSeries.toSeries, CfgSeries.tsum_apply]
  exact Equiv.ulift.tsum_eq fun n : ℕ =>
    CfgSeries.single (Configuration.mk (decClause nil b a s n)) 1 D

/-- **The packing of a series** on `a` into `b` (Paper III at main 58454a2a, Definition 7.9,
LOG-095, for `R = {a}`): `pk(σ) = ∑_E σ(E) pk(E)`. -/
noncomputable def packSeries (a b : Sym) (σ : Series Sym) : Series Sym :=
  fun D => ∑' E, σ E * pack nil a b E D

/-- The indices of the programme that presents the packing of `σ`: a clause of `σ` and a
permutation of its arguments on `a`. -/
abbrev PackIndex (a : Sym) (σ : Series Sym) : Type u :=
  Σ E : {E : Configuration Sym // σ E ≠ 0}, Equiv.Perm (Fin (argsAt a E.1.out).length)

/-- The literal `b⁺(c_n(t ξ))` of the packing of a clause and a permutation, on `{b}`. -/
noncomputable def packHub (a b : Sym) {σ : Series Sym} (x : PackIndex a σ) :
    ({b} : Set Sym) × Term Sym :=
  (⟨b, Set.mem_singleton b⟩, singleCode nil ((argsAt a x.1.1.out).get ∘ x.2))

/-- The packed clauses, each with the weight `σ(E) / n!`, present the packing of `σ`. -/
theorem presents_packSeries (a b : Sym) (σ : Series Sym) :
    (⟨fun x : PackIndex a σ => signedLiteral ({b} : Set Sym) (fun _ => Sign.pos)
        (packHub nil a b x) :: offList {a} x.1.1.out,
      fun x => σ x.1.1 * ((argsAt a x.1.1.out).length.factorial : ℝ≥0∞)⁻¹⟩ :
      Programme Sym (PackIndex a σ)).Presents (packSeries nil a b σ) := by
  funext D
  rw [Programme.series_apply_eq_tsum, tsum_sigma']
  have hs : Function.support (fun E => σ E * pack nil a b E D) ⊆ {E | σ E ≠ 0} :=
    fun E hE => left_ne_zero_of_mul hE
  refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset hs)
  refine tsum_congr fun E => ?_
  simp only [pack, packList, packFun, tsum_fintype]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Series.single_apply_eq_mul, mul_assoc]
  rfl

/-- The injection `j ↦ slot 1 j` of the variables of the second instance. -/
theorem slot_one_injective {n : ℕ} : Function.Injective fun j : Fin n => slot 1 (j : ℕ) :=
  fun _ _ h => Fin.ext (slot_inj.1 h).2

/-- A variable of a renamed term is renamed. -/
theorem exists_eq_of_mem_vars_rename {f : ℕ → ℕ} {t : Term Sym} {y : ℕ}
    (hy : y ∈ (t.rename f).vars) : ∃ x, y = f x := by
  induction t with
  | var x => exact ⟨x, by simpa [Term.rename, Term.vars] using hy⟩
  | symbol a => simp [Term.rename, Term.vars] at hy
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.rename, Term.subst, Term.vars, List.mem_append] at hy ih₁ ih₂
    exact hy.elim ih₁ ih₂

/-- The unifier of a packed clause with the arguments `u` against the decoder clause of their
number: the variable `y_j` of the cap, renamed by its instance, gets `u_j`, renamed by the
first. -/
noncomputable def packUnifier {n : ℕ} (u : Fin n → Term Sym) : ℕ → Term Sym :=
  CfgWires.unifier (fun j => (u j).rename (slot 0)) (fun j : Fin n => slot 1 (j : ℕ))
    (Equiv.refl _)

/-- `packUnifier u` is a principal unifier of `c_n(u) ≐ c_n(y)`, renamed apart. -/
theorem principal_packUnifier {n : ℕ} (u : Fin n → Term Sym) :
    Principal [((singleCode nil u).rename (slot 0),
      (singleCode nil fun j : Fin n => .var j).rename (slot 1))] (packUnifier u) := by
  rw [rename_singleCode, rename_singleCode]
  refine principal_singleCode nil (fun j => (u j).rename (slot 0)) slot_one_injective ?_
  rintro i x hx ⟨j, rfl⟩
  obtain ⟨y, hy⟩ := exists_eq_of_mem_vars_rename hx
  exact absurd (slot_inj.1 hy).1 (by decide)

/-- The residual of a packed clause `[b⁺(c_n(u)), K]` against the decoder clause with `n`
literals, under `packUnifier u`: `[K, a^s(u₁), …, a^s(uₙ)]`, renamed by the first instance. -/
theorem resid_packUnifier {n : ℕ} (u : Fin n → Term Sym) (K : Clause Sym) (a : Sym) (s : Sign) :
    K.map (fun x => (x.rename (slot 0)).subst (packUnifier u)) ++
      (List.ofFn fun j : Fin n => (Item.literal ⟨s, a, .var j⟩ : Item Sym)).map
        (fun x => (x.rename (slot 1)).subst (packUnifier u)) =
    (K ++ List.ofFn fun j => Item.literal ⟨s, a, u j⟩).map (Item.rename (slot 0)) := by
  rw [List.map_append, List.map_ofFn, List.map_ofFn]
  congr 1
  · refine List.map_congr_left fun x _ => item_rename_subst_of_vars fun y _ => ?_
    exact CfgWires.unifier_apply_of_not_mem _ fun ⟨j, hj⟩ => by
      have := (slot_inj.1 hj).1
      omega
  · congr 1
    funext j
    show Item.literal ⟨s, a, packUnifier u (slot 1 j)⟩ =
      Item.literal ⟨s, a, (u j).rename (slot 0)⟩
    rw [packUnifier, CfgWires.unifier_apply slot_one_injective]
    rfl

/-- A configuration whose literals on `a` have the sign `s` is that of its other items and of
the literals `a^s` of its arguments on `a`, in any order. -/
theorem mk_offList_append_ofFn (a : Sym) (s : Sign) {E : Configuration Sym}
    (hE : ∀ p ∈ E.heads, p.2 = a → p.1 = s) (ξ : Equiv.Perm (Fin (argsAt a E.out).length)) :
    Configuration.mk (offList {a} E.out ++
      List.ofFn fun j => (.literal ⟨s, a, (argsAt a E.out).get (ξ j)⟩ : Item Sym)) = E := by
  have hlits : (literalsOn ({a} : Set Sym) E.out).map (signedLiteral ({a} : Set Sym) fun _ => s) =
      List.ofFn fun j => (.literal ⟨s, a, (argsAt a E.out).get j⟩ : Item Sym) := by
    refine List.ext_getElem (by simp [argsAt]) fun k h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem, argsAt]
    generalize (literalsOn ({a} : Set Sym) E.out)[k]'(by simpa using h₁) = q
    obtain ⟨⟨c, hc⟩, t⟩ := q
    obtain rfl : c = a := hc
    rfl
  have hperm : (offList {a} E.out ++
      List.ofFn fun j => (.literal ⟨s, a, (argsAt a E.out).get (ξ j)⟩ : Item Sym)).Perm
      ((literalsOn ({a} : Set Sym) E.out).map (signedLiteral ({a} : Set Sym) fun _ => s) ++
        offList {a} E.out) := by
    rw [hlits]
    exact ((Equiv.Perm.ofFn_comp_perm ξ fun j =>
      (Item.literal ⟨s, a, (argsAt a E.out).get j⟩ : Item Sym)).append_left _).trans
      List.perm_append_comm
  rw [Configuration.mk_perm hperm]
  exact mk_literalsOn_append_offList (fun _ => s) fun p hp hpa => hE p hp hpa

end Decoding

/-! ## Decoding a packing -/

section DecodePack

variable {Sym : Type u} (nil : Sym)

/-- The cappings of a packed clause by the decoder clauses: the clause `E` with the permutation
`ξ` and the decoder clause with `m` literals cap each other, with the residual `D`, exactly when
`m` is the number of arguments of `E` on `a` and `D = E`. -/
theorem capping_pack_dec_iff [DecidableEq Sym] {a b : Sym} (s : Sign) {σ : Series Sym}
    (hσ : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 = a → p.1 = s) (x : PackIndex a σ × ULift.{u} ℕ)
    (D : Configuration Sym) :
    ((decCap nil b x.2).1 = (packHub nil a b x.1).1 ∧
        (capping₁ (packHub nil a b) x.1 x.2).Solvable
          (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun x => [packHub nil a b x])
            (fun x : PackIndex a σ => offList {a} x.1.1.out) (decCap nil b) (decRest a s)) ∧
        Configuration.mk ((capping₁ (packHub nil a b) x.1 x.2).resolvent
          (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun x => [packHub nil a b x])
            (fun x : PackIndex a σ => offList {a} x.1.1.out) (decCap nil b) (decRest a s))) = D) ↔
      x.2.down = (argsAt a x.1.1.1.out).length ∧ x.1.1.1 = D := by
  obtain ⟨⟨⟨E, hE⟩, ξ⟩, ⟨m⟩⟩ := x
  have hres : m = (argsAt a E.out).length →
      (capping₁ (packHub nil a b) ⟨⟨E, hE⟩, ξ⟩ ⟨m⟩).Solvable
          (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun x => [packHub nil a b x])
            (fun x : PackIndex a σ => offList {a} x.1.1.out) (decCap nil b) (decRest a s)) ∧
        Configuration.mk ((capping₁ (packHub nil a b) ⟨⟨E, hE⟩, ξ⟩ ⟨m⟩).resolvent
          (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun x => [packHub nil a b x])
            (fun x : PackIndex a σ => offList {a} x.1.1.out) (decCap nil b)
            (decRest a s))) = E := by
    rintro rfl
    have hμ := principal_packUnifier nil ((argsAt a E.out).get ∘ ξ)
    refine ⟨(solvable_capping₁_iff _ _).2 ⟨_, hμ.1 _ (List.mem_singleton_self _)⟩, ?_⟩
    rw [mk_resolvent_capping₁ _ _ hμ]
    simp only [decRest]
    rw [resid_packUnifier, mk_map_rename_of_injective (fun _ _ h => (slot_inj.1 h).2)]
    exact mk_offList_append_ofFn a s (hσ E hE) ξ
  constructor
  · rintro ⟨-, hsolv, hD⟩
    obtain ⟨μ, hμ⟩ := (solvable_capping₁_iff _ _).1 hsolv
    simp only [capEquation, packHub, decCap] at hμ
    rw [rename_singleCode, rename_singleCode] at hμ
    have hm : (argsAt a E.out).length = m := eq_of_subst_singleCode_eq nil hμ
    exact ⟨hm.symm, (hres hm.symm).2.symm.trans hD⟩
  · rintro ⟨hm, rfl⟩
    exact ⟨rfl, hres hm⟩

/-- Summing the weights `σ(E) / n!` of the packed clauses of `D` over their permutations gives
`σ(D)`. -/
theorem tsum_packIndex_eq {a : Sym} (σ : Series Sym) (D : Configuration Sym) :
    ∑' x : {x : PackIndex a σ × ULift.{u} ℕ //
        x.2.down = (argsAt a x.1.1.1.out).length ∧ x.1.1.1 = D},
      σ x.1.1.1.1 * ((argsAt a x.1.1.1.1.out).length.factorial : ℝ≥0∞)⁻¹ * 1 = σ D := by
  classical
  set S : Set (PackIndex a σ × ULift.{u} ℕ) :=
    {x | x.2.down = (argsAt a x.1.1.1.out).length ∧ x.1.1.1 = D} with hS
  set g : PackIndex a σ × ULift.{u} ℕ → ℝ≥0∞ :=
    fun y => σ y.1.1.1 * ((argsAt a y.1.1.1.out).length.factorial : ℝ≥0∞)⁻¹ * 1 with hg
  rw [show (∑' x : {x : PackIndex a σ × ULift.{u} ℕ //
        x.2.down = (argsAt a x.1.1.1.out).length ∧ x.1.1.1 = D},
      σ x.1.1.1.1 * ((argsAt a x.1.1.1.1.out).length.factorial : ℝ≥0∞)⁻¹ * 1) =
      ∑' x : S, g x from rfl, tsum_subtype S g, tsum_prod', tsum_sigma']
  have hE : ∀ E : {E : Configuration Sym // σ E ≠ 0},
      (∑' (ξ : Equiv.Perm (Fin (argsAt a E.1.out).length)) (m : ULift.{u} ℕ),
        S.indicator g (⟨E, ξ⟩, m)) = if E.1 = D then σ E.1 else 0 := by
    intro E
    have hm : ∀ ξ : Equiv.Perm (Fin (argsAt a E.1.out).length),
        (∑' m : ULift.{u} ℕ, S.indicator g (⟨E, ξ⟩, m)) =
          if E.1 = D then σ E.1 * ((argsAt a E.1.out).length.factorial : ℝ≥0∞)⁻¹ else 0 := by
      intro ξ
      rw [tsum_eq_single ⟨(argsAt a E.1.out).length⟩ fun m hm => ?_]
      · by_cases h : E.1 = D
        · rw [Set.indicator_of_mem (show ((⟨E, ξ⟩, ⟨(argsAt a E.1.out).length⟩) :
            PackIndex a σ × ULift.{u} ℕ) ∈ S from by exact ⟨rfl, h⟩), ite_eq_left h]
          simp only [hg, mul_one]
        · rw [Set.indicator_of_notMem (show ((⟨E, ξ⟩, ⟨(argsAt a E.1.out).length⟩) :
            PackIndex a σ × ULift.{u} ℕ) ∉ S from fun hx => h hx.2), ite_eq_right h]
      · exact Set.indicator_of_notMem (show ((⟨E, ξ⟩, m) : PackIndex a σ × ULift.{u} ℕ) ∉ S from
          fun hx => hm (ULift.ext hx.1)) _
    rw [tsum_congr hm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    split_ifs with h
    · rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast
        (argsAt a E.1.out).length.factorial_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
    · rw [mul_zero]
  rw [tsum_congr hE]
  by_cases hD : σ D = 0
  · rw [hD]
    exact tsum_eq_zero_iff.2 fun E => by split_ifs with h <;> [rw [h, hD]; rfl]
  · rw [tsum_eq_single ⟨D, hD⟩ fun E hE => ite_eq_right fun h => hE (Subtype.ext h),
      ite_eq_left rfl]

/-- **Lemma 7.10 (1), for series** (Paper III at main 58454a2a, LOG-096, for `R = {a}`):
decoding the packing of `σ` gives `σ` back, `(pk(σ) + dec)_{b} = σ`, when the literals of `σ`
on `a` have the sign `s` and `σ` has no literal on `b`. -/
theorem execution_packSeries_add_decSeries [DecidableEq Sym] {a b : Sym} (s : Sign) (hab : a ≠ b)
    {σ : Series Sym} (hσb : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ≠ b)
    (hσa : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 = a → p.1 = s) :
    (packSeries nil a b σ + CfgSeries.toSeries (decSeries nil b a s)).execution {b} = σ := by
  funext D
  rw [Series.execution_add_caps₁ (presents_packSeries nil a b σ) (presents_decSeries nil b a s)
    (fun x l hl hb => hσb x.1.1 x.1.2 _ (mem_heads_of_mem_out _ (List.mem_filter.1 hl).1) hb)
    (fun n l hl hb => ?_) D]
  · exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun x =>
      capping_pack_dec_iff nil s hσa x D)
      (fun x => σ x.1.1.1.1 * ((argsAt a x.1.1.1.1.out).length.factorial : ℝ≥0∞)⁻¹ * 1)).trans
      (tsum_packIndex_eq σ D)
  · simp only [decRest, List.mem_ofFn] at hl
    obtain ⟨j, hj⟩ := hl
    cases hj
    exact hab hb

end DecodePack


/-! ## Packing lists with their literals on `a` at the end -/

section PackingAppend

variable {Sym : Type u} (nil : Sym)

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

/-- A list with no literal on `a` keeps all its items off `a`. -/
theorem offList_eq_self {a : Sym} {K : Clause Sym} (hK : ∀ l, Item.literal l ∈ K → l.symbol ≠ a) :
    offList {a} K = K := by
  refine List.filter_eq_self.2 fun x hx => ?_
  cases x with
  | term t => rfl
  | literal l => simpa [isOn] using hK l hx

/-- The literals `a^s(u₁), …, a^s(uₙ)` have no item off `a`. -/
theorem offList_ofFn (a : Sym) (s : Sign) {n : ℕ} (u : Fin n → Term Sym) :
    offList {a} (List.ofFn fun j => (.literal ⟨s, a, u j⟩ : Item Sym)) = [] := by
  refine List.filter_eq_nil_iff.2 fun x hx => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  simp [isOn]

/-- **Packing a list** whose literals on `a` are `a^s(u₁), …, a^s(uₙ)`, after the other items
`K`: `(1/n!) ∑_ξ [K, b⁺(c_n(u ξ))]`. -/
theorem packList_append_ofFn (a b : Sym) (s : Sign) {K : Clause Sym}
    (hK : ∀ l, Item.literal l ∈ K → l.symbol ≠ a) {n : ℕ} (u : Fin n → Term Sym) :
    packList nil a b (K ++ List.ofFn fun j => .literal ⟨s, a, u j⟩) = packFun nil b u K := by
  have hargs : argsAt a (K ++ List.ofFn fun j => .literal ⟨s, a, u j⟩) = List.ofFn u := by
    rw [argsAt, literalsOn, List.filterMap_append, List.map_append]
    rw [← literalsOn, ← argsAt, ← literalsOn, ← argsAt, argsAt_eq_nil hK, argsAt_ofFn,
      List.nil_append]
  have hoff : offList {a} (K ++ List.ofFn fun j => .literal ⟨s, a, u j⟩) = K := by
    rw [offList, List.filter_append, ← offList, ← offList, offList_eq_self hK, offList_ofFn,
      List.append_nil]
  rw [packList, hoff]
  have hlen : (argsAt a (K ++ List.ofFn fun j => .literal ⟨s, a, u j⟩)).length = n := by
    rw [hargs, List.length_ofFn]
  have hget : (argsAt a (K ++ List.ofFn fun j => .literal ⟨s, a, u j⟩)).get =
      u ∘ finCongr hlen := by
    funext j
    simp only [Function.comp_apply, finCongr_apply, List.get_eq_getElem]
    simp only [hargs, List.getElem_ofFn]
    rfl
  rw [hget, packFun_comp_equiv]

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

end PackingAppend

/-! ## Packing a decoding -/

section PackDecode

variable {Sym : Type u} (nil : Sym)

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

/-- The literal `b⁻(c_m(y))` of the clause `(m, ξ)` of the symmetriser, as a cap on `{b}`. -/
def symmCap (b : Sym) (y : ULift.{u} (Σ m : ℕ, Equiv.Perm (Fin m))) :
    ({b} : Set Sym) × Term Sym :=
  (⟨b, Set.mem_singleton b⟩, singleCode nil fun j : Fin y.down.1 => .var j)

/-- The other item of the clause `(m, ξ)` of the symmetriser: `b'⁺(c_m(y ξ))`. -/
def symmRest (b' : Sym) (y : ULift.{u} (Σ m : ℕ, Equiv.Perm (Fin m))) : Clause Sym :=
  [.literal ⟨.pos, b', singleCode nil fun j : Fin y.down.1 => .var (y.down.2 j)⟩]

/-- The clauses of the symmetriser, read as caps on `{b}` with the weights `1/m!`, present it. -/
theorem presents_symmSeries (b b' : Sym) :
    (⟨fun y => capLiteral ({b} : Set Sym) (fun _ => Sign.pos) (symmCap nil b y) ::
        symmRest nil b' y,
      fun y => (y.down.1.factorial : ℝ≥0∞)⁻¹⟩ :
      Programme Sym (ULift.{u} (Σ m : ℕ, Equiv.Perm (Fin m)))).Presents
      (CfgSeries.toSeries (symmSeries nil b b')) := by
  funext G
  rw [Programme.series_apply_eq_tsum]
  rw [← Equiv.ulift.symm.tsum_eq, tsum_sigma']
  simp only [symmSeries, CfgSeries.toSeries, CfgSeries.tsum_apply, CfgSeries.smul_apply,
    CfgSeries.sum_apply, tsum_fintype]
  refine tsum_congr fun m => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Series.single_apply_eq_mul]
  rfl

/-- Two cappings of a clause of `τ`, by the decoder clause with `m` literals and by the clause
`(m, ξ)` of the symmetriser, have the same equation. -/
theorem capEquation_symmCap {b : Sym} (q : ({b} : Set Sym) × Term Sym) (m : ℕ)
    (ξ : Equiv.Perm (Fin m)) :
    capEquation q (symmCap nil b ⟨⟨m, ξ⟩⟩) = capEquation q (decCap nil b ⟨m⟩) :=
  rfl

end PackDecode

/-! ## Lemma 7.10 (2), for series -/

section PackDecodeSeries

variable {Sym : Type u} (nil : Sym)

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

/-- The substitution that a principal unifier of the equation of a clause of `τ` against the
decoder clause with `m` literals gives, chosen once for all. -/
noncomputable def hubUnifier {b : Sym} (q : ({b} : Set Sym) × Term Sym) (m : ℕ) :
    ℕ → Term Sym :=
  @Classical.epsilon (ℕ → Term Sym) ⟨fun n => .var n⟩ fun μ =>
    Principal [capEquation q (decCap nil b ⟨m⟩)] μ

/-- The chosen substitution is a principal unifier, when there is one. -/
theorem principal_hubUnifier {b : Sym} {q : ({b} : Set Sym) × Term Sym} {m : ℕ}
    (h : ∃ μ, Principal [capEquation q (decCap nil b ⟨m⟩)] μ) :
    Principal [capEquation q (decCap nil b ⟨m⟩)] (hubUnifier nil q m) :=
  Classical.epsilon_spec h

/-- The other items of a clause of `τ`, renamed by the first instance, under the chosen
unifier. -/
noncomputable def hubRest {b : Sym} (q : ({b} : Set Sym) × Term Sym) (K : Clause Sym) (m : ℕ) :
    Clause Sym :=
  K.map fun x => (x.rename (slot 0)).subst (hubUnifier nil q m)

/-- The packed clause `[K, b'⁺(c_m(w ξ))]` of a decoding, with `w_j` the term that the chosen
unifier gives the variable `y_j` of the decoder clause. -/
noncomputable def hubPacked {b : Sym} (b' : Sym) (q : ({b} : Set Sym) × Term Sym)
    (K : Clause Sym) (m : ℕ) (ξ : Equiv.Perm (Fin m)) : Configuration Sym :=
  Configuration.mk (packItem nil b' ((fun j : Fin m => hubUnifier nil q m (slot 1 j)) ∘ ξ) ::
    hubRest nil q K m)

/-- The cappings of a clause of `τ` by the clause `(m, ξ)` of the symmetriser and by the decoder
clause with `m` literals have one equation, so they are solvable together. -/
theorem solvable_symm_iff_dec {b : Sym} (b' a : Sym) (s : Sign) {τ : Series Sym}
    (hτ1 : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (F : {F : Configuration Sym // τ F ≠ 0}) (m : ℕ) (ξ : Equiv.Perm (Fin m)) :
    (capping₁ (oneHub hτ1) F (⟨⟨m, ξ⟩⟩ : ULift.{u} (Σ m : ℕ, Equiv.Perm (Fin m)))).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (symmCap nil b)
          (symmRest nil b')) ↔
      (capping₁ (oneHub hτ1) F (⟨m⟩ : ULift.{u} ℕ)).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest a s)) := by
  rw [solvable_capping₁_iff, solvable_capping₁_iff]
  rfl

/-- The residual of a clause of `τ` against the clause `(m, ξ)` of the symmetriser is the packed
clause `[K, b'⁺(c_m(w ξ))]`, under the chosen unifier. -/
theorem mk_resolvent_symm [DecidableEq Sym] {b : Sym} (b' a : Sym) (s : Sign) {τ : Series Sym}
    (hτ1 : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (F : {F : Configuration Sym // τ F ≠ 0}) (m : ℕ) (ξ : Equiv.Perm (Fin m))
    (h : (capping₁ (oneHub hτ1) F (⟨m⟩ : ULift.{u} ℕ)).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest a s))) :
    Configuration.mk ((capping₁ (oneHub hτ1) F
        (⟨⟨m, ξ⟩⟩ : ULift.{u} (Σ m : ℕ, Equiv.Perm (Fin m)))).resolvent
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (symmCap nil b)
          (symmRest nil b'))) =
      hubPacked nil b' (oneHub hτ1 F) (offList {b} F.1.out) m ξ := by
  have hμ := principal_hubUnifier nil (exists_principal_of_solvable₁ h)
  rw [mk_resolvent_capping₁ (c := symmCap nil b) (C := symmRest nil b') F ⟨⟨m, ξ⟩⟩ hμ]
  rw [hubPacked, hubRest]
  refine Configuration.mk_perm (List.Perm.trans ?_ (List.perm_append_singleton _ _))
  refine List.Perm.of_eq (congrArg _ ?_)
  simp only [symmRest, List.map_cons, List.map_nil]
  congr 1
  show Item.literal ⟨.pos, b', ((singleCode nil fun j : Fin m => .var (ξ j)).rename
    (slot 1)).subst _⟩ = _
  rw [rename_singleCode, subst_singleCode]
  rfl

/-- The packing into `b'` of the residual of a clause of `τ` against the decoder clause with `m`
literals: `(1/m!) ∑_ξ [K, b'⁺(c_m(w ξ))]`, under the chosen unifier. -/
theorem pack_resolvent_dec [DecidableEq Sym] {a b : Sym} (b' : Sym) (s : Sign) {τ : Series Sym}
    (hτ1 : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (hnoa : ∀ F, τ F ≠ 0 → ∀ p ∈ F.heads, p.2 ≠ a)
    (F : {F : Configuration Sym // τ F ≠ 0}) (m : ℕ)
    (h : (capping₁ (oneHub hτ1) F (⟨m⟩ : ULift.{u} ℕ)).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest a s))) :
    pack nil a b' (Configuration.mk ((capping₁ (oneHub hτ1) F (⟨m⟩ : ULift.{u} ℕ)).resolvent
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest a s)))) =
      packFun nil b' (fun j : Fin m => hubUnifier nil (oneHub hτ1 F) m (slot 1 j))
        (hubRest nil (oneHub hτ1 F) (offList {b} F.1.out) m) := by
  have hμ := principal_hubUnifier nil (exists_principal_of_solvable₁ h)
  rw [mk_resolvent_capping₁ (c := decCap nil b) (C := decRest a s) F ⟨m⟩ hμ, pack_mk]
  have hl : (decRest a s (⟨m⟩ : ULift.{u} ℕ)).map
      (fun x => (x.rename (slot 1)).subst (hubUnifier nil (oneHub hτ1 F) m)) =
      List.ofFn fun j : Fin m =>
        (.literal ⟨s, a, hubUnifier nil (oneHub hτ1 F) m (slot 1 j)⟩ : Item Sym) := by
    rw [decRest, List.map_ofFn]
    rfl
  rw [hl, ← hubRest]
  refine packList_append_ofFn nil a b' s (fun l hl => ?_) _
  obtain ⟨l', hl', hsym⟩ := exists_of_literal_mem_map hl
  rw [← hsym]
  exact hnoa F.1 F.2 _ (mem_heads_of_mem_out _ (List.mem_filter.1 hl').1)

/-- **Lemma 7.10 (2), for series** (Paper III at main 58454a2a, LOG-096, for `R = {a}`): when each
clause of `τ` has one literal on `b`, with the sign `+`, and none on `a`, packing the decoding
of `τ` into `b'` is executing `τ` with the symmetriser onto `b'`:
`pk((τ + dec)_{b}) = (τ + symm)_{b}`. -/
theorem packSeries_execution_decSeries [DecidableEq Sym] {a b b' : Sym} (s : Sign) (hab : a ≠ b)
    (hbb' : b' ≠ b) {τ : Series Sym}
    (hτ1 : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (hτ : ∀ F, τ F ≠ 0 → ∀ p ∈ F.heads, (p.2 = b → p.1 = .pos) ∧ p.2 ≠ a) :
    packSeries nil a b' ((τ + CfgSeries.toSeries (decSeries nil b a s)).execution {b}) =
      (τ + CfgSeries.toSeries (symmSeries nil b b')).execution {b} := by
  classical
  have hpos : ∀ F, τ F ≠ 0 → ∀ p ∈ F.heads, p.2 ∈ ({b} : Set Sym) → p.1 = .pos :=
    fun F hF p hp hb => (hτ F hF p hp).1 hb
  have hnoa : ∀ F, τ F ≠ 0 → ∀ p ∈ F.heads, p.2 ≠ a := fun F hF p hp => (hτ F hF p hp).2
  have hB : ∀ (F : {F : Configuration Sym // τ F ≠ 0}) l,
      Item.literal l ∈ offList {b} F.1.out → l.symbol ∉ ({b} : Set Sym) :=
    fun _ _ hl => not_mem_offList hl
  have hCdec : ∀ (n : ULift.{u} ℕ) l, Item.literal l ∈ decRest a s n →
      l.symbol ∉ ({b} : Set Sym) := by
    intro n l hl hb
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 hl
    cases hj
    exact hab hb
  have hCsymm : ∀ (y : ULift.{u} (Σ m : ℕ, Equiv.Perm (Fin m))) l,
      Item.literal l ∈ symmRest nil b' y → l.symbol ∉ ({b} : Set Sym) := by
    intro y l hl hb
    rw [symmRest, List.mem_singleton] at hl
    cases hl
    exact hbb' hb
  funext G
  -- the right side: the clauses of `τ` against those of the symmetriser
  rw [Series.execution_add_caps₁ (presents_oneHub hτ1 hpos) (presents_symmSeries nil b b') hB
    hCsymm G]
  -- the left side: the packing of the clauses of `τ` against those of the decoder
  show ∑' D, (τ + CfgSeries.toSeries (decSeries nil b a s)).execution {b} D *
    pack nil a b' D G = _
  simp_rw [Series.execution_add_caps₁ (presents_oneHub hτ1 hpos) (presents_decSeries nil b a s)
    hB hCdec]
  rw [tsum_mul_fiber _ _ _ (fun x : {F : Configuration Sym // τ F ≠ 0} × ULift.{u} ℕ =>
    τ x.1.1 * 1) (fun D => pack nil a b' D G)]
  -- the contribution of a clause of `τ` and a size, on both sides
  let T : {F : Configuration Sym // τ F ≠ 0} → ℕ → ℝ≥0∞ := fun F m =>
    if (capping₁ (oneHub hτ1) F (⟨m⟩ : ULift.{u} ℕ)).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest a s)) then
      τ F.1 * ((m.factorial : ℝ≥0∞)⁻¹ * ∑ ξ : Equiv.Perm (Fin m),
        Series.single (hubPacked nil b' (oneHub hτ1 F) (offList {b} F.1.out) m ξ) 1 G)
    else 0
  have hL : ∀ (F : {F : Configuration Sym // τ F ≠ 0}) (m : ℕ),
      (if (decCap nil b ⟨m⟩).1 = (oneHub hτ1 F).1 ∧
          (capping₁ (oneHub hτ1) F (⟨m⟩ : ULift.{u} ℕ)).Solvable
            (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
              (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
              (decRest a s))
        then τ F.1 * 1 * pack nil a b' (Configuration.mk ((capping₁ (oneHub hτ1) F
          (⟨m⟩ : ULift.{u} ℕ)).resolvent (cappedClause ({b} : Set Sym) (fun _ => Sign.pos)
            (fun F => [oneHub hτ1 F]) (fun F : {F : Configuration Sym // τ F ≠ 0} =>
              offList {b} F.1.out) (decCap nil b) (decRest a s)))) G
        else 0) = T F m := by
    intro F m
    simp only [show (decCap nil b ⟨m⟩).1 = (oneHub hτ1 F).1 from Subsingleton.elim _ _,
      true_and]
    by_cases hs : (capping₁ (oneHub hτ1) F (⟨m⟩ : ULift.{u} ℕ)).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest a s))
    · rw [ite_eq_left hs, pack_resolvent_dec nil b' s hτ1 hnoa F m hs, mul_one]
      simp only [T, ite_eq_left hs, packFun, hubPacked]
    · rw [ite_eq_right hs]
      simp only [T, ite_eq_right hs]
  have hR : ∀ (F : {F : Configuration Sym // τ F ≠ 0}) (m : ℕ),
      (∑' ξ : Equiv.Perm (Fin m),
        if (symmCap nil b ⟨⟨m, ξ⟩⟩).1 = (oneHub hτ1 F).1 ∧
            (capping₁ (oneHub hτ1) F
              (⟨⟨m, ξ⟩⟩ : ULift.{u} (Σ m : ℕ, Equiv.Perm (Fin m)))).Solvable
              (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
                (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
                (symmCap nil b) (symmRest nil b')) ∧
            Configuration.mk ((capping₁ (oneHub hτ1) F
              (⟨⟨m, ξ⟩⟩ : ULift.{u} (Σ m : ℕ, Equiv.Perm (Fin m)))).resolvent
              (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
                (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
                (symmCap nil b) (symmRest nil b'))) = G
          then τ F.1 * (m.factorial : ℝ≥0∞)⁻¹ else 0) = T F m := by
    intro F m
    simp only [show ∀ ξ : Equiv.Perm (Fin m), (symmCap nil b ⟨⟨m, ξ⟩⟩).1 = (oneHub hτ1 F).1 from
      fun _ => Subsingleton.elim _ _, true_and]
    by_cases hs : (capping₁ (oneHub hτ1) F (⟨m⟩ : ULift.{u} ℕ)).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest a s))
    · simp only [T, ite_eq_left hs, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [mk_resolvent_symm nil b' a s hτ1 F m ξ hs]
      simp only [(solvable_symm_iff_dec nil b' a s hτ1 F m ξ).2 hs, true_and, Series.single]
      by_cases hG : hubPacked nil b' (oneHub hτ1 F) (offList {b} F.1.out) m ξ = G
      · rw [ite_eq_left hG, ite_eq_left hG.symm, mul_one]
      · rw [ite_eq_right hG, ite_eq_right (Ne.symm hG), mul_zero, mul_zero]
    · simp only [T, ite_eq_right hs]
      exact tsum_eq_zero_iff.2 fun ξ =>
        ite_eq_right fun h => hs ((solvable_symm_iff_dec nil b' a s hτ1 F m ξ).1 h.1)
  rw [tsum_subtype_eq_ite _ (fun x : {F : Configuration Sym // τ F ≠ 0} × ULift.{u} ℕ =>
      τ x.1.1 * 1 * pack nil a b' (Configuration.mk ((capping₁ (oneHub hτ1) x.1 x.2).resolvent
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest a s)))) G),
    tsum_subtype_eq_ite _ (fun x : {F : Configuration Sym // τ F ≠ 0} ×
      ULift.{u} (Σ m : ℕ, Equiv.Perm (Fin m)) => τ x.1.1 * (x.2.down.1.factorial : ℝ≥0∞)⁻¹),
    tsum_prod', tsum_prod']
  refine tsum_congr fun F => ?_
  rw [← Equiv.ulift.symm.tsum_eq, ← Equiv.ulift.symm.tsum_eq, tsum_sigma']
  exact tsum_congr fun m => (hL F m).trans (hR F m).symm

end PackDecodeSeries

end CfgCodes

end Contraction.AtOne
