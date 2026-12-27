import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ConfigurationHiddenParameters
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.LabelledContractionSystem

/-!
# Hidden parameters as a weight of contraction

Paper II (Algebra) at main 53df42cb, Section 6.2, *Grounding*, the paragraph *Hidden parameters
as a weight of contraction*: the contraction system `Confs_q`, which has the labelled
configurations, transports and products of stellar resolution and the contraction
`C ⋆_q N := q^{hid(C, N)} C ⋆ N` for a solvable matching `N`, with `0^0 := 1`, and `0` otherwise;
and the first sentence of Theorem 6.14(1) (ALG-155), *Counting hidden parameters*: `Confs_q`
satisfies (C1)-(C4), and (U) exactly when `q = 0` or `q = 1`. The identity of Theorem 6.14(1) is
`PlacedLabelledConfiguration.hiddenCount_union` (`ConfigurationHiddenParameters.lean`). Items (2)
and (3) of the theorem are not proved here.

**Reading.** `Confs_q` is `hiddenWeightSystem k Symbol Pos q`. It is built from stellar
resolution's system `labelledSystem` (`LabelledContractionSystem.lean`), whose contraction `C ⋆ N`
is one labelled configuration with coefficient `1`, or `0` (`optionSingle`), by multiplying the
contraction by `q ^ hid(C, N)`, with `hid` read by `PlacedLabelledConfiguration.hiddenCount`.
Lean's `q ^ 0 = 1` gives the paper's `0^0 := 1`. A list *labelled by itself* is
`PlacedLabelledConfiguration.ofList`: the label at each of its positions is its item there.

**Equality kinds.** (C2)-(C4) are equalities of finite formal combinations of labelled
configurations, `Finsupp`s, as in Definition 3.1 (`LinearContractionSystem`).

**Domain.** The "only if" of (U) needs two positions in `Pos` and a symbol, for the example of the
paper's proof. (C1)-(C4) and the "if" of (U) hold for every `Pos` and every set of symbols.

**Proof route.** The paper's: a transport keeps `hid`, which gives (C1) and (C2); (C3) follows
from `hid(C C', N) = hid(C, N)`, and (C4) from `hid(C, ∅) = 0` and the identity, each with the
same axiom of stellar resolution. A contraction is `0` or `q^{hid}` times one configuration, which
gives (U) for `q = 0` and `q = 1`. For other `q`, the contraction of `[a⁺(x), a⁻(y)]`, labelled by
itself, along its pair is `q` times one configuration, with the one hidden parameter `y`.

* `PlacedLabelledConfiguration.ofList` and `label_ofList`: a list labelled by itself.
* `hiddenWeightSystem`, `hiddenWeightSystem_contract` and `hiddenWeightSystem_mul`: **`Confs_q`**.
* `hiddenWeightSystem_typesKept`, `hiddenWeightSystem_natural`, `hiddenWeightSystem_local` and
  `hiddenWeightSystem_staged`: (C1)-(C4).
* `hiddenWeightSystem_unitary_of`: (U) for `q = 0` and `q = 1`.
* `PlacedList.complementaryPair`, `item_complementaryPair_left`, `item_complementaryPair_right`,
  `arg_complementaryPair_subst`, `solves_complementaryPair_iff`, `pairUnifier`,
  `principal_pairUnifier` and `hiddenCountWith_complementaryPair`: the example
  `[f^s(x₀), f^{s̄}(x₁)]` and its one hidden parameter.
* `PlacedLabelledConfiguration.pairSupport_subset_complementaryPair`,
  `hiddenCount_ofList_complementaryPair` and `contract_ofList_complementaryPair_isSome`, and
  `hiddenWeightSystem_isMatching_complementaryPair`: the example, labelled by itself.
* `hiddenWeightSystem_unitary_iff`: **(U) exactly when `q = 0` or `q = 1`**.
* `hiddenWeightSystem_axioms`: **the first sentence of Theorem 6.14(1)**.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`PlacedLabelledConfiguration.hiddenCount`, `hiddenCount_smul`, `hiddenCount_mul`,
`hiddenCount_empty` and `hiddenCount_union`; `PlacedConfiguration.hiddenCount_mk_of_principal`;
and `PlacedList.itemVars`, `mem_itemVars` and `hiddenCountWith`
(`ConfigurationHiddenParameters.lean`); `labelledSystem`,
`pairSupport_subset_of_labelledSystem_isMatching` and
`disjoint_pairSupport_of_labelledSystem_isMatching` (`LabelledContractionSystem.lean`);
`optionSingle`, `optionSingle_none`, `optionSingle_some`, `optionSingle_map`,
`mem_support_optionSingle` and `contract_pair_isSome` (`ListContractionSystem.lean`); `Item.arg`,
`Item.arg_subst` and `Item.vars_eq_arg_vars` (`Matching.lean`); `PlacedList` with the constructor
`mk`, the fields `positions` and `item`, and `subst`, and `PlacedConfiguration.mk`
(`PlacedConfiguration.lean`); `PlacedList.contractWith`, `equations` and `solves_equations_iff`
(`PlacedContraction.lean`); and `Label` with `mk`, `off` and `isInstance_self`,
`PlacedConfiguration.labelledBy_mk`, and `PlacedLabelledConfiguration` with the constructor `mk`,
the field `label`, and `contract`, `contract_smul`, `contract_mul`, `contract_empty`,
`contract_union`, `contract_of_values_eq_some`, `label_of_contract_eq_some` and
`positions_of_contract_eq_some` (`PlacedLabelledConfiguration.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `LinearContractionSystem` with the fields
`Compl`, `compl_symm`, `mul`, `contract` and `positions_contract`, and `IsMatching`, `TypesKept`,
`Natural`, `Local`, `Staged` and `Unitary`; and `pairSupport` and `mem_pairSupport`
(`ContractionSystem.lean`).
The core declarations used are `FiniteUnification.Principal`, `FiniteUnification.Solves`,
`Item.literal`, `Item.subst`, `Item.vars`, `Literal.mk`, `Sign`, `Sign.flip`, `Sign.flip_ne`,
`Sign.pos`, `Term`, `Term.subst`, `Term.subst_var` and `Term.var`.
The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification

universe u v

/-! ## A list labelled by itself -/

namespace PlacedLabelledConfiguration

variable {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]

/-- A list on positions labelled by itself: the label at each of its positions is its item there,
and `Label.off` elsewhere. -/
noncomputable def ofList (L : PlacedList Symbol Pos) : PlacedLabelledConfiguration Symbol Pos :=
  ⟨PlacedConfiguration.mk L, fun p => if p ∈ L.positions then Label.mk (L.item p) else Label.off,
    fun _ hp => ite_eq_right hp,
    PlacedConfiguration.labelledBy_mk.2 fun p hp => by
      simp only [hp, ↓reduceIte]
      exact Label.isInstance_self _⟩

/-- The label of a list labelled by itself, at one of its positions, is its item there. -/
theorem label_ofList {L : PlacedList Symbol Pos} {p : Pos} (hp : p ∈ L.positions) :
    (ofList L).label p = Label.mk (L.item p) :=
  ite_eq_left hp

end PlacedLabelledConfiguration

/-! ## The contraction system `Confs_q` -/

variable (k : Type*) [Field k] (Symbol : Type u) (Pos : Type v) [DecidableEq Pos]

/-- **`Confs_q`** (Paper II, Section 6.2): the labelled configurations, transports and products of
stellar resolution (`labelledSystem`), with the contraction `C ⋆_q N := q^{hid(C, N)} C ⋆ N`, which
is `0` when `C ⋆ N` is. The power `q ^ 0` is `1`, so `0^0 = 1`, as in the paper. -/
noncomputable def hiddenWeightSystem (q : k) :
    LinearContractionSystem k Symbol (Label Symbol) Pos (PlacedLabelledConfiguration Symbol Pos) :=
  { labelledSystem k Symbol Pos with
    contract := fun C N => q ^ C.hiddenCount N • optionSingle k (C.contract N)
    positions_contract := fun _ _ hD =>
      PlacedLabelledConfiguration.positions_of_contract_eq_some
        (mem_support_optionSingle.1 (Finsupp.support_smul hD)) }

variable {k Symbol Pos} {q : k}

theorem hiddenWeightSystem_contract (C : PlacedLabelledConfiguration Symbol Pos)
    (N : Finset (Sym2 Pos)) :
    (hiddenWeightSystem k Symbol Pos q).contract C N =
      q ^ C.hiddenCount N • optionSingle k (C.contract N) := rfl

theorem hiddenWeightSystem_mul (C C' : PlacedLabelledConfiguration Symbol Pos) :
    (hiddenWeightSystem k Symbol Pos q).mul C C' = C * C' := rfl

/-! ## The axioms -/

/-- **(C1)** for `Confs_q` (Theorem 6.14(1)): contraction keeps the labels. -/
theorem hiddenWeightSystem_typesKept : (hiddenWeightSystem k Symbol Pos q).TypesKept :=
  fun _ _ _ _ hD _ hp =>
    PlacedLabelledConfiguration.label_of_contract_eq_some
      (mem_support_optionSingle.1 (Finsupp.support_smul hD)) hp

/-- **(C2)** for `Confs_q` (Theorem 6.14(1)): a transport keeps `hid`
(`PlacedLabelledConfiguration.hiddenCount_smul`), and (C2) of stellar resolution. -/
theorem hiddenWeightSystem_natural : (hiddenWeightSystem k Symbol Pos q).Natural := by
  intro π C N _
  rw [hiddenWeightSystem_contract, hiddenWeightSystem_contract,
    PlacedLabelledConfiguration.contract_smul, optionSingle_map,
    PlacedLabelledConfiguration.hiddenCount_smul, Finsupp.mapDomain_smul]

/-- **(C3)** for `Confs_q` (Theorem 6.14(1)): `hid(C C', N) = hid(C, N)`
(`PlacedLabelledConfiguration.hiddenCount_mul`), and (C3) of stellar resolution. -/
theorem hiddenWeightSystem_local : (hiddenWeightSystem k Symbol Pos q).Local := by
  intro C C' N hd hN
  have hN' := pairSupport_subset_of_labelledSystem_isMatching (k := k) hN
  rw [hiddenWeightSystem_mul, hiddenWeightSystem_contract, hiddenWeightSystem_contract,
    PlacedLabelledConfiguration.contract_mul hd hN',
    PlacedLabelledConfiguration.hiddenCount_mul hd hN', optionSingle_map, Finsupp.mapDomain_smul]
  rfl

/-- **(C4)** for `Confs_q` (Theorem 6.14(1)): `hid(C, ∅) = 0`, and the identity
`hid(C, N ∪ N') = hid(C, N) + hid(C ⋆ N, N')` (`PlacedLabelledConfiguration.hiddenCount_union`)
with (C4) of stellar resolution gives `(C ⋆_q N) ⋆_q N' = C ⋆_q (N ∪ N')`; when `C ⋆ N` or
`(C ⋆ N) ⋆ N'` is `0`, both sides are `0`. -/
theorem hiddenWeightSystem_staged : (hiddenWeightSystem k Symbol Pos q).Staged := by
  refine ⟨fun C => ?_, fun C N N' hd h => ?_⟩
  · rw [hiddenWeightSystem_contract, PlacedLabelledConfiguration.hiddenCount_empty, pow_zero,
      one_smul, PlacedLabelledConfiguration.contract_empty, optionSingle_some]
  · have hdisj := disjoint_pairSupport_of_labelledSystem_isMatching (k := k) hd h
    simp only [hiddenWeightSystem_contract]
    rw [PlacedLabelledConfiguration.contract_union C hdisj]
    cases hC : C.contract N with
    | none =>
      simp only [Option.bind_none, optionSingle_none, smul_zero, Finsupp.sum_zero_index]
    | some D =>
      simp only [Option.bind_some, optionSingle_some, Finsupp.smul_single_one]
      rw [Finsupp.sum_single_index (by rw [zero_smul])]
      cases hD : D.contract N' with
      | none => simp only [optionSingle_none, smul_zero]
      | some E =>
        have hU : (C.contract (N ∪ N')).isSome := by
          rw [PlacedLabelledConfiguration.contract_union C hdisj, hC, Option.bind_some, hD]
          rfl
        rw [PlacedLabelledConfiguration.hiddenCount_union hdisj hC hU, pow_add, mul_smul]

/-- **(U)** for `Confs_q` when `q = 0` or `q = 1` (Theorem 6.14(1)): a contraction is `0` or
`q^{hid}` times one configuration, and `q^{hid}` is `0` or `1`. -/
theorem hiddenWeightSystem_unitary_of (hq : q = 0 ∨ q = 1) :
    (hiddenWeightSystem k Symbol Pos q).Unitary := by
  intro C N _
  rw [hiddenWeightSystem_contract]
  cases C.contract N with
  | none => exact .inl (by rw [optionSingle_none, smul_zero])
  | some D =>
    rw [optionSingle_some]
    rcases hq with rfl | rfl
    · by_cases h0 : C.hiddenCount N = 0
      · exact .inr ⟨D, by rw [h0, pow_zero, one_smul]⟩
      · exact .inl (by rw [zero_pow h0, zero_smul])
    · exact .inr ⟨D, by rw [one_pow, one_smul]⟩

/-! ## The example of the paper's proof of (U) -/

namespace PlacedList


/-- The list `[f^s(x₀), f^{s̄}(x₁)]` on the positions `p` and `r`. -/
def complementaryPair (p r : Pos) (s : Sign) (f : Symbol) : PlacedList Symbol Pos :=
  ⟨{p, r}, fun a => if a = p then .literal ⟨s, f, .var 0⟩ else .literal ⟨s.flip, f, .var 1⟩⟩

variable {p r : Pos} {s : Sign} {f : Symbol}

theorem item_complementaryPair_left :
    (complementaryPair p r s f).item p = .literal ⟨s, f, .var 0⟩ :=
  ite_eq_left rfl

theorem item_complementaryPair_right (hpr : p ≠ r) :
    (complementaryPair p r s f).item r = .literal ⟨s.flip, f, .var 1⟩ :=
  ite_eq_right hpr.symm

/-- The arguments of the two items after a substitution `ρ` are `ρ x₀` and `ρ x₁`. -/
theorem arg_complementaryPair_subst (hpr : p ≠ r) (ρ : ℕ → Term Symbol) {a : Pos}
    (ha : a ∈ s(p, r)) :
    (Item.arg ((complementaryPair p r s f).item a)).subst ρ = ρ 0 ∨
      (Item.arg ((complementaryPair p r s f).item a)).subst ρ = ρ 1 := by
  rcases Sym2.mem_iff.1 ha with rfl | rfl
  · rw [item_complementaryPair_left]
    exact .inl rfl
  · rw [item_complementaryPair_right hpr]
    exact .inr rfl

/-- The equation of the pair is `x₀ = x₁`. -/
theorem solves_complementaryPair_iff (hpr : p ≠ r) {ρ : ℕ → Term Symbol} :
    Solves ((complementaryPair p r s f).equations {s(p, r)}) ρ ↔ ρ 0 = ρ 1 := by
  rw [solves_equations_iff]
  constructor
  · intro h
    have h' := h s(p, r) (Finset.mem_singleton_self _) p (Sym2.mem_mk_left p r) r
      (Sym2.mem_mk_right p r)
    rw [item_complementaryPair_left, item_complementaryPair_right hpr] at h'
    exact h'
  · intro h P hP a ha b hb
    rw [Finset.mem_singleton.1 hP] at ha hb
    have key : ∀ c ∈ s(p, r),
        (Item.arg ((complementaryPair p r s f).item c)).subst ρ = ρ 0 := fun c hc => by
      rcases arg_complementaryPair_subst hpr ρ hc with hc | hc
      · exact hc
      · exact hc.trans h.symm
    rw [key a ha, key b hb]

/-- The substitution `x₀ ↦ x₁`, a principal unifier of `x₀ = x₁`. -/
def pairUnifier : ℕ → Term Symbol := fun v => if v = 0 then .var 1 else .var v

theorem principal_pairUnifier (hpr : p ≠ r) :
    Principal ((complementaryPair p r s f).equations {s(p, r)}) pairUnifier := by
  refine ⟨(solves_complementaryPair_iff hpr).2 rfl, fun ρ hρ => ⟨ρ, fun x => ?_⟩⟩
  by_cases hx : x = 0
  · subst hx
    exact (solves_complementaryPair_iff hpr).1 hρ
  · simp only [pairUnifier, hx, ↓reduceIte, Term.subst_var]

/-- **The example has one hidden parameter**: `x₀` and `x₁` both become `x₁`, and no position is
left after the contraction. -/
theorem hiddenCountWith_complementaryPair (hpr : p ≠ r) :
    (complementaryPair p r s f).hiddenCountWith {s(p, r)} pairUnifier = 1 := by
  have key : ∀ a ∈ (complementaryPair p r s f).positions,
      (((complementaryPair p r s f).item a).subst pairUnifier).vars = [1] := fun a ha => by
    have ha' : a ∈ s(p, r) := by
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Sym2.mem_mk_left _ _
      · rw [Finset.mem_singleton.1 ha]
        exact Sym2.mem_mk_right _ _
    rw [Item.vars_eq_arg_vars, Item.arg_subst]
    rcases arg_complementaryPair_subst hpr pairUnifier ha' with h | h <;> rw [h] <;> rfl
  have hP : ((complementaryPair p r s f).subst pairUnifier).itemVars = {1} := by
    ext y
    rw [mem_itemVars, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, hy⟩
      rw [show ((complementaryPair p r s f).subst pairUnifier).item a =
        ((complementaryPair p r s f).item a).subst pairUnifier from rfl, key a ha] at hy
      exact List.mem_singleton.1 hy
    · rintro rfl
      refine ⟨p, Finset.mem_insert_self p {r}, ?_⟩
      rw [show ((complementaryPair p r s f).subst pairUnifier).item p =
        ((complementaryPair p r s f).item p).subst pairUnifier from rfl,
        key p (Finset.mem_insert_self p {r})]
      exact List.mem_singleton_self 1
  have hR : ((complementaryPair p r s f).contractWith {s(p, r)} pairUnifier).itemVars = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨a, ha, -⟩ := mem_itemVars.1 hy
    obtain ⟨ha, haN⟩ := Finset.mem_sdiff.1 ha
    refine haN (mem_pairSupport.2 ⟨s(p, r), Finset.mem_singleton_self _, ?_⟩)
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact Sym2.mem_mk_left _ _
    · rw [Finset.mem_singleton.1 ha]
      exact Sym2.mem_mk_right _ _
  rw [hiddenCountWith, hP, hR, Finset.sdiff_empty, Finset.card_singleton]

end PlacedList

namespace PlacedLabelledConfiguration

variable {p r : Pos} {s : Sign} {f : Symbol}

theorem pairSupport_subset_complementaryPair :
    pairSupport {s(p, r)} ⊆ (PlacedList.complementaryPair p r s f).positions := fun a ha => by
  obtain ⟨P, hP, ha⟩ := mem_pairSupport.1 ha
  rw [Finset.mem_singleton.1 hP] at ha
  rcases Sym2.mem_iff.1 ha with rfl | rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The example, labelled by itself, has one hidden parameter along its pair. -/
theorem hiddenCount_ofList_complementaryPair (hpr : p ≠ r) :
    (ofList (PlacedList.complementaryPair p r s f)).hiddenCount {s(p, r)} = 1 :=
  (PlacedConfiguration.hiddenCount_mk_of_principal pairSupport_subset_complementaryPair
    (PlacedList.principal_pairUnifier hpr)).trans
      (PlacedList.hiddenCountWith_complementaryPair hpr)

/-- The example, labelled by itself, contracts along its pair. -/
theorem contract_ofList_complementaryPair_isSome (hpr : p ≠ r) :
    ((ofList (PlacedList.complementaryPair p r s f)).contract {s(p, r)}).isSome := by
  have h := contract_pair_isSome (L := PlacedList.complementaryPair p r s f) subset_rfl
    PlacedList.item_complementaryPair_left (PlacedList.item_complementaryPair_right hpr)
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 h
  rw [contract_of_values_eq_some hD]
  rfl

end PlacedLabelledConfiguration

open PlacedLabelledConfiguration in
/-- The pair of the example is a matching of it, labelled by itself. -/
theorem hiddenWeightSystem_isMatching_complementaryPair {p r : Pos} (hpr : p ≠ r) (s : Sign)
    (f : Symbol) :
    (hiddenWeightSystem k Symbol Pos q).IsMatching
      (ofList (PlacedList.complementaryPair p r s f)) {s(p, r)} := by
  have hp : p ∈ (PlacedList.complementaryPair p r s f).positions := Finset.mem_insert_self _ _
  have hr : r ∈ (PlacedList.complementaryPair p r s f).positions :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hpr' : (hiddenWeightSystem k Symbol Pos q).Compl
      ((ofList (PlacedList.complementaryPair p r s f)).label p)
      ((ofList (PlacedList.complementaryPair p r s f)).label r) := by
    rw [label_ofList hp, label_ofList hr, PlacedList.item_complementaryPair_left,
      PlacedList.item_complementaryPair_right hpr]
    exact ⟨_, _, rfl, rfl, (Sign.flip_ne s).symm, rfl, Term.var, fun _ => .var 0, rfl⟩
  refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ =>
    absurd ((Finset.mem_singleton.1 hP).trans (Finset.mem_singleton.1 hQ).symm) hPQ⟩
  rw [Finset.mem_singleton.1 hP]
  refine ⟨Sym2.mk_isDiag_iff.not.2 hpr, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · rcases Sym2.mem_iff.1 ha with rfl | rfl
    · exact hp
    · exact hr
  · rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl
    · exact absurd rfl hab
    · exact hpr'
    · exact (hiddenWeightSystem k Symbol Pos q).compl_symm hpr'
    · exact absurd rfl hab

/-- **(U) holds for `Confs_q` exactly when `q = 0` or `q = 1`** (Theorem 6.14(1)), when `Pos` has
two elements and there is a symbol: for other `q`, the contraction of `[a⁺(x), a⁻(y)]`, labelled by
itself, along its pair is `q` times one configuration, with the one hidden parameter `y`. -/
theorem hiddenWeightSystem_unitary_iff [Nontrivial Pos] [Nonempty Symbol] :
    (hiddenWeightSystem k Symbol Pos q).Unitary ↔ q = 0 ∨ q = 1 := by
  refine ⟨fun hU => ?_, hiddenWeightSystem_unitary_of⟩
  by_contra hq
  obtain ⟨hq0, hq1⟩ := not_or.1 hq
  obtain ⟨p, r, hpr⟩ := exists_pair_ne Pos
  obtain ⟨f⟩ := ‹Nonempty Symbol›
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1
    (PlacedLabelledConfiguration.contract_ofList_complementaryPair_isSome
      (s := Sign.pos) (f := f) hpr)
  rcases hU (hiddenWeightSystem_isMatching_complementaryPair hpr Sign.pos f) with h | ⟨D, h⟩
  · rw [hiddenWeightSystem_contract,
      PlacedLabelledConfiguration.hiddenCount_ofList_complementaryPair hpr, pow_one, hE,
      optionSingle_some, smul_eq_zero] at h
    rcases h with h | h
    · exact hq0 h
    · exact one_ne_zero (Finsupp.single_eq_zero.1 h)
  · rw [hiddenWeightSystem_contract,
      PlacedLabelledConfiguration.hiddenCount_ofList_complementaryPair hpr, pow_one, hE,
      optionSingle_some, Finsupp.smul_single_one, Finsupp.single_eq_single_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact hq1 h
    · exact one_ne_zero h

/-- **Theorem 6.14(1), its first sentence**: `Confs_q` satisfies (C1)-(C4), and (U) exactly when
`q = 0` or `q = 1`, when `Pos` has two elements and there is a symbol. -/
theorem hiddenWeightSystem_axioms [Nontrivial Pos] [Nonempty Symbol] :
    (hiddenWeightSystem k Symbol Pos q).TypesKept ∧ (hiddenWeightSystem k Symbol Pos q).Natural ∧
      (hiddenWeightSystem k Symbol Pos q).Local ∧ (hiddenWeightSystem k Symbol Pos q).Staged ∧
      ((hiddenWeightSystem k Symbol Pos q).Unitary ↔ q = 0 ∨ q = 1) :=
  ⟨hiddenWeightSystem_typesKept, hiddenWeightSystem_natural, hiddenWeightSystem_local,
    hiddenWeightSystem_staged, hiddenWeightSystem_unitary_iff⟩

end Contraction
