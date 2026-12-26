import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.PlacedLabelledConfiguration
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ListContractionSystem

/-!
# Stellar resolution is a linear contraction system

Paper II (Algebra) at main 0e8f3800, Proposition 3.17(1) (ALG-023): labelled configurations form a
linear contraction system (Definition 3.1, ALG-013) that satisfies (C1)–(C4), (U) and (R). The
closing sentence of Theorem 5.14 (ALG-053) adds that its products are realised.

* `labelledSystem k Symbol Pos`: the types are the expressions up to renaming (`Label`), with
  complementarity of literals (`Label.Complementary`); the symbol of a literal label is its symbol.
  The configurations on positions are the labelled lists on positions in `Pos` up to variants
  fixing positions (`PlacedLabelledConfiguration`), and contraction along a set of pairs is that of
  Definition 2.3 (ALG-004), `PlacedLabelledConfiguration.contract`, one labelled configuration
  with coefficient `1`, or `0`. A pair of the system is a pair of positions whose labels are
  complementary literals, and it is on `B` when their symbol is in `B`, as in Definition 2.3; an
  occurrence on `B` is a position whose label is a literal on `B` (`labelledSystem_mem_typesOn`),
  as in Definition 2.2. A literal `f^s(t)` on `B` has the partner `f^{s̄}(x)` on `B`
  (`labelledSystem_exists_compl_mem_typesOn`).
* `labelledSystem_typesKept`, `labelledSystem_natural`, `labelledSystem_local`,
  `labelledSystem_staged` and `labelledSystem_unitary`: (C1)–(C4) and (U).
* `labelledSystem_realised` and `labelledSystem_productsRealised`: (R), and products realised,
  when `Pos` has two distinct elements. Every label is that of an expression on one position,
  labelled by itself (`PlacedLabelledConfiguration.single`). For two complementary labels, the
  literals labelled by themselves on two positions have a product that contracts along its pair
  (`PlacedLabelledConfiguration.contract_single_mul_single_isSome`): once the second is renamed
  apart, a common instance of the arguments solves the equation of the pair.
* `labelledSystem_axioms`: all of these together.

The rest of Proposition 3.17(1), "Its algebra is `Λ`, and `D_B` and `cp_{B,R}` are the operators on
`Λ` given by Definition 3.7", identifies the configuration algebra of this system, that of the
classes of labelled configurations on positions under the permutations of `Pos`, with the algebra
`Λ` of Definition 2.7 (ALG-008), whose basis is the labelled configurations: `labelledAlgEquiv`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ForgetLabelledPositions.lean`).

The package declarations used are `LinearContractionSystem`, `IsMatching`, `TypesKept`, `Natural`,
`Local`, `Staged`, `Unitary`, `Realised`, `typesOn` and `mem_pairSupport`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `ProductsRealised`
(`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean`); `optionSingle`,
`optionSingle_some`, `optionSingle_map`, `optionSingle_bind`, `mem_support_optionSingle` and
`contract_isSome`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ListContractionSystem.lean`);
the labelled configurations on positions and their contraction
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedLabelledConfiguration.lean`);
`PlacedList`, `PlacedList.glue`, `PlacedList.rename`, `PlacedList.Apart`, `PlacedList.apartPerm`,
`PlacedList.apart_rename_apartPerm`, `PlacedConfiguration.mk`, `PlacedConfiguration.mk_rename` and
`PlacedConfiguration.mk_mul_mk_of_apart`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`);
`PlacedList.solves_equations_iff`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedContraction.lean`);
`Item.arg` and `Item.head`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`); and
`Item.mem_vars_rename`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean`).
The core declarations used are `Item`, `Literal`, `Literal.Complementary`, `Sign.flip`,
`Sign.flip_ne`, `Term`, `Term.var`, `Term.subst`, `Term.subst_congr` and `Term.subst_rename`.
-/

namespace Contraction

open TranscendentalSyntax

universe u v

/-! ## Stellar resolution as a linear contraction system -/

variable (k : Type*) [Field k] (Symbol : Type u) (Pos : Type v) [DecidableEq Pos]

/-- **Labelled configurations form a linear contraction system** (Paper II at main 0e8f3800,
Proposition 3.17(1), ALG-023; Definition 3.1, ALG-013). The types are the expressions up to
renaming, with complementarity of literals; the symbol of a literal label is its symbol. The
configurations are the labelled lists on positions in `Pos` up to variants fixing positions
(`PlacedLabelledConfiguration`), and contraction is that of Definition 2.3
(`PlacedLabelledConfiguration.contract`), one labelled configuration with coefficient `1`, or
`0`. -/
noncomputable def labelledSystem :
    LinearContractionSystem k Symbol (Label Symbol) Pos
      (PlacedLabelledConfiguration Symbol Pos) where
  Compl := Label.Complementary
  compl_symm := Label.Complementary.symm
  sym := Label.sym
  isSome_sym := Label.Complementary.isSome_sym
  sym_eq := Label.Complementary.sym_eq
  positions := PlacedLabelledConfiguration.positions
  typ := PlacedLabelledConfiguration.label
  positions_smul := PlacedLabelledConfiguration.positions_smul
  typ_smul := PlacedLabelledConfiguration.label_smul
  smul_eq_self := PlacedLabelledConfiguration.smul_eq_self
  mul := (· * ·)
  one := 1
  positions_one := PlacedLabelledConfiguration.positions_one
  positions_mul _ := PlacedLabelledConfiguration.positions_mul _ _
  typ_mul_left _ hp := PlacedLabelledConfiguration.label_mul_of_mem_left hp
  typ_mul_right h hp :=
    PlacedLabelledConfiguration.label_mul_of_mem_right (Finset.disjoint_right.1 h hp)
  smul_mul := PlacedLabelledConfiguration.smul_mul
  mul_comm_of_disjoint := PlacedLabelledConfiguration.mul_comm_of_disjoint
  mul_assoc_of_disjoint _ _ _ := PlacedLabelledConfiguration.mul_assoc _ _ _
  one_mul_eq := PlacedLabelledConfiguration.one_mul
  contract C N := optionSingle k (C.contract N)
  positions_contract _ _ hD :=
    PlacedLabelledConfiguration.positions_of_contract_eq_some (mem_support_optionSingle.1 hD)

variable {k Symbol Pos}

theorem labelledSystem_contract (C : PlacedLabelledConfiguration Symbol Pos)
    (N : Finset (Sym2 Pos)) :
    (labelledSystem k Symbol Pos).contract C N = optionSingle k (C.contract N) := rfl

theorem labelledSystem_mul (C C' : PlacedLabelledConfiguration Symbol Pos) :
    (labelledSystem k Symbol Pos).mul C C' = C * C' := rfl

/-- Two labels are complementary in the system exactly when they are complementary literals. -/
theorem labelledSystem_compl_mk {e e' : Item Symbol} :
    (labelledSystem k Symbol Pos).Compl (Label.mk e) (Label.mk e') ↔ Item.Complementary e e' :=
  Iff.rfl

/-- A type is on `B` exactly when it is a literal label on `B`: the positions on `B` of a labelled
configuration are its occurrences on `B` (Paper II, Definition 2.2). -/
theorem labelledSystem_mem_typesOn {B : Set Symbol} {a : Label Symbol} :
    a ∈ (labelledSystem k Symbol Pos).typesOn B ↔ ∃ f ∈ B, a.sym = some f :=
  Iff.rfl

/-- **A literal on `B` has a partner on `B`**: `f^s(t)` is complementary to `f^{s̄}(x)`. -/
theorem labelledSystem_exists_compl_mem_typesOn {B : Set Symbol} {a : Label Symbol}
    (ha : a ∈ (labelledSystem k Symbol Pos).typesOn B) :
    ∃ b ∈ (labelledSystem k Symbol Pos).typesOn B, (labelledSystem k Symbol Pos).Compl b a := by
  induction a using Label.ind with
  | h e =>
    obtain ⟨f, hf, he⟩ := labelledSystem_mem_typesOn.1 ha
    cases e with
    | term t => simp [Label.sym, Item.head] at he
    | literal l =>
      refine ⟨Label.mk (.literal ⟨l.sign.flip, l.symbol, .var 0⟩),
        labelledSystem_mem_typesOn.2 ⟨f, hf, he⟩, ?_⟩
      exact labelledSystem_compl_mk.2
        ⟨_, _, rfl, rfl, Sign.flip_ne l.sign, rfl, fun _ => l.arg.subst Term.var, Term.var, rfl⟩

theorem pairSupport_subset_of_labelledSystem_isMatching {C : PlacedLabelledConfiguration Symbol Pos}
    {N : Finset (Sym2 Pos)} (h : (labelledSystem k Symbol Pos).IsMatching C N) :
    pairSupport N ⊆ C.positions := fun p hp => by
  obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
  exact (h.1 P hP).2.1 p hpP

theorem disjoint_pairSupport_of_labelledSystem_isMatching
    {C : PlacedLabelledConfiguration Symbol Pos}
    {N N' : Finset (Sym2 Pos)} (hd : Disjoint N N')
    (h : (labelledSystem k Symbol Pos).IsMatching C (N ∪ N')) :
    Disjoint (pairSupport N) (pairSupport N') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
  obtain ⟨Q, hQ, hpQ⟩ := mem_pairSupport.1 hp'
  have hPQ : P ≠ Q := fun hPQ => Finset.disjoint_left.1 hd hP (hPQ ▸ hQ)
  exact Finset.disjoint_left.1
    (h.2 P (Finset.mem_union_left _ hP) Q (Finset.mem_union_right _ hQ) hPQ)
    (Sym2.mem_toFinset.2 hpP) (Sym2.mem_toFinset.2 hpQ)

/-! ## The axioms -/

/-- **(C1)** for stellar resolution (Paper II at main 0e8f3800, Proposition 3.17(1), ALG-023):
contraction keeps the labels. -/
theorem labelledSystem_typesKept : (labelledSystem k Symbol Pos).TypesKept :=
  fun _ _ _ _ hD _ hp =>
    PlacedLabelledConfiguration.label_of_contract_eq_some (mem_support_optionSingle.1 hD) hp

/-- **(C2)** for stellar resolution (Paper II at main 0e8f3800, Proposition 3.17(1), ALG-023). -/
theorem labelledSystem_natural : (labelledSystem k Symbol Pos).Natural := by
  intro π C N _
  rw [labelledSystem_contract, labelledSystem_contract, PlacedLabelledConfiguration.contract_smul,
    optionSingle_map]

/-- **(C3)** for stellar resolution (Paper II at main 0e8f3800, Proposition 3.17(1), ALG-023). -/
theorem labelledSystem_local : (labelledSystem k Symbol Pos).Local := by
  intro C C' N hd hN
  rw [labelledSystem_mul, labelledSystem_contract, labelledSystem_contract,
    PlacedLabelledConfiguration.contract_mul hd
      (pairSupport_subset_of_labelledSystem_isMatching hN),
    optionSingle_map]
  rfl

/-- **(C4)** for stellar resolution (Paper II at main 0e8f3800, Proposition 3.17(1), ALG-023). -/
theorem labelledSystem_staged : (labelledSystem k Symbol Pos).Staged := by
  refine ⟨fun C => ?_, fun C N N' hd h => ?_⟩
  · rw [labelledSystem_contract, PlacedLabelledConfiguration.contract_empty, optionSingle_some]
  · rw [labelledSystem_contract,
      PlacedLabelledConfiguration.contract_union C
        (disjoint_pairSupport_of_labelledSystem_isMatching hd h),
      optionSingle_bind]
    rfl

/-- **(U)** for stellar resolution (Paper II at main 0e8f3800, Proposition 3.17(1), ALG-023): a
contraction is one labelled configuration or nothing. -/
theorem labelledSystem_unitary : (labelledSystem k Symbol Pos).Unitary := by
  intro C N _
  rw [labelledSystem_contract]
  cases C.contract N with
  | none => exact .inl rfl
  | some D => exact .inr ⟨D, rfl⟩

/-! ## Realisation -/

namespace PlacedLabelledConfiguration

/-- The labelled configuration on one position `p`: the expression `e` labelled by itself. -/
noncomputable def single (p : Pos) (e : Item Symbol) : PlacedLabelledConfiguration Symbol Pos :=
  ⟨PlacedConfiguration.mk ⟨{p}, fun _ => e⟩, fun r => if r = p then Label.mk e else Label.off,
    fun _ hr => ite_eq_right fun h => hr (Finset.mem_singleton.2 h), fun r hr => by
      obtain rfl := Finset.mem_singleton.1 hr
      show Label.IsInstance e (if r = r then Label.mk e else Label.off)
      rw [ite_eq_left rfl]
      exact Label.isInstance_self e⟩

theorem positions_single (p : Pos) (e : Item Symbol) :
    (single p e : PlacedLabelledConfiguration Symbol Pos).positions = {p} := rfl

theorem label_single (p : Pos) (e : Item Symbol) :
    (single p e : PlacedLabelledConfiguration Symbol Pos).label p = Label.mk e :=
  ite_eq_left rfl

/-- **Two complementary literals contract along their pair**: on two positions, each labelled by
itself, their product contracts along the pair. The second is renamed apart from the first in the
product, and a common instance of the arguments gives a substitution that solves the equation of
the pair. -/
theorem contract_single_mul_single_isSome {p q : Pos} (hpq : p ≠ q) {a b : Literal Symbol}
    (hab : Literal.Complementary a b) :
    ((single p (.literal a) * single q (.literal b) :
      PlacedLabelledConfiguration Symbol Pos).contract
      {s(p, q)}).isSome := by
  let L₁ : PlacedList Symbol Pos := ⟨{p}, fun _ => .literal a⟩
  let L₂ : PlacedList Symbol Pos := ⟨{q}, fun _ => .literal b⟩
  let σ := PlacedList.apartPerm L₁ L₂
  have hap : L₁.Apart (L₂.rename σ) := PlacedList.apart_rename_apartPerm L₁ L₂
  have hv : (single p (.literal a) * single q (.literal b) :
      PlacedLabelledConfiguration Symbol Pos).values =
        PlacedConfiguration.mk (L₁.glue (L₂.rename σ)) := by
    rw [mul_values]
    show PlacedConfiguration.mk L₁ * PlacedConfiguration.mk L₂ = _
    rw [← PlacedConfiguration.mk_rename σ L₂, PlacedConfiguration.mk_mul_mk_of_apart hap]
  obtain ⟨ρ, τ, hρτ⟩ := hab.2.2
  let θ : ℕ → Term Symbol := fun x => if x ∈ a.arg.vars then ρ x else τ (σ.symm x)
  have hθa : a.arg.subst θ = a.arg.subst ρ :=
    Term.subst_congr fun x hx => ite_eq_left hx
  have hθb : (b.arg.rename σ).subst θ = b.arg.subst τ := by
    rw [Term.subst_rename]
    refine Term.subst_congr fun y hy => ?_
    have hnot : σ y ∉ a.arg.vars := fun hx =>
      hap p (Finset.mem_singleton_self p) q (Finset.mem_singleton_self q) (σ y) hx
        (Item.mem_vars_rename (e := Item.literal b).2 ⟨y, hy, rfl⟩)
    simp only [θ, hnot, ↓reduceIte, Equiv.symm_apply_apply]
  have hp : (L₁.glue (L₂.rename σ)).item p = .literal a := by
    simp [L₁, PlacedList.glue]
  have hq : (L₁.glue (L₂.rename σ)).item q = (Item.literal b).rename σ := by
    simp [L₁, L₂, PlacedList.glue, PlacedList.rename, Ne.symm hpq]
  have key : ∀ r ∈ s(p, q),
      (Item.arg ((L₁.glue (L₂.rename σ)).item r)).subst θ = a.arg.subst ρ := by
    intro r hr
    rcases Sym2.mem_iff.1 hr with h | h
    · rw [h, hp]
      exact hθa
    · rw [h, hq]
      exact hθb.trans hρτ.symm
  have hsupp : pairSupport {s(p, q)} ⊆ (L₁.glue (L₂.rename σ)).positions := fun r hr => by
    obtain ⟨P, hP, hr⟩ := mem_pairSupport.1 hr
    rw [Finset.mem_singleton.1 hP, Sym2.mem_iff] at hr
    simp only [PlacedList.glue, PlacedList.rename, L₁, L₂, Finset.mem_union, Finset.mem_singleton]
    exact hr
  have hsome := contract_isSome hsupp (ρ := θ)
    (PlacedList.solves_equations_iff.2 fun P hP r hr r' hr' => by
      rw [Finset.mem_singleton.1 hP] at hr hr'
      rw [key r hr, key r' hr'])
  rw [← hv] at hsome
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 hsome
  simp only [contract_of_values_eq_some hD, Option.isSome_some]

end PlacedLabelledConfiguration

open PlacedLabelledConfiguration in
/-- **Products are realised** for stellar resolution (Paper II at main 0e8f3800, Theorem 5.14(2),
ALG-053, closing sentence), when `Pos` has two elements: two complementary literals, each labelled
by itself on one position, have a product that contracts along its pair. -/
theorem labelledSystem_productsRealised [Nontrivial Pos] :
    (labelledSystem k Symbol Pos).ProductsRealised := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Pos
  intro a b hab
  induction a using Label.ind with
  | h e =>
    induction b using Label.ind with
    | h e' =>
      obtain ⟨la, lb, rfl, rfl, hl⟩ := hab
      refine ⟨single p (.literal la), single q (.literal lb), p, q, hpq, rfl, rfl,
        label_single p _, label_single q _, ?_⟩
      rw [labelledSystem_mul, labelledSystem_contract]
      obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 (contract_single_mul_single_isSome hpq hl)
      rw [hD, optionSingle_some]
      exact Finsupp.single_ne_zero.2 one_ne_zero

open PlacedLabelledConfiguration in
/-- **(R)** for stellar resolution (Paper II at main 0e8f3800, Proposition 3.17(1), ALG-023), when
`Pos` has two elements: every label is the label of an expression on one position, labelled by
itself, and every two complementary labels are the labels of a labelled configuration on two
positions that contracts along its pair. -/
theorem labelledSystem_realised [Nontrivial Pos] : (labelledSystem k Symbol Pos).Realised := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Pos
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · induction a using Label.ind with
    | h e => exact ⟨single p e, p, rfl, label_single p e⟩
  · induction a using Label.ind with
    | h e =>
      induction b using Label.ind with
      | h e' =>
        obtain ⟨la, lb, rfl, rfl, hl⟩ := hab
        refine ⟨single p (.literal la) * single q (.literal lb), p, q, hpq, ?_, ?_, ?_, ?_⟩
        · show (single p (.literal la) * single q (.literal lb) :
            PlacedLabelledConfiguration Symbol Pos).positions = {p, q}
          rw [positions_mul, positions_single, positions_single, Finset.insert_eq]
        · show (single p (.literal la) * single q (.literal lb) :
            PlacedLabelledConfiguration Symbol Pos).label p = Label.mk (.literal la)
          rw [label_mul_of_mem_left (Finset.mem_singleton_self p), label_single]
        · show (single p (.literal la) * single q (.literal lb) :
            PlacedLabelledConfiguration Symbol Pos).label q = Label.mk (.literal lb)
          rw [label_mul_of_mem_right fun h => hpq (Finset.mem_singleton.1 h).symm, label_single]
        · rw [labelledSystem_contract]
          obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 (contract_single_mul_single_isSome hpq hl)
          rw [hD, optionSingle_some]
          exact Finsupp.single_ne_zero.2 one_ne_zero

/-- **Stellar resolution satisfies (C1)–(C4), (U) and (R), and its products are realised** (Paper II
at main 0e8f3800, Proposition 3.17(1), ALG-023, and the closing sentence of Theorem 5.14, ALG-053),
when `Pos` has two elements. -/
theorem labelledSystem_axioms [Nontrivial Pos] :
    (labelledSystem k Symbol Pos).TypesKept ∧ (labelledSystem k Symbol Pos).Natural ∧
      (labelledSystem k Symbol Pos).Local ∧ (labelledSystem k Symbol Pos).Staged ∧
      (labelledSystem k Symbol Pos).Unitary ∧ (labelledSystem k Symbol Pos).Realised ∧
      (labelledSystem k Symbol Pos).ProductsRealised :=
  ⟨labelledSystem_typesKept, labelledSystem_natural, labelledSystem_local, labelledSystem_staged,
    labelledSystem_unitary, labelledSystem_realised, labelledSystem_productsRealised⟩

end Contraction
