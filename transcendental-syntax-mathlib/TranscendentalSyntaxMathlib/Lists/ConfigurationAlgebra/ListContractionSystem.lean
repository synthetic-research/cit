import TranscendentalSyntaxMathlib.ContractionSystems.ModuleLaw
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.PlacedContraction

/-!
# The list model is a linear contraction system

Paper II (Algebra) at main bf83d994, Proposition 3.11(2) (ALG-023), for configurations without
labels: the list model is a linear contraction system (Definition 3.1, ALG-013) that satisfies
(C1)–(C4), (U) and (R). The closing sentence of Theorem 5.12 (ALG-053) adds that its products are
realised.

* `listSystem k Symbol Pos`: the types are `Option (Sign × Symbol)`, the heads of the items, with
  `f^s` complementary to `f^{s̄}` (`Complementary`) and `none`, the type of the terms, complementary
  to none; the symbol of `f^s` is `f`. The configurations are the lists on positions in `Pos` up to
  variants fixing positions (`PlacedConfiguration`), and contraction along a set of pairs is
  `PlacedConfiguration.contract`, one configuration with coefficient `1`, or `0`.
* `listSystem_typesKept`, `listSystem_natural`, `listSystem_local`, `listSystem_staged` and
  `listSystem_unitary`: (C1)–(C4) and (U).
* `listSystem_realised` and `listSystem_productsRealised`: (R), and products realised, when `Pos`
  has two distinct elements. The witnesses are `f^s(x)` and `x` on one position, and `f^s(x)` and
  `f^{s̄}(x)` on two, whose equation `x ≐ x` is solvable. Paper II uses a nil term, which the core's
  terms do not have; a variable serves.
* `listSystem_axioms`: all of these together.

The consequences of the abstract theory, for the list model:
* `listSystem_classExpectation_mul_classExpectation`: Theorem 5.6 (ALG-047), *Staging adds
  multiplicities*, on the configuration algebra.
* `listSystem_classExpectation_tower_iff`: Corollary 5.8(3) (ALG-049), the tower, and
  `listSystem_classExpectation_tower_univ`, the tower with no condition at the requirement set of
  all types.
* `listSystem_classMultiplicityExpectation_eq_iff`: Corollary 5.8(1) (ALG-049).
* `listSystem_classExpectation_eq_self_iff`: Theorem 5.12(1) (ALG-053).
* `listSystem_expectation_mulRight_of_noPositionOn` and `listSystem_module_law_iff`:
  Theorem 5.12(2) (ALG-053), the module law.

Positions are taken in one fixed type `Pos`, as in `LinearContractionSystem`, and the configuration
algebra is that of the classes of configurations under the permutations of `Pos`. When `Pos` is
infinite it is the configuration algebra of the list model
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/ForgetPositions.lean`).

The package declarations used are `LinearContractionSystem`, `IsMatching`, `TypesKept`, `Natural`,
`Local`, `Staged`, `Unitary`, `Realised` and `mem_pairSupport`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `Kept` and `expectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `Orbits`, `toOrbits`,
`classExpectation` and `classExpectation_mul_classExpectation`
(`TranscendentalSyntaxMathlib/ContractionSystems/Classes.lean`); `Covering`, `Full`, `full_univ`,
`Full.covering`, `TypesIn`, `FreeSymbol`, `CoveredSymbol`, `classMultiplicityExpectation`,
`classExpectation_eq_self_iff`, `classMultiplicityExpectation_eq_iff`, `classExpectation_tower`
and `classExpectation_tower_iff`
(`TranscendentalSyntaxMathlib/ContractionSystems/ExactConditions.lean`);
`ProductsRealised`, `mulRight`, `NoPositionOn`, `expectation_mulRight_of_noPositionOn` and
`toOrbits_module_law_iff` (`TranscendentalSyntaxMathlib/ContractionSystems/ModuleLaw.lean`); the
configurations on positions and their contraction
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean` and
`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedContraction.lean`); and `Item.head`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`). The core declarations
used are `Sign`, `Item`, `Term.var` and `FiniteUnification.Solves`.
-/

namespace Contraction

open TranscendentalSyntax PlacedConfiguration

universe u v

/-! ## Contraction as a formal combination -/

/-- A configuration or nothing, as a formal combination: the configuration with coefficient `1`,
or `0`. -/
noncomputable def optionSingle (k : Type*) [Field k] {X : Type*} (o : Option X) : X →₀ k :=
  o.elim 0 fun D => Finsupp.single D 1

section OptionSingle

variable {k : Type*} [Field k] {X Y : Type*}

@[simp] theorem optionSingle_none : optionSingle k (none : Option X) = 0 := rfl

@[simp] theorem optionSingle_some (D : X) : optionSingle k (some D) = Finsupp.single D 1 := rfl

theorem optionSingle_map (f : X → Y) (o : Option X) :
    optionSingle k (o.map f) = Finsupp.mapDomain f (optionSingle k o) := by
  cases o <;> simp [Finsupp.mapDomain_single]

theorem mem_support_optionSingle {o : Option X} {D : X} :
    D ∈ (optionSingle k o).support ↔ o = some D := by
  cases o with
  | none => simp
  | some D' =>
    rw [optionSingle_some, Finsupp.mem_support_single]
    exact ⟨fun h => h.1 ▸ rfl, fun h => ⟨(Option.some.inj h).symm, one_ne_zero⟩⟩

theorem optionSingle_bind (o : Option X) (g : X → Option X) :
    optionSingle k (o.bind g) = (optionSingle k o).sum fun D a => a • optionSingle k (g D) := by
  cases o with
  | none => simp
  | some D => simp [Finsupp.sum_single_index]

end OptionSingle

/-! ## The list model as a linear contraction system -/

variable (k : Type*) [Field k] (Symbol : Type u) (Pos : Type v) [DecidableEq Pos]

/-- **The list model is a linear contraction system** (Paper II at main bf83d994,
Proposition 3.11(2), ALG-023; Definition 3.1, ALG-013). The types are the heads of the items: the
signed symbols `f^s`, with `f^s` complementary to `f^{s̄}`, and `none` for the terms, complementary
to none. The configurations are the lists on positions in `Pos` up to variants fixing positions
(`PlacedConfiguration`), and contraction is the list model's contraction along a matching
(`PlacedConfiguration.contract`), one configuration with coefficient `1`, or `0`. -/
noncomputable def listSystem :
    LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
      (PlacedConfiguration Symbol Pos) where
  Compl := Complementary
  compl_symm := Complementary.symm
  sym := Option.map Prod.snd
  isSome_sym := by
    rintro _ _ ⟨s, f, rfl, rfl⟩
    rfl
  sym_eq := by
    rintro _ _ ⟨s, f, rfl, rfl⟩
    rfl
  positions := PlacedConfiguration.positions
  typ := PlacedConfiguration.typ
  positions_smul := PlacedConfiguration.positions_smul
  typ_smul := PlacedConfiguration.typ_smul
  smul_eq_self := PlacedConfiguration.smul_eq_self
  mul := (· * ·)
  one := 1
  positions_one := PlacedConfiguration.positions_one
  positions_mul _ := PlacedConfiguration.positions_mul _ _
  typ_mul_left _ hp := PlacedConfiguration.typ_mul_of_mem_left hp
  typ_mul_right h hp :=
    PlacedConfiguration.typ_mul_of_mem_right (Finset.disjoint_right.1 h hp) hp
  smul_mul := PlacedConfiguration.smul_mul
  mul_comm_of_disjoint := PlacedConfiguration.mul_comm_of_disjoint
  mul_assoc_of_disjoint _ _ _ := PlacedConfiguration.mul_assoc _ _ _
  one_mul_eq := PlacedConfiguration.one_mul
  contract C N := optionSingle k (C.contract N)
  positions_contract _ _ hD :=
    PlacedConfiguration.positions_of_contract_eq_some (mem_support_optionSingle.1 hD)

variable {k Symbol Pos}

theorem listSystem_contract (C : PlacedConfiguration Symbol Pos) (N : Finset (Sym2 Pos)) :
    (listSystem k Symbol Pos).contract C N = optionSingle k (C.contract N) := rfl

theorem listSystem_mul (C C' : PlacedConfiguration Symbol Pos) :
    (listSystem k Symbol Pos).mul C C' = C * C' := rfl

theorem pairSupport_subset_of_isMatching {C : PlacedConfiguration Symbol Pos}
    {N : Finset (Sym2 Pos)} (h : (listSystem k Symbol Pos).IsMatching C N) :
    pairSupport N ⊆ C.positions := fun p hp => by
  obtain ⟨P, hP, hpP⟩ := mem_pairSupport.1 hp
  exact (h.1 P hP).2.1 p hpP

theorem disjoint_pairSupport_of_isMatching {C : PlacedConfiguration Symbol Pos}
    {N N' : Finset (Sym2 Pos)} (hd : Disjoint N N')
    (h : (listSystem k Symbol Pos).IsMatching C (N ∪ N')) :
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

/-- **(C1)** for the list model (Paper II at main bf83d994, Proposition 3.11(2), ALG-023). -/
theorem listSystem_typesKept : (listSystem k Symbol Pos).TypesKept :=
  fun _ _ _ _ hD _ hp => typ_of_contract_eq_some (mem_support_optionSingle.1 hD) hp

/-- **(C2)** for the list model (Paper II at main bf83d994, Proposition 3.11(2), ALG-023). -/
theorem listSystem_natural : (listSystem k Symbol Pos).Natural := by
  intro π C N _
  rw [listSystem_contract, listSystem_contract, contract_smul, optionSingle_map]

/-- **(C3)** for the list model (Paper II at main bf83d994, Proposition 3.11(2), ALG-023). -/
theorem listSystem_local : (listSystem k Symbol Pos).Local := by
  intro C C' N hd hN
  rw [listSystem_mul, listSystem_contract, listSystem_contract,
    contract_mul hd (pairSupport_subset_of_isMatching hN), optionSingle_map]
  rfl

/-- **(C4)** for the list model (Paper II at main bf83d994, Proposition 3.11(2), ALG-023). -/
theorem listSystem_staged : (listSystem k Symbol Pos).Staged := by
  refine ⟨fun C => ?_, fun C N N' hd h => ?_⟩
  · rw [listSystem_contract, contract_empty, optionSingle_some]
  · rw [listSystem_contract, contract_union C (disjoint_pairSupport_of_isMatching hd h),
      optionSingle_bind]
    rfl

/-- **(U)** for the list model (Paper II at main bf83d994, Proposition 3.11(2), ALG-023): a
contraction is one configuration or nothing. -/
theorem listSystem_unitary : (listSystem k Symbol Pos).Unitary := by
  intro C N _
  rw [listSystem_contract]
  cases C.contract N with
  | none => exact .inl rfl
  | some D => exact .inr ⟨D, rfl⟩

/-! ## Realisation -/

/-- An item with a given head: `f^s(x₀)` for `f^s`, and the variable `x₀` for `none`. -/
def itemOfHead : Option (Sign × Symbol) → Item Symbol
  | none => .term (.var 0)
  | some (s, f) => .literal ⟨s, f, .var 0⟩

theorem head_itemOfHead (a : Option (Sign × Symbol)) : Item.head (itemOfHead a) = a := by
  rcases a with _ | ⟨s, f⟩ <;> rfl

/-- Contraction along a set of pairs in the positions is not nothing when some substitution
solves its equations. -/
theorem contract_isSome {L : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hN : pairSupport N ⊆ L.positions) {ρ : ℕ → Term Symbol}
    (hρ : FiniteUnification.Solves (L.equations N) ρ) : ((mk L).contract N).isSome := by
  rw [contract_mk, PlacedList.contractRep_of_principal hN (PlacedList.principal_unifier ⟨ρ, hρ⟩)]
  rfl

/-- Two literals of one symbol with opposite signs and variables as arguments contract along their
pair. -/
theorem contract_pair_isSome {L : PlacedList Symbol Pos} {p q : Pos}
    (hpq : ({p, q} : Finset Pos) ⊆ L.positions) {s : Sign} {f : Symbol} {x y : ℕ}
    (hp : L.item p = .literal ⟨s, f, .var x⟩) (hq : L.item q = .literal ⟨s.flip, f, .var y⟩) :
    ((mk L).contract {s(p, q)}).isSome := by
  have hsupp : pairSupport {s(p, q)} ⊆ L.positions := fun r hr => by
    obtain ⟨P, hP, hr⟩ := mem_pairSupport.1 hr
    rw [Finset.mem_singleton.1 hP, Sym2.mem_iff] at hr
    exact hpq (by rcases hr with rfl | rfl <;> simp)
  refine contract_isSome hsupp (ρ := fun _ => .var 0)
    (PlacedList.solves_equations_iff.2 fun P hP a ha b hb => ?_)
  rw [Finset.mem_singleton.1 hP] at ha hb
  have key : ∀ r ∈ s(p, q), (Item.arg (L.item r)).subst (fun _ => .var 0) = Term.var 0 := by
    intro r hr
    rcases Sym2.mem_iff.1 hr with rfl | rfl
    · rw [hp]
      rfl
    · rw [hq]
      rfl
  rw [key a ha, key b hb]

variable [Nontrivial Pos]

/-- **(R)** for the list model (Paper II at main bf83d994, Proposition 3.11(2), ALG-023), when
`Pos` has two elements: every type is the type of a configuration on one position, and every two
complementary types are the types of a configuration on two positions that contracts along its
pair. -/
theorem listSystem_realised : (listSystem k Symbol Pos).Realised := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Pos
  refine ⟨fun a => ⟨mk ⟨{p}, fun _ => itemOfHead a⟩, p, rfl, ?_⟩, fun a b hab => ?_⟩
  · exact (typ_mk_of_mem (Finset.mem_singleton_self p)).trans (head_itemOfHead a)
  · obtain ⟨s, f, rfl, rfl⟩ := hab
    let L : PlacedList Symbol Pos := ⟨{p, q}, fun r =>
      if r = p then .literal ⟨s, f, .var 0⟩ else .literal ⟨s.flip, f, .var 0⟩⟩
    refine ⟨mk L, p, q, hpq, rfl, ?_, ?_, ?_⟩
    · exact (typ_mk_of_mem (by simp [L])).trans (by simp [L, Item.head])
    · exact (typ_mk_of_mem (by simp [L])).trans (by simp [L, hpq.symm, Item.head])
    · have h := contract_pair_isSome (L := L) le_rfl (s := s) (f := f) (x := 0) (y := 0)
        (by simp [L]) (by simp [L, hpq.symm])
      rw [listSystem_contract]
      obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 h
      rw [hD, optionSingle_some]
      exact Finsupp.single_ne_zero.2 one_ne_zero

/-- **Products are realised** for the list model (Paper II at main bf83d994, Theorem 5.12(2),
ALG-053, closing sentence), when `Pos` has two elements: the literals `f^s(x)` and `f^{s̄}(y)` on
one position each have a product that contracts along its pair. -/
theorem listSystem_productsRealised : (listSystem k Symbol Pos).ProductsRealised := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Pos
  rintro a b ⟨s, f, rfl, rfl⟩
  let L : PlacedList Symbol Pos := ⟨{p}, fun _ => .literal ⟨s, f, .var 0⟩⟩
  let L' : PlacedList Symbol Pos := ⟨{q}, fun _ => .literal ⟨s.flip, f, .var 1⟩⟩
  have hap : L.Apart L' := by
    intro _ _ _ _ x hx hx'
    simp only [L, L', Item.vars, Term.vars, List.mem_singleton] at hx hx'
    omega
  refine ⟨mk L, mk L', p, q, hpq, rfl, rfl, ?_, ?_, ?_⟩
  · exact (typ_mk_of_mem (Finset.mem_singleton_self p)).trans rfl
  · exact (typ_mk_of_mem (Finset.mem_singleton_self q)).trans rfl
  · rw [listSystem_mul, listSystem_contract, mk_mul_mk_of_apart hap]
    have h := contract_pair_isSome (L := L.glue L') (p := p) (q := q)
      (fun r hr => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hr
        simp only [L, L', PlacedList.glue, Finset.mem_union, Finset.mem_singleton]
        exact hr) (s := s) (f := f) (x := 0) (y := 1)
      (by simp [L, PlacedList.glue]) (by simp [L, L', PlacedList.glue, hpq.symm])
    obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 h
    rw [hD, optionSingle_some]
    exact Finsupp.single_ne_zero.2 one_ne_zero

/-- **The list model satisfies (C1)–(C4), (U) and (R), and its products are realised** (Paper II at
main bf83d994, Proposition 3.11(2), ALG-023, and the closing sentence of Theorem 5.12, ALG-053),
when `Pos` has two elements. -/
theorem listSystem_axioms :
    (listSystem k Symbol Pos).TypesKept ∧ (listSystem k Symbol Pos).Natural ∧
      (listSystem k Symbol Pos).Local ∧ (listSystem k Symbol Pos).Staged ∧
      (listSystem k Symbol Pos).Unitary ∧ (listSystem k Symbol Pos).Realised ∧
      (listSystem k Symbol Pos).ProductsRealised :=
  ⟨listSystem_typesKept, listSystem_natural, listSystem_local, listSystem_staged,
    listSystem_unitary, listSystem_realised, listSystem_productsRealised⟩

/-! ## Consequences for the list model -/

omit [Nontrivial Pos] in
/-- **Theorem 5.6** (Paper II at main bf83d994, ALG-047), *Staging adds multiplicities*, for the
list model, on its configuration algebra: `E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}` for
every requirement set `R`. -/
theorem listSystem_classExpectation_mul_classExpectation [CharZero k]
    (R : Set (Option (Sign × Symbol))) (τ τ' : Symbol → k) (B B' : Set Symbol) :
    (listSystem k Symbol Pos).classExpectation R τ' B' *
        (listSystem k Symbol Pos).classExpectation R τ B =
      (listSystem k Symbol Pos).classExpectation R (τ + τ') (B ∪ B') :=
  (listSystem k Symbol Pos).classExpectation_mul_classExpectation listSystem_typesKept
    listSystem_natural listSystem_staged R τ τ' B B'

omit [Nontrivial Pos] in
/-- **Corollary 5.8(3)** (Paper II at main bf83d994, ALG-049), *the tower*, for the list model at
the requirement set of all types: `E_{B'} E_B = E_{B ∪ B'}` on its whole configuration algebra,
with no condition, since every set of types is in the full regime for that requirement set. -/
theorem listSystem_classExpectation_tower_univ [CharZero k] (B B' : Set Symbol)
    (g : Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) →₀ k) :
    (listSystem k Symbol Pos).classExpectation Set.univ (B'.indicator 1) B'
        ((listSystem k Symbol Pos).classExpectation Set.univ (B.indicator 1) B g) =
      (listSystem k Symbol Pos).classExpectation Set.univ ((B ∪ B').indicator 1) (B ∪ B') g := by
  refine (listSystem k Symbol Pos).classExpectation_tower listSystem_typesKept listSystem_natural
    listSystem_staged (L := Set.univ) ((listSystem k Symbol Pos).full_univ _ _).covering ?_
  have huniv : {c : Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) |
      (listSystem k Symbol Pos).TypesIn Set.univ c.out} = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ => Set.mem_univ _
  rw [huniv, Finsupp.supported_univ]
  exact Submodule.mem_top

/-- **Theorem 5.12(1)** (Paper II at main bf83d994, ALG-053), *exact conditions, image*, for the
list model, when `Pos` has two elements: `E_{B,R}` fixes every element of `Img_{B,R} ∩ Λ_L` exactly
when `L` is in the covering regime for `B` and `R`. -/
theorem listSystem_classExpectation_eq_self_iff {L : Set (Option (Sign × Symbol))}
    {B : Set Symbol} {R : Set (Option (Sign × Symbol))} :
    (∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) |
      (listSystem k Symbol Pos).Kept R B c.out ∧ (listSystem k Symbol Pos).TypesIn L c.out},
        (listSystem k Symbol Pos).classExpectation R (B.indicator 1) B g = g) ↔
      (listSystem k Symbol Pos).Covering L B R :=
  (listSystem k Symbol Pos).classExpectation_eq_self_iff listSystem_natural listSystem_realised

/-- **Theorem 5.12(2)** (Paper II at main bf83d994, ALG-053), *the module law*, for the list model,
when `Pos` has two elements: `E_{B,R}[F G] = E_{B,R}[F] G` holds in classes for all configurations
`F ∈ Λ_L` and `G ∈ Img_{B,R} ∩ Λ_L` on disjoint positions exactly when `L` is in the full regime
for `B` and `R`. -/
theorem listSystem_module_law_iff {L R : Set (Option (Sign × Symbol))} {B : Set Symbol} :
    (∀ F G : PlacedConfiguration Symbol Pos, Disjoint F.positions G.positions →
      (listSystem k Symbol Pos).TypesIn L F → (listSystem k Symbol Pos).Kept R B G →
        (listSystem k Symbol Pos).TypesIn L G →
          toOrbits (G := Equiv.Perm Pos) ((listSystem k Symbol Pos).expectation R (B.indicator 1) B
              (Finsupp.single (F * G) 1)) =
            toOrbits ((listSystem k Symbol Pos).mulRight G
              ((listSystem k Symbol Pos).expectation R (B.indicator 1) B
                (Finsupp.single F 1)))) ↔
      (listSystem k Symbol Pos).Full L B R :=
  (listSystem k Symbol Pos).toOrbits_module_law_iff listSystem_typesKept listSystem_local
    listSystem_productsRealised

omit [Nontrivial Pos] in
/-- **Theorem 5.12(2), first sufficiency** (Paper II at main bf83d994, ALG-053), for the list model:
`E_{B,R}[F G] = E_{B,R}[F] G` for every combination `F` of configurations on positions disjoint
from those of a configuration `G` with no position on `B`. -/
theorem listSystem_expectation_mulRight_of_noPositionOn {R : Set (Option (Sign × Symbol))}
    {B : Set Symbol} {G : PlacedConfiguration Symbol Pos}
    (hG : (listSystem k Symbol Pos).NoPositionOn B G) {F : PlacedConfiguration Symbol Pos →₀ k}
    (hF : F ∈ Finsupp.supported k k {D | Disjoint D.positions G.positions}) :
    (listSystem k Symbol Pos).expectation R (B.indicator 1) B
        ((listSystem k Symbol Pos).mulRight G F) =
      (listSystem k Symbol Pos).mulRight G
        ((listSystem k Symbol Pos).expectation R (B.indicator 1) B F) :=
  (listSystem k Symbol Pos).expectation_mulRight_of_noPositionOn listSystem_local hG hF

/-- **Corollary 5.8(1)** (Paper II at main bf83d994, ALG-049), for the list model, when `Pos` has
two elements: `E_{m,R} = E_{m',R}` on `Λ_L` exactly when `m_f = m'_f` for every `f ∈ Sym_free`, and
`m` and `m'` vanish on the same symbols of `Sym_cov`. -/
theorem listSystem_classMultiplicityExpectation_eq_iff [CharZero k]
    {L R : Set (Option (Sign × Symbol))} {m m' : Symbol → ℕ} :
    (∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) |
      (listSystem k Symbol Pos).TypesIn L c.out},
        (listSystem k Symbol Pos).classMultiplicityExpectation R m g =
          (listSystem k Symbol Pos).classMultiplicityExpectation R m' g) ↔
      (∀ f, (listSystem k Symbol Pos).FreeSymbol L R f → m f = m' f) ∧
        ∀ f, (listSystem k Symbol Pos).CoveredSymbol L R f → (m f = 0 ↔ m' f = 0) :=
  (listSystem k Symbol Pos).classMultiplicityExpectation_eq_iff listSystem_typesKept
    listSystem_natural listSystem_realised

/-- **Corollary 5.8(3)** (Paper II at main bf83d994, ALG-049), *the tower*, for the list model, when
`Pos` has two elements: `E_{B',R} E_{B,R} = E_{B ∪ B',R}` on `Λ_L` exactly when `L` is in the
covering regime for `B ∩ B'` and `R`. -/
theorem listSystem_classExpectation_tower_iff [CharZero k] {L R : Set (Option (Sign × Symbol))}
    {B B' : Set Symbol} :
    (∀ g ∈ Finsupp.supported k k {c : Orbits (Equiv.Perm Pos) (PlacedConfiguration Symbol Pos) |
      (listSystem k Symbol Pos).TypesIn L c.out},
        (listSystem k Symbol Pos).classExpectation R (B'.indicator 1) B'
            ((listSystem k Symbol Pos).classExpectation R (B.indicator 1) B g) =
          (listSystem k Symbol Pos).classExpectation R ((B ∪ B').indicator 1) (B ∪ B') g) ↔
      (listSystem k Symbol Pos).Covering L (B ∩ B') R :=
  (listSystem k Symbol Pos).classExpectation_tower_iff listSystem_typesKept listSystem_natural
    listSystem_staged listSystem_realised

end Contraction
