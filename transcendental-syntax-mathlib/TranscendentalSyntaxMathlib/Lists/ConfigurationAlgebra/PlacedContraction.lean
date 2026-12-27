import TranscendentalSyntaxMathlib.ContractionSystems.ContractionSystem
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.PlacedConfiguration

/-!
# Contraction of configurations on positions

Paper II (Algebra) at main bf83d994, Proposition 3.11(2) (ALG-023): in the list model as a linear
contraction system (Definition 3.1, ALG-013), contraction is the list model's contraction along a
matching, here for configurations on positions (`PlacedConfiguration`). The types are the heads
of the items, and two types are complementary (`Complementary`) when they are literals of one
symbol with opposite signs; the type of a term is complementary to none.

* `PlacedList.equations`: the equation of a pair of positions equates the arguments of its two
  items (`PlacedList.pairEquation`); which item comes first plays no part
  (`PlacedList.solves_equations_iff`).
* `PlacedConfiguration.contract`: contraction along a set of pairs `N`, one configuration or
  nothing. When the pairs lie in the positions and their equations have a unifier, it is the
  configuration of the items at the positions outside the pairs, with a principal unifier applied
  (`PlacedList.contractWith`); it depends neither on the principal unifier
  (`PlacedList.variant_contractWith`) nor on the representing list
  (`PlacedList.contractRep_eq_of_variant`). Otherwise it is nothing.

The laws of Definition 3.1 for this contraction:
* (C1) `typ_of_contract_eq_some`: a contraction keeps the types, since a substitution keeps the
  sign and the symbol of a literal; its positions are those outside the pairs
  (`positions_of_contract_eq_some`).
* (C2) `contract_smul`: `(π • C)/(πN) = π • (C/N)`.
* (C3) `contract_mul`: `(C C')/N = (C/N) C'` when `C` and `C'` have disjoint positions and the
  pairs of `N` lie in the positions of `C`. The proof takes a tidy principal unifier, which fixes
  the variables of `C'` once `C'` is renamed apart.
* (C4) `contract_empty` and `contract_union`: `C/∅ = C`, and `C/(N ∪ N') = (C/N)/N'` when the
  positions of `N` and of `N'` are disjoint, by composing principal unifiers.

None of these laws asks the two positions of a pair to have complementary types, nor the pairs of
one set to be disjoint: (C1) and (C2) hold for every set of pairs, (C3) for every set of pairs in
the positions of the first factor, and (C4) for every two sets of pairs on disjoint positions.

The package declarations used are `pairSupport` and `mem_pairSupport`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); the lists on positions,
`PlacedList` with the fields `positions` and `item`, and `mk.injEq`, `subst`, `transport`, `glue`,
`Apart`, `Variant`, `Variant.of_eqOn` and `Variant.symm`, their variables (`PlacedList.itemVars`
and `PlacedList.mem_itemVars`), and their configurations, `PlacedConfiguration` with `mk`,
`mk_eq_mk`, `ind`, `positions`, `typ`, `typ_mk_of_mem`, `smul_mk`, `exists_apart` and
`mk_mul_mk_of_apart`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`);
`Item.head_subst`, `Item.arg`, `Item.arg_subst`, `Item.vars_eq_arg_vars`, `Item.subst_eq_self` and
`principal_renameEquations` (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`);
`UsedIn`, `Tidy`, `exists_tidy_principal`, `exists_principal` and `exists_perm_of_principal`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Unifier.lean`). The core declarations used
are `FiniteUnification.Equation`, `Solves`, `Principal`, `principal_empty`, `compose`, `transform`,
`renameEquations`, `solves_rename_iff`, `solves_congr_mem`, `principal_congr_mem`,
`solves_append_iff`, `Principal.compose_append` and `Principal.solvable_append_iff`; `Item`,
`Item.rename`, `Item.subst`, `Item.subst_comp`, `Item.subst_congr`, `Item.vars` and
`Item.mem_vars_subst`; `Term`, `Term.var`, `Term.subst` and `Term.vars`; and
`Sign`, `Sign.flip` and `Sign.flip_flip`.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification

universe u v

variable {Symbol : Type u} {Pos : Type v}

/-! ## Complementary types -/

/-- Two types of the list model are *complementary* when they are the heads of literals of one
symbol with opposite signs, `f^s` and `f^{s̄}` (Paper II, Proposition 3.11(2)). The type of a term,
`none`, is complementary to no type. -/
def Complementary (a b : Option (Sign × Symbol)) : Prop :=
  ∃ s f, a = some (s, f) ∧ b = some (s.flip, f)

theorem Complementary.symm {a b : Option (Sign × Symbol)} (h : Complementary a b) :
    Complementary b a := by
  obtain ⟨s, f, rfl, rfl⟩ := h
  exact ⟨s.flip, f, rfl, by rw [Sign.flip_flip]⟩

/-! ## Pairs of positions and their equations -/

theorem mem_sym2_iff_out {P : Sym2 Pos} {r : Pos} : r ∈ P ↔ r = P.out.1 ∨ r = P.out.2 := by
  conv_lhs => rw [← Quot.out_eq P]
  exact Sym2.mem_iff

/-- Principality depends only on the solutions of a system. -/
theorem principal_congr_solves {E E' : List (Equation Symbol)}
    (h : ∀ ρ, Solves E ρ ↔ Solves E' ρ) (μ : ℕ → Term Symbol) :
    Principal E μ ↔ Principal E' μ := by
  unfold Principal
  simp only [h]

namespace PlacedList

/-- The equation of a pair of positions: the arguments of its two items. Which of the two comes
first plays no part (`solves_equations_iff`). -/
noncomputable def pairEquation (L : PlacedList Symbol Pos) (P : Sym2 Pos) : Equation Symbol :=
  (Item.arg (L.item P.out.1), Item.arg (L.item P.out.2))

/-- The equations of a set of pairs of positions. -/
noncomputable def equations (L : PlacedList Symbol Pos) (N : Finset (Sym2 Pos)) :
    List (Equation Symbol) :=
  N.toList.map L.pairEquation

theorem mem_equations {L : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)} {q : Equation Symbol} :
    q ∈ L.equations N ↔ ∃ P ∈ N, L.pairEquation P = q := by
  simp [equations]

/-- A substitution solves the equations of a set of pairs exactly when it makes equal the
arguments of the items at the two positions of every pair. -/
theorem solves_equations_iff {L : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    {ρ : ℕ → Term Symbol} :
    Solves (L.equations N) ρ ↔
      ∀ P ∈ N, ∀ p ∈ P, ∀ q ∈ P,
        (Item.arg (L.item p)).subst ρ = (Item.arg (L.item q)).subst ρ := by
  constructor
  · intro h P hP
    have hP' := h _ (mem_equations.2 ⟨P, hP, rfl⟩)
    have key : ∀ r ∈ P,
        (Item.arg (L.item r)).subst ρ = (Item.arg (L.item P.out.1)).subst ρ := by
      intro r hr
      rcases mem_sym2_iff_out.1 hr with rfl | rfl
      · rfl
      · exact hP'.symm
    intro p hp q hq
    rw [key p hp, key q hq]
  · intro h e he
    obtain ⟨P, hP, rfl⟩ := mem_equations.1 he
    exact h P hP _ (Sym2.out_fst_mem P) _ (Sym2.out_snd_mem P)

/-- A variable used by the equations of a set of pairs is a variable of an item at a position of
one of the pairs. -/
theorem exists_of_usedIn {L : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)} {x : ℕ}
    (h : UsedIn x (L.equations N)) : ∃ P ∈ N, ∃ p ∈ P, x ∈ (L.item p).vars := by
  obtain ⟨q, hq, hx⟩ := h
  obtain ⟨P, hP, rfl⟩ := mem_equations.1 hq
  rcases hx with hx | hx
  · exact ⟨P, hP, _, Sym2.out_fst_mem P, by rw [Item.vars_eq_arg_vars]; exact hx⟩
  · exact ⟨P, hP, _, Sym2.out_snd_mem P, by rw [Item.vars_eq_arg_vars]; exact hx⟩

/-- The variables of an item after a tidy unifier of the equations of a set of pairs: those of the
item, or of an item at a position of one of the pairs. -/
theorem mem_vars_subst_of_tidy {L : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    {θ : ℕ → Term Symbol} (ht : Tidy (L.equations N) θ) {x : Item Symbol} {y : ℕ}
    (hy : y ∈ (x.subst θ).vars) :
    y ∈ x.vars ∨ ∃ P ∈ N, ∃ p ∈ P, y ∈ (L.item p).vars := by
  obtain ⟨z, hz, hyz⟩ := TranscendentalSyntax.Item.mem_vars_subst.1 hy
  by_cases hzE : UsedIn z (L.equations N)
  · exact .inr (exists_of_usedIn (ht.2 z hzE y hyz))
  · rw [ht.1 z hzE] at hyz
    simp only [Term.vars, List.mem_singleton] at hyz
    exact .inl (hyz ▸ hz)

open Classical in
/-- A principal unifier of the equations of a set of pairs, when they have one. -/
noncomputable def unifier (L : PlacedList Symbol Pos) (N : Finset (Sym2 Pos)) :
    ℕ → Term Symbol :=
  if h : ∃ θ, Principal (L.equations N) θ then h.choose else Term.var

theorem principal_unifier {L : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (h : ∃ ρ, Solves (L.equations N) ρ) : Principal (L.equations N) (L.unifier N) := by
  have hex : ∃ θ, Principal (L.equations N) θ := exists_principal h
  simp only [unifier, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Renaming the items renames the equations, when the pairs lie in the positions. -/
theorem equations_of_rename {L L' : PlacedList Symbol Pos} {σ : Equiv.Perm ℕ}
    (hσ : ∀ p ∈ L.positions, L'.item p = (L.item p).rename σ) {N : Finset (Sym2 Pos)}
    (hN : ∀ P ∈ N, ∀ p ∈ P, p ∈ L.positions) :
    L'.equations N = renameEquations σ (L.equations N) := by
  simp only [equations, renameEquations, transform, List.map_map]
  refine List.map_congr_left fun P hP => ?_
  have hP' : P ∈ N := Finset.mem_toList.1 hP
  simp only [Function.comp_apply, pairEquation, hσ _ (hN P hP' _ (Sym2.out_fst_mem P)),
    hσ _ (hN P hP' _ (Sym2.out_snd_mem P)), TranscendentalSyntax.Item.rename, Item.arg_subst]

/-- Two lists that agree at the positions of the pairs have the same equations. -/
theorem equations_congr {L L' : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (h : ∀ P ∈ N, ∀ p ∈ P, L'.item p = L.item p) : L'.equations N = L.equations N := by
  simp only [equations]
  refine List.map_congr_left fun P hP => ?_
  have hP' : P ∈ N := Finset.mem_toList.1 hP
  simp only [pairEquation, h P hP' _ (Sym2.out_fst_mem P), h P hP' _ (Sym2.out_snd_mem P)]

theorem equations_empty (L : PlacedList Symbol Pos) : L.equations ∅ = [] := by
  simp [equations]

theorem mem_equations_union {L : PlacedList Symbol Pos} {N N' : Finset (Sym2 Pos)}
    [DecidableEq Pos] {q : Equation Symbol} :
    q ∈ L.equations (N ∪ N') ↔ q ∈ L.equations N ++ L.equations N' := by
  simp only [List.mem_append, mem_equations, Finset.mem_union]
  constructor
  · rintro ⟨P, hP | hP, rfl⟩
    · exact .inl ⟨P, hP, rfl⟩
    · exact .inr ⟨P, hP, rfl⟩
  · rintro (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
    · exact ⟨P, .inl hP, rfl⟩
    · exact ⟨P, .inr hP, rfl⟩

/-- The equations of a set of pairs after a substitution applied to every item. -/
theorem equations_subst (L : PlacedList Symbol Pos) (θ : ℕ → Term Symbol)
    (N : Finset (Sym2 Pos)) : (L.subst θ).equations N = transform θ (L.equations N) := by
  simp only [equations, transform, List.map_map]
  refine List.map_congr_left fun P _ => ?_
  simp only [Function.comp_apply, pairEquation, PlacedList.subst, Item.arg_subst]

variable [DecidableEq Pos]

/-- The list left by contracting the pairs of `N` with the substitution `θ`: the positions outside
the pairs, with `θ` applied to every item. -/
def contractWith (L : PlacedList Symbol Pos) (N : Finset (Sym2 Pos)) (θ : ℕ → Term Symbol) :
    PlacedList Symbol Pos :=
  ⟨L.positions \ pairSupport N, fun p => (L.item p).subst θ⟩

/-- The contraction does not depend on the principal unifier. -/
theorem variant_contractWith {L : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    {θ θ' : ℕ → Term Symbol} (hθ : Principal (L.equations N) θ)
    (hθ' : Principal (L.equations N) θ') :
    Variant (L.contractWith N θ) (L.contractWith N θ') := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_of_principal hθ hθ' L.itemVars
  refine ⟨rfl, σ, fun p hp => ?_⟩
  have hpL : p ∈ L.positions := (Finset.mem_sdiff.1 hp).1
  simp only [contractWith, TranscendentalSyntax.Item.rename, TranscendentalSyntax.Item.subst_comp]
  refine TranscendentalSyntax.Item.subst_congr fun x hx => ?_
  rw [hσ x (mem_itemVars.2 ⟨p, hpL, hx⟩)]
  rfl

open Classical in
/-- Contraction along a set of pairs, on a representing list: when the pairs lie in the positions
and their equations have a unifier, the list contracted with a principal unifier; otherwise
nothing. -/
noncomputable def contractRep (N : Finset (Sym2 Pos)) (L : PlacedList Symbol Pos) :
    Option (PlacedConfiguration Symbol Pos) :=
  if pairSupport N ⊆ L.positions ∧ ∃ ρ, Solves (L.equations N) ρ then
    some (PlacedConfiguration.mk (L.contractWith N (L.unifier N)))
  else none

theorem contractRep_of_principal {N : Finset (Sym2 Pos)} {L : PlacedList Symbol Pos}
    (hN : pairSupport N ⊆ L.positions) {θ : ℕ → Term Symbol}
    (hθ : Principal (L.equations N) θ) :
    contractRep N L = some (PlacedConfiguration.mk (L.contractWith N θ)) := by
  have hs : ∃ ρ, Solves (L.equations N) ρ := ⟨θ, hθ.1⟩
  simp only [contractRep, hN, hs, and_self, ↓reduceIte]
  exact congrArg some
    (PlacedConfiguration.mk_eq_mk.2 (variant_contractWith (principal_unifier hs) hθ))

theorem contractRep_of_not_subset {N : Finset (Sym2 Pos)} {L : PlacedList Symbol Pos}
    (hN : ¬ pairSupport N ⊆ L.positions) : contractRep N L = none := by
  simp only [contractRep, hN, false_and, ↓reduceIte]

theorem contractRep_of_not_solvable {N : Finset (Sym2 Pos)} {L : PlacedList Symbol Pos}
    (h : ¬ ∃ ρ, Solves (L.equations N) ρ) : contractRep N L = none := by
  simp only [contractRep, h, and_false, ↓reduceIte]

theorem eq_of_contractRep_eq_some {N : Finset (Sym2 Pos)} {L : PlacedList Symbol Pos}
    {D : PlacedConfiguration Symbol Pos} (h : contractRep N L = some D) :
    pairSupport N ⊆ L.positions ∧ ∃ θ, Principal (L.equations N) θ ∧
      D = PlacedConfiguration.mk (L.contractWith N θ) := by
  by_cases hc : pairSupport N ⊆ L.positions ∧ ∃ ρ, Solves (L.equations N) ρ
  · refine ⟨hc.1, L.unifier N, principal_unifier hc.2, ?_⟩
    rw [contractRep_of_principal hc.1 (principal_unifier hc.2)] at h
    exact (Option.some.inj h).symm
  · simp only [contractRep, hc, ↓reduceIte, reduceCtorEq] at h

/-- Contraction on representatives does not depend on the representative. -/
theorem contractRep_eq_of_variant {N : Finset (Sym2 Pos)} {L L' : PlacedList Symbol Pos}
    (h : Variant L L') : contractRep N L = contractRep N L' := by
  obtain ⟨hpos, σ, hσ⟩ := h
  by_cases hN : pairSupport N ⊆ L.positions
  · have hN' : pairSupport N ⊆ L'.positions := hpos ▸ hN
    have heq := equations_of_rename hσ (N := N) fun P hP p hp =>
      hN (mem_pairSupport.2 ⟨P, hP, hp⟩)
    by_cases hs : ∃ ρ, Solves (L.equations N) ρ
    · have hθ := principal_unifier hs
      have hθ' : Principal (L'.equations N) fun x => L.unifier N (σ.symm x) := by
        rw [heq]
        exact principal_renameEquations σ hθ
      rw [contractRep_of_principal hN hθ, contractRep_of_principal hN' hθ']
      refine congrArg some (PlacedConfiguration.mk_eq_mk.2
        (Variant.of_eqOn (by simp only [contractWith, hpos]) fun p hp => ?_))
      have hpL : p ∈ L.positions := (Finset.mem_sdiff.1 hp).1
      simp only [contractWith, hσ p hpL, TranscendentalSyntax.Item.rename,
        TranscendentalSyntax.Item.subst_comp]
      refine TranscendentalSyntax.Item.subst_congr fun x _ => ?_
      simp
    · have hs' : ¬ ∃ ρ, Solves (L'.equations N) ρ := by
        rintro ⟨ρ, hρ⟩
        rw [heq, solves_rename_iff] at hρ
        exact hs ⟨_, hρ⟩
      rw [contractRep_of_not_solvable hs, contractRep_of_not_solvable hs']
  · have hN' : ¬ pairSupport N ⊆ L'.positions := hpos ▸ hN
    rw [contractRep_of_not_subset hN, contractRep_of_not_subset hN']

end PlacedList

/-! ## Contraction of configurations on positions -/

namespace PlacedConfiguration

variable [DecidableEq Pos]

/-- **Contraction along a set of pairs** (Paper II, Proposition 3.11(2), ALG-023; the list model's
contraction along a matching): when the pairs lie in the positions of `C` and the equations
between the arguments of their items have a unifier, the configuration of the items at the
positions outside the pairs, with a principal unifier applied; otherwise nothing. -/
noncomputable def contract (C : PlacedConfiguration Symbol Pos) (N : Finset (Sym2 Pos)) :
    Option (PlacedConfiguration Symbol Pos) :=
  Quotient.liftOn C (PlacedList.contractRep N) fun _ _ h => PlacedList.contractRep_eq_of_variant h

theorem contract_mk (L : PlacedList Symbol Pos) (N : Finset (Sym2 Pos)) :
    (mk L).contract N = PlacedList.contractRep N L := rfl

/-- The positions of a contraction are those outside the pairs. -/
theorem positions_of_contract_eq_some {C D : PlacedConfiguration Symbol Pos}
    {N : Finset (Sym2 Pos)} (h : C.contract N = some D) :
    D.positions = C.positions \ pairSupport N := by
  induction C using ind with
  | h L =>
    obtain ⟨-, θ, -, rfl⟩ := PlacedList.eq_of_contractRep_eq_some h
    rfl

/-- **(C1)** for the list model: a contraction keeps the types at its positions, since a
substitution keeps the sign and the symbol of a literal. -/
theorem typ_of_contract_eq_some {C D : PlacedConfiguration Symbol Pos}
    {N : Finset (Sym2 Pos)} (h : C.contract N = some D) {p : Pos} (hp : p ∈ D.positions) :
    D.typ p = C.typ p := by
  induction C using ind with
  | h L =>
    obtain ⟨-, θ, -, rfl⟩ := PlacedList.eq_of_contractRep_eq_some h
    have hpL : p ∈ L.positions := (Finset.mem_sdiff.1 hp).1
    rw [typ_mk_of_mem hp, typ_mk_of_mem hpL]
    exact Item.head_subst θ (L.item p)

theorem pairSupport_image_map (π : Equiv.Perm Pos) (N : Finset (Sym2 Pos)) :
    pairSupport (N.image (Sym2.map π)) = (pairSupport N).map π.toEmbedding := by
  ext p
  rw [mem_pairSupport, Finset.mem_map_equiv, mem_pairSupport]
  constructor
  · rintro ⟨P', hP', hp⟩
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hp
    exact ⟨P, hP, by simpa using ha⟩
  · rintro ⟨P, hP, hp⟩
    exact ⟨_, Finset.mem_image_of_mem _ hP, Sym2.mem_map.2 ⟨π.symm p, hp, by simp⟩⟩

theorem solves_equations_transport (π : Equiv.Perm Pos) (L : PlacedList Symbol Pos)
    (N : Finset (Sym2 Pos)) (ρ : ℕ → Term Symbol) :
    Solves ((L.transport π).equations (N.image (Sym2.map π))) ρ ↔
      Solves (L.equations N) ρ := by
  rw [PlacedList.solves_equations_iff, PlacedList.solves_equations_iff]
  constructor
  · intro h P hP a ha b hb
    have := h _ (Finset.mem_image_of_mem _ hP) (π a) (Sym2.mem_map.2 ⟨a, ha, rfl⟩) (π b)
      (Sym2.mem_map.2 ⟨b, hb, rfl⟩)
    simpa [PlacedList.transport] using this
  · intro h P' hP' p hp q hq
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hp
    obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 hq
    simpa [PlacedList.transport] using h P hP a ha b hb

/-- **(C2)** for the list model: contraction commutes with the permutations of the positions,
`(π • C)/(πN) = π • (C/N)`, for every set of pairs. -/
theorem contract_smul (π : Equiv.Perm Pos) (C : PlacedConfiguration Symbol Pos)
    (N : Finset (Sym2 Pos)) :
    (π • C).contract (N.image (Sym2.map π)) = (C.contract N).map (π • ·) := by
  induction C using ind with
  | h L =>
    rw [smul_mk, contract_mk, contract_mk]
    have hsub : pairSupport (N.image (Sym2.map π)) ⊆ (L.transport π).positions ↔
        pairSupport N ⊆ L.positions := by
      rw [pairSupport_image_map]
      exact Finset.map_subset_map
    have hsolves := solves_equations_transport π L N
    by_cases hN : pairSupport N ⊆ L.positions
    · by_cases hs : ∃ ρ, Solves (L.equations N) ρ
      · have hθ := PlacedList.principal_unifier hs
        have hθ' : Principal ((L.transport π).equations (N.image (Sym2.map π)))
            (L.unifier N) := (principal_congr_solves hsolves _).2 hθ
        rw [PlacedList.contractRep_of_principal hN hθ,
          PlacedList.contractRep_of_principal (hsub.2 hN) hθ', Option.map_some, smul_mk]
        congr 2
        simp only [PlacedList.contractWith, PlacedList.transport, pairSupport_image_map,
          Finset.map_sdiff]
      · have hs' : ¬ ∃ ρ, Solves ((L.transport π).equations (N.image (Sym2.map π))) ρ :=
          fun ⟨ρ, hρ⟩ => hs ⟨ρ, (hsolves ρ).1 hρ⟩
        rw [PlacedList.contractRep_of_not_solvable hs,
          PlacedList.contractRep_of_not_solvable hs', Option.map_none]
    · rw [PlacedList.contractRep_of_not_subset hN,
        PlacedList.contractRep_of_not_subset (fun h => hN (hsub.1 h)), Option.map_none]

/-- A tidy unifier keeps the variables of the items apart from the pairs. -/
theorem apart_contractWith {L L' : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    {θ : ℕ → Term Symbol} (ht : Tidy (L.equations N) θ) (hN : pairSupport N ⊆ L.positions)
    (hap : L.Apart L') : (L.contractWith N θ).Apart L' := by
  intro p hp q hq x hx
  have hpL : p ∈ L.positions := (Finset.mem_sdiff.1 hp).1
  rcases PlacedList.mem_vars_subst_of_tidy ht hx with hx | ⟨P, hP, r, hr, hx⟩
  · exact hap p hpL q hq x hx
  · exact hap r (hN (mem_pairSupport.2 ⟨P, hP, hr⟩)) q hq x hx

/-- A tidy unifier fixes the items of a list apart. -/
theorem subst_eq_self_of_apart {L L' : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    {θ : ℕ → Term Symbol} (ht : Tidy (L.equations N) θ) (hN : pairSupport N ⊆ L.positions)
    (hap : L.Apart L') {q : Pos} (hq : q ∈ L'.positions) : (L'.item q).subst θ = L'.item q := by
  refine Item.subst_eq_self fun x hx => ht.1 x fun hxE => ?_
  obtain ⟨P, hP, r, hr, hxr⟩ := PlacedList.exists_of_usedIn hxE
  exact hap r (hN (mem_pairSupport.2 ⟨P, hP, hr⟩)) q hq x hxr hx

/-- **(C3)** for the list model: `(C C')/N = (C/N) C'` for every set of pairs `N` in the positions
of `C`, when `C` and `C'` have disjoint positions. -/
theorem contract_mul {C C' : PlacedConfiguration Symbol Pos} {N : Finset (Sym2 Pos)}
    (hd : Disjoint C.positions C'.positions) (hN : pairSupport N ⊆ C.positions) :
    (C * C').contract N = (C.contract N).map (· * C') := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L₀ =>
      obtain ⟨L', hL', hap⟩ := exists_apart L L₀
      rw [← hL'] at hd ⊢
      have hN' : pairSupport N ⊆ (L.glue L').positions :=
        hN.trans Finset.subset_union_left
      have heq : (L.glue L').equations N = L.equations N :=
        PlacedList.equations_congr fun P hP p hp => by
          have hpL : p ∈ L.positions := hN (mem_pairSupport.2 ⟨P, hP, hp⟩)
          simp only [PlacedList.glue, hpL, ↓reduceIte]
      rw [mk_mul_mk_of_apart hap, contract_mk, contract_mk]
      by_cases hs : ∃ ρ, Solves (L.equations N) ρ
      · obtain ⟨θ, hθ, ht⟩ := exists_tidy_principal hs
        rw [PlacedList.contractRep_of_principal hN' (heq ▸ hθ),
          PlacedList.contractRep_of_principal hN hθ, Option.map_some,
          mk_mul_mk_of_apart (apart_contractWith ht hN hap)]
        refine congrArg some (mk_eq_mk.2 (PlacedList.Variant.of_eqOn ?_ fun p hp => ?_))
        · ext p
          simp only [PlacedList.contractWith, PlacedList.glue, Finset.mem_sdiff,
            Finset.mem_union]
          constructor
          · rintro ⟨hp | hp, hpN⟩
            · exact .inl ⟨hp, hpN⟩
            · exact .inr hp
          · rintro (⟨hp, hpN⟩ | hp)
            · exact ⟨.inl hp, hpN⟩
            · exact ⟨.inr hp, fun hpN => Finset.disjoint_left.1 hd (hN hpN) hp⟩
        · simp only [PlacedList.contractWith, PlacedList.glue, Finset.mem_sdiff,
            Finset.mem_union] at hp ⊢
          by_cases hpL : p ∈ L.positions
          · have hpN : p ∉ pairSupport N := hp.2
            simp only [hpL, hpN, not_false_eq_true, and_self, ↓reduceIte]
          · have hpL' : p ∈ L'.positions := hp.1.resolve_left hpL
            simp only [hpL, false_and, ↓reduceIte]
            exact (subst_eq_self_of_apart ht hN hap hpL').symm
      · rw [PlacedList.contractRep_of_not_solvable (heq ▸ hs),
          PlacedList.contractRep_of_not_solvable hs, Option.map_none]

/-- **(C4)**, first part, for the list model: `C/∅ = C`. -/
theorem contract_empty (C : PlacedConfiguration Symbol Pos) : C.contract ∅ = some C := by
  induction C using ind with
  | h L =>
    have hθ : Principal (L.equations ∅) Term.var := by
      rw [PlacedList.equations_empty]
      exact principal_empty
    rw [contract_mk, PlacedList.contractRep_of_principal (by simp [pairSupport]) hθ]
    refine congrArg some (mk_eq_mk.2 (PlacedList.Variant.symm
      (PlacedList.Variant.of_eqOn (by simp [PlacedList.contractWith, pairSupport]) fun p _ => ?_)))
    simp [PlacedList.contractWith]

theorem pairSupport_union (N N' : Finset (Sym2 Pos)) :
    pairSupport (N ∪ N') = pairSupport N ∪ pairSupport N' :=
  Finset.union_biUnion

/-- **(C4)**, second part, for the list model: `C/(N ∪ N') = (C/N)/N'` for all sets of pairs `N`
and `N'` whose positions are disjoint. -/
theorem contract_union (C : PlacedConfiguration Symbol Pos) {N N' : Finset (Sym2 Pos)}
    (h : Disjoint (pairSupport N) (pairSupport N')) :
    C.contract (N ∪ N') = (C.contract N).bind fun D => D.contract N' := by
  induction C using ind with
  | h L =>
    rw [contract_mk, contract_mk]
    have hsolves : ∀ ρ, Solves (L.equations (N ∪ N')) ρ ↔
        Solves (L.equations N ++ L.equations N') ρ :=
      solves_congr_mem fun _ => PlacedList.mem_equations_union
    by_cases hN : pairSupport N ⊆ L.positions
    · by_cases hs : ∃ ρ, Solves (L.equations N) ρ
      · have hθ := PlacedList.principal_unifier hs
        rw [PlacedList.contractRep_of_principal hN hθ, Option.bind_some, contract_mk]
        set θ := L.unifier N
        have hsub : pairSupport N' ⊆ L.positions ↔
            pairSupport N' ⊆ (L.contractWith N θ).positions := by
          constructor
          · intro h' p hp
            exact Finset.mem_sdiff.2 ⟨h' hp, Finset.disjoint_right.1 h hp⟩
          · intro h' p hp
            exact (Finset.mem_sdiff.1 (h' hp)).1
        have heq : (L.contractWith N θ).equations N' = transform θ (L.equations N') :=
          (L.equations_subst θ N').symm ▸ rfl
        by_cases hN' : pairSupport N' ⊆ L.positions
        · have hU : pairSupport (N ∪ N') ⊆ L.positions := by
            rw [pairSupport_union]
            exact Finset.union_subset hN hN'
          by_cases hs' : ∃ ν, Solves (transform θ (L.equations N')) ν
          · obtain ⟨τ, hτ⟩ := exists_principal hs'
            have hcomp : Principal (L.equations (N ∪ N')) (compose θ τ) :=
              (principal_congr_mem (fun _ => PlacedList.mem_equations_union) _).2
                (hθ.compose_append hτ)
            rw [PlacedList.contractRep_of_principal hU hcomp,
              PlacedList.contractRep_of_principal (hsub.1 hN') (heq ▸ hτ)]
            refine congrArg some (congrArg mk ?_)
            simp only [PlacedList.contractWith, PlacedList.mk.injEq]
            refine ⟨?_, ?_⟩
            · ext p
              simp only [pairSupport_union, Finset.mem_sdiff, Finset.mem_union]
              tauto
            · funext p
              rw [TranscendentalSyntax.Item.subst_comp]
              rfl
          · have hnot : ¬ ∃ ρ, Solves (L.equations (N ∪ N')) ρ := fun ⟨ρ, hρ⟩ =>
              hs' ((hθ.solvable_append_iff).1 ⟨ρ, (hsolves ρ).1 hρ⟩)
            rw [PlacedList.contractRep_of_not_solvable hnot,
              PlacedList.contractRep_of_not_solvable (by rwa [heq])]
        · have hU : ¬ pairSupport (N ∪ N') ⊆ L.positions := by
            rw [pairSupport_union]
            exact fun h' => hN' (Finset.union_subset_right h')
          rw [PlacedList.contractRep_of_not_subset hU,
            PlacedList.contractRep_of_not_subset (fun h' => hN' (hsub.2 h'))]
      · have hnot : ¬ ∃ ρ, Solves (L.equations (N ∪ N')) ρ := fun ⟨ρ, hρ⟩ =>
          hs ⟨ρ, (solves_append_iff _ _ ρ).1 ((hsolves ρ).1 hρ) |>.1⟩
        rw [PlacedList.contractRep_of_not_solvable hs, Option.bind_none,
          PlacedList.contractRep_of_not_solvable hnot]
    · have hU : ¬ pairSupport (N ∪ N') ⊆ L.positions := by
        rw [pairSupport_union]
        exact fun h' => hN (Finset.union_subset_left h')
      rw [PlacedList.contractRep_of_not_subset hN, Option.bind_none,
        PlacedList.contractRep_of_not_subset hU]

end PlacedConfiguration

end Contraction
