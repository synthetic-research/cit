import TranscendentalSyntaxMathlib.ContractionSystems.Independence
import TranscendentalSyntaxMathlib.ContractionSystems.RequiredPositionSeries

/-!
# The correspondence fails for `C_e`

Paper II (Algebra) at main 1bc4e5e9, the Proposition "Coherence does not give locality", being
placed in Paper II Section 3, part (3): for the system `C_e` (`annihilatingSystem`), which satisfies
(C1), (C2), (C4), (U) and (R) but not (C3), the contraction correspondence (Theorem 3.10, ALG-022)
fails. For the groupoid `X` of the two configurations `[a⁺, a⁻]` and `[e]` with weights and degrees
`1`, so that `μ(X) = z[a⁺, a⁻] + z[e]`, and for `x := [e]`,
`cp_{a,𝕋} e^{D_a} e^{μ(X)} = e^{zx} + z/(1 - z)`; in degree `2` its logarithm has the coefficient
`1/2 - x`, while the right side of the theorem, `zx - log(1 - z)`, has `1/2`. The series are those
of the configuration algebra `Λ(C_e)` (the paragraph after Lemma 3.2, ALG-014), with `exp` and
`log` of Definition 3.3 (ALG-015).

* `TypedSet.count`: the number of positions of a typed set of a given type, with its behaviour
  under transport, union and removal of positions.
* `annihilatingSystem_project_locExp_single`: `cp_{a,𝕋} e^{D_a}` on one configuration of `C_e`
  with `n₊` positions of type `a⁺`, `n₋` of type `a⁻` and `nₑ` of type `e` is the configuration
  itself when `n₊ = n₋ = 0`, `n₊! [ ]` when `n₊ = n₋ ≠ 0` and `nₑ = 0`, and `0` otherwise. The proof
  is the recursion of the Proposition "One required position at a time", being placed in Paper II
  Section 4, part (1) (`project_locExp_contraction_single`), which needs only (C1) and (C4).
* `annihilatingSystem_algebraExpectation_pow_mul_pow`: in `Λ(C_e)`,
  `cp_{a,𝕋} e^{D_a} ([a⁺, a⁻]^m [e]^l)` is `[e]^l` when `m = 0`, `m!` when `m ≠ 0` and `l = 0`, and
  `0` otherwise.
* `annihilatingSystem_algebraExpectation_seriesExp`: **the displayed identity**,
  `cp_{a,𝕋} e^{D_a} e^{z[a⁺, a⁻] + z[e]} = e^{z[e]} + z/(1 - z)`.
* `annihilatingSystem_coeff_two_seriesLog`: its logarithm has the coefficient `1/2 - [e]` in degree
  `2`; so (`annihilatingSystem_seriesLog_ne`) it is not `z[e] - log(1 - z)`.

That `z[e] - log(1 - z)` is the right side of Theorem 3.10 for `X` is computed by hand, as in the
paper: the classes of connected interactions of `X` on `a` that are complete for every type are
one copy of `[e]`, with the value `[e]`, and, for each `k ≥ 1`, `k` copies of `[a⁺, a⁻]` joined in
a cycle, with the value `[ ]` and `k` automorphisms; so the right side is
`z[e] + ∑_{k ≥ 1} z^k / k`. The package does not have the interactions of a groupoid over the
configurations of an abstract system.

The package declarations used are `LinearContractionSystem` with `IsPair`, `IsPairOf` and
`pairSupport` (`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`);
`weighted`, `weighted_single`, `locallyNilpotent_weighted`, `pairs`, `mem_pairs`, `contraction`,
`Required`, `Kept`, `project` and `project_single_of_kept`
(`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`); `LocallyNilpotent`,
`locExp` and `locExp_apply_of_apply_eq_zero`
(`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`);
`TypedSet` with `positions_smul`, `typ_smul`, `empty`, `single`, `union`, `erase` and
`eq_empty_of_positions_eq_empty`, `WitnessType` with `Compl`, `compl_symm` and `sym`, `plusMinus`,
`pairSupport_singleton` and `typ_ne_e_of_mem_pair`
(`TranscendentalSyntaxMathlib/ContractionSystems/TypedSets.lean`); `Annihilates`,
`annihilatingWeight`, `annihilatingSystem`, `annihilatingSystem_contract`,
`annihilatingSystem_typesKept`, `annihilatingSystem_natural` and `annihilatingSystem_staged`
(`TranscendentalSyntaxMathlib/ContractionSystems/Independence.lean`);
`project_locExp_contraction_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPosition.lean`); `classOf`,
`classOf_eq_classOf_iff`, `exists_classOf_eq`, `classOf_mul_classOf`, `ClassAlgebra` and
`toClassAlgebra_single` (`TranscendentalSyntaxMathlib/ContractionSystems/ClassAlgebra.lean`);
`algebraExpectation` and `algebraExpectation_toClassAlgebra`
(`TranscendentalSyntaxMathlib/ContractionSystems/RequiredPositionSeries.lean`); `coefficientwise`
and `coeff_coefficientwise`
(`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); and `seriesExp`,
`seriesLog`, `coeff_seriesExp`, `coeff_seriesLog` and `constantCoeff_seriesExp`
(`TranscendentalSyntaxMathlib/Algebra/PowerSeries.lean`). No core declaration is used.
-/

namespace Contraction

open Finset PowerSeries MultiplicityOperators WitnessType

/-! ## The types of a typed set, counted -/

namespace TypedSet

variable {Pos : Type*}

/-- The number of positions of `C` of the type `a`. -/
def count (C : TypedSet WitnessType Pos) (a : WitnessType) : ℕ :=
  #(C.positions.filter fun p => C.typ p = a)

/-- Transport keeps the number of positions of each type. -/
theorem count_smul (π : Equiv.Perm Pos) (C : TypedSet WitnessType Pos) (a : WitnessType) :
    (π • C).count a = C.count a := by
  unfold count
  rw [positions_smul, filter_map, card_map]
  congr 1
  refine filter_congr fun p _ => ?_
  simp

/-- The empty typed set has no position of any type. -/
@[simp] theorem count_empty (a : WitnessType) :
    (empty : TypedSet WitnessType Pos).count a = 0 := by
  simp only [count, card_eq_zero, filter_eq_empty_iff]
  intro p hp
  exact absurd hp (notMem_empty p)

/-- A typed set has only positions of type `e` exactly when it has none of type `a⁺` or `a⁻`. -/
theorem forall_typ_eq_e_iff (C : TypedSet WitnessType Pos) :
    (∀ p ∈ C.positions, C.typ p = e) ↔ C.count plus = 0 ∧ C.count minus = 0 := by
  simp only [count, card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h
    exact ⟨fun p hp hpl => absurd ((h p hp).symm.trans hpl) (by decide),
      fun p hp hmi => absurd ((h p hp).symm.trans hmi) (by decide)⟩
  · rintro ⟨hpl, hmi⟩ p hp
    cases h : C.typ p with
    | plus => exact absurd h (hpl hp)
    | minus => exact absurd h (hmi hp)
    | e => rfl

/-- A typed set with only positions of type `e` is nonempty exactly when it has one of type `e`. -/
theorem positions_nonempty_iff_of_forall {C : TypedSet WitnessType Pos}
    (h : ∀ p ∈ C.positions, C.typ p = e) : C.positions.Nonempty ↔ C.count e ≠ 0 := by
  rw [count, filter_true_of_mem h, ← card_pos, Nat.pos_iff_ne_zero]

/-- A type that is counted is the type of a position. -/
theorem exists_of_count_ne_zero {C : TypedSet WitnessType Pos} {a : WitnessType}
    (h : C.count a ≠ 0) : ∃ p ∈ C.positions, C.typ p = a := by
  obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩

/-- The type of a position is counted. -/
theorem count_ne_zero_of_mem {C : TypedSet WitnessType Pos} {p : Pos} {a : WitnessType}
    (hp : p ∈ C.positions) (h : C.typ p = a) : C.count a ≠ 0 :=
  card_ne_zero_of_mem (mem_filter.2 ⟨hp, h⟩)

variable [DecidableEq Pos]

/-- The union of typed sets on disjoint positions adds the numbers of positions of each type. -/
theorem count_union {C D : TypedSet WitnessType Pos} (h : Disjoint C.positions D.positions)
    (a : WitnessType) : (C.union D).count a = C.count a + D.count a := by
  unfold count
  rw [← card_union_of_disjoint (disjoint_filter_filter h)]
  congr 1
  ext p
  simp only [mem_filter, mem_union]
  by_cases hp : p ∈ C.positions
  · simp [union, hp, disjoint_left.1 h hp]
  · simp [union, hp]

/-- The typed set with one position has one position of its type and none of another. -/
theorem count_single (p : Pos) (b a : WitnessType) :
    (single p b).count a = if b = a then 1 else 0 := by
  have ht : (single p b).typ p = b := by simp [single]
  simp only [count, show (single p b).positions = {p} from rfl, filter_singleton, ht]
  split_ifs <;> simp

/-- `[a⁺, a⁻]` has one position of each of the types `a⁺` and `a⁻`. -/
theorem count_plusMinus {p q : Pos} (hpq : p ≠ q) (a : WitnessType) :
    (plusMinus p q).count a = (if plus = a then 1 else 0) + (if minus = a then 1 else 0) := by
  rw [plusMinus, count_union (disjoint_singleton.2 hpq), count_single, count_single]

/-- The positions of a type left after removing the positions of `T`. -/
theorem count_erase (C : TypedSet WitnessType Pos) (T : Finset Pos) (a : WitnessType) :
    (C.erase T).count a = #((C.positions.filter fun p => C.typ p = a) \ T) := by
  unfold count
  congr 1
  ext p
  simp only [mem_filter, mem_sdiff]
  by_cases hT : p ∈ T <;> simp [erase, hT]

/-- Removing a pair of positions of types `a⁺` and `a⁻` removes one of each. -/
theorem count_erase_pair {C : TypedSet WitnessType Pos} {r r' : Pos} (hr : r ∈ C.positions)
    (hr' : r' ∈ C.positions) (hrt : C.typ r = plus) (hr't : C.typ r' = minus) :
    (C.erase {r, r'}).count plus = C.count plus - 1 ∧
      (C.erase {r, r'}).count minus = C.count minus - 1 ∧
      (C.erase {r, r'}).count e = C.count e := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [count_erase, card_sdiff]
  · rw [show ({r, r'} ∩ C.positions.filter fun p => C.typ p = plus) = {r} by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton, mem_filter]
      constructor
      · rintro ⟨rfl | rfl, -, h⟩
        · rfl
        · exact absurd (hr't.symm.trans h) (by decide)
      · rintro rfl
        exact ⟨Or.inl rfl, hr, hrt⟩, card_singleton]
    rfl
  · rw [show ({r, r'} ∩ C.positions.filter fun p => C.typ p = minus) = {r'} by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton, mem_filter]
      constructor
      · rintro ⟨rfl | rfl, -, h⟩
        · exact absurd (hrt.symm.trans h) (by decide)
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hr', hr't⟩, card_singleton]
    rfl
  · rw [show ({r, r'} ∩ C.positions.filter fun p => C.typ p = e) = ∅ by
      ext x
      simp only [mem_inter, mem_insert, mem_singleton, mem_filter, notMem_empty, iff_false]
      rintro ⟨rfl | rfl, -, h⟩
      · exact absurd (hrt.symm.trans h) (by decide)
      · exact absurd (hr't.symm.trans h) (by decide), card_empty, Nat.sub_zero]
    rfl

end TypedSet

/-! ## Pairs and annihilation in `C_e` -/

section Pairs

variable {Pos : Type*} [DecidableEq Pos]

namespace WitnessType

/-- The partner of `a⁺` is `a⁻`. -/
theorem compl_plus_iff {b : WitnessType} : WitnessType.Compl plus b ↔ b = minus := by
  cases b <;> simp [WitnessType.Compl]

/-- The partner of `a⁻` is `a⁺`. -/
theorem compl_minus_iff {b : WitnessType} : WitnessType.Compl minus b ↔ b = plus := by
  cases b <;> simp [WitnessType.Compl]

end WitnessType

omit [DecidableEq Pos] in
/-- The pairs of a typed set through one of its positions `r`. -/
theorem TypedSet.isPairOf_iff {C : TypedSet WitnessType Pos} {r r' : Pos} (hr : r ∈ C.positions) :
    IsPairOf WitnessType.Compl C.positions C.typ s(r, r') ↔
      r' ∈ C.positions ∧ WitnessType.Compl (C.typ r) (C.typ r') := by
  constructor
  · intro h
    have hne : r ≠ r' := fun h' => h.1 (Sym2.mk_isDiag_iff.2 h')
    exact ⟨h.2.1 r' (Sym2.mem_mk_right _ _),
      h.2.2 r (Sym2.mem_mk_left _ _) r' (Sym2.mem_mk_right _ _) hne⟩
  · rintro ⟨hr', hc⟩
    have hne : r ≠ r' := fun h' => hc.2.2 (by rw [h'])
    refine ⟨fun hd => hne (Sym2.mk_isDiag_iff.1 hd), fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
    · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hc
      · exact compl_symm hc
      · exact absurd rfl hxy

/-- `C_e` annihilates along a nonempty set of pairs exactly when what is left is nonempty and has
only positions of type `e`. -/
theorem annihilates_iff {C : TypedSet WitnessType Pos} {N : Finset (Sym2 Pos)} (hN : N.Nonempty) :
    Annihilates C N ↔
      ((C.erase (pairSupport N)).count plus = 0 ∧ (C.erase (pairSupport N)).count minus = 0) ∧
        (C.erase (pairSupport N)).count e ≠ 0 := by
  have htyp : ∀ p ∈ (C.erase (pairSupport N)).positions,
      (C.erase (pairSupport N)).typ p = C.typ p := fun p hp =>
    ite_eq_right (mem_sdiff.1 hp).2
  have hall : (∀ p ∈ (C.erase (pairSupport N)).positions, (C.erase (pairSupport N)).typ p = e) ↔
      ∀ p ∈ C.positions \ pairSupport N, C.typ p = e :=
    forall₂_congr fun p hp => by rw [htyp p hp]
  unfold Annihilates
  simp only [hN, true_and]
  constructor
  · rintro ⟨hne, he⟩
    have he' := hall.2 he
    exact ⟨(TypedSet.forall_typ_eq_e_iff _).1 he',
      (TypedSet.positions_nonempty_iff_of_forall he').1 hne⟩
  · rintro ⟨h12, h3⟩
    have he' := (TypedSet.forall_typ_eq_e_iff _).2 h12
    exact ⟨(TypedSet.positions_nonempty_iff_of_forall he').2 h3, hall.1 he'⟩

end Pairs

/-! ## The expectation of one configuration -/

section Expectation

variable {k : Type*} [Field k] {Pos : Type*} [DecidableEq Pos]

/-- The pairs of `C_e` through a position `r` of a typed set. -/
theorem annihilatingSystem_isPair_iff {C : TypedSet WitnessType Pos} {r r' : Pos}
    (hr : r ∈ C.positions) :
    (annihilatingSystem k Pos).IsPair C s(r, r') ↔
      r' ∈ C.positions ∧ WitnessType.Compl (C.typ r) (C.typ r') :=
  TypedSet.isPairOf_iff hr

/-- In `C_e`, every position of type `a⁺` or `a⁻` is required on the symbol `a` relative to all
types. -/
theorem annihilatingSystem_required {C : TypedSet WitnessType Pos} {p : Pos} (h : C.typ p ≠ e) :
    (annihilatingSystem k Pos).Required Set.univ Set.univ C p := by
  refine ⟨Set.mem_univ _, ?_⟩
  show ∃ f ∈ (Set.univ : Set Unit), sym (C.typ p) = some f
  exact ⟨(), Set.mem_univ _, by simp [sym, h]⟩

/-- A typed set with only positions of type `e` has no required position. -/
theorem annihilatingSystem_kept {C : TypedSet WitnessType Pos}
    (h : ∀ p ∈ C.positions, C.typ p = e) :
    (annihilatingSystem k Pos).Kept Set.univ Set.univ C := by
  intro p hp hreq
  obtain ⟨f, -, hf⟩ := hreq.2
  change sym (C.typ p) = some f at hf
  rw [h p hp] at hf
  simp [sym] at hf

/-- A typed set with only positions of type `e` has no pair. -/
theorem annihilatingSystem_contraction_single_eq_zero {C : TypedSet WitnessType Pos}
    (h : ∀ p ∈ C.positions, C.typ p = e) (B : Set Unit) :
    (annihilatingSystem k Pos).contraction B (Finsupp.single C 1) = 0 := by
  change (annihilatingSystem k Pos).weighted _ (Finsupp.single C 1) = 0
  rw [(annihilatingSystem k Pos).weighted_single]
  refine sum_eq_zero fun P hP => ?_
  have hP' := (annihilatingSystem k Pos).mem_pairs.1 hP
  induction P using Sym2.ind with
  | mk x y =>
    exact absurd (h x (hP'.2.1 x (Sym2.mem_mk_left x y)))
      (typ_ne_e_of_mem_pair hP' (Sym2.mem_mk_left x y))

open Classical in
/-- **`cp_{a,𝕋} e^{D_a}` on one configuration of `C_e`**: for a typed set with `n₊` positions of
type `a⁺`, `n₋` of type `a⁻` and `nₑ` of type `e`, the typed set itself when `n₊ = n₋ = 0`,
`n₊! [ ]` when `n₊ = n₋ ≠ 0` and `nₑ = 0`, and `0` otherwise. By the Proposition "One required
position at a time", being placed in Paper II Section 4, part (1), which needs (C1) and (C4). -/
theorem annihilatingSystem_project_locExp_single [CharZero k] (C : TypedSet WitnessType Pos) :
    (annihilatingSystem k Pos).project Set.univ Set.univ
        (locExp ((annihilatingSystem k Pos).contraction Set.univ) (Finsupp.single C 1)) =
      if C.count plus = 0 ∧ C.count minus = 0 then Finsupp.single C 1
      else if C.count plus = C.count minus ∧ C.count e = 0 then
        ((C.count plus).factorial : k) • Finsupp.single TypedSet.empty 1
      else 0 := by
  generalize hn : #C.positions = n
  induction n using Nat.strong_induction_on generalizing C
  rename_i n ih
  by_cases h0 : C.count plus = 0 ∧ C.count minus = 0
  · have hall := (TypedSet.forall_typ_eq_e_iff C).2 h0
    rw [ite_eq_left h0, locExp_apply_of_apply_eq_zero
      (show LocallyNilpotent ((annihilatingSystem k Pos).contraction Set.univ) from
        (annihilatingSystem k Pos).locallyNilpotent_weighted _)
      (annihilatingSystem_contraction_single_eq_zero hall _),
      (annihilatingSystem k Pos).project_single_of_kept (annihilatingSystem_kept hall)]
  rw [ite_eq_right h0]
  by_cases hplus : C.count plus = 0
  · -- a position of type `a⁻` and none of type `a⁺`: no partner
    have hminus : C.count minus ≠ 0 := fun h => h0 ⟨hplus, h⟩
    obtain ⟨r, hr, hrt⟩ := TypedSet.exists_of_count_ne_zero hminus
    rw [(annihilatingSystem k Pos).project_locExp_contraction_single
      (annihilatingSystem_typesKept k) (annihilatingSystem_staged k) hr
      (annihilatingSystem_required (by rw [hrt]; decide)), ite_eq_right (by omega)]
    refine sum_eq_zero fun r' hr' => ?_
    have h' := (annihilatingSystem_isPair_iff hr).1 (mem_filter.1 hr').2
    rw [hrt, compl_minus_iff] at h'
    exact absurd hplus (TypedSet.count_ne_zero_of_mem h'.1 h'.2)
  -- a position `r` of type `a⁺`: its partners are the positions of type `a⁻`
  obtain ⟨r, hr, hrt⟩ := TypedSet.exists_of_count_ne_zero hplus
  rw [(annihilatingSystem k Pos).project_locExp_contraction_single
    (annihilatingSystem_typesKept k) (annihilatingSystem_staged k) hr
    (annihilatingSystem_required (by rw [hrt]; decide))]
  have hterm : ∀ r' ∈ ((annihilatingSystem k Pos).positions C).filter
      (fun r' => (annihilatingSystem k Pos).IsPair C s(r, r')),
      (annihilatingSystem k Pos).project Set.univ Set.univ
          (locExp ((annihilatingSystem k Pos).contraction Set.univ)
            ((annihilatingSystem k Pos).contract C {s(r, r')})) =
        if C.count plus = C.count minus ∧ C.count e = 0 then
          ((C.count plus - 1).factorial : k) • Finsupp.single TypedSet.empty 1
        else 0 := by
    intro r' hr'
    have hpair := (annihilatingSystem_isPair_iff hr).1 (mem_filter.1 hr').2
    rw [hrt, compl_plus_iff] at hpair
    obtain ⟨hr'm, hr't⟩ := hpair
    have hminus : C.count minus ≠ 0 := TypedSet.count_ne_zero_of_mem hr'm hr't
    have hT : pairSupport {s(r, r')} = {r, r'} := by
      rw [pairSupport_singleton, Sym2.toFinset_mk_eq]
    obtain ⟨c1, c2, c3⟩ := TypedSet.count_erase_pair hr hr'm hrt hr't
    have hsub : ({r, r'} : Finset Pos) ⊆ C.positions := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hr
      · rw [mem_singleton.1 hx]
        exact hr'm
    have hlt : #(C.erase {r, r'}).positions < n := by
      rw [← hn]
      exact card_lt_card (sdiff_ssubset hsub (insert_nonempty _ _))
    have hsingle : Finsupp.single (C.erase (pairSupport {s(r, r')}))
        (annihilatingWeight k C {s(r, r')}) =
        annihilatingWeight k C {s(r, r')} • Finsupp.single (C.erase {r, r'}) 1 := by
      rw [Finsupp.smul_single_one, hT]
    rw [annihilatingSystem_contract, hsingle, map_smul, map_smul,
      ih _ hlt (C.erase {r, r'}) rfl, c1, c2, c3,
      annihilatingWeight, annihilates_iff (singleton_nonempty _), hT, c1, c2, c3]
    by_cases h11 : C.count plus - 1 = 0 ∧ C.count minus - 1 = 0
    · by_cases he : C.count e = 0
      · -- what is left is the empty typed set
        have hempty : C.erase {r, r'} = TypedSet.empty := by
          refine TypedSet.eq_empty_of_positions_eq_empty (not_nonempty_iff_eq_empty.1 fun hne => ?_)
          have hall := (TypedSet.forall_typ_eq_e_iff (C.erase {r, r'})).2
            (by rw [c1, c2]; exact h11)
          exact (TypedSet.positions_nonempty_iff_of_forall hall).1 hne (by rw [c3, he])
        rw [ite_eq_right (fun h => h.2 he), ite_eq_left h11, ite_eq_left ⟨by omega, he⟩, hempty,
          one_smul, show C.count plus - 1 = 0 from h11.1, Nat.factorial_zero, Nat.cast_one,
          one_smul]
      · rw [ite_eq_left ⟨h11, he⟩, zero_smul, ite_eq_right fun h => he h.2]
    · rw [ite_eq_right fun h => h11 h.1, one_smul, ite_eq_right h11]
      by_cases hpm : C.count plus = C.count minus ∧ C.count e = 0
      · rw [ite_eq_left ⟨by omega, hpm.2⟩, ite_eq_left hpm]
      · rw [ite_eq_right fun h => hpm ⟨by omega, h.2⟩, ite_eq_right hpm]
  have hcard : #(((annihilatingSystem k Pos).positions C).filter
      fun r' => (annihilatingSystem k Pos).IsPair C s(r, r')) = C.count minus := by
    unfold TypedSet.count
    congr 1
    refine filter_congr fun r' hr' => ?_
    rw [annihilatingSystem_isPair_iff hr, hrt, compl_plus_iff]
    exact and_iff_right hr'
  rw [sum_congr rfl hterm, sum_const, hcard]
  split_ifs with h
  · rw [← Nat.cast_smul_eq_nsmul k, smul_smul, ← h.1, ← Nat.cast_mul,
      Nat.mul_factorial_pred hplus]
  · rw [smul_zero]

end Expectation

/-! ## The configuration algebra of `C_e` -/

section Classes

variable (k : Type*) [Field k] {Pos : Type*} [DecidableEq Pos] [Infinite Pos]

/-- The class `[a⁺, a⁻]` in the configuration algebra of `C_e`. -/
noncomputable def plusMinusClass (p q : Pos) : (annihilatingSystem k Pos).ClassAlgebra :=
  MonoidAlgebra.single ((annihilatingSystem k Pos).classOf (plusMinus p q)) 1

/-- The class `[e]` in the configuration algebra of `C_e`. -/
noncomputable def eClass (r : Pos) : (annihilatingSystem k Pos).ClassAlgebra :=
  MonoidAlgebra.single ((annihilatingSystem k Pos).classOf (TypedSet.single r e)) 1

/-- The product of two classes has a representative with the types of both. -/
theorem annihilatingSystem_exists_mul (C U : TypedSet WitnessType Pos) :
    ∃ C' : TypedSet WitnessType Pos,
      (annihilatingSystem k Pos).classOf C' =
        (annihilatingSystem k Pos).classOf C * (annihilatingSystem k Pos).classOf U ∧
      ∀ a, C'.count a = C.count a + U.count a := by
  obtain ⟨D, hD, hcl⟩ :=
    (annihilatingSystem k Pos).exists_classOf_eq C ((annihilatingSystem k Pos).classOf U)
  obtain ⟨π, hπ⟩ := (annihilatingSystem k Pos).classOf_eq_classOf_iff.1 hcl
  refine ⟨C.union D, ?_, fun a => ?_⟩
  · rw [← hcl, (annihilatingSystem k Pos).classOf_mul_classOf hD]
    rfl
  · rw [TypedSet.count_union hD, ← hπ, TypedSet.count_smul]

/-- `[a⁺, a⁻]^m [e]^l` is the class of a typed set with `m` positions of each of the types `a⁺` and
`a⁻` and `l` of type `e`. -/
theorem annihilatingSystem_exists_classOf {p q : Pos} (hpq : p ≠ q) (r : Pos) (m l : ℕ) :
    ∃ C : TypedSet WitnessType Pos,
      (annihilatingSystem k Pos).classOf C =
        (annihilatingSystem k Pos).classOf (plusMinus p q) ^ m *
          (annihilatingSystem k Pos).classOf (TypedSet.single r e) ^ l ∧
      C.count plus = m ∧ C.count minus = m ∧ C.count e = l := by
  induction m with
  | zero =>
    induction l with
    | zero =>
      refine ⟨TypedSet.empty, ?_, by simp, by simp, by simp⟩
      rw [pow_zero, pow_zero, mul_one]
      rfl
    | succ l ih =>
      obtain ⟨C, hC, h1, h2, h3⟩ := ih
      obtain ⟨C', hC', hc⟩ := annihilatingSystem_exists_mul k C (TypedSet.single r e)
      refine ⟨C', by rw [hC', hC, pow_succ, mul_assoc], ?_, ?_, ?_⟩ <;>
        rw [hc, TypedSet.count_single] <;> simp [h1, h2, h3]
  | succ m ih =>
    obtain ⟨C, hC, h1, h2, h3⟩ := ih
    obtain ⟨C', hC', hc⟩ := annihilatingSystem_exists_mul k C (plusMinus p q)
    refine ⟨C', by rw [hC', hC, pow_succ, mul_right_comm], ?_, ?_, ?_⟩ <;>
      rw [hc, TypedSet.count_plusMinus hpq] <;> simp [h1, h2, h3]

/-- **`cp_{a,𝕋} e^{D_a}` on the products of the two classes**: `[a⁺, a⁻]^m [e]^l` goes to `[e]^l`
when `m = 0`, to `m!` when `m ≠ 0` and `l = 0`, and to `0` otherwise. -/
theorem annihilatingSystem_algebraExpectation_pow_mul_pow [CharZero k] {p q : Pos} (hpq : p ≠ q)
    (r : Pos) (m l : ℕ) :
    (annihilatingSystem k Pos).algebraExpectation Set.univ Set.univ
        (plusMinusClass k p q ^ m * eClass k r ^ l) =
      if m = 0 then eClass k r ^ l else if l = 0 then (m.factorial : _) else 0 := by
  obtain ⟨C, hC, h1, h2, h3⟩ := annihilatingSystem_exists_classOf k hpq r m l
  rw [plusMinusClass, eClass, MonoidAlgebra.single_pow, MonoidAlgebra.single_pow, one_pow,
    one_pow, MonoidAlgebra.single_mul_single, mul_one, ← hC,
    ← (annihilatingSystem k Pos).toClassAlgebra_single,
    (annihilatingSystem k Pos).algebraExpectation_toClassAlgebra (annihilatingSystem_natural k),
    annihilatingSystem_project_locExp_single, h1, h2, h3]
  by_cases hm : m = 0
  · subst hm
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, (annihilatingSystem k Pos).toClassAlgebra_single,
      hC, pow_zero, one_mul]
  · rw [ite_eq_right fun h => hm h.1, ite_eq_right hm]
    by_cases hl : l = 0
    · rw [ite_eq_left ⟨rfl, hl⟩, ite_eq_left hl, map_smul,
        (annihilatingSystem k Pos).toClassAlgebra_single]
      change (m.factorial : k) • (1 : (annihilatingSystem k Pos).ClassAlgebra) = _
      rw [Nat.cast_smul_eq_nsmul k, nsmul_one]
    · rw [ite_eq_right fun h => hl h.2, ite_eq_right hl, map_zero]

end Classes

/-! ## The series -/

section Series

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- In degree `n`, `e^{za} = aⁿ / n!`. -/
theorem coeff_seriesExp_X_mul_C (a : B) (n : ℕ) :
    coeff n (seriesExp (X * C a)) = algebraMap ℚ B (1 / n.factorial) * a ^ n := by
  rw [coeff_seriesExp (by simp), sum_eq_single n]
  · rw [mul_pow, ← map_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_C]
  · intro j _ hjn
    rw [mul_pow, ← map_pow, coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_C, ite_eq_right (by omega), mul_zero]
    · rw [mul_zero]
  · intro h
    exact absurd (self_mem_range_succ n) h

/-- In degree `2`, `log(e^{za} + z/(1 - z)) = 1/2 - a`. -/
theorem coeff_two_seriesLog_seriesExp_add (a : B) :
    coeff 2 (seriesLog (seriesExp (X * C a) + PowerSeries.mk fun n => if n = 0 then 0 else 1)) =
      algebraMap ℚ B (1 / 2) - a := by
  set H : PowerSeries B :=
    seriesExp (X * C a) + PowerSeries.mk fun n => if n = 0 then 0 else 1 with hHdef
  have hH : constantCoeff H = 1 := by
    rw [hHdef, map_add, constantCoeff_seriesExp (by simp), ← coeff_zero_eq_constantCoeff_apply,
      coeff_mk, ite_eq_left rfl, add_zero]
  have h0 : coeff 0 (H - 1) = 0 := by
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, hH, coeff_one, ite_eq_left rfl, sub_self]
  have h1 : coeff 1 (H - 1) = a + 1 := by
    rw [map_sub, coeff_one, ite_eq_right one_ne_zero, sub_zero, hHdef, map_add,
      coeff_seriesExp_X_mul_C, coeff_mk, ite_eq_right one_ne_zero, Nat.factorial_one,
      Nat.cast_one, div_one, map_one, one_mul, pow_one]
  have h2 : coeff 2 (H - 1) = algebraMap ℚ B (1 / 2) * a ^ 2 + 1 := by
    rw [map_sub, coeff_one, ite_eq_right two_ne_zero, sub_zero, hHdef, map_add,
      coeff_seriesExp_X_mul_C, coeff_mk, ite_eq_right two_ne_zero, Nat.factorial_two,
      Nat.cast_ofNat]
  have hsq : coeff 2 ((H - 1) ^ 2) = (a + 1) ^ 2 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
      sum_range_succ, sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.reduceSub, h0, h1, zero_mul, mul_zero, zero_add,
      add_zero]
    ring
  have htwo : (2 : B) * algebraMap ℚ B (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ B) 2, ← map_mul]
    norm_num
  rw [coeff_seriesLog hH, sum_range_succ, sum_range_succ, sum_range_one, ite_eq_left rfl,
    zero_mul, zero_add, ite_eq_right one_ne_zero, ite_eq_right two_ne_zero, pow_one, h2, hsq,
    show ((-1 : ℚ) ^ (1 + 1) / ((1 : ℕ) : ℚ)) = 1 by norm_num,
    show ((-1 : ℚ) ^ (2 + 1) / ((2 : ℕ) : ℚ)) = -(1 / 2) by norm_num, map_one, map_neg]
  linear_combination (-(1 + a)) * htwo

end Series

section ClassSeries

variable (k : Type*) [Field k] [CharZero k] {Pos : Type*} [DecidableEq Pos] [Infinite Pos]

/-- **Coherence does not give locality** (3), the displayed identity, being placed in Paper II
Section 3: for the groupoid of the two configurations `[a⁺, a⁻]` and `[e]` with weights and degrees
`1`, `cp_{a,𝕋} e^{D_a} e^{z[a⁺, a⁻] + z[e]} = e^{z[e]} + z/(1 - z)`. -/
theorem annihilatingSystem_algebraExpectation_seriesExp {p q : Pos} (hpq : p ≠ q) (r : Pos) :
    coefficientwise ((annihilatingSystem k Pos).algebraExpectation Set.univ Set.univ)
        (seriesExp (X * C (plusMinusClass k p q + eClass k r))) =
      seriesExp (X * C (eClass k r)) + PowerSeries.mk fun n => if n = 0 then 0 else 1 := by
  set E := (annihilatingSystem k Pos).algebraExpectation Set.univ Set.univ with hE
  have hq : ∀ (c : ℚ) (v : (annihilatingSystem k Pos).ClassAlgebra),
      E (algebraMap ℚ _ c * v) = algebraMap ℚ _ c * E v :=
    fun c v => by rw [← Algebra.smul_def c v, map_rat_smul, Algebra.smul_def]
  have hchoose : ∀ (c : ℕ) (v : (annihilatingSystem k Pos).ClassAlgebra),
      E (v * (c : _)) = (c : _) * E v :=
    fun c v => by rw [mul_comm v, ← nsmul_eq_mul c v, map_nsmul, nsmul_eq_mul]
  have hpm : ∀ m l : ℕ, E (plusMinusClass k p q ^ m * eClass k r ^ l) =
      if m = 0 then eClass k r ^ l
      else if l = 0 then ((m.factorial : ℕ) : (annihilatingSystem k Pos).ClassAlgebra) else 0 :=
    annihilatingSystem_algebraExpectation_pow_mul_pow k hpq r
  have hsum : ∀ n : ℕ, E ((plusMinusClass k p q + eClass k r) ^ n) =
      eClass k r ^ n +
        if n = 0 then 0 else ((n.factorial : ℕ) : (annihilatingSystem k Pos).ClassAlgebra) := by
    intro n
    rw [add_pow, map_sum]
    simp only [hchoose, hpm]
    rcases n with _ | n
    · simp
    · rw [sum_eq_add 0 (n + 1) (by omega) (fun m hm hm' => ?_)
        (fun h => absurd (mem_range.2 (by omega)) h) (fun h => absurd (mem_range.2 (by omega)) h)]
      · simp
      · have h1 := hm'.1
        have h2 := hm'.2
        have h3 := mem_range.1 hm
        rw [ite_eq_right h1, ite_eq_right (by omega), mul_zero]
  refine PowerSeries.ext fun n => ?_
  rw [coeff_coefficientwise, coeff_seriesExp_X_mul_C, hq, hsum, map_add, coeff_seriesExp_X_mul_C,
    coeff_mk, mul_add]
  congr 1
  rcases n with _ | n
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ← map_natCast (algebraMap ℚ (annihilatingSystem k Pos).ClassAlgebra), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), map_one]

/-- **Coherence does not give locality** (3), being placed in Paper II Section 3: in degree `2`,
the logarithm of `cp_{a,𝕋} e^{D_a} e^{z[a⁺, a⁻] + z[e]}` has the coefficient `1/2 - [e]`. -/
theorem annihilatingSystem_coeff_two_seriesLog {p q : Pos} (hpq : p ≠ q) (r : Pos) :
    coeff 2 (seriesLog (coefficientwise
        ((annihilatingSystem k Pos).algebraExpectation Set.univ Set.univ)
        (seriesExp (X * C (plusMinusClass k p q + eClass k r))))) =
      algebraMap ℚ _ (1 / 2) - eClass k r := by
  rw [annihilatingSystem_algebraExpectation_seriesExp k hpq r, coeff_two_seriesLog_seriesExp_add]

/-- **Coherence does not give locality** (3), being placed in Paper II Section 3: the logarithm of
`cp_{a,𝕋} e^{D_a} e^{z[a⁺, a⁻] + z[e]}` is not `z[e] - log(1 - z) = z[e] + ∑_{n ≥ 1} zⁿ / n`, the
right side of the contraction correspondence (Theorem 3.10, ALG-022) for the groupoid of the two
configurations `[a⁺, a⁻]` and `[e]` with weights and degrees `1`: their coefficients in degree `2`
are `1/2 - [e]` and `1/2`. -/
theorem annihilatingSystem_seriesLog_ne {p q : Pos} (hpq : p ≠ q) (r : Pos) :
    seriesLog (coefficientwise ((annihilatingSystem k Pos).algebraExpectation Set.univ Set.univ)
        (seriesExp (X * C (plusMinusClass k p q + eClass k r)))) ≠
      X * C (eClass k r) +
        PowerSeries.mk fun n => if n = 0 then 0 else algebraMap ℚ _ (1 / (n : ℚ)) := by
  intro h
  have h2 := congrArg (coeff 2) h
  rw [annihilatingSystem_coeff_two_seriesLog k hpq r, map_add, coeff_mk, ite_eq_right two_ne_zero,
    coeff_succ_X_mul, coeff_C, ite_eq_right one_ne_zero, zero_add, Nat.cast_ofNat, sub_eq_self,
    eClass, MonoidAlgebra.single_eq_zero] at h2
  exact one_ne_zero h2

end ClassSeries

end Contraction
