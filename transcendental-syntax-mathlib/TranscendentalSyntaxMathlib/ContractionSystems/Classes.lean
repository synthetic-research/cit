import TranscendentalSyntaxMathlib.ContractionSystems.SelectedContractions

/-!
# Operators on classes of configurations

Paper II (Algebra) at e8453b24: the configuration algebra `Λ(𝕂)` of a linear contraction system,
as a vector space (the paragraph after Lemma 3.2, ALG-014), its operators `D_B`, `cp_{B,R}` and
`E_{(τ,B),R}` (Definition 3.3, ALG-015, and Definition 5.4, ALG-045), well defined by naturality
(C2), and Theorem 5.6, *Staging adds multiplicities* (ALG-047), on `Λ(𝕂)`.

* `toOrbits`: the class map from formal combinations of elements of `X` to formal combinations of
  their orbits under a group `G`; `descend T`: the operator that an operator `T` induces on the
  classes. For an operator that commutes with the action (`Equivariant`), `descend T` is the
  unique operator with `descend T ∘ toOrbits = toOrbits ∘ T` (`descend_toOrbits`), and `descend`
  keeps products, sums, commutation, local nilpotence and exponentials.
* `MultiplicityOperators.descend`: operators of multiplicities that commute with the action
  induce operators of multiplicities on the classes.
* `weighted_equivariant`: under (C2), every `D_c` commutes with transport; `project_equivariant`:
  so does every `cp_{B,R}`, with no axiom.
* `classOperators`: the operators of multiplicities on `Λ(𝕂)`, the formal combinations of the
  orbits of the configurations under the permutations of positions, under (C1), (C2) and (C4); and
  `classExpectation_mul_classExpectation` (**Theorem 5.6** on `Λ(𝕂)`).

The package declarations used are `LinearContractionSystem` and, from
`TranscendentalSyntaxMathlib/ContractionSystems/SelectedContractions.lean`, `pairs`, `edge`, `weighted`, `project`, `forced`,
`free`, `Kept`, `Required`, `multiplicityOperators` and `linearMap_ext_single`;
`MultiplicityOperators` (`TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean`); `LocallyNilpotent`,
`locExp`, `locExp_apply`, `expSum` and `locExp_comm` (`TranscendentalSyntaxMathlib/Algebra/Exponential.lean`). No core
declaration is used.
-/

namespace Contraction

open Finset

/-! ## Descent to classes -/

section Descent

variable {k : Type*} [Field k] {G X : Type*} [Group G] [MulAction G X]

/-- The classes of `X` under the action of `G`. -/
abbrev Orbits (G X : Type*) [Group G] [MulAction G X] := MulAction.orbitRel.Quotient G X

/-- Transport by `g` on formal combinations. -/
noncomputable def transport (g : G) : Module.End k (X →₀ k) :=
  Finsupp.lmapDomain k k (g • · : X → X)

/-- The class map on formal combinations. -/
noncomputable def toOrbits : (X →₀ k) →ₗ[k] (Orbits G X →₀ k) :=
  Finsupp.lmapDomain k k (Quotient.mk'' : X → Orbits G X)

theorem transport_single (g : G) (x : X) (a : k) :
    transport (k := k) g (Finsupp.single x a) = Finsupp.single (g • x) a := by
  simp [transport]

theorem toOrbits_single (x : X) (a : k) :
    toOrbits (G := G) (Finsupp.single x a) = Finsupp.single (Quotient.mk'' x) a := by
  simp [toOrbits]

theorem toOrbits_transport (g : G) (w : X →₀ k) :
    toOrbits (G := G) (transport g w) = toOrbits w := by
  simp only [transport, toOrbits, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext x
  exact Quotient.sound (MulAction.mem_orbit x g)

theorem toOrbits_surjective : Function.Surjective (toOrbits (k := k) (G := G) (X := X)) := by
  intro y
  refine ⟨Finsupp.mapDomain Quotient.out y, ?_⟩
  simp only [toOrbits, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  conv_rhs => rw [← Finsupp.mapDomain_id (v := y)]
  congr 1
  funext c
  exact Quotient.out_eq' c

/-- An operator on formal combinations *commutes with the action* when it commutes with every
transport. -/
def Equivariant (G : Type*) [Group G] [MulAction G X] (T : Module.End k (X →₀ k)) : Prop :=
  ∀ g : G, Commute T (transport g)

/-- The operator that `T` induces on the classes: on a class, `T` of a representative, read in
classes. -/
noncomputable def descend (G : Type*) [Group G] [MulAction G X] (T : Module.End k (X →₀ k)) :
    Module.End k (Orbits G X →₀ k) :=
  Finsupp.linearCombination k fun c => toOrbits (T (Finsupp.single c.out 1))

theorem descend_toOrbits {T : Module.End k (X →₀ k)} (hT : Equivariant G T) (w : X →₀ k) :
    descend G T (toOrbits w) = toOrbits (T w) := by
  suffices h : descend G T ∘ₗ toOrbits = toOrbits ∘ₗ T from LinearMap.congr_fun h w
  refine Finsupp.lhom_ext fun x a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toOrbits_single, descend,
    Finsupp.linearCombination_single]
  obtain ⟨g, hg⟩ : ∃ g : G, g • x = (Quotient.mk'' x : Orbits G X).out :=
    MulAction.orbitRel_apply.1 (Quotient.mk_out' x)
  rw [← hg, ← transport_single, ← Module.End.mul_apply, (hT g).eq, Module.End.mul_apply,
    toOrbits_transport, ← map_smul, ← map_smul, Finsupp.smul_single_one]

theorem descend_eq_of_toOrbits {T : Module.End k (X →₀ k)} {S : Module.End k (Orbits G X →₀ k)}
    (h : ∀ w, S (toOrbits w) = toOrbits (T w)) (hT : Equivariant G T) : descend G T = S := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨w, rfl⟩ := toOrbits_surjective (k := k) (G := G) c
  rw [descend_toOrbits hT, h]

theorem descend_add (T S : Module.End k (X →₀ k)) :
    descend G (T + S) = descend G T + descend G S :=
  Finsupp.lhom_ext fun c a => by simp [descend, Finsupp.linearCombination_single, smul_add]

theorem descend_zero : descend G (0 : Module.End k (X →₀ k)) = 0 :=
  Finsupp.lhom_ext fun c a => by simp [descend, Finsupp.linearCombination_single]

theorem descend_one : descend G (1 : Module.End k (X →₀ k)) = 1 := by
  refine Finsupp.lhom_ext fun c a => ?_
  rw [descend, Finsupp.linearCombination_single, Module.End.one_apply, toOrbits_single,
    Quotient.out_eq', Finsupp.smul_single_one]
  rfl

theorem Equivariant.mul {T S : Module.End k (X →₀ k)} (hT : Equivariant G T)
    (hS : Equivariant G S) : Equivariant G (T * S) := fun g => (hT g).mul_left (hS g)

theorem Equivariant.add {T S : Module.End k (X →₀ k)} (hT : Equivariant G T)
    (hS : Equivariant G S) : Equivariant G (T + S) := fun g => (hT g).add_left (hS g)

theorem equivariant_locExp {T : Module.End k (X →₀ k)} (hT : Equivariant G T)
    (hn : LocallyNilpotent T) : Equivariant G (locExp T) := fun g =>
  (locExp_comm hn (hT g).symm).symm

theorem descend_mul {T S : Module.End k (X →₀ k)} (hT : Equivariant G T)
    (hS : Equivariant G S) : descend G (T * S) = descend G T * descend G S :=
  descend_eq_of_toOrbits (fun w => by
    rw [Module.End.mul_apply, descend_toOrbits hS, descend_toOrbits hT, Module.End.mul_apply])
    (hT.mul hS)

theorem descend_pow_toOrbits {T : Module.End k (X →₀ k)} (hT : Equivariant G T) (n : ℕ)
    (w : X →₀ k) : (descend G T ^ n) (toOrbits w) = toOrbits ((T ^ n) w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, descend_toOrbits hT, pow_succ',
      Module.End.mul_apply]

theorem commute_descend {T S : Module.End k (X →₀ k)} (hT : Equivariant G T)
    (hS : Equivariant G S) (h : Commute T S) : Commute (descend G T) (descend G S) := by
  rw [Commute, SemiconjBy, ← descend_mul hT hS, ← descend_mul hS hT, h.eq]

theorem locallyNilpotent_descend {T : Module.End k (X →₀ k)} (hT : Equivariant G T)
    (hn : LocallyNilpotent T) : LocallyNilpotent (descend G T) := by
  intro c
  obtain ⟨w, rfl⟩ := toOrbits_surjective (k := k) (G := G) c
  obtain ⟨n, hn⟩ := hn w
  exact ⟨n, by rw [descend_pow_toOrbits hT, hn, map_zero]⟩

theorem descend_locExp {T : Module.End k (X →₀ k)} (hT : Equivariant G T)
    (hn : LocallyNilpotent T) : descend G (locExp T) = locExp (descend G T) := by
  refine descend_eq_of_toOrbits (fun w => ?_) (equivariant_locExp hT hn)
  obtain ⟨n, hw⟩ := hn w
  have hw' : (descend G T ^ n) (toOrbits w) = 0 := by rw [descend_pow_toOrbits hT, hw, map_zero]
  rw [locExp_apply (locallyNilpotent_descend hT hn) hw', locExp_apply hn hw, expSum, expSum,
    map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, descend_pow_toOrbits hT]

end Descent

/-! ## Operators of multiplicities on classes -/

namespace MultiplicityOperators

variable {k : Type*} [Field k] {G X : Type*} [Group G] [MulAction G X] {Sym M : Type*}
  [AddMonoid M] (O : MultiplicityOperators k (X →₀ k) Sym M)

/-- Operators of multiplicities that commute with an action of `G` induce operators of
multiplicities on the classes. -/
noncomputable def descend (hforced : ∀ B, Equivariant G (O.forced B))
    (hfree : ∀ τ, Equivariant G (O.free τ)) (hproject : ∀ B, Equivariant G (O.project B)) :
    MultiplicityOperators k (Orbits G X →₀ k) Sym M where
  forced B := Contraction.descend G (O.forced B)
  free :=
    { toFun := fun τ => Contraction.descend G (O.free τ)
      map_zero' := by rw [map_zero, descend_zero]
      map_add' := fun τ τ' => by rw [map_add, descend_add] }
  project B := Contraction.descend G (O.project B)
  forced_union h := by rw [O.forced_union h, descend_add]
  forced_mul_project h := by
    rw [← descend_mul (hforced _) (hproject _), O.forced_mul_project h, descend_zero]
  project_mul_project B B' := by
    rw [← descend_mul (hproject _) (hproject _), O.project_mul_project]
  project_empty := by rw [O.project_empty, descend_one]
  commute_forced B B' := commute_descend (hforced B) (hforced B') (O.commute_forced B B')
  commute_forced_free B τ := commute_descend (hforced B) (hfree τ) (O.commute_forced_free B τ)
  commute_free τ τ' := commute_descend (hfree τ) (hfree τ') (O.commute_free τ τ')
  commute_project_forced h :=
    commute_descend (hproject _) (hforced _) (O.commute_project_forced h)
  commute_project_free B τ := commute_descend (hproject B) (hfree τ) (O.commute_project_free B τ)
  locallyNilpotent B τ := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← descend_add]
    exact locallyNilpotent_descend ((hforced B).add (hfree τ)) (O.locallyNilpotent B τ)

/-- The expectations on the classes are induced by the expectations. -/
theorem descend_expectation (hforced : ∀ B, Equivariant G (O.forced B))
    (hfree : ∀ τ, Equivariant G (O.free τ)) (hproject : ∀ B, Equivariant G (O.project B))
    (τ : M) (B : Set Sym) :
    (O.descend hforced hfree hproject).expectation τ B = Contraction.descend G (O.expectation τ B) := by
  have hD : Equivariant G (O.operator τ B) := (hforced B).add (hfree τ)
  rw [expectation, expectation, descend_mul (hproject B) (equivariant_locExp hD
    (O.locallyNilpotent_operator τ B)), descend_locExp hD (O.locallyNilpotent_operator τ B)]
  simp only [operator, descend_add]
  rfl

end MultiplicityOperators

/-! ## The operators of a linear contraction system on its classes -/

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

theorem mem_positions_smul {π : Equiv.Perm Pos} {C : Conf} {p : Pos} :
    π p ∈ K.positions (π • C) ↔ p ∈ K.positions C := by
  rw [K.positions_smul, Finset.mem_map_equiv, Equiv.symm_apply_apply]

theorem isPair_smul_map (π : Equiv.Perm Pos) (C : Conf) (P : Sym2 Pos) :
    K.IsPair (π • C) (Sym2.map π P) ↔ K.IsPair C P := by
  simp only [IsPair, IsPairOf, Sym2.isDiag_map π.injective, Sym2.mem_map]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h p hp
      exact K.mem_positions_smul.1 (h (π p) ⟨p, hp, rfl⟩)
    · rintro h _ ⟨p, hp, rfl⟩
      exact K.mem_positions_smul.2 (h p hp)
  · constructor
    · intro h p hp q hq hpq
      have := h (π p) ⟨p, hp, rfl⟩ (π q) ⟨q, hq, rfl⟩ (π.injective.ne hpq)
      rwa [K.typ_smul, K.typ_smul] at this
    · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      rw [K.typ_smul, K.typ_smul]
      exact h p hp q hq fun h' => hpq (h' ▸ rfl)

theorem pairs_smul (π : Equiv.Perm Pos) (C : Conf) :
    K.pairs (π • C) = (K.pairs C).image (Sym2.map π) := by
  ext Q
  rw [mem_image, mem_pairs]
  constructor
  · intro h
    refine ⟨Sym2.map π.symm Q, ?_, ?_⟩
    · rw [mem_pairs, ← K.isPair_smul_map π, Sym2.map_map]
      simpa using h
    · rw [Sym2.map_map]
      simp
  · rintro ⟨P, hP, rfl⟩
    exact (K.isPair_smul_map π C P).2 ((K.mem_pairs).1 hP)

theorem edge_smul (π : Equiv.Perm Pos) (C : Conf) (P : Sym2 Pos) :
    K.edge (π • C) (Sym2.map π P) = K.edge C P := by
  simp only [edge, Sym2.map_map]
  congr 1
  funext p
  exact K.typ_smul π C p

/-- Under (C2), every `D_c` commutes with transport, so it is well defined on classes (the
paragraph after Definition 3.3, ALG-015). -/
theorem weighted_equivariant (h2 : K.Natural) (c : Sym2 Ty → k) :
    Equivariant (Equiv.Perm Pos) (K.weighted c) := by
  intro π
  refine linearMap_ext_single fun C => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, transport_single, weighted_single,
    weighted_single, K.pairs_smul, sum_image fun P _ Q _ h => Sym2.map.injective π.injective h,
    map_sum]
  refine sum_congr rfl fun P hP => ?_
  have hN := K.isMatching_singleton ((K.mem_pairs).1 hP)
  have h2P := h2 π hN
  rw [image_singleton] at h2P
  rw [K.edge_smul, h2P, map_smul]
  rfl

theorem kept_smul_iff {R : Set Ty} {B : Set Sym} (π : Equiv.Perm Pos) (C : Conf) :
    K.Kept R B (π • C) ↔ K.Kept R B C := by
  constructor
  · intro h p hp hreq
    apply h (π p) (K.mem_positions_smul.2 hp)
    rwa [Required, K.typ_smul]
  · intro h q hq hreq
    have hq' : π (π.symm q) ∈ K.positions (π • C) := by rwa [Equiv.apply_symm_apply]
    apply h (π.symm q) (K.mem_positions_smul.1 hq')
    rw [Required, ← K.typ_smul π C (π.symm q), Equiv.apply_symm_apply]
    exact hreq

/-- Every `cp_{B,R}` commutes with transport, since transport keeps types (the paragraph after
Definition 3.3, ALG-015). No axiom is used. -/
theorem project_equivariant (R : Set Ty) (B : Set Sym) :
    Equivariant (Equiv.Perm Pos) (K.project R B) := by
  intro π
  refine linearMap_ext_single fun C => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, transport_single]
  by_cases h : K.Kept R B C
  · rw [K.project_single_of_kept ((K.kept_smul_iff π C).2 h), K.project_single_of_kept h,
      transport_single]
  · rw [K.project_single_of_not_kept (fun h' => h ((K.kept_smul_iff π C).1 h')),
      K.project_single_of_not_kept h, map_zero]

/-- **The operators of multiplicities on the configuration algebra** (Paper II at e8453b24,
Definition 5.4, ALG-045): the operators `D^forced_B`, `D^free_τ` and `cp_{B,R}` on the formal
combinations of the classes of configurations under transport, induced from the configurations by
(C2), in a linear contraction system that satisfies (C1), (C2) and (C4). -/
noncomputable def classOperators (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (R : Set Ty) : MultiplicityOperators k (Orbits (Equiv.Perm Pos) Conf →₀ k) Sym (Sym → k) :=
  (K.multiplicityOperators h1 h4 R).descend (fun _ => K.weighted_equivariant h2 _)
    (fun _ => K.weighted_equivariant h2 _) (fun B => K.project_equivariant R B)

/-- `E_{(τ,B),R}` on the configuration algebra, induced from the configurations. -/
noncomputable def classExpectation (R : Set Ty) (τ : Sym → k) (B : Set Sym) :
    Module.End k (Orbits (Equiv.Perm Pos) Conf →₀ k) :=
  descend (Equiv.Perm Pos) (K.expectation R τ B)

/-- Under (C2), `E_{(τ,B),R}` on the configuration algebra is `cp_{B,R} e^{D_{(τ,B),R}}` for the
induced operators. -/
theorem classExpectation_eq (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged) (R : Set Ty)
    (τ : Sym → k) (B : Set Sym) :
    K.classExpectation R τ B = (K.classOperators h1 h2 h4 R).expectation τ B :=
  ((K.multiplicityOperators h1 h4 R).descend_expectation _ _ _ τ B).symm

/-- **Theorem 5.6** (Paper II at e8453b24, ALG-047), *Staging adds multiplicities*, on the
configuration algebra of a linear contraction system that satisfies (C1), (C2) and (C4):
`E_{(τ',B'),R} E_{(τ,B),R} = E_{(τ + τ', B ∪ B'),R}`. No regime is assumed, and locality (C3) is not
used. -/
theorem classExpectation_mul_classExpectation [CharZero k] (h1 : K.TypesKept) (h2 : K.Natural)
    (h4 : K.Staged) (R : Set Ty) (τ τ' : Sym → k) (B B' : Set Sym) :
    K.classExpectation R τ' B' * K.classExpectation R τ B =
      K.classExpectation R (τ + τ') (B ∪ B') := by
  rw [K.classExpectation_eq h1 h2 h4, K.classExpectation_eq h1 h2 h4,
    K.classExpectation_eq h1 h2 h4]
  exact (K.classOperators h1 h2 h4 R).expectation_mul_expectation τ τ' B B'

/-- **Theorem 5.6** (ALG-047) on the configuration algebra: `E_{(0,∅),R}` is the identity. -/
theorem classExpectation_zero_empty (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (R : Set Ty) : K.classExpectation R 0 ∅ = 1 := by
  rw [K.classExpectation_eq h1 h2 h4]
  exact (K.classOperators h1 h2 h4 R).expectation_zero_empty

end LinearContractionSystem

end Contraction
