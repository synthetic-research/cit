import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Tactic.Group
import TranscendentalSyntaxMathlib.Algebra.GroupoidSeries
import TranscendentalSyntaxMathlib.Algebra.GroupoidsOver

/-!
# Framed fibres and characters

Draft.
-/

namespace Contraction

open CategoryTheory MulAction

universe u v u' v' u'' v'' w w'

/-! ## Cosets, fixed points and Gassmann equivalence -/

section Cosets

variable {G : Type*} [Group G]

/-- A coset `gH` is fixed by `y` exactly when `g⁻¹ y g ∈ H`. -/
theorem mk_mem_fixedBy_quotient_iff {H : Subgroup G} {y g : G} :
    (g : G ⧸ H) ∈ fixedBy (G ⧸ H) y ↔ g⁻¹ * y * g ∈ H := by
  rw [mem_fixedBy, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, ← H.inv_mem_iff]
  simp [mul_assoc]

/-- The elements `g` with `g⁻¹ y g = h`, for `h` conjugate to `y`, are as many as the elements of
the centraliser `C(y)` of `y`. -/
theorem natCard_conj_eq {y h : G} (hh : IsConj y h) :
    Nat.card {g : G // g⁻¹ * y * g = h} = Nat.card (Subgroup.centralizer {y}) := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 hh
  refine Nat.card_congr
    { toFun := fun g => ⟨g.1 * c, ?_⟩
      invFun := fun z => ⟨z.1 * c⁻¹, ?_⟩
      left_inv := fun g => by simp
      right_inv := fun z => by simp }
  · rw [Subgroup.mem_centralizer_singleton_iff]
    change g.1 * c * y = y * (g.1 * c)
    calc g.1 * c * y = g.1 * (c * y * c⁻¹) * c := by group
      _ = g.1 * (g.1⁻¹ * y * g.1) * c := by rw [g.2]
      _ = y * (g.1 * c) := by group
  · have hz : z.1 * y = y * z.1 := Subgroup.mem_centralizer_singleton_iff.1 z.2
    calc (z.1 * c⁻¹)⁻¹ * y * (z.1 * c⁻¹) = c * z.1⁻¹ * (y * z.1) * c⁻¹ := by group
      _ = c * z.1⁻¹ * (z.1 * y) * c⁻¹ := by rw [hz]
      _ = c * y * c⁻¹ := by group

/-- **Fixed cosets**: `y` fixes `|C(y)| |H ∩ y^G| / |H|` cosets of `H`, with `C(y)` the centraliser
and `y^G` the conjugacy class of `y`. -/
theorem natCard_fixedBy_quotient_mul_natCard [Finite G] (H : Subgroup G) (y : G) :
    Nat.card (fixedBy (G ⧸ H) y) * Nat.card H =
      Nat.card (Subgroup.centralizer {y}) * Nat.card ↥((H : Set G) ∩ conjugatesOf y) := by
  classical
  let S : Set G := {g | g⁻¹ * y * g ∈ H}
  have h1 : Nat.card S = Nat.card H * Nat.card (fixedBy (G ⧸ H) y) := by
    have hS : S = QuotientGroup.mk ⁻¹' fixedBy (G ⧸ H) y := by
      ext g
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, mk_mem_fixedBy_quotient_iff]
    rw [hS, Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H _), Nat.card_prod]
  let f : S → ↥((H : Set G) ∩ conjugatesOf y) := fun g =>
    ⟨g.1⁻¹ * y * g.1, g.2, isConj_iff.2 ⟨g.1⁻¹, by simp⟩⟩
  have hfib (t : ↥((H : Set G) ∩ conjugatesOf y)) :
      Nat.card {s : S // f s = t} = Nat.card (Subgroup.centralizer {y}) := by
    rw [← natCard_conj_eq t.2.2]
    refine Nat.card_congr
      { toFun := fun s => ⟨s.1.1, congrArg Subtype.val s.2⟩
        invFun := fun g => ⟨⟨g.1, show g.1⁻¹ * y * g.1 ∈ H by rw [g.2]; exact t.2.1⟩,
          Subtype.ext g.2⟩
        left_inv := fun s => rfl
        right_inv := fun g => rfl }
  have := Fintype.ofFinite ↥((H : Set G) ∩ conjugatesOf y)
  have h2 : Nat.card S =
      Nat.card (Subgroup.centralizer {y}) * Nat.card ↥((H : Set G) ∩ conjugatesOf y) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    ring
  rw [mul_comm, ← h1, h2]

/-- Every coset is fixed by `1`, and there are `|G|/|H|` of them. -/
theorem natCard_fixedBy_one_quotient_mul_natCard (H : Subgroup G) :
    Nat.card (fixedBy (G ⧸ H) (1 : G)) * Nat.card H = Nat.card G := by
  rw [fixedBy_one_eq_univ, Nat.card_univ, ← H.card_eq_card_quotient_mul_card_subgroup]

/-- `|C(y)| |y^G| = |G|`: the fixed cosets of the whole group. -/
theorem natCard_centralizer_mul_natCard_conjugatesOf [Finite G] (y : G) :
    Nat.card (Subgroup.centralizer {y}) * Nat.card (conjugatesOf y) = Nat.card G := by
  have h := natCard_fixedBy_quotient_mul_natCard (⊤ : Subgroup G) y
  have hfix : fixedBy (G ⧸ (⊤ : Subgroup G)) y = Set.univ :=
    Set.eq_univ_of_forall fun _ => QuotientGroup.subsingleton_quotient_top.elim _ _
  have hone : Nat.card (G ⧸ (⊤ : Subgroup G)) = 1 := Subgroup.index_top
  rw [hfix, Nat.card_univ, hone, one_mul, Subgroup.coe_top, Set.univ_inter, Subgroup.card_top] at h
  exact h.symm

/-- The fixed cosets determine the numbers `|H ∩ y^G|`: `|H ∩ y^G| χ(1) = χ(y) |y^G|`, for the
permutation character `χ` of `G` on the cosets of `H`. -/
theorem natCard_inter_conjugatesOf_mul [Finite G] (H : Subgroup G) (y : G) :
    Nat.card ↥((H : Set G) ∩ conjugatesOf y) * Nat.card (fixedBy (G ⧸ H) (1 : G)) =
      Nat.card (fixedBy (G ⧸ H) y) * Nat.card (conjugatesOf y) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
  calc Nat.card ↥((H : Set G) ∩ conjugatesOf y) * Nat.card (fixedBy (G ⧸ H) (1 : G)) *
        Nat.card H
      = Nat.card ↥((H : Set G) ∩ conjugatesOf y) *
          (Nat.card (fixedBy (G ⧸ H) (1 : G)) * Nat.card H) := by ring
    _ = Nat.card ↥((H : Set G) ∩ conjugatesOf y) *
          (Nat.card (Subgroup.centralizer {y}) * Nat.card (conjugatesOf y)) := by
        rw [natCard_fixedBy_one_quotient_mul_natCard, natCard_centralizer_mul_natCard_conjugatesOf]
    _ = Nat.card (fixedBy (G ⧸ H) y) * Nat.card H * Nat.card (conjugatesOf y) := by
        rw [natCard_fixedBy_quotient_mul_natCard]; ring
    _ = Nat.card (fixedBy (G ⧸ H) y) * Nat.card (conjugatesOf y) * Nat.card H := by ring

/-- Two subgroups `H` and `H'` of `G` are **Gassmann equivalent** in `G` when
`|H ∩ C| = |H' ∩ C|` for every conjugacy class `C` of `G`. -/
def IsGassmannEquivalent (H H' : Subgroup G) : Prop :=
  ∀ C : ConjClasses G, Nat.card ↥((H : Set G) ∩ C.carrier) = Nat.card ↥((H' : Set G) ∩ C.carrier)

/-- The conjugacy class of `y`, as a set, is `conjugatesOf y`. -/
theorem carrier_mk_eq_conjugatesOf (y : G) : (ConjClasses.mk y).carrier = conjugatesOf y := by
  ext b
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
  rfl

theorem isGassmannEquivalent_iff {H H' : Subgroup G} :
    IsGassmannEquivalent H H' ↔ ∀ y : G,
      Nat.card ↥((H : Set G) ∩ conjugatesOf y) = Nat.card ↥((H' : Set G) ∩ conjugatesOf y) := by
  refine ⟨fun h y => ?_, fun h C => ?_⟩
  · simpa only [carrier_mk_eq_conjugatesOf] using h (ConjClasses.mk y)
  · obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective C
    simpa only [carrier_mk_eq_conjugatesOf] using h y

theorem IsGassmannEquivalent.refl (H : Subgroup G) : IsGassmannEquivalent H H := fun _ => rfl

theorem IsGassmannEquivalent.symm {H H' : Subgroup G} (h : IsGassmannEquivalent H H') :
    IsGassmannEquivalent H' H := fun C => (h C).symm

theorem IsGassmannEquivalent.trans {H H' H'' : Subgroup G} (h : IsGassmannEquivalent H H')
    (h' : IsGassmannEquivalent H' H'') : IsGassmannEquivalent H H'' := fun C => (h C).trans (h' C)

/-- `|H| = ∑_C |H ∩ C|`, over the conjugacy classes `C` of `G`. -/
theorem natCard_eq_finsum_inter_carrier [Finite G] (H : Subgroup G) :
    Nat.card H = ∑ᶠ C : ConjClasses G, Nat.card ↥((H : Set G) ∩ C.carrier) := by
  have := Fintype.ofFinite (ConjClasses G)
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun h => ⟨ConjClasses.mk h.1, h.1, h.2, ConjClasses.mem_carrier_mk⟩
      invFun := fun x => ⟨x.2.1, x.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, _, hC⟩ =>
        Sigma.subtype_ext (ConjClasses.mem_carrier_iff_mk_eq.1 hC) rfl }

/-- Gassmann equivalent subgroups have the same order: summing over the classes. -/
theorem IsGassmannEquivalent.natCard_eq [Finite G] {H H' : Subgroup G}
    (h : IsGassmannEquivalent H H') : Nat.card H = Nat.card H' := by
  rw [natCard_eq_finsum_inter_carrier H, natCard_eq_finsum_inter_carrier H']
  exact finsum_congr h

/-- **Permutation characters and Gassmann equivalence**: `H` and `H'` are Gassmann equivalent in
`G` exactly when every element of `G` fixes as many cosets of `H` as of `H'`. -/
theorem isGassmannEquivalent_iff_natCard_fixedBy [Finite G] {H H' : Subgroup G} :
    IsGassmannEquivalent H H' ↔
      ∀ y : G, Nat.card (fixedBy (G ⧸ H) y) = Nat.card (fixedBy (G ⧸ H') y) := by
  constructor
  · intro h y
    have h1 := natCard_fixedBy_quotient_mul_natCard H y
    rw [isGassmannEquivalent_iff.1 h y, ← natCard_fixedBy_quotient_mul_natCard H' y,
      ← h.natCard_eq] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  · intro h
    have : Nonempty (fixedBy (G ⧸ H') (1 : G)) := ⟨⟨((1 : G) : G ⧸ H'), one_smul _ _⟩⟩
    have hH : Nat.card H = Nat.card H' := by
      have h1 := natCard_fixedBy_one_quotient_mul_natCard H
      rw [h 1, ← natCard_fixedBy_one_quotient_mul_natCard H'] at h1
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
    refine isGassmannEquivalent_iff.2 fun y => ?_
    have h1 := natCard_fixedBy_quotient_mul_natCard H y
    rw [h y, hH, natCard_fixedBy_quotient_mul_natCard H' y] at h1
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h1).symm

end Cosets

/-! ## Equivariant bijections and decompositions -/

section Decomposition

/-- A bijection that carries the action of `g` to that of `φ g` carries the elements that `g`
fixes to those that `φ g` fixes. -/
def fixedByEquiv {G α H β : Type*} [Monoid G] [MulAction G α] [Monoid H] [MulAction H β]
    (e : α ≃ β) (φ : G → H)
    (he : ∀ (g : G) (a : α), e (g • a) = φ g • e a) (g : G) : fixedBy α g ≃ fixedBy β (φ g) :=
  e.subtypeEquiv fun a => by rw [mem_fixedBy, mem_fixedBy, ← he, e.apply_eq_iff_eq]

variable {G : Type*} [Group G] {α : Type*} [MulAction G α] {I : Type*}

/-- The elements of a disjoint union that `g` fixes are those of its summands. -/
def fixedBySigmaEquiv (β : I → Type*) [∀ i, MulAction G (β i)] (g : G) :
    fixedBy (Σ i, β i) g ≃ Σ i, fixedBy (β i) g where
  toFun := fun ⟨⟨i, b⟩, h⟩ => ⟨i, b, by simpa [mem_fixedBy, Sigma.smul_mk] using h⟩
  invFun := fun ⟨i, b, h⟩ => ⟨⟨i, b⟩, by simpa [mem_fixedBy, Sigma.smul_mk] using h⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

theorem natCard_fixedBy_sigma [Finite I] (β : I → Type*) [∀ i, MulAction G (β i)]
    [∀ i, Finite (β i)] (g : G) :
    Nat.card (fixedBy (Σ i, β i) g) = ∑ᶠ i, Nat.card (fixedBy (β i) g) := by
  have := Fintype.ofFinite I
  rw [Nat.card_congr (fixedBySigmaEquiv β g), Nat.card_sigma, finsum_eq_sum_of_fintype]

/-- **The decomposition into orbits along an invariant map** `c : α → I`: when `c` is constant on
orbits, `c (b i) = i`, and every `a` lies in the orbit of `b (c a)`, the `G`-set `α` is the
disjoint union of the orbits of the points `b i`. -/
def sigmaOrbitEquiv (c : α → I) (b : I → α) (hc : ∀ (g : G) (a : α), c (g • a) = c a)
    (hcb : ∀ i, c (b i) = i) (hb : ∀ a, a ∈ orbit G (b (c a))) : α ≃ Σ i, orbit G (b i) where
  toFun a := ⟨c a, a, hb a⟩
  invFun x := x.2
  left_inv _ := rfl
  right_inv := fun ⟨i, _, ha⟩ =>
    Sigma.subtype_ext (by obtain ⟨g, rfl⟩ := ha; exact (hc g (b i)).trans (hcb i)) rfl

theorem sigmaOrbitEquiv_smul (c : α → I) (b : I → α) (hc : ∀ (g : G) (a : α), c (g • a) = c a)
    (hcb : ∀ i, c (b i) = i) (hb : ∀ a, a ∈ orbit G (b (c a))) (g : G) (a : α) :
    sigmaOrbitEquiv c b hc hcb hb (g • a) = g • sigmaOrbitEquiv c b hc hcb hb a :=
  Sigma.subtype_ext (hc g a) rfl

/-- The orbit of `b` is the set of cosets `G/H` of a subgroup `H` equal to the stabiliser of `b`,
by `g • b ↦ gH`. -/
noncomputable def orbitEquivQuotient (b : α) {H : Subgroup G} (h : stabilizer G b = H) :
    orbit G b ≃ G ⧸ H :=
  (orbitEquivQuotientStabilizer G b).trans (Subgroup.quotientEquivOfEq h)

theorem orbitEquivQuotient_symm_mk (b : α) {H : Subgroup G} (h : stabilizer G b = H) (g : G) :
    ((orbitEquivQuotient b h).symm (g : G ⧸ H) : α) = g • b :=
  rfl

/-- `orbitEquivQuotient` carries the action on the orbit to multiplication on the left. -/
theorem orbitEquivQuotient_smul (b : α) {H : Subgroup G} (h : stabilizer G b = H) (g : G)
    (x : orbit G b) : orbitEquivQuotient b h (g • x) = g • orbitEquivQuotient b h x := by
  obtain ⟨q, rfl⟩ := (orbitEquivQuotient b h).symm.surjective x
  rw [Equiv.apply_symm_apply]
  have key : g • (orbitEquivQuotient b h).symm q = (orbitEquivQuotient b h).symm (g • q) := by
    induction q using QuotientGroup.induction_on with
    | H k =>
      apply Subtype.ext
      rw [orbit.coe_smul, orbitEquivQuotient_symm_mk, MulAction.Quotient.smul_mk, smul_eq_mul,
        orbitEquivQuotient_symm_mk, mul_smul]
  rw [key, Equiv.apply_symm_apply]

/-- **The decomposition into cosets**: along an invariant map `c` whose fibres are the orbits of
points `b i` with stabilisers `H i`, the `G`-set `α` is the disjoint union of the sets of cosets
`G/H i`, on which `G` acts by multiplication on the left (`sigmaQuotientEquiv_smul`). -/
noncomputable def sigmaQuotientEquiv (c : α → I) (b : I → α) (H : I → Subgroup G)
    (hc : ∀ (g : G) (a : α), c (g • a) = c a) (hcb : ∀ i, c (b i) = i)
    (hb : ∀ a, a ∈ orbit G (b (c a))) (hH : ∀ i, stabilizer G (b i) = H i) :
    α ≃ Σ i, G ⧸ H i :=
  (sigmaOrbitEquiv c b hc hcb hb).trans
    (Equiv.sigmaCongrRight fun i => orbitEquivQuotient (b i) (hH i))

theorem sigmaQuotientEquiv_smul (c : α → I) (b : I → α) (H : I → Subgroup G)
    (hc : ∀ (g : G) (a : α), c (g • a) = c a) (hcb : ∀ i, c (b i) = i)
    (hb : ∀ a, a ∈ orbit G (b (c a))) (hH : ∀ i, stabilizer G (b i) = H i) (g : G) (a : α) :
    sigmaQuotientEquiv c b H hc hcb hb hH (g • a) = g • sigmaQuotientEquiv c b H hc hcb hb hH a := by
  rw [sigmaQuotientEquiv, Equiv.trans_apply, Equiv.trans_apply, sigmaOrbitEquiv_smul]
  generalize sigmaOrbitEquiv c b hc hcb hb a = x
  obtain ⟨i, x⟩ := x
  exact congrArg (Sigma.mk i) (orbitEquivQuotient_smul (b i) (hH i) g x)

end Decomposition

/-- `Aut(K)` is finite when `K` has finitely many endomorphisms. -/
instance instFiniteAut {C : Type u} [Category.{v} C] (K : C) [Finite (K ⟶ K)] : Finite (Aut K) :=
  Finite.of_injective (fun a : Aut K => a.asIso.hom) fun _ _ h => Aut.ext (Iso.ext h)

/-! ## Framed fibres -/

namespace GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w} {Y : Type u'} [Groupoid.{v'} Y]
  (X : GroupoidOver B W Y)

/-- A **framed pair** of degree `n` by `K`: an object `x` of degree `n` with a *frame* of `x` by
`K`, a morphism `ψ : K ⟶ p(x)` of `B`. -/
structure FramedPair (n : ℕ) (K : B) where
  /-- The object `x`. -/
  obj : Y
  degree_obj : X.degree obj = n
  /-- The frame `ψ : K ⟶ p(x)`. -/
  frame : K ⟶ X.proj.obj obj

namespace FramedPair

variable {X} {n : ℕ} {K K' : B}

/-- `(x, ψ)` and `(x', ψ')` lie in one class when `ψ' = p(h) ψ` for a morphism `h : x ⟶ x'`, in
diagrammatic order `ψ' = ψ ≫ p(h)`. -/
def Rel (a a' : X.FramedPair n K) : Prop :=
  ∃ h : a.obj ⟶ a'.obj, a'.frame = a.frame ≫ X.proj.map h

theorem rel_refl (a : X.FramedPair n K) : Rel a a := ⟨𝟙 _, by simp⟩

theorem Rel.symm {a a' : X.FramedPair n K} : Rel a a' → Rel a' a := fun ⟨h, e⟩ =>
  ⟨inv h, by simp [e]⟩

theorem Rel.trans {a a' a'' : X.FramedPair n K} : Rel a a' → Rel a' a'' → Rel a a'' :=
  fun ⟨h, e⟩ ⟨h', e'⟩ => ⟨h ≫ h', by simp [e', e]⟩

/-- The framed pairs, related by `Rel`. -/
instance setoid : Setoid (X.FramedPair n K) := ⟨Rel, ⟨rel_refl, Rel.symm, Rel.trans⟩⟩

/-- `y ∈ Aut(K)` sends `(x, ψ)` to `(x, ψ y⁻¹)`, in diagrammatic order `y⁻¹ ≫ ψ`. -/
instance : SMul (Aut K) (X.FramedPair n K) where
  smul y a := ⟨a.obj, a.degree_obj, y.asIso.inv ≫ a.frame⟩

@[simp]
theorem smul_obj (y : Aut K) (a : X.FramedPair n K) : (y • a).obj = a.obj :=
  rfl

@[simp]
theorem smul_frame (y : Aut K) (a : X.FramedPair n K) :
    (y • a).frame = y.asIso.inv ≫ a.frame :=
  rfl

theorem smul_mk (y : Aut K) (x : Y) (hx : X.degree x = n) (ψ : K ⟶ X.proj.obj x) :
    y • (⟨x, hx, ψ⟩ : X.FramedPair n K) = ⟨x, hx, y.asIso.inv ≫ ψ⟩ :=
  rfl

instance : MulAction (Aut K) (X.FramedPair n K) where
  one_smul := fun ⟨x, hx, ψ⟩ => by rw [smul_mk]; simp
  mul_smul y y' := fun ⟨x, hx, ψ⟩ => by simp only [smul_mk, Aut.mul_asIso, Iso.trans_inv,
    Category.assoc]

/-- A morphism `k : K ≅ K'` of `B` sends the framed pair `(x, ψ)` by `K` to `(x, ψ k⁻¹)` by
`K'`, in diagrammatic order `k⁻¹ ≫ ψ`. -/
def congr (k : K ≅ K') (a : X.FramedPair n K) : X.FramedPair n K' :=
  ⟨a.obj, a.degree_obj, k.inv ≫ a.frame⟩

end FramedPair

/-- The **framed fibre** `F_X(n, K)`: the classes of the framed pairs of degree `n` by `K`. -/
def FramedFibre (n : ℕ) (K : B) : Type _ :=
  Quotient (FramedPair.setoid (X := X) (n := n) (K := K))

namespace FramedFibre

variable {X} {n : ℕ} {K K' : B}

/-- The class `[x, ψ]` of a framed pair. -/
def mk (a : X.FramedPair n K) : X.FramedFibre n K :=
  Quotient.mk _ a

theorem mk_eq_mk {a a' : X.FramedPair n K} : mk a = mk a' ↔ FramedPair.Rel a a' :=
  Quotient.eq (r := FramedPair.setoid)

@[elab_as_elim]
theorem ind {motive : X.FramedFibre n K → Prop} (h : ∀ a, motive (mk a))
    (f : X.FramedFibre n K) : motive f :=
  Quotient.ind h f

/-- `Aut(K)` acts on the framed fibre: `y` sends `[x, ψ]` to `[x, ψ y⁻¹]`. -/
instance : MulAction (Aut K) (X.FramedFibre n K) where
  smul y := Quotient.map (y • ·) fun a a' hr => by
    obtain ⟨h, e⟩ := hr
    exact ⟨h, by simp [e]⟩
  one_smul := Quotient.ind fun a => congrArg (Quotient.mk _) (one_smul _ a)
  mul_smul y y' := Quotient.ind fun a => congrArg (Quotient.mk _) (mul_smul y y' a)

theorem smul_mk (y : Aut K) (a : X.FramedPair n K) : y • mk a = mk (y • a) :=
  rfl

end FramedFibre

variable {n : ℕ} {K K' : B}

/-- The **character** of `X` at `n` and `K`: `χ_X(n, K; y)` is the number of elements of
`F_X(n, K)` that `y ∈ Aut(K)` fixes, the permutation character of the action of `Aut(K)`. -/
noncomputable def character (n : ℕ) (K : B) (y : Aut K) : ℕ :=
  Nat.card (fixedBy (X.FramedFibre n K) y)

/-- The series `χ_X(K; y) := ∑_{n ≥ 1} χ_X(n, K; y) z^n`, with coefficients in `ℕ`. -/
noncomputable def characterSeries (K : B) (y : Aut K) : PowerSeries ℕ :=
  PowerSeries.mk fun n => if n = 0 then 0 else X.character n K y

theorem coeff_characterSeries (K : B) (y : Aut K) (n : ℕ) :
    PowerSeries.coeff n (X.characterSeries K y) = if n = 0 then 0 else X.character n K y := by
  rw [characterSeries, PowerSeries.coeff_mk]

/-- **The framed fibre is finite** when `B` has finite hom-sets and `X` finitely many classes of
degree `n`: an object has finitely many frames by `K`. -/
theorem finite_framedFibre [∀ K K' : B, Finite (K ⟶ K')]
    (hn : {κ : IsoClasses Y | X.degree κ.out = n}.Finite) : Finite (X.FramedFibre n K) := by
  have := hn.to_subtype
  refine Finite.of_surjective (fun p : Σ κ : {κ : IsoClasses Y | X.degree κ.out = n},
    (K ⟶ X.proj.obj κ.1.out) => FramedFibre.mk ⟨p.1.1.out, p.1.2, p.2⟩) ?_
  refine FramedFibre.ind fun a => ?_
  obtain ⟨h⟩ := nonempty_hom_out a.obj
  exact ⟨⟨⟨isoClass a.obj, (X.degree_eq_of_hom h).symm.trans a.degree_obj⟩,
    a.frame ≫ X.proj.map (inv h)⟩, FramedFibre.mk_eq_mk.2 ⟨h, by simp⟩⟩

end GroupoidOver

end Contraction
