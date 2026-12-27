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

/-- `χ_X(n, K; y) = 0` when no object of degree `n` has a frame by `K`. -/
theorem character_eq_zero_of_isEmpty [IsEmpty (X.FramedPair n K)] (y : Aut K) :
    X.character n K y = 0 := by
  have : IsEmpty (X.FramedFibre n K) :=
    ⟨fun f => by induction f using FramedFibre.ind with | h a => exact isEmptyElim a⟩
  exact Nat.card_eq_zero.2 (Or.inl ⟨fun f => isEmptyElim f.1⟩)

/-! ### Transport along a morphism of `B` -/

/-- **Transport along `k`**: a morphism `k : K ≅ K'` of `B` gives the bijection
`F_X(n, K) ≃ F_X(n, K')` that sends `[x, ψ]` to `[x, ψ k⁻¹]`. -/
def framedFibreCongr (k : K ≅ K') : X.FramedFibre n K ≃ X.FramedFibre n K' where
  toFun := Quotient.map (FramedPair.congr k) fun a a' hr => by
    obtain ⟨h, e⟩ := hr
    exact ⟨h, by simp [FramedPair.congr, e]⟩
  invFun := Quotient.map (FramedPair.congr k.symm) fun a a' hr => by
    obtain ⟨h, e⟩ := hr
    exact ⟨h, by simp [FramedPair.congr, e]⟩
  left_inv := Quotient.ind fun ⟨_, _, _⟩ => congrArg (Quotient.mk _) (by simp [FramedPair.congr])
  right_inv := Quotient.ind fun ⟨_, _, _⟩ => congrArg (Quotient.mk _) (by simp [FramedPair.congr])

theorem framedFibreCongr_mk (k : K ≅ K') (a : X.FramedPair n K) :
    X.framedFibreCongr k (FramedFibre.mk a) = FramedFibre.mk (a.congr k) :=
  rfl

/-- Transport along `k` carries the action of `y` to that of `k y k⁻¹`. -/
theorem framedFibreCongr_smul (k : K ≅ K') (y : Aut K) (f : X.FramedFibre n K) :
    X.framedFibreCongr k (y • f) = Aut.autMulEquivOfIso k y • X.framedFibreCongr k f := by
  induction f using FramedFibre.ind with
  | h a =>
    obtain ⟨x, hx, ψ⟩ := a
    rw [FramedFibre.smul_mk, framedFibreCongr_mk, framedFibreCongr_mk, FramedFibre.smul_mk]
    congr 1
    simp [FramedPair.congr, FramedPair.smul_mk]

/-- **`K` matters only up to variants**: `χ_X(n, K'; k y k⁻¹) = χ_X(n, K; y)` for a morphism
`k : K ≅ K'` of `B`. -/
theorem character_autMulEquivOfIso (k : K ≅ K') (y : Aut K) :
    X.character n K' (Aut.autMulEquivOfIso k y) = X.character n K y :=
  (Nat.card_congr (fixedByEquiv (X.framedFibreCongr k) (Aut.autMulEquivOfIso k)
    (X.framedFibreCongr_smul k) y)).symm

/-- **A class function**: `χ_X(n, K; c y c⁻¹) = χ_X(n, K; y)`. -/
theorem character_conj (c y : Aut K) : X.character n K (c * y * c⁻¹) = X.character n K y := by
  have h : Aut.autMulEquivOfIso c.asIso y = c * y * c⁻¹ := by
    ext
    simp
  rw [← h, character_autMulEquivOfIso]

/-- `χ_X(n, K; y)` depends only on the conjugacy class of `y`. -/
theorem character_eq_of_isConj {y y' : Aut K} (h : IsConj y y') :
    X.character n K y = X.character n K y' := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact (X.character_conj c y).symm

theorem characterSeries_autMulEquivOfIso (k : K ≅ K') (y : Aut K) :
    X.characterSeries K' (Aut.autMulEquivOfIso k y) = X.characterSeries K y := by
  ext n
  simp only [coeff_characterSeries, character_autMulEquivOfIso]

theorem characterSeries_eq_of_isConj {y y' : Aut K} (h : IsConj y y') :
    X.characterSeries K y = X.characterSeries K y' := by
  ext n
  simp only [coeff_characterSeries, X.character_eq_of_isConj h]

/-! ### Framed images -/

/-- The **framed image** `ψ⁻¹ p(Aut x) ψ ≤ Aut(K)` of the group of `x`, for a frame
`ψ : K ⟶ p(x)`. -/
noncomputable def framedImage (x : Y) (ψ : K ⟶ X.proj.obj x) : Subgroup (Aut K) :=
  (X.proj.mapAut x).range.map (Aut.autMulEquivOfIso (asIso ψ).symm).toMonoidHom

theorem mem_framedImage_iff {x : Y} {ψ : K ⟶ X.proj.obj x} {a : Aut K} :
    a ∈ X.framedImage x ψ ↔ ∃ g : x ⟶ x, a.asIso.hom ≫ ψ = ψ ≫ X.proj.map g := by
  simp only [framedImage, Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g.asIso.hom, by simp⟩
  · rintro ⟨g, hg⟩
    refine ⟨_, ⟨Aut.of (asIso g), rfl⟩, ?_⟩
    ext
    simp [← reassoc_of% hg]

/-- The stabiliser of `[x, ψ]` in `Aut(K)` is the framed image `ψ⁻¹ p(Aut x) ψ`. -/
theorem stabilizer_mk (a : X.FramedPair n K) :
    stabilizer (Aut K) (FramedFibre.mk a) = X.framedImage a.obj a.frame := by
  ext y
  rw [mem_stabilizer_iff, FramedFibre.smul_mk, FramedFibre.mk_eq_mk, mem_framedImage_iff]
  refine exists_congr fun h => ?_
  rw [FramedPair.smul_frame, Category.assoc, Iso.eq_inv_comp]

/-! ### Classes over `K` and the lemma on cosets -/

/-- The classes of degree `n` over `K`: the classes `κ` of objects of degree `n` that have a frame
by `K`, that is whose image under `p` is isomorphic to `K`. -/
def classesOver (n : ℕ) (K : B) : Set (IsoClasses Y) :=
  {κ | X.degree κ.out = n ∧ Nonempty (K ⟶ X.proj.obj κ.out)}

theorem FramedPair.isoClass_mem_classesOver (a : X.FramedPair n K) :
    isoClass a.obj ∈ X.classesOver n K := by
  obtain ⟨h⟩ := nonempty_hom_out a.obj
  exact ⟨(X.degree_eq_of_hom h).symm.trans a.degree_obj, ⟨a.frame ≫ X.proj.map (inv h)⟩⟩

theorem finite_classesOver (hn : {κ : IsoClasses Y | X.degree κ.out = n}.Finite) :
    (X.classesOver n K).Finite :=
  hn.subset fun _ hκ => hκ.1

/-- The class of the object of an element of `F_X(n, K)`, a class of degree `n` over `K`. -/
def framedClass : X.FramedFibre n K → X.classesOver n K :=
  Quotient.lift (fun a => ⟨isoClass a.obj, a.isoClass_mem_classesOver⟩) fun _ _ hr => by
    obtain ⟨h, _⟩ := hr
    exact Subtype.ext (isoClass_eq_iff.2 ⟨h⟩)

theorem framedClass_mk (a : X.FramedPair n K) :
    X.framedClass (FramedFibre.mk a) = ⟨isoClass a.obj, a.isoClass_mem_classesOver⟩ :=
  rfl

theorem framedClass_smul (y : Aut K) (f : X.FramedFibre n K) :
    X.framedClass (y • f) = X.framedClass f := by
  induction f using FramedFibre.ind with
  | h a => rfl

/-- Two elements of `F_X(n, K)` lie in one orbit of `Aut(K)` exactly when their objects are
isomorphic. -/
theorem mem_orbit_iff {f f' : X.FramedFibre n K} :
    f' ∈ orbit (Aut K) f ↔ X.framedClass f' = X.framedClass f := by
  refine ⟨fun ⟨y, hy⟩ => by rw [← hy, framedClass_smul], ?_⟩
  induction f using FramedFibre.ind with | h a => ?_
  induction f' using FramedFibre.ind with | h a' => ?_
  intro hc
  obtain ⟨h⟩ := isoClass_eq_iff.1 (congrArg Subtype.val hc)
  refine ⟨Aut.of (asIso (a.frame ≫ X.proj.map (inv h) ≫ inv a'.frame)), ?_⟩
  change Aut.of _ • FramedFibre.mk a = FramedFibre.mk a'
  rw [FramedFibre.smul_mk, FramedFibre.mk_eq_mk]
  exact ⟨inv h, by simp⟩

/-- **The framed image is determined up to conjugacy**: framed pairs of isomorphic objects have
framed images conjugate in `Aut(K)`. -/
theorem exists_framedImage_eq_map_conj (a a' : X.FramedPair n K)
    (h : Nonempty (a.obj ⟶ a'.obj)) : ∃ c : Aut K,
      X.framedImage a'.obj a'.frame = (X.framedImage a.obj a.frame).map (MulAut.conj c).toMonoidHom := by
  obtain ⟨c, hc⟩ := X.mem_orbit_iff.2 (Subtype.ext (isoClass_eq_iff.2 h).symm :
    X.framedClass (FramedFibre.mk a') = X.framedClass (FramedFibre.mk a))
  refine ⟨c, ?_⟩
  rw [← X.stabilizer_mk, ← X.stabilizer_mk, ← hc, stabilizer_smul_eq_stabilizer_map_conj]

/-- The chosen framed pair `(x_κ, ψ_κ)` of a class `κ` over `K`: its chosen object, with a chosen
frame. -/
noncomputable def basePair (κ : X.classesOver n K) : X.FramedPair n K :=
  ⟨κ.1.out, κ.2.1, κ.2.2.some⟩

/-- The framed image `H_κ := ψ_κ⁻¹ p(Aut x_κ) ψ_κ` of the group of a class `κ` over `K`. -/
noncomputable def classFramedImage (κ : X.classesOver n K) : Subgroup (Aut K) :=
  X.framedImage (X.basePair κ).obj (X.basePair κ).frame

theorem framedClass_basePair (κ : X.classesOver n K) :
    X.framedClass (FramedFibre.mk (X.basePair κ)) = κ :=
  Subtype.ext (isoClass_out κ.1)

/-- **The lemma on cosets** (STR-126), the bijection: `F_X(n, K)` is the disjoint union, over the
classes `κ` of degree `n` over `K`, of the sets of cosets `Aut(K)/H_κ`, on which `Aut(K)` acts by
multiplication on the left (`framedFibreEquiv_smul`). -/
noncomputable def framedFibreEquiv :
    X.FramedFibre n K ≃ Σ κ : X.classesOver n K, Aut K ⧸ X.classFramedImage κ :=
  sigmaQuotientEquiv X.framedClass (fun κ => FramedFibre.mk (X.basePair κ)) X.classFramedImage
    X.framedClass_smul X.framedClass_basePair
    (fun _ => X.mem_orbit_iff.2 (X.framedClass_basePair _).symm) fun _ => X.stabilizer_mk _

theorem framedFibreEquiv_smul (y : Aut K) (f : X.FramedFibre n K) :
    X.framedFibreEquiv (y • f) = y • X.framedFibreEquiv f :=
  sigmaQuotientEquiv_smul _ _ _ _ _ _ _ y f

/-- **The lemma on cosets** (STR-126), the count: `χ_X(n, K; y)` is the sum, over the classes `κ`
of degree `n` over `K`, of the numbers of cosets of `H_κ` that `y` fixes. -/
theorem character_eq_finsum [∀ K K' : B, Finite (K ⟶ K')]
    (hn : {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (y : Aut K) :
    X.character n K y =
      ∑ᶠ κ : X.classesOver n K, Nat.card (fixedBy (Aut K ⧸ X.classFramedImage κ) y) := by
  have := (X.finite_classesOver (K := K) hn).to_subtype
  rw [character, Nat.card_congr (fixedByEquiv X.framedFibreEquiv id X.framedFibreEquiv_smul y)]
  exact natCard_fixedBy_sigma _ y

/-- **The lemma on cosets** (STR-126), the formula:
`χ_X(n, K; y) = ∑_κ |C(y)| |H_κ ∩ y^{Aut K}| / |H_κ|`, with `C(y)` the centraliser and
`y^{Aut K}` the conjugacy class of `y` in `Aut(K)`. -/
theorem character_eq_finsum_div [∀ K K' : B, Finite (K ⟶ K')]
    (hn : {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (y : Aut K) :
    (X.character n K y : ℚ) = ∑ᶠ κ : X.classesOver n K,
      (Nat.card (Subgroup.centralizer {y}) *
        Nat.card ↥((X.classFramedImage κ : Set (Aut K)) ∩ conjugatesOf y) : ℚ) /
          Nat.card (X.classFramedImage κ) := by
  have := (X.finite_classesOver (K := K) hn).to_subtype
  have := Fintype.ofFinite (X.classesOver n K)
  rw [X.character_eq_finsum hn, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [eq_div_iff (by exact_mod_cast Nat.card_pos.ne'), ← Nat.cast_mul,
    natCard_fixedBy_quotient_mul_natCard, Nat.cast_mul]

/-! ### Counts by Burnside's lemma -/

/-- The orbits of `Aut(K)` on `F_X(n, K)` are the classes of degree `n` over `K`. -/
noncomputable def orbitsEquivClassesOver :
    orbitRel.Quotient (Aut K) (X.FramedFibre n K) ≃ X.classesOver n K :=
  Equiv.ofBijective (Quotient.lift X.framedClass fun _ _ h => X.mem_orbit_iff.1 h)
    ⟨fun ω ω' => Quotient.inductionOn₂ ω ω' fun _ _ h => Quotient.sound (X.mem_orbit_iff.2 h),
      fun κ => ⟨Quotient.mk _ (FramedFibre.mk (X.basePair κ)), X.framedClass_basePair κ⟩⟩

/-- **Counts by Burnside's lemma** (Corollary "Factoring"(1), STR-128, the displayed count): the
sum of `χ_X(n, K; y)` over `y ∈ Aut(K)` is `|Aut(K)|` times the number of classes of degree `n`
over `K`. -/
theorem finsum_character [∀ K K' : B, Finite (K ⟶ K')]
    (hn : {κ : IsoClasses Y | X.degree κ.out = n}.Finite) :
    ∑ᶠ y : Aut K, X.character n K y = Nat.card (X.classesOver n K) * Nat.card (Aut K) := by
  have := X.finite_framedFibre (K := K) hn
  have := Fintype.ofFinite (Aut K)
  have := Fintype.ofFinite (X.FramedFibre n K)
  have := Fintype.ofFinite (orbitRel.Quotient (Aut K) (X.FramedFibre n K))
  classical
  have hB := sum_card_fixedBy_eq_card_orbits_mul_card_group (Aut K) (X.FramedFibre n K)
  simp only [Fintype.card_eq_nat_card] at hB
  rw [finsum_eq_sum_of_fintype, ← Nat.card_congr X.orbitsEquivClassesOver]
  exact hB

/-- The number of classes of degree `n` over `K` is `(1/|Aut(K)|) ∑_{y ∈ Aut(K)} χ_X(n, K; y)`. -/
theorem natCard_classesOver_eq [∀ K K' : B, Finite (K ⟶ K')]
    (hn : {κ : IsoClasses Y | X.degree κ.out = n}.Finite) :
    (Nat.card (X.classesOver n K) : ℚ) =
      (Nat.card (Aut K) : ℚ)⁻¹ * ∑ᶠ y : Aut K, (X.character n K y : ℚ) := by
  have := Fintype.ofFinite (Aut K)
  have hA : (Nat.card (Aut K) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [finsum_eq_sum_of_fintype, ← Nat.cast_sum, ← finsum_eq_sum_of_fintype, X.finsum_character hn,
    Nat.cast_mul]
  rw [eq_inv_mul_iff_mul_eq₀ hA, mul_comm]

/-! ### One class over `K` -/

/-- **One class over `K`**: when `X` has at most one class of degree `n` over `K`, and so the
class of a framed pair `(x, ψ)`, `χ_X(n, K; y)` is the number of cosets of the framed image
`ψ⁻¹ p(Aut x) ψ` that `y` fixes. -/
theorem character_eq_natCard_fixedBy (h : (X.classesOver n K).Subsingleton)
    (a : X.FramedPair n K) (y : Aut K) :
    X.character n K y = Nat.card (fixedBy (Aut K ⧸ X.framedImage a.obj a.frame) y) := by
  have hall : ∀ f : X.FramedFibre n K, f ∈ orbit (Aut K) (FramedFibre.mk a) := fun f =>
    X.mem_orbit_iff.2 (Subtype.ext (h (X.framedClass f).2 (X.framedClass (FramedFibre.mk a)).2))
  let e : X.FramedFibre n K ≃ Aut K ⧸ X.framedImage a.obj a.frame :=
    (Equiv.subtypeUnivEquiv hall).symm.trans (orbitEquivQuotient _ (X.stabilizer_mk a))
  have he : ∀ (g : Aut K) (f : X.FramedFibre n K), e (g • f) = g • e f := fun g f =>
    orbitEquivQuotient_smul _ (X.stabilizer_mk a) g ⟨f, hall f⟩
  exact Nat.card_congr (fixedByEquiv e id he y)

/-- With one class over `K`, of framed image `H`, `χ_X(n, K; y) |H| = |C(y)| |H ∩ y^{Aut K}|`:
the character records the numbers of elements of `H` in the conjugacy classes of `Aut(K)`. -/
theorem character_mul_natCard [Finite (K ⟶ K)] (h : (X.classesOver n K).Subsingleton)
    (a : X.FramedPair n K) (y : Aut K) :
    X.character n K y * Nat.card (X.framedImage a.obj a.frame) =
      Nat.card (Subgroup.centralizer {y}) *
        Nat.card ↥((X.framedImage a.obj a.frame : Set (Aut K)) ∩ conjugatesOf y) := by
  rw [X.character_eq_natCard_fixedBy h a, natCard_fixedBy_quotient_mul_natCard]

/-- With one class over `K`, of framed image `H`, `χ_X(n, K; 1) |H| = |Aut(K)|`. -/
theorem character_one_mul_natCard (h : (X.classesOver n K).Subsingleton)
    (a : X.FramedPair n K) :
    X.character n K 1 * Nat.card (X.framedImage a.obj a.frame) = Nat.card (Aut K) := by
  rw [X.character_eq_natCard_fixedBy h a, natCard_fixedBy_one_quotient_mul_natCard]

/-- With one class over `K`, of framed image `H`,
`|H ∩ y^{Aut K}| χ_X(n, K; 1) = χ_X(n, K; y) |y^{Aut K}|`: the character determines the numbers of
elements of `H` in the conjugacy classes of `Aut(K)`. -/
theorem natCard_inter_conjugatesOf_mul_character_one [Finite (K ⟶ K)]
    (h : (X.classesOver n K).Subsingleton) (a : X.FramedPair n K) (y : Aut K) :
    Nat.card ↥((X.framedImage a.obj a.frame : Set (Aut K)) ∩ conjugatesOf y) *
        X.character n K 1 = X.character n K y * Nat.card (conjugatesOf y) := by
  rw [X.character_eq_natCard_fixedBy h a, X.character_eq_natCard_fixedBy h a,
    natCard_inter_conjugatesOf_mul]

/-- **Same character exactly when Gassmann equivalent**, at one degree `n` and one `K`: for two
groupoids over `B` with one class each of degree `n` over `K`, the characters at `n` and `K`
agree exactly when the framed images are Gassmann equivalent in `Aut(K)`. -/
theorem character_eq_iff_isGassmannEquivalent [Finite (K ⟶ K)] {W' : Type w'} {Y' : Type u''}
    [Groupoid.{v''} Y'] (X' : GroupoidOver B W' Y') (h : (X.classesOver n K).Subsingleton)
    (h' : (X'.classesOver n K).Subsingleton) (a : X.FramedPair n K) (a' : X'.FramedPair n K) :
    (∀ y : Aut K, X.character n K y = X'.character n K y) ↔
      IsGassmannEquivalent (X.framedImage a.obj a.frame) (X'.framedImage a'.obj a'.frame) := by
  rw [isGassmannEquivalent_iff_natCard_fixedBy]
  simp only [X.character_eq_natCard_fixedBy h a, X'.character_eq_natCard_fixedBy h' a']

/-- When every object is isomorphic to the object of a framed pair `a` of degree `n` by `K`, the
classes over any `L`, of any degree, are at most one. -/
theorem classesOver_subsingleton (a : X.FramedPair n K) (hY : ∀ y : Y, Nonempty (y ⟶ a.obj))
    (m : ℕ) (L : B) : (X.classesOver m L).Subsingleton := fun κ _ κ' _ =>
  (isoClass_out κ).symm.trans ((isoClass_eq_iff.2 (hY _)).trans
    ((isoClass_eq_iff.2 (hY _)).symm.trans (isoClass_out κ')))

/-- When every object is isomorphic to the object of a framed pair `a` of degree `n` by `K`, there
are framed pairs of degree `m` by `L` exactly when `m = n` and `L` is isomorphic to `K`. -/
theorem nonempty_framedPair_iff (a : X.FramedPair n K) (hY : ∀ y : Y, Nonempty (y ⟶ a.obj))
    {m : ℕ} {L : B} : Nonempty (X.FramedPair m L) ↔ m = n ∧ Nonempty (L ⟶ K) := by
  constructor
  · rintro ⟨z, hz, ψ⟩
    obtain ⟨h⟩ := hY z
    exact ⟨hz.symm.trans ((X.degree_eq_of_hom h).symm.trans a.degree_obj),
      ⟨ψ ≫ X.proj.map h ≫ inv a.frame⟩⟩
  · rintro ⟨rfl, ⟨l⟩⟩
    exact ⟨⟨a.obj, a.degree_obj, l ≫ a.frame⟩⟩

/-- **Same character exactly when Gassmann equivalent** (the paragraph after Definition "Framed
fibres and characters"): two groupoids over `B` with one class each, of one degree `n` and over
`K`, have the same character exactly when the framed images of their groups are Gassmann
equivalent in `Aut(K)`. -/
theorem character_eq_iff_isGassmannEquivalent_of_oneClass [∀ K K' : B, Finite (K ⟶ K')]
    {W' : Type w'} {Y' : Type u''} [Groupoid.{v''} Y'] (X' : GroupoidOver B W' Y')
    (a : X.FramedPair n K) (a' : X'.FramedPair n K) (hY : ∀ y : Y, Nonempty (y ⟶ a.obj))
    (hY' : ∀ y : Y', Nonempty (y ⟶ a'.obj)) :
    (∀ (m : ℕ) (L : B) (y : Aut L), X.character m L y = X'.character m L y) ↔
      IsGassmannEquivalent (X.framedImage a.obj a.frame) (X'.framedImage a'.obj a'.frame) := by
  have hK := X.character_eq_iff_isGassmannEquivalent X' (X.classesOver_subsingleton a hY n K)
    (X'.classesOver_subsingleton a' hY' n K) a a'
  refine ⟨fun hc => hK.1 (hc n K), fun hG m L y => ?_⟩
  by_cases hmL : m = n ∧ Nonempty (L ⟶ K)
  · obtain ⟨rfl, ⟨l⟩⟩ := hmL
    obtain ⟨y₀, rfl⟩ := (Aut.autMulEquivOfIso (asIso l).symm).surjective y
    rw [X.character_autMulEquivOfIso, X'.character_autMulEquivOfIso]
    exact hK.2 hG y₀
  · have : IsEmpty (X.FramedPair m L) :=
      not_nonempty_iff.1 fun hne => hmL ((X.nonempty_framedPair_iff a hY).1 hne)
    have : IsEmpty (X'.FramedPair m L) :=
      not_nonempty_iff.1 fun hne => hmL ((X'.nonempty_framedPair_iff a' hY').1 hne)
    rw [X.character_eq_zero_of_isEmpty, X'.character_eq_zero_of_isEmpty]

end GroupoidOver

end Contraction
