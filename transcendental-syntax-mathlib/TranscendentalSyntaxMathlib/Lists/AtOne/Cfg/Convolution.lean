import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Karoubi
import TranscendentalSyntaxMathlib.Algebra.Convolution

/-!
# Convolution in Kar(Cfg)

Paper III (Logic) at main c21fa109, Section 8.2, for the proof of Theorem 8.7(1) (LOG-132) by
convolution, a route that the paper does not take (`Cfg/CofreeOneLiteral.lean`): in Kar(Cfg),
on series at 1 in one set of symbols `Sym`, for `Sym` infinite, the convolution monoid
`Conv M N` of a comonoid `M` and a monoid `N` (Mathlib's `CategoryTheory.Conv`) is a semiring
and an algebra over `ℝ≥0∞`, with the sums and multiples of morphisms of Kar(Cfg); and its
exponential `Σ_n x^n / n!` sends sums of commuting elements to products.

* **Sums and whiskers** (`KarCfg.whiskerLeft_sum`, `KarCfg.sum_whiskerRight`,
  `KarCfg.whiskerLeft_smul`, `KarCfg.smul_whiskerRight`, `KarCfg.zero_eq_sum`,
  `KarCfg.tensorHom_zero`, `KarCfg.zero_tensorHom`).
* **The semiring** (`KarCfg.convSum`, `KarCfg.convVal`): the sum of a family of convolution
  elements is the sum of their morphisms; reading along a placement, which is injective
  (`KarCfg.convVal_injective`), carries the additive structure of the series at 1 to `Conv M N`,
  and the convolution product distributes over sums (`KarCfg.mul_convSum`, `KarCfg.convSum_mul`).
  `Conv M N` is a `Semiring`, with Mathlib's convolution monoid, and an `Algebra ℝ≥0∞`.
* **The exponential** (`KarCfg.convExp`): `convExp x := Σ_n x^n / n!`, with `convExp 0 = 1`
  (`KarCfg.convExp_zero`) and `convExp (x + y) = convExp x * convExp y` for commuting `x` and
  `y` (`KarCfg.convExp_add`); a morphism of monoids that keeps sums and multiples keeps the
  exponential (`KarCfg.map_convExp`).
* **Composing** first with a morphism of comonoids, or last with a morphism of monoids, keeps the
  exponential (`KarCfg.precomp_convExp`, `KarCfg.postcomp_convExp`); composing first or last with
  any morphism is an additive map (`KarCfg.precompAddHom`, `KarCfg.postcompAddHom`), and composing
  last also keeps the sums of families and the multiples (`KarCfg.postcompAddHom_convSum`,
  `KarCfg.postcompAddHom_smul`). Tensoring on either side with any morphism is an additive map
  too (`KarCfg.tensorHomRight`, `KarCfg.tensorHomLeft`), at main 63647c06, for Lemma 8.34
  (LOG-470) (`Cfg/OneLiteralCopies.lean`), and composing first keeps the multiples
  (`KarCfg.precompAddHom_smul`), for the same lemma (`Cfg/MergingCopies.lean`).

Package declarations used: `Convolution.postcomp`, `Convolution.precomp` (from
`Algebra/Convolution.lean`); `CalculusCfg.sum` (from `Lists/AtOne/Cfg/Category.lean`);
`InterfaceCfg.toSym`, `InterfaceCfg.toSym_injective`, `InterfaceCfg.toSym_smul`,
`InterfaceCfg.toSym_sum`, `InterfaceCfg.toSym_zero` (from `Lists/AtOne/Cfg/Interfaces.lean`);
`KarCfg`, `KarCfg.comp_smul`, `KarCfg.comp_sum`, `KarCfg.comp_zero`, `KarCfg.smul`,
`KarCfg.smul_comp`, `KarCfg.smul_tensorHom`, `KarCfg.sum`, `KarCfg.sum_comp`, `KarCfg.sum_f`,
`KarCfg.sum_tensorHom`, `KarCfg.tensorHom_smul`, `KarCfg.tensorHom_sum`, `KarCfg.zero`,
`KarCfg.zero_comp` (from `Lists/AtOne/Cfg/Karoubi.lean`); `CfgSeries`,
`CfgSeries.factorial_inv_mul_choose`, `CfgSeries.tsum_antidiagonal`, `CfgSeries.tsum_prod`,
`CfgSeries.tsum_smul` (from `Lists/AtOne/Cfg/Product.lean`); `Interface.exists_embedding_avoid`, the
field `Interface.symbols` (from `Lists/AtOne/Prog/Interfaces.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne.KarCfg

open CategoryTheory MonoidalCategory MonObj ComonObj Idempotents Contraction.Convolution
open scoped ENNReal

universe u

variable {Sym : Type u} [Infinite Sym]

section Whiskers

variable {P Q P' : KarCfg Sym}

/-- Whiskering on the left keeps sums. -/
theorem whiskerLeft_sum {ι : Type*} (f : ι → (P ⟶ Q)) :
    P' ◁ sum f = sum fun i => P' ◁ f i := by
  rw [← id_tensorHom, tensorHom_sum]
  simp only [id_tensorHom]

/-- Whiskering on the right keeps sums. -/
theorem sum_whiskerRight {ι : Type*} (f : ι → (P ⟶ Q)) :
    sum f ▷ P' = sum fun i => f i ▷ P' := by
  rw [← tensorHom_id, sum_tensorHom]
  simp only [tensorHom_id]

/-- Whiskering on the left keeps multiples. -/
theorem whiskerLeft_smul (c : ℝ≥0∞) (f : P ⟶ Q) : P' ◁ smul c f = smul c (P' ◁ f) := by
  rw [← id_tensorHom, tensorHom_smul, id_tensorHom]

/-- Whiskering on the right keeps multiples. -/
theorem smul_whiskerRight (c : ℝ≥0∞) (f : P ⟶ Q) : smul c f ▷ P' = smul c (f ▷ P') := by
  rw [← tensorHom_id, smul_tensorHom, tensorHom_id]

omit [Infinite Sym] in
/-- The zero morphism is the sum of the empty family. -/
theorem zero_eq_sum (P Q : KarCfg Sym) : zero P Q = sum (PEmpty.elim : PEmpty.{1} → (P ⟶ Q)) :=
  Karoubi.hom_ext _ _ (InducedCategory.hom_ext (congrArg CalculusCfg.sum (funext fun i => i.elim)))

/-- A tensor with the zero morphism on the right is zero. -/
theorem tensorHom_zero {P Q P' Q' : KarCfg Sym} (f : P ⟶ Q) : f ⊗ₘ zero P' Q' = zero _ _ := by
  rw [zero_eq_sum, tensorHom_sum, zero_eq_sum]
  exact congrArg sum (funext fun i => i.elim)

/-- A tensor with the zero morphism on the left is zero. -/
theorem zero_tensorHom {P Q P' Q' : KarCfg Sym} (f : P' ⟶ Q') : zero P Q ⊗ₘ f = zero _ _ := by
  rw [zero_eq_sum, sum_tensorHom, zero_eq_sum]
  exact congrArg sum (funext fun i => i.elim)

end Whiskers

variable {M N : KarCfg Sym}

/-- The sum of a family of convolution elements: the sum of their morphisms. -/
noncomputable def convSum {ι : Type*} (f : ι → Conv M N) : Conv M N :=
  ⟨sum fun i => (f i).hom⟩

/-- The zero convolution element: the zero morphism. -/
noncomputable instance : Zero (Conv M N) :=
  ⟨⟨zero M N⟩⟩

/-- The sum of two convolution elements: the sum of the family of the two. -/
noncomputable instance : Add (Conv M N) :=
  ⟨fun f g => convSum fun b : Bool => bif b then f else g⟩

/-- Multiples of a convolution element, by `ℝ≥0∞`. -/
noncomputable instance : SMul ℝ≥0∞ (Conv M N) :=
  ⟨fun c f => ⟨smul c f.hom⟩⟩

/-- Multiples of a convolution element, by `ℕ`, through `ℝ≥0∞`. -/
noncomputable instance : SMul ℕ (Conv M N) :=
  ⟨fun n f => (n : ℝ≥0∞) • f⟩

omit [Infinite Sym] in
/-- The morphism of the zero convolution element. -/
theorem zero_hom : (0 : Conv M N).hom = zero M N :=
  rfl

omit [Infinite Sym] in
/-- The morphism of a sum of two convolution elements. -/
theorem add_hom (f g : Conv M N) :
    (f + g).hom = sum fun b : Bool => (bif b then f else g).hom :=
  rfl

omit [Infinite Sym] in
/-- The morphism of a multiple. -/
theorem smul_hom (c : ℝ≥0∞) (f : Conv M N) : (c • f).hom = smul c f.hom :=
  rfl

/-- A placement of the symbols of two objects of Kar(Cfg), for `Sym` infinite. -/
noncomputable def convPlacement (M N : KarCfg Sym) : M.X.symbols ⊕ N.X.symbols ↪ Sym :=
  (Interface.exists_embedding_avoid (M.X.symbols ⊕ N.X.symbols) (∅ : Finset Sym)).choose

/-- The reading of a convolution element along `convPlacement`. -/
noncomputable def convVal (f : Conv M N) : CfgSeries Sym :=
  InterfaceCfg.toSym (convPlacement M N) f.hom.f

/-- The reading of convolution elements is injective. -/
theorem convVal_injective : Function.Injective (convVal : Conv M N → CfgSeries Sym) :=
  fun _ _ h => Conv.ext (Karoubi.hom_ext _ _ (InterfaceCfg.toSym_injective _ h))

/-- The reading of a sum is the sum of the readings. -/
theorem convVal_convSum {ι : Type*} (f : ι → Conv M N) :
    convVal (convSum f) = ∑' i, convVal (f i) := by
  rw [convVal, convSum, sum_f, InterfaceCfg.toSym_sum]
  rfl

/-- The reading of zero is zero. -/
theorem convVal_zero : convVal (0 : Conv M N) = 0 :=
  InterfaceCfg.toSym_zero _

/-- The reading of a sum of two is the sum of the readings. -/
theorem convVal_add (f g : Conv M N) : convVal (f + g) = convVal f + convVal g := by
  show convVal (convSum _) = _
  rw [convVal_convSum, tsum_bool, add_comm]
  rfl

/-- The reading of a multiple is the multiple of the reading. -/
theorem convVal_smul (c : ℝ≥0∞) (f : Conv M N) : convVal (c • f) = c • convVal f :=
  InterfaceCfg.toSym_smul _ c f.hom.f

/-- The reading of a multiple by `ℕ`. -/
theorem convVal_nsmul (f : Conv M N) (n : ℕ) : convVal (n • f) = n • convVal f := by
  show convVal ((n : ℝ≥0∞) • f) = _
  rw [convVal_smul, Nat.cast_smul_eq_nsmul]

/-- **Convolution elements form a commutative additive monoid**, through their readings. -/
noncomputable instance : AddCommMonoid (Conv M N) :=
  Function.Injective.addCommMonoid convVal convVal_injective convVal_zero convVal_add
    convVal_nsmul

/-- The reading as an additive map. -/
noncomputable def convValHom : Conv M N →+ CfgSeries Sym where
  toFun := convVal
  map_zero' := convVal_zero
  map_add' := convVal_add

/-- **Convolution elements form a module over `ℝ≥0∞`**, through their readings. -/
noncomputable instance : Module ℝ≥0∞ (Conv M N) :=
  Function.Injective.module ℝ≥0∞ convValHom convVal_injective convVal_smul

/-- The reading of a finite sum is the sum of the readings. -/
theorem convVal_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Conv M N) :
    convVal (∑ i ∈ s, f i) = ∑ i ∈ s, convVal (f i) :=
  map_sum convValHom f s

/-- A sum over pairs is a sum of sums. -/
theorem convSum_prod {ι κ : Type*} (f : ι × κ → Conv M N) :
    convSum f = convSum fun i => convSum fun j => f (i, j) := by
  apply convVal_injective
  simp only [convVal_convSum]
  exact CfgSeries.tsum_prod _

/-- A sum over the antidiagonals is the sum over all pairs. -/
theorem convSum_antidiagonal (f : ℕ × ℕ → Conv M N) :
    convSum (fun n => ∑ p ∈ Finset.antidiagonal n, f p) = convSum f := by
  apply convVal_injective
  simp only [convVal_convSum, convVal_finsetSum]
  exact CfgSeries.tsum_antidiagonal _

/-- A sum with one nonzero term is that term. -/
theorem convSum_eq_single {ι : Type*} (f : ι → Conv M N) (i : ι) (h : ∀ j, j ≠ i → f j = 0) :
    convSum f = f i := by
  apply convVal_injective
  rw [convVal_convSum, tsum_eq_single i fun j hj => by rw [h j hj, convVal_zero]]

/-- A sum over an empty type is zero. -/
theorem convSum_of_isEmpty {ι : Type*} [IsEmpty ι] (f : ι → Conv M N) : convSum f = 0 := by
  apply convVal_injective
  rw [convVal_convSum, tsum_empty, convVal_zero]

/-- A multiple of a sum is the sum of the multiples. -/
theorem smul_convSum {ι : Type*} (c : ℝ≥0∞) (f : ι → Conv M N) :
    c • convSum f = convSum fun i => c • f i := by
  apply convVal_injective
  rw [convVal_smul, convVal_convSum, convVal_convSum, ← CfgSeries.tsum_smul]
  exact tsum_congr fun i => (convVal_smul c (f i)).symm

/-- Zero is the sum of the empty family. -/
theorem zero_eq_convSum : (0 : Conv M N) = convSum (PEmpty.elim : PEmpty.{1} → Conv M N) :=
  (convSum_of_isEmpty _).symm

/-- **Composing first** with any morphism, as an additive map. -/
noncomputable def precompAddHom {M' : KarCfg Sym} (u : M' ⟶ M) : Conv M N →+ Conv M' N where
  toFun f := ⟨u ≫ f.hom⟩
  map_zero' := Conv.ext (comp_zero u)
  map_add' f g := Conv.ext (by
    rw [add_hom, add_hom, comp_sum]
    exact congrArg sum (funext fun b => by cases b <;> rfl))

/-- The morphism of `precompAddHom u f`. -/
theorem precompAddHom_hom {M' : KarCfg Sym} (u : M' ⟶ M) (f : Conv M N) :
    (precompAddHom u f).hom = u ≫ f.hom :=
  rfl

/-- Composing first keeps multiples. -/
theorem precompAddHom_smul {M' : KarCfg Sym} (u : M' ⟶ M) (c : ℝ≥0∞) (f : Conv M N) :
    precompAddHom u (c • f) = c • precompAddHom u f :=
  Conv.ext (comp_smul _ _ _)

/-- **Composing last** with any morphism, as an additive map. -/
noncomputable def postcompAddHom {N' : KarCfg Sym} (v : N ⟶ N') : Conv M N →+ Conv M N' where
  toFun f := ⟨f.hom ≫ v⟩
  map_zero' := Conv.ext (zero_comp v)
  map_add' f g := Conv.ext (by
    rw [add_hom, add_hom, sum_comp]
    exact congrArg sum (funext fun b => by cases b <;> rfl))

/-- The morphism of `postcompAddHom v f`. -/
theorem postcompAddHom_hom {N' : KarCfg Sym} (v : N ⟶ N') (f : Conv M N) :
    (postcompAddHom v f).hom = f.hom ≫ v :=
  rfl

/-- Composing last keeps sums of families. -/
theorem postcompAddHom_convSum {N' : KarCfg Sym} (v : N ⟶ N') {ι : Type*}
    (f : ι → Conv M N) : postcompAddHom v (convSum f) = convSum fun i => postcompAddHom v (f i) :=
  Conv.ext (sum_comp _ _)

/-- Composing last keeps multiples. -/
theorem postcompAddHom_smul {N' : KarCfg Sym} (v : N ⟶ N') (c : ℝ≥0∞) (f : Conv M N) :
    postcompAddHom v (c • f) = c • postcompAddHom v f :=
  Conv.ext (smul_comp _ _ _)

/-- **Tensoring on the right** with any morphism, as an additive map. -/
noncomputable def tensorHomRight {M' N' : KarCfg Sym} (g : M' ⟶ N') :
    Conv M N →+ Conv (M ⊗ M') (N ⊗ N') where
  toFun f := ⟨f.hom ⊗ₘ g⟩
  map_zero' := Conv.ext (zero_tensorHom g)
  map_add' f f' := Conv.ext (by
    rw [add_hom, add_hom, sum_tensorHom]
    exact congrArg sum (funext fun b => by cases b <;> rfl))

/-- **Tensoring on the left** with any morphism, as an additive map. -/
noncomputable def tensorHomLeft {M' N' : KarCfg Sym} (f : M' ⟶ N') :
    Conv M N →+ Conv (M' ⊗ M) (N' ⊗ N) where
  toFun g := ⟨f ⊗ₘ g.hom⟩
  map_zero' := Conv.ext (tensorHom_zero f)
  map_add' g g' := Conv.ext (by
    rw [add_hom, add_hom, tensorHom_sum]
    exact congrArg sum (funext fun b => by cases b <;> rfl))

variable [ComonObj M] [MonObj N]

/-- **Convolution distributes over sums**, on the left. -/
theorem mul_convSum {ι : Type*} (f : Conv M N) (g : ι → Conv M N) :
    f * convSum g = convSum fun i => f * g i := by
  ext
  simp only [Conv.mul_hom, convSum, whiskerLeft_sum, sum_comp, comp_sum]

/-- **Convolution distributes over sums**, on the right. -/
theorem convSum_mul {ι : Type*} (f : ι → Conv M N) (g : Conv M N) :
    convSum f * g = convSum fun i => f i * g := by
  ext
  simp only [Conv.mul_hom, convSum, sum_whiskerRight, sum_comp, comp_sum]

/-- Multiples come out of a convolution product, on the left. -/
protected theorem smul_mul (c : ℝ≥0∞) (f g : Conv M N) : c • f * g = c • (f * g) := by
  ext
  simp only [Conv.mul_hom, smul_hom, smul_whiskerRight, smul_comp, comp_smul]

/-- Multiples come out of a convolution product, on the right. -/
protected theorem mul_smul (c : ℝ≥0∞) (f g : Conv M N) : f * c • g = c • (f * g) := by
  ext
  simp only [Conv.mul_hom, smul_hom, whiskerLeft_smul, smul_comp, comp_smul]

/-- **The convolution semiring**: Mathlib's convolution monoid with the sums of Kar(Cfg). -/
noncomputable instance : Semiring (Conv M N) where
  __ := (inferInstance : Monoid (Conv M N))
  __ := (inferInstance : AddCommMonoid (Conv M N))
  left_distrib f g h := by
    show f * convSum _ = convSum _
    rw [mul_convSum]
    exact congrArg convSum (funext fun b => by cases b <;> rfl)
  right_distrib f g h := by
    show convSum _ * h = convSum _
    rw [convSum_mul]
    exact congrArg convSum (funext fun b => by cases b <;> rfl)
  zero_mul f := by
    rw [zero_eq_convSum, convSum_mul]
    exact (convSum_of_isEmpty _).trans (convSum_of_isEmpty _).symm
  mul_zero f := by
    rw [zero_eq_convSum, mul_convSum]
    exact (convSum_of_isEmpty _).trans (convSum_of_isEmpty _).symm
  natCast := Nat.unaryCast
  natCast_zero := rfl
  natCast_succ _ := rfl

/-- **The convolution algebra over `ℝ≥0∞`.** -/
noncomputable instance : Algebra ℝ≥0∞ (Conv M N) :=
  Algebra.ofModule KarCfg.smul_mul KarCfg.mul_smul

/-- **The exponential of convolution**: `convExp x := Σ_n x^n / n!`. -/
noncomputable def convExp (x : Conv M N) : Conv M N :=
  convSum fun n : ℕ => (n.factorial : ℝ≥0∞)⁻¹ • x ^ n

/-- The exponential of zero is the unit. -/
theorem convExp_zero : convExp (0 : Conv M N) = 1 := by
  rw [convExp, convSum_eq_single _ 0 fun n hn => by rw [zero_pow hn, smul_zero]]
  simp

/-- **The exponential of a sum of commuting elements is the product of the exponentials.** -/
theorem convExp_add {x y : Conv M N} (h : Commute x y) :
    convExp (x + y) = convExp x * convExp y := by
  have hn : ∀ n, (n.factorial : ℝ≥0∞)⁻¹ • (x + y) ^ n = ∑ p ∈ Finset.antidiagonal n,
      ((p.1.factorial : ℝ≥0∞)⁻¹ • x ^ p.1) * ((p.2.factorial : ℝ≥0∞)⁻¹ • y ^ p.2) := by
    intro n
    rw [h.add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp only
    have hmn : m + (n - m) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
    rw [smul_mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
    congr 1
    conv_lhs => rw [← hmn]
    exact CfgSeries.factorial_inv_mul_choose
  rw [convExp, convExp, convExp]
  simp_rw [hn]
  rw [convSum_antidiagonal, convSum_prod, convSum_mul]
  refine congrArg convSum (funext fun i => ?_)
  rw [mul_convSum]

/-- **A morphism of monoids that keeps sums and multiples keeps the exponential.** -/
theorem map_convExp {M' N' : KarCfg Sym} [ComonObj M'] [MonObj N'] (Ψ : Conv M N →* Conv M' N')
    (hsum : ∀ f : ℕ → Conv M N, Ψ (convSum f) = convSum fun n => Ψ (f n))
    (hsmul : ∀ (c : ℝ≥0∞) (x : Conv M N), Ψ (c • x) = c • Ψ x) (x : Conv M N) :
    Ψ (convExp x) = convExp (Ψ x) := by
  rw [convExp, hsum]
  exact congrArg convSum (funext fun n => by rw [hsmul, map_pow])

/-- **Composing last with a morphism of monoids keeps the exponential.** -/
theorem postcomp_convExp {N' : KarCfg Sym} [MonObj N'] (v : N ⟶ N')
    [IsMonHom v] (x : Conv M N) : postcomp v (convExp x) = convExp (postcomp v x) :=
  map_convExp (postcomp v) (fun _ => Conv.ext (sum_comp _ _))
    (fun _ _ => Conv.ext (smul_comp _ _ _)) x

/-- **Composing first with a morphism of comonoids keeps the exponential.** -/
theorem precomp_convExp {M' : KarCfg Sym} [ComonObj M'] (u : M' ⟶ M)
    [IsComonHom u] (x : Conv M N) : precomp u (convExp x) = convExp (precomp u x) :=
  map_convExp (precomp u) (fun _ => Conv.ext (comp_sum _ _))
    (fun _ _ => Conv.ext (comp_smul _ _ _)) x

end Contraction.AtOne.KarCfg
