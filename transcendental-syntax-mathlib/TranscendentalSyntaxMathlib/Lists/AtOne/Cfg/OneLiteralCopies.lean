import TranscendentalSyntaxMathlib.Algebra.TensorPowSymmetries
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.CofreeOneLiteral

/-!
# Merging and splitting copies of `(R, χ_1)`

Paper III (Logic) at main 63647c06, Lemma 8.34 (LOG-470), for every interface `R`, on series at
1 in one set of symbols `Sym`, for `Sym` infinite: the composites behind `Q_n ∘ J_j` of the
lemma for `B = (R, χ_1)`, in the bimonoid `(R, id_R)` of Kar(Cfg), derived from the facts on
`χ_1` of `Cfg/CofreeOneLiteral.lean` by a Leibniz rule. The paper's proof counts instead the
distributions of the literals of a configuration over the copies. With `χ := χ_1` on `(R, id_R)`
(`KarCfg.chiOneEnd`), merging `n` copies is `D_n := μ^{(n)} ∘ χ^{⊗n}` (`KarCfg.mergeCopies`),
and splitting into `n` copies is `C_n := χ^{⊗n} ∘ δ^{(n)}` (`KarCfg.splitCopies`).

* **Splitting off one literal** (`KarCfg.splitOff`): `∂ := (id ⊗ χ) ∘ Δ`, with
  `C_{n + 1} = (C_n ⊗ id) ∘ ∂` (`KarCfg.splitCopies_succ`). It kills the unit
  (`KarCfg.one_comp_splitOff`), sends `χ` to `χ` followed by the unit on the left
  (`KarCfg.chiOneEnd_comp_splitOff`), and satisfies the Leibniz rule for `μ`, as a sum of two
  convolution elements (`KarCfg.mul_comp_splitOff`).
* **Splitting a merge** (`KarCfg.mergeCopies_succ_comp_splitOff`): `∂ ∘ D_{n + 1}` is the sum
  over the factors `i` of `(D_n ⊗ χ) ∘ m_i`, where `m_i` moves factor `i` to the end
  (`Comonoids.moveToLast`).
* **Orthogonality** (`KarCfg.mergeCopies_comp_splitCopies_of_ne`): `C_n ∘ D_j = 0` for `j ≠ n`.
* **The symmetriser** (`KarCfg.mergeCopies_comp_splitCopies`): `C_n ∘ D_n` is the sum of the
  `χ^{⊗n} ∘ σ` over the symmetries `σ` of `Algebra/TensorPowSymmetries.lean`, one for each
  permutation of `Fin n`; that is, `n!` times `χ^{⊗n} ∘ P_n`
  (`KarCfg.mergeCopies_comp_splitCopies_eq_smul`), with the average `P_n` of the symmetries
  (`KarCfg.symmetryAverage`), defined for every object of Kar(Cfg).

Lemma 8.34 on the retracts of the `(R, χ_1)`, among them the objects over at most one symbol, with
its `J^B_n` and `Q^B_n`, follows from these composites in `Cfg/MergingCopies.lean`. Not proved here:
that the symmetries of `Algebra/TensorPowSymmetries.lean` are the paper's, each once, so that `P_n`
is the paper's `P_n`.

Package declarations used: `Comonoids.comulPow`, `Comonoids.tensorPow`, `Comonoids.tensorPowMap`
(from `Algebra/CofreeComonoids.lean`); `Convolution.comul_counit_one_tensorHom`,
`Convolution.comul_tensorHom_comul_mul`, `Convolution.comul_tensorHom_counit_one`,
`Convolution.mulPow`, `Convolution.tensorHom_unitRight_mul`, `Convolution.unitLeft`,
`Convolution.unitRight`, `Convolution.unitRight_tensorHom_unitLeft_mul` (from
`Algebra/Convolution.lean`); `Comonoids.decomposeLast`, `Comonoids.moveToLast`,
`Comonoids.moveToLast_castSucc`, `Comonoids.moveToLast_last`, `Comonoids.symmetry`,
`Comonoids.symmetry_decomposeLast_symm` (from `Algebra/TensorPowSymmetries.lean`);
`KarCfg.chiOneEnd`, `KarCfg.chiOneEnd_comp_comul`, `KarCfg.chiOneEnd_comp_counit`,
`KarCfg.mul_comp_chiOneEnd`, `KarCfg.ofInterface`, `KarCfg.one_comp_chiOneEnd` (from
`Lists/AtOne/Cfg/CofreeOneLiteral.lean`); `KarCfg.postcompAddHom`, `KarCfg.postcompAddHom_hom`,
`KarCfg.postcompAddHom_smul`, `KarCfg.precompAddHom`, `KarCfg.tensorHomLeft`,
`KarCfg.tensorHomRight`, `KarCfg.tensorHom_zero`, `KarCfg.zero_hom`, `KarCfg.zero_tensorHom` (from
`Lists/AtOne/Cfg/Convolution.lean`); `InterfaceCfg` (from `Lists/AtOne/Cfg/Interfaces.lean`);
`KarCfg`, `KarCfg.comp_zero`, `KarCfg.zero`, `KarCfg.zero_comp` (from
`Lists/AtOne/Cfg/Karoubi.lean`); `InterfaceCfg.chiOne_comp_chiOne` (from
`Lists/AtOne/Cfg/OneLiteral.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne.KarCfg

open CategoryTheory MonoidalCategory Contraction.Comonoids Contraction.Convolution
open scoped MonObj ComonObj ENNReal Contraction.AtOne.InterfaceCfg.Bimonoid

universe u

variable {Sym : Type u} [Infinite Sym]

section Symmetries

/-- **The average of the symmetries** of `P^{⊗n}`, for the paper's `P_n`: `(1/n!) Σ_τ σ_τ`, over
`τ : Perm (Fin n)`, with the symmetries `σ_τ` of `Algebra/TensorPowSymmetries.lean`. -/
noncomputable def symmetryAverage (P : KarCfg Sym) (n : ℕ) : tensorPow P n ⟶ tensorPow P n :=
  ((n.factorial : ℝ≥0∞)⁻¹ •
    ∑ τ : Equiv.Perm (Fin n), (⟨symmetry P n τ⟩ : Conv (tensorPow P n) (tensorPow P n))).hom

end Symmetries

section Copies

variable (R : InterfaceCfg Sym)

/-- **Merging `n` copies**: `D_n := μ^{(n)} ∘ χ^{⊗n} : (R, id_R)^{⊗n} → (R, id_R)`. -/
noncomputable def mergeCopies (n : ℕ) : tensorPow (ofInterface R) n ⟶ ofInterface R :=
  tensorPowMap (chiOneEnd R) n ≫ mulPow (ofInterface R) n

/-- **Splitting into `n` copies**: `C_n := χ^{⊗n} ∘ δ^{(n)} : (R, id_R) → (R, id_R)^{⊗n}`. -/
noncomputable def splitCopies (n : ℕ) : ofInterface R ⟶ tensorPow (ofInterface R) n :=
  comulPow (ofInterface R) n ≫ tensorPowMap (chiOneEnd R) n

/-- **Splitting off one literal**: `∂ := (id ⊗ χ) ∘ Δ`. -/
noncomputable def splitOff : ofInterface R ⟶ ofInterface R ⊗ ofInterface R :=
  Δ[ofInterface R] ≫ ofInterface R ◁ chiOneEnd R

/-- `χ_1` is idempotent on `(R, id_R)`. -/
theorem chiOneEnd_comp_chiOneEnd : chiOneEnd R ≫ chiOneEnd R = chiOneEnd R := by
  rw [chiOneEnd, ← Functor.map_comp, InterfaceCfg.chiOne_comp_chiOne]

/-- Merging no copies is the unit. -/
theorem mergeCopies_zero : mergeCopies R 0 = η[ofInterface R] :=
  Category.id_comp _

/-- Merging `n + 1` copies merges the first `n` and multiplies by `χ` of the last. -/
theorem mergeCopies_succ (n : ℕ) :
    mergeCopies R (n + 1) = (mergeCopies R n ⊗ₘ chiOneEnd R) ≫ μ[ofInterface R] :=
  tensorHom_comp_whiskerRight_assoc _ _ _ _

/-- Splitting into no copies is the counit. -/
theorem splitCopies_zero : splitCopies R 0 = ε[ofInterface R] :=
  Category.comp_id _

/-- Splitting into `n + 1` copies splits off one literal, then splits the rest into `n`. -/
theorem splitCopies_succ (n : ℕ) :
    splitCopies R (n + 1) = splitOff R ≫ splitCopies R n ▷ ofInterface R := by
  change (Δ[ofInterface R] ≫ comulPow (ofInterface R) n ▷ ofInterface R) ≫
      (tensorPowMap (chiOneEnd R) n ⊗ₘ chiOneEnd R) = _
  rw [Category.assoc, whiskerRight_comp_tensorHom, tensorHom_def', splitOff, Category.assoc]
  rfl

/-- Splitting off one literal kills the unit. -/
theorem one_comp_splitOff : η[ofInterface R] ≫ splitOff R = zero _ _ := by
  rw [splitOff, ← Category.assoc, BimonObj.one_comul, MonObj.tensorObj.one_def, Category.assoc,
    tensorHom_comp_whiskerLeft, one_comp_chiOneEnd, tensorHom_zero, comp_zero]

/-- Splitting off one literal kills the merge of no copies. -/
theorem mergeCopies_zero_comp_splitOff : mergeCopies R 0 ≫ splitOff R = zero _ _ :=
  (congrArg (· ≫ splitOff R) (mergeCopies_zero R)).trans (one_comp_splitOff R)

/-- **Splitting one literal off `χ`**: `∂ ∘ χ` is `χ` followed by the unit on the left. -/
theorem chiOneEnd_comp_splitOff :
    chiOneEnd R ≫ splitOff R = chiOneEnd R ≫ unitLeft (ofInterface R) (ofInterface R) := by
  have e : (⟨chiOneEnd R ≫ splitOff R⟩ : Conv (ofInterface R) _) =
      ⟨chiOneEnd R ≫ unitLeft (ofInterface R) (ofInterface R)⟩ := by
    rw [splitOff, ← Category.assoc]
    change postcompAddHom (ofInterface R ◁ chiOneEnd R) ⟨chiOneEnd R ≫ Δ[ofInterface R]⟩ = _
    rw [chiOneEnd_comp_comul, map_add]
    have h₁ : postcompAddHom (ofInterface R ◁ chiOneEnd R)
        ⟨Δ[ofInterface R] ≫ (chiOneEnd R ⊗ₘ (ε[ofInterface R] ≫ η[ofInterface R]))⟩ = 0 := by
      apply Conv.ext
      rw [postcompAddHom_hom, Category.assoc, tensorHom_comp_whiskerLeft, Category.assoc,
        one_comp_chiOneEnd, comp_zero, tensorHom_zero, comp_zero, zero_hom]
    have h₂ : postcompAddHom (ofInterface R ◁ chiOneEnd R)
        ⟨Δ[ofInterface R] ≫ ((ε[ofInterface R] ≫ η[ofInterface R]) ⊗ₘ chiOneEnd R)⟩ =
          ⟨chiOneEnd R ≫ unitLeft (ofInterface R) (ofInterface R)⟩ := by
      apply Conv.ext
      rw [postcompAddHom_hom, Category.assoc, tensorHom_comp_whiskerLeft,
        chiOneEnd_comp_chiOneEnd, comul_counit_one_tensorHom]
    rw [h₁, h₂, zero_add]
  exact congrArg Conv.hom e

/-- **The Leibniz rule**: `∂ ∘ μ` is `∂` on either factor, with the unit on the right of the other,
multiplied in `(R, id_R) ⊗ (R, id_R)`, as a sum of two convolution elements. -/
theorem mul_comp_splitOff :
    (⟨μ[ofInterface R] ≫ splitOff R⟩ :
        Conv (ofInterface R ⊗ ofInterface R) (ofInterface R ⊗ ofInterface R)) =
      ⟨(splitOff R ⊗ₘ unitRight (ofInterface R) (ofInterface R)) ≫
          μ[ofInterface R ⊗ ofInterface R]⟩ +
        ⟨(unitRight (ofInterface R) (ofInterface R) ⊗ₘ splitOff R) ≫
          μ[ofInterface R ⊗ ofInterface R]⟩ := by
  have hR : Δ[ofInterface R] ≫ ofInterface R ◁ (ε[ofInterface R] ≫ η[ofInterface R]) =
      unitRight (ofInterface R) (ofInterface R) := by
    rw [← id_tensorHom, comul_tensorHom_counit_one, Category.id_comp]
  have h := congrArg (fun x => precompAddHom (Δ[ofInterface R] ⊗ₘ Δ[ofInterface R])
    (precompAddHom (tensorμ _ _ _ _) (tensorHomLeft μ[ofInterface R] x))) (mul_comp_chiOneEnd R)
  simp only [map_add] at h
  refine (Conv.ext ?_).trans (h.trans (congrArg₂ (· + ·) (Conv.ext ?_) (Conv.ext ?_)))
  · show μ[ofInterface R] ≫ splitOff R = (Δ[ofInterface R] ⊗ₘ Δ[ofInterface R]) ≫
      tensorμ _ _ _ _ ≫ (μ[ofInterface R] ⊗ₘ (μ[ofInterface R] ≫ chiOneEnd R))
    rw [splitOff, BimonObj.mul_comul_assoc, tensorHom_comp_whiskerLeft]
  · show (Δ[ofInterface R] ⊗ₘ Δ[ofInterface R]) ≫ tensorμ _ _ _ _ ≫
        (μ[ofInterface R] ⊗ₘ ((chiOneEnd R ⊗ₘ (ε[ofInterface R] ≫ η[ofInterface R])) ≫
          μ[ofInterface R])) =
      (splitOff R ⊗ₘ unitRight (ofInterface R) (ofInterface R)) ≫
        μ[ofInterface R ⊗ ofInterface R]
    rw [comul_tensorHom_comul_mul, hR]
    rfl
  · show (Δ[ofInterface R] ⊗ₘ Δ[ofInterface R]) ≫ tensorμ _ _ _ _ ≫
        (μ[ofInterface R] ⊗ₘ (((ε[ofInterface R] ≫ η[ofInterface R]) ⊗ₘ chiOneEnd R) ≫
          μ[ofInterface R])) =
      (unitRight (ofInterface R) (ofInterface R) ⊗ₘ splitOff R) ≫
        μ[ofInterface R ⊗ ofInterface R]
    rw [comul_tensorHom_comul_mul, hR]
    rfl

/-- The Leibniz rule after a tensor `f ⊗ g` of morphisms. -/
theorem tensorHom_mul_comp_splitOff {X Y : KarCfg Sym} (f : X ⟶ ofInterface R)
    (g : Y ⟶ ofInterface R) :
    (⟨(f ⊗ₘ g) ≫ μ[ofInterface R] ≫ splitOff R⟩ :
        Conv (X ⊗ Y) (ofInterface R ⊗ ofInterface R)) =
      ⟨((f ≫ splitOff R) ⊗ₘ (g ≫ unitRight (ofInterface R) (ofInterface R))) ≫
          μ[ofInterface R ⊗ ofInterface R]⟩ +
        ⟨((f ≫ unitRight (ofInterface R) (ofInterface R)) ⊗ₘ (g ≫ splitOff R)) ≫
          μ[ofInterface R ⊗ ofInterface R]⟩ := by
  have h := congrArg (precompAddHom (f ⊗ₘ g)) (mul_comp_splitOff R)
  rw [map_add] at h
  refine h.trans (congrArg₂ (· + ·) (Conv.ext ?_) (Conv.ext ?_))
  · exact tensorHom_comp_tensorHom_assoc f g (splitOff R) (unitRight _ _) _
  · exact tensorHom_comp_tensorHom_assoc f g (unitRight _ _) (splitOff R) _

/-- Splitting one literal off a merge of `n + 1` copies: off the first `n` copies, or off the
last. -/
theorem mergeCopies_succ_comp_splitOff_eq (n : ℕ) :
    (⟨mergeCopies R (n + 1) ≫ splitOff R⟩ :
        Conv (tensorPow (ofInterface R) (n + 1)) (ofInterface R ⊗ ofInterface R)) =
      ⟨((mergeCopies R n ≫ splitOff R) ⊗ₘ
          (chiOneEnd R ≫ unitRight (ofInterface R) (ofInterface R))) ≫
          μ[ofInterface R ⊗ ofInterface R]⟩ + ⟨mergeCopies R n ⊗ₘ chiOneEnd R⟩ := by
  have h := tensorHom_mul_comp_splitOff R (mergeCopies R n) (chiOneEnd R)
  rw [chiOneEnd_comp_splitOff, ← tensorHom_comp_tensorHom_assoc (mergeCopies R n)
    (chiOneEnd R) (unitRight _ _), unitRight_tensorHom_unitLeft_mul, Category.comp_id] at h
  exact (Conv.ext ((congrArg (· ≫ splitOff R) (mergeCopies_succ R n)).trans
    (Category.assoc _ _ _))).trans h

/-- Moving an earlier factor to the end, then `D_{n + 1} ⊗ χ`, through the same move among `n + 1`
factors. -/
theorem moveToLast_castSucc_comp_mergeCopies (n : ℕ) (i : Fin (n + 1)) :
    moveToLast (ofInterface R) (n + 1) i.castSucc ≫ (mergeCopies R (n + 1) ⊗ₘ chiOneEnd R) =
      ((moveToLast (ofInterface R) n i ≫ (mergeCopies R n ⊗ₘ chiOneEnd R)) ⊗ₘ
        (chiOneEnd R ≫ unitRight (ofInterface R) (ofInterface R))) ≫
          μ[ofInterface R ⊗ ofInterface R] := by
  rw [moveToLast_castSucc, ← whiskerRight_comp_tensorHom_assoc, tensorHom_unitRight_mul,
    mergeCopies_succ]
  exact Category.assoc _ _ _

/-- **Splitting a merge**: `∂ ∘ D_{n + 1}` is the sum over the factors `i` of `(D_n ⊗ χ) ∘ m_i`,
where `m_i` moves factor `i` to the end. -/
theorem mergeCopies_succ_comp_splitOff (n : ℕ) :
    (⟨mergeCopies R (n + 1) ≫ splitOff R⟩ :
        Conv (tensorPow (ofInterface R) (n + 1)) (ofInterface R ⊗ ofInterface R)) =
      ∑ i : Fin (n + 1),
        ⟨moveToLast (ofInterface R) n i ≫ (mergeCopies R n ⊗ₘ chiOneEnd R)⟩ := by
  induction n with
  | zero =>
    rw [mergeCopies_succ_comp_splitOff_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have h0 : (⟨((mergeCopies R 0 ≫ splitOff R) ⊗ₘ
        (chiOneEnd R ≫ unitRight (ofInterface R) (ofInterface R))) ≫
          μ[ofInterface R ⊗ ofInterface R]⟩ :
            Conv (tensorPow (ofInterface R) (0 + 1)) (ofInterface R ⊗ ofInterface R)) = 0 := by
      apply Conv.ext
      show ((mergeCopies R 0 ≫ splitOff R) ⊗ₘ
        (chiOneEnd R ≫ unitRight (ofInterface R) (ofInterface R))) ≫
          μ[ofInterface R ⊗ ofInterface R] = zero _ _
      rw [mergeCopies_zero_comp_splitOff, zero_tensorHom, zero_comp]
    rw [h0]
    exact (zero_add _).trans (Conv.ext (Category.id_comp _).symm)
  | succ n ih =>
    rw [mergeCopies_succ_comp_splitOff_eq, Fin.sum_univ_castSucc, moveToLast_last]
    refine congrArg₂ (· + ·) ?_ (Conv.ext (Category.id_comp _).symm)
    change postcompAddHom μ[ofInterface R ⊗ ofInterface R]
        (tensorHomRight (chiOneEnd R ≫ unitRight (ofInterface R) (ofInterface R))
          ⟨mergeCopies R (n + 1) ≫ splitOff R⟩) = _
    rw [ih, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      Conv.ext (moveToLast_castSucc_comp_mergeCopies R n i).symm

/-- A merge of `m + 1` copies followed by the counit is zero. -/
theorem mergeCopies_succ_comp_counit (m : ℕ) :
    mergeCopies R (m + 1) ≫ ε[ofInterface R] = zero _ _ := by
  rw [mergeCopies_succ]
  show ((mergeCopies R m ⊗ₘ chiOneEnd R) ≫ μ[ofInterface R]) ≫ ε[ofInterface R] = zero _ _
  rw [Category.assoc, Bimon.mul_counit, tensorHom_comp_tensorHom_assoc, chiOneEnd_comp_counit,
    tensorHom_zero, zero_comp]

/-- The unit followed by a split into `n + 1` copies is zero. -/
theorem one_comp_splitCopies_succ (n : ℕ) :
    η[ofInterface R] ≫ splitCopies R (n + 1) = zero _ _ := by
  rw [splitCopies_succ]
  show η[ofInterface R] ≫ splitOff R ≫ splitCopies R n ▷ ofInterface R = zero _ _
  rw [← Category.assoc, one_comp_splitOff, zero_comp]

/-- `C_{n + 1} ∘ D_{m + 1}` is the sum over the factors `i` of `((C_n ∘ D_m) ⊗ χ) ∘ m_i`. -/
theorem mergeCopies_succ_comp_splitCopies_succ (m n : ℕ) :
    (⟨mergeCopies R (m + 1) ≫ splitCopies R (n + 1)⟩ :
        Conv (tensorPow (ofInterface R) (m + 1)) (tensorPow (ofInterface R) (n + 1))) =
      ∑ i : Fin (m + 1), ⟨moveToLast (ofInterface R) m i ≫
        ((mergeCopies R m ≫ splitCopies R n) ⊗ₘ chiOneEnd R)⟩ := by
  have h := congrArg (postcompAddHom (splitCopies R n ▷ ofInterface R))
    (mergeCopies_succ_comp_splitOff R m)
  rw [map_sum] at h
  refine (Conv.ext ((congrArg (mergeCopies R (m + 1) ≫ ·) (splitCopies_succ R n)).trans
    (Category.assoc _ _ _).symm)).trans (h.trans (Finset.sum_congr rfl fun i _ => Conv.ext ?_))
  exact (Category.assoc _ _ _).trans (congrArg (moveToLast (ofInterface R) m i ≫ ·)
    (tensorHom_comp_whiskerRight _ _ _))

/-- **Orthogonality**: `C_n ∘ D_j = 0` for `j ≠ n`. -/
theorem mergeCopies_comp_splitCopies_of_ne {j n : ℕ} (h : j ≠ n) :
    mergeCopies R j ≫ splitCopies R n = zero _ _ := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => exact absurd rfl h
    | succ m =>
      exact (congrArg (mergeCopies R (m + 1) ≫ ·) (splitCopies_zero R)).trans
        (mergeCopies_succ_comp_counit R m)
  | succ n ih =>
    cases j with
    | zero =>
      exact (congrArg (· ≫ splitCopies R (n + 1)) (mergeCopies_zero R)).trans
        (one_comp_splitCopies_succ R n)
    | succ m =>
      have hm : m ≠ n := fun e => h (congrArg (· + 1) e)
      refine congrArg Conv.hom ((mergeCopies_succ_comp_splitCopies_succ R m n).trans
        (Finset.sum_eq_zero fun i _ => Conv.ext ?_))
      show moveToLast _ m i ≫ ((mergeCopies R m ≫ splitCopies R n) ⊗ₘ chiOneEnd R) = zero _ _
      rw [ih hm, zero_tensorHom, comp_zero]

/-- **The symmetriser**: `C_n ∘ D_n` is the sum of the `χ^{⊗n} ∘ σ` over the symmetries `σ` of
`Algebra/TensorPowSymmetries.lean`. -/
theorem mergeCopies_comp_splitCopies (n : ℕ) :
    (⟨mergeCopies R n ≫ splitCopies R n⟩ :
        Conv (tensorPow (ofInterface R) n) (tensorPow (ofInterface R) n)) =
      ∑ σ : Equiv.Perm (Fin n),
        ⟨symmetry (ofInterface R) n σ ≫ tensorPowMap (chiOneEnd R) n⟩ := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    exact Conv.ext (((congrArg₂ (· ≫ ·) (mergeCopies_zero R) (splitCopies_zero R)).trans
      (BimonObj.one_counit _)).trans (Category.comp_id _).symm)
  | succ n ih =>
    rw [mergeCopies_succ_comp_splitCopies_succ, ← Equiv.sum_comp (decomposeLast n).symm,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    change precompAddHom (moveToLast (ofInterface R) n i)
      (tensorHomRight (chiOneEnd R) ⟨mergeCopies R n ≫ splitCopies R n⟩) = _
    rw [ih, map_sum, map_sum]
    refine Finset.sum_congr rfl fun τ _ => Conv.ext ?_
    rw [symmetry_decomposeLast_symm]
    exact (congrArg (moveToLast (ofInterface R) n i ≫ ·)
      (whiskerRight_comp_tensorHom _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- **The symmetriser through `P_n`**: `C_n ∘ D_n = n! · (χ^{⊗n} ∘ P_n)`. -/
theorem mergeCopies_comp_splitCopies_eq_smul (n : ℕ) :
    (⟨mergeCopies R n ≫ splitCopies R n⟩ :
        Conv (tensorPow (ofInterface R) n) (tensorPow (ofInterface R) n)) =
      (n.factorial : ℝ≥0∞) •
        ⟨symmetryAverage (ofInterface R) n ≫ tensorPowMap (chiOneEnd R) n⟩ := by
  have h : (⟨symmetryAverage (ofInterface R) n ≫ tensorPowMap (chiOneEnd R) n⟩ :
      Conv (tensorPow (ofInterface R) n) (tensorPow (ofInterface R) n)) =
      postcompAddHom (tensorPowMap (chiOneEnd R) n) ((n.factorial : ℝ≥0∞)⁻¹ •
        ∑ τ : Equiv.Perm (Fin n), (⟨symmetry (ofInterface R) n τ⟩ :
          Conv (tensorPow (ofInterface R) n) (tensorPow (ofInterface R) n))) :=
    rfl
  rw [h, postcompAddHom_smul, smul_smul, ENNReal.mul_inv_cancel
    (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _), one_smul, map_sum,
    mergeCopies_comp_splitCopies]
  exact Finset.sum_congr rfl fun τ _ => rfl

end Copies

end Contraction.AtOne.KarCfg
