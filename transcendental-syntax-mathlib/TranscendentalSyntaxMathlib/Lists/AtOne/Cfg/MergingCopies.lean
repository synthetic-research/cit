import TranscendentalSyntaxMathlib.Algebra.CofreeCopies
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.CofreeComonoids
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.OneLiteralCopies

/-!
# Merging copies

Paper III (Logic) at main 63647c06, Lemma 8.34 (LOG-470), on series at 1 in one set of symbols
`Sym`, for `Sym` infinite: on every object of Kar(Cfg) that is a retract of some `(R, χ_1)`, in
particular on every object over at most one symbol, with any cofree commutative comonoid on it.
With `Q_n := d^{⊗n} ∘ δ^{(n)}` (`CofreeCommComon.splitPow`, `Algebra/CofreeCopies.lean`) and the
average `P_n` of the symmetries (`KarCfg.symmetryAverage`), a family `J_n : B^{⊗n} → !B`
**merges copies** (`KarCfg.IsMerging`) if it is invariant under the symmetries, with
`Σ_n J_n ∘ Q_n = id`, `Q_n ∘ J_n = P_n` and `Q_n ∘ J_j = 0` for `j ≠ n`.

* **`B = (R, χ_1)`** (`KarCfg.isMerging_oneLiteralMerge`), for every interface `R`, with the
  cofree comonoid `(R, id_R)` of `KarCfg.cofreeOneLiteral`, the paper's `K`:
  `J_n := (1/n!) μ^{(n)} ∘ χ_1^{⊗n}` (`KarCfg.oneLiteralMerge`), from the composites of
  `Cfg/OneLiteralCopies.lean` and `Σ_n χ^n / n! = id` (`KarCfg.convExp_chiOneEnd`).
* **Retracts** (`KarCfg.IsMerging.retract`): for `s : B → C` and `p : C → B` with `p ∘ s = id`
  and any cofree commutative comonoids on `B` and `C`, `J^B_n := !p ∘ J^C_n ∘ s^{⊗n}`
  (`KarCfg.retractMerge`), by the naturality of `Q_n` and `P_n`. With `s = p = id` this moves a
  family from one cofree comonoid to another, the paper's `ι ∘ J_n`.
* **The lemma** (`KarCfg.exists_isMerging_of_retract`, `KarCfg.exists_isMerging`): every cofree
  commutative comonoid on a retract of some `(R, χ_1)` has a family that merges copies; so has
  every one on an object over at most one symbol, a retract of `({b}, χ_1)`
  (`KarCfg.retractCode`).
* **The consequences**: `u^! = Σ_n J_n ∘ u^{⊗n}` for every point `u`, with `u^{⊗n} ∘ δ^{(n)}`
  and the comonoid `(I, id_I, λ⁻¹)` for the paper's `u^{⊗n}` (`KarCfg.IsMerging.promotion_eq_sum`);
  `!f ∘ J^B_n = J^C_n ∘ f^{⊗n}` for every morphism `f : B → C` (`KarCfg.IsMerging.comp_map`); so
  the family is unique (`KarCfg.IsMerging.unique`).

Not proved here: the retract onto `({b}, χ_1)` of the second sentence of Theorem 8.7 (2) on the
objects over two or more symbols that Lean does not know as retracts of some `(R, χ_1)`, from which
the first sentence of Theorem 8.7 (3) (`CofreeCommComon.nonempty_of_retract`) and
`KarCfg.exists_isMerging_of_retract` give the lemma on them; and that the symmetries of
`Algebra/TensorPowSymmetries.lean` are the paper's, each once, so that `P_n` is the paper's `P_n`.

Package declarations used: `CofreeCommComon`, `CofreeCommComon.X`, `Comonoids.comulPow`,
`Comonoids.tensorPow`, `Comonoids.tensorPowMap`, `Comonoids.tensorPowMap_comp`,
`Comonoids.tensorPowMap_id` (from `Algebra/CofreeComonoids.lean`);
`CofreeCommComon.map_comp_splitPow`, `CofreeCommComon.promotion_comp_splitPow`,
`CofreeCommComon.splitPow` (from `Algebra/CofreeCopies.lean`); `Convolution.mulPow`,
`Convolution.pow_hom` (from `Algebra/Convolution.lean`); `CofreeCommComon.map`,
`CofreeCommComon.map_comp`, `CofreeCommComon.map_id`, `CofreeCommComon.promotion` (from
`Algebra/FreeExponential.lean`); `Comonoids.symmetry`, `Comonoids.symmetry_comp_mulPow`,
`Comonoids.tensorPowMap_comp_symmetry` (from `Algebra/TensorPowSymmetries.lean`);
`KarCfg.AtMostOneSymbol`, `KarCfg.codeSymbol`, `KarCfg.retractCode` (from
`Lists/AtOne/Cfg/CofreeComonoids.lean`); `KarCfg.chiOneEnd`, `KarCfg.cofreeOneLiteral`,
`KarCfg.convExp_chiOneEnd`, `KarCfg.ofInterface`, `KarCfg.oneLiteralDer`,
`KarCfg.oneLiteralDer_comp_oneLiteralIncl`, `KarCfg.oneLiteralIncl`,
`KarCfg.oneLiteralIncl_comp_chiOneEnd`, `KarCfg.oneLiteralIncl_comp_oneLiteralDer` (from
`Lists/AtOne/Cfg/CofreeOneLiteral.lean`); `KarCfg.convSum`, `KarCfg.convSum_eq_single`,
`KarCfg.postcompAddHom`, `KarCfg.postcompAddHom_hom`, `KarCfg.postcompAddHom_smul`,
`KarCfg.precompAddHom`, `KarCfg.precompAddHom_smul`, `KarCfg.smul_hom`, `KarCfg.zero_hom` (from
`Lists/AtOne/Cfg/Convolution.lean`); `InterfaceCfg` (from `Lists/AtOne/Cfg/Interfaces.lean`);
`KarCfg`, `KarCfg.comp_smul`, `KarCfg.comp_sum`, `KarCfg.comp_zero`, `KarCfg.sum`,
`KarCfg.sum_comp`, `KarCfg.zero`, `KarCfg.zero_comp` (from `Lists/AtOne/Cfg/Karoubi.lean`);
`InterfaceCfg.chiOne_comp_chiOne`, `KarCfg.oneLiteral` (from `Lists/AtOne/Cfg/OneLiteral.lean`);
`KarCfg.mergeCopies`, `KarCfg.mergeCopies_comp_splitCopies`,
`KarCfg.mergeCopies_comp_splitCopies_of_ne`, `KarCfg.splitCopies`, `KarCfg.symmetryAverage` (from
`Lists/AtOne/Cfg/OneLiteralCopies.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne.KarCfg

open CategoryTheory MonoidalCategory Idempotents Contraction.Comonoids Contraction.Convolution
open scoped MonObj ComonObj ENNReal Contraction.AtOne.InterfaceCfg.Bimonoid

universe u

variable {Sym : Type u} [Infinite Sym]

section Symmetries

variable {P Q : KarCfg Sym}

/-- **`P_n` is natural**: `f^{⊗n} ∘ P_n = P_n ∘ f^{⊗n}`, as each symmetry is. -/
theorem symmetryAverage_comp_tensorPowMap (f : P ⟶ Q) (n : ℕ) :
    symmetryAverage P n ≫ tensorPowMap f n = tensorPowMap f n ≫ symmetryAverage Q n := by
  have e₁ : (⟨symmetryAverage P n ≫ tensorPowMap f n⟩ : Conv (tensorPow P n) (tensorPow Q n)) =
      postcompAddHom (tensorPowMap f n) ((n.factorial : ℝ≥0∞)⁻¹ •
        ∑ τ : Equiv.Perm (Fin n), (⟨symmetry P n τ⟩ : Conv (tensorPow P n) (tensorPow P n))) :=
    rfl
  have e₂ : (⟨tensorPowMap f n ≫ symmetryAverage Q n⟩ : Conv (tensorPow P n) (tensorPow Q n)) =
      precompAddHom (tensorPowMap f n) ((n.factorial : ℝ≥0∞)⁻¹ •
        ∑ τ : Equiv.Perm (Fin n), (⟨symmetry Q n τ⟩ : Conv (tensorPow Q n) (tensorPow Q n))) :=
    rfl
  rw [postcompAddHom_smul, map_sum] at e₁
  rw [precompAddHom_smul, map_sum] at e₂
  refine congrArg Conv.hom (e₁.trans (Eq.trans ?_ e₂.symm))
  refine congrArg ((n.factorial : ℝ≥0∞)⁻¹ • ·) (Finset.sum_congr rfl fun τ _ => ?_)
  exact Conv.ext (tensorPowMap_comp_symmetry f n τ).symm

/-- **A morphism invariant under the symmetries is invariant under `P_n`**: `g ∘ P_n = g` if
`g ∘ σ = g` for each of the `n!` symmetries `σ`. -/
theorem symmetryAverage_comp_of_forall {X : KarCfg Sym} (n : ℕ) (g : tensorPow P n ⟶ X)
    (hg : ∀ τ : Equiv.Perm (Fin n), symmetry P n τ ≫ g = g) : symmetryAverage P n ≫ g = g := by
  have e : (⟨symmetryAverage P n ≫ g⟩ : Conv (tensorPow P n) X) =
      postcompAddHom g ((n.factorial : ℝ≥0∞)⁻¹ •
        ∑ τ : Equiv.Perm (Fin n), (⟨symmetry P n τ⟩ : Conv (tensorPow P n) (tensorPow P n))) :=
    rfl
  have h : ∀ τ : Equiv.Perm (Fin n), postcompAddHom g ⟨symmetry P n τ⟩ =
      (⟨g⟩ : Conv (tensorPow P n) X) := fun τ => Conv.ext (hg τ)
  rw [postcompAddHom_smul, map_sum, Finset.sum_congr rfl fun τ _ => h τ, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    smul_smul, ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero)
      (ENNReal.natCast_ne_top _), one_smul] at e
  exact congrArg Conv.hom e

end Symmetries

/-- **Merging copies** (Lemma 8.34): morphisms `J_n : B^{⊗n} → !B`, `n ≥ 0`, invariant under the
symmetries of `B^{⊗n}`, with `Σ_n J_n ∘ Q_n = id`, `Q_n ∘ J_n = P_n` and `Q_n ∘ J_j = 0` for
`j ≠ n`. -/
structure IsMerging {B : KarCfg Sym} (D : CofreeCommComon B) (J : ∀ n : ℕ, tensorPow B n ⟶ D.X) :
    Prop where
  /-- `J_n ∘ σ = J_n` for each symmetry `σ` of `B^{⊗n}`. -/
  symmetry_comp (n : ℕ) (τ : Equiv.Perm (Fin n)) : symmetry B n τ ≫ J n = J n
  /-- `Σ_n J_n ∘ Q_n = id`. -/
  sum_splitPow_comp : sum (fun n : ℕ => D.splitPow n ≫ J n) = 𝟙 D.X
  /-- `Q_n ∘ J_n = P_n`. -/
  comp_splitPow (n : ℕ) : J n ≫ D.splitPow n = symmetryAverage B n
  /-- `Q_n ∘ J_j = 0` for `j ≠ n`. -/
  comp_splitPow_of_ne {j n : ℕ} (h : j ≠ n) : J j ≫ D.splitPow n = zero _ _

section OneLiteral

variable (R : InterfaceCfg Sym)

/-- **`χ ≫ der = der`**: `χ_1` on `(R, id_R)`, followed by `der = χ_1 : (R, id_R) → (R, χ_1)`,
is `der`. -/
theorem chiOneEnd_comp_oneLiteralDer : chiOneEnd R ≫ oneLiteralDer R = oneLiteralDer R := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f]
  exact InterfaceCfg.chiOne_comp_chiOne R

/-- **Merging `n` copies of `(R, χ_1)`** (the proof of Lemma 8.34):
`J_n := (1/n!) μ^{(n)} ∘ χ_1^{⊗n}`, into the cofree comonoid `(R, id_R)`. -/
noncomputable def oneLiteralMerge (n : ℕ) :
    tensorPow (oneLiteral R) n ⟶ (cofreeOneLiteral R).X :=
  ((n.factorial : ℝ≥0∞)⁻¹ •
    (⟨tensorPowMap (oneLiteralIncl R) n ≫ mulPow (ofInterface R) n⟩ :
      Conv (tensorPow (oneLiteral R) n) (ofInterface R))).hom

/-- `Q_n ∘ μ^{(j)} ∘ χ_1^{⊗j} = χ_1^{⊗n} ∘ C_n ∘ D_j ∘ χ_1^{⊗j}`, as `χ_1` is idempotent. -/
theorem incl_mulPow_comp_splitPow (j n : ℕ) :
    tensorPowMap (oneLiteralIncl R) j ≫ mulPow (ofInterface R) j ≫
        (comulPow (ofInterface R) n ≫ tensorPowMap (oneLiteralDer R) n) =
      tensorPowMap (oneLiteralIncl R) j ≫ (mergeCopies R j ≫ splitCopies R n) ≫
        tensorPowMap (oneLiteralDer R) n := by
  have hi : tensorPowMap (oneLiteralIncl R) j =
      tensorPowMap (oneLiteralIncl R) j ≫ tensorPowMap (chiOneEnd R) j := by
    rw [← tensorPowMap_comp, oneLiteralIncl_comp_chiOneEnd]
  have hd : tensorPowMap (oneLiteralDer R) n =
      tensorPowMap (chiOneEnd R) n ≫ tensorPowMap (oneLiteralDer R) n := by
    rw [← tensorPowMap_comp, chiOneEnd_comp_oneLiteralDer]
  rw [mergeCopies, splitCopies]
  conv_lhs => rw [hi, hd]
  simp only [Category.assoc]

/-- **`Q_n ∘ J_j = 0` for `j ≠ n`**, from `C_n ∘ D_j = 0`. -/
theorem oneLiteralMerge_comp_splitPow_of_ne {j n : ℕ} (h : j ≠ n) :
    oneLiteralMerge R j ≫ (cofreeOneLiteral R).splitPow n = zero _ _ := by
  have e : (⟨oneLiteralMerge R j ≫ (cofreeOneLiteral R).splitPow n⟩ :
      Conv (tensorPow (oneLiteral R) j) (tensorPow (oneLiteral R) n)) =
      postcompAddHom (comulPow (ofInterface R) n ≫ tensorPowMap (oneLiteralDer R) n)
        ((j.factorial : ℝ≥0∞)⁻¹ •
          (⟨tensorPowMap (oneLiteralIncl R) j ≫ mulPow (ofInterface R) j⟩ :
            Conv (tensorPow (oneLiteral R) j) (ofInterface R))) :=
    rfl
  have e₂ : postcompAddHom (comulPow (ofInterface R) n ≫ tensorPowMap (oneLiteralDer R) n)
      (⟨tensorPowMap (oneLiteralIncl R) j ≫ mulPow (ofInterface R) j⟩ :
        Conv (tensorPow (oneLiteral R) j) (ofInterface R)) = 0 := by
    apply Conv.ext
    rw [postcompAddHom_hom, Category.assoc, incl_mulPow_comp_splitPow,
      mergeCopies_comp_splitCopies_of_ne R h, zero_comp, comp_zero, zero_hom]
  rw [postcompAddHom_smul, e₂, smul_zero] at e
  exact congrArg Conv.hom e

/-- **`Q_n ∘ J_n = P_n`**, from the symmetriser `C_n ∘ D_n = Σ_σ χ^{⊗n} ∘ σ`. -/
theorem oneLiteralMerge_comp_splitPow (n : ℕ) :
    oneLiteralMerge R n ≫ (cofreeOneLiteral R).splitPow n = symmetryAverage (oneLiteral R) n := by
  have e : (⟨oneLiteralMerge R n ≫ (cofreeOneLiteral R).splitPow n⟩ :
      Conv (tensorPow (oneLiteral R) n) (tensorPow (oneLiteral R) n)) =
      postcompAddHom (comulPow (ofInterface R) n ≫ tensorPowMap (oneLiteralDer R) n)
        ((n.factorial : ℝ≥0∞)⁻¹ •
          (⟨tensorPowMap (oneLiteralIncl R) n ≫ mulPow (ofInterface R) n⟩ :
            Conv (tensorPow (oneLiteral R) n) (ofInterface R))) :=
    rfl
  have e₂ : postcompAddHom (comulPow (ofInterface R) n ≫ tensorPowMap (oneLiteralDer R) n)
      (⟨tensorPowMap (oneLiteralIncl R) n ≫ mulPow (ofInterface R) n⟩ :
        Conv (tensorPow (oneLiteral R) n) (ofInterface R)) =
      ∑ τ : Equiv.Perm (Fin n), (⟨symmetry (oneLiteral R) n τ⟩ :
        Conv (tensorPow (oneLiteral R) n) (tensorPow (oneLiteral R) n)) := by
    have h := congrArg (precompAddHom (tensorPowMap (oneLiteralIncl R) n))
      (congrArg (postcompAddHom (tensorPowMap (oneLiteralDer R) n))
        (mergeCopies_comp_splitCopies R n))
    rw [map_sum, map_sum] at h
    refine (Conv.ext ?_).trans (h.trans (Finset.sum_congr rfl fun τ _ => Conv.ext ?_))
    · exact (Category.assoc _ _ _).trans (incl_mulPow_comp_splitPow R n n)
    · show tensorPowMap (oneLiteralIncl R) n ≫ ((symmetry (ofInterface R) n τ ≫
          tensorPowMap (chiOneEnd R) n) ≫ tensorPowMap (oneLiteralDer R) n) =
        symmetry (oneLiteral R) n τ
      rw [← Category.assoc, ← Category.assoc, tensorPowMap_comp_symmetry]
      simp only [Category.assoc]
      rw [← tensorPowMap_comp, ← tensorPowMap_comp, chiOneEnd_comp_oneLiteralDer,
        oneLiteralIncl_comp_oneLiteralDer, tensorPowMap_id, Category.comp_id]
  rw [postcompAddHom_smul, e₂] at e
  exact congrArg Conv.hom e

/-- **`J_n ∘ Q_n = χ^n / n!`**, the term of the exponential of `χ := χ_1` on `(R, id_R)`. -/
theorem splitPow_comp_oneLiteralMerge (n : ℕ) :
    (cofreeOneLiteral R).splitPow n ≫ oneLiteralMerge R n =
      ((n.factorial : ℝ≥0∞)⁻¹ •
        (⟨chiOneEnd R⟩ : Conv (ofInterface R) (ofInterface R)) ^ n).hom := by
  show (comulPow (ofInterface R) n ≫ tensorPowMap (oneLiteralDer R) n) ≫
      ((n.factorial : ℝ≥0∞)⁻¹ • (⟨tensorPowMap (oneLiteralIncl R) n ≫ mulPow (ofInterface R) n⟩ :
        Conv (tensorPow (oneLiteral R) n) (ofInterface R))).hom = _
  rw [smul_hom, smul_hom, pow_hom, comp_smul, Category.assoc,
    ← Category.assoc (tensorPowMap (oneLiteralDer R) n), ← tensorPowMap_comp,
    oneLiteralDer_comp_oneLiteralIncl]

/-- **`Σ_n J_n ∘ Q_n = id`**, as `Σ_n χ^n / n! = id`. -/
theorem sum_splitPow_comp_oneLiteralMerge :
    sum (fun n : ℕ => (cofreeOneLiteral R).splitPow n ≫ oneLiteralMerge R n) =
      𝟙 (cofreeOneLiteral R).X :=
  (congrArg sum (funext (splitPow_comp_oneLiteralMerge R))).trans (convExp_chiOneEnd R)

/-- **`J_n` is invariant under the symmetries**, as `μ^{(n)}` is. -/
theorem symmetry_comp_oneLiteralMerge (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    symmetry (oneLiteral R) n τ ≫ oneLiteralMerge R n = oneLiteralMerge R n := by
  show symmetry (oneLiteral R) n τ ≫ ((n.factorial : ℝ≥0∞)⁻¹ •
      (⟨tensorPowMap (oneLiteralIncl R) n ≫ mulPow (ofInterface R) n⟩ :
        Conv (tensorPow (oneLiteral R) n) (ofInterface R))).hom =
    ((n.factorial : ℝ≥0∞)⁻¹ •
      (⟨tensorPowMap (oneLiteralIncl R) n ≫ mulPow (ofInterface R) n⟩ :
        Conv (tensorPow (oneLiteral R) n) (ofInterface R))).hom
  rw [smul_hom, comp_smul, ← Category.assoc, ← tensorPowMap_comp_symmetry, Category.assoc,
    symmetry_comp_mulPow]

/-- **Lemma 8.34 for `B = (R, χ_1)`**, with the cofree comonoid `(R, id_R)`: the `J_n` of
`KarCfg.oneLiteralMerge` merge copies. -/
theorem isMerging_oneLiteralMerge : IsMerging (cofreeOneLiteral R) (oneLiteralMerge R) where
  symmetry_comp := symmetry_comp_oneLiteralMerge R
  sum_splitPow_comp := sum_splitPow_comp_oneLiteralMerge R
  comp_splitPow := oneLiteralMerge_comp_splitPow R
  comp_splitPow_of_ne := oneLiteralMerge_comp_splitPow_of_ne R

end OneLiteral

section Retracts

variable {B C : KarCfg Sym}

/-- **A family moved along a retract** (the proof of Lemma 8.34): `J^B_n := !p ∘ J^C_n ∘ s^{⊗n}`
for `s := h.i : B → C` and `p := h.r : C → B`, with `p ∘ s = id`. -/
noncomputable def retractMerge (h : Retract B C) (DB : CofreeCommComon B)
    (DC : CofreeCommComon C) (JC : ∀ n : ℕ, tensorPow C n ⟶ DC.X) (n : ℕ) :
    tensorPow B n ⟶ DB.X :=
  tensorPowMap h.i n ≫ JC n ≫ DC.map DB h.r

/-- **Lemma 8.34 along retracts**: if `J^C` merges copies, so does `J^B := !p ∘ J^C ∘ s^{⊗n}`,
for any cofree commutative comonoids on `B` and `C`, by the naturality of `Q_n` and `P_n`. -/
theorem IsMerging.retract {DC : CofreeCommComon C} {JC : ∀ n : ℕ, tensorPow C n ⟶ DC.X}
    (hC : IsMerging DC JC) (h : Retract B C) (DB : CofreeCommComon B) :
    IsMerging DB (retractMerge h DB DC JC) where
  symmetry_comp n τ := by
    rw [retractMerge, ← Category.assoc, ← tensorPowMap_comp_symmetry, Category.assoc,
      ← Category.assoc (symmetry C n τ), hC.symmetry_comp]
  sum_splitPow_comp := by
    have e : ∀ n : ℕ, DB.splitPow n ≫ retractMerge h DB DC JC n =
        DB.map DC h.i ≫ (DC.splitPow n ≫ JC n) ≫ DC.map DB h.r := fun n => by
      rw [retractMerge, ← Category.assoc, ← DB.map_comp_splitPow DC h.i]
      simp only [Category.assoc]
    refine (congrArg sum (funext e)).trans ?_
    rw [← comp_sum, ← sum_comp, hC.sum_splitPow_comp, Category.id_comp,
      CofreeCommComon.map_comp, h.retract, CofreeCommComon.map_id]
  comp_splitPow n := by
    rw [retractMerge, Category.assoc, Category.assoc, CofreeCommComon.map_comp_splitPow,
      ← Category.assoc (JC n), hC.comp_splitPow, symmetryAverage_comp_tensorPowMap,
      ← Category.assoc, ← tensorPowMap_comp, h.retract, tensorPowMap_id, Category.id_comp]
  comp_splitPow_of_ne := fun {j n} hjn => by
    rw [retractMerge, Category.assoc, Category.assoc, CofreeCommComon.map_comp_splitPow,
      ← Category.assoc (JC j), hC.comp_splitPow_of_ne hjn, zero_comp, comp_zero]

/-- **Lemma 8.34 on the retracts of `(R, χ_1)`**: every cofree commutative comonoid on a retract
of some `(R, χ_1)` has a family that merges copies. -/
theorem exists_isMerging_of_retract {R : InterfaceCfg Sym} (h : Retract B (oneLiteral R))
    (D : CofreeCommComon B) : ∃ J, IsMerging D J :=
  ⟨_, (isMerging_oneLiteralMerge R).retract h D⟩

/-- **Lemma 8.34 on the objects over at most one symbol**: every cofree commutative comonoid on
such an object, a retract of `({b}, χ_1)` (`KarCfg.retractCode`), has a family that merges
copies; among them `KarCfg.cofree`. -/
theorem exists_isMerging (P : KarCfg Sym) (hP : P.AtMostOneSymbol) (D : CofreeCommComon P) :
    ∃ J, IsMerging D J :=
  exists_isMerging_of_retract (retractCode (codeSymbol P) (codeSymbol P) P hP) D

end Retracts

namespace IsMerging

variable {B C : KarCfg Sym} {DB : CofreeCommComon B} {DC : CofreeCommComon C}
  {JB : ∀ n : ℕ, tensorPow B n ⟶ DB.X} {JC : ∀ n : ℕ, tensorPow C n ⟶ DC.X}

/-- `J_n ∘ P_n = J_n`. -/
theorem symmetryAverage_comp (hB : IsMerging DB JB) (n : ℕ) :
    symmetryAverage B n ≫ JB n = JB n :=
  symmetryAverage_comp_of_forall n _ (hB.symmetry_comp n)

/-- **`!f ∘ J^B_n = J^C_n ∘ f^{⊗n}`** (Lemma 8.34): `!f ∘ J^B_n = Σ_j J^C_j ∘ Q^C_j ∘ !f ∘ J^B_n`
and `Q^C_j ∘ !f = f^{⊗j} ∘ Q^B_j`, which leaves `J^C_n ∘ f^{⊗n} ∘ P_n = J^C_n ∘ f^{⊗n}`. -/
theorem comp_map (hB : IsMerging DB JB) (hC : IsMerging DC JC) (f : B ⟶ C) (n : ℕ) :
    JB n ≫ DB.map DC f = tensorPowMap f n ≫ JC n := by
  have h := congrArg (JB n ≫ DB.map DC f ≫ ·) hC.sum_splitPow_comp
  rw [Category.comp_id, comp_sum, comp_sum] at h
  refine h.symm.trans ?_
  have t : ∀ j : ℕ, JB n ≫ DB.map DC f ≫ DC.splitPow j ≫ JC j =
      (JB n ≫ DB.splitPow j) ≫ tensorPowMap f j ≫ JC j := fun j => by
    rw [← Category.assoc (DB.map DC f), CofreeCommComon.map_comp_splitPow]
    simp only [Category.assoc]
  have hs : (⟨sum fun j : ℕ => JB n ≫ DB.map DC f ≫ DC.splitPow j ≫ JC j⟩ :
      Conv (tensorPow B n) DC.X) =
      convSum fun j : ℕ => (⟨(JB n ≫ DB.splitPow j) ≫ tensorPowMap f j ≫ JC j⟩ :
        Conv (tensorPow B n) DC.X) :=
    congrArg (fun g => (⟨sum g⟩ : Conv (tensorPow B n) DC.X)) (funext t)
  rw [convSum_eq_single _ n fun j hj => Conv.ext (by
    show (JB n ≫ DB.splitPow j) ≫ tensorPowMap f j ≫ JC j = zero _ _
    rw [hB.comp_splitPow_of_ne (Ne.symm hj), zero_comp])] at hs
  refine (congrArg Conv.hom hs).trans ?_
  show (JB n ≫ DB.splitPow n) ≫ tensorPowMap f n ≫ JC n = tensorPowMap f n ≫ JC n
  rw [hB.comp_splitPow, ← Category.assoc, symmetryAverage_comp_tensorPowMap, Category.assoc,
    hC.symmetryAverage_comp]

/-- **A family that merges copies is unique**, by `IsMerging.comp_map` for `f = id`. -/
theorem unique {J : ∀ n : ℕ, tensorPow B n ⟶ DB.X} (hB : IsMerging DB JB)
    (h : IsMerging DB J) : JB = J :=
  funext fun n => by
    have e := hB.comp_map h (𝟙 B) n
    rwa [CofreeCommComon.map_id, Category.comp_id, tensorPowMap_id, Category.id_comp] at e

section Points

attribute [local instance] ComonObj.instTensorUnit

/-- **`u^! = Σ_n J_n ∘ u^{⊗n}`** (Lemma 8.34) for a point `u` of `B`, with `u^{⊗n} ∘ δ^{(n)}`
and the comonoid `(I, id_I, λ⁻¹)` for the paper's `u^{⊗n}`: `Q_n ∘ u^! = u^{⊗n} ∘ δ^{(n)}`. -/
theorem promotion_eq_sum (hB : IsMerging DB JB) (u : 𝟙_ (KarCfg Sym) ⟶ B) :
    DB.promotion u =
      sum fun n : ℕ => (comulPow (𝟙_ (KarCfg Sym)) n ≫ tensorPowMap u n) ≫ JB n := by
  have h := congrArg (DB.promotion u ≫ ·) hB.sum_splitPow_comp
  rw [Category.comp_id, comp_sum] at h
  refine h.symm.trans (congrArg sum (funext fun n => ?_))
  rw [← Category.assoc, DB.promotion_comp_splitPow]

end Points

end IsMerging

end Contraction.AtOne.KarCfg
