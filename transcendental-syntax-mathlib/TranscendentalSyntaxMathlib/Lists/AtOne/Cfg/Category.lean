import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Rules
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Calculus

/-!
# The category Cfg

Paper III (Logic) at main 0e8f3800, Definition 8.1 (LOG-125), the category `Cfg`, and parts (1)
and (2) of Theorem 8.3 (LOG-127), with the parts of (3) on identities and tensor products.

**The category.** With the instance `SortedCfgSeries.executionRules`
(`TranscendentalSyntaxMathlib/Lists/AtOne/Cfg/Rules.lean`), the construction of `Prog` from the
rules builds `CalculusCfg Γ`. Its objects are the interfaces; a morphism `R → S` is a sorted series
at 1 over the ports of `R` and `S` that lies on `R* ⊗ S`, the morphisms of `Prog`
(`CalculusCfg.homEquiv`). Its composite is `E_S[Z · Z']` (`CalculusCfg.relabel_inl_comp_val`), its
identity is `e^{w_R}` (`CalculusCfg.id_eq_exponential`) and its tensor product is `Z · Z'`
(`CalculusCfg.tensorHom_val`): Definition 8.1.

**Theorem 8.3 (1).** `Cfg` is symmetric monoidal and every interface has its dual on both sides
(`CalculusCfg.symmetricCategory`, `CalculusCfg.rigidCategory`), as the proof of Theorem 2.8
applies to any model of the rules. Its structure maps are the exponentials of those of `Prog`
(`CalculusCfg.exponential_structure`): they are wires, and the exponential sends the wires of
`Prog` to those of `Cfg` (`CalculusCfg.exponential_wires`).

**Theorem 8.3 (2).** The hom-sets are closed under all sums, also infinite ones
(`CalculusCfg.sum`), and multiples by numbers in `[0, ∞]` (`CalculusCfg.smul`); composition and
the tensor product keep both in each argument; the zero series is a zero morphism; the scalars
compose by the product, and `id_I = [ ]` (`CalculusCfg.comp_val_of_unit`,
`CalculusCfg.id_unit_val`). The parts are collected in `CalculusCfg.compactClosed`
(`TranscendentalSyntaxMathlib/Lists/AtOne/Graded/ExponentialFormula.lean`), with the composition
law of (3), which rests on Lemma 8.2.

**The exponential** (`CalculusCfg.exponential`) sends a morphism `f` of `Prog` to `e^f`, on the
interfaces read in `Cfg` (`CalculusProg.toCfg`). It keeps identities and tensor products
(`CalculusCfg.exponential_id`, `CalculusCfg.exponential_tensorHom`), and, by Lemma 8.2,
composites (`CalculusCfg.exponential_comp`, in
`TranscendentalSyntaxMathlib/Lists/AtOne/Graded/ExponentialFormula.lean`).

Package declarations used: `Contraction.Logic.Prog`, `Contraction.Logic.Prog.wires`,
`Contraction.Logic.Prog.coevaluation`, `Contraction.Logic.Prog.evaluation`,
`Contraction.Logic.Prog.relabel_inl_comp`, `Contraction.Logic.Prog.id_unit_series`,
`CalculusProg`, `SortedSeries`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open Function (Embedding)
open CategoryTheory MonoidalCategory
open Contraction.Logic
open scoped ENNReal

universe u

/-! ## The exponential of series -/

namespace SortedCfgSeries

variable {Γ α β : Type u}

theorem sorted_exp (σ : SortedSeries Γ α) :
    (CfgSeries.exp (CfgSeries.ofSeries σ.1)).SupportedOn Configuration.Sorted :=
  CfgSeries.SupportedOn.exp (fun _ _ => Configuration.Sorted.mul) Configuration.sorted_one
    fun _ hE => σ.sorted hE

/-- **The exponential** `e^σ := ∑ σ^k / k!` of a sorted series, under the product (Paper III at
main 0e8f3800, Section 8, before Definition 8.1). It sends sums to products:
`e^{σ + τ} = e^σ · e^τ`. -/
noncomputable def exp : SortedSeries Γ α →+ SortedCfgSeries Γ α where
  toFun σ := mk (CfgSeries.exp (CfgSeries.ofSeries σ.1)) (sorted_exp σ)
  map_zero' := ext CfgSeries.exp_zero
  map_add' _ _ := ext (CfgSeries.exp_add _ _)

theorem exp_val (σ : SortedSeries Γ α) :
    (exp σ).val = CfgSeries.exp (CfgSeries.ofSeries σ.1) :=
  rfl

/-- The literals of `e^σ` are literals of `σ`. -/
theorem hasLiteral_of_exp {σ : SortedSeries Γ α} {a : α} {s : Sign} (h : HasLiteral (exp σ) a s) :
    SortedSeries.HasLiteral σ a s := by
  obtain ⟨E, hE, hp⟩ := h
  have hP : (CfgSeries.exp (CfgSeries.ofSeries σ.1)).SupportedOn
      fun E => ∀ p ∈ E.heads, ∃ K, σ.1 K ≠ 0 ∧ p ∈ K.heads :=
    CfgSeries.SupportedOn.exp (P := fun E => ∀ p ∈ E.heads, ∃ K, σ.1 K ≠ 0 ∧ p ∈ K.heads)
      (fun K K' hK hK' p hp => by
        rw [Configuration.heads_mul] at hp
        exact hp.elim (hK p) (hK' p))
      (fun p hp => by
        rw [Configuration.heads_one] at hp
        exact hp.elim)
      fun K hK p hp => ⟨K, hK, hp⟩
  exact hP E hE _ hp

theorem exp_mapHeads (f : α → β) (σ : SortedSeries Γ α) :
    exp (SortedSeries.mapHeads f σ) = mapHeads f (exp σ) := by
  apply ext
  rw [exp_val, mapHeads_val, exp_val, CfgSeries.pushforward_exp (headMap_mul f) (headMap_one f)]
  rfl

theorem exp_relabel (e : α ↪ β) (σ : SortedSeries Γ α) :
    exp (ExecutionRules.relabel e σ) = ExecutionRules.relabel e (exp σ) :=
  exp_mapHeads e σ

theorem exp_signedWire (s : Sign) (a b : α) :
    exp (signedWire ExecutionRules.wire s a b : SortedSeries Γ α) =
      signedWire ExecutionRules.wire s a b := by
  cases s <;> rfl

end SortedCfgSeries

/-! ## The category -/

/-- **The category `Cfg`** of the calculus (Paper III at main 0e8f3800, Definition 8.1,
LOG-125): interfaces, finite types of ports with a sign each, and as morphisms `R → S` the sorted
series at 1 over the ports of `R` and `S`, with term symbols in `Γ`, that lie on `R* ⊗ S`; the
composite is `E_S[Z · Z']`, the identity `e^{w_R}` and the tensor product `Z · Z'`. -/
abbrev CalculusCfg (Γ : Type u) := Prog (SortedCfgSeries Γ)

namespace CalculusCfg

/-- **`Cfg` is symmetric monoidal** (Paper III at main 0e8f3800, Theorem 8.3 (1), LOG-127), with
the tensor product `R ⊗ S` on objects and the unit `I`. -/
noncomputable abbrev symmetricCategory (Γ : Type u) : SymmetricCategory (CalculusCfg Γ) :=
  inferInstance

/-- **`Cfg` is compact closed** (Paper III at main 0e8f3800, Theorem 8.3 (1), LOG-127): every
interface `R` has `R*` as its dual on both sides. -/
noncomputable abbrev rigidCategory (Γ : Type u) : RigidCategory (CalculusCfg Γ) :=
  inferInstance

variable {Γ : Type u} {R S Q : CalculusCfg Γ}

/-- **Composition is the expectation of the product** (Definition 8.1, `Z' ∘ Z := E_S[Z · Z']`):
placed in `(R ⊕ Q) ⊕ S`, the composite is the expectation, on the heads of `S`, of the product of
the two morphisms placed there. -/
theorem relabel_inl_comp_val (f : R ⟶ S) (g : S ⟶ Q) :
    (ExecutionRules.relabel Embedding.inl (f ≫ g).series).val =
      CfgSeries.expect (Sum.inl '' Set.range Sum.inr)
        ((ExecutionRules.relabel (Prog.leftIn R S Q) f.series).val *
          (ExecutionRules.relabel (Prog.rightIn R S Q) g.series).val) := by
  rw [Prog.comp_def, Prog.relabel_inl_comp]
  rfl

/-- **The tensor product is the product** (Definition 8.1, `Z ⊗ Z' := Z · Z'`), of the two
morphisms placed in `(R ⊕ R') ⊕ (S ⊕ S')`. -/
theorem tensorHom_val {R S R' S' : CalculusCfg Γ} (f : R ⟶ S) (g : R' ⟶ S') :
    (f ⊗ₘ g).series.val =
      (ExecutionRules.relabel (Embedding.sumMap Embedding.inl Embedding.inl) f.series).val *
        (ExecutionRules.relabel (Embedding.sumMap Embedding.inr Embedding.inr) g.series).val :=
  rfl

end CalculusCfg

/-! ## Interfaces of `Prog` in `Cfg` -/

namespace CalculusProg

variable {Γ : Type u}

/-- An interface of `Prog`, as an interface of `Cfg`: the same ports with the same signs. -/
def toCfg (R : CalculusProg Γ) : CalculusCfg Γ :=
  ⟨R.ports, R.sign⟩

variable {R S : CalculusProg Γ}

/-- A relabelling of interfaces of `Prog`, between the same interfaces in `Cfg`. -/
def relabellingToCfg (e : Prog.Relabelling R S) : Prog.Relabelling R.toCfg S.toCfg :=
  ⟨e.toEquiv, e.sign_apply⟩

/-- A pairing of interfaces of `Prog`, between the same interfaces in `Cfg`. -/
def pairingToCfg (p : Prog.Pairing R S) : Prog.Pairing R.toCfg S.toCfg :=
  ⟨p.toEquiv, p.sign_apply⟩

end CalculusProg

namespace CalculusCfg

open CalculusProg

variable {Γ : Type u}

/-- **`Cfg(R, S) := Prog(R, S)`** (Definition 8.1, LOG-125): the morphisms of `Cfg` are those of
`Prog`, the same sorted series lying on `R* ⊗ S`. -/
def homEquiv (R S : CalculusProg Γ) : (R.toCfg ⟶ S.toCfg) ≃ (R ⟶ S) where
  toFun f := ⟨SortedCfgSeries.toSorted f.series, f.liesOn⟩
  invFun f := ⟨SortedCfgSeries.ofSorted f.series, f.liesOn⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem homEquiv_series_val {R S : CalculusProg Γ} (f : R.toCfg ⟶ S.toCfg) :
    (homEquiv R S f).series.1 = CfgSeries.toSeries f.series.val :=
  rfl

/-! ### The exponential -/

variable {R S Q R' S' : CalculusProg Γ}

/-- **The exponential** of a morphism `f` of `Prog`: the morphism `e^f` of `Cfg` (Paper III at
main 0e8f3800, Definition 8.1, LOG-125). It lies on `R* ⊗ S`, as its literals are literals of
`f`. -/
noncomputable def exponential (f : R ⟶ S) : R.toCfg ⟶ S.toCfg where
  series := SortedCfgSeries.exp f.series
  liesOn x s h := f.liesOn x s (SortedCfgSeries.hasLiteral_of_exp h)

theorem exponential_series (f : R ⟶ S) :
    (exponential f).series = SortedCfgSeries.exp f.series :=
  rfl

theorem exponential_series_val (f : R ⟶ S) :
    (exponential f).series.val = CfgSeries.exp (CfgSeries.ofSeries f.series.1) :=
  rfl

/-- **The exponential sends wires to wires**: the exponential of the wires of a relabelling are
the wires of `Cfg` of the same relabelling. -/
theorem exponential_wires (e : Prog.Relabelling R S) :
    exponential (Prog.wires e) = Prog.wires (relabellingToCfg e) := by
  apply Prog.hom_ext
  rw [exponential_series, Prog.wires_series, map_sum, Prog.wires_series]
  exact Finset.sum_congr rfl fun a _ => SortedCfgSeries.exp_signedWire _ _ _

/-- **`e^{w_R} = id_R`** (Paper III at main 0e8f3800, Theorem 8.3 (3), LOG-127). -/
theorem exponential_id (R : CalculusProg Γ) : exponential (𝟙 R) = 𝟙 R.toCfg :=
  exponential_wires (Prog.Relabelling.refl R)

/-- **The identity of `Cfg` is `e^{w_R}`** (Definition 8.1, `id_R := e^{w_R}`), with `w_R` the
identity of `Prog`. -/
theorem id_eq_exponential (R : CalculusProg Γ) :
    Prog.Hom.series (𝟙 R.toCfg) = SortedCfgSeries.exp (Prog.Hom.series (𝟙 R)) := by
  rw [← exponential_series, exponential_id]

/-- **`e^{f + h} = e^f ⊗ e^h`** (Paper III at main 0e8f3800, Theorem 8.3 (3), LOG-127). -/
theorem exponential_tensorHom (f : R ⟶ S) (g : R' ⟶ S') :
    exponential (f ⊗ₘ g) =
      (exponential f ⊗ₘ exponential g : R.toCfg ⊗ R'.toCfg ⟶ S.toCfg ⊗ S'.toCfg) := by
  apply Prog.hom_ext
  rw [exponential_series, Prog.tensorHom_def', Prog.tensorHom_def', Prog.tensorHom_series,
    Prog.tensorHom_series, map_add, SortedCfgSeries.exp_relabel, SortedCfgSeries.exp_relabel]
  rfl

theorem exponential_coevaluation {X Y : CalculusProg Γ} (p : Prog.Pairing X Y) :
    exponential (Prog.coevaluation p) = Prog.coevaluation (pairingToCfg p) := by
  apply Prog.hom_ext
  rw [exponential_series, Prog.coevaluation_series, map_sum, Prog.coevaluation_series]
  exact Finset.sum_congr rfl fun a _ => SortedCfgSeries.exp_signedWire _ _ _

theorem exponential_evaluation {X Y : CalculusProg Γ} (p : Prog.Pairing X Y) :
    exponential (Prog.evaluation p) = Prog.evaluation (pairingToCfg p) := by
  apply Prog.hom_ext
  rw [exponential_series, Prog.evaluation_series, map_sum, Prog.evaluation_series]
  exact Finset.sum_congr rfl fun a _ => SortedCfgSeries.exp_signedWire _ _ _

/-- **The structure maps of `Cfg` are the exponentials of those of `Prog`** (Paper III at main
0e8f3800, Theorem 8.3 (1), LOG-127): the identities, the associativity, unit and symmetry
isomorphisms and their inverses, and the units and counits of the duals on both sides. -/
theorem exponential_structure (R S Q : CalculusProg Γ) :
    exponential (𝟙 R) = 𝟙 R.toCfg ∧
      exponential (α_ R S Q).hom = (α_ R.toCfg S.toCfg Q.toCfg).hom ∧
      exponential (α_ R S Q).inv = (α_ R.toCfg S.toCfg Q.toCfg).inv ∧
      exponential (λ_ R).hom = (λ_ R.toCfg).hom ∧ exponential (λ_ R).inv = (λ_ R.toCfg).inv ∧
      exponential (ρ_ R).hom = (ρ_ R.toCfg).hom ∧ exponential (ρ_ R).inv = (ρ_ R.toCfg).inv ∧
      exponential (β_ R S).hom = (β_ R.toCfg S.toCfg).hom ∧
      exponential (η_ R Rᘁ) = η_ R.toCfg R.toCfgᘁ ∧
      exponential (ε_ R Rᘁ) = ε_ R.toCfg R.toCfgᘁ ∧
      exponential (η_ ᘁR R) = η_ ᘁR.toCfg R.toCfg ∧
      exponential (ε_ ᘁR R) = ε_ ᘁR.toCfg R.toCfg :=
  ⟨exponential_id R, exponential_wires _, exponential_wires _, exponential_wires _,
    exponential_wires _, exponential_wires _, exponential_wires _, exponential_wires _,
    exponential_coevaluation _, exponential_evaluation _, exponential_coevaluation _,
    exponential_evaluation _⟩

/-! ### Sums and multiples -/

section Sums

variable {X Y Z X' Y' : CalculusCfg Γ}

theorem relabel_val {α β : Type u} (e : α ↪ β) (σ : SortedCfgSeries Γ α) :
    (ExecutionRules.relabel e σ).val = CfgSeries.pushforward (SortedCfgSeries.headMap e) σ.val :=
  rfl

/-- **The sum of a family of morphisms** (Paper III at main 0e8f3800, Theorem 8.3 (2), LOG-127),
also infinite: the sum of their series, weight by weight. It is not the sum of the rules of
execution, which in `Cfg` is the product. -/
noncomputable def sum {ι : Type*} (f : ι → (X ⟶ Y)) : X ⟶ Y where
  series := SortedCfgSeries.mk (∑' i, (f i).series.val)
    (CfgSeries.SupportedOn.tsum fun i => (f i).series.sorted)
  liesOn x s h := by
    obtain ⟨E, hE, hp⟩ := h
    obtain ⟨i, hi⟩ := CfgSeries.exists_of_tsum_ne_zero hE
    exact (f i).liesOn x s ⟨E, hi, hp⟩

theorem sum_val {ι : Type*} (f : ι → (X ⟶ Y)) : (sum f).series.val = ∑' i, (f i).series.val :=
  rfl

/-- **The multiple** of a morphism by a number in `[0, ∞]` (Theorem 8.3 (2)). -/
noncomputable def smul (c : ℝ≥0∞) (f : X ⟶ Y) : X ⟶ Y where
  series := SortedCfgSeries.mk (c • f.series.val) (f.series.sorted.smul c)
  liesOn x s h := by
    obtain ⟨E, hE, hp⟩ := h
    exact f.liesOn x s ⟨E, right_ne_zero_of_mul hE, hp⟩

theorem smul_val (c : ℝ≥0∞) (f : X ⟶ Y) : (smul c f).series.val = c • f.series.val :=
  rfl

/-- **The zero morphism** (Theorem 8.3 (2)): the zero series, the empty sum. It is not the zero of
the rules of execution, which in `Cfg` is the unit `[ ]` of the product. -/
noncomputable def zero (X Y : CalculusCfg Γ) : X ⟶ Y :=
  sum (PEmpty.elim : PEmpty.{1} → (X ⟶ Y))

theorem zero_val : (zero X Y).series.val = 0 := by
  rw [zero, sum_val, tsum_empty]

theorem sum_of_isEmpty {ι : Type*} [IsEmpty ι] (f : ι → (X ⟶ Y)) : sum f = zero X Y := by
  apply Prog.hom_ext
  apply SortedCfgSeries.ext
  rw [sum_val, zero_val, tsum_empty]

theorem relabel_sum_val {α : Type u} {ι : Type*} (e : X.ports ⊕ Y.ports ↪ α)
    (f : ι → (X ⟶ Y)) :
    (ExecutionRules.relabel e (sum f).series).val =
      ∑' i, (ExecutionRules.relabel e (f i).series).val :=
  CfgSeries.pushforward_tsum _ _

theorem relabel_smul_val {α : Type u} (e : X.ports ⊕ Y.ports ↪ α) (c : ℝ≥0∞) (f : X ⟶ Y) :
    (ExecutionRules.relabel e (smul c f).series).val =
      c • (ExecutionRules.relabel e f.series).val :=
  CfgSeries.pushforward_smul _ _ _

/-- Composition keeps sums in its second argument. -/
theorem comp_sum {ι : Type*} (f : X ⟶ Y) (g : ι → (Y ⟶ Z)) :
    f ≫ sum g = sum fun i => f ≫ g i := by
  apply Prog.hom_ext
  apply ExecutionRules.relabel_injective Embedding.inl
  apply SortedCfgSeries.ext
  rw [relabel_inl_comp_val, relabel_sum_val, relabel_sum_val, CfgSeries.mul_tsum,
    CfgSeries.expect_tsum]
  exact tsum_congr fun i => (relabel_inl_comp_val f (g i)).symm

/-- Composition keeps sums in its first argument. -/
theorem sum_comp {ι : Type*} (f : ι → (X ⟶ Y)) (g : Y ⟶ Z) :
    sum f ≫ g = sum fun i => f i ≫ g := by
  apply Prog.hom_ext
  apply ExecutionRules.relabel_injective Embedding.inl
  apply SortedCfgSeries.ext
  rw [relabel_inl_comp_val, relabel_sum_val, relabel_sum_val, CfgSeries.tsum_mul,
    CfgSeries.expect_tsum]
  exact tsum_congr fun i => (relabel_inl_comp_val (f i) g).symm

/-- Composition keeps multiples in its second argument. -/
theorem comp_smul (c : ℝ≥0∞) (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ smul c g = smul c (f ≫ g) := by
  apply Prog.hom_ext
  apply ExecutionRules.relabel_injective Embedding.inl
  apply SortedCfgSeries.ext
  rw [relabel_inl_comp_val, relabel_smul_val, relabel_smul_val, CfgSeries.mul_smul',
    CfgSeries.expect_smul, relabel_inl_comp_val]

/-- Composition keeps multiples in its first argument. -/
theorem smul_comp (c : ℝ≥0∞) (f : X ⟶ Y) (g : Y ⟶ Z) : smul c f ≫ g = smul c (f ≫ g) := by
  apply Prog.hom_ext
  apply ExecutionRules.relabel_injective Embedding.inl
  apply SortedCfgSeries.ext
  rw [relabel_inl_comp_val, relabel_smul_val, relabel_smul_val, CfgSeries.smul_mul',
    CfgSeries.expect_smul, relabel_inl_comp_val]

/-- **The zero series is a zero morphism** (Theorem 8.3 (2), `Z ∘ 0 = 0`). -/
theorem comp_zero (f : X ⟶ Y) : f ≫ zero Y Z = zero X Z := by
  rw [zero, comp_sum, sum_of_isEmpty]

/-- **The zero series is a zero morphism** (Theorem 8.3 (2), `0 ∘ Z = 0`). -/
theorem zero_comp (g : Y ⟶ Z) : zero X Y ≫ g = zero X Z := by
  rw [zero, sum_comp, sum_of_isEmpty]

/-- The tensor product keeps sums in its second argument. -/
theorem tensorHom_sum {ι : Type*} (f : X ⟶ Y) (g : ι → (X' ⟶ Y')) :
    f ⊗ₘ sum g = sum fun i => f ⊗ₘ g i := by
  apply Prog.hom_ext
  apply SortedCfgSeries.ext
  rw [tensorHom_val, sum_val, relabel_sum_val, CfgSeries.mul_tsum]
  exact tsum_congr fun i => (tensorHom_val f (g i)).symm

/-- The tensor product keeps sums in its first argument. -/
theorem sum_tensorHom {ι : Type*} (f : ι → (X ⟶ Y)) (g : X' ⟶ Y') :
    sum f ⊗ₘ g = sum fun i => f i ⊗ₘ g := by
  apply Prog.hom_ext
  apply SortedCfgSeries.ext
  rw [tensorHom_val, sum_val, relabel_sum_val, CfgSeries.tsum_mul]
  exact tsum_congr fun i => (tensorHom_val (f i) g).symm

/-- The tensor product keeps multiples in its second argument. -/
theorem tensorHom_smul (c : ℝ≥0∞) (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ smul c g = smul c (f ⊗ₘ g) := by
  apply Prog.hom_ext
  apply SortedCfgSeries.ext
  rw [tensorHom_val, smul_val, relabel_smul_val, CfgSeries.mul_smul', tensorHom_val]

/-- The tensor product keeps multiples in its first argument. -/
theorem smul_tensorHom (c : ℝ≥0∞) (f : X ⟶ Y) (g : X' ⟶ Y') :
    smul c f ⊗ₘ g = smul c (f ⊗ₘ g) := by
  apply Prog.hom_ext
  apply SortedCfgSeries.ext
  rw [tensorHom_val, smul_val, relabel_smul_val, CfgSeries.smul_mul', tensorHom_val]

/-- **Scalars compose by the product** (Theorem 8.3 (2), `s' ∘ s = s · s'`): on the unit there is
nothing to execute. -/
theorem comp_val_of_unit (s s' : (Prog.unit : CalculusCfg Γ) ⟶ Prog.unit) :
    (s ≫ s').series.val = s.series.val * s'.series.val := by
  have key : ExecutionRules.relabel (Embedding.inl (β := (Prog.unit : CalculusCfg Γ).ports))
        (s ≫ s').series =
      ExecutionRules.relabel Embedding.inl (s.series + s'.series) := by
    rw [Prog.comp_def, Prog.relabel_inl_comp, Prog.compSeries, Set.range_eq_empty,
      ExecutionRules.execute_empty, map_add]
    congr 1 <;> exact ExecutionRules.relabel_congr (fun x => isEmptyElim x) _
  exact congrArg SortedCfgSeries.val (ExecutionRules.relabel_injective _ key)

/-- **`id_I = [ ]`** (Theorem 8.3 (2)). -/
theorem id_unit_val : (Prog.Hom.series (𝟙 (Prog.unit : CalculusCfg Γ))).val = 1 := by
  rw [Prog.id_unit_series]
  rfl

end Sums

end CalculusCfg

end Contraction.AtOne
