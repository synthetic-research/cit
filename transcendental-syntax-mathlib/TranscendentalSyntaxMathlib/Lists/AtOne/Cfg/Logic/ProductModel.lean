import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Interfaces
import TranscendentalSyntaxMathlib.UniformPoints.Execution

/-!
# The series under the product in one set of symbols are a model of the rules

Paper III (Logic) at main 556a49f3, Section 8: the series at 1 over one set of symbols `Sym`,
with the product of series as the sum of the rules and the expectation `E_R` as the execution,
satisfy the rules of execution in one set of symbols of `UniformPoints/Execution.lean`
(`CfgSeries.instOneSetExecution`, on `Additive (CfgSeries Sym)`), as the series at 1 with their
sum and execution do (`Lists/AtOne/Logic/OneSetModel.lean`). So the uniform points of
`UniformPoints/`, and what is proved there over every model, apply to Paper III's `Cfg` on its
own interfaces, whose composite is the execution of this model (`InterfaceCfg.toSym_comp_execute`):
to types on interfaces, not to types on the other objects of `Kar(Cfg)`.

* **Literals** (`CfgSeries.HasLiteral`): a series has a literal with the symbol `a` and the sign
  `s` when one of its configurations of nonzero weight has the head `(s, a)`. `[ ]` has none
  (`CfgSeries.not_hasLiteral_one`), and a product has the literals of its two factors
  (`CfgSeries.HasLiteral.of_mul`). The scalars of the model are the series without literals
  (`CfgSeries.isScalar_iff`).
* **The rules**, from the two laws of the expectation, `E_A[F · G] = F · E_A[G]` when `F` has no
  literal on `A` (`CfgSeries.expect_mul_of_supportedOn`) and `E_B[E_A[Z]] = E_{A ∪ B}[Z]`
  (`CfgSeries.expect_expect`):
  - support: `E_R[Z]` has no literal on `R`, and its other literals are literals of `Z`
    (`CfgSeries.hasLiteral_expect`);
  - staging: `E_S[E_R[Z] · Z'] = E_{R ∪ S}[Z · Z']` when `Z'` has no literal on `R`, and
    `E_∅[Z] = Z` (`CfgSeries.expect_mul_expect`, `CfgSeries.expect_empty`);
  - independent parts: `E_{R ∪ S}[Z · Z'] = E_R[Z] · E_S[Z']` when `Z` has no literal on `S` and
    `Z'` none on `R` (`CfgSeries.expect_union_mul`).
* **The wire** of the model is `e^{[a⁺(y), b⁻(y)]}` (`CfgSeries.wire`), the exponential of Paper
  III's wire, as the identity of `Cfg` is `e^{w_R}` (`InterfaceCfg.toSym_id`). Its literals are
  `a⁺` and `b⁻` (`CfgSeries.hasLiteral_wire`).
* **The model is Paper III's `Cfg` itself**, not another model of the rules. Its series are the
  paper's, configurations with weights in `[0, ∞]` (`CfgSeries`, in
  `Lists/AtOne/Cfg/Product.lean`). Read in `Sym`, for interfaces with pairwise no common symbol,
  as the paper replaces all but one of the interfaces that share symbols by relabelled copies
  (Definition 2.7), the morphisms `R → S` of `Cfg` are the series that lie on `R* ⊗ S`
  (`InterfaceCfg.homEquiv`), its composite `Z' ∘ Z = E_S[Z · Z']` (`InterfaceCfg.toSym_comp`) is
  the execution of the model on `S` (`InterfaceCfg.toSym_comp_execute`), its identity is
  `id_R = e^{w_R}` (`InterfaceCfg.toSym_id`), its tensor is the product, `Z ⊗ Z' = Z · Z'`
  (`InterfaceCfg.toSym_tensorHom_of_disjoint`), and its scalars are the series without literals
  (`InterfaceCfg.scalarEquiv`), those of the model (`CfgSeries.isScalar_iff`). This holds for
  every type `Sym` of symbols, so for the paper's infinite `Sym`.

Package declarations used: `Configuration.heads`, `Configuration.heads_mul`,
`Configuration.heads_one`, `Configuration.free_iff_heads` (from `Lists/AtOne/Series.lean`);
`CfgWires.heads_wireConfiguration` (from `Lists/AtOne/Cfg/Wires.lean`);
`CfgSeries.exists_of_mul_ne_zero`,
`CfgSeries.one_apply_of_ne`, `CfgSeries.supportedOn_single`, `CfgSeries.SupportedOn.exp`
(from `Lists/AtOne/Cfg/Product.lean`); `CfgSeries.expect`, `CfgSeries.expect_expect`,
`CfgSeries.expect_empty`, `CfgSeries.expect_mul_of_supportedOn`,
`CfgSeries.SupportedOn.expect_free`, `CfgSeries.exists_of_expect_ne_zero`,
`free_of_mem_support_expectCount`, `heads_subset_of_mem_support_expectCount` (from
`Lists/AtOne/Cfg/Expectation.lean`); `CalculusProg.wireSeries` (from
`Lists/AtOne/Prog/Interfaces.lean`); `InterfaceCfg.toSym_comp` (from
`Lists/AtOne/Cfg/Interfaces.lean`); `UniformPoints.OneSetExecution`, `UniformPoints.IsScalar`
(from `UniformPoints/Execution.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory

universe u

namespace CfgSeries

variable {Sym : Type u}

/-! ## Literals -/

/-- **A literal of a series** under the product: `σ` has a literal with the symbol `a` and the
sign `s` when one of its configurations of nonzero weight has the head `(s, a)`. -/
def HasLiteral (σ : CfgSeries Sym) (a : Sym) (s : Sign) : Prop :=
  ∃ E, σ E ≠ 0 ∧ (s, a) ∈ E.heads

/-- `[ ]`, the unit of the product, has no literal. -/
theorem not_hasLiteral_one (a : Sym) (s : Sign) : ¬HasLiteral (1 : CfgSeries Sym) a s := by
  rintro ⟨E, hE, hp⟩
  by_cases h : E = 1
  · subst h
    rw [Configuration.heads_one] at hp
    exact hp
  · exact hE (one_apply_of_ne h)

/-- A literal of a product is a literal of one of its factors. -/
theorem HasLiteral.of_mul {σ τ : CfgSeries Sym} {a : Sym} {s : Sign}
    (h : HasLiteral (σ * τ) a s) : HasLiteral σ a s ∨ HasLiteral τ a s := by
  obtain ⟨E, hE, hp⟩ := h
  obtain ⟨K, K', rfl, hK, hK'⟩ := exists_of_mul_ne_zero hE
  rw [Configuration.heads_mul] at hp
  rcases hp with hp | hp
  · exact Or.inl ⟨K, hK, hp⟩
  · exact Or.inr ⟨K', hK', hp⟩

/-- No literal on `R`, read on the configurations. -/
theorem supportedOn_free_of_not_hasLiteral {σ : CfgSeries Sym} {R : Set Sym}
    (h : ∀ a ∈ R, ∀ s, ¬HasLiteral σ a s) : σ.SupportedOn (Configuration.Free R) :=
  fun E hE => Configuration.free_iff_heads.2 fun p hp hpR => h p.2 hpR p.1 ⟨E, hE, hp⟩

/-- **The scalars are the series without literals**: a series has no literal exactly when, read
as a series at 1, it is a scalar of Paper III (Section 2). -/
theorem isScalar_iff_toSeries {σ : CfgSeries Sym} :
    (∀ (a : Sym) s, ¬HasLiteral σ a s) ↔ (toSeries σ).IsScalar :=
  ⟨fun h E hE => Configuration.free_iff_heads.2 fun p hp _ => h p.2 p.1 ⟨E, hE, hp⟩,
    fun h a _ ⟨E, hE, hp⟩ => Configuration.free_iff_heads.1 (h E hE) _ hp (Set.mem_univ a)⟩

/-! ## The rules of the expectation -/

/-- **Support**: the expectation on `R` has no literal on `R`, and its other literals are
literals of the series, with their symbols and signs. -/
theorem hasLiteral_expect {R : Set Sym} {σ : CfgSeries Sym} {a : Sym} {s : Sign}
    (h : HasLiteral (expect R σ) a s) : a ∉ R ∧ HasLiteral σ a s := by
  obtain ⟨D, hD, hp⟩ := h
  obtain ⟨K, hK, hDK⟩ := exists_of_expect_ne_zero hD
  exact ⟨fun ha => Configuration.free_iff_heads.1 (free_of_mem_support_expectCount hDK) _ hp ha,
    K, hK, heads_subset_of_mem_support_expectCount hDK hp⟩

/-- **Staging**: `E_S[E_R[σ] · τ] = E_{R ∪ S}[σ · τ]` when `τ` has no literal on `R`. -/
theorem expect_mul_expect (R S : Set Sym) (σ τ : CfgSeries Sym)
    (hτ : ∀ a ∈ R, ∀ s, ¬HasLiteral τ a s) :
    expect S (expect R σ * τ) = expect (R ∪ S) (σ * τ) := by
  rw [← expect_expect, mul_comm σ,
    expect_mul_of_supportedOn (supportedOn_free_of_not_hasLiteral hτ), mul_comm τ]

/-- **Independent parts**: `E_{R ∪ S}[σ · τ] = E_R[σ] · E_S[τ]` when `σ` has no literal on `S`
and `τ` none on `R`. -/
theorem expect_union_mul (R S : Set Sym) (σ τ : CfgSeries Sym)
    (hσ : ∀ a ∈ S, ∀ s, ¬HasLiteral σ a s) (hτ : ∀ a ∈ R, ∀ s, ¬HasLiteral τ a s) :
    expect (R ∪ S) (σ * τ) = expect R σ * expect S τ := by
  rw [← expect_expect, mul_comm σ,
    expect_mul_of_supportedOn (supportedOn_free_of_not_hasLiteral hτ), mul_comm τ,
    expect_mul_of_supportedOn (supportedOn_free_of_not_hasLiteral hσ).expect_free]

/-! ## The wire -/

/-- **The wire of the model**: `e^{[a⁺(y), b⁻(y)]}`, the exponential of Paper III's wire from
`a` to `b`. -/
noncomputable def wire (a b : Sym) : CfgSeries Sym :=
  exp (ofSeries (CalculusProg.wireSeries .neg a b))

/-- The literals of the wire `e^{[a⁺(y), b⁻(y)]}` are `a⁺` and `b⁻`. -/
theorem hasLiteral_wire {a b c : Sym} {s : Sign} (h : HasLiteral (wire a b) c s) :
    (c = a ∧ s = .pos) ∨ (c = b ∧ s = .neg) := by
  obtain ⟨E, hE, hp⟩ := h
  have hsupp : (wire a b).SupportedOn fun K => K.heads ⊆ {(.pos, a), (.neg, b)} :=
    SupportedOn.exp (fun K K' hK hK' => by
        rw [Configuration.heads_mul]
        exact Set.union_subset hK hK')
      (by rw [Configuration.heads_one]; exact Set.empty_subset _)
      (supportedOn_single (fun p hp => by
        rcases (CfgWires.heads_wireConfiguration (s := .neg) (a := a) (b := b)).1 hp with
          rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]) 1)
  have hx := hsupp E hE hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

/-! ## The model -/

/-- **Paper III's series under the product are a model of the rules of execution in one set of
symbols** of `UniformPoints/Execution.lean` (Paper III at main 556a49f3, Section 8): the sum of
the rules is the product of series, `0` is `[ ]`, the literals are those of the configurations of
nonzero weight, the wire is `e^{[a⁺(y), b⁻(y)]}`, and the execution on `R` is the expectation
`E_R`. -/
noncomputable instance instOneSetExecution :
    UniformPoints.OneSetExecution Sym (Additive (CfgSeries Sym)) where
  HasLiteral σ := HasLiteral (Additive.toMul σ)
  not_hasLiteral_zero := not_hasLiteral_one
  hasLiteral_add h := HasLiteral.of_mul h
  wire a b := Additive.ofMul (wire a b)
  hasLiteral_wire h := hasLiteral_wire h
  execute R σ := Additive.ofMul (expect R (Additive.toMul σ))
  hasLiteral_execute h := hasLiteral_expect h
  execute_empty σ := expect_empty (Additive.toMul σ)
  execute_add_execute R S σ τ hτ :=
    expect_mul_expect R S (Additive.toMul σ) (Additive.toMul τ) hτ
  execute_union R S σ τ _ hσ hτ :=
    expect_union_mul R S (Additive.toMul σ) (Additive.toMul τ) hσ hτ

/-- The scalars of the model are the series without literals, Paper III's scalars. -/
theorem isScalar_iff {σ : Additive (CfgSeries Sym)} :
    UniformPoints.IsScalar σ ↔ (toSeries (Additive.toMul σ)).IsScalar :=
  isScalar_iff_toSeries

/-- Execution in the model is the expectation. -/
theorem execute_eq (R : Set Sym) (σ : Additive (CfgSeries Sym)) :
    UniformPoints.OneSetExecution.execute R σ = Additive.ofMul (expect R (Additive.toMul σ)) :=
  rfl

end CfgSeries

/-! ## The composite of `Cfg` is execution in the model -/

namespace InterfaceCfg

variable {Sym : Type u}

/-- **The composite of Paper III's `Cfg` is execution in the model** (Paper III at main
556a49f3, Definition 8.1, LOG-125): for interfaces with pairwise no common symbol, read in `Sym`,
`Z' ∘ Z` is the execution on `S` of `Z + Z'`, in the model where `+` is the product and execution
the expectation (`CfgSeries.instOneSetExecution`). -/
theorem toSym_comp_execute {R S Q : InterfaceCfg Sym}
    (hRS : Disjoint R.symbols S.symbols) (hRQ : Disjoint R.symbols Q.symbols)
    (hSQ : Disjoint S.symbols Q.symbols) (f : R ⟶ S) (g : S ⟶ Q) :
    Additive.ofMul (toSym (R.place Q hRQ) (f ≫ g)) =
      UniformPoints.OneSetExecution.execute (S.symbols : Set Sym)
        (Additive.ofMul (toSym (R.place S hRS) f) + Additive.ofMul (toSym (S.place Q hSQ) g)) :=
  congrArg Additive.ofMul (toSym_comp hRS hRQ hSQ f g)

end InterfaceCfg

end Contraction.AtOne
