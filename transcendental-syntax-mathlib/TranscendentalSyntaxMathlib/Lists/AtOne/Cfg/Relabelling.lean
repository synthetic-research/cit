import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Wires

/-!
# Relabelling series under the product, and the identity law on series

Paper III (Logic) at main 556a49f3, Section 8, on the series at 1 under the product over one set
of symbols `Sym`: the renamings of Definition 8.17 (LOG-457), "the type is the image of `!A`
under the renaming `b ↦ b'` ... These renamings fix all other symbols, so they carry types, maps
and structure maps to types, maps and structure maps", and the identity law of the proof of
Theorem 8.3 (LOG-127), for series.

* **Relabelling** (`CfgSeries.relabel`): the image of a series along the relabelling of its
  configurations, which renames the symbols of their literals and keeps their signs and
  arguments. It keeps products (`CfgSeries.relabel_mul`), composes
  (`CfgSeries.relabel_relabel`), depends only on the symbols of the literals
  (`CfgSeries.relabel_congr`), fixes the series without literals
  (`CfgSeries.relabel_of_supportedOn_free`), commutes with the expectation along an injective
  map (`CfgSeries.relabel_expect`), and each configuration of the image is a relabelled one
  (`CfgSeries.exists_of_relabel_ne_zero`). Along a bijection it is `Series.relabel` of
  `Lists/AtOne/Relabelling.lean` (`CfgSeries.relabel_of_equiv`); it is needed along maps that are
  not injective, such as the map `a ↦ b` of the identity law.
* **The identity law** (`CfgSeries.expect_mul_exp_wire`): `E_a[σ · e^{[a^∓(y), b^±(y)]}]` is `σ`
  with `a` relabelled to `b`, when the literals of `σ` on `a` have the sign `±`; from the law for
  one configuration (`CfgSeries.expect_single_mul_exp_wire`), term by term.

Package declarations used: `Configuration.relabel`, `Configuration.relabel_mul`,
`Configuration.relabel_relabel`, `Configuration.relabel_congr`, `Configuration.relabel_id`,
`Configuration.relabel_symm_relabel`, `Configuration.relabel_relabel_symm`, `Series.relabel`,
`Configuration.free_iff_heads` (from `Lists/AtOne/Relabelling.lean` and `Lists/AtOne/Series.lean`);
`Configuration.relabel_eq_mapSymbols`, `Series.pushforward_pushforward`, `Series.pushforward_congr`,
`Series.pushforward_id`, `Series.pushforward_apply_of_injective`,
`Series.exists_of_pushforward_ne_zero` (from
`Lists/AtOne/Prog/Symbols.lean`); `CfgSeries.pushforward`, `CfgSeries.pushforward_mul`,
`CfgSeries.pushforward_single`, `CfgSeries.pushforward_smul`, `CfgSeries.pushforward_tsum`,
`CfgSeries.tsum_single`, `CfgSeries.tsum_mul`, `CfgSeries.smul_mul'` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.expect_tsum`, `CfgSeries.expect_smul`,
`CfgSeries.pushforward_expect` (from `Lists/AtOne/Cfg/Expectation.lean`);
`CfgWires.wireConfiguration`, `CfgSeries.expect_single_mul_exp_wire` (from
`Lists/AtOne/Cfg/Wires.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax

universe u

namespace CfgSeries

variable {Sym : Type u}

/-- **Relabelling a series under the product** along a map `ρ` of the symbols: the image of its
configurations along `Configuration.relabel ρ`, which renames the symbols of their literals and
keeps their signs and arguments. -/
noncomputable def relabel (ρ : Sym → Sym) (σ : CfgSeries Sym) : CfgSeries Sym :=
  pushforward (Configuration.relabel ρ) σ

/-- Relabelling keeps products. -/
theorem relabel_mul (ρ : Sym → Sym) (σ τ : CfgSeries Sym) :
    relabel ρ (σ * τ) = relabel ρ σ * relabel ρ τ :=
  pushforward_mul (Configuration.relabel_mul ρ) σ τ

/-- Relabelling twice is relabelling along the composite. -/
theorem relabel_relabel (ρ ρ' : Sym → Sym) (σ : CfgSeries Sym) :
    relabel ρ' (relabel ρ σ) = relabel (ρ' ∘ ρ) σ := by
  have h : (Configuration.relabel ρ' ∘ Configuration.relabel ρ :
      Configuration Sym → Configuration Sym) = Configuration.relabel (ρ' ∘ ρ) :=
    funext fun E => Configuration.relabel_relabel ρ ρ' E
  show ofSeries (Series.pushforward _ (Series.pushforward _ (toSeries σ))) = _
  rw [Series.pushforward_pushforward, h]
  rfl

/-- **A relabelling depends only on the symbols of the literals**: two maps that agree on the
symbols of the heads of the configurations of `σ` relabel it alike. -/
theorem relabel_congr {ρ ρ' : Sym → Sym} {σ : CfgSeries Sym}
    (h : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, ρ p.2 = ρ' p.2) : relabel ρ σ = relabel ρ' σ :=
  congrArg ofSeries (Series.pushforward_congr fun E hE => Configuration.relabel_congr (h E hE))

/-- Relabelling along the identity changes nothing. -/
theorem relabel_id (σ : CfgSeries Sym) : relabel id σ = σ := by
  have h : (Configuration.relabel (id : Sym → Sym)) = id := funext Configuration.relabel_id
  show ofSeries (Series.pushforward _ (toSeries σ)) = σ
  rw [h, Series.pushforward_id]
  rfl

/-- **Along a bijection `e`, the relabelling is `Series.relabel e`**: the weight of the image
at `D` is that of `σ` at `e⁻¹ D`. -/
theorem relabel_of_equiv (e : Sym ≃ Sym) (σ : CfgSeries Sym) :
    relabel e σ = ofSeries (Series.relabel e (toSeries σ)) := by
  funext D
  have hinj : Function.Injective (Configuration.relabel (e : Sym → Sym)) := fun E E' h => by
    rw [← Configuration.relabel_symm_relabel e E, h, Configuration.relabel_symm_relabel]
  conv_lhs => rw [← Configuration.relabel_relabel_symm e D]
  exact Series.pushforward_apply_of_injective hinj (toSeries σ) (D.relabel e.symm)

/-- **Relabelling fixes the series without literals.** -/
theorem relabel_of_supportedOn_free {σ : CfgSeries Sym}
    (h : σ.SupportedOn (Configuration.Free Set.univ)) (ρ : Sym → Sym) : relabel ρ σ = σ := by
  rw [relabel_congr (ρ' := id) fun E hE p hp =>
    absurd (Set.mem_univ p.2) (Configuration.free_iff_heads.1 (h E hE) p hp), relabel_id]

/-- Each configuration of a relabelled series is a relabelled configuration of the series. -/
theorem exists_of_relabel_ne_zero {ρ : Sym → Sym} {σ : CfgSeries Sym} {D : Configuration Sym}
    (h : relabel ρ σ D ≠ 0) : ∃ E, E.relabel ρ = D ∧ σ E ≠ 0 :=
  Series.exists_of_pushforward_ne_zero h

/-- **Relabelling commutes with the expectation** along an injective map `ρ`:
`ρ(E_A[σ]) = E_{ρ(A)}[ρσ]`. -/
theorem relabel_expect {ρ : Sym → Sym} (hρ : Function.Injective ρ) (A : Set Sym)
    (σ : CfgSeries Sym) : relabel ρ (expect A σ) = expect (ρ '' A) (relabel ρ σ) := by
  have h : (Configuration.relabel ρ : Configuration Sym → Configuration Sym) =
      Configuration.mapSymbols ρ id :=
    funext (Configuration.relabel_eq_mapSymbols ρ)
  unfold relabel
  rw [h]
  exact pushforward_expect hρ Function.injective_id A σ

/-- **The identity law on series** (Paper III at main 556a49f3, the proof of Theorem 8.3
(LOG-127), for series): executing `a` beside the exponential of the wire `[a^∓(y), b^±(y)]`
relabels `a` to `b`, when the literals of `σ` on `a` have the sign `±` and `b ≠ a`. -/
theorem expect_mul_exp_wire [DecidableEq Sym] {a b : Sym} (hab : b ≠ a) (s : Sign)
    (σ : CfgSeries Sym) (hσ : ∀ K, σ K ≠ 0 → ∀ s', (s', a) ∈ K.heads → s' = s) :
    expect {a} (σ * exp (single (CfgWires.wireConfiguration s a b) 1)) =
      relabel (Function.update id a b) σ := by
  conv_lhs => rw [← tsum_single σ]
  conv_rhs => rw [← tsum_single σ]
  rw [tsum_mul, expect_tsum]
  unfold relabel
  rw [pushforward_tsum]
  refine tsum_congr fun K => ?_
  rw [smul_mul', expect_smul, pushforward_smul, pushforward_single]
  by_cases hK : σ K = 0
  · rw [hK, zero_smul, zero_smul]
  · rw [expect_single_mul_exp_wire hab s K (hσ K hK)]

end CfgSeries

end Contraction.AtOne
