import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Codes
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Placements

/-!
# The encoder, averaged decoder and symmetriser for no symbol or one symbol other than `b`

Paper III (Logic) at main 58454a2a: the symmetriser of Definition 7.9 (LOG-095), the encoder
`enc(R)` and the averaged decoder `adec(R)` of Section 8, before Theorem 8.7 (LOG-132), for the
empty interface and the interfaces `R` with one symbol other than `b`, and the first sentence of
Theorem 8.7 (2) for them: `adec(R) ∘ enc(R) = id_R` and `enc(R) ∘ adec(R) = symm(R)`. Here
`{b}` is the interface `InterfaceCfg.positive b`, with the sign `+`, and `nil` is the symbol of
the empty list. In diagrammatic order, `f ≫ g` is the paper's `g ∘ f`.

* **`R = {a}` with the sign `s`** (`Interface.single a s`, `a ≠ b`). A size list is one number
  `n`, and `G_n` is the group of the permutations of `n` points. The encoder
  `enc = ∑_n [a^∓(y₁), …, a^∓(yₙ), b⁺(c_n(y))]` (`CfgCodes.encSingle`), the averaged decoder
  `adec = ∑_n (1/n!) [b⁻(c_n(y)), a^±(y₁), …, a^±(yₙ)]` (`CfgCodes.adecSingle`), and the
  symmetriser `symm = ∑_n (1/n!) ∑_ξ [b⁻(c_n(y)), b'⁺(c_n(yξ))]` (`CfgCodes.symmSingle`), read
  with its codomain on any copy `b'` of `b` (`CfgCodes.toSym_symmSingle`). Step 7 of the proof:
  (a) an encoder clause with `n` literals against a decoder clause with `m` literals, the decoder
  on a copy `a'` of `a`, gives the `n` wires from `a` to `a'` when `n = m`, and nothing otherwise
  (`CfgCodes.expectCount_enc_mul_adec`), so `enc ≫ adec = ∑_n (1/n!) W^n = e^{w_R} = 𝟙`
  (`CfgCodes.encSingle_comp_adecSingle`); (b) a decoder clause against an encoder clause, the
  encoder on a copy `b'` of `b`, gives one clause for each bijection
  (`CfgCodes.expectCount_adec_mul_enc`), so `adec ≫ enc = symm`
  (`CfgCodes.adecSingle_comp_encSingle`). The composites are read with the codomain on a copy, a
  third symbol, so `Sym` is infinite.
* **`R = ∅`** (`InterfaceCfg.empty`): the one size list is the empty one, with
  `c_() = lst() = nil`, so `enc = [b⁺]` (`CfgCodes.encEmpty`), `adec = [b⁻]`
  (`CfgCodes.adecEmpty`) and `symm = [b⁻, b'⁺]` (`CfgCodes.symmEmpty`). By the one link
  `b⁺ ≐ b⁻`, `enc ≫ adec = 𝟙` (`CfgCodes.encEmpty_comp_adecEmpty`); with no middle symbol,
  `adec ≫ enc = symm` (`CfgCodes.adecEmpty_comp_encEmpty`), for `Sym` with two symbols.

Not here: Theorem 8.7 (2) for two or more symbols and for `R = {b}` with either sign, its second
sentence, which needs `χ_1` and Kar(Cfg), and the packing of Definition 7.9 and Lemma 7.10.
For every interface `R` without `b`, `adec(R) ∘ enc(R) = id_R` is in
`Lists/AtOne/Cfg/CodeEncoders.lean`, and the second sentence of (2), on every object, in
`Lists/AtOne/Cfg/CodeRetracts.lean`.

Package declarations used: `Logic.Prog.homSign`, `Logic.Prog.ports` (from
`ExecutionRules/Category.lean`); `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`);
`CalculusCfg` (from `Lists/AtOne/Cfg/Category.lean`); `CfgCodes.eq_of_single_ne_zero`,
`CfgCodes.eq_of_smul_single_ne_zero`, `CfgCodes.eq_of_subst_singleCode_eq`,
`CfgCodes.expectCount_linkFamily`, `CfgCodes.expectCount_linkFamily_eq_zero`,
`CfgCodes.expect_tsum_tsum`, `CfgCodes.linkFamily`, `CfgCodes.mem_vars_singleCode`,
`CfgCodes.mk_mul_mk_of_vars_eq_nil`, `CfgCodes.ofFamily_pair`, `CfgCodes.ofFamily_rename_injective`,
`CfgCodes.principal_singleCode`, `CfgCodes.pushforward_finset_sum`,
`CfgCodes.relabel_tsum_smul_single`, `CfgCodes.singleCode`, `CfgCodes.subst_singleCode` (from
`Lists/AtOne/Cfg/Codes.lean`); `CfgSeries.expect`, `CfgSeries.expect_empty`,
`CfgSeries.expect_single`, `CfgSeries.expect_smul`, `CfgSeries.expect_tsum`, `CfgSeries.ofCount`,
`CfgSeries.ofCount_single`, `expectCount`, `Configuration.heads_ofFamily` (from
`Lists/AtOne/Cfg/Expectation.lean`); `Interface.toCfg`, `InterfaceCfg`, `InterfaceCfg.empty`,
`InterfaceCfg.homEquiv`, `InterfaceCfg.liesOn_plus`, `InterfaceCfg.of`,
`InterfaceCfg.plusConfiguration`, `InterfaceCfg.plusItem`, `InterfaceCfg.positive`,
`InterfaceCfg.toSym`, `InterfaceCfg.toSym_comp`, `InterfaceCfg.toSym_id`,
`InterfaceCfg.toSym_injective` (from `Lists/AtOne/Cfg/Interfaces.lean`); `Interface.placeAt`,
`Interface.single`, `Interface.sum_single_symbols`, `InterfaceCfg.ofSym`,
`InterfaceCfg.toSym_comp_at`, `InterfaceCfg.toSym_ofSym`, `InterfaceCfg.toSym_trans` (from
`Lists/AtOne/Cfg/Placements.lean`); `CfgSeries`, `CfgSeries.exists_of_tsum_ne_zero`,
`CfgSeries.exp`, `CfgSeries.exp_single`, `CfgSeries.exp_zero`, `CfgSeries.mul_smul'`,
`CfgSeries.mul_tsum`, `CfgSeries.ofSeries`, `CfgSeries.ofSeries_zero`, `CfgSeries.pushforward`,
`CfgSeries.pushforward_single`, `CfgSeries.pushforward_smul`, `CfgSeries.pushforward_tsum`,
`CfgSeries.single`, `CfgSeries.single_mul_single`, `CfgSeries.single_one_one`,
`CfgSeries.smul_apply`, `CfgSeries.smul_mul'`, `CfgSeries.sum_apply`, `CfgSeries.toSeries`,
`CfgSeries.tsum_mul` (from `Lists/AtOne/Cfg/Product.lean`); `CfgSeries.relabel` (from
`Lists/AtOne/Cfg/Relabelling.lean`); `SortedCfgSeries`, `sortedCfgSubmonoid` (from
`Lists/AtOne/Cfg/Rules.lean`); `CfgWires.expectCount_family`, `CfgWires.family`,
`CfgWires.gadgetConfiguration`, `CfgWires.gadgets`, `CfgWires.ofFamily_gadgets`, `CfgWires.unifier`,
`CfgWires.unifier_apply`, `CfgWires.unifier_apply_of_not_mem`, `CfgWires.wireConfiguration`,
`CfgWires.wireConfiguration_eq_gadget`, `Configuration.relabel_ofFamily` (from
`Lists/AtOne/Cfg/Wires.lean`); `CalculusProg.homHeads` (from `Lists/AtOne/Prog/Calculus.lean`);
`CalculusProg.wireSeries`, `Interface`, `Interface.disjoint_empty_left`,
`Interface.disjoint_empty_right`, `Interface.dual`, `Interface.empty`, `Interface.place`,
`Interface.range_subtype`, `Interface.sign`, `Interface.signed`, `Interface.symbols`,
`Interface.toProg`, `InterfaceProg.disjoint_empty_empty`, `InterfaceProg.dual`,
`InterfaceProg.empty` (from `Lists/AtOne/Prog/Interfaces.lean`); `SortedSeries` (from
`Lists/AtOne/Prog/Rules.lean`); `Configuration.relabel`, `Configuration.relabel_mk` (from
`Lists/AtOne/Relabelling.lean`); `Series`, `Series.LiesOn`, `Configuration.heads`,
`Configuration.heads_mk`, `listHeads` (from `Lists/AtOne/Series.lean`); `IsLiteralOn` (from
`Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration`, `Configuration.FVarOf`,
`Configuration.mk`, `Configuration.ofFamily`, `Configuration.ofFamily_comp_equiv`,
`Configuration.ofFamily_sum_elim`, `Configuration.ofMultiset`, `Configuration.ofMultiset_coe` (from
`Lists/ConfigurationAlgebra/Configuration.lean`); `Item.head` (from
`Lists/ConfigurationAlgebra/Matching.lean`).

Core declarations used: `Clause`, `FiniteUnification.Equation`, `FiniteUnification.FactorsThrough`,
`FiniteUnification.Principal`, `FiniteUnification.Solves`, `GroundSemantics.relabelClause`,
`GroundSemantics.relabelItem`, `Item`, `Item.literal`, `Item.rename`, `Item.subst`, `Item.vars`,
`Literal`, `Literal.symbol`, `Sign`, `Sign.flip`, `Sign.neg`, `Sign.pos`, `Term`, `Term.subst`,
`Term.symbol`, `Term.var`, `Term.vars`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification CategoryTheory Contraction.Logic
open Function (Embedding)
open scoped ENNReal

universe u

namespace CfgCodes

section OneSymbol

variable {Sym : Type u} (nil : Sym)

/-- The clause with `n` literals of the encoder of `{a}` with the sign `s` (Paper III at main
58454a2a, Section 8, before Theorem 8.7): `[a^∓(y₁), …, a^∓(yₙ), b⁺(c_n(y))]`, with the
variables `y_j = v j`. -/
def encFamily (b a : Sym) (s : Sign) {n : ℕ} (v : Fin n → ℕ) : Fin n ⊕ Unit → Item Sym :=
  Sum.elim (fun j => .literal ⟨s.flip, a, .var (v j)⟩)
    fun _ => .literal ⟨.pos, b, singleCode nil fun j => .var (v j)⟩

/-- The clause with `n` literals of the averaged decoder of `{a}` with the sign `s`:
`[b⁻(c_n(y)), a^±(y₁), …, a^±(yₙ)]`, with the variables `y_j = v j`. -/
def adecFamily (b a : Sym) (s : Sign) {n : ℕ} (v : Fin n → ℕ) : Fin n ⊕ Unit → Item Sym :=
  Sum.elim (fun j => .literal ⟨s, a, .var (v j)⟩)
    fun _ => .literal ⟨.neg, b, singleCode nil fun j => .var (v j)⟩

/-- Renaming the variables of an encoder clause injectively keeps its configuration. -/
theorem ofFamily_encFamily_comp (b a : Sym) (s : Sign) {n : ℕ} (v : Fin n → ℕ) {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    Configuration.ofFamily (encFamily nil b a s fun j => f (v j)) =
      Configuration.ofFamily (encFamily nil b a s v) := by
  rw [← ofFamily_rename_injective hf (encFamily nil b a s v)]
  congr 1
  funext x
  rcases x with j | ⟨⟩
  · rfl
  · show _ = Item.literal ⟨.pos, b, (singleCode nil fun j => .var (v j)).subst fun y => .var (f y)⟩
    rw [subst_singleCode]
    rfl

/-- Renaming the variables of a decoder clause injectively keeps its configuration. -/
theorem ofFamily_adecFamily_comp (b a : Sym) (s : Sign) {n : ℕ} (v : Fin n → ℕ) {f : ℕ → ℕ}
    (hf : Function.Injective f) :
    Configuration.ofFamily (adecFamily nil b a s fun j => f (v j)) =
      Configuration.ofFamily (adecFamily nil b a s v) := by
  rw [← ofFamily_rename_injective hf (adecFamily nil b a s v)]
  congr 1
  funext x
  rcases x with j | ⟨⟩
  · rfl
  · show _ = Item.literal ⟨.neg, b, (singleCode nil fun j => .var (v j)).subst fun y => .var (f y)⟩
    rw [subst_singleCode]
    rfl

/-- Relabelling an encoder clause relabels `b` and `a`. -/
theorem relabel_encFamily (ρ : Sym → Sym) (b a : Sym) (s : Sign) {n : ℕ} (v : Fin n → ℕ) :
    (Configuration.ofFamily (encFamily nil b a s v)).relabel ρ =
      Configuration.ofFamily (encFamily nil (ρ b) (ρ a) s v) := by
  rw [Configuration.relabel_ofFamily]
  congr 1
  funext x
  rcases x with j | ⟨⟩ <;> rfl

/-- Relabelling a decoder clause relabels `b` and `a`. -/
theorem relabel_adecFamily (ρ : Sym → Sym) (b a : Sym) (s : Sign) {n : ℕ} (v : Fin n → ℕ) :
    (Configuration.ofFamily (adecFamily nil b a s v)).relabel ρ =
      Configuration.ofFamily (adecFamily nil (ρ b) (ρ a) s v) := by
  rw [Configuration.relabel_ofFamily]
  congr 1
  funext x
  rcases x with j | ⟨⟩ <;> rfl

/-- The variables of an encoder clause are the `v j`. -/
theorem fVarOf_encFamily {b a : Sym} {s : Sign} {n : ℕ} {v : Fin n → ℕ} {x : ℕ}
    (h : Configuration.FVarOf x (encFamily nil b a s v)) : x ∈ Set.range v := by
  obtain ⟨i, hi⟩ := h
  rcases i with j | ⟨⟩
  · simp only [encFamily, Sum.elim_inl, Item.vars, Term.vars, List.mem_singleton] at hi
    exact ⟨j, hi.symm⟩
  · simp only [encFamily, Sum.elim_inr, Item.vars] at hi
    obtain ⟨j, hj⟩ := (mem_vars_singleCode nil).1 hi
    simp only [Term.vars, List.mem_singleton] at hj
    exact ⟨j, hj.symm⟩

/-- The variables of a decoder clause are the `v j`. -/
theorem fVarOf_adecFamily {b a : Sym} {s : Sign} {n : ℕ} {v : Fin n → ℕ} {x : ℕ}
    (h : Configuration.FVarOf x (adecFamily nil b a s v)) : x ∈ Set.range v := by
  obtain ⟨i, hi⟩ := h
  rcases i with j | ⟨⟩
  · simp only [adecFamily, Sum.elim_inl, Item.vars, Term.vars, List.mem_singleton] at hi
    exact ⟨j, hi.symm⟩
  · simp only [adecFamily, Sum.elim_inr, Item.vars] at hi
    obtain ⟨j, hj⟩ := (mem_vars_singleCode nil).1 hi
    simp only [Term.vars, List.mem_singleton] at hj
    exact ⟨j, hj.symm⟩

/-- **Step 7 (a), one configuration**: an encoder clause with `n` literals against a decoder
clause with `m` literals, the decoder on a copy `a'` of `a`, gives on `b` the `n` wires
`W = [a^∓(y), a'^±(y)]` when `n = m`, and nothing otherwise. -/
theorem expectCount_enc_mul_adec {b a a' : Sym} (s : Sign) (hab : a ≠ b) (ha'b : a' ≠ b)
    (n m : ℕ) :
    expectCount {b} (Configuration.ofFamily (encFamily nil b a s fun j : Fin n => (j : ℕ)) *
        Configuration.ofFamily (adecFamily nil b a' s fun j : Fin m => (j : ℕ))) =
      if n = m then Finsupp.single (CfgWires.wireConfiguration s a a' ^ n) 1 else 0 := by
  classical
  have hshift := ofFamily_adecFamily_comp nil b a' s (fun j : Fin m => (j : ℕ))
    (f := fun x => n + x) fun x y h => by simpa using h
  have hap : ∀ x, Configuration.FVarOf x (encFamily nil b a s fun j : Fin n => (j : ℕ)) →
      ¬Configuration.FVarOf x (adecFamily nil b a' s fun j : Fin m => n + (j : ℕ)) := by
    intro x hx hx'
    obtain ⟨j, rfl⟩ := fVarOf_encFamily nil hx
    obtain ⟨j', hj'⟩ := fVarOf_adecFamily nil hx'
    simp only at hj'
    have := j.isLt
    omega
  rw [← hshift, ← Configuration.ofFamily_sum_elim hap]
  have hf : ∀ j : Fin n, ¬IsLiteralOn {b} (Item.literal ⟨s.flip, a, .var j⟩) := fun _ => hab
  have hg : ∀ j : Fin m, ¬IsLiteralOn {b} (Item.literal ⟨s, a', .var (n + j)⟩) := fun _ => ha'b
  split_ifs with hnm
  · subst hnm
    have hθ := principal_singleCode nil (fun j : Fin n => (.var j : Term Sym))
      (v := fun j : Fin n => n + (j : ℕ)) (fun x y h => Fin.ext (by simpa using h))
      (fun i x hx ⟨j, hj⟩ => by
        simp only [Term.vars, List.mem_singleton] at hx
        simp only at hj
        have := i.isLt
        omega)
    refine (expectCount_linkFamily (f := fun j : Fin n => Item.literal ⟨s.flip, a, .var j⟩)
      (g := fun j : Fin n => Item.literal ⟨s, a', .var (n + j)⟩) hf hg hθ).trans ?_
    congr 1
    rw [CfgWires.wireConfiguration_eq_gadget,
      ← CfgWires.ofFamily_gadgets (fun _ _ => rfl) (fun _ => rfl) s a 0 n]
    congr 1
    funext x
    rcases x with j | j
    · show Item.literal ⟨s.flip, a, CfgWires.unifier _ _ _ j⟩ = _
      rw [CfgWires.unifier_apply_of_not_mem _ fun ⟨j', hj'⟩ => by
        have := j.isLt
        simp only at hj'
        omega]
      simp [CfgWires.gadgets]
    · show Item.literal ⟨s, a', CfgWires.unifier _ _ _ (n + j)⟩ = _
      rw [CfgWires.unifier_apply (t := fun j : Fin n => (.var j : Term Sym))
        (v := fun j : Fin n => n + (j : ℕ)) (fun x y h => Fin.ext (by simpa using h)) _ j]
      simp [CfgWires.gadgets]
  · exact expectCount_linkFamily_eq_zero hf hg fun ρ h => hnm (eq_of_subst_singleCode_eq nil h)

/-- **Step 7 (b), one configuration**: a decoder clause with `n` literals against an encoder
clause with `m` literals, the encoder on a copy `b'` of `b`, gives on `a` one configuration
`[b⁻(c_n(y)), b'⁺(c_m(y β⁻¹))]` for each bijection `β`, so none unless `n = m`. -/
theorem expectCount_adec_mul_enc {b b' a : Sym} (s : Sign) (hab : a ≠ b) (hab' : a ≠ b')
    (n m : ℕ) :
    expectCount {a} (Configuration.ofFamily (adecFamily nil b a s fun j : Fin n => (j : ℕ)) *
        Configuration.ofFamily (encFamily nil b' a s fun j : Fin m => (j : ℕ))) =
      ∑ β : Fin n ≃ Fin m, Finsupp.single (Configuration.mk
        [.literal ⟨.neg, b, singleCode nil fun j : Fin n => .var j⟩,
          .literal ⟨.pos, b', singleCode nil fun j : Fin m => .var (β.symm j)⟩]) 1 := by
  classical
  have hshift := ofFamily_encFamily_comp nil b' a s (fun j : Fin m => (j : ℕ))
    (f := fun x => n + x) fun x y h => by simpa using h
  have hap : ∀ x, Configuration.FVarOf x (adecFamily nil b a s fun j : Fin n => (j : ℕ)) →
      ¬Configuration.FVarOf x (encFamily nil b' a s fun j : Fin m => n + (j : ℕ)) := by
    intro x hx hx'
    obtain ⟨j, rfl⟩ := fVarOf_adecFamily nil hx
    obtain ⟨j', hj'⟩ := fVarOf_encFamily nil hx'
    simp only at hj'
    have := j.isLt
    omega
  rw [← hshift, ← Configuration.ofFamily_sum_elim hap]
  let g : Unit ⊕ Unit → Item Sym :=
    Sum.elim (fun _ => .literal ⟨.neg, b, singleCode nil fun j : Fin n => .var j⟩)
      fun _ => .literal ⟨.pos, b', singleCode nil fun j : Fin m => .var (n + j)⟩
  let e : (Fin n ⊕ Unit) ⊕ (Fin m ⊕ Unit) ≃ (Fin n ⊕ (Unit ⊕ Unit)) ⊕ Fin m :=
    { toFun := fun x => match x with
        | .inl (.inl i) => .inl (.inl i)
        | .inl (.inr u) => .inl (.inr (.inl u))
        | .inr (.inl j) => .inr j
        | .inr (.inr u) => .inl (.inr (.inr u))
      invFun := fun x => match x with
        | .inl (.inl i) => .inl (.inl i)
        | .inl (.inr (.inl u)) => .inl (.inr u)
        | .inl (.inr (.inr u)) => .inr (.inr u)
        | .inr j => .inr (.inl j)
      left_inv := by rintro ((i | u) | (j | u)) <;> rfl
      right_inv := by rintro ((i | u | u) | j) <;> rfl }
  have hfam : Configuration.ofFamily (Sum.elim (adecFamily nil b a s fun j : Fin n => (j : ℕ))
      (encFamily nil b' a s fun j : Fin m => n + (j : ℕ))) =
      Configuration.ofFamily (CfgWires.family s a (fun i : Fin n => (.var i : Term Sym)) g
        fun j : Fin m => n + (j : ℕ)) := by
    refine Eq.trans ?_ (Configuration.ofFamily_comp_equiv e _)
    congr 1
    funext x
    rcases x with ((i | u) | (j | u)) <;> rfl
  have hg : ∀ p, ¬IsLiteralOn {a} (g p) := by
    rintro (u | u)
    · exact fun h => hab (Set.mem_singleton_iff.1 h).symm
    · exact fun h => hab' (Set.mem_singleton_iff.1 h).symm
  rw [hfam, CfgWires.expectCount_family hg (fun x y h => Fin.ext (by simpa using h))
    (fun i x hx ⟨j, hj⟩ => by
      simp only [Term.vars, List.mem_singleton] at hx
      simp only at hj
      have := i.isLt
      omega)]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  rw [← ofFamily_pair]
  congr 1
  funext p
  rcases p with u | u
  · show Item.literal ⟨.neg, b, (singleCode nil fun j : Fin n => (.var j : Term Sym)).subst _⟩ = _
    rw [subst_singleCode]
    congr 3
    funext j
    exact CfgWires.unifier_apply_of_not_mem _ fun ⟨j', hj'⟩ => by
      simp only at hj'
      have := j.isLt
      omega
  · show Item.literal
      ⟨.pos, b', (singleCode nil fun j : Fin m => (.var (n + j) : Term Sym)).subst _⟩ = _
    rw [subst_singleCode]
    congr 3
    funext j
    exact CfgWires.unifier_apply (t := fun j : Fin n => (.var j : Term Sym))
      (v := fun j : Fin m => n + (j : ℕ)) (fun x y h => Fin.ext (by simpa using h)) β j

/-! ### The series and the morphisms -/

/-- **The encoder** of `{a}` with the sign `s` (Paper III at main 58454a2a, Section 8, before
Theorem 8.7): `enc = ∑_n [a^∓(y_j) : j ≤ n, b⁺(c_n(y))]`, read in `Sym`. -/
noncomputable def encSeries (b a : Sym) (s : Sign) : CfgSeries Sym :=
  ∑' n : ℕ, CfgSeries.single
    (Configuration.ofFamily (encFamily nil b a s fun j : Fin n => (j : ℕ))) 1

/-- **The averaged decoder** of `{a}` with the sign `s`:
`adec = ∑_n (1/n!) [b⁻(c_n(y)), a^±(y_j) : j ≤ n]`, read in `Sym`. -/
noncomputable def adecSeries (b a : Sym) (s : Sign) : CfgSeries Sym :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ • CfgSeries.single
    (Configuration.ofFamily (adecFamily nil b a s fun j : Fin n => (j : ℕ))) 1

/-- **The symmetriser** for one symbol (Definition 7.9):
`symm = ∑_n (1/n!) ∑_ξ [b⁻(c_n(y)), b'⁺(c_n(y ξ))]`, read in `Sym` with the codomain on the copy
`b'` of `b`, with `(y ξ)_j = y_{ξ(j)}`. -/
noncomputable def symmSeries (b b' : Sym) : CfgSeries Sym :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ • ∑ ξ : Equiv.Perm (Fin n), CfgSeries.single
    (Configuration.mk [.literal ⟨.neg, b, singleCode nil fun j : Fin n => .var j⟩,
      .literal ⟨.pos, b', singleCode nil fun j : Fin n => .var (ξ j)⟩]) 1

/-- `{a}` and `{b}` have no common symbol when `a ≠ b`. -/
theorem disjoint_single_positive {a b : Sym} {s : Sign} (hab : a ≠ b) :
    Disjoint (Interface.single a s).symbols (InterfaceCfg.positive b).symbols :=
  Finset.disjoint_singleton.2 hab

/-- The encoder lies on `{a}* ⊗ {b}`. -/
theorem liesOn_encSeries {b a : Sym} (s : Sign) :
    (CfgSeries.toSeries (encSeries nil b a s)).LiesOn
      ((Interface.single a s).dual.signed ∪ (InterfaceCfg.positive b).signed) := by
  intro E hE p hp
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hE
  have hE' : E = _ := eq_of_smul_single_ne_zero (w := 1) (by rwa [one_smul])
  subst hE'
  rw [Configuration.heads_ofFamily] at hp
  obtain ⟨x, hx⟩ := hp
  rcases x with j | ⟨⟩
  · simp only [encFamily, Sum.elim_inl, Item.head, Option.some.injEq] at hx
    subst hx
    exact .inl ⟨Finset.mem_singleton_self a, rfl⟩
  · simp only [encFamily, Sum.elim_inr, Item.head, Option.some.injEq] at hx
    subst hx
    exact .inr ⟨Finset.mem_singleton_self b, rfl⟩

/-- The averaged decoder lies on `{b}* ⊗ {a}`. -/
theorem liesOn_adecSeries {b a : Sym} (s : Sign) :
    (CfgSeries.toSeries (adecSeries nil b a s)).LiesOn
      ((InterfaceCfg.positive b).dual.signed ∪ (Interface.single a s).signed) := by
  intro E hE p hp
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hE
  have hE' := eq_of_smul_single_ne_zero hn
  subst hE'
  rw [Configuration.heads_ofFamily] at hp
  obtain ⟨x, hx⟩ := hp
  rcases x with j | ⟨⟩
  · simp only [adecFamily, Sum.elim_inl, Item.head, Option.some.injEq] at hx
    subst hx
    exact .inr ⟨Finset.mem_singleton_self a, rfl⟩
  · simp only [adecFamily, Sum.elim_inr, Item.head, Option.some.injEq] at hx
    subst hx
    exact .inl ⟨Finset.mem_singleton_self b, rfl⟩

/-- **The encoder** `enc(R) : R → {b}` of `R = {a}` with the sign `s` (Paper III at main
58454a2a, Section 8, before Theorem 8.7). -/
noncomputable def encSingle (b a : Sym) (s : Sign) (hab : a ≠ b) :
    InterfaceCfg.of (Interface.single a s) ⟶ InterfaceCfg.of (InterfaceCfg.positive b) :=
  (InterfaceCfg.homEquiv _ _ (disjoint_single_positive hab)).symm
    ⟨encSeries nil b a s, liesOn_encSeries nil s⟩

/-- **The averaged decoder** `adec(R) : {b} → R` of `R = {a}` with the sign `s`. -/
noncomputable def adecSingle (b a : Sym) (s : Sign) (hab : a ≠ b) :
    InterfaceCfg.of (InterfaceCfg.positive b) ⟶ InterfaceCfg.of (Interface.single a s) :=
  (InterfaceCfg.homEquiv _ _ (disjoint_single_positive hab).symm).symm
    ⟨adecSeries nil b a s, liesOn_adecSeries nil s⟩

/-- Read along the symbols themselves, the encoder is `encSeries`. -/
theorem toSym_encSingle (b a : Sym) (s : Sign) (hab : a ≠ b) :
    InterfaceCfg.toSym (Interface.place _ _ (disjoint_single_positive hab))
      (encSingle nil b a s hab) = encSeries nil b a s :=
  congrArg Subtype.val ((InterfaceCfg.homEquiv _ _ _).apply_symm_apply _)

/-- Read along the symbols themselves, the averaged decoder is `adecSeries`. -/
theorem toSym_adecSingle (b a : Sym) (s : Sign) (hab : a ≠ b) :
    InterfaceCfg.toSym (Interface.place _ _ (disjoint_single_positive hab).symm)
      (adecSingle nil b a s hab) = adecSeries nil b a s :=
  congrArg Subtype.val ((InterfaceCfg.homEquiv _ _ _).apply_symm_apply _)

/-- The placement of `{a} ⊕ {a}` with the second copy on `a'`. -/
def copyPlacement (a a' : Sym) (h : a' ≠ a) :
    (InterfaceCfg.positive a).symbols ⊕ (InterfaceCfg.positive a).symbols ↪ Sym :=
  sumElimEmbedding (Embedding.subtype _) ((InterfaceCfg.positive a).placeAt rfl a')
    fun x _ hx => h (hx.symm.trans (Finset.mem_singleton.1 x.2))

/-- Two copies of `a` differ by a transposition. -/
theorem copyPlacement_eq_trans [DecidableEq Sym] {a a₀ a' : Sym} (h₀ : a₀ ≠ a) (h : a' ≠ a) :
    copyPlacement a a' h = (copyPlacement a a₀ h₀).trans (Equiv.swap a₀ a').toEmbedding :=
  DFunLike.ext _ _ fun x => by
    rcases x with x | x
    · show (x : Sym) = Equiv.swap a₀ a' x
      rw [Finset.mem_singleton.1 x.2, Equiv.swap_apply_of_ne_of_ne h₀.symm h.symm]
    · exact (Equiv.swap_apply_left a₀ a').symm

/-- The symmetriser lies on `{b}* ⊗ {b}` with the codomain on the copy `b'`. -/
theorem liesOn_symmSeries {b b' : Sym} (h : b' ≠ b) :
    (CfgSeries.toSeries (symmSeries nil b b')).LiesOn
      (CalculusProg.homHeads (R := Interface.toProg (InterfaceCfg.positive b))
        (S := Interface.toProg (InterfaceCfg.positive b)) (copyPlacement b b' h)) := by
  intro E hE p hp
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hE
  rw [CfgSeries.smul_apply, CfgSeries.sum_apply] at hn
  obtain ⟨ξ, -, hξ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  have hE' := eq_of_single_ne_zero hξ
  subst hE'
  rw [Configuration.heads_mk] at hp
  obtain ⟨y, hy, hhead⟩ := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · simp only [Item.head, Option.some.injEq] at hhead
    subst hhead
    exact ⟨.inl ⟨b, Finset.mem_singleton_self b⟩, rfl, rfl⟩
  · simp only [Item.head, Option.some.injEq] at hhead
    subst hhead
    exact ⟨.inr ⟨b, Finset.mem_singleton_self b⟩, rfl, rfl⟩

/-- **The symmetriser** `symm(R) : {b} → {b}` for `R` with one symbol (Paper III at main
58454a2a, Definition 7.9, LOG-095), a morphism of `Cfg`; read with its codomain on any copy `b'`
of `b`, it is `symmSeries nil b b'` (`toSym_symmSingle`). -/
noncomputable def symmSingle [Nontrivial Sym] (b : Sym) :
    InterfaceCfg.of (InterfaceCfg.positive b) ⟶ InterfaceCfg.of (InterfaceCfg.positive b) :=
  InterfaceCfg.ofSym (copyPlacement b (exists_ne b).choose (exists_ne b).choose_spec)
    (symmSeries nil b (exists_ne b).choose) (liesOn_symmSeries nil (exists_ne b).choose_spec)

/-- Relabelling the symmetriser relabels `b` and `b'`. -/
theorem relabel_symmSeries (ρ : Sym → Sym) (b b' : Sym) :
    CfgSeries.relabel ρ (symmSeries nil b b') = symmSeries nil (ρ b) (ρ b') := by
  unfold CfgSeries.relabel symmSeries
  rw [CfgSeries.pushforward_tsum]
  refine tsum_congr fun n => ?_
  rw [CfgSeries.pushforward_smul, pushforward_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [CfgSeries.pushforward_single, Configuration.relabel_mk]
  rfl

/-- **The symmetriser, read with its codomain on any copy `b'` of `b`**, is
`symmSeries nil b b'`. -/
theorem toSym_symmSingle [Nontrivial Sym] (b b' : Sym) (h : b' ≠ b) :
    InterfaceCfg.toSym (copyPlacement b b' h) (symmSingle nil b) = symmSeries nil b b' := by
  classical
  have h₀ : (exists_ne b).choose ≠ b := (exists_ne b).choose_spec
  rw [copyPlacement_eq_trans h₀ h, InterfaceCfg.toSym_trans, symmSingle, InterfaceCfg.toSym_ofSym,
    relabel_symmSeries]
  congr 1
  · exact Equiv.swap_apply_of_ne_of_ne h₀.symm h.symm
  · exact Equiv.swap_apply_left _ b'

/-- Relabelling the encoder relabels `b` and `a`. -/
theorem relabel_encSeries (ρ : Sym → Sym) (b a : Sym) (s : Sign) :
    CfgSeries.relabel ρ (encSeries nil b a s) = encSeries nil (ρ b) (ρ a) s := by
  have h := relabel_tsum_smul_single ρ (fun _ : ℕ => (1 : ℝ≥0∞))
    fun n => Configuration.ofFamily (encFamily nil b a s fun j : Fin n => (j : ℕ))
  simp only [one_smul] at h
  unfold encSeries
  rw [h]
  exact tsum_congr fun n => by rw [relabel_encFamily]

/-- Relabelling the averaged decoder relabels `b` and `a`. -/
theorem relabel_adecSeries (ρ : Sym → Sym) (b a : Sym) (s : Sign) :
    CfgSeries.relabel ρ (adecSeries nil b a s) = adecSeries nil (ρ b) (ρ a) s := by
  unfold adecSeries
  rw [relabel_tsum_smul_single]
  exact tsum_congr fun n => by rw [relabel_adecFamily]

/-- **Theorem 8.7 (2), first half, for `R = {a}`** (Paper III at main 58454a2a, LOG-132):
`adec(R) ∘ enc(R) = id_R`, that is `enc ≫ adec = 𝟙 R` in diagrammatic order. -/
theorem encSingle_comp_adecSingle [Infinite Sym] (b a : Sym) (s : Sign) (hab : a ≠ b) :
    encSingle nil b a s hab ≫ adecSingle nil b a s hab =
      𝟙 (InterfaceCfg.of (Interface.single a s)) := by
  classical
  obtain ⟨a', ha'⟩ := Infinite.exists_notMem_finset ({a, b} : Finset Sym)
  have ha'a : a' ≠ a := fun h => ha' (by simp [h])
  have ha'b : a' ≠ b := fun h => ha' (by simp [h])
  have hAB : ∀ x y, Embedding.subtype (· ∈ (Interface.single a s).symbols) x ≠
      Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) y := fun x y h =>
    hab ((Finset.mem_singleton.1 x.2).symm.trans (h.trans (Finset.mem_singleton.1 y.2)))
  have hAA' : ∀ x y, Embedding.subtype (· ∈ (Interface.single a s).symbols) x ≠
      (Interface.single a s).placeAt rfl a' y := fun x _ h =>
    ha'a (h.symm.trans (Finset.mem_singleton.1 x.2))
  have hBA' : ∀ x y, Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) x ≠
      (Interface.single a s).placeAt rfl a' y := fun x _ h =>
    ha'b (h.symm.trans (Finset.mem_singleton.1 x.2))
  apply InterfaceCfg.toSym_injective (sumElimEmbedding _ _ hAA')
  have henc : InterfaceCfg.toSym (sumElimEmbedding _ _ hAB) (encSingle nil b a s hab) =
      encSeries nil b a s := toSym_encSingle nil b a s hab
  have hadec : InterfaceCfg.toSym (sumElimEmbedding _ _ hBA') (adecSingle nil b a s hab) =
      adecSeries nil b a' s := by
    have hpl : sumElimEmbedding _ _ hBA' = (Interface.place _ _
        (disjoint_single_positive (s := s) hab).symm).trans (Equiv.swap a a').toEmbedding :=
      DFunLike.ext _ _ fun x => by
        rcases x with x | x
        · show (x : Sym) = Equiv.swap a a' x
          rw [Finset.mem_singleton.1 x.2, Equiv.swap_apply_of_ne_of_ne hab.symm ha'b.symm]
        · show a' = Equiv.swap a a' x
          rw [Finset.mem_singleton.1 x.2, Equiv.swap_apply_left]
    rw [hpl, InterfaceCfg.toSym_trans, toSym_adecSingle, relabel_adecSeries]
    congr 1
    · exact Equiv.swap_apply_of_ne_of_ne hab.symm ha'b.symm
    · exact Equiv.swap_apply_left a a'
  rw [InterfaceCfg.toSym_comp_at _ _ _ hAB hAA' hBA', henc, hadec, InterfaceCfg.toSym_id _ _ hAA',
    Interface.sum_single_symbols, Interface.range_subtype]
  show CfgSeries.expect ((({b} : Finset Sym)) : Set Sym) _ =
    CfgSeries.exp (CfgSeries.single (CfgWires.wireConfiguration s a a') 1)
  rw [Finset.coe_singleton, CfgSeries.exp_single]
  unfold encSeries adecSeries
  rw [CfgSeries.tsum_mul]
  simp_rw [CfgSeries.mul_tsum, CfgSeries.mul_smul', CfgSeries.single_mul_single, one_mul]
  rw [expect_tsum_tsum]
  refine tsum_congr fun n => ?_
  simp_rw [expectCount_enc_mul_adec nil s hab ha'b]
  rw [tsum_eq_single n fun m hm => by rw [ite_eq_right (Ne.symm hm), map_zero, smul_zero],
    ite_eq_left rfl, CfgSeries.ofCount_single, Nat.cast_one]

/-- **Theorem 8.7 (2), second half, for `R = {a}`** (Paper III at main 58454a2a, LOG-132):
`enc(R) ∘ adec(R) = symm(R)`, that is `adec ≫ enc = symm` in diagrammatic order. -/
theorem adecSingle_comp_encSingle [Infinite Sym] (b a : Sym) (s : Sign) (hab : a ≠ b) :
    adecSingle nil b a s hab ≫ encSingle nil b a s hab = symmSingle nil b := by
  classical
  obtain ⟨b', hb'⟩ := Infinite.exists_notMem_finset ({a, b} : Finset Sym)
  have hb'a : b' ≠ a := fun h => hb' (by simp [h])
  have hb'b : b' ≠ b := fun h => hb' (by simp [h])
  have hBA : ∀ x y, Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) x ≠
      Embedding.subtype (· ∈ (Interface.single a s).symbols) y := fun x y h =>
    hab ((Finset.mem_singleton.1 y.2).symm.trans (h.symm.trans (Finset.mem_singleton.1 x.2)))
  have hBB' : ∀ x y, Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) x ≠
      (InterfaceCfg.positive b).placeAt rfl b' y := fun x _ h =>
    hb'b (h.symm.trans (Finset.mem_singleton.1 x.2))
  have hAB' : ∀ x y, Embedding.subtype (· ∈ (Interface.single a s).symbols) x ≠
      (InterfaceCfg.positive b).placeAt rfl b' y := fun x _ h =>
    hb'a (h.symm.trans (Finset.mem_singleton.1 x.2))
  apply InterfaceCfg.toSym_injective (copyPlacement b b' hb'b)
  rw [toSym_symmSingle nil b b' hb'b]
  have hadec : InterfaceCfg.toSym (sumElimEmbedding _ _ hBA) (adecSingle nil b a s hab) =
      adecSeries nil b a s := toSym_adecSingle nil b a s hab
  have henc : InterfaceCfg.toSym (sumElimEmbedding _ _ hAB') (encSingle nil b a s hab) =
      encSeries nil b' a s := by
    have hpl : sumElimEmbedding _ _ hAB' = (Interface.place _ _
        (disjoint_single_positive (s := s) hab)).trans (Equiv.swap b b').toEmbedding :=
      DFunLike.ext _ _ fun x => by
        rcases x with x | x
        · show (x : Sym) = Equiv.swap b b' x
          rw [Finset.mem_singleton.1 x.2, Equiv.swap_apply_of_ne_of_ne hab hb'a.symm]
        · show b' = Equiv.swap b b' x
          rw [Finset.mem_singleton.1 x.2, Equiv.swap_apply_left]
    rw [hpl, InterfaceCfg.toSym_trans, toSym_encSingle, relabel_encSeries]
    congr 1
    · exact Equiv.swap_apply_left b b'
    · exact Equiv.swap_apply_of_ne_of_ne hab hb'a.symm
  refine (InterfaceCfg.toSym_comp_at _ _ _ hBA hBB' hAB' _ _).trans ?_
  rw [hadec, henc, Interface.range_subtype]
  show CfgSeries.expect ((({a} : Finset Sym)) : Set Sym) _ = _
  rw [Finset.coe_singleton]
  unfold adecSeries encSeries symmSeries
  rw [CfgSeries.tsum_mul, CfgSeries.expect_tsum]
  refine tsum_congr fun n => ?_
  rw [CfgSeries.smul_mul', CfgSeries.mul_tsum, CfgSeries.expect_smul, CfgSeries.expect_tsum]
  congr 1
  simp_rw [CfgSeries.single_mul_single, mul_one, CfgSeries.expect_single, one_smul,
    expectCount_adec_mul_enc nil s hab hb'a.symm, map_sum, CfgSeries.ofCount_single, Nat.cast_one]
  rw [tsum_eq_single n fun m hm => by
    have : IsEmpty (Fin n ≃ Fin m) :=
      ⟨fun β => hm (by simpa using (Fintype.card_congr β).symm)⟩
    simp]
  exact Fintype.sum_bijective Equiv.symm Equiv.symm_bijective _ _ fun β => rfl

end OneSymbol

/-! ## The interface with no symbol -/

section NoSymbol

variable {Sym : Type u} (nil : Sym)

/-- The literal `b⁻ := b⁻(nil)`, that is `b⁻(lst())`, with `lst() = nil`. -/
def minusItem (b : Sym) : Item Sym :=
  .literal ⟨.neg, b, .symbol nil⟩

/-- **The encoder** `enc(∅) = [b⁺(lst())] : ∅ → {b}` (Paper III at main 58454a2a, Section 8,
before Theorem 8.7), with `lst() = nil`. -/
noncomputable def encEmpty (b : Sym) :
    (InterfaceCfg.empty : InterfaceCfg Sym) ⟶ InterfaceCfg.of (InterfaceCfg.positive b) :=
  (InterfaceCfg.homEquiv _ _ (Interface.disjoint_empty_left _)).symm
    ⟨CfgSeries.single (InterfaceCfg.plusConfiguration b nil) 1,
      InterfaceCfg.liesOn_plus b nil fun _ hE => ⟨[InterfaceCfg.plusItem b nil],
        eq_of_single_ne_zero hE, fun _ hx => List.mem_singleton.1 hx⟩⟩

/-- **The averaged decoder** `adec(∅) = [b⁻(lst())] : {b} → ∅`, of weight `1/|G_()| = 1`. -/
noncomputable def adecEmpty (b : Sym) :
    InterfaceCfg.of (InterfaceCfg.positive b) ⟶ (InterfaceCfg.empty : InterfaceCfg Sym) :=
  (InterfaceCfg.homEquiv _ _ (Interface.disjoint_empty_right _)).symm
    ⟨CfgSeries.single (Configuration.mk [minusItem nil b]) 1, fun E hE p hp => by
      rw [eq_of_single_ne_zero hE, Configuration.heads_mk] at hp
      obtain ⟨y, hy, hhead⟩ := hp
      rw [List.mem_singleton] at hy
      subst hy
      simp only [minusItem, Item.head, Option.some.injEq] at hhead
      subst hhead
      exact Or.inl ⟨Finset.mem_singleton_self b, rfl⟩⟩

/-- Read along the symbols themselves, `enc(∅)` is `[b⁺]`. -/
theorem toSym_encEmpty (b : Sym) :
    InterfaceCfg.toSym
        (Interface.place _ _ (Interface.disjoint_empty_left (InterfaceCfg.positive b)))
        (encEmpty nil b) =
      CfgSeries.single (InterfaceCfg.plusConfiguration b nil) 1 :=
  congrArg Subtype.val ((InterfaceCfg.homEquiv _ _ _).apply_symm_apply _)

/-- Read along the symbols themselves, `adec(∅)` is `[b⁻]`. -/
theorem toSym_adecEmpty (b : Sym) :
    InterfaceCfg.toSym
        (Interface.place _ _ (Interface.disjoint_empty_right (InterfaceCfg.positive b)))
        (adecEmpty nil b) =
      CfgSeries.single (Configuration.mk [minusItem nil b]) 1 :=
  congrArg Subtype.val ((InterfaceCfg.homEquiv _ _ _).apply_symm_apply _)

/-- The configuration `[b⁻, b'⁺]` of the symmetriser of `∅`. -/
abbrev symmEmptyConfiguration (b b' : Sym) : Configuration Sym :=
  Configuration.mk [minusItem nil b, InterfaceCfg.plusItem b' nil]

/-- `[b⁻, b'⁺]` lies on `{b}* ⊗ {b}` with the codomain on the copy `b'`. -/
theorem liesOn_symmEmpty {b b' : Sym} (h : b' ≠ b) :
    (CfgSeries.toSeries (CfgSeries.single (symmEmptyConfiguration nil b b') 1)).LiesOn
      (CalculusProg.homHeads (R := Interface.toProg (InterfaceCfg.positive b))
        (S := Interface.toProg (InterfaceCfg.positive b)) (copyPlacement b b' h)) := by
  intro E hE p hp
  rw [eq_of_single_ne_zero hE, Configuration.heads_mk] at hp
  obtain ⟨y, hy, hhead⟩ := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · simp only [minusItem, Item.head, Option.some.injEq] at hhead
    subst hhead
    exact ⟨.inl ⟨b, Finset.mem_singleton_self b⟩, rfl, rfl⟩
  · simp only [InterfaceCfg.plusItem, Item.head, Option.some.injEq] at hhead
    subst hhead
    exact ⟨.inr ⟨b, Finset.mem_singleton_self b⟩, rfl, rfl⟩

/-- **The symmetriser** `symm(∅) = [b⁻(lst()), b'⁺(lst())] : {b} → {b}` (Definition 7.9): one
size list, the empty one, and one bijection. -/
noncomputable def symmEmpty [Nontrivial Sym] (b : Sym) :
    InterfaceCfg.of (InterfaceCfg.positive b) ⟶ InterfaceCfg.of (InterfaceCfg.positive b) :=
  InterfaceCfg.ofSym (copyPlacement b (exists_ne b).choose (exists_ne b).choose_spec)
    (CfgSeries.single (symmEmptyConfiguration nil b (exists_ne b).choose) 1)
    (liesOn_symmEmpty nil (exists_ne b).choose_spec)

/-- **`symm(∅)`, read with its codomain on any copy `b'` of `b`**, is `[b⁻, b'⁺]`. -/
theorem toSym_symmEmpty [Nontrivial Sym] (b b' : Sym) (h : b' ≠ b) :
    InterfaceCfg.toSym (copyPlacement b b' h) (symmEmpty nil b) =
      CfgSeries.single (symmEmptyConfiguration nil b b') 1 := by
  classical
  have h₀ : (exists_ne b).choose ≠ b := (exists_ne b).choose_spec
  rw [copyPlacement_eq_trans h₀ h, InterfaceCfg.toSym_trans, symmEmpty, InterfaceCfg.toSym_ofSym]
  unfold CfgSeries.relabel
  rw [CfgSeries.pushforward_single, Configuration.relabel_mk]
  show CfgSeries.single (Configuration.mk [minusItem nil (Equiv.swap (exists_ne b).choose b' b),
    InterfaceCfg.plusItem (Equiv.swap (exists_ne b).choose b' (exists_ne b).choose) nil]) 1 = _
  rw [Equiv.swap_apply_of_ne_of_ne h₀.symm h.symm, Equiv.swap_apply_left]

/-- **Theorem 8.7 (2), first half, for `R = ∅`** (Paper III at main 58454a2a, LOG-132):
`adec(∅) ∘ enc(∅) = id_∅`. -/
theorem encEmpty_comp_adecEmpty (b : Sym) :
    encEmpty nil b ≫ adecEmpty nil b = 𝟙 (InterfaceCfg.empty : InterfaceCfg Sym) := by
  have : IsEmpty (InterfaceCfg.empty : InterfaceCfg Sym).symbols :=
    ⟨fun x => Finset.notMem_empty _ x.2⟩
  apply InterfaceCfg.toSym_injective (Interface.place _ _ InterfaceProg.disjoint_empty_empty)
  refine Eq.trans ?_ (InterfaceCfg.toSym_id (InterfaceCfg.empty : InterfaceCfg Sym)
    (Embedding.subtype _) fun x => isEmptyElim x).symm
  rw [Fintype.sum_empty, CfgSeries.ofSeries_zero, CfgSeries.exp_zero, ← CfgSeries.single_one_one,
    InterfaceCfg.toSym_comp (Interface.disjoint_empty_left _) InterfaceProg.disjoint_empty_empty
      (Interface.disjoint_empty_right _), toSym_encEmpty, toSym_adecEmpty,
    CfgSeries.single_mul_single, mul_one,
    mk_mul_mk_of_vars_eq_nil (x := InterfaceCfg.plusItem b nil) rfl]
  show CfgSeries.expect ((({b} : Finset Sym)) : Set Sym) _ = _
  rw [Finset.coe_singleton, CfgSeries.expect_single, one_smul]
  have hfam : Configuration.mk [InterfaceCfg.plusItem b nil, minusItem nil b] =
      Configuration.ofFamily (linkFamily b (Empty.elim : Empty → Item Sym) (.symbol nil)
        (Empty.elim : Empty → Item Sym) (.symbol nil)) := by
    rw [Configuration.ofFamily, ← Configuration.ofMultiset_coe]
    rfl
  have hθ : Principal [((.symbol nil : Term Sym), (.symbol nil : Term Sym))] Term.var :=
    ⟨fun e he => by rw [List.mem_singleton] at he; subst he; rfl, fun ρ _ => ⟨ρ, fun _ => rfl⟩⟩
  rw [hfam, expectCount_linkFamily (fun i => i.elim) (fun i => i.elim) hθ,
    CfgSeries.ofCount_single, Nat.cast_one]
  congr 1

/-- **Theorem 8.7 (2), second half, for `R = ∅`** (Paper III at main 58454a2a, LOG-132):
`enc(∅) ∘ adec(∅) = symm(∅)`. -/
theorem adecEmpty_comp_encEmpty [Nontrivial Sym] (b : Sym) :
    adecEmpty nil b ≫ encEmpty nil b = symmEmpty nil b := by
  classical
  obtain ⟨b', hb'b⟩ := exists_ne b
  have hBE : ∀ x y, Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) x ≠
      Embedding.subtype (· ∈ (InterfaceCfg.empty : InterfaceCfg Sym).symbols) y :=
    fun _ y => absurd y.2 (Finset.notMem_empty _)
  have hBB' : ∀ x y, Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) x ≠
      (InterfaceCfg.positive b).placeAt rfl b' y := fun x _ h =>
    hb'b (h.symm.trans (Finset.mem_singleton.1 x.2))
  have hEB' : ∀ x y, Embedding.subtype (· ∈ (InterfaceCfg.empty : InterfaceCfg Sym).symbols) x ≠
      (InterfaceCfg.positive b).placeAt rfl b' y := fun x _ => absurd x.2 (Finset.notMem_empty _)
  apply InterfaceCfg.toSym_injective (copyPlacement b b' hb'b)
  have hadec : InterfaceCfg.toSym (sumElimEmbedding _ _ hBE) (adecEmpty nil b) =
      CfgSeries.single (Configuration.mk [minusItem nil b]) 1 := toSym_adecEmpty nil b
  have henc : InterfaceCfg.toSym (sumElimEmbedding _ _ hEB') (encEmpty nil b) =
      CfgSeries.single (InterfaceCfg.plusConfiguration b' nil) 1 := by
    have hpl : sumElimEmbedding _ _ hEB' = (Interface.place _ _
        (Interface.disjoint_empty_left (InterfaceCfg.positive b))).trans
          (Equiv.swap b b').toEmbedding :=
      DFunLike.ext _ _ fun x => by
        rcases x with x | x
        · exact absurd x.2 (Finset.notMem_empty _)
        · show b' = Equiv.swap b b' x
          rw [Finset.mem_singleton.1 x.2, Equiv.swap_apply_left]
    rw [hpl, InterfaceCfg.toSym_trans, toSym_encEmpty]
    unfold CfgSeries.relabel
    rw [CfgSeries.pushforward_single, Configuration.relabel_mk]
    show CfgSeries.single (Configuration.mk [InterfaceCfg.plusItem (Equiv.swap b b' b) nil]) 1 = _
    rw [Equiv.swap_apply_left]
  rw [toSym_symmEmpty nil b b' hb'b]
  refine (InterfaceCfg.toSym_comp_at _ _ _ hBE hBB' hEB' _ _).trans ?_
  rw [hadec, henc, Interface.range_subtype]
  show CfgSeries.expect (((∅ : Finset Sym)) : Set Sym) _ = _
  rw [Finset.coe_empty, CfgSeries.expect_empty, CfgSeries.single_mul_single, mul_one,
    mk_mul_mk_of_vars_eq_nil (x := minusItem nil b) rfl]

end NoSymbol

end CfgCodes

end Contraction.AtOne
