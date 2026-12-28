import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Packing
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Placements

/-!
# The decoder, the symmetriser and the packing in `Prog`, for one symbol

Paper III (Logic) at main 58454a2a: the decoder, the symmetriser and the packing of
Definition 7.9 (LOG-095) as morphisms of `Prog`, and Lemma 7.10 (LOG-096) (1), (2) and (3), for
`R = {a}` with the sign `s` (`Interface.single a s`), the interface `{b}` with the sign `+`
(`InterfaceCfg.positive b`), `a ≠ b`, and the interfaces `S` without `a` and `b`. Here `nil` is
the symbol of the empty list, and in diagrammatic order `f ≫ g` is the paper's `g ∘ f`.

* **Series.** The symmetriser is the packing of the decoder, `symm(R) = pk_R(dec(R))`, the
  remark after Definition 7.9 (`CfgCodes.packSeries_decSeries`). With (1) and (2) for series
  (`CfgCodes.execution_packSeries_add_decSeries`, `CfgCodes.packSeries_execution_decSeries`, in
  `Lists/AtOne/Cfg/Packing.lean`), it gives the series of the first sentence of (3):
  `dec(R) ∘ symm(R) = dec(R)` (`CfgCodes.execution_symmSeries_add_decSeries`) and
  `symm(R) ∘ symm(R) = symm(R)` (`CfgCodes.execution_symmSeries_add_symmSeries`), the second
  through the decoder of a symbol other than `b` and its copy.
* **Morphisms.** The decoder `dec(R) : {b} → R` (`CfgCodes.decProg`), the symmetriser
  `symm(R) : {b} → {b}` (`CfgCodes.symmProg`), read along any placement
  (`CfgCodes.toSym_decProg_at`, `CfgCodes.toSym_symmProg`), and the packing
  `pk_R(f) : S → {b}` of `f : S → R` (`CfgCodes.packProg`, `CfgCodes.toSym_packProg`), which
  has one output (`CfgCodes.oneOutput_packProg`), so lies in `Kc(S, {b})`.
* **Lemma 7.10.** (1) `dec(R) ∘ pk_R(f) = f` (`CfgCodes.packProg_comp_decProg`); (2)
  `pk_R(dec(R) ∘ h) = symm(R) ∘ h` for `h ∈ Kc(S, {b})`
  (`CfgCodes.packProg_comp_eq_comp_symmProg`); (3) `symm(R) ∘ symm(R) = symm(R)`,
  `dec(R) ∘ symm(R) = dec(R)` (`CfgCodes.symmProg_comp_symmProg`,
  `CfgCodes.symmProg_comp_decProg`), and the bijection `h ↦ dec(R) ∘ h` from the `h ∈ Kc(S, {b})`
  with `symm(R) ∘ h = h` onto `Prog(S, R)`, with the inverse `pk_R` (`CfgCodes.packEquiv`,
  `CfgCodes.packEquiv_apply`, `CfgCodes.packEquiv_symm_apply`). The
  composites of (2) and (3) are read with the middle interface `{b}` on a fresh copy of `b`, so
  `Sym` is infinite there.

Not here: Lemma 7.10 (4), which needs `Kc` closed under composition (Lemma 7.7 (1)); `R = {b}`,
as `a ≠ b` here; the interfaces `R` with two or more symbols; and the interfaces `S` with `a` or
`b`. The interface `R` with no symbol is in `Lists/AtOne/Cfg/PackingEmpty.lean`.

Package declarations used: `Logic.Prog.homSign`, `Logic.Prog.ports` (from
`ExecutionRules/Category.lean`); `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`);
`mem_heads_of_mem_out`, `not_mem_offList`, `offList` (from `Lists/AtOne/Cappings.lean`);
`CfgCodes.eq_of_single_ne_zero`, `CfgCodes.singleCode` (from `Lists/AtOne/Cfg/Codes.lean`);
`CfgCodes.copyPlacement`, `CfgCodes.disjoint_single_positive`, `CfgCodes.liesOn_symmSeries`,
`CfgCodes.relabel_symmSeries`, `CfgCodes.symmSeries` (from `Lists/AtOne/Cfg/Encoders.lean`);
`InterfaceCfg.OneOutput`, `InterfaceCfg.positive`, `InterfaceProg.of` (from
`Lists/AtOne/Cfg/Interfaces.lean`); `CfgCodes.argsAt`, `CfgCodes.argsAt_eq_nil`,
`CfgCodes.decClause`, `CfgCodes.decSeries`, `CfgCodes.execution_packSeries_add_decSeries`,
`CfgCodes.literalsOn_map_rename`, `CfgCodes.pack`, `CfgCodes.packFun`, `CfgCodes.packItem`,
`CfgCodes.packList`, `CfgCodes.packList_append_ofFn`, `CfgCodes.packSeries`,
`CfgCodes.packSeries_execution_decSeries`, `CfgCodes.pack_mk` (from `Lists/AtOne/Cfg/Packing.lean`);
`Interface.placeAt`, `Interface.single` (from `Lists/AtOne/Cfg/Placements.lean`); `CfgSeries`,
`CfgSeries.exists_of_tsum_ne_zero`, `CfgSeries.pushforward`, `CfgSeries.pushforward_apply`,
`CfgSeries.pushforward_single`, `CfgSeries.pushforward_tsum`, `CfgSeries.single`,
`CfgSeries.single_apply_of_ne`, `CfgSeries.single_apply_self`, `CfgSeries.smul_apply`,
`CfgSeries.sum_apply`, `CfgSeries.toSeries`, `CfgSeries.tsum_apply` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.relabel` (from `Lists/AtOne/Cfg/Relabelling.lean`);
`Series.map`, `Series.map_equiv`, `Series.single_apply_ne_zero_iff`, `isOn`, `literalsOn` (from
`Lists/AtOne/Identity.lean`); `CalculusProg`, `CalculusProg.homHeads`, `CalculusProg.toSym_liesOn`
(from `Lists/AtOne/Prog/Calculus.lean`); `Interface`, `Interface.dual`, `Interface.place`,
`Interface.range_subtype`, `Interface.sign`, `Interface.signed`, `Interface.symbols`,
`Interface.toProg`, `InterfaceProg`, `InterfaceProg.homEquiv`, `InterfaceProg.toSym`,
`InterfaceProg.toSym_comp` (from `Lists/AtOne/Prog/Interfaces.lean`); `InterfaceProg.hom_ext_at`,
`InterfaceProg.ofSym`, `InterfaceProg.toSym_comp_at`, `InterfaceProg.toSym_ofSym`,
`InterfaceProg.toSym_trans` (from `Lists/AtOne/Prog/Placements.lean`); `SortedSeries`,
`sortedSubmonoid` (from `Lists/AtOne/Prog/Rules.lean`); `Series.relabel`, `Configuration.relabel`,
`Configuration.relabel_mk`, `Configuration.relabel_relabel_symm` (from
`Lists/AtOne/Relabelling.lean`); `Series.single` (from `Lists/AtOne/Scalars.lean`); `Series`,
`Series.LiesOn`, `Series.execution`, `Configuration.heads`, `Configuration.heads_mk`,
`Configuration.mk_out`, `Configuration.out`, `listHeads` (from `Lists/AtOne/Series.lean`);
`Configuration`, `Configuration.mk`, `Configuration.mk_eq_mk`, `Configuration.mk_perm`, `Variant`
(from `Lists/ConfigurationAlgebra/Configuration.lean`); `Item.head` (from
`Lists/ConfigurationAlgebra/Matching.lean`).

Core declarations used: `Clause`, `GroundSemantics.relabelClause`, `GroundSemantics.relabelItem`,
`Item`, `Item.literal`, `Item.rename`, `Item.term`, `Literal`, `Literal.arg`, `Literal.sign`,
`Literal.symbol`, `Sign`, `Sign.neg`, `Sign.pos`, `Term`, `Term.rename`, `Term.var`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification CategoryTheory Contraction.Logic
open Function (Embedding)
open scoped ENNReal

universe u

namespace CfgCodes

/-! ## Counting literals -/

section Counting

variable {Sym : Type u}

/-- The fixed list of a configuration has as many literals on `A` as any list of it. -/
theorem length_literalsOn_out (A : Set Sym) (K : Clause Sym) :
    (literalsOn A (Configuration.mk K).out).length = (literalsOn A K).length := by
  obtain ⟨σ, hσ⟩ := Configuration.mk_eq_mk.1 (Configuration.mk_out (Configuration.mk K))
  have h : (literalsOn A ((Configuration.mk K).out.map (Item.rename σ))).length =
      (literalsOn A K).length :=
    (hσ.filterMap _).length_eq
  rwa [literalsOn_map_rename, List.length_map] at h

/-- Relabelling a list by an injection keeps its number of literals on `A`, now on the image
of `A`. -/
theorem length_literalsOn_relabelClause {e : Sym → Sym} (he : Function.Injective e)
    (A : Set Sym) (K : Clause Sym) :
    (literalsOn (e '' A) (GroundSemantics.relabelClause e K)).length =
      (literalsOn A K).length := by
  classical
  induction K with
  | nil => rfl
  | cons x K ih =>
    cases x with
    | term t =>
      simpa [GroundSemantics.relabelClause, GroundSemantics.relabelItem, literalsOn] using ih
    | literal l =>
      by_cases hl : l.symbol ∈ A
      · have hl' : e l.symbol ∈ e '' A := Set.mem_image_of_mem e hl
        simp only [GroundSemantics.relabelClause, GroundSemantics.relabelItem, literalsOn,
          List.map_cons, List.filterMap_cons, hl, hl', ↓reduceDIte, List.length_cons] at ih ⊢
        rw [ih]
      · have hl' : e l.symbol ∉ e '' A := fun h => hl (he.mem_set_image.1 h)
        simp only [GroundSemantics.relabelClause, GroundSemantics.relabelItem, literalsOn,
          List.map_cons, List.filterMap_cons, hl, hl', ↓reduceDIte] at ih ⊢
        exact ih

/-- Relabelling a configuration by an injection keeps its number of literals on `A`, now on
the image of `A`. -/
theorem length_literalsOn_relabel {e : Sym → Sym} (he : Function.Injective e) (A : Set Sym)
    (E : Configuration Sym) :
    (literalsOn (e '' A) (E.relabel e).out).length = (literalsOn A E.out).length := by
  conv_lhs => rw [← Configuration.mk_out E]
  rw [Configuration.relabel_mk, length_literalsOn_out, length_literalsOn_relabelClause he]

/-- A list whose literals are off `b` has no literal on `b`. -/
theorem literalsOn_eq_nil {b : Sym} {K : Clause Sym}
    (hK : ∀ l, Item.literal l ∈ K → l.symbol ≠ b) : literalsOn ({b} : Set Sym) K = [] :=
  List.map_eq_nil_iff.1 (argsAt_eq_nil hK)

end Counting

/-! ## Relabelling -/

section Relabel

variable {Sym : Type u} (nil : Sym)

/-- Two distinct symbols can be sent to any two distinct symbols by a permutation. -/
theorem exists_perm_apply_apply {x y x' y' : Sym} (h : x ≠ y) (h' : x' ≠ y') :
    ∃ e : Equiv.Perm Sym, e x = x' ∧ e y = y' := by
  classical
  refine ⟨(Equiv.swap x x').trans (Equiv.swap (Equiv.swap x x' y) y'), ?_, ?_⟩
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    by_cases hy : y = x'
    · subst hy
      rw [Equiv.swap_apply_right]
      exact Equiv.swap_apply_of_ne_of_ne h.symm h'
    · rw [Equiv.swap_apply_of_ne_of_ne h.symm hy]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hy) h'
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]

/-- Along a map of the symbols, the image of a series is its relabelling under the product. -/
theorem _root_.Contraction.AtOne.Series.map_toSeries (ρ : Sym → Sym) (σ : CfgSeries Sym) :
    Series.map ρ (CfgSeries.toSeries σ) = CfgSeries.toSeries (CfgSeries.relabel ρ σ) := by
  funext D
  rw [CfgSeries.toSeries, CfgSeries.toSeries, CfgSeries.relabel, CfgSeries.pushforward_apply]
  rfl

/-- Relabelling the decoder relabels `b` and `a`. -/
theorem relabel_decSeries (ρ : Sym → Sym) (b a : Sym) (s : Sign) :
    CfgSeries.relabel ρ (decSeries nil b a s) = decSeries nil (ρ b) (ρ a) s := by
  unfold CfgSeries.relabel decSeries
  rw [CfgSeries.pushforward_tsum]
  refine tsum_congr fun n => ?_
  rw [CfgSeries.pushforward_single, Configuration.relabel_mk]
  congr 2
  simp only [decClause, GroundSemantics.relabelClause, List.map_cons, List.map_ofFn]
  rfl

/-- The one symbol of `{b}`, placed on `m`, has the image `{m}`. -/
theorem range_placeAt (b m : Sym) :
    Set.range ((InterfaceCfg.positive b).placeAt rfl m) = {m} :=
  Set.ext fun _ => ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨b, Finset.mem_singleton_self b⟩, h.symm⟩⟩

end Relabel

/-! ## The symmetriser is the packing of the decoder -/

section PackDecoder

variable {Sym : Type u} (nil : Sym)

/-- **The symmetriser is the packing of the decoder** (Paper III at main 58454a2a, the remark
after Definition 7.9, `symm(R) = pk_R(dec(R))`, for `R = {a}`): packing the decoder of `{a}`
into `b'` gives the symmetriser with its codomain on `b'`. -/
theorem packSeries_decSeries {a b : Sym} (b' : Sym) (s : Sign) (hab : a ≠ b) :
    packSeries nil a b' (CfgSeries.toSeries (decSeries nil b a s)) =
      CfgSeries.toSeries (symmSeries nil b b') := by
  funext D
  simp only [packSeries, decSeries, symmSeries, CfgSeries.toSeries, CfgSeries.tsum_apply,
    CfgSeries.smul_apply, CfgSeries.sum_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_single (Configuration.mk (decClause nil b a s n)) fun E hE => by
      rw [CfgSeries.single_apply_of_ne hE, zero_mul],
    CfgSeries.single_apply_self, one_mul, pack_mk]
  have hK : ∀ l, Item.literal l ∈ [(Item.literal ⟨.neg, b, singleCode nil fun j : Fin n =>
      .var j⟩ : Item Sym)] → l.symbol ≠ a := by
    intro l hl
    rw [List.mem_singleton] at hl
    cases hl
    exact hab.symm
  rw [show decClause nil b a s n = [(Item.literal ⟨.neg, b, singleCode nil fun j : Fin n =>
      .var j⟩ : Item Sym)] ++ List.ofFn fun j : Fin n => .literal ⟨s, a, .var j⟩ from rfl,
    packList_append_ofFn nil a b' s hK fun j : Fin n => (.var j : Term Sym)]
  simp only [packFun]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  show Series.single _ 1 D = Series.single _ 1 D
  rw [Configuration.mk_perm (List.Perm.swap _ _ [])]
  rfl

end PackDecoder

/-! ## The symmetriser and the decoder, for series -/

section SymmSeries

variable {Sym : Type u} (nil : Sym)

/-- The literals of a list on `A`, when its first item is a literal on `A`. -/
theorem literalsOn_cons_literal {A : Set Sym} (l : Literal Sym) (hl : l.symbol ∈ A)
    (K : Clause Sym) :
    literalsOn A (.literal l :: K) = (⟨l.symbol, hl⟩, l.arg) :: literalsOn A K := by
  classical
  simp only [literalsOn, List.filterMap_cons, hl, ↓reduceDIte]

/-- The literals of a list on `A`, when its first item is a literal off `A`. -/
theorem literalsOn_cons_of_not_mem {A : Set Sym} (l : Literal Sym) (hl : l.symbol ∉ A)
    (K : Clause Sym) : literalsOn A (.literal l :: K) = literalsOn A K := by
  classical
  simp only [literalsOn, List.filterMap_cons, hl, ↓reduceDIte]

/-- A clause of the symmetriser is `[b⁻(c_n(y)), b'⁺(c_n(y ξ))]`. -/
theorem exists_eq_of_symmSeries_ne_zero {b b' : Sym} {F : Configuration Sym}
    (hF : CfgSeries.toSeries (symmSeries nil b b') F ≠ 0) :
    ∃ (n : ℕ) (ξ : Equiv.Perm (Fin n)), F = Configuration.mk
      [.literal ⟨.neg, b, singleCode nil fun j : Fin n => .var j⟩,
        .literal ⟨.pos, b', singleCode nil fun j : Fin n => .var (ξ j)⟩] := by
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hF
  rw [CfgSeries.smul_apply, CfgSeries.sum_apply] at hn
  obtain ⟨ξ, -, hξ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  exact ⟨n, ξ, eq_of_single_ne_zero hξ⟩

/-- A head of a clause of the decoder is `b⁻`, or `a` with the sign `s`. -/
theorem decSeries_heads {b a : Sym} {s : Sign} {E : Configuration Sym}
    (hE : CfgSeries.toSeries (decSeries nil b a s) E ≠ 0) {p : Sign × Sym} (hp : p ∈ E.heads) :
    (p.2 = b ∧ p.1 = .neg) ∨ (p.2 = a ∧ p.1 = s) := by
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hE
  have hE' := eq_of_single_ne_zero hn
  subst hE'
  rw [Configuration.heads_mk] at hp
  obtain ⟨y, hy, hhead⟩ := hp
  rcases List.mem_cons.1 hy with rfl | hy
  · simp only [Item.head, Option.some.injEq] at hhead
    subst hhead
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    simp only [Item.head, Option.some.injEq] at hhead
    subst hhead
    exact .inr ⟨rfl, rfl⟩

/-- **Decoding the symmetriser gives the decoder**, for series: with the middle copy `b'`,
`(symm_{b,b'} + dec_{b',a})_{b'} = dec_{b,a}`, that is `dec(R) ∘ symm(R) = dec(R)` read in
`Sym`. -/
theorem execution_symmSeries_add_decSeries [DecidableEq Sym] {a b b' : Sym} (s : Sign)
    (hab : a ≠ b) (hab' : a ≠ b') (hbb' : b ≠ b') :
    (CfgSeries.toSeries (symmSeries nil b b') +
      CfgSeries.toSeries (decSeries nil b' a s)).execution {b'} =
      CfgSeries.toSeries (decSeries nil b a s) := by
  rw [← packSeries_decSeries nil b' s hab]
  refine execution_packSeries_add_decSeries nil s hab' (fun E hE p hp => ?_)
    (fun E hE p hp hpa => ?_)
  · rcases decSeries_heads nil hE hp with ⟨h, -⟩ | ⟨h, -⟩
    · exact fun e => hbb' (h.symm.trans e)
    · exact fun e => hab' (h.symm.trans e)
  · rcases decSeries_heads nil hE hp with ⟨h, -⟩ | ⟨-, hs⟩
    · exact absurd (hpa.symm.trans h) hab
    · exact hs

/-- **The symmetriser is idempotent**, for series: with the middle copy `b'` and the codomain
on `b''`, `(symm_{b,b'} + symm_{b',b''})_{b'} = symm_{b,b''}`, that is
`symm(R) ∘ symm(R) = symm(R)` read in `Sym`; the proof decodes through a symbol `a` off `b` and
`b'`. -/
theorem execution_symmSeries_add_symmSeries [DecidableEq Sym] {a b b' b'' : Sym} (hab : a ≠ b)
    (hab' : a ≠ b') (hbb' : b ≠ b') (hb'b'' : b' ≠ b'') :
    (CfgSeries.toSeries (symmSeries nil b b') +
      CfgSeries.toSeries (symmSeries nil b' b'')).execution {b'} =
      CfgSeries.toSeries (symmSeries nil b b'') := by
  have hτ1 : ∀ F, CfgSeries.toSeries (symmSeries nil b b') F ≠ 0 →
      (literalsOn ({b'} : Set Sym) F.out).length = 1 := by
    intro F hF
    obtain ⟨n, ξ, rfl⟩ := exists_eq_of_symmSeries_ne_zero nil hF
    rw [length_literalsOn_out, literalsOn_cons_of_not_mem ⟨.neg, b, _⟩
      (fun e => hbb' (Set.mem_singleton_iff.1 e)),
      literalsOn_cons_literal ⟨.pos, b', _⟩ (Set.mem_singleton b')]
    rfl
  have hτ : ∀ F, CfgSeries.toSeries (symmSeries nil b b') F ≠ 0 → ∀ p ∈ F.heads,
      (p.2 = b' → p.1 = .pos) ∧ p.2 ≠ a := by
    intro F hF p hp
    obtain ⟨n, ξ, rfl⟩ := exists_eq_of_symmSeries_ne_zero nil hF
    rw [Configuration.heads_mk] at hp
    obtain ⟨y, hy, hhead⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · simp only [Item.head, Option.some.injEq] at hhead
      subst hhead
      exact ⟨fun e => absurd e hbb', Ne.symm hab⟩
    · simp only [Item.head, Option.some.injEq] at hhead
      subst hhead
      exact ⟨fun _ => rfl, Ne.symm hab'⟩
  rw [← packSeries_decSeries nil b'' Sign.pos hab,
    ← execution_symmSeries_add_decSeries nil Sign.pos hab hab' hbb']
  exact (packSeries_execution_decSeries nil Sign.pos hab' hb'b''.symm hτ1 hτ).symm

end SymmSeries

/-! ## The decoder, the symmetriser and the packing in `Prog` -/

section Morphisms

variable {Sym : Type u} (nil : Sym)

/-- The decoder lies on `{b}* ⊗ {a}`. -/
theorem liesOn_decSeries {b a : Sym} (s : Sign) :
    (CfgSeries.toSeries (decSeries nil b a s)).LiesOn
      ((InterfaceCfg.positive b).dual.signed ∪ (Interface.single a s).signed) := by
  intro E hE p hp
  rcases decSeries_heads nil hE hp with ⟨h, hs⟩ | ⟨h, hs⟩
  · exact .inl ⟨by rw [h]; exact Finset.mem_singleton_self b, hs⟩
  · exact .inr ⟨by rw [h]; exact Finset.mem_singleton_self a, hs⟩

/-- **The decoder** `dec(R) : {b} → R` of `R = {a}` with the sign `s` (Paper III at main
58454a2a, Definition 7.9, LOG-095), a morphism of `Prog`; read along the symbols themselves it
is `decSeries` (`toSym_decProg`), and along any placement `decSeries` on the places of `b` and
`a` (`toSym_decProg_at`). -/
noncomputable def decProg (b a : Sym) (s : Sign) (hab : a ≠ b) :
    InterfaceProg.of (InterfaceCfg.positive b) ⟶ InterfaceProg.of (Interface.single a s) :=
  (InterfaceProg.homEquiv _ _ (disjoint_single_positive hab).symm).symm
    ⟨CfgSeries.toSeries (decSeries nil b a s), liesOn_decSeries nil s⟩

/-- Read along the symbols themselves, the decoder is `decSeries`. -/
theorem toSym_decProg (b a : Sym) (s : Sign) (hab : a ≠ b) :
    InterfaceProg.toSym (Interface.place _ _ (disjoint_single_positive hab).symm)
      (decProg nil b a s hab) = CfgSeries.toSeries (decSeries nil b a s) :=
  congrArg Subtype.val ((InterfaceProg.homEquiv _ _ _).apply_symm_apply _)

/-- **Read along any placement**, the decoder is `decSeries` on the places of `b` and `a`. -/
theorem toSym_decProg_at (b a : Sym) (s : Sign) (hab : a ≠ b)
    (j : (InterfaceCfg.positive b).symbols ⊕ (Interface.single a s).symbols ↪ Sym) :
    InterfaceProg.toSym j (decProg nil b a s hab) =
      CfgSeries.toSeries (decSeries nil (j (.inl ⟨b, Finset.mem_singleton_self b⟩))
        (j (.inr ⟨a, Finset.mem_singleton_self a⟩)) s) := by
  classical
  have hj : j (.inl ⟨b, Finset.mem_singleton_self b⟩) ≠ j (.inr ⟨a, Finset.mem_singleton_self a⟩) :=
    j.injective.ne Sum.inl_ne_inr
  obtain ⟨e, he₁, he₂⟩ := exists_perm_apply_apply hab.symm hj
  have hpl : j = (Interface.place _ _ (disjoint_single_positive (s := s) hab).symm).trans
      e.toEmbedding :=
    DFunLike.ext _ _ fun x => by
      rcases x with x | x
      · rw [show x = ⟨b, Finset.mem_singleton_self b⟩ from
          Subtype.ext (Finset.mem_singleton.1 x.2)]
        exact he₁.symm
      · rw [show x = ⟨a, Finset.mem_singleton_self a⟩ from
          Subtype.ext (Finset.mem_singleton.1 x.2)]
        exact he₂.symm
  rw [hpl, InterfaceProg.toSym_trans, toSym_decProg, Equiv.coe_toEmbedding, Series.map_toSeries,
    relabel_decSeries]
  rfl

/-- **The symmetriser** `symm(R) : {b} → {b}` for `R` with one symbol (Paper III at main
58454a2a, Definition 7.9, LOG-095), a morphism of `Prog`; read along any placement it is
`symmSeries` on the places of its domain and of its codomain (`toSym_symmProg`). -/
noncomputable def symmProg [Nontrivial Sym] (b : Sym) :
    InterfaceProg.of (InterfaceCfg.positive b) ⟶ InterfaceProg.of (InterfaceCfg.positive b) :=
  InterfaceProg.ofSym (copyPlacement b (exists_ne b).choose (exists_ne b).choose_spec)
    (CfgSeries.toSeries (symmSeries nil b (exists_ne b).choose))
    (liesOn_symmSeries nil (exists_ne b).choose_spec)

/-- **Read along any placement**, the symmetriser is `symmSeries` on the places of its domain
and of its codomain. -/
theorem toSym_symmProg [Nontrivial Sym] (b : Sym)
    (j : (InterfaceCfg.positive b).symbols ⊕ (InterfaceCfg.positive b).symbols ↪ Sym) :
    InterfaceProg.toSym j (symmProg nil b) =
      CfgSeries.toSeries (symmSeries nil (j (.inl ⟨b, Finset.mem_singleton_self b⟩))
        (j (.inr ⟨b, Finset.mem_singleton_self b⟩))) := by
  classical
  have h₀ : (exists_ne b).choose ≠ b := (exists_ne b).choose_spec
  have hj : j (.inl ⟨b, Finset.mem_singleton_self b⟩) ≠ j (.inr ⟨b, Finset.mem_singleton_self b⟩) :=
    j.injective.ne Sum.inl_ne_inr
  obtain ⟨e, he₁, he₂⟩ := exists_perm_apply_apply h₀.symm hj
  have hpl : j = (copyPlacement b _ h₀).trans e.toEmbedding :=
    DFunLike.ext _ _ fun x => by
      rcases x with x | x
      · rw [show x = ⟨b, Finset.mem_singleton_self b⟩ from
          Subtype.ext (Finset.mem_singleton.1 x.2)]
        exact he₁.symm
      · rw [show x = ⟨b, Finset.mem_singleton_self b⟩ from
          Subtype.ext (Finset.mem_singleton.1 x.2)]
        exact he₂.symm
  rw [hpl, InterfaceProg.toSym_trans, symmProg, InterfaceProg.toSym_ofSym, Equiv.coe_toEmbedding,
    Series.map_toSeries, relabel_symmSeries]
  rfl

/-- The packing of a series on `S* ⊗ {a}` lies on `S* ⊗ {b}`. -/
theorem liesOn_packSeries {S : Interface Sym} {a : Sym} {s : Sign} (b : Sym) {σ : Series Sym}
    (hσ : σ.LiesOn (S.dual.signed ∪ (Interface.single a s).signed)) :
    (packSeries nil a b σ).LiesOn (S.dual.signed ∪ (InterfaceCfg.positive b).signed) := by
  intro D hD p hp
  obtain ⟨E, hE⟩ : ∃ E, σ E * pack nil a b E D ≠ 0 := not_forall.1 (mt tsum_eq_zero_iff.2 hD)
  obtain ⟨ξ, -, hξ⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hE))
  rw [(Series.single_apply_ne_zero_iff one_ne_zero).1 hξ, Configuration.heads_mk] at hp
  obtain ⟨y, hy, hhead⟩ := hp
  rcases List.mem_cons.1 hy with rfl | hy
  · simp only [packItem, Item.head, Option.some.injEq] at hhead
    subst hhead
    exact .inr ⟨Finset.mem_singleton_self b, rfl⟩
  · cases y with
    | term t => simp [Item.head] at hhead
    | literal l =>
      simp only [Item.head, Option.some.injEq] at hhead
      subst hhead
      rcases hσ E (left_ne_zero_of_mul hE)
          (mem_heads_of_mem_out E (List.mem_filter.1 hy).1) with h | h
      · exact .inl h
      · obtain ⟨hm, -⟩ := h
        exact absurd (Finset.mem_singleton.1 hm) (not_mem_offList hy)

/-- **The packing of a morphism** `pk_R(f) : S → {b}` of `f : S → R` (Paper III at main
58454a2a, Definition 7.9, LOG-095), for `R = {a}` with the sign `s`, `{b}` with the sign `+` and
`S` with neither `a` nor `b`: read along the symbols themselves, the packing on `a` into `b` of
the series of `f` (`toSym_packProg`). -/
noncomputable def packProg {S : InterfaceProg Sym} {a : Sym} {s : Sign} (b : Sym)
    (haS : Disjoint S.symbols (Interface.single a s).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols)
    (f : S ⟶ InterfaceProg.of (Interface.single a s)) :
    S ⟶ InterfaceProg.of (InterfaceCfg.positive b) :=
  (InterfaceProg.homEquiv _ _ hbS).symm
    ⟨packSeries nil a b (InterfaceProg.toSym (Interface.place _ _ haS) f),
      liesOn_packSeries nil b (InterfaceProg.homEquiv _ _ haS f).2⟩

/-- Read along the symbols themselves, the packing of `f` is the packing of its series. -/
theorem toSym_packProg {S : InterfaceProg Sym} {a : Sym} {s : Sign} (b : Sym)
    (haS : Disjoint S.symbols (Interface.single a s).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols)
    (f : S ⟶ InterfaceProg.of (Interface.single a s)) :
    InterfaceProg.toSym (Interface.place _ _ hbS) (packProg nil b haS hbS f) =
      packSeries nil a b (InterfaceProg.toSym (Interface.place _ _ haS) f) :=
  congrArg Subtype.val ((InterfaceProg.homEquiv _ _ hbS).apply_symm_apply _)

/-- **The packing has one output** (Paper III at main 58454a2a, Definition 7.9, LOG-095:
`pk_R(f) ∈ Kc(S, {b})`): each of its clauses has one literal on `b`. -/
theorem oneOutput_packProg {S : InterfaceProg Sym} {a b : Sym} {s : Sign}
    (haS : Disjoint S.symbols (Interface.single a s).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols)
    (f : S ⟶ InterfaceProg.of (Interface.single a s)) :
    InterfaceCfg.OneOutput (Interface.place _ _ hbS) (packProg nil b haS hbS f) := by
  intro D hD
  rw [toSym_packProg] at hD
  have hσ := (InterfaceProg.homEquiv _ _ haS f).2
  obtain ⟨E, hE⟩ : ∃ E, InterfaceProg.toSym (Interface.place _ _ haS) f E *
      pack nil a b E D ≠ 0 := not_forall.1 (mt tsum_eq_zero_iff.2 hD)
  obtain ⟨ξ, -, hξ⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hE))
  have hK : ∀ l, Item.literal l ∈ offList ({a} : Set Sym) E.out → l.symbol ≠ b := by
    intro l hl hlb
    rcases hσ E (left_ne_zero_of_mul hE) (mem_heads_of_mem_out E (List.mem_filter.1 hl).1)
      with ⟨hm, -⟩ | ⟨hm, -⟩
    · exact Finset.disjoint_left.1 hbS hm (Finset.mem_singleton.2 hlb)
    · exact not_mem_offList hl (Finset.mem_singleton.1 hm)
  rw [(Series.single_apply_ne_zero_iff one_ne_zero).1 hξ]
  show (literalsOn (Set.range (Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols)))
    _).length = 1
  rw [Interface.range_subtype, show (((InterfaceCfg.positive b).symbols : Finset Sym) : Set Sym) =
    {b} from Finset.coe_singleton b, length_literalsOn_out, packItem,
    literalsOn_cons_literal ⟨.pos, b, _⟩ (Set.mem_singleton b), List.length_cons,
    literalsOn_eq_nil hK]
  rfl

/-- **Lemma 7.10 (1)** (Paper III at main 58454a2a, LOG-096), for `R = {a}` with the sign `s`,
`{b}` with the sign `+` and `S` with neither `a` nor `b`: `dec(R) ∘ pk_R(f) = f`, that is
`packProg f ≫ decProg = f` in diagrammatic order. -/
theorem packProg_comp_decProg {S : InterfaceProg Sym} {a b : Sym} {s : Sign} (hab : a ≠ b)
    (haS : Disjoint S.symbols (Interface.single a s).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols)
    (f : S ⟶ InterfaceProg.of (Interface.single a s)) :
    packProg nil b haS hbS f ≫ decProg nil b a s hab = f := by
  classical
  have hσ := (InterfaceProg.homEquiv _ _ haS f).2
  apply InterfaceProg.hom_ext_at (Interface.place _ _ haS)
  rw [InterfaceProg.toSym_comp hbS haS (disjoint_single_positive hab).symm, toSym_packProg,
    toSym_decProg, show (((InterfaceCfg.positive b).symbols : Finset Sym) : Set Sym) = {b} from
      Finset.coe_singleton b]
  refine execution_packSeries_add_decSeries nil s hab (fun E hE p hp => ?_)
    (fun E hE p hp hpa => ?_)
  · rcases hσ E hE hp with ⟨hm, -⟩ | ⟨hm, -⟩
    · exact fun hpb => Finset.disjoint_left.1 hbS hm (Finset.mem_singleton.2 hpb)
    · exact fun hpb => hab ((Finset.mem_singleton.1 hm).symm.trans hpb)
  · rcases hσ E hE hp with ⟨hm, -⟩ | ⟨_, hs⟩
    · exact absurd (Finset.mem_singleton.2 hpa) (Finset.disjoint_left.1 haS hm)
    · exact hs

/-- **Lemma 7.10 (2)** (Paper III at main 58454a2a, LOG-096), for `R = {a}` with the sign `s`,
`{b}` with the sign `+`, `S` with neither `a` nor `b`, and `Sym` infinite: for `h ∈ Kc(S, {b})`,
`pk_R(dec(R) ∘ h) = symm(R) ∘ h`, that is `packProg (h ≫ decProg) = h ≫ symmProg`. -/
theorem packProg_comp_eq_comp_symmProg [Infinite Sym] {S : InterfaceProg Sym} {a b : Sym}
    {s : Sign} (hab : a ≠ b) (haS : Disjoint S.symbols (Interface.single a s).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols)
    (h : S ⟶ InterfaceProg.of (InterfaceCfg.positive b))
    (hh : InterfaceCfg.OneOutput (Interface.place _ _ hbS) h) :
    packProg nil b haS hbS (h ≫ decProg nil b a s hab) = h ≫ symmProg nil b := by
  classical
  obtain ⟨b', hb'⟩ := Infinite.exists_notMem_finset (insert a (insert b S.symbols))
  have hb'a : b' ≠ a := fun e => hb' (by simp [e])
  have hb'b : b' ≠ b := fun e => hb' (by simp [e])
  have hb'S : b' ∉ S.symbols := fun e => hb' (by simp [e])
  have haS' : a ∉ S.symbols := fun e => Finset.disjoint_left.1 haS e (Finset.mem_singleton_self a)
  have hbS' : b ∉ S.symbols := fun e => Finset.disjoint_left.1 hbS e (Finset.mem_singleton_self b)
  have hSM : ∀ x y, Embedding.subtype (· ∈ S.symbols) x ≠
      (InterfaceCfg.positive b).placeAt rfl b' y := fun x _ e => by
    have e' : (x : Sym) = b' := e
    exact hb'S (e' ▸ x.2)
  have hSA : ∀ x y, Embedding.subtype (· ∈ S.symbols) x ≠
      Embedding.subtype (· ∈ (Interface.single a s).symbols) y := fun _ _ =>
    (Interface.place _ _ haS).injective.ne Sum.inl_ne_inr
  have hSB : ∀ x y, Embedding.subtype (· ∈ S.symbols) x ≠
      Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) y := fun _ _ =>
    (Interface.place _ _ hbS).injective.ne Sum.inl_ne_inr
  have hMA : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b' x ≠
      Embedding.subtype (· ∈ (Interface.single a s).symbols) y := fun _ y e =>
    hb'a (e.trans (Finset.mem_singleton.1 y.2))
  have hMB : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b' x ≠
      Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) y := fun _ y e =>
    hb'b (e.trans (Finset.mem_singleton.1 y.2))
  apply InterfaceProg.hom_ext_at (Interface.place _ _ hbS)
  rw [toSym_packProg]
  have hL : InterfaceProg.toSym (Interface.place _ _ haS) (h ≫ decProg nil b a s hab) =
      (InterfaceProg.toSym (sumElimEmbedding _ _ hSM) h +
        CfgSeries.toSeries (decSeries nil b' a s)).execution {b'} := by
    rw [show Interface.place _ _ haS = sumElimEmbedding _ _ hSA from rfl,
      InterfaceProg.toSym_comp_at _ _ _ hSM hSA hMA, toSym_decProg_at, range_placeAt]
    rfl
  have hR : InterfaceProg.toSym (Interface.place _ _ hbS) (h ≫ symmProg nil b) =
      (InterfaceProg.toSym (sumElimEmbedding _ _ hSM) h +
        CfgSeries.toSeries (symmSeries nil b' b)).execution {b'} := by
    rw [show Interface.place _ _ hbS = sumElimEmbedding _ _ hSB from rfl,
      InterfaceProg.toSym_comp_at _ _ _ hSM hSB hMB, toSym_symmProg, range_placeAt]
    rfl
  rw [hL, hR]
  refine packSeries_execution_decSeries nil s hb'a.symm hb'b.symm (fun F hF => ?_)
    (fun F hF p hp => ?_)
  · have hpl : sumElimEmbedding _ _ hSM =
        (Interface.place _ _ hbS).trans (Equiv.swap b b').toEmbedding :=
      DFunLike.ext _ _ fun x => by
        rcases x with x | x
        · have hxb : (x : Sym) ≠ b := fun e => hbS' (e ▸ x.2)
          have hxb' : (x : Sym) ≠ b' := fun e => hb'S (e ▸ x.2)
          show (x : Sym) = Equiv.swap b b' x
          exact (Equiv.swap_apply_of_ne_of_ne hxb hxb').symm
        · show b' = Equiv.swap b b' x
          rw [Finset.mem_singleton.1 x.2, Equiv.swap_apply_left]
    rw [hpl, InterfaceProg.toSym_trans, Equiv.coe_toEmbedding, Series.map_equiv] at hF
    have h1 := hh _ hF
    rw [show (Set.range fun x => (Interface.place _ _ hbS) (Sum.inr x)) = {b} from ?_] at h1
    · rw [← Configuration.relabel_relabel_symm (Equiv.swap b b') F,
        show ({b'} : Set Sym) = Equiv.swap b b' '' {b} by
          rw [Set.image_singleton, Equiv.swap_apply_left],
        length_literalsOn_relabel (Equiv.swap b b').injective]
      exact h1
    · ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact Finset.mem_singleton.1 x.2
      · intro hy
        exact ⟨⟨b, Finset.mem_singleton_self b⟩, (Set.mem_singleton_iff.1 hy).symm⟩
  · obtain ⟨x, hx, hs⟩ := CalculusProg.toSym_liesOn _ h.hom F hF hp
    rcases x with x | x
    · have hx' : p.2 ∈ S.symbols := by
        rw [← hx]
        exact x.2
      exact ⟨fun hpb => (hb'S (hpb ▸ hx')).elim, fun hpa => haS' (hpa ▸ hx')⟩
    · have hx' : b' = p.2 := hx
      exact ⟨fun _ => hs, fun hpa => hb'a (hx'.trans hpa)⟩

/-- The packing is fixed by the symmetriser: `symm(R) ∘ pk_R(f) = pk_R(f)`, by (1) and (2). -/
theorem packProg_comp_symmProg [Infinite Sym] {S : InterfaceProg Sym} {a b : Sym} {s : Sign}
    (hab : a ≠ b) (haS : Disjoint S.symbols (Interface.single a s).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols)
    (f : S ⟶ InterfaceProg.of (Interface.single a s)) :
    packProg nil b haS hbS f ≫ symmProg nil b = packProg nil b haS hbS f :=
  (packProg_comp_eq_comp_symmProg nil hab haS hbS _
    (oneOutput_packProg nil haS hbS f)).symm.trans
      (congrArg (packProg nil b haS hbS) (packProg_comp_decProg nil hab haS hbS f))

/-- **Lemma 7.10 (3), first sentence, first half** (Paper III at main 58454a2a, LOG-096), for
`R` with one symbol and `Sym` infinite: `symm(R) ∘ symm(R) = symm(R)`. -/
theorem symmProg_comp_symmProg [Infinite Sym] (b : Sym) :
    symmProg nil b ≫ symmProg nil b = symmProg nil b := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({b} : Finset Sym)
  obtain ⟨b', hb'⟩ := Infinite.exists_notMem_finset ({a, b} : Finset Sym)
  obtain ⟨b'', hb''⟩ := Infinite.exists_notMem_finset ({a, b, b'} : Finset Sym)
  have hab : a ≠ b := fun e => ha (by simp [e])
  have hab' : a ≠ b' := fun e => hb' (by simp [e])
  have hbb' : b ≠ b' := fun e => hb' (by simp [e])
  have hb'b'' : b' ≠ b'' := fun e => hb'' (by simp [e])
  have hbb'' : b ≠ b'' := fun e => hb'' (by simp [e])
  have hBM : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b x ≠
      (InterfaceCfg.positive b).placeAt rfl b' y := fun _ _ => hbb'
  have hBT : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b x ≠
      (InterfaceCfg.positive b).placeAt rfl b'' y := fun _ _ => hbb''
  have hMT : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b' x ≠
      (InterfaceCfg.positive b).placeAt rfl b'' y := fun _ _ => hb'b''
  apply InterfaceProg.hom_ext_at (sumElimEmbedding _ _ hBT)
  rw [InterfaceProg.toSym_comp_at _ _ _ hBM hBT hMT, toSym_symmProg, toSym_symmProg,
    toSym_symmProg, range_placeAt]
  exact execution_symmSeries_add_symmSeries nil hab hab' hbb' hb'b''

/-- **Lemma 7.10 (3), first sentence, second half** (Paper III at main 58454a2a, LOG-096), for
`R = {a}` with the sign `s`, `{b}` with the sign `+` and `Sym` infinite:
`dec(R) ∘ symm(R) = dec(R)`. -/
theorem symmProg_comp_decProg [Infinite Sym] (b a : Sym) (s : Sign) (hab : a ≠ b) :
    symmProg nil b ≫ decProg nil b a s hab = decProg nil b a s hab := by
  classical
  obtain ⟨b', hb'⟩ := Infinite.exists_notMem_finset ({a, b} : Finset Sym)
  have hab' : a ≠ b' := fun e => hb' (by simp [e])
  have hbb' : b ≠ b' := fun e => hb' (by simp [e])
  have hBM : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b x ≠
      (InterfaceCfg.positive b).placeAt rfl b' y := fun _ _ => hbb'
  have hBA : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b x ≠
      (Interface.single a s).placeAt rfl a y := fun _ _ => hab.symm
  have hMA : ∀ x y, (InterfaceCfg.positive b).placeAt rfl b' x ≠
      (Interface.single a s).placeAt rfl a y := fun _ _ => hab'.symm
  apply InterfaceProg.hom_ext_at (sumElimEmbedding _ _ hBA)
  rw [InterfaceProg.toSym_comp_at _ _ _ hBM hBA hMA, toSym_symmProg, toSym_decProg_at,
    toSym_decProg_at, range_placeAt]
  exact execution_symmSeries_add_decSeries nil s hab hab' hbb'

/-- **Lemma 7.10 (3), second sentence** (Paper III at main 58454a2a, LOG-096), for `R = {a}`
with the sign `s`, `{b}` with the sign `+`, `S` with neither `a` nor `b`, and `Sym` infinite:
`h ↦ dec(R) ∘ h` is a bijection from the `h ∈ Kc(S, {b})` with `symm(R) ∘ h = h` onto
`Prog(S, R)`, with the inverse `pk_R`. -/
noncomputable def packEquiv [Infinite Sym] {S : InterfaceProg Sym} {a b : Sym} {s : Sign}
    (hab : a ≠ b) (haS : Disjoint S.symbols (Interface.single a s).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols) :
    {h : S ⟶ InterfaceProg.of (InterfaceCfg.positive b) //
      InterfaceCfg.OneOutput (Interface.place _ _ hbS) h ∧ h ≫ symmProg nil b = h} ≃
      (S ⟶ InterfaceProg.of (Interface.single a s)) where
  toFun h := h.1 ≫ decProg nil b a s hab
  invFun f := ⟨packProg nil b haS hbS f, oneOutput_packProg nil haS hbS f,
    packProg_comp_symmProg nil hab haS hbS f⟩
  left_inv h := Subtype.ext
    ((packProg_comp_eq_comp_symmProg nil hab haS hbS h.1 h.2.1).trans h.2.2)
  right_inv f := packProg_comp_decProg nil hab haS hbS f

/-- The bijection of Lemma 7.10 (3) is `h ↦ dec(R) ∘ h`. -/
theorem packEquiv_apply [Infinite Sym] {S : InterfaceProg Sym} {a b : Sym} {s : Sign}
    (hab : a ≠ b) (haS : Disjoint S.symbols (Interface.single a s).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols)
    (h : {h : S ⟶ InterfaceProg.of (InterfaceCfg.positive b) //
      InterfaceCfg.OneOutput (Interface.place _ _ hbS) h ∧ h ≫ symmProg nil b = h}) :
    packEquiv nil hab haS hbS h = h.1 ≫ decProg nil b a s hab :=
  rfl

/-- The inverse of the bijection of Lemma 7.10 (3) is `pk_R`. -/
theorem packEquiv_symm_apply [Infinite Sym] {S : InterfaceProg Sym} {a b : Sym} {s : Sign}
    (hab : a ≠ b) (haS : Disjoint S.symbols (Interface.single a s).symbols)
    (hbS : Disjoint S.symbols (InterfaceCfg.positive b).symbols)
    (f : S ⟶ InterfaceProg.of (Interface.single a s)) :
    ((packEquiv nil hab haS hbS).symm f).1 = packProg nil b haS hbS f :=
  rfl

end Morphisms

end CfgCodes

end Contraction.AtOne
