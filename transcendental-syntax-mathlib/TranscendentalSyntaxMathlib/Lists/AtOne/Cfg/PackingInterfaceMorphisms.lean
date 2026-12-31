import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.OneOutput
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.PackingSizeLists
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Placements

/-!
# The packing and the decoder of every interface, as morphisms of `Prog`

Paper III (Logic) at main e351704d: Lemma 7.10 (LOG-096) in full, for all interfaces `R`, `S` and
`Q` and every enumeration of the symbols of `R`, as morphisms of Paper III's `Prog`
(`InterfaceProg`), with the decoder, the symmetriser and the packing of Definition 7.9 (LOG-095)
and the remark after it, `symm(R) = pk_R(dec(R))`. Every interface is allowed, `R = {b}` with
either sign and `R` empty included, as the morphisms are read along placements on distinct
symbols. An enumeration of the symbols of `R` is an
index type `ι` with an equivalence `e : ι ≃ R.symbols`; the codes list the symbols in the order
of `Finset.univ.toList` on `ι`, carried by `e`, and every enumeration `a_1, …, a_k` is of this
form (for `ι = ULift (Fin k)`, send the `i`-th element of `Finset.univ.toList` to `a_i`). `{b}`
is the interface with the one symbol `b` and the sign `+`, `nil` is the symbol of the empty list,
and `Sym` is infinite, as Paper III assumes (Definition 2.7, LOG-007), so that the interfaces of
a composite have copies on distinct symbols. Composition is in diagrammatic order: `f ≫ g` is
`g ∘ f`.

* **Counting literals, and relabelling**, moved here from the module of the one-symbol case,
  which is removed. The literals on `A` of the fixed list of a configuration, of a relabelling and
  of a list that starts with a literal (`CfgCodes.length_literalsOn_out`,
  `CfgCodes.length_literalsOn_relabelClause`, `CfgCodes.length_literalsOn_relabel`,
  `CfgCodes.literalsOn_eq_nil`, `CfgCodes.literalsOn_cons_literal`,
  `CfgCodes.literalsOn_cons_of_not_mem`); the image of a series along a map of the symbols is its
  relabelling (`Series.map_toSeries`), and the one symbol of `{b}` placed on `m` has the image
  `{m}` (`CfgCodes.range_placeAt`).
* **Placements.** Two placements of a finite type differ by a permutation of the symbols
  (`CfgPacking.exists_perm_comp_eq`). A head of a morphism read along placements is the head of a
  symbol of its domain, with its sign flipped, or of its codomain (`CfgPacking.heads_toSym`).
* **Series.** Relabelling the decoder and the symmetriser relabels their symbols and keeps their
  codes (`CfgPacking.relabel_decSeries`, `CfgPacking.relabel_symmSeries`). Their heads, and those
  of a packing (`CfgPacking.decSeries_heads`, `CfgPacking.symmSeries_heads`,
  `CfgPacking.packSeries_heads`); a packing has one literal on `b` when the series has none
  (`CfgPacking.length_literalsOn_packSeries`).
* **The morphisms.** `dec(R) : {b} → R` (`CfgPacking.decProg`) and `symm(R) : {b} → {b}`
  (`CfgPacking.symmProg`) are, read along any placement, the decoder and the symmetriser of
  `Lists/AtOne/Cfg/PackingSizeLists.lean` on the places of their symbols
  (`CfgPacking.toSym_decProg`, `CfgPacking.toSym_symmProg`); `symm(R)` depends on `R` only
  through `ι`. The packing `pk_R(f) : S → {b}` of `f : S → R` (`CfgPacking.packProg`) is, read
  along a placement of `S`, `R` and `b` on distinct symbols, the packing of the reading of `f`
  (`CfgPacking.toSym_packProg`); it has one output (`CfgPacking.oneOutput_packProg`).
* **Lemma 7.10.** (1) `dec(R) ∘ pk_R(f) = f` (`CfgPacking.packProg_comp_decProg`). (2)
  `pk_R(dec(R) ∘ h) = symm(R) ∘ h` for `h ∈ Kc(S, {b})`
  (`CfgPacking.packProg_comp_eq_comp_symmProg`). The remark, `pk_R(dec(R)) = symm(R)`
  (`CfgPacking.packProg_decProg`). (3) `symm(R) ∘ symm(R) = symm(R)` and
  `dec(R) ∘ symm(R) = dec(R)` (`CfgPacking.symmProg_comp_symmProg`,
  `CfgPacking.symmProg_comp_decProg`), and `h ↦ dec(R) ∘ h` is a bijection from the
  `h ∈ Kc(S, {b})` with `symm(R) ∘ h = h` onto `Prog(S, R)`, with the inverse `pk_R`
  (`CfgPacking.packEquiv`, `CfgPacking.packEquiv_apply`, `CfgPacking.packEquiv_symm_apply`). (4)
  `pk_R(f ∘ g) = pk_R(f) ∘ g` for `g ∈ Kc(Q, S)` (`CfgPacking.packProg_comp`).

The proofs are the paper's: (1) and (2) are the computations of
`Lists/AtOne/Cfg/PackingSizeLists.lean`, read along placements on distinct symbols, with the
middle `{b}` of (2) on a symbol of its own; (3) follows from (1), (2) and the remark, and (4)
from (1), (2) and Lemma 7.7 (1), that `Kc` is a subcategory.

Package declarations used: `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`);
`capLiteral`, `mem_heads_of_mem_out`, `not_mem_offList`, `offList` (from
`Lists/AtOne/Cappings.lean`); `CfgCodes.Place`, `CfgCodes.sizeCode` (from
`Lists/AtOne/Cfg/CodeEncoders.lean`); `CfgCodes.eq_of_single_ne_zero`,
`CfgCodes.pushforward_finset_sum` (from `Lists/AtOne/Cfg/Codes.lean`); `CalculusCfg.OneOutput` (from
`Lists/AtOne/Cfg/Injectivity.lean`); `InterfaceCfg.OneOutput`, `InterfaceCfg.positive`,
`InterfaceProg.of` (from `Lists/AtOne/Cfg/Interfaces.lean`); `InterfaceCfg.oneOutput_iff`,
`InterfaceProg.oneOutputHoms`, `InterfaceProg.oneOutputHoms_iff` (from
`Lists/AtOne/Cfg/OneOutput.lean`); `CfgCodes.argsAt_eq_nil`, `CfgCodes.literalsOn_map_rename` (from
`Lists/AtOne/Cfg/Packing.lean`); `CfgPacking.decCap`, `CfgPacking.decRest`, `CfgPacking.decSeries`,
`CfgPacking.execution_packSeries_add_decSeries`, `CfgPacking.litList`,
`CfgPacking.ofFamily_adecClause`, `CfgPacking.pack`, `CfgPacking.packItem`, `CfgPacking.packSeries`,
`CfgPacking.packSeries_decSeries`, `CfgPacking.packSeries_execution_decSeries`,
`CfgPacking.symmSeries` (from `Lists/AtOne/Cfg/PackingSizeLists.lean`); `Interface.placeAt` (from
`Lists/AtOne/Cfg/Placements.lean`); `CfgSeries`, `CfgSeries.exists_of_tsum_ne_zero`,
`CfgSeries.pushforward_apply`, `CfgSeries.pushforward_single`, `CfgSeries.pushforward_smul`,
`CfgSeries.pushforward_tsum`, `CfgSeries.smul_apply`, `CfgSeries.sum_apply`, `CfgSeries.toSeries`
(from `Lists/AtOne/Cfg/Product.lean`); `CfgSeries.relabel` (from
`Lists/AtOne/Cfg/Relabelling.lean`); `Series.map`, `Series.single_apply_ne_zero_iff`, `literalsOn`
(from `Lists/AtOne/Identity.lean`); `CalculusProg`, `CalculusProg.homHeads`,
`CalculusProg.toSym_liesOn` (from `Lists/AtOne/Prog/Calculus.lean`); `Interface`,
`Interface.exists_embedding_avoid`, `Interface.ofEmbedding`, `Interface.ofEmbeddingEquiv`,
`Interface.sign`, `Interface.symbols`, `Interface.toProg`, `InterfaceProg`, `InterfaceProg.toSym`
(from `Lists/AtOne/Prog/Interfaces.lean`); `InterfaceProg.hom_ext_at`, `InterfaceProg.ofSym`,
`InterfaceProg.toSym_comp_at`, `InterfaceProg.toSym_ofSym`, `InterfaceProg.toSym_trans` (from
`Lists/AtOne/Prog/Placements.lean`); `Configuration.relabel`, `Configuration.relabel_mk` (from
`Lists/AtOne/Relabelling.lean`); `Series`, `Series.LiesOn`, `Configuration.heads`,
`Configuration.heads_mk`, `Configuration.mk_out`, `Configuration.out` (from
`Lists/AtOne/Series.lean`); `Configuration`, `Configuration.mk`, `Configuration.mk_eq_mk` (from
`Lists/ConfigurationAlgebra/Configuration.lean`); `Item.head` (from
`Lists/ConfigurationAlgebra/Matching.lean`).

Core declarations used: `Clause`, `GroundSemantics.relabelClause`, `GroundSemantics.relabelItem`,
`Item`, `Item.literal`, `Item.rename`, `Item.term`, `Literal`, `Literal.arg`, `Literal.sign`,
`Literal.symbol`, `Sign`, `Sign.flip`, `Sign.neg`, `Sign.pos`, `Term`, `Term.rename`.
-/

universe u

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification CategoryTheory Contraction.Logic
open Function (Embedding)
open scoped ENNReal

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

end Counting

/-! ## Relabelling -/

section Relabel

variable {Sym : Type u}

/-- Along a map of the symbols, the image of a series is its relabelling under the product. -/
theorem _root_.Contraction.AtOne.Series.map_toSeries (ρ : Sym → Sym) (σ : CfgSeries Sym) :
    Series.map ρ (CfgSeries.toSeries σ) = CfgSeries.toSeries (CfgSeries.relabel ρ σ) := by
  funext D
  rw [CfgSeries.toSeries, CfgSeries.toSeries, CfgSeries.relabel, CfgSeries.pushforward_apply]
  rfl

/-- The one symbol of `{b}`, placed on `m`, has the image `{m}`. -/
theorem range_placeAt (b m : Sym) :
    Set.range ((InterfaceCfg.positive b).placeAt rfl m) = {m} :=
  Set.ext fun _ => ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨b, Finset.mem_singleton_self b⟩, h.symm⟩⟩

end Relabel

end CfgCodes

namespace CfgPacking

/-! ## Placements -/

section Placements

variable {Sym : Type u}

/-- **Two placements of a finite type differ by a permutation of the symbols**: for embeddings
`i` and `j` of a finite type in `Sym`, a permutation `π` of `Sym` with `π (i x) = j x`. -/
theorem exists_perm_comp_eq {X : Type*} [Fintype X] (i j : X ↪ Sym) :
    ∃ π : Equiv.Perm Sym, ∀ x, π (i x) = j x := by
  classical
  suffices h : ∀ s : Finset X, ∃ π : Equiv.Perm Sym, ∀ x ∈ s, π (i x) = j x by
    obtain ⟨π, hπ⟩ := h Finset.univ
    exact ⟨π, fun x => hπ x (Finset.mem_univ x)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨π, hπ⟩ := ih
    refine ⟨Equiv.swap (j a) (π (i a)) * π, fun x hx => ?_⟩
    rw [Equiv.Perm.mul_apply]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Equiv.swap_apply_right _ _
    · rw [hπ x hx]
      refine Equiv.swap_apply_of_ne_of_ne (fun h => ha ?_) (fun h => ha ?_)
      · exact j.injective h ▸ hx
      · rw [← hπ x hx] at h
        exact i.injective (π.injective h) ▸ hx

/-- The one symbol `b` of the interface `{b}`. -/
def oneSymbol (b : Sym) : (InterfaceCfg.positive b).symbols :=
  ⟨b, Finset.mem_singleton_self b⟩

/-- Every symbol of `{b}` is `b`. -/
theorem eq_oneSymbol {b : Sym} (x : (InterfaceCfg.positive b).symbols) : x = oneSymbol b :=
  Subtype.ext (Finset.mem_singleton.1 x.2)

/-- Placed along `j`, the interface `{b}` has the one place `j b`. -/
theorem range_positive (b : Sym) (j : (InterfaceCfg.positive b).symbols ↪ Sym) :
    Set.range j = {j (oneSymbol b)} := by
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    rw [eq_oneSymbol x]
    exact Set.mem_singleton _
  · intro hc
    exact ⟨oneSymbol b, (Set.mem_singleton_iff.1 hc).symm⟩

/-- Placed along `iS` and `j`, the codomain `{b}` of a morphism `S → {b}` has the one place
`j b`. -/
theorem range_inr_positive {S : Interface Sym} (b : Sym) (iS : S.symbols ↪ Sym)
    (j : (InterfaceCfg.positive b).symbols ↪ Sym) (h : ∀ x y, iS x ≠ j y) :
    (Set.range fun y => sumElimEmbedding iS j h (Sum.inr y)) = {j (oneSymbol b)} :=
  range_positive b j

/-- Read along `i`, a symbol `a` of the domain `R` of a morphism `R → S` has its head on `i a`,
with its sign flipped. -/
theorem mem_homHeads_inl {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (a : R.symbols) :
    ((R.sign a).flip, i (.inl a)) ∈
      CalculusProg.homHeads (R := Interface.toProg R) (S := Interface.toProg S) i :=
  ⟨.inl a, rfl, rfl⟩

/-- Read along `i`, a symbol `c` of the codomain `S` of a morphism `R → S` has its head on `i c`,
with its sign. -/
theorem mem_homHeads_inr {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (c : S.symbols) :
    (S.sign c, i (.inr c)) ∈
      CalculusProg.homHeads (R := Interface.toProg R) (S := Interface.toProg S) i :=
  ⟨.inr c, rfl, rfl⟩

/-- A head of the reading of `f : R → S` along placements `iR` of `R` and `iS` of `S` is the
head of a symbol `a` of `R` on `iR a`, with its sign flipped, or of a symbol `c` of `S` on
`iS c`, with its sign. -/
theorem heads_toSym {R S : InterfaceProg Sym} {iR : R.symbols ↪ Sym} {iS : S.symbols ↪ Sym}
    (h : ∀ a c, iR a ≠ iS c) (f : R ⟶ S) {E : Configuration Sym}
    (hE : InterfaceProg.toSym (sumElimEmbedding iR iS h) f E ≠ 0) {p : Sign × Sym}
    (hp : p ∈ E.heads) : (∃ a, p = ((R.sign a).flip, iR a)) ∨ ∃ c, p = (S.sign c, iS c) := by
  obtain ⟨x, hx, hs⟩ := CalculusProg.toSym_liesOn (R := Interface.toProg R)
    (S := Interface.toProg S) (sumElimEmbedding iR iS h) f.hom E hE hp
  rcases x with a | c
  · exact .inl ⟨a, Prod.ext hs hx.symm⟩
  · exact .inr ⟨c, Prod.ext hs hx.symm⟩

end Placements

/-! ## The decoder, the symmetriser and the packing on series -/

section Series

variable {Sym : Type u} (nil : Sym) {ι : Type u} [Fintype ι]

/-- Relabelling the literals of a family relabels their symbols. -/
theorem map_relabelItem_litList (ρ : Sym → Sym) (sym : ι → Sym) (sg : ι → Sign) {n : ι → ℕ}
    (u : CfgCodes.Place n → Term Sym) :
    (litList sym sg u).map (GroundSemantics.relabelItem ρ) = litList (ρ ∘ sym) sg u := by
  simp only [litList, List.map_flatMap, List.map_ofFn]
  rfl

/-- **Relabelling the decoder relabels `b` and the symbols of `R`**, and keeps its codes, which
are terms. -/
theorem relabel_decSeries (ρ : Sym → Sym) (b : Sym) (sym : ι → Sym) (sg : ι → Sign) :
    CfgSeries.relabel ρ (decSeries nil b sym sg) = decSeries nil (ρ b) (ρ ∘ sym) sg := by
  unfold CfgSeries.relabel decSeries
  rw [CfgSeries.pushforward_tsum]
  refine tsum_congr fun n => ?_
  rw [CfgSeries.pushforward_single, ofFamily_adecClause, ofFamily_adecClause,
    Configuration.relabel_mk, GroundSemantics.relabelClause, List.map_cons, decRest, decRest,
    map_relabelItem_litList]
  rfl

/-- A head of a clause of the decoder is `b⁻`, or the head of `sym a` with the sign `sg a`. -/
theorem decSeries_heads {b : Sym} {sym : ι → Sym} {sg : ι → Sign} {E : Configuration Sym}
    (hE : CfgSeries.toSeries (decSeries nil b sym sg) E ≠ 0) {p : Sign × Sym}
    (hp : p ∈ E.heads) : p = (.neg, b) ∨ ∃ a, p = (sg a, sym a) := by
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hE
  have hE' := CfgCodes.eq_of_single_ne_zero hn
  subst hE'
  rw [ofFamily_adecClause, Configuration.heads_mk] at hp
  obtain ⟨y, hy, hhead⟩ := hp
  rcases List.mem_cons.1 hy with rfl | hy
  · simp only [capLiteral, decCap, Item.head, Option.some.injEq] at hhead
    subst hhead
    exact .inl rfl
  · rw [decRest, litList, List.mem_flatMap] at hy
    obtain ⟨a, -, hy⟩ := hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    simp only [Item.head, Option.some.injEq] at hhead
    subst hhead
    exact .inr ⟨a, rfl⟩

/-- The decoder lies on any set with `b⁻` and with the head of each `sym a` with the sign
`sg a`. -/
theorem liesOn_decSeries {b : Sym} {sym : ι → Sym} {sg : ι → Sign} {H : Set (Sign × Sym)}
    (hb : (Sign.neg, b) ∈ H) (hsym : ∀ a, (sg a, sym a) ∈ H) :
    (CfgSeries.toSeries (decSeries nil b sym sg)).LiesOn H := by
  intro E hE p hp
  rcases decSeries_heads nil hE hp with rfl | ⟨a, rfl⟩
  · exact hb
  · exact hsym a

variable [DecidableEq ι]

/-- **Relabelling the symmetriser relabels `b` and `b'`**, and keeps its codes. -/
theorem relabel_symmSeries (ρ : Sym → Sym) (b b' : Sym) :
    CfgSeries.relabel ρ (symmSeries nil b b' ι) = symmSeries nil (ρ b) (ρ b') ι := by
  unfold CfgSeries.relabel symmSeries
  rw [CfgSeries.pushforward_tsum]
  refine tsum_congr fun n => ?_
  rw [CfgSeries.pushforward_smul, CfgCodes.pushforward_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [CfgSeries.pushforward_single, Configuration.relabel_mk]
  rfl

/-- A head of a clause of the symmetriser is `b⁻` or `b'⁺`. -/
theorem symmSeries_heads {b b' : Sym} {E : Configuration Sym}
    (hE : CfgSeries.toSeries (symmSeries nil b b' ι) E ≠ 0) {p : Sign × Sym}
    (hp : p ∈ E.heads) : p = (.neg, b) ∨ p = (.pos, b') := by
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hE
  rw [CfgSeries.smul_apply, CfgSeries.sum_apply] at hn
  obtain ⟨ξ, -, hξ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  have hE' := CfgCodes.eq_of_single_ne_zero hξ
  subst hE'
  rw [Configuration.heads_mk] at hp
  obtain ⟨y, hy, hhead⟩ := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · simp only [Item.head, Option.some.injEq] at hhead
    exact .inl hhead.symm
  · simp only [Item.head, Option.some.injEq] at hhead
    exact .inr hhead.symm

/-- The symmetriser lies on any set with `b⁻` and `b'⁺`. -/
theorem liesOn_symmSeries {b b' : Sym} {H : Set (Sign × Sym)} (hb : (Sign.neg, b) ∈ H)
    (hb' : (Sign.pos, b') ∈ H) : (CfgSeries.toSeries (symmSeries nil b b' ι)).LiesOn H := by
  intro E hE p hp
  rcases symmSeries_heads nil hE hp with rfl | rfl
  · exact hb
  · exact hb'

/-- A clause of the packing of `σ` is a packed literal `b⁺(c_n(t))` followed by the items, off
the symbols, of a clause of `σ`. -/
theorem exists_eq_of_packSeries_ne_zero {sym : ι → Sym} {b : Sym} {σ : Series Sym}
    {D : Configuration Sym} (hD : packSeries nil sym b σ D ≠ 0) :
    ∃ E, σ E ≠ 0 ∧ ∃ (n : ι → ℕ) (t : CfgCodes.Place n → Term Sym),
      D = Configuration.mk (packItem nil b t :: offList (Set.range sym) E.out) := by
  obtain ⟨E, hE⟩ : ∃ E, σ E * pack nil sym b E D ≠ 0 :=
    not_forall.1 (mt tsum_eq_zero_iff.2 hD)
  obtain ⟨ξ, -, hξ⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hE))
  exact ⟨E, left_ne_zero_of_mul hE, _, _, (Series.single_apply_ne_zero_iff one_ne_zero).1 hξ⟩

/-- A head of a clause of the packing of `σ` is `b⁺`, or a head, off the symbols, of a clause
of `σ`. -/
theorem packSeries_heads {sym : ι → Sym} {b : Sym} {σ : Series Sym} {D : Configuration Sym}
    (hD : packSeries nil sym b σ D ≠ 0) {p : Sign × Sym} (hp : p ∈ D.heads) :
    p = (.pos, b) ∨ ∃ E, σ E ≠ 0 ∧ p ∈ E.heads ∧ p.2 ∉ Set.range sym := by
  obtain ⟨E, hE, n, t, rfl⟩ := exists_eq_of_packSeries_ne_zero nil hD
  rw [Configuration.heads_mk] at hp
  obtain ⟨y, hy, hhead⟩ := hp
  rcases List.mem_cons.1 hy with rfl | hy
  · simp only [packItem, Item.head, Option.some.injEq] at hhead
    exact .inl hhead.symm
  · cases y with
    | term u => simp [Item.head] at hhead
    | literal l =>
      simp only [Item.head, Option.some.injEq] at hhead
      subst hhead
      exact .inr ⟨E, hE, mem_heads_of_mem_out E (List.mem_filter.1 hy).1, not_mem_offList hy⟩

/-- **A packing has one output**: when no clause of `σ` has a literal on `b`, each clause of the
packing of `σ` has exactly one, the packed literal. -/
theorem length_literalsOn_packSeries {sym : ι → Sym} {b : Sym} {σ : Series Sym}
    (hσ : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ≠ b) {D : Configuration Sym}
    (hD : packSeries nil sym b σ D ≠ 0) : (literalsOn ({b} : Set Sym) D.out).length = 1 := by
  obtain ⟨E, hE, n, t, rfl⟩ := exists_eq_of_packSeries_ne_zero nil hD
  rw [CfgCodes.length_literalsOn_out, packItem,
    CfgCodes.literalsOn_cons_literal ⟨.pos, b, CfgCodes.sizeCode nil t⟩ (Set.mem_singleton b),
    List.length_cons, CfgCodes.literalsOn_eq_nil, List.length_nil]
  intro l hl
  exact hσ E hE _ (mem_heads_of_mem_out E (List.mem_filter.1 hl).1)

/-- The packing of a series that lies on `H` lies on any set with `b⁺` and with the heads in `H`
off the symbols. -/
theorem liesOn_packSeries {sym : ι → Sym} {b : Sym} {σ : Series Sym} {H H' : Set (Sign × Sym)}
    (hσ : σ.LiesOn H) (hH : ∀ p ∈ H, p.2 ∉ Set.range sym → p ∈ H')
    (hb : (Sign.pos, b) ∈ H') : (packSeries nil sym b σ).LiesOn H' := by
  intro D hD p hp
  rcases packSeries_heads nil hD hp with rfl | ⟨E, hE, hpE, hp2⟩
  · exact hb
  · exact hH p (hσ E hE hpE) hp2

end Series

/-! ## Placements chosen once for all -/

section Choice

variable {Sym : Type u} [Infinite Sym]

/-- A placement of a finite type in `Sym`, chosen once for all. -/
noncomputable def choosePlace (α : Type u) [Fintype α] : α ↪ Sym :=
  (Interface.exists_embedding_avoid α (∅ : Finset Sym)).choose

/-- Every finite type of the universe of `Sym` enumerates the symbols of an interface. -/
theorem exists_interface_equiv (ι : Type u) [Fintype ι] :
    ∃ R : InterfaceProg Sym, Nonempty (ι ≃ R.symbols) :=
  ⟨Interface.ofEmbedding (choosePlace ι) fun _ => .pos,
    ⟨Interface.ofEmbeddingEquiv (choosePlace ι)⟩⟩

/-- The placement of `{b}` and of `R` that defines the decoder. -/
noncomputable def decPlace (b : Sym) (R : Interface Sym) :
    (InterfaceCfg.positive b).symbols ⊕ R.symbols ↪ Sym :=
  choosePlace _

/-- The placement of the domain and of the codomain `{b}` that defines the symmetriser. -/
noncomputable def symmPlace (b : Sym) :
    (InterfaceCfg.positive b).symbols ⊕ (InterfaceCfg.positive b).symbols ↪ Sym :=
  choosePlace _

/-- The placement of `S`, of `R` and of `{b}`, on pairwise distinct symbols, that defines the
packing. -/
noncomputable def packPlace (S R : Interface Sym) (b : Sym) :
    (S.symbols ⊕ R.symbols) ⊕ (InterfaceCfg.positive b).symbols ↪ Sym :=
  choosePlace _

/-- The places of `S` in `packPlace`. -/
noncomputable def packPlaceS (S R : Interface Sym) (b : Sym) : S.symbols ↪ Sym :=
  (Embedding.inl.trans Embedding.inl).trans (packPlace S R b)

/-- The places of `R` in `packPlace`. -/
noncomputable def packPlaceR (S R : Interface Sym) (b : Sym) : R.symbols ↪ Sym :=
  (Embedding.inr.trans Embedding.inl).trans (packPlace S R b)

/-- The place of `b` in `packPlace`. -/
noncomputable def packPlaceB (S R : Interface Sym) (b : Sym) :
    (InterfaceCfg.positive b).symbols ↪ Sym :=
  Embedding.inr.trans (packPlace S R b)

/-- The places of `S` and of `R` are distinct. -/
theorem packPlaceS_ne_packPlaceR (S R : Interface Sym) (b : Sym) :
    ∀ x y, packPlaceS S R b x ≠ packPlaceR S R b y := fun x y h =>
  Sum.inl_ne_inr (Sum.inl_injective ((packPlace S R b).injective
    (show packPlace S R b (.inl (.inl x)) = packPlace S R b (.inl (.inr y)) from h)))

/-- The places of `S` and of `b` are distinct. -/
theorem packPlaceS_ne_packPlaceB (S R : Interface Sym) (b : Sym) :
    ∀ x y, packPlaceS S R b x ≠ packPlaceB S R b y := fun x y h =>
  Sum.inl_ne_inr ((packPlace S R b).injective
    (show packPlace S R b (.inl (.inl x)) = packPlace S R b (.inr y) from h))

/-- The places of `b` and of `R` are distinct. -/
theorem packPlaceB_ne_packPlaceR (S R : Interface Sym) (b : Sym) :
    ∀ x y, packPlaceB S R b x ≠ packPlaceR S R b y := fun x y h =>
  Sum.inr_ne_inl ((packPlace S R b).injective
    (show packPlace S R b (.inr x) = packPlace S R b (.inl (.inr y)) from h))

end Choice

/-! ## The decoder, the symmetriser and the packing in `Prog` -/

section Morphisms

variable {Sym : Type u} (nil : Sym) [Infinite Sym] {ι : Type u} [Fintype ι]

/-- **The decoder** `dec(R) : {b} → R` (Paper III at main e351704d, Definition 7.9, LOG-095),
for every interface `R` and every enumeration `e` of its symbols, for `Sym` infinite, a morphism
of `Prog`: read along any placement, the decoder `decSeries` on the place of `b` and the places
of the symbols of `R`, in the order of `e` (`toSym_decProg`). -/
noncomputable def decProg (b : Sym) (R : InterfaceProg Sym) (e : ι ≃ R.symbols) :
    InterfaceProg.of (InterfaceCfg.positive b) ⟶ R :=
  InterfaceProg.ofSym (decPlace b R)
    (CfgSeries.toSeries (decSeries nil (decPlace b R (.inl (oneSymbol b)))
      (fun a => decPlace b R (.inr (e a))) fun a => R.sign (e a)))
    (liesOn_decSeries nil (mem_homHeads_inl (decPlace b R) (oneSymbol b))
      fun a => mem_homHeads_inr (decPlace b R) (e a))

/-- **Read along any placement**, the decoder is `decSeries` on the place of `b` and the places
of the symbols of `R`, in the order of `e`. -/
theorem toSym_decProg (b : Sym) (R : InterfaceProg Sym) (e : ι ≃ R.symbols)
    (j : (InterfaceCfg.positive b).symbols ⊕ R.symbols ↪ Sym) :
    InterfaceProg.toSym j (decProg nil b R e) =
      CfgSeries.toSeries (decSeries nil (j (.inl (oneSymbol b))) (fun a => j (.inr (e a)))
        fun a => R.sign (e a)) := by
  obtain ⟨π, hπ⟩ := exists_perm_comp_eq (decPlace b R) j
  obtain rfl : j = (decPlace b R).trans π.toEmbedding := DFunLike.ext _ _ fun x => (hπ x).symm
  rw [InterfaceProg.toSym_trans, decProg, InterfaceProg.toSym_ofSym, Equiv.coe_toEmbedding,
    Series.map_toSeries, relabel_decSeries]
  rfl

variable [DecidableEq ι]

variable (ι) in
/-- **The symmetriser** `symm(R) : {b} → {b}` (Paper III at main e351704d, Definition 7.9,
LOG-095), for the interfaces `R` whose symbols are enumerated by `ι`, for `Sym` infinite, a
morphism of `Prog`: read along any placement, the symmetriser `symmSeries` on the places of its
domain and of its codomain (`toSym_symmProg`). It depends on `R` only through `ι`. -/
noncomputable def symmProg (b : Sym) :
    InterfaceProg.of (InterfaceCfg.positive b) ⟶ InterfaceProg.of (InterfaceCfg.positive b) :=
  InterfaceProg.ofSym (symmPlace b)
    (CfgSeries.toSeries (symmSeries nil (symmPlace b (.inl (oneSymbol b)))
      (symmPlace b (.inr (oneSymbol b))) ι))
    (liesOn_symmSeries nil (mem_homHeads_inl (symmPlace b) (oneSymbol b))
      (mem_homHeads_inr (symmPlace b) (oneSymbol b)))

/-- **Read along any placement**, the symmetriser is `symmSeries` on the places of its domain
and of its codomain. -/
theorem toSym_symmProg (b : Sym)
    (j : (InterfaceCfg.positive b).symbols ⊕ (InterfaceCfg.positive b).symbols ↪ Sym) :
    InterfaceProg.toSym j (symmProg nil ι b) =
      CfgSeries.toSeries
        (symmSeries nil (j (.inl (oneSymbol b))) (j (.inr (oneSymbol b))) ι) := by
  obtain ⟨π, hπ⟩ := exists_perm_comp_eq (symmPlace b) j
  obtain rfl : j = (symmPlace b).trans π.toEmbedding := DFunLike.ext _ _ fun x => (hπ x).symm
  rw [InterfaceProg.toSym_trans, symmProg, InterfaceProg.toSym_ofSym, Equiv.coe_toEmbedding,
    Series.map_toSeries, relabel_symmSeries]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- A head of a morphism `S → R` read along `packPlaceS` and `packPlaceR`, off the places of
`R`, is a head of a morphism `S → {b}` read along `packPlaceS` and `packPlaceB`. -/
theorem mem_homHeads_packPlace (b : Sym) {S R : InterfaceProg Sym} (e : ι ≃ R.symbols)
    {p : Sign × Sym}
    (hp : p ∈ CalculusProg.homHeads (R := Interface.toProg S) (S := Interface.toProg R)
      (sumElimEmbedding (packPlaceS S R b) (packPlaceR S R b) (packPlaceS_ne_packPlaceR S R b)))
    (hpR : p.2 ∉ Set.range fun a => packPlaceR S R b (e a)) :
    p ∈ CalculusProg.homHeads (R := Interface.toProg S)
      (S := Interface.toProg (InterfaceProg.of (InterfaceCfg.positive b)))
      (sumElimEmbedding (packPlaceS S R b) (packPlaceB S R b)
        (packPlaceS_ne_packPlaceB S R b)) := by
  obtain ⟨x, hx, hs⟩ := hp
  rcases x with a | c
  · exact ⟨.inl a, hx, hs⟩
  · exact absurd ⟨e.symm c, (congrArg (packPlaceR S R b) (e.apply_symm_apply c)).trans hx⟩ hpR

/-- **The packing** `pk_R(f) : S → {b}` of a morphism `f : S → R` (Paper III at main e351704d,
Definition 7.9, LOG-095), for all interfaces `S` and `R` and every enumeration `e` of the
symbols of `R`, for `Sym` infinite, a morphism of `Prog`: read along `packPlaceS` and
`packPlaceB`, the packing, on the places `packPlaceR` of `R` in the order of `e` and into the
place of `b`, of the reading of `f` along `packPlaceS` and `packPlaceR` (`toSym_packProg`). -/
noncomputable def packProg (b : Sym) {S R : InterfaceProg Sym} (e : ι ≃ R.symbols)
    (f : S ⟶ R) : S ⟶ InterfaceProg.of (InterfaceCfg.positive b) :=
  InterfaceProg.ofSym
    (sumElimEmbedding (packPlaceS S R b) (packPlaceB S R b) (packPlaceS_ne_packPlaceB S R b))
    (packSeries nil (fun a => packPlaceR S R b (e a)) (packPlaceB S R b (oneSymbol b))
      (InterfaceProg.toSym (sumElimEmbedding (packPlaceS S R b) (packPlaceR S R b)
        (packPlaceS_ne_packPlaceR S R b)) f))
    (liesOn_packSeries nil (CalculusProg.toSym_liesOn (R := Interface.toProg S)
        (S := Interface.toProg R) _ f.hom) (fun _ hp hpR => mem_homHeads_packPlace b e hp hpR)
      (mem_homHeads_inr _ (oneSymbol b)))

/-- Read along `packPlaceS` and `packPlaceB`, the packing of `f` is the packing of the reading of
`f` along `packPlaceS` and `packPlaceR`. -/
theorem toSym_packProg (b : Sym) {S R : InterfaceProg Sym} (e : ι ≃ R.symbols) (f : S ⟶ R) :
    InterfaceProg.toSym
        (sumElimEmbedding (packPlaceS S R b) (packPlaceB S R b) (packPlaceS_ne_packPlaceB S R b))
        (packProg nil b e f) =
      packSeries nil (fun a => packPlaceR S R b (e a)) (packPlaceB S R b (oneSymbol b))
        (InterfaceProg.toSym (sumElimEmbedding (packPlaceS S R b) (packPlaceR S R b)
          (packPlaceS_ne_packPlaceR S R b)) f) :=
  InterfaceProg.toSym_ofSym _ _ _

/-- **The packing has one output**: `pk_R(f) ∈ Kc(S, {b})`. -/
theorem oneOutput_packProg (b : Sym) {S R : InterfaceProg Sym} (e : ι ≃ R.symbols)
    (f : S ⟶ R) : InterfaceProg.oneOutputHoms (packProg nil b e f) := by
  refine (InterfaceProg.oneOutputHoms_iff _).2 ((InterfaceCfg.oneOutput_iff
    (sumElimEmbedding (packPlaceS S R b) (packPlaceB S R b) (packPlaceS_ne_packPlaceB S R b))
    _).1 fun D hD => ?_)
  rw [toSym_packProg] at hD
  rw [range_inr_positive]
  refine length_literalsOn_packSeries nil (fun E hE p hp => ?_) hD
  rcases heads_toSym (packPlaceS_ne_packPlaceR S R b) f hE hp with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact packPlaceS_ne_packPlaceB S R b c _
  · exact (packPlaceB_ne_packPlaceR S R b _ c).symm

/-- **The symmetriser is the packing of the decoder** (Paper III at main e351704d, the remark
after Definition 7.9), for `Sym` infinite: `pk_R(dec(R)) = symm(R)`. -/
theorem packProg_decProg (b : Sym) (R : InterfaceProg Sym) (e : ι ≃ R.symbols) :
    packProg nil b e (decProg nil b R e) = symmProg nil ι b := by
  refine InterfaceProg.hom_ext_at (sumElimEmbedding _ _
    (packPlaceS_ne_packPlaceB (InterfaceProg.of (InterfaceCfg.positive b)) R b)) ?_
  rw [toSym_packProg, toSym_decProg, toSym_symmProg]
  exact packSeries_decSeries nil
    (show Function.Injective fun a => packPlaceR (InterfaceProg.of (InterfaceCfg.positive b)) R b
      (e a) from (packPlaceR _ R b).injective.comp e.injective) _ _
    fun a h => packPlaceS_ne_packPlaceR _ R b _ (e a) h.symm

variable (ι) in
/-- `symm(R)` has one output. -/
theorem oneOutput_symmProg (b : Sym) : InterfaceProg.oneOutputHoms (symmProg nil ι b) := by
  obtain ⟨R, ⟨e⟩⟩ := exists_interface_equiv (Sym := Sym) ι
  exact packProg_decProg nil b R e ▸ oneOutput_packProg nil b e (decProg nil b R e)

/-- **Lemma 7.10 (1)** (Paper III at main e351704d, LOG-096), for all interfaces `S` and `R` and
every enumeration `e` of the symbols of `R`, for `Sym` infinite: `dec(R) ∘ pk_R(f) = f`, that is
`packProg f ≫ decProg = f` in diagrammatic order. -/
theorem packProg_comp_decProg (b : Sym) {S R : InterfaceProg Sym} (e : ι ≃ R.symbols)
    (f : S ⟶ R) : packProg nil b e f ≫ decProg nil b R e = f := by
  classical
  have hSR := packPlaceS_ne_packPlaceR S R b
  have hSB := packPlaceS_ne_packPlaceB S R b
  have hBR := packPlaceB_ne_packPlaceR S R b
  refine InterfaceProg.hom_ext_at (sumElimEmbedding _ _ hSR) ?_
  rw [InterfaceProg.toSym_comp_at _ _ _ hSB hSR hBR, toSym_packProg, toSym_decProg,
    range_positive]
  refine execution_packSeries_add_decSeries nil
    (show Function.Injective fun a => packPlaceR S R b (e a) from
      (packPlaceR S R b).injective.comp e.injective)
    (fun a => R.sign (e a)) (fun a h => hBR _ _ h.symm) (fun E hE p hp => ?_)
    (fun E hE p hp a hpa => ?_)
  · rcases heads_toSym hSR f hE hp with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact hSB c _
    · exact (hBR _ c).symm
  · rcases heads_toSym hSR f hE hp with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact absurd hpa (hSR c (e a))
    · exact congrArg R.sign ((packPlaceR S R b).injective hpa)

/-- **Lemma 7.10 (2)** (Paper III at main e351704d, LOG-096), for all interfaces `S` and `R` and
every enumeration `e` of the symbols of `R`, for `Sym` infinite: for `h ∈ Kc(S, {b})`,
`pk_R(dec(R) ∘ h) = symm(R) ∘ h`, that is `packProg (h ≫ decProg) = h ≫ symmProg` in
diagrammatic order. The middle `{b}` is read on a symbol of its own. -/
theorem packProg_comp_eq_comp_symmProg (b : Sym) {S R : InterfaceProg Sym} (e : ι ≃ R.symbols)
    {h : S ⟶ InterfaceProg.of (InterfaceCfg.positive b)} (hh : InterfaceProg.oneOutputHoms h) :
    packProg nil b e (h ≫ decProg nil b R e) = h ≫ symmProg nil ι b := by
  classical
  have hSR := packPlaceS_ne_packPlaceR S R b
  have hSB := packPlaceS_ne_packPlaceB S R b
  obtain ⟨jβ, hjβ⟩ := Interface.exists_embedding_avoid (InterfaceCfg.positive b).symbols
    (Finset.univ.map (packPlace S R b))
  have hβ : ∀ x y, packPlace S R b x ≠ jβ y := fun x y hxy =>
    hjβ y (hxy ▸ Finset.mem_map_of_mem (packPlace S R b) (Finset.mem_univ x))
  have hSβ : ∀ x y, packPlaceS S R b x ≠ jβ y := fun x y => hβ (.inl (.inl x)) y
  have hβR : ∀ x y, jβ x ≠ packPlaceR S R b y := fun x y hxy => hβ (.inl (.inr y)) x hxy.symm
  have hβB : ∀ x y, jβ x ≠ packPlaceB S R b y := fun x y hxy => hβ (.inr y) x hxy.symm
  refine InterfaceProg.hom_ext_at (sumElimEmbedding _ _ hSB) ?_
  rw [toSym_packProg, InterfaceProg.toSym_comp_at _ _ _ hSβ hSR hβR,
    InterfaceProg.toSym_comp_at _ _ _ hSβ hSB hβB, toSym_decProg, toSym_symmProg,
    range_positive]
  refine packSeries_execution_decSeries nil
    (show Function.Injective fun a => packPlaceR S R b (e a) from
      (packPlaceR S R b).injective.comp e.injective)
    (fun a => R.sign (e a)) (fun a hxy => hβR _ _ hxy.symm) (fun hxy => hβB _ _ hxy.symm)
    (fun F hF => ?_) (fun F hF p hp => ?_)
  · have h1 := (InterfaceCfg.oneOutput_iff (sumElimEmbedding (packPlaceS S R b) jβ hSβ) h).2
      ((InterfaceProg.oneOutputHoms_iff h).1 hh) F hF
    rwa [range_inr_positive] at h1
  · rcases heads_toSym hSβ h hF hp with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨fun hc => absurd hc (hSβ c _), fun a => hSR c (e a)⟩
    · exact ⟨fun _ => rfl, fun a => hβR c (e a)⟩

/-- **Lemma 7.10 (3)**, decoding the symmetriser (Paper III at main e351704d, LOG-096), for `Sym`
infinite: `dec(R) ∘ symm(R) = dec(R)`, that is `symmProg ≫ decProg = decProg` in diagrammatic
order. -/
theorem symmProg_comp_decProg (b : Sym) (R : InterfaceProg Sym) (e : ι ≃ R.symbols) :
    symmProg nil ι b ≫ decProg nil b R e = decProg nil b R e := by
  rw [← packProg_decProg nil b R e, packProg_comp_decProg]

/-- `symm(R) ∘ pk_R(f) = pk_R(f)`: the symmetriser fixes the packing. -/
theorem packProg_comp_symmProg (b : Sym) {S R : InterfaceProg Sym} (e : ι ≃ R.symbols)
    (f : S ⟶ R) : packProg nil b e f ≫ symmProg nil ι b = packProg nil b e f := by
  rw [← packProg_comp_eq_comp_symmProg nil b e (oneOutput_packProg nil b e f),
    packProg_comp_decProg]

variable (ι) in
/-- **Lemma 7.10 (3)**, the symmetriser is idempotent (Paper III at main e351704d, LOG-096), for
`Sym` infinite: `symm(R) ∘ symm(R) = symm(R)`. -/
theorem symmProg_comp_symmProg (b : Sym) :
    symmProg nil ι b ≫ symmProg nil ι b = symmProg nil ι b := by
  obtain ⟨R, ⟨e⟩⟩ := exists_interface_equiv (Sym := Sym) ι
  rw [← packProg_comp_eq_comp_symmProg nil b e (oneOutput_symmProg nil ι b),
    symmProg_comp_decProg, packProg_decProg]

/-- **Lemma 7.10 (3)**, the bijection (Paper III at main e351704d, LOG-096), for `Sym` infinite:
`h ↦ dec(R) ∘ h` is a bijection from the `h ∈ Kc(S, {b})` with `symm(R) ∘ h = h` onto
`Prog(S, R)`, with the inverse `pk_R`. -/
noncomputable def packEquiv (b : Sym) (S R : InterfaceProg Sym) (e : ι ≃ R.symbols) :
    {h : S ⟶ InterfaceProg.of (InterfaceCfg.positive b) //
      InterfaceProg.oneOutputHoms h ∧ h ≫ symmProg nil ι b = h} ≃ (S ⟶ R) where
  toFun h := h.1 ≫ decProg nil b R e
  invFun f := ⟨packProg nil b e f, oneOutput_packProg nil b e f, packProg_comp_symmProg nil b e f⟩
  left_inv h := Subtype.ext ((packProg_comp_eq_comp_symmProg nil b e h.2.1).trans h.2.2)
  right_inv f := packProg_comp_decProg nil b e f

/-- The bijection of Lemma 7.10 (3) is `h ↦ dec(R) ∘ h`. -/
theorem packEquiv_apply (b : Sym) (S R : InterfaceProg Sym) (e : ι ≃ R.symbols)
    (h : {h : S ⟶ InterfaceProg.of (InterfaceCfg.positive b) //
      InterfaceProg.oneOutputHoms h ∧ h ≫ symmProg nil ι b = h}) :
    packEquiv nil b S R e h = h.1 ≫ decProg nil b R e :=
  rfl

/-- The inverse of the bijection of Lemma 7.10 (3) is `pk_R`. -/
theorem packEquiv_symm_apply (b : Sym) (S R : InterfaceProg Sym) (e : ι ≃ R.symbols)
    (f : S ⟶ R) : ((packEquiv nil b S R e).symm f).1 = packProg nil b e f :=
  rfl

/-- **Lemma 7.10 (4)** (Paper III at main e351704d, LOG-096), for all interfaces `Q`, `S` and
`R` and every enumeration `e` of the symbols of `R`, for `Sym` infinite: for `g ∈ Kc(Q, S)`,
`pk_R(f ∘ g) = pk_R(f) ∘ g`, that is `packProg (g ≫ f) = g ≫ packProg f` in diagrammatic
order. -/
theorem packProg_comp (b : Sym) {Q S R : InterfaceProg Sym} (e : ι ≃ R.symbols) {g : Q ⟶ S}
    (hg : InterfaceProg.oneOutputHoms g) (f : S ⟶ R) :
    packProg nil b e (g ≫ f) = g ≫ packProg nil b e f := by
  have hk : InterfaceProg.oneOutputHoms (g ≫ packProg nil b e f) :=
    MorphismProperty.comp_mem _ g _ hg (oneOutput_packProg nil b e f)
  calc packProg nil b e (g ≫ f)
      = packProg nil b e ((g ≫ packProg nil b e f) ≫ decProg nil b R e) := by
        rw [Category.assoc, packProg_comp_decProg]
    _ = (g ≫ packProg nil b e f) ≫ symmProg nil ι b :=
        packProg_comp_eq_comp_symmProg nil b e hk
    _ = g ≫ packProg nil b e f := by rw [Category.assoc, packProg_comp_symmProg]

end Morphisms

end CfgPacking

end Contraction.AtOne
