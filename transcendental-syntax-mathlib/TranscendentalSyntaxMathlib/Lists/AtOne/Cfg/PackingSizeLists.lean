import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.CodeEncoders
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Packing

/-!
# The packing and the decoder of every interface, on series

Paper III (Logic) at main e351704d: the decoder, the symmetriser and the packing of
Definition 7.9 (LOG-095) for every interface `R`, on series; Lemma 7.10 (LOG-096) (1) and (2)
for series; and the remark after Definition 7.9, `symm(R) = pk_R(dec(R))`. The symbols of `R` are
an index type `ι`, with the symbol `sym a` and the sign `sg a` of each `a` in `ι`, as in
`Lists/AtOne/Cfg/CodeEncoders.lean`, whose codes of size lists (`CfgCodes.sizeCode`, listing the
symbols in the order of `Finset.univ.toList`) and numbering of places (`CfgCodes.numbering`) this
module uses. The packing goes into a symbol `b` with the sign `+`, and `nil` is the symbol of the
empty list. `Lists/AtOne/Cfg/Packing.lean` proves the same for one symbol.

* **Literals symbol by symbol.** For a family `u` of terms over the places of a size list,
  `[a^±(u_p) : p]` lists the literals symbol by symbol, in the order of the codes
  (`CfgPacking.litList`). For `sym` injective, its arguments on `sym a` are the terms at the
  places of `a` (`CfgPacking.argsAt_litList`), and a configuration whose literals on each `sym a`
  have the sign `sg a` is its items off the symbols and its literals, in any order within each
  symbol (`CfgPacking.mk_offList_append_litList`).
* **The packing** of a list (`CfgPacking.packList`): with `t` the arguments of its literals on
  the symbols, at the places of its size list (`CfgPacking.argsOf`), and `L` its other items,
  `(1/|G_n|) ∑_ξ [L, b⁺(c_n(t ξ))]`, over the families `ξ` of permutations of the places of each
  symbol, with `|G_n| = ∏_a n_a!` (`CfgPacking.packFun`). Another order of the list, or a
  renaming of its variables, keeps it (`CfgPacking.packList_perm`,
  `CfgPacking.packList_map_rename`), so it is the packing of a configuration (`CfgPacking.pack`,
  `CfgPacking.pack_mk`), as the remark after Definition 7.9 says; the packing of a series is
  `pk(σ) = ∑_E σ(E) pk(E)` (`CfgPacking.packSeries`).
* **The decoder** `dec = ∑_n [b⁻(c_n(y)), a^±(y_p) : p]` (`CfgPacking.decSeries`): its clauses
  are those of the averaged decoder `CfgCodes.adecSum`, each with the weight `1`
  (`CfgPacking.ofFamily_adecClause`). **The symmetriser**
  `symm = ∑_n (1/|G_n|) ∑_ξ [b⁻(c_n(y)), b'⁺(c_n(y ξ))]` (`CfgPacking.symmSeries`), with its
  codomain on a copy `b'` of `b`.
* **Lemma 7.10 (1), for series**: when the symbols are distinct and other than `b`, `σ` has no
  literal on `b` and its literals on each `sym a` have the sign `sg a`, `(pk(σ) + dec)_{b} = σ`
  (`CfgPacking.execution_packSeries_add_decSeries`). A packed clause meets a decoder clause on
  its literal on `b`, codes unify only for equal size lists, and decoding `[L, b⁺(c_n(t ξ))]`
  gives back the clause, once for each `ξ`, with the weight `σ(E)/|G_n|`
  (`CfgPacking.capping_pack_dec_iff`, `CfgPacking.tsum_packIndex_eq`).
* **The symmetriser is the packing of the decoder**: `pk(dec) = symm`, the packing into `b'`
  (`CfgPacking.packSeries_decSeries`).
* **Lemma 7.10 (2), for series**: when each clause of `τ` has one literal on `b`, with the sign
  `+`, and none on the symbols, `pk((τ + dec)_{b}) = (τ + symm)_{b}`, with the packing and the
  symmetriser into a copy `b'` of `b` with `b' ≠ b`
  (`CfgPacking.packSeries_execution_decSeries`).

The codes list the symbols in the order of `Finset.univ.toList` on `ι`, as the codes of Paper III
list them in the order of an enumeration `a_1, …, a_k`. Every enumeration is that order for some
`ι` and injective `sym`: for `ι = ULift (Fin k)`, send the `i`-th element of `Finset.univ.toList`
to `a_i`. So the statements hold for every enumeration.

Not here: Lemma 7.10 (3) and (4), and the readings as morphisms of `Prog`, which
`Lists/AtOne/Cfg/PackingInterfaceMorphisms.lean` gives for every interface.

Package declarations used: `capLiteral`, `cappedClause`, `item_rename_subst_of_vars`,
`mem_heads_of_mem_out`, `mk_map_rename_of_injective`, `not_mem_offList`, `offList` (from
`Lists/AtOne/Cappings.lean`); `CfgCodes.Place`, `CfgCodes.adecClause`,
`CfgCodes.eq_of_subst_sizeCode_eq`, `CfgCodes.numbering`, `CfgCodes.numbering_injective`,
`CfgCodes.principal_sizeCode`, `CfgCodes.sizeCode`, `CfgCodes.subst_sizeCode` (from
`Lists/AtOne/Cfg/CodeEncoders.lean`); `CfgCodes.argsAt`, `CfgCodes.argsAt_eq_nil`,
`CfgCodes.argsAt_ofFn`, `CfgCodes.capEquation`, `CfgCodes.capping₁`,
`CfgCodes.exists_eq_of_mem_vars_rename`, `CfgCodes.exists_equiv_get_of_perm`,
`CfgCodes.exists_of_literal_mem_map`, `CfgCodes.exists_principal_of_solvable₁`,
`CfgCodes.literalsOn_map_rename`, `CfgCodes.mk_resolvent_capping₁`, `CfgCodes.offList_map_rename`,
`CfgCodes.oneHub`, `CfgCodes.presents_oneHub`, `CfgCodes.solvable_capping₁_iff`,
`CfgCodes.tsum_mul_fiber`, `CfgCodes.tsum_subtype_eq_ite`, `Programme.series_apply_eq_tsum`,
`Series.execution_add_caps₁`, `Series.single_apply_eq_mul` (from `Lists/AtOne/Cfg/Packing.lean`);
`CfgSeries`, `CfgSeries.single`, `CfgSeries.single_apply_of_ne`, `CfgSeries.single_apply_self`,
`CfgSeries.smul_apply`, `CfgSeries.sum_apply`, `CfgSeries.toSeries`, `CfgSeries.tsum_apply` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgWires.unifier`, `CfgWires.unifier_apply`,
`CfgWires.unifier_apply_of_not_mem` (from `Lists/AtOne/Cfg/Wires.lean`); `isOn`, `literalsOn`,
`map_literalsOn`, `signedLiteral` (from `Lists/AtOne/Identity.lean`); `Series.single` (from
`Lists/AtOne/Scalars.lean`); `Programme`, `Programme.Presents`, `Series`, `Series.execution`,
`Configuration.heads`, `Configuration.mk_out`, `Configuration.out` (from `Lists/AtOne/Series.lean`);
`Configuration`, `Configuration.mk`, `Configuration.mk_eq_mk`, `Configuration.mk_map_rename`,
`Configuration.mk_perm`, `Configuration.ofFamily` (from
`Lists/ConfigurationAlgebra/Configuration.lean`).

Core declarations used: `Clause`, `FiniteUnification.Principal`, `Interaction.Solvable`,
`Interaction.resolvent`, `Item`, `Item.literal`, `Item.rename`, `Item.subst`, `Item.term`,
`Literal.sign`, `Literal.symbol`, `Programme`, `Sign`, `Sign.neg`, `Sign.pos`, `Term`,
`Term.rename`, `Term.subst`, `Term.var`, `slot`, `slot_inj`.
-/

universe u

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification CategoryTheory Contraction.Logic
open scoped ENNReal

/-- Renaming the variables of the code of a size list renames its terms. -/
theorem CfgCodes.rename_sizeCode {Sym : Type u} (nil : Sym) {ι : Type*} [Fintype ι] (f : ℕ → ℕ)
    {n : ι → ℕ} (t : CfgCodes.Place n → Term Sym) :
    (CfgCodes.sizeCode nil t).rename f = CfgCodes.sizeCode nil fun p => (t p).rename f :=
  CfgCodes.subst_sizeCode nil _ t

namespace CfgPacking

/-! ## Literals symbol by symbol -/

section Blocks

variable {Sym : Type u} {ι : Type*} [Fintype ι]

/-- The literals `a^±(u_{a,1}), …, a^±(u_{a,n_a})` of a family `u` of terms over the places of a
size list, symbol by symbol in the order of `Finset.univ.toList`, the order of the codes: a
literal of the symbol `sym a` with the sign `sg a` at each place `(a, j)`. -/
noncomputable def litList (sym : ι → Sym) (sg : ι → Sign) {n : ι → ℕ}
    (u : CfgCodes.Place n → Term Sym) : Clause Sym :=
  (Finset.univ : Finset ι).toList.flatMap fun a =>
    List.ofFn fun j : Fin (n a) => .literal ⟨sg a, sym a, u ⟨a, j⟩⟩

/-- Renaming and substituting the literals of a family renames and substitutes its terms. -/
theorem map_litList (sym : ι → Sym) (sg : ι → Sign) {n : ι → ℕ}
    (u : CfgCodes.Place n → Term Sym) (f : ℕ → ℕ) (μ : ℕ → Term Sym) :
    (litList sym sg u).map (fun x => (x.rename f).subst μ) =
      litList sym sg fun p => ((u p).rename f).subst μ := by
  rw [litList, litList, List.map_flatMap]
  congr 1
  funext a
  rw [List.map_ofFn]
  rfl

/-- Renaming the literals of a family renames its terms. -/
theorem litList_map_rename (sym : ι → Sym) (sg : ι → Sign) {n : ι → ℕ}
    (u : CfgCodes.Place n → Term Sym) (f : ℕ → ℕ) :
    (litList sym sg u).map (Item.rename f) = litList sym sg fun p => (u p).rename f := by
  rw [litList, litList, List.map_flatMap]
  congr 1
  funext a
  rw [List.map_ofFn]
  rfl

/-- The arguments on `c` of a list of blocks are those of the blocks, in order. -/
theorem argsAt_flatMap {α : Type*} (c : Sym) (l : List α) (F : α → Clause Sym) :
    CfgCodes.argsAt c (l.flatMap F) = l.flatMap fun x => CfgCodes.argsAt c (F x) := by
  rw [CfgCodes.argsAt, literalsOn, List.filterMap_flatMap, List.map_flatMap]
  rfl

/-- The arguments on `c` of two lists, one after the other. -/
theorem argsAt_append (c : Sym) (K K' : Clause Sym) :
    CfgCodes.argsAt c (K ++ K') = CfgCodes.argsAt c K ++ CfgCodes.argsAt c K' := by
  rw [CfgCodes.argsAt, literalsOn, List.filterMap_append, List.map_append]
  rfl

/-- Joining the blocks of a list without repetition, all empty but the block of `a`, gives the
block of `a`. -/
theorem flatMap_eq_of_eq_nil {α β : Type*} {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l)
    {F : α → List β} (hF : ∀ x ∈ l, x ≠ a → F x = []) : l.flatMap F = F a := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.flatMap_cons]
    obtain ⟨hx, hl'⟩ := List.nodup_cons.1 hl
    by_cases hxa : x = a
    · subst hxa
      rw [List.flatMap_eq_nil_iff.2 fun y hy => hF y (List.mem_cons_of_mem _ hy)
        fun h => hx (h ▸ hy), List.append_nil]
    · rw [hF x (List.mem_cons.2 (Or.inl rfl)) hxa, List.nil_append]
      exact ih hl' ((List.mem_cons.1 ha).resolve_left (Ne.symm hxa))
        fun y hy => hF y (List.mem_cons_of_mem _ hy)

/-- **The arguments on `sym a` of the literals of a family** are its terms at the places of `a`,
for `sym` injective. -/
theorem argsAt_litList {sym : ι → Sym} (hsym : Function.Injective sym) (sg : ι → Sign)
    {n : ι → ℕ} (u : CfgCodes.Place n → Term Sym) (a : ι) :
    CfgCodes.argsAt (sym a) (litList sym sg u) = List.ofFn fun j => u ⟨a, j⟩ := by
  classical
  rw [litList, argsAt_flatMap]
  rw [flatMap_eq_of_eq_nil (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ a))
    fun x _ hxa => CfgCodes.argsAt_eq_nil fun l hl => ?_]
  · exact CfgCodes.argsAt_ofFn (sym a) (sg a) fun j => u ⟨a, j⟩
  · obtain ⟨j, hj⟩ := List.mem_ofFn.1 hl
    cases hj
    exact hsym.ne hxa

/-- The literals of a family have no item off the symbols. -/
theorem offList_litList (sym : ι → Sym) (sg : ι → Sign) {n : ι → ℕ}
    (u : CfgCodes.Place n → Term Sym) : offList (Set.range sym) (litList sym sg u) = [] := by
  refine List.filter_eq_nil_iff.2 fun x hx => ?_
  obtain ⟨a, -, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  simp [isOn]

/-- A list with no literal on `A` keeps all its items off `A`. -/
theorem offList_eq_self_of {A : Set Sym} {K : Clause Sym}
    (hK : ∀ l, Item.literal l ∈ K → l.symbol ∉ A) : offList A K = K := by
  refine List.filter_eq_self.2 fun x hx => ?_
  cases x with
  | term t => rfl
  | literal l => simpa [isOn] using hK l hx

/-- **A list is its items off the symbols and its literals on each symbol**, up to order, for
`sym` injective. -/
theorem perm_offList_append_flatMap {sym : ι → Sym} (hsym : Function.Injective sym)
    (K : Clause Sym) :
    (offList (Set.range sym) K ++
      (Finset.univ : Finset ι).toList.flatMap fun a => K.filter (isOn {sym a})).Perm K := by
  classical
  refine List.perm_iff_count.2 fun x => ?_
  rw [List.count_append, List.count_flatMap, Finset.sum_map_toList]
  simp only [Function.comp_apply]
  cases x with
  | term t =>
    rw [offList, List.count_filter (by simp [isOn]), Finset.sum_eq_zero fun a _ =>
      List.count_eq_zero_of_not_mem fun h => by simpa [isOn] using (List.mem_filter.1 h).2,
      add_zero]
  | literal l =>
    by_cases hl : l.symbol ∈ Set.range sym
    · obtain ⟨a₀, ha₀⟩ := hl
      rw [offList, List.count_eq_zero_of_not_mem fun h => by
        have := (List.mem_filter.1 h).2
        simp [isOn] at this
        exact this a₀ ha₀, zero_add]
      rw [Finset.sum_eq_single a₀ (fun a _ ha => List.count_eq_zero_of_not_mem fun h => by
          have := (List.mem_filter.1 h).2
          simp only [isOn, Set.mem_singleton_iff, decide_eq_true_eq] at this
          exact ha (hsym (this.symm.trans ha₀.symm)))
        fun h => absurd (Finset.mem_univ a₀) h]
      exact List.count_filter (by simp [isOn, ha₀])
    · rw [offList, List.count_filter (by simpa [isOn] using hl), Finset.sum_eq_zero fun a _ =>
        List.count_eq_zero_of_not_mem fun h => by
          have := (List.mem_filter.1 h).2
          simp only [isOn, Set.mem_singleton_iff, decide_eq_true_eq] at this
          exact hl ⟨a, this.symm⟩, add_zero]

/-- The literals on `c` of a list whose literals on `c` have the sign `s`, in order: `c^s` of its
arguments on `c`. -/
theorem filter_isOn_eq_ofFn {c : Sym} {s : Sign} {K : Clause Sym}
    (hK : ∀ l, Item.literal l ∈ K → l.symbol = c → l.sign = s) :
    K.filter (isOn {c}) =
      List.ofFn fun j => (.literal ⟨s, c, (CfgCodes.argsAt c K).get j⟩ : Item Sym) := by
  rw [← map_literalsOn (S := ({c} : Set Sym)) (sgn := fun _ => s) fun l hl hc => hK l hl hc]
  refine List.ext_getElem (by simp [CfgCodes.argsAt]) fun k h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem, CfgCodes.argsAt]
  generalize (literalsOn ({c} : Set Sym) K)[k]'(by simpa using h₁) = q
  obtain ⟨⟨c', hc'⟩, t⟩ := q
  obtain rfl : c' = c := hc'
  rfl

/-- **A configuration is its items off the symbols and the literals of its arguments**, permuted
within each symbol, when its literals on each `sym a` have the sign `sg a` and `sym` is
injective. -/
theorem mk_offList_append_litList {sym : ι → Sym} (hsym : Function.Injective sym)
    (sg : ι → Sign) {E : Configuration Sym} (hE : ∀ p ∈ E.heads, ∀ a, p.2 = sym a → p.1 = sg a)
    (ξ : ∀ a, Equiv.Perm (Fin (CfgCodes.argsAt (sym a) E.out).length)) :
    Configuration.mk (offList (Set.range sym) E.out ++
      litList sym sg (n := fun a => (CfgCodes.argsAt (sym a) E.out).length)
        fun p => (CfgCodes.argsAt (sym p.1) E.out).get (ξ p.1 p.2)) = E := by
  have hperm : (litList sym sg (n := fun a => (CfgCodes.argsAt (sym a) E.out).length)
      fun p => (CfgCodes.argsAt (sym p.1) E.out).get (ξ p.1 p.2)).Perm
      ((Finset.univ : Finset ι).toList.flatMap fun a => E.out.filter (isOn {sym a})) := by
    refine List.Perm.flatMap_left _ fun a _ => ?_
    rw [filter_isOn_eq_ofFn fun l hl hc => hE _ (mem_heads_of_mem_out E hl) a hc]
    exact Equiv.Perm.ofFn_comp_perm (ξ a) fun j =>
      (.literal ⟨sg a, sym a, (CfgCodes.argsAt (sym a) E.out).get j⟩ : Item Sym)
  rw [Configuration.mk_perm ((hperm.append_left _).trans (perm_offList_append_flatMap hsym E.out)),
    Configuration.mk_out]

end Blocks

/-! ## The packing of a list -/

section PackingLists

variable {Sym : Type u} (nil : Sym) {ι : Type*}

/-- The arguments of a list at the places of its size list: at `(a, j)`, the argument of its
`j`-th literal on `sym a`. -/
noncomputable def argsOf (sym : ι → Sym) (K : Clause Sym) :
    CfgCodes.Place (fun a => (CfgCodes.argsAt (sym a) K).length) → Term Sym :=
  fun p => (CfgCodes.argsAt (sym p.1) K).get p.2

variable [Fintype ι]

/-- The literal `b⁺(c_n(t))` of a packing, with the code of a size list (Definition 7.9). -/
noncomputable def packItem (b : Sym) {n : ι → ℕ} (t : CfgCodes.Place n → Term Sym) : Item Sym :=
  .literal ⟨.pos, b, CfgCodes.sizeCode nil t⟩

variable [DecidableEq ι]

/-- **The packing of a family of arguments and other items** (Paper III at main e351704d,
Definition 7.9, LOG-095): `(1/|G_n|) ∑_ξ [L, b⁺(c_n(t ξ))]`, over the families `ξ` of
permutations of the places of each symbol, with `(t ξ)_{a,j} = t_{a,ξ_a(j)}` and
`|G_n| = ∏_a n_a!`. -/
noncomputable def packFun (b : Sym) {n : ι → ℕ} (t : CfgCodes.Place n → Term Sym)
    (L : Clause Sym) : Series Sym :=
  fun D => (∏ a, ((n a).factorial : ℝ≥0∞))⁻¹ * ∑ ξ : (∀ a, Equiv.Perm (Fin (n a))),
    Series.single (Configuration.mk (packItem nil b (fun p => t ⟨p.1, ξ p.1 p.2⟩) :: L)) 1 D

/-- Renaming the arguments by bijections of the places of each symbol keeps the packing. -/
theorem packFun_comp_equiv (b : Sym) {n m : ι → ℕ} (e : ∀ a, Fin (n a) ≃ Fin (m a))
    (t : CfgCodes.Place m → Term Sym) (L : Clause Sym) :
    packFun nil b (fun p : CfgCodes.Place n => t ⟨p.1, e p.1 p.2⟩) L = packFun nil b t L := by
  have hnm : n = m := funext fun a => by simpa using Fintype.card_congr (e a)
  subst hnm
  funext D
  simp only [packFun]
  congr 1
  exact Fintype.sum_equiv (Equiv.piCongrRight fun a => Equiv.mulLeft (e a)) _ _ fun ξ => rfl

/-- Permuting the other items keeps the packing. -/
theorem packFun_perm (b : Sym) {n : ι → ℕ} (t : CfgCodes.Place n → Term Sym)
    {L L' : Clause Sym} (h : L.Perm L') : packFun nil b t L = packFun nil b t L' := by
  funext D
  simp only [packFun, Configuration.mk_perm (h.cons _)]

/-- Renaming the variables by a bijection keeps the packing. -/
theorem packFun_rename (b : Sym) (σ : Equiv.Perm ℕ) {n : ι → ℕ}
    (t : CfgCodes.Place n → Term Sym) (L : Clause Sym) :
    packFun nil b (fun p => (t p).rename σ) (L.map (Item.rename σ)) = packFun nil b t L := by
  funext D
  simp only [packFun]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have h : packItem nil b (fun p => (t ⟨p.1, ξ p.1 p.2⟩).rename σ) :: L.map (Item.rename σ) =
      (packItem nil b (fun p => t ⟨p.1, ξ p.1 p.2⟩) :: L).map (Item.rename σ) := by
    simp only [List.map_cons]
    congr 1
    show _ = Item.literal ⟨.pos, b, (CfgCodes.sizeCode nil fun p => t ⟨p.1, ξ p.1 p.2⟩).subst
      fun y => .var (σ y)⟩
    rw [CfgCodes.subst_sizeCode]
    rfl
  rw [h, Configuration.mk_map_rename]

/-- **The packing of a list** on the symbols `sym` into `b` (Paper III at main e351704d,
Definition 7.9, LOG-095): with `t` the arguments of its literals on the symbols, at the places of
its size list, and `L` its other items, `(1/|G_n|) ∑_ξ [L, b⁺(c_n(t ξ))]`. -/
noncomputable def packList (sym : ι → Sym) (b : Sym) (K : Clause Sym) : Series Sym :=
  packFun nil b (argsOf sym K) (offList (Set.range sym) K)

/-- Permuting a list keeps its packing. -/
theorem packList_perm (sym : ι → Sym) (b : Sym) {K K' : Clause Sym} (h : K.Perm K') :
    packList nil sym b K = packList nil sym b K' := by
  have hargs : ∀ a, (CfgCodes.argsAt (sym a) K).Perm (CfgCodes.argsAt (sym a) K') :=
    fun a => (h.filterMap _).map _
  choose π hπ using fun a => CfgCodes.exists_equiv_get_of_perm (hargs a)
  have ht : (fun p : CfgCodes.Place (fun a => (CfgCodes.argsAt (sym a) K).length) =>
      argsOf sym K' ⟨p.1, π p.1 p.2⟩) = argsOf sym K := funext fun p => hπ p.1 p.2
  rw [packList, packList, ← ht, packFun_comp_equiv nil b π (argsOf sym K')]
  exact packFun_perm nil b _ (h.filter _)

/-- Renaming the variables of a list by a bijection keeps its packing. -/
theorem packList_map_rename (sym : ι → Sym) (b : Sym) (σ : Equiv.Perm ℕ) (K : Clause Sym) :
    packList nil sym b (K.map (Item.rename σ)) = packList nil sym b K := by
  have hargs : ∀ a, CfgCodes.argsAt (sym a) (K.map (Item.rename σ)) =
      (CfgCodes.argsAt (sym a) K).map (Term.rename σ) := fun a => by
    rw [CfgCodes.argsAt, CfgCodes.argsAt, CfgCodes.literalsOn_map_rename, List.map_map,
      List.map_map]
    rfl
  have hlen : ∀ a, (CfgCodes.argsAt (sym a) (K.map (Item.rename σ))).length =
      (CfgCodes.argsAt (sym a) K).length := fun a => by rw [hargs, List.length_map]
  have ht : argsOf sym (K.map (Item.rename σ)) = fun p =>
      (argsOf sym K ⟨p.1, finCongr (hlen p.1) p.2⟩).rename σ := by
    funext p
    simp only [argsOf, finCongr_apply, List.get_eq_getElem, Fin.val_cast]
    simp only [hargs, List.getElem_map]
  rw [packList, ht]
  refine (packFun_comp_equiv nil b (fun a => finCongr (hlen a))
    (fun q => (argsOf sym K q).rename σ) _).trans ?_
  rw [CfgCodes.offList_map_rename, packFun_rename]
  rfl

/-- **The packing of a configuration** on the symbols `sym` into `b` (Paper III at main e351704d,
Definition 7.9, LOG-095): the packing of any of its lists (`pack_mk`). -/
noncomputable def pack (sym : ι → Sym) (b : Sym) (E : Configuration Sym) : Series Sym :=
  packList nil sym b E.out

/-- **The packing does not depend on the list** (Paper III at main e351704d, the remark after
Definition 7.9: "another order of the literals on each `a_i` only permutes `G_n`, and a renaming
gives variants, so `pk_R(E)` is well defined"). -/
theorem pack_mk (sym : ι → Sym) (b : Sym) (K : Clause Sym) :
    pack nil sym b (Configuration.mk K) = packList nil sym b K := by
  obtain ⟨σ, hσ⟩ := Configuration.mk_eq_mk.1 (Configuration.mk_out (Configuration.mk K))
  rw [pack, ← packList_map_rename nil sym b σ, packList_perm nil sym b hσ]

/-- **Packing a list** whose literals on the symbols are those of a family `u`, after the other
items `K`: `(1/|G_n|) ∑_ξ [K, b⁺(c_n(u ξ))]`, for `sym` injective. -/
theorem packList_append_litList {sym : ι → Sym} (hsym : Function.Injective sym) (sg : ι → Sign)
    (b : Sym) {K : Clause Sym} (hK : ∀ l, Item.literal l ∈ K → ∀ a, l.symbol ≠ sym a)
    {n : ι → ℕ} (u : CfgCodes.Place n → Term Sym) :
    packList nil sym b (K ++ litList sym sg u) = packFun nil b u K := by
  have hargs : ∀ a, CfgCodes.argsAt (sym a) (K ++ litList sym sg u) =
      List.ofFn fun j => u ⟨a, j⟩ := fun a => by
    rw [argsAt_append, CfgCodes.argsAt_eq_nil fun l hl => hK l hl a, argsAt_litList hsym,
      List.nil_append]
  have hoff : offList (Set.range sym) (K ++ litList sym sg u) = K := by
    rw [offList, List.filter_append, ← offList, ← offList,
      offList_eq_self_of fun l hl h => by obtain ⟨a, ha⟩ := h; exact hK l hl a ha.symm,
      offList_litList,
      List.append_nil]
  rw [packList, hoff]
  have hlen : ∀ a, (CfgCodes.argsAt (sym a) (K ++ litList sym sg u)).length = n a :=
    fun a => by rw [hargs, List.length_ofFn]
  have hget : argsOf sym (K ++ litList sym sg u) = fun p => u ⟨p.1, finCongr (hlen p.1) p.2⟩ := by
    funext p
    simp only [argsOf, finCongr_apply, List.get_eq_getElem]
    simp only [hargs, List.getElem_ofFn]
    rfl
  rw [hget]
  exact packFun_comp_equiv nil b (fun a => finCongr (hlen a)) u K

end PackingLists

/-! ## The decoder, and the packing of a series -/

section Decoding

variable {Sym : Type u} (nil : Sym) {ι : Type u} [Fintype ι]

/-- The places of a size list, symbol by symbol in the order of `Finset.univ.toList`. -/
noncomputable def placeList {κ : Type*} [Fintype κ] (n : κ → ℕ) : List (CfgCodes.Place n) :=
  (Finset.univ : Finset κ).toList.flatMap fun a => List.ofFn fun j : Fin (n a) => ⟨a, j⟩

/-- The places of a size list are listed once each. -/
theorem nodup_placeList {κ : Type*} [Fintype κ] (n : κ → ℕ) : (placeList n).Nodup := by
  refine List.nodup_flatMap.2
    ⟨fun a _ => List.nodup_ofFn.2 fun j j' h => eq_of_heq (Sigma.mk.inj h).2, ?_⟩
  exact (Finset.nodup_toList _).imp fun h x hx hx' => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨j', hj'⟩ := List.mem_ofFn.1 hx'
    exact h (congrArg Sigma.fst hj').symm

/-- Every place of a size list is listed. -/
theorem mem_placeList {κ : Type*} [Fintype κ] (n : κ → ℕ) (p : CfgCodes.Place n) :
    p ∈ placeList n :=
  List.mem_flatMap.2 ⟨p.1, Finset.mem_toList.2 (Finset.mem_univ _), List.mem_ofFn.2 ⟨p.2, rfl⟩⟩

/-- The literals of a family are those of its places, listed. -/
theorem litList_eq_map_placeList {κ : Type*} [Fintype κ] (sym : κ → Sym) (sg : κ → Sign)
    {n : κ → ℕ} (u : CfgCodes.Place n → Term Sym) :
    litList sym sg u = (placeList n).map fun p => .literal ⟨sg p.1, sym p.1, u p⟩ := by
  rw [litList, placeList, List.map_flatMap]
  congr 1
  funext a
  rw [List.map_ofFn]
  rfl

/-- The configuration of a family is that of any list of its indices, each listed once. -/
theorem ofFamily_eq_mk_map {κ : Type*} [Fintype κ] (e : κ → Item Sym) {l : List κ}
    (hl : l.Nodup) (hall : ∀ x, x ∈ l) :
    Configuration.ofFamily e = Configuration.mk (l.map e) := by
  have h : (Finset.univ : Finset κ).val = (l : Multiset κ) :=
    (Multiset.Nodup.ext (Finset.univ : Finset κ).nodup (Multiset.coe_nodup.2 hl)).2 fun x => by
      simp [hall x]
  rw [Configuration.ofFamily, h, Multiset.map_coe]
  rfl

/-- The literal `b⁻(c_n(y))` of the decoder clause of the size list `n`, as a cap on `{b}`, with
the variable `y_p` numbered by `CfgCodes.numbering`. -/
noncomputable def decCap (b : Sym) (n : ι → ℕ) : ({b} : Set Sym) × Term Sym :=
  (⟨b, Set.mem_singleton b⟩,
    CfgCodes.sizeCode nil fun p : CfgCodes.Place n => .var (CfgCodes.numbering n p))

/-- The other items of the decoder clause of the size list `n`: `a^±(y_p)` at each place
`p = (a, j)`. -/
noncomputable def decRest (sym : ι → Sym) (sg : ι → Sign) (n : ι → ℕ) : Clause Sym :=
  litList sym sg fun p : CfgCodes.Place n => .var (CfgCodes.numbering n p)

/-- The decoder clause is the clause `CfgCodes.adecClause` of the averaged decoder: its cap on
`{b}`, then its literals on the symbols. -/
theorem ofFamily_adecClause (b : Sym) (sym : ι → Sym) (sg : ι → Sign) (n : ι → ℕ) :
    Configuration.ofFamily (CfgCodes.adecClause nil b sym sg (CfgCodes.numbering n)) =
      Configuration.mk (capLiteral ({b} : Set Sym) (fun _ => Sign.pos) (decCap nil b n) ::
        decRest sym sg n) := by
  rw [ofFamily_eq_mk_map _ (l := Sum.inr () :: (placeList n).map Sum.inl)
    (List.nodup_cons.2 ⟨by simp, (nodup_placeList n).map Sum.inl_injective⟩) ?_]
  · rw [List.map_cons, List.map_map, decRest, litList_eq_map_placeList]
    rfl
  · rintro (p | ⟨⟩)
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, mem_placeList n p, rfl⟩)
    · exact List.mem_cons.2 (Or.inl rfl)

/-- **The decoder** `dec(R)` (Paper III at main e351704d, Definition 7.9, LOG-095):
`dec = ∑_n [b⁻(c_n(y)), a^±(y_p) : p]`, over the size lists `n`, read in `Sym`, with the symbol
`sym a` and the sign `sg a` for each symbol `a` of `R`; its clauses are those of the averaged
decoder `CfgCodes.adecSum`, each with the weight `1`. -/
noncomputable def decSeries (b : Sym) (sym : ι → Sym) (sg : ι → Sign) : CfgSeries Sym :=
  ∑' n : ι → ℕ, CfgSeries.single
    (Configuration.ofFamily (CfgCodes.adecClause nil b sym sg (CfgCodes.numbering n))) 1

/-- The decoder clauses, read as caps on `{b}`, present the decoder. -/
theorem presents_decSeries (b : Sym) (sym : ι → Sym) (sg : ι → Sign) :
    (⟨fun n => capLiteral ({b} : Set Sym) (fun _ => Sign.pos) (decCap nil b n) ::
        decRest sym sg n, fun _ => 1⟩ : Programme Sym (ι → ℕ)).Presents
      (CfgSeries.toSeries (decSeries nil b sym sg)) := by
  funext D
  rw [Programme.series_apply_eq_tsum]
  simp only [decSeries, CfgSeries.toSeries, CfgSeries.tsum_apply]
  refine tsum_congr fun n => ?_
  rw [ofFamily_adecClause]
  rfl

/-- The indices of the programme that presents the packing of `σ`: a clause of `σ` and a family
of permutations of its arguments on each symbol. -/
abbrev PackIndex (sym : ι → Sym) (σ : Series Sym) : Type u :=
  Σ E : {E : Configuration Sym // σ E ≠ 0},
    ∀ a, Equiv.Perm (Fin (CfgCodes.argsAt (sym a) E.1.out).length)

/-- The literal `b⁺(c_n(t ξ))` of the packing of a clause and a family of permutations, on
`{b}`. -/
noncomputable def packHub (sym : ι → Sym) (b : Sym) {σ : Series Sym} (x : PackIndex sym σ) :
    ({b} : Set Sym) × Term Sym :=
  (⟨b, Set.mem_singleton b⟩,
    CfgCodes.sizeCode nil (n := fun a => (CfgCodes.argsAt (sym a) x.1.1.out).length)
      fun p => argsOf sym x.1.1.out ⟨p.1, x.2 p.1 p.2⟩)

/-- The variables `y_p` of the decoder clause, renamed by its instance `1`, are distinct. -/
theorem slot_numbering_injective {κ : Type*} [Fintype κ] (n : κ → ℕ) :
    Function.Injective fun p : CfgCodes.Place n => slot 1 (CfgCodes.numbering n p) :=
  fun _ _ h => CfgCodes.numbering_injective n (slot_inj.1 h).2

/-- The unifier of a packed clause with the arguments `u` against the decoder clause of their
size list: the variable `y_p` of the cap, renamed by its instance, gets `u_p`, renamed by the
first. -/
noncomputable def packUnifier {n : ι → ℕ} (u : CfgCodes.Place n → Term Sym) : ℕ → Term Sym :=
  CfgWires.unifier (fun p => (u p).rename (slot 0))
    (fun p : CfgCodes.Place n => slot 1 (CfgCodes.numbering n p)) (Equiv.refl _)

/-- `packUnifier u` is a principal unifier of `c_n(u) ≐ c_n(y)`, renamed apart. -/
theorem principal_packUnifier {n : ι → ℕ} (u : CfgCodes.Place n → Term Sym) :
    Principal [((CfgCodes.sizeCode nil u).rename (slot 0),
      (CfgCodes.sizeCode nil fun p : CfgCodes.Place n =>
        (.var (CfgCodes.numbering n p) : Term Sym)).rename (slot 1))] (packUnifier u) := by
  rw [CfgCodes.rename_sizeCode, CfgCodes.rename_sizeCode]
  refine CfgCodes.principal_sizeCode nil (fun p => (u p).rename (slot 0))
    (slot_numbering_injective n) ?_
  rintro p x hx ⟨q, rfl⟩
  obtain ⟨y, hy⟩ := CfgCodes.exists_eq_of_mem_vars_rename hx
  exact absurd (slot_inj.1 hy).1 (by decide)

/-- The residual of a packed clause `[b⁺(c_n(u)), K]` against the decoder clause of the size list
`n`, under `packUnifier u`: `[K, a^±(u_p) : p]`, renamed by the first instance. -/
theorem resid_packUnifier (sym : ι → Sym) (sg : ι → Sign) {n : ι → ℕ}
    (u : CfgCodes.Place n → Term Sym) (K : Clause Sym) :
    K.map (fun x => (x.rename (slot 0)).subst (packUnifier u)) ++
      (decRest sym sg n).map (fun x => (x.rename (slot 1)).subst (packUnifier u)) =
    (K ++ litList sym sg u).map (Item.rename (slot 0)) := by
  rw [List.map_append, decRest, map_litList, litList_map_rename]
  congr 1
  · refine List.map_congr_left fun x _ => item_rename_subst_of_vars fun y _ => ?_
    exact CfgWires.unifier_apply_of_not_mem _ fun ⟨p, hp⟩ => by
      have := (slot_inj.1 hp).1
      omega
  · congr 1
    funext p
    show packUnifier u (slot 1 (CfgCodes.numbering n p)) = (u p).rename (slot 0)
    rw [packUnifier, CfgWires.unifier_apply (slot_numbering_injective n)]
    rfl

variable [DecidableEq ι]

/-- **The packing of a series** on the symbols `sym` into `b` (Paper III at main e351704d,
Definition 7.9, LOG-095): `pk(σ) = ∑_E σ(E) pk(E)`. -/
noncomputable def packSeries (sym : ι → Sym) (b : Sym) (σ : Series Sym) : Series Sym :=
  fun D => ∑' E, σ E * pack nil sym b E D

/-- The packed clauses, each with the weight `σ(E) / |G_n|`, present the packing of `σ`. -/
theorem presents_packSeries (sym : ι → Sym) (b : Sym) (σ : Series Sym) :
    (⟨fun x : PackIndex sym σ => signedLiteral ({b} : Set Sym) (fun _ => Sign.pos)
        (packHub nil sym b x) :: offList (Set.range sym) x.1.1.out,
      fun x => σ x.1.1 *
        (∏ a, ((CfgCodes.argsAt (sym a) x.1.1.out).length.factorial : ℝ≥0∞))⁻¹⟩ :
      Programme Sym (PackIndex sym σ)).Presents (packSeries nil sym b σ) := by
  funext D
  rw [Programme.series_apply_eq_tsum, tsum_sigma']
  have hs : Function.support (fun E => σ E * pack nil sym b E D) ⊆ {E | σ E ≠ 0} :=
    fun E hE => left_ne_zero_of_mul hE
  refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset hs)
  refine tsum_congr fun E => ?_
  simp only [pack, packList, packFun, tsum_fintype]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Series.single_apply_eq_mul, mul_assoc]
  rfl

end Decoding

/-! ## Decoding a packing -/

section DecodePack

variable {Sym : Type u} (nil : Sym) {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The cappings of a packed clause by the decoder clauses: the clause `E` with the permutations
`ξ` and the decoder clause of the size list `m` cap each other, with the residual `D`, exactly
when `m` is the size list of `E` and `D = E`. -/
theorem capping_pack_dec_iff [DecidableEq Sym] {sym : ι → Sym} (hsym : Function.Injective sym)
    {b : Sym} (sg : ι → Sign) {σ : Series Sym}
    (hσ : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, ∀ a, p.2 = sym a → p.1 = sg a)
    (x : PackIndex sym σ × (ι → ℕ)) (D : Configuration Sym) :
    ((decCap nil b x.2).1 = (packHub nil sym b x.1).1 ∧
        (CfgCodes.capping₁ (packHub nil sym b) x.1 x.2).Solvable
          (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun x => [packHub nil sym b x])
            (fun x : PackIndex sym σ => offList (Set.range sym) x.1.1.out) (decCap nil b)
            (decRest sym sg)) ∧
        Configuration.mk ((CfgCodes.capping₁ (packHub nil sym b) x.1 x.2).resolvent
          (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun x => [packHub nil sym b x])
            (fun x : PackIndex sym σ => offList (Set.range sym) x.1.1.out) (decCap nil b)
            (decRest sym sg))) = D) ↔
      x.2 = (fun a => (CfgCodes.argsAt (sym a) x.1.1.1.out).length) ∧ x.1.1.1 = D := by
  obtain ⟨⟨⟨E, hE⟩, ξ⟩, m⟩ := x
  have hres : m = (fun a => (CfgCodes.argsAt (sym a) E.out).length) →
      (CfgCodes.capping₁ (packHub nil sym b) ⟨⟨E, hE⟩, ξ⟩ m).Solvable
          (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun x => [packHub nil sym b x])
            (fun x : PackIndex sym σ => offList (Set.range sym) x.1.1.out) (decCap nil b)
            (decRest sym sg)) ∧
        Configuration.mk ((CfgCodes.capping₁ (packHub nil sym b) ⟨⟨E, hE⟩, ξ⟩ m).resolvent
          (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun x => [packHub nil sym b x])
            (fun x : PackIndex sym σ => offList (Set.range sym) x.1.1.out) (decCap nil b)
            (decRest sym sg))) = E := by
    rintro rfl
    have hμ := principal_packUnifier nil
      (n := fun a => (CfgCodes.argsAt (sym a) E.out).length)
      fun p => argsOf sym E.out ⟨p.1, ξ p.1 p.2⟩
    refine ⟨(CfgCodes.solvable_capping₁_iff _ _).2 ⟨_, hμ.1 _ (List.mem_singleton_self _)⟩, ?_⟩
    rw [CfgCodes.mk_resolvent_capping₁ _ _ hμ, resid_packUnifier,
      mk_map_rename_of_injective (fun _ _ h => (slot_inj.1 h).2)]
    exact mk_offList_append_litList hsym sg (hσ E hE) ξ
  constructor
  · rintro ⟨-, hsolv, hD⟩
    obtain ⟨μ, hμ⟩ := (CfgCodes.solvable_capping₁_iff _ _).1 hsolv
    simp only [CfgCodes.capEquation, packHub, decCap] at hμ
    rw [CfgCodes.rename_sizeCode, CfgCodes.rename_sizeCode] at hμ
    have hm : (fun a => (CfgCodes.argsAt (sym a) E.out).length) = m :=
      CfgCodes.eq_of_subst_sizeCode_eq nil hμ
    exact ⟨hm.symm, (hres hm.symm).2.symm.trans hD⟩
  · rintro ⟨hm, rfl⟩
    exact ⟨rfl, hres hm⟩

omit [DecidableEq ι] in
/-- Summing the weights `σ(E) / |G_n|` of the packed clauses of `D` over their families of
permutations gives `σ(D)`. -/
theorem tsum_packIndex_eq {sym : ι → Sym} (σ : Series Sym) (D : Configuration Sym) :
    ∑' x : {x : PackIndex sym σ × (ι → ℕ) //
        x.2 = (fun a => (CfgCodes.argsAt (sym a) x.1.1.1.out).length) ∧ x.1.1.1 = D},
      σ x.1.1.1.1 *
        (∏ a, ((CfgCodes.argsAt (sym a) x.1.1.1.1.out).length.factorial : ℝ≥0∞))⁻¹ * 1 =
      σ D := by
  classical
  set S : Set (PackIndex sym σ × (ι → ℕ)) :=
    {x | x.2 = (fun a => (CfgCodes.argsAt (sym a) x.1.1.1.out).length) ∧ x.1.1.1 = D} with hS
  set g : PackIndex sym σ × (ι → ℕ) → ℝ≥0∞ := fun y => σ y.1.1.1 *
    (∏ a, ((CfgCodes.argsAt (sym a) y.1.1.1.out).length.factorial : ℝ≥0∞))⁻¹ * 1 with hg
  rw [show (∑' x : {x : PackIndex sym σ × (ι → ℕ) //
        x.2 = (fun a => (CfgCodes.argsAt (sym a) x.1.1.1.out).length) ∧ x.1.1.1 = D},
      σ x.1.1.1.1 *
        (∏ a, ((CfgCodes.argsAt (sym a) x.1.1.1.1.out).length.factorial : ℝ≥0∞))⁻¹ * 1) =
      ∑' x : S, g x from rfl, tsum_subtype S g, tsum_prod', tsum_sigma']
  have hE : ∀ E : {E : Configuration Sym // σ E ≠ 0},
      (∑' (ξ : ∀ a, Equiv.Perm (Fin (CfgCodes.argsAt (sym a) E.1.out).length)) (m : ι → ℕ),
        S.indicator g (⟨E, ξ⟩, m)) = if E.1 = D then σ E.1 else 0 := by
    intro E
    have hm : ∀ ξ : ∀ a, Equiv.Perm (Fin (CfgCodes.argsAt (sym a) E.1.out).length),
        (∑' m : ι → ℕ, S.indicator g (⟨E, ξ⟩, m)) = if E.1 = D then σ E.1 *
          (∏ a, ((CfgCodes.argsAt (sym a) E.1.out).length.factorial : ℝ≥0∞))⁻¹ else 0 := by
      intro ξ
      rw [tsum_eq_single (fun a => (CfgCodes.argsAt (sym a) E.1.out).length) fun m hm => ?_]
      · by_cases h : E.1 = D
        · rw [Set.indicator_of_mem (show ((⟨E, ξ⟩, fun a => (CfgCodes.argsAt (sym a)
            E.1.out).length) : PackIndex sym σ × (ι → ℕ)) ∈ S from ⟨rfl, h⟩), ite_eq_left h]
          simp only [hg, mul_one]
        · rw [Set.indicator_of_notMem (show ((⟨E, ξ⟩, fun a => (CfgCodes.argsAt (sym a)
            E.1.out).length) : PackIndex sym σ × (ι → ℕ)) ∉ S from fun hx => h hx.2),
            ite_eq_right h]
      · exact Set.indicator_of_notMem (show ((⟨E, ξ⟩, m) : PackIndex sym σ × (ι → ℕ)) ∉ S from
          fun hx => hm hx.1) _
    rw [tsum_congr hm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      nsmul_eq_mul]
    simp only [Fintype.card_perm, Fintype.card_fin, Nat.cast_prod]
    split_ifs with h
    · rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (Finset.prod_ne_zero_iff.2 fun a _ => by
        exact_mod_cast (CfgCodes.argsAt (sym a) E.1.out).length.factorial_ne_zero)
        (ENNReal.prod_ne_top fun a _ => ENNReal.natCast_ne_top _), mul_one]
    · rw [mul_zero]
  rw [tsum_congr hE]
  by_cases hD : σ D = 0
  · rw [hD]
    exact tsum_eq_zero_iff.2 fun E => by split_ifs with h <;> [rw [h, hD]; rfl]
  · rw [tsum_eq_single ⟨D, hD⟩ fun E hE => ite_eq_right fun h => hE (Subtype.ext h),
      ite_eq_left rfl]

/-- **Lemma 7.10 (1), for series** (Paper III at main e351704d, LOG-096, for every interface):
decoding the packing of `σ` gives `σ` back, `(pk(σ) + dec)_{b} = σ`, when the symbols `sym` are
distinct and other than `b`, the literals of `σ` on each `sym a` have the sign `sg a`, and `σ`
has no literal on `b`. -/
theorem execution_packSeries_add_decSeries [DecidableEq Sym] {sym : ι → Sym}
    (hsym : Function.Injective sym) {b : Sym} (sg : ι → Sign) (hb : ∀ a, sym a ≠ b)
    {σ : Series Sym} (hσb : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ≠ b)
    (hσ : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, ∀ a, p.2 = sym a → p.1 = sg a) :
    (packSeries nil sym b σ + CfgSeries.toSeries (decSeries nil b sym sg)).execution {b} = σ := by
  funext D
  rw [Series.execution_add_caps₁ (presents_packSeries nil sym b σ) (presents_decSeries nil b sym sg)
    (fun x l hl hb' => hσb x.1.1 x.1.2 _ (mem_heads_of_mem_out _ (List.mem_filter.1 hl).1) hb')
    (fun n l hl hb' => ?_) D]
  · exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun x =>
      capping_pack_dec_iff nil hsym sg hσ x D)
      (fun x => σ x.1.1.1.1 *
        (∏ a, ((CfgCodes.argsAt (sym a) x.1.1.1.1.out).length.factorial : ℝ≥0∞))⁻¹ * 1)).trans
      (tsum_packIndex_eq σ D)
  · obtain ⟨a, -, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 hl
    cases hj
    exact hb a hb'

end DecodePack

/-! ## The symmetriser is the packing of the decoder -/

section PackDecoder

variable {Sym : Type u} (nil : Sym) {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **The symmetriser** `symm(R)` (Paper III at main e351704d, Definition 7.9, LOG-095):
`symm = ∑_n (1/|G_n|) ∑_ξ [b⁻(c_n(y)), b'⁺(c_n(y ξ))]`, read in `Sym` with the codomain on the
copy `b'` of `b`, with `(y ξ)_{a,j} = y_{a,ξ_a(j)}`; it depends on the symbols of `R` only through
their index type `ι`. -/
noncomputable def symmSeries (b b' : Sym) (ι : Type u) [Fintype ι] [DecidableEq ι] :
    CfgSeries Sym :=
  ∑' n : ι → ℕ, (∏ a, ((n a).factorial : ℝ≥0∞))⁻¹ • ∑ ξ : (∀ a, Equiv.Perm (Fin (n a))),
    CfgSeries.single (Configuration.mk
      [.literal ⟨.neg, b, CfgCodes.sizeCode nil fun p : CfgCodes.Place n =>
        .var (CfgCodes.numbering n p)⟩,
       .literal ⟨.pos, b', CfgCodes.sizeCode nil fun p : CfgCodes.Place n =>
        .var (CfgCodes.numbering n ⟨p.1, ξ p.1 p.2⟩)⟩]) 1

/-- **The symmetriser is the packing of the decoder** (Paper III at main e351704d, the remark
after Definition 7.9, `symm(R) = pk_R(dec(R))`): packing the decoder into `b'` gives the
symmetriser with its codomain on `b'`. -/
theorem packSeries_decSeries {sym : ι → Sym} (hsym : Function.Injective sym) {b : Sym} (b' : Sym)
    (sg : ι → Sign) (hb : ∀ a, sym a ≠ b) :
    packSeries nil sym b' (CfgSeries.toSeries (decSeries nil b sym sg)) =
      CfgSeries.toSeries (symmSeries nil b b' ι) := by
  funext D
  simp only [packSeries, decSeries, symmSeries, CfgSeries.toSeries, CfgSeries.tsum_apply,
    CfgSeries.smul_apply, CfgSeries.sum_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_single (Configuration.ofFamily
      (CfgCodes.adecClause nil b sym sg (CfgCodes.numbering n))) fun E hE => by
      rw [CfgSeries.single_apply_of_ne hE, zero_mul],
    CfgSeries.single_apply_self, one_mul, ofFamily_adecClause, pack_mk]
  have hK : ∀ l, Item.literal l ∈ [capLiteral ({b} : Set Sym) (fun _ => Sign.pos)
      (decCap nil b n)] → ∀ a, l.symbol ≠ sym a := by
    intro l hl a
    rw [List.mem_singleton] at hl
    cases hl
    exact (hb a).symm
  rw [show capLiteral ({b} : Set Sym) (fun _ => Sign.pos) (decCap nil b n) :: decRest sym sg n =
      [capLiteral ({b} : Set Sym) (fun _ => Sign.pos) (decCap nil b n)] ++
        litList sym sg (fun p : CfgCodes.Place n => .var (CfgCodes.numbering n p)) from rfl,
    packList_append_litList nil hsym sg b' hK]
  simp only [packFun]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  show Series.single _ 1 D = Series.single _ 1 D
  rw [Configuration.mk_perm (List.Perm.swap _ _ [])]
  rfl

end PackDecoder

/-! ## Packing a decoding -/

section PackDecode

variable {Sym : Type u} (nil : Sym) {ι : Type u} [Fintype ι]

/-- The literal `b⁻(c_n(y))` of the clause `(n, ξ)` of the symmetriser, as a cap on `{b}`. -/
noncomputable def symmCap (b : Sym) (y : Σ n : ι → ℕ, ∀ a, Equiv.Perm (Fin (n a))) :
    ({b} : Set Sym) × Term Sym :=
  decCap nil b y.1

/-- The other item of the clause `(n, ξ)` of the symmetriser: `b'⁺(c_n(y ξ))`. -/
noncomputable def symmRest (b' : Sym) (y : Σ n : ι → ℕ, ∀ a, Equiv.Perm (Fin (n a))) :
    Clause Sym :=
  [.literal ⟨.pos, b', CfgCodes.sizeCode nil fun p : CfgCodes.Place y.1 =>
    .var (CfgCodes.numbering y.1 ⟨p.1, y.2 p.1 p.2⟩)⟩]

/-- The substitution that a principal unifier of the equation of a clause of `τ` against the
decoder clause of the size list `n` gives, chosen once for all. -/
noncomputable def hubUnifier {b : Sym} (q : ({b} : Set Sym) × Term Sym) (n : ι → ℕ) :
    ℕ → Term Sym :=
  @Classical.epsilon (ℕ → Term Sym) ⟨fun x => .var x⟩ fun μ =>
    Principal [CfgCodes.capEquation q (decCap nil b n)] μ

/-- The chosen substitution is a principal unifier, when there is one. -/
theorem principal_hubUnifier {b : Sym} {q : ({b} : Set Sym) × Term Sym} {n : ι → ℕ}
    (h : ∃ μ, Principal [CfgCodes.capEquation q (decCap nil b n)] μ) :
    Principal [CfgCodes.capEquation q (decCap nil b n)] (hubUnifier nil q n) :=
  Classical.epsilon_spec h

/-- The other items of a clause of `τ`, renamed by the first instance, under the chosen
unifier. -/
noncomputable def hubRest {b : Sym} (q : ({b} : Set Sym) × Term Sym) (K : Clause Sym)
    (n : ι → ℕ) : Clause Sym :=
  K.map fun x => (x.rename (slot 0)).subst (hubUnifier nil q n)

/-- The terms `w_p` that the chosen unifier gives the variables `y_p` of the decoder clause. -/
noncomputable def hubTerms {b : Sym} (q : ({b} : Set Sym) × Term Sym) (n : ι → ℕ) :
    CfgCodes.Place n → Term Sym :=
  fun p => hubUnifier nil q n (slot 1 (CfgCodes.numbering n p))

/-- The packed clause `[K, b'⁺(c_n(w ξ))]` of a decoding, with `w` the terms of the chosen
unifier. -/
noncomputable def hubPacked {b : Sym} (b' : Sym) (q : ({b} : Set Sym) × Term Sym)
    (K : Clause Sym) (n : ι → ℕ) (ξ : ∀ a, Equiv.Perm (Fin (n a))) : Configuration Sym :=
  Configuration.mk (packItem nil b' (fun p => hubTerms nil q n ⟨p.1, ξ p.1 p.2⟩) ::
    hubRest nil q K n)

/-- The cappings of a clause of `τ` by the clause `(n, ξ)` of the symmetriser and by the decoder
clause of the size list `n` have one equation, so they are solvable together. -/
theorem solvable_symm_iff_dec {b : Sym} (b' : Sym) (sym : ι → Sym) (sg : ι → Sign)
    {τ : Series Sym} (hτ1 : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (F : {F : Configuration Sym // τ F ≠ 0}) (y : Σ n : ι → ℕ, ∀ a, Equiv.Perm (Fin (n a))) :
    (CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F y).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (symmCap nil b)
          (symmRest nil b')) ↔
      (CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F y.1).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest sym sg)) := by
  rw [CfgCodes.solvable_capping₁_iff, CfgCodes.solvable_capping₁_iff]
  rfl

/-- The residual of a clause of `τ` against the clause `(n, ξ)` of the symmetriser is the packed
clause `[K, b'⁺(c_n(w ξ))]`, under the chosen unifier. -/
theorem mk_resolvent_symm [DecidableEq Sym] {b : Sym} (b' : Sym) (sym : ι → Sym) (sg : ι → Sign)
    {τ : Series Sym} (hτ1 : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (F : {F : Configuration Sym // τ F ≠ 0}) (n : ι → ℕ) (ξ : ∀ a, Equiv.Perm (Fin (n a)))
    (h : (CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F n).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest sym sg))) :
    Configuration.mk ((CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F
        (⟨n, ξ⟩ : Σ n : ι → ℕ, ∀ a, Equiv.Perm (Fin (n a)))).resolvent
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (symmCap nil b)
          (symmRest nil b'))) =
      hubPacked nil b' (CfgCodes.oneHub hτ1 F) (offList {b} F.1.out) n ξ := by
  have hμ := principal_hubUnifier nil (CfgCodes.exists_principal_of_solvable₁ h)
  rw [CfgCodes.mk_resolvent_capping₁ (c := symmCap nil b) (C := symmRest nil b') F ⟨n, ξ⟩ hμ]
  rw [hubPacked, hubRest]
  refine Configuration.mk_perm (List.Perm.trans ?_ (List.perm_append_singleton _ _))
  refine List.Perm.of_eq (congrArg _ ?_)
  simp only [symmRest, List.map_cons, List.map_nil]
  congr 1
  show Item.literal ⟨.pos, b', ((CfgCodes.sizeCode nil fun p : CfgCodes.Place n =>
    .var (CfgCodes.numbering n ⟨p.1, ξ p.1 p.2⟩)).rename (slot 1)).subst _⟩ = _
  rw [CfgCodes.rename_sizeCode, CfgCodes.subst_sizeCode]
  rfl

variable [DecidableEq ι]

/-- The clauses of the symmetriser, read as caps on `{b}` with the weights `1/|G_n|`, present
it. -/
theorem presents_symmSeries (b b' : Sym) :
    (⟨fun y => capLiteral ({b} : Set Sym) (fun _ => Sign.pos) (symmCap nil b y) ::
        symmRest nil b' y,
      fun y => (∏ a, ((y.1 a).factorial : ℝ≥0∞))⁻¹⟩ :
      Programme Sym (Σ n : ι → ℕ, ∀ a, Equiv.Perm (Fin (n a)))).Presents
      (CfgSeries.toSeries (symmSeries nil b b' ι)) := by
  funext G
  rw [Programme.series_apply_eq_tsum, tsum_sigma']
  simp only [symmSeries, CfgSeries.toSeries, CfgSeries.tsum_apply, CfgSeries.smul_apply,
    CfgSeries.sum_apply, tsum_fintype]
  refine tsum_congr fun n => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Series.single_apply_eq_mul]
  rfl

/-- The packing into `b'` of the residual of a clause of `τ` against the decoder clause of the
size list `n`: `(1/|G_n|) ∑_ξ [K, b'⁺(c_n(w ξ))]`, under the chosen unifier. -/
theorem pack_resolvent_dec [DecidableEq Sym] {sym : ι → Sym} (hsym : Function.Injective sym)
    {b : Sym} (b' : Sym) (sg : ι → Sign) {τ : Series Sym}
    (hτ1 : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (hnoa : ∀ F, τ F ≠ 0 → ∀ p ∈ F.heads, ∀ a, p.2 ≠ sym a)
    (F : {F : Configuration Sym // τ F ≠ 0}) (n : ι → ℕ)
    (h : (CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F n).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest sym sg))) :
    pack nil sym b' (Configuration.mk ((CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F n).resolvent
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest sym sg)))) =
      packFun nil b' (hubTerms nil (CfgCodes.oneHub hτ1 F) n)
        (hubRest nil (CfgCodes.oneHub hτ1 F) (offList {b} F.1.out) n) := by
  have hμ := principal_hubUnifier nil (CfgCodes.exists_principal_of_solvable₁ h)
  rw [CfgCodes.mk_resolvent_capping₁ (c := decCap nil b) (C := decRest sym sg) F n hμ, pack_mk,
    decRest, map_litList, ← hubRest]
  refine packList_append_litList nil hsym sg b' (fun l hl a => ?_) _
  obtain ⟨l', hl', hsym'⟩ := CfgCodes.exists_of_literal_mem_map hl
  rw [← hsym']
  exact hnoa F.1 F.2 _ (mem_heads_of_mem_out _ (List.mem_filter.1 hl').1) a

end PackDecode

/-! ## Lemma 7.10 (2), for series -/

section PackDecodeSeries

variable {Sym : Type u} (nil : Sym) {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **Lemma 7.10 (2), for series** (Paper III at main e351704d, LOG-096, for every interface):
when each clause of `τ` has one literal on `b`, with the sign `+`, and none on the symbols `sym`,
distinct and other than `b`, then for a copy `b'` of `b` with `b' ≠ b`, packing the decoding of
`τ` into `b'` is executing `τ` with the symmetriser onto `b'`:
`pk((τ + dec)_{b}) = (τ + symm)_{b}`, with the packing and the symmetriser into `b'`. -/
theorem packSeries_execution_decSeries [DecidableEq Sym] {sym : ι → Sym}
    (hsym : Function.Injective sym) {b b' : Sym} (sg : ι → Sign) (hb : ∀ a, sym a ≠ b)
    (hbb' : b' ≠ b) {τ : Series Sym}
    (hτ1 : ∀ F, τ F ≠ 0 → (literalsOn ({b} : Set Sym) F.out).length = 1)
    (hτ : ∀ F, τ F ≠ 0 → ∀ p ∈ F.heads, (p.2 = b → p.1 = .pos) ∧ ∀ a, p.2 ≠ sym a) :
    packSeries nil sym b' ((τ + CfgSeries.toSeries (decSeries nil b sym sg)).execution {b}) =
      (τ + CfgSeries.toSeries (symmSeries nil b b' ι)).execution {b} := by
  classical
  have hpos : ∀ F, τ F ≠ 0 → ∀ p ∈ F.heads, p.2 ∈ ({b} : Set Sym) → p.1 = .pos :=
    fun F hF p hp hb' => (hτ F hF p hp).1 hb'
  have hnoa : ∀ F, τ F ≠ 0 → ∀ p ∈ F.heads, ∀ a, p.2 ≠ sym a :=
    fun F hF p hp => (hτ F hF p hp).2
  have hB : ∀ (F : {F : Configuration Sym // τ F ≠ 0}) l,
      Item.literal l ∈ offList {b} F.1.out → l.symbol ∉ ({b} : Set Sym) :=
    fun _ _ hl => not_mem_offList hl
  have hCdec : ∀ (n : ι → ℕ) l, Item.literal l ∈ decRest sym sg n →
      l.symbol ∉ ({b} : Set Sym) := by
    intro n l hl hb'
    obtain ⟨a, -, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 hl
    cases hj
    exact hb a hb'
  have hCsymm : ∀ (y : Σ n : ι → ℕ, ∀ a, Equiv.Perm (Fin (n a))) l,
      Item.literal l ∈ symmRest nil b' y → l.symbol ∉ ({b} : Set Sym) := by
    intro y l hl hb''
    rw [symmRest, List.mem_singleton] at hl
    cases hl
    exact hbb' hb''
  funext G
  -- the right side: the clauses of `τ` against those of the symmetriser
  rw [Series.execution_add_caps₁ (CfgCodes.presents_oneHub hτ1 hpos) (presents_symmSeries nil b b')
    hB hCsymm G]
  -- the left side: the packing of the clauses of `τ` against those of the decoder
  show ∑' D, (τ + CfgSeries.toSeries (decSeries nil b sym sg)).execution {b} D *
    pack nil sym b' D G = _
  simp_rw [Series.execution_add_caps₁ (CfgCodes.presents_oneHub hτ1 hpos)
    (presents_decSeries nil b sym sg) hB hCdec]
  rw [CfgCodes.tsum_mul_fiber _ _ _ (fun x : {F : Configuration Sym // τ F ≠ 0} × (ι → ℕ) =>
    τ x.1.1 * 1) (fun D => pack nil sym b' D G)]
  -- the contribution of a clause of `τ` and a size list, on both sides
  let T : {F : Configuration Sym // τ F ≠ 0} → (ι → ℕ) → ℝ≥0∞ := fun F n =>
    if (CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F n).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest sym sg)) then
      τ F.1 * ((∏ a, ((n a).factorial : ℝ≥0∞))⁻¹ * ∑ ξ : (∀ a, Equiv.Perm (Fin (n a))),
        Series.single (hubPacked nil b' (CfgCodes.oneHub hτ1 F) (offList {b} F.1.out) n ξ) 1 G)
    else 0
  have hL : ∀ (F : {F : Configuration Sym // τ F ≠ 0}) (n : ι → ℕ),
      (if (decCap nil b n).1 = (CfgCodes.oneHub hτ1 F).1 ∧
          (CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F n).Solvable
            (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
              (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
              (decCap nil b) (decRest sym sg))
        then τ F.1 * 1 * pack nil sym b' (Configuration.mk ((CfgCodes.capping₁
          (CfgCodes.oneHub hτ1) F n).resolvent (cappedClause ({b} : Set Sym) (fun _ => Sign.pos)
            (fun F => [CfgCodes.oneHub hτ1 F]) (fun F : {F : Configuration Sym // τ F ≠ 0} =>
              offList {b} F.1.out) (decCap nil b) (decRest sym sg)))) G
        else 0) = T F n := by
    intro F n
    simp only [show (decCap nil b n).1 = (CfgCodes.oneHub hτ1 F).1 from Subsingleton.elim _ _,
      true_and]
    by_cases hs : (CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F n).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest sym sg))
    · rw [ite_eq_left hs, pack_resolvent_dec nil hsym b' sg hτ1 hnoa F n hs, mul_one]
      simp only [T, ite_eq_left hs, packFun, hubPacked]
    · rw [ite_eq_right hs]
      simp only [T, ite_eq_right hs]
  have hR : ∀ (F : {F : Configuration Sym // τ F ≠ 0}) (n : ι → ℕ),
      (∑' ξ : (∀ a, Equiv.Perm (Fin (n a))),
        if (symmCap nil b ⟨n, ξ⟩).1 = (CfgCodes.oneHub hτ1 F).1 ∧
            (CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F
              (⟨n, ξ⟩ : Σ n : ι → ℕ, ∀ a, Equiv.Perm (Fin (n a)))).Solvable
              (cappedClause ({b} : Set Sym) (fun _ => Sign.pos)
                (fun F => [CfgCodes.oneHub hτ1 F])
                (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
                (symmCap nil b) (symmRest nil b')) ∧
            Configuration.mk ((CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F
              (⟨n, ξ⟩ : Σ n : ι → ℕ, ∀ a, Equiv.Perm (Fin (n a)))).resolvent
              (cappedClause ({b} : Set Sym) (fun _ => Sign.pos)
                (fun F => [CfgCodes.oneHub hτ1 F])
                (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out)
                (symmCap nil b) (symmRest nil b'))) = G
          then τ F.1 * (∏ a, ((n a).factorial : ℝ≥0∞))⁻¹ else 0) = T F n := by
    intro F n
    simp only [show ∀ ξ : ∀ a, Equiv.Perm (Fin (n a)),
      (symmCap nil b ⟨n, ξ⟩).1 = (CfgCodes.oneHub hτ1 F).1 from fun _ => Subsingleton.elim _ _,
      true_and]
    by_cases hs : (CfgCodes.capping₁ (CfgCodes.oneHub hτ1) F n).Solvable
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest sym sg))
    · simp only [T, ite_eq_left hs, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [mk_resolvent_symm nil b' sym sg hτ1 F n ξ hs]
      simp only [(solvable_symm_iff_dec nil b' sym sg hτ1 F ⟨n, ξ⟩).2 hs, true_and,
        Series.single]
      by_cases hG : hubPacked nil b' (CfgCodes.oneHub hτ1 F) (offList {b} F.1.out) n ξ = G
      · rw [ite_eq_left hG, ite_eq_left hG.symm, mul_one]
      · rw [ite_eq_right hG, ite_eq_right (Ne.symm hG), mul_zero, mul_zero]
    · simp only [T, ite_eq_right hs]
      exact tsum_eq_zero_iff.2 fun ξ =>
        ite_eq_right fun h => hs ((solvable_symm_iff_dec nil b' sym sg hτ1 F ⟨n, ξ⟩).1 h.1)
  rw [CfgCodes.tsum_subtype_eq_ite _ (fun x : {F : Configuration Sym // τ F ≠ 0} × (ι → ℕ) =>
      τ x.1.1 * 1 * pack nil sym b' (Configuration.mk ((CfgCodes.capping₁
        (CfgCodes.oneHub hτ1) x.1 x.2).resolvent
        (cappedClause ({b} : Set Sym) (fun _ => Sign.pos) (fun F => [CfgCodes.oneHub hτ1 F])
          (fun F : {F : Configuration Sym // τ F ≠ 0} => offList {b} F.1.out) (decCap nil b)
          (decRest sym sg)))) G),
    CfgCodes.tsum_subtype_eq_ite _ (fun x : {F : Configuration Sym // τ F ≠ 0} ×
      (Σ n : ι → ℕ, ∀ a, Equiv.Perm (Fin (n a))) =>
        τ x.1.1 * (∏ a, ((x.2.1 a).factorial : ℝ≥0∞))⁻¹),
    tsum_prod', tsum_prod']
  refine tsum_congr fun F => ?_
  rw [tsum_sigma']
  exact tsum_congr fun n => (hL F n).trans (hR F n).symm

end PackDecodeSeries

end CfgPacking

end Contraction.AtOne
