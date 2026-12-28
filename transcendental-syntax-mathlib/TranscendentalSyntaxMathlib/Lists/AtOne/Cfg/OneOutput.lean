import Mathlib.CategoryTheory.Monoidal.Widesubcategory
import TranscendentalSyntax.Execution.Degree
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Interfaces
import TranscendentalSyntaxMathlib.Lists.AtOne.Support

/-!
# The morphisms with one output

Paper III (Logic) at main c21fa109, Definition 7.6 (LOG-092) and the first sentence of
Lemma 7.7 (1) (LOG-093): a morphism `f : R → S` of `Prog` "has *one output* when each of its
clauses has exactly one literal on `S`. We write `Kc` for the interfaces with these morphisms";
and "`Kc` is a subcategory of `Prog` that contains the wires and the sum `f + f′` of any two of
its morphisms, their tensor product".

* **One output survives execution** (`Series.length_literalsOn_execution_add`), the step of the
  paper's proof of Lemma 7.7 (1) for composites: "A link on `S` joins an instance of `f` to one
  of `g`, and each instance of `f` has one literal on `S`. So a connected complete interaction of
  `f + g` on `S` is one instance of a clause of `g`, with an instance of `f` linked to each of its
  literals on `S`, and its residual has the one literal on `Q` of that clause". It is proved for
  series at 1 in one set of symbols, for any set `B` executed on which the literals of the two
  series have opposite signs, through the core's centre lemma (`Interaction.eq_of_centre`) and
  count of the literals of a resolvent (`length_literalsOn_resolventWith`).
* **In Prog of the calculus** (`CalculusCfg.OneOutput`): the wires (`CalculusCfg.oneOutput_wires`),
  the identities, the tensor products (`CalculusCfg.oneOutput_tensorHom`) and the composites
  (`CalculusCfg.oneOutput_comp`) have one output. So the morphisms with one output
  (`CalculusCfg.oneOutputHoms`) are a wide subcategory, stable under the tensor product and
  containing the associativity, unit and symmetry isomorphisms, which are wires.
* **In Paper III's `Prog`** (`InterfaceProg`): one output read in `Sym` along a placement
  (`InterfaceCfg.OneOutput`) is one output in Prog of the calculus (`InterfaceCfg.oneOutput_iff`),
  so it does not depend on the placement (`InterfaceCfg.oneOutput_congr`). The morphisms with one
  output (`InterfaceProg.oneOutputHoms`) are a wide subcategory that contains the wires
  (`InterfaceProg.oneOutputHoms_wires`); for `Sym` infinite, it is stable under the tensor
  product and contains the associativity, unit and symmetry isomorphisms, which are those of Prog
  of the calculus between the wires `InterfaceProg.μIso` (`isMonoidalStable_inverseImage`,
  `InterfaceProg.toCalculus_map_braiding_hom`). Paper III's `Kc` is the wide subcategory
  `OneOutputProg Sym`, symmetric monoidal with the structure of `Prog` by Mathlib's instances for
  wide subcategories.

The rest of Lemma 7.7 (1), that `Kc` is cartesian with this structure, and Lemma 7.7 (2) are in
`Lists/AtOne/Cfg/OneOutputCartesian.lean`.

Package declarations used: `Logic.Prog`, `Logic.Prog.Hom.liesOn`, `Logic.Prog.Hom.series`,
`Logic.Prog.Relabelling`, `Logic.Prog.Relabelling.refl`, `Logic.Prog.Relabelling.symm`,
`Logic.Prog.Relabelling.toEquiv`, `Logic.Prog.leftIn`, `Logic.Prog.ports`, `Logic.Prog.rightIn`,
`Logic.Prog.sign`, `Logic.Prog.wires` (from `ExecutionRules/Category.lean`);
`Logic.Prog.Relabelling.assoc`, `Logic.Prog.Relabelling.leftUnit`,
`Logic.Prog.Relabelling.rightUnit`, `Logic.Prog.Relabelling.swap`, `Logic.Prog.tensorObj`,
`Logic.Prog.unit` (from `ExecutionRules/Monoidal.lean`); `Logic.ExecutionRules.relabel`,
`Logic.ExecutionRules.wire`, `Logic.signedWire`, `Logic.sumElimEmbedding` (from
`ExecutionRules/Rules.lean`); `CalculusCfg`, `CalculusCfg.zero` (from
`Lists/AtOne/Cfg/Category.lean`); `CalculusCfg.OneOutput`, `length_literalsOn`,
`length_literalsOn_out_mk` (from `Lists/AtOne/Cfg/Injectivity.lean`); `InterfaceCfg.OneOutput` (from
`Lists/AtOne/Cfg/Interfaces.lean`); `Series.single_apply_ne_zero_iff`, `literalsOn` (from
`Lists/AtOne/Identity.lean`); `CalculusProg`, `CalculusProg.relabel_inl_comp_val`,
`Configuration.fold`, `Configuration.fold_sort`, `Configuration.sort` (from
`Lists/AtOne/Prog/Calculus.lean`); `Interface`, `Interface.empty`, `Interface.emptyRelabelling`,
`Interface.symbols`, `Interface.tensor`, `Interface.tensorRelabelling`, `Interface.toProg`,
`InterfaceProg`, `InterfaceProg.toCalculus`, `InterfaceProg.toSym`, `InterfaceProg.μIso` (from
`Lists/AtOne/Prog/Interfaces.lean`); `SortedSeries`, `SortedSeries.injective_sumMap`,
`SortedSeries.sorted`, `SortedSeries.wireConfiguration`, `sortedSubmonoid`,
`Configuration.Sorted.head_mem`, `Configuration.mapSymbols_congr` (from
`Lists/AtOne/Prog/Rules.lean`); `Clause.mapSymbols`, `Item.mapSymbols`,
`Series.exists_of_pushforward_ne_zero`, `Series.pushforward_apply_of_injective`,
`Configuration.heads_mapSymbols`, `Configuration.mapSymbols`, `Configuration.mapSymbols_injective`,
`Configuration.mapSymbols_mapSymbols`, `Configuration.mapSymbols_mk` (from
`Lists/AtOne/Prog/Symbols.lean`); `Series.single` (from `Lists/AtOne/Scalars.lean`);
`Programme.classWeight`, `Programme.clause`, `Programme.residual`, `Series`, `Series.execution`,
`Series.programme`, `Configuration.heads`, `Configuration.heads_mk`, `Configuration.mk_out`,
`Configuration.out`, `listHeads` (from `Lists/AtOne/Series.lean`); `Programme.weight_ne_zero_of_mem`
(from `Lists/AtOne/Support.lean`); `IsLiteralOn`, `isLiteralOn_rename`, `isLiteralOn_subst` (from
`Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration`, `Configuration.mk`,
`Configuration.mk_surjective` (from `Lists/ConfigurationAlgebra/Configuration.lean`); `Item.head`
(from `Lists/ConfigurationAlgebra/Matching.lean`).

Core declarations used: `Clause`, `Completion.closed`, `Execution`, `Execution.rep`,
`Execution.rep_accepted`, `HasPartner`, `Interaction`, `Interaction.Accepted`,
`Interaction.Accepted.admissible`, `Interaction.Accepted.complete`, `Interaction.Admissible`,
`Interaction.Admissible.complementary`, `Interaction.Admissible.connected`,
`Interaction.Admissible.degree_eq_zero_of_le`, `Interaction.Admissible.disjoint`,
`Interaction.Admissible.hasPartner_of_mem_endpoints`, `Interaction.Admissible.nonempty`,
`Interaction.countP_occurrences`, `Interaction.degree`, `Interaction.degree_le_one_of_eq`,
`Interaction.endpoints`, `Interaction.eq_of_centre`, `Interaction.item`, `Interaction.item_eq_some`,
`Interaction.links`, `Interaction.literal`, `Interaction.literal_eq_some`,
`Interaction.mem_endpoints`, `Interaction.occurrences`, `Interaction.resolventWith`,
`Interaction.unifier`, `Interaction.unlinked`, `Item`, `Item.literal`, `Item.rename`, `Item.subst`,
`Item.term`, `Link`, `Literal`, `Literal.Complementary`, `Literal.arg`, `Literal.sign`,
`Literal.symbol`, `Occurrence`, `Occurrence.eq_mk`, `Occurrence.pos`, `Sign`, `Sign.flip`,
`Sign.neg`, `Sign.pos`, `Term`, `Term.subst`, `Term.var`, `slot`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory Contraction.Logic
open Function (Embedding)
open scoped ENNReal MonoidalCategory

universe u v

/-! ## Counting literals -/

section Counting

variable {S : Type u} {S' : Type v}

open Classical in
/-- **Mapping the symbols keeps the literals on a set**: a configuration has as many literals on
`A` as its image along `φ` and `ψ` has on `A'`, when each head symbol of the configuration is in
`A` exactly when its image along `φ` is in `A'`. -/
theorem length_literalsOn_mapSymbols (φ ψ : S → S') {A : Set S} {A' : Set S'}
    (E : Configuration S) (h : ∀ p ∈ E.heads, φ p.2 ∈ A' ↔ p.2 ∈ A) :
    (literalsOn A' (E.mapSymbols φ ψ).out).length = (literalsOn A E.out).length := by
  obtain ⟨L, rfl⟩ := Configuration.mk_surjective E
  rw [Configuration.mapSymbols_mk, length_literalsOn_out_mk, length_literalsOn_out_mk,
    Clause.mapSymbols, List.countP_map]
  refine List.countP_congr fun x hx => ?_
  simp only [Function.comp_apply, decide_eq_true_eq]
  cases x with
  | term t => exact Iff.rfl
  | literal a =>
    have hp : (a.sign, a.symbol) ∈ (Configuration.mk L).heads := by
      rw [Configuration.heads_mk]
      exact ⟨_, hx, rfl⟩
    exact h _ hp

open Classical in
/-- No list has a literal on the empty set. -/
theorem length_literalsOn_empty (L : Clause S) : (literalsOn (∅ : Set S) L).length = 0 := by
  rw [length_literalsOn, List.countP_eq_zero]
  intro x _ hx
  rw [decide_eq_true_eq] at hx
  cases x with
  | term t => exact hx
  | literal a => exact Set.notMem_empty _ hx

/-- In a list with at most one item with the property `p`, two positions with such items are
equal. -/
theorem eq_of_countP_le_one {α : Type*} {p : α → Bool} :
    ∀ {L : List α}, L.countP p ≤ 1 → ∀ {k k' : ℕ} {x x' : α}, L[k]? = some x → p x →
      L[k']? = some x' → p x' → k = k'
  | [], _, _, _, _, _, hk, _, _, _ => by simp at hk
  | y :: L, h, k, k', x, x', hk, hx, hk', hx' => by
    rw [List.countP_cons] at h
    cases k with
    | zero =>
      cases k' with
      | zero => rfl
      | succ k' =>
        rw [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        have hpos : 0 < L.countP p :=
          List.countP_pos_iff.2 ⟨x', List.mem_of_getElem? (by simpa using hk'), hx'⟩
        simp only [hx, ↓reduceIte] at h
        omega
    | succ k =>
      cases k' with
      | zero =>
        rw [List.getElem?_cons_zero, Option.some.injEq] at hk'
        subst hk'
        have hpos : 0 < L.countP p :=
          List.countP_pos_iff.2 ⟨x, List.mem_of_getElem? (by simpa using hk), hx⟩
        simp only [hx', ↓reduceIte] at h
        omega
      | succ k' =>
        have h' : L.countP p ≤ 1 := by
          split at h <;> omega
        exact congrArg (· + 1)
          (eq_of_countP_le_one h' (by simpa using hk) hx (by simpa using hk') hx')

/-- A sum over a list with one term that may be nonzero is that term. -/
theorem sum_map_eq_of_eq_zero {α : Type*} {L : List α} {f : α → ℕ} {n : ℕ} (hn : n < L.length)
    (h : ∀ m (hm : m < L.length), m ≠ n → f L[m] = 0) : (L.map f).sum = f L[n] := by
  conv_lhs => rw [← List.ofFn_getElem (xs := L)]
  rw [List.map_ofFn, List.sum_ofFn, Finset.sum_eq_single (⟨n, hn⟩ : Fin L.length)]
  · rfl
  · intro m _ hm
    exact h m m.2 fun e => hm (Fin.ext e)
  · intro h'
    exact absurd (Finset.mem_univ _) h'

end Counting

/-! ## The literals of a resolvent -/

section Resolvents

variable {Sym : Type u} {ι : Type v} {P : ι → Clause Sym} {δ : Interaction ι}

open Classical in
/-- **The literals of a resolvent on a set that no link reaches are those of its instances**:
for an admissible interaction whose links are on `A`, no literal on a set `C` off `A` is
linked, and renaming and substituting keep literals and their symbols. -/
theorem length_literalsOn_resolventWith {A : Sym → Prop} {C : Set Sym}
    (hδ : δ.Admissible P A) (hAC : ∀ x ∈ C, ¬ A x) (μ : ℕ → Term Sym) :
    (literalsOn C (δ.resolventWith P μ)).length =
      (δ.instances.map fun i => (literalsOn C (P i)).length).sum := by
  have hrhs : (δ.instances.map fun i => (literalsOn C (P i)).length) =
      δ.instances.map fun i => (P i).countP fun x => decide (IsLiteralOn C x) :=
    List.map_congr_left fun i _ => length_literalsOn C (P i)
  rw [hrhs, ← Interaction.countP_occurrences, length_literalsOn]
  unfold Interaction.resolventWith Interaction.unlinked
  rw [List.countP_filterMap, List.countP_filter]
  refine List.countP_congr fun o _ => ?_
  cases hx : δ.item P o with
  | none => simp
  | some x =>
    have hne : IsLiteralOn C x → o ∉ δ.endpoints := fun hC he => by
      obtain ⟨a, ha, hA, -⟩ := hδ.hasPartner_of_mem_endpoints he
      rw [Interaction.literal_eq_some, hx] at ha
      cases ha
      exact hAC _ hC hA
    simp only [Option.map_some, Option.getD_some, Option.any_some, Bool.and_eq_true,
      decide_eq_true_eq, isLiteralOn_subst, isLiteralOn_rename, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    exact ⟨fun h => h.1, fun h => ⟨h, hne h⟩⟩

end Resolvents

/-! ## One output survives execution -/

section Centre

variable {Sym : Type u} [DecidableEq Sym]

open Classical in
/-- **One output survives execution** (Paper III at main c21fa109, the proof of Lemma 7.7 (1),
LOG-093, for composites): let each
clause of `σ` have one literal on `B` and none on `C`, each clause of `τ` one literal on `C`, and
let the literals of `σ` on `B` have the signs `sgn` and those of `τ` the opposite signs. Then each
clause of `(σ + τ)_B` has one literal on `C`. By the signs, a link joins a clause of `σ` to one of
`τ`; a clause of `σ` has one literal on `B`, so one link at most; so an accepted interaction has
one instance of a clause of `τ` (`Interaction.eq_of_centre`), its residual keeps the one literal
on `C` of that clause, and the clauses of `σ` add none. -/
theorem Series.length_literalsOn_execution_add {σ τ : Series Sym} {B C : Set Sym}
    (hBC : Disjoint B C) (sgn : Sym → Sign)
    (hσB : ∀ E, σ E ≠ 0 → (literalsOn B E.out).length = 1)
    (hσC : ∀ E, σ E ≠ 0 → (literalsOn C E.out).length = 0)
    (hσs : ∀ E, σ E ≠ 0 → ∀ p ∈ E.heads, p.2 ∈ B → p.1 = sgn p.2)
    (hτC : ∀ E, τ E ≠ 0 → (literalsOn C E.out).length = 1)
    (hτs : ∀ E, τ E ≠ 0 → ∀ p ∈ E.heads, p.2 ∈ B → p.1 = (sgn p.2).flip)
    {D : Configuration Sym} (hD : (σ + τ).execution B D ≠ 0) :
    (literalsOn C D.out).length = 1 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : {κ : Execution (σ + τ).programme.clause (· ∈ B) .closed //
      (σ + τ).programme.residual B κ = D}, (σ + τ).programme.classWeight B κ ≠ 0 := by
    by_contra hno
    exact hD (tsum_eq_zero_iff.2 fun κ => not_not.1 fun h => hno ⟨κ, h⟩)
  set δ := Execution.rep (σ + τ).programme.clause (· ∈ B) .closed κ.1 with hδ
  have hacc : δ.Accepted (σ + τ).programme.clause (· ∈ B) .closed :=
    Execution.rep_accepted _ _ _ _
  have hw : ∀ i ∈ δ.instances, σ i + τ i ≠ 0 := fun i hi =>
    Programme.weight_ne_zero_of_mem hκ hi
  -- the instances of `τ`
  let T : ℕ → Prop := fun n => ∃ i, δ.instances[n]? = some i ∧ τ i ≠ 0
  have hTlt : ∀ n, T n → n < δ.instances.length := fun n ⟨_, hi, _⟩ =>
    (List.getElem?_eq_some_iff.1 hi).1
  have hσ_of : ∀ n (hn : n < δ.instances.length), ¬ T n → σ δ.instances[n] ≠ 0 := by
    intro n hn hT h0
    have hτ0 : τ δ.instances[n] = 0 := by
      by_contra h
      exact hT ⟨_, List.getElem?_eq_getElem hn, h⟩
    exact hw _ (List.getElem_mem hn) (by rw [h0, hτ0, add_zero])
  -- the sign of a literal on `B` says which series its instance comes from
  have hsign : ∀ o a, δ.literal (σ + τ).programme.clause o = some a → a.symbol ∈ B →
      (T o.inst ∧ a.sign = (sgn a.symbol).flip) ∨ (¬ T o.inst ∧ a.sign = sgn a.symbol) := by
    intro o a ha haB
    obtain ⟨i, hi, hk⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
    have hmem : (a.sign, a.symbol) ∈ i.heads := by
      rw [← Configuration.mk_out i, Configuration.heads_mk]
      exact ⟨_, List.mem_of_getElem? hk, rfl⟩
    by_cases hτi : τ i = 0
    · have hσi : σ i ≠ 0 := fun h0 =>
        hw i (List.mem_of_getElem? hi) (by rw [h0, hτi, add_zero])
      refine Or.inr ⟨fun ⟨i', hi', hτi'⟩ => ?_, hσs i hσi _ hmem haB⟩
      rw [hi, Option.some.injEq] at hi'
      exact hτi' (hi' ▸ hτi)
    · exact Or.inl ⟨⟨i, hi, hτi⟩, hτs i hτi _ hmem haB⟩
  -- every link joins an instance of `τ` to one of `σ`
  have hlink : ∀ l ∈ δ.links, (T l.1.inst ∧ ¬ T l.2.inst) ∨ (T l.2.inst ∧ ¬ T l.1.inst) := by
    intro l hl
    obtain ⟨a, b, ha, hb, haB, hab⟩ := hacc.admissible.complementary l hl
    have hbB : b.symbol ∈ B := hab.2.1 ▸ haB
    rcases hsign _ _ ha haB with ⟨h1, s1⟩ | ⟨h1, s1⟩ <;>
      rcases hsign _ _ hb hbB with ⟨h2, s2⟩ | ⟨h2, s2⟩
    · exact absurd (by rw [s1, s2, hab.2.1]) hab.1
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd (by rw [s1, s2, hab.2.1]) hab.1
  -- an instance of `σ` has one link end at most
  have hdeg : ∀ n, ¬ T n → δ.degree n ≤ 1 := by
    intro n hn
    by_cases hlen : n < δ.instances.length
    · have hi : δ.instances[n]? = some δ.instances[n] := List.getElem?_eq_getElem hlen
      have hcount : (δ.instances[n].out).countP (fun x => decide (IsLiteralOn B x)) = 1 := by
        rw [← length_literalsOn]
        exact hσB _ (hσ_of n hlen hn)
      obtain ⟨x₀, hx₀m, hx₀⟩ := List.countP_pos_iff.1 (hcount ▸ Nat.one_pos)
      obtain ⟨k₀, hk₀⟩ := List.mem_iff_getElem?.1 hx₀m
      refine Interaction.degree_le_one_of_eq hacc.admissible.disjoint (o₀ := ⟨n, k₀⟩)
        fun o ho hon => ?_
      obtain ⟨a, ha, haB, -⟩ := hacc.admissible.hasPartner_of_mem_endpoints ho
      obtain ⟨i', hi', hk⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
      rw [hon, hi, Option.some.injEq] at hi'
      subst hi'
      exact Occurrence.eq_mk hon (eq_of_countP_le_one hcount.le hk
        (decide_eq_true (show IsLiteralOn B (Item.literal a) from haB)) hk₀ hx₀)
    · rw [hacc.admissible.degree_eq_zero_of_le (not_lt.1 hlen)]
      exact Nat.zero_le 1
  -- there is an instance of `τ`: the literal on `B` of an instance of `σ` is linked
  have hex : ∃ n, T n := by
    by_contra hno
    have hno' : ∀ n, ¬ T n := fun n hn => hno ⟨n, hn⟩
    have h0 : 0 < δ.instances.length := List.length_pos_iff.2 hacc.admissible.nonempty
    have hcount : (δ.instances[0].out).countP (fun x => decide (IsLiteralOn B x)) = 1 := by
      rw [← length_literalsOn]
      exact hσB _ (hσ_of 0 h0 (hno' 0))
    obtain ⟨x, hxm, hx⟩ := List.countP_pos_iff.1 (hcount ▸ Nat.one_pos)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hxm
    cases x with
    | term t => exact (of_decide_eq_true hx).elim
    | literal a =>
      have ha : δ.literal (σ + τ).programme.clause ⟨0, k⟩ = some a :=
        Interaction.literal_eq_some.2
          (Interaction.item_eq_some.2 ⟨_, List.getElem?_eq_getElem h0, hk⟩)
      have hend := hacc.complete ⟨0, k⟩ a ha (show a.symbol ∈ B from of_decide_eq_true hx)
      obtain ⟨l, hl, -⟩ := Interaction.mem_endpoints.1 hend
      rcases hlink l hl with ⟨h1, -⟩ | ⟨h2, -⟩
      · exact hno' _ h1
      · exact hno' _ h2
  obtain ⟨n₀, hn₀⟩ := hex
  have hn₀lt := hTlt n₀ hn₀
  -- the count
  have hD' : D = Configuration.mk (δ.resolventWith (σ + τ).programme.clause
      ((δ.unifier (σ + τ).programme.clause).getD Term.var)) := κ.2.symm
  rw [hD', length_literalsOn_out_mk, ← length_literalsOn,
    length_literalsOn_resolventWith hacc.admissible
      (fun x hxC hxB => Set.disjoint_left.1 hBC hxB hxC),
    sum_map_eq_of_eq_zero hn₀lt fun m hm hmn => hσC _ (hσ_of m hm fun hTm =>
      hmn (Interaction.eq_of_centre hlink hdeg hacc.admissible.connected hm hn₀lt hTm hn₀))]
  obtain ⟨i, hi, hτi⟩ := hn₀
  rw [List.getElem?_eq_getElem hn₀lt, Option.some.injEq] at hi
  rw [hi]
  exact hτC i hτi

end Centre

/-! ## Monoidal properties along a monoidal functor -/

section InverseImage

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- **The inverse image of a monoidal property along a monoidal functor** is monoidal, with the
associativity and unit isomorphisms, when the structure morphisms of the functor have the
property: each of these morphisms of the source is sent to a composite of structure morphisms of
the functor and of the target, whiskered. -/
theorem isMonoidalStable_inverseImage {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal] (P : MorphismProperty C)
    [P.IsMonoidalStable] (hμ : ∀ X Y, P (μ F X Y)) (hδ : ∀ X Y, P (δ F X Y)) (hε : P (ε F))
    (hη : P (η F)) : (P.inverseImage F).IsMonoidalStable := by
  have : (P.inverseImage F).IsMonoidal := .mk' _ fun f g hf hg => by
    show P (F.map (f ⊗ₘ g))
    rw [Functor.Monoidal.map_tensor]
    exact P.comp_mem _ _ (hδ _ _) (P.comp_mem _ _ (P.tensorHom_mem _ _ hf hg) (hμ _ _))
  exact
    { associator_hom_mem := fun X Y Z => by
        show P (F.map (α_ X Y Z).hom)
        rw [Functor.Monoidal.map_associator]
        exact P.comp_mem _ _ (hδ _ _) (P.comp_mem _ _ (P.whiskerRight_mem _ (hδ _ _) _)
          (P.comp_mem _ _ (MorphismProperty.associator_hom_mem P _ _ _)
            (P.comp_mem _ _ (P.whiskerLeft_mem _ _ (hμ _ _)) (hμ _ _))))
      associator_inv_mem := fun X Y Z => by
        show P (F.map (α_ X Y Z).inv)
        rw [Functor.Monoidal.map_associator_inv]
        exact P.comp_mem _ _ (hδ _ _) (P.comp_mem _ _ (P.whiskerLeft_mem _ _ (hδ _ _))
          (P.comp_mem _ _ (MorphismProperty.associator_inv_mem P _ _ _)
            (P.comp_mem _ _ (P.whiskerRight_mem _ (hμ _ _) _) (hμ _ _))))
      leftUnitor_hom_mem := fun X => by
        show P (F.map (λ_ X).hom)
        rw [Functor.Monoidal.map_leftUnitor]
        exact P.comp_mem _ _ (hδ _ _) (P.comp_mem _ _ (P.whiskerRight_mem _ hη _)
          (MorphismProperty.leftUnitor_hom_mem P _))
      leftUnitor_inv_mem := fun X => by
        show P (F.map (λ_ X).inv)
        rw [Functor.Monoidal.map_leftUnitor_inv]
        exact P.comp_mem _ _ (MorphismProperty.leftUnitor_inv_mem P _)
          (P.comp_mem _ _ (P.whiskerRight_mem _ hε _) (hμ _ _))
      rightUnitor_hom_mem := fun X => by
        show P (F.map (ρ_ X).hom)
        rw [Functor.Monoidal.map_rightUnitor]
        exact P.comp_mem _ _ (hδ _ _) (P.comp_mem _ _ (P.whiskerLeft_mem _ _ hη)
          (MorphismProperty.rightUnitor_hom_mem P _))
      rightUnitor_inv_mem := fun X => by
        show P (F.map (ρ_ X).inv)
        rw [Functor.Monoidal.map_rightUnitor_inv]
        exact P.comp_mem _ _ (MorphismProperty.rightUnitor_inv_mem P _)
          (P.comp_mem _ _ (P.whiskerLeft_mem _ _ hε) (hμ _ _)) }

end InverseImage

/-! ## One output in Prog of the calculus -/

namespace CalculusCfg

section Relabel

variable {Γ α β : Type u}

/-- **Moving the heads keeps the literals on a set**: along `e`, the literals of a configuration
on `A` become those on `A'`, when `e` sends exactly the symbols of `A` into `A'`; the symbols
inside terms, to the right, are on neither side. -/
theorem length_literalsOn_mapSymbols_sumMap (e : α → β) {A : Set α} {A' : Set β}
    (hA : ∀ x, e x ∈ A' ↔ x ∈ A) (E : Configuration (α ⊕ Γ)) :
    (literalsOn (Sum.inl '' A') (E.mapSymbols (Sum.map e id) (Sum.map e id)).out).length =
      (literalsOn (Sum.inl '' A) E.out).length :=
  length_literalsOn_mapSymbols _ _ E fun p _ => by
    rcases p with ⟨s, x | g⟩ <;> simp [hA]

/-- A configuration of a relabelled sorted series is the image of a configuration of the
series. -/
theorem exists_of_relabel_ne_zero (e : α ↪ β) {σ : SortedSeries Γ α}
    {E : Configuration (β ⊕ Γ)} (h : (ExecutionRules.relabel e σ).1 E ≠ 0) :
    ∃ E₀, E₀.mapSymbols (Sum.map e id) (Sum.map e id) = E ∧ σ.1 E₀ ≠ 0 :=
  Series.exists_of_pushforward_ne_zero
    (F := Configuration.mapSymbols (Sum.map e id) (Sum.map e id)) (σ := σ.1) h

/-- Relabelling along an injection keeps the weight of each configuration, at its image. -/
theorem relabel_apply_mapSymbols (e : α ↪ β) (σ : SortedSeries Γ α)
    (E : Configuration (α ⊕ Γ)) :
    (ExecutionRules.relabel e σ).1 (E.mapSymbols (Sum.map e id) (Sum.map e id)) = σ.1 E :=
  Series.pushforward_apply_of_injective (Configuration.mapSymbols_injective
    (SortedSeries.injective_sumMap e.injective) (SortedSeries.injective_sumMap e.injective)) σ.1 E

end Relabel

variable {Γ : Type u} {R S Q R' S' : CalculusProg Γ}

/-- **Wires have one output**: each clause of the wires of a relabelling `R → S` is a wire, with
one literal on `R` and one on `S`. -/
theorem oneOutput_wires (e : Prog.Relabelling R S) : OneOutput (Prog.wires e) := by
  intro E hE
  have hsum : (Prog.wires e).series.1 E = ∑ a, (signedWire ExecutionRules.wire (R.sign a)
      (Sum.inl a) (Sum.inr (e.toEquiv a)) : SortedSeries Γ (R.ports ⊕ S.ports)).1 E := by
    show (∑ a, _ : SortedSeries Γ _).1 E = _
    rw [AddSubmonoid.coe_finsetSum, Finset.sum_apply]
  rw [hsum] at hE
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hE
  have hw : ∀ x y : R.ports ⊕ S.ports,
      (ExecutionRules.wire x y : SortedSeries Γ (R.ports ⊕ S.ports)).1 E ≠ 0 →
        E = SortedSeries.wireConfiguration x y := fun x y h =>
    (Series.single_apply_ne_zero_iff (E := SortedSeries.wireConfiguration x y) one_ne_zero).1 h
  cases hs : R.sign a with
  | pos =>
    rw [hs] at ha
    rw [hw _ _ ha, SortedSeries.wireConfiguration, length_literalsOn_out_mk]
    simp [IsLiteralOn]
  | neg =>
    rw [hs] at ha
    rw [hw _ _ ha, SortedSeries.wireConfiguration, length_literalsOn_out_mk]
    simp [IsLiteralOn]

/-- **The identity has one output**: it is the wires of the identity relabelling. -/
theorem oneOutput_id (R : CalculusProg Γ) : OneOutput (𝟙 R) :=
  oneOutput_wires (Prog.Relabelling.refl R)

/-- **The tensor product of two morphisms with one output has one output**: each clause of
`f ⊗ g := f + g` is a clause of `f` or of `g`, placed in `(R ⊗ R')* ⊗ (S ⊗ S')`. -/
theorem oneOutput_tensorHom {f : R ⟶ S} {g : R' ⟶ S'} (hf : OneOutput f) (hg : OneOutput g) :
    OneOutput (f ⊗ₘ g) := by
  intro E hE
  have hval : (f ⊗ₘ g).series.1 E =
      (ExecutionRules.relabel (Embedding.sumMap Embedding.inl Embedding.inl) f.series).1 E +
        (ExecutionRules.relabel (Embedding.sumMap Embedding.inr Embedding.inr) g.series).1 E :=
    rfl
  rw [hval] at hE
  by_cases h :
      (ExecutionRules.relabel (Embedding.sumMap Embedding.inl Embedding.inl) f.series).1 E = 0
  · rw [h, zero_add] at hE
    obtain ⟨E₀, rfl, hE₀⟩ := exists_of_relabel_ne_zero _ hE
    exact (length_literalsOn_mapSymbols_sumMap _ (A := Set.range Sum.inr)
      (fun x => by cases x <;> simp) E₀).trans (hg E₀ hE₀)
  · obtain ⟨E₀, rfl, hE₀⟩ := exists_of_relabel_ne_zero _ h
    exact (length_literalsOn_mapSymbols_sumMap _ (A := Set.range Sum.inr)
      (fun x => by cases x <;> simp) E₀).trans (hf E₀ hE₀)

/-- **The composite of two morphisms with one output has one output** (Paper III at main
c21fa109, Lemma 7.7 (1), LOG-093): placed in `(R ⊕ Q) ⊕ S`, the clauses of `f` have one literal
on `S` and none on `Q`, those of `g` one literal on `Q`, and on `S` the literals of `f` have the
signs of `S` and those of `g` the opposite signs; so `Series.length_literalsOn_execution_add`
applies to `g ∘ f`, the execution on `S`. -/
theorem oneOutput_comp {f : R ⟶ S} {g : S ⟶ Q} (hf : OneOutput f) (hg : OneOutput g) :
    OneOutput (f ≫ g) := by
  classical
  intro E hE
  have hE' : (ExecutionRules.relabel
      (Embedding.inl : R.ports ⊕ Q.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports) (f ≫ g).series).1
      (E.mapSymbols (Sum.map Sum.inl id) (Sum.map Sum.inl id)) ≠ 0 :=
    (relabel_apply_mapSymbols _ _ E).trans_ne hE
  rw [CalculusProg.relabel_inl_comp_val] at hE'
  let sgn : ((R.ports ⊕ Q.ports) ⊕ S.ports) ⊕ Γ → Sign :=
    Sum.elim (Sum.elim (fun _ => .pos) S.sign) fun _ => .pos
  have key := Series.length_literalsOn_execution_add
    (C := Sum.inl '' Set.range fun q : Q.ports =>
      (Sum.inl (Sum.inr q) : (R.ports ⊕ Q.ports) ⊕ S.ports))
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩ ⟨_, ⟨q, hq⟩, h⟩
      cases Sum.inl.inj h ▸ hq)
    sgn
    (fun D hD => by
      obtain ⟨E₀, rfl, hE₀⟩ := exists_of_relabel_ne_zero _ hD
      exact (length_literalsOn_mapSymbols_sumMap _ (A := Set.range Sum.inr)
        (fun x => by cases x <;> simp [Prog.leftIn]) E₀).trans (hf E₀ hE₀))
    (fun D hD => by
      obtain ⟨E₀, rfl, hE₀⟩ := exists_of_relabel_ne_zero _ hD
      rw [length_literalsOn_mapSymbols_sumMap _ (A := ∅) fun x => by
        cases x <;> simp [Prog.leftIn], Set.image_empty, length_literalsOn_empty])
    (fun D hD p hp hpB => by
      obtain ⟨E₀, rfl, hE₀⟩ := exists_of_relabel_ne_zero _ hD
      rw [Configuration.heads_mapSymbols] at hp
      obtain ⟨⟨s, y⟩, hy, rfl⟩ := hp
      obtain ⟨x, rfl⟩ := (f.series.sorted hE₀).head_mem hy
      cases x with
      | inl a => simp [Prog.leftIn] at hpB
      | inr b =>
        have hs : s = S.sign b := f.liesOn (Sum.inr b) s ⟨E₀, hE₀, hy⟩
        simp [Prog.leftIn, sgn, hs])
    (fun D hD => by
      obtain ⟨E₀, rfl, hE₀⟩ := exists_of_relabel_ne_zero _ hD
      exact (length_literalsOn_mapSymbols_sumMap _ (A := Set.range Sum.inr)
        (fun x => by cases x <;> simp [Prog.rightIn]) E₀).trans (hg E₀ hE₀))
    (fun D hD p hp hpB => by
      obtain ⟨E₀, rfl, hE₀⟩ := exists_of_relabel_ne_zero _ hD
      rw [Configuration.heads_mapSymbols] at hp
      obtain ⟨⟨s, y⟩, hy, rfl⟩ := hp
      obtain ⟨x, rfl⟩ := (g.series.sorted hE₀).head_mem hy
      cases x with
      | inl b =>
        have hs : s = (S.sign b).flip := g.liesOn (Sum.inl b) s ⟨E₀, hE₀, hy⟩
        simp [Prog.rightIn, sgn, hs]
      | inr q => simp [Prog.rightIn] at hpB)
    hE'
  exact (length_literalsOn_mapSymbols_sumMap _ (A := Set.range Sum.inr)
    (fun x => by cases x <;> simp) E).symm.trans key

/-- **The morphisms with one output** of Prog of the calculus. -/
def oneOutputHoms : MorphismProperty (CalculusProg Γ) := fun _ _ f => OneOutput f

/-- The morphisms with one output are a wide subcategory of Prog of the calculus. -/
instance oneOutputHoms_isMultiplicative : (oneOutputHoms (Γ := Γ)).IsMultiplicative where
  id_mem R := oneOutput_id R
  comp_mem _ _ hf hg := oneOutput_comp hf hg

/-- The morphisms with one output are stable under the tensor product. -/
instance oneOutputHoms_isMonoidal : (oneOutputHoms (Γ := Γ)).IsMonoidal :=
  .mk' _ fun _ _ hf hg => oneOutput_tensorHom hf hg

/-- The associativity and unit isomorphisms of Prog of the calculus are wires, with one
output. -/
instance oneOutputHoms_isMonoidalStable : (oneOutputHoms (Γ := Γ)).IsMonoidalStable where
  associator_hom_mem _ _ _ := oneOutput_wires _
  associator_inv_mem _ _ _ := oneOutput_wires _
  leftUnitor_hom_mem _ := oneOutput_wires _
  leftUnitor_inv_mem _ := oneOutput_wires _
  rightUnitor_hom_mem _ := oneOutput_wires _
  rightUnitor_inv_mem _ := oneOutput_wires _

/-- The symmetry of Prog of the calculus is wires, with one output. -/
instance oneOutputHoms_isStableUnderBraiding :
    (oneOutputHoms (Γ := Γ)).IsStableUnderBraiding where
  braiding_hom_mem _ _ := oneOutput_wires _
  braiding_inv_mem _ _ := oneOutput_wires _

end CalculusCfg

/-! ## One output in Paper III's `Prog` -/

section Interfaces

variable {Sym : Type u}

/-- **The two readings of one output agree**: a morphism of Paper III's `Prog` has one output
read in `Sym` along a placement `i` exactly when it has one output in Prog of the calculus. The
configurations read in `Sym` are those of the morphism with their symbols placed along `i`, and a
head is on the place of `S` exactly when it is on `S`. -/
theorem InterfaceCfg.oneOutput_iff {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (f : R ⟶ S) : InterfaceCfg.OneOutput i f ↔ CalculusCfg.OneOutput f.hom := by
  have key : ∀ E₀, f.hom.series.1 E₀ ≠ 0 →
      (literalsOn (Set.range fun b => i (Sum.inr b))
        (E₀.mapSymbols (Sum.elim i id) (Sum.elim i id)).out).length =
        (literalsOn (Sum.inl '' Set.range Sum.inr) E₀.out).length := fun E₀ hE₀ =>
    length_literalsOn_mapSymbols _ _ E₀ fun p hp => by
      obtain ⟨x, hx⟩ := (f.hom.series.sorted hE₀).head_mem hp
      rw [← hx]
      rcases x with a | b
      · show i (Sum.inl a) ∈ Set.range (fun b => i (Sum.inr b)) ↔ _
        simp [i.injective.eq_iff]
      · exact iff_of_true ⟨b, rfl⟩ ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩
  have hsort : ∀ E₀, f.hom.series.1 E₀ ≠ 0 →
      (E₀.mapSymbols (Sum.elim i id) (Sum.elim i id)).sort =
        E₀.mapSymbols (Sum.map i id) (Sum.map i id) := fun E₀ hE₀ =>
    (Configuration.mapSymbols_mapSymbols _ _ Sum.inl Sum.inr E₀).trans
      (Configuration.mapSymbols_congr (f.hom.series.sorted hE₀) (fun _ => rfl) fun _ => rfl)
  constructor
  · intro h E₀ hE₀
    rw [← key E₀ hE₀]
    refine h _ ?_
    show (ExecutionRules.relabel i f.hom.series).1
      (E₀.mapSymbols (Sum.elim i id) (Sum.elim i id)).sort ≠ 0
    rw [hsort E₀ hE₀]
    exact (CalculusCfg.relabel_apply_mapSymbols i f.hom.series E₀).trans_ne hE₀
  · intro h E hE
    have hE' : (ExecutionRules.relabel i f.hom.series).1 E.sort ≠ 0 := hE
    obtain ⟨E₀, hE₀E, hE₀⟩ := CalculusCfg.exists_of_relabel_ne_zero i hE'
    have hE₀' : E = E₀.mapSymbols (Sum.elim i id) (Sum.elim i id) := by
      rw [← Configuration.fold_sort E, ← hE₀E, Configuration.fold,
        Configuration.mapSymbols_mapSymbols]
      congr 1 <;> funext x <;> cases x <;> rfl
    rw [hE₀', key E₀ hE₀]
    exact h E₀ hE₀

/-- One output does not depend on the placement. -/
theorem InterfaceCfg.oneOutput_congr {R S : InterfaceProg Sym}
    (i j : R.symbols ⊕ S.symbols ↪ Sym) (f : R ⟶ S) :
    InterfaceCfg.OneOutput i f ↔ InterfaceCfg.OneOutput j f :=
  (InterfaceCfg.oneOutput_iff i f).trans (InterfaceCfg.oneOutput_iff j f).symm

namespace InterfaceProg

/-- **The morphisms with one output** of Paper III's `Prog` (Paper III at main c21fa109,
Definition 7.6, LOG-092), read in Prog of the calculus; by `InterfaceCfg.oneOutput_iff`, those
with one output read in `Sym` along any placement. -/
def oneOutputHoms : MorphismProperty (InterfaceProg Sym) :=
  (CalculusCfg.oneOutputHoms (Γ := Sym)).inverseImage toCalculus

/-- A morphism of Paper III's `Prog` is in `Kc` when it has one output in Prog of the calculus. -/
theorem oneOutputHoms_iff {R S : InterfaceProg Sym} (f : R ⟶ S) :
    oneOutputHoms f ↔ CalculusCfg.OneOutput f.hom :=
  Iff.rfl

/-- **`Kc` is a subcategory of `Prog`** (Paper III at main c21fa109, Lemma 7.7 (1), LOG-093), on
all the interfaces. -/
instance oneOutputHoms_isMultiplicative : (oneOutputHoms (Sym := Sym)).IsMultiplicative :=
  inferInstanceAs ((CalculusCfg.oneOutputHoms (Γ := Sym)).inverseImage toCalculus).IsMultiplicative

/-- **The wires have one output**: Paper III's wires, the wires of a relabelling. -/
theorem oneOutputHoms_wires {R S : InterfaceProg Sym}
    (e : Prog.Relabelling (toCalculus.obj R) (toCalculus.obj S)) :
    oneOutputHoms (InducedCategory.homMk (Prog.wires e) : R ⟶ S) :=
  CalculusCfg.oneOutput_wires e

variable [Infinite Sym]

/-- **`Kc` contains the tensor product of any two of its morphisms** (Paper III at main
c21fa109, Lemma 7.7 (1), LOG-093), and the associativity and unit isomorphisms of `Prog`. -/
instance oneOutputHoms_isMonoidalStable : (oneOutputHoms (Sym := Sym)).IsMonoidalStable :=
  isMonoidalStable_inverseImage toCalculus _ (fun _ _ => CalculusCfg.oneOutput_wires _)
    (fun _ _ => CalculusCfg.oneOutput_wires _) (CalculusCfg.oneOutput_wires _)
    (CalculusCfg.oneOutput_wires _)

/-- **`Kc` contains the sum `f + f'` of any two of its morphisms, their tensor product**
(Paper III at main c21fa109, Lemma 7.7 (1), LOG-093). -/
theorem oneOutputHoms_tensorHom {R S R' S' : InterfaceProg Sym} {f : R ⟶ S} {f' : R' ⟶ S'}
    (hf : oneOutputHoms f) (hf' : oneOutputHoms f') : oneOutputHoms (f ⊗ₘ f') :=
  MorphismProperty.tensorHom_mem _ _ _ hf hf'

/-- The symmetry of Paper III's `Prog`, read in Prog of the calculus: that of Prog of the
calculus, between the wires `μIso`. -/
theorem toCalculus_map_braiding_hom (R S : InterfaceProg Sym) :
    toCalculus.map (β_ R S).hom = (μIso R S).inv ≫ (β_ _ _).hom ≫ (μIso S R).hom :=
  toCalculus.map_preimage _

/-- The inverse of the symmetry of Paper III's `Prog`, read in Prog of the calculus. -/
theorem toCalculus_map_braiding_inv (R S : InterfaceProg Sym) :
    toCalculus.map (β_ R S).inv = (μIso S R).inv ≫ (β_ _ _).inv ≫ (μIso R S).hom :=
  (toCalculus.map_preimage _).trans (Category.assoc _ _ _)

/-- `Kc` contains the symmetry of `Prog`, which is wires. -/
instance oneOutputHoms_isStableUnderBraiding :
    (oneOutputHoms (Sym := Sym)).IsStableUnderBraiding where
  braiding_hom_mem R S := by
    show CalculusCfg.OneOutput (toCalculus.map (β_ R S).hom)
    rw [toCalculus_map_braiding_hom]
    exact CalculusCfg.oneOutput_comp (CalculusCfg.oneOutput_wires _)
      (CalculusCfg.oneOutput_comp (CalculusCfg.oneOutput_wires _)
        (CalculusCfg.oneOutput_wires _))
  braiding_inv_mem R S := by
    show CalculusCfg.OneOutput (toCalculus.map (β_ R S).inv)
    rw [toCalculus_map_braiding_inv]
    exact CalculusCfg.oneOutput_comp (CalculusCfg.oneOutput_wires _)
      (CalculusCfg.oneOutput_comp (CalculusCfg.oneOutput_wires _)
        (CalculusCfg.oneOutput_wires _))

end InterfaceProg

/-- **Paper III's `Kc`** (Paper III at main c21fa109, Definition 7.6, LOG-092): the interfaces
with the morphisms of `Prog` with one output, a wide subcategory of `Prog`; for `Sym` infinite,
symmetric monoidal with the tensor product, the unit and the structure isomorphisms of `Prog`
(associativity, units and symmetry) (Lemma 7.7 (1), LOG-093). -/
abbrev OneOutputProg (Sym : Type u) : Type u :=
  WideSubcategory (InterfaceProg.oneOutputHoms (Sym := Sym))

end Interfaces

end Contraction.AtOne
