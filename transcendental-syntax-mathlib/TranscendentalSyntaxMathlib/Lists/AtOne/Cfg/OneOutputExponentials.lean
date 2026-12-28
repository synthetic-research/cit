import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.CofreeOneLiteral

/-!
# The morphisms of comonoids between interfaces

Paper III (Logic) at main c21fa109, Section 8 before Theorem 8.7, and the last sentence of
Theorem 8.7(1) (LOG-132), for every interface, on series at 1 in one set of symbols `Sym`, for
`Sym` infinite.

* **The morphisms into `(R, χ_1)`** (`InterfaceCfg.comp_chiOne_eq_self_iff`): a morphism
  `h : Q → R` of `Cfg` satisfies `h ≫ χ_1 = h` exactly when each of its configurations, read
  along any placement, has exactly one literal on the place of `R`. Read as a morphism of
  `Prog`, these are the morphisms with one output
  (`InterfaceCfg.comp_chiOne_eq_self_iff_oneOutput`).
* **The morphisms of comonoids** (`KarCfg.isComonHom_iff_exists_oneOutput`): the morphisms of
  comonoids from `(Q, id_Q)` to `(R, id_R)`, with the comonoids `(Q, [ ], e^{Δ_Q})` and
  `(R, [ ], e^{Δ_R})`, are the exponentials of the morphisms `Q → R` of `Prog` with one output.
* **Counting** (`Configuration.literalCount_relabel_of_heads`,
  `Configuration.sum_literalCount_eq_length_literalsOn`): the literals at `y` of a relabelled
  configuration are those at `x` when, among the symbols of its heads, exactly `x` goes to `y`;
  and the literals at the symbols of an injective family, summed, are the literals on its range.

The proof reads `h ≫ χ_1` along placements (`InterfaceCfg.toSym_comp_chiOne`), with `R` placed at
`m` and at a disjoint placement `c`: it is the part of `h` with one literal at the symbols `m a`,
relabelled from `m` to `c`. One way, a morphism with one literal there in each configuration is
its own part; the other way, the configurations of `h = h ≫ χ_1`, read at `m`, are relabelled
from those of `h` read at `c` with one literal at the symbols `c a`, and the counts move along the
relabelling.

Package declarations used: `Logic.sumElimEmbedding`, `Logic.sumElimEmbedding_apply` (from
`ExecutionRules/Rules.lean`); `KarCfg.eq_exponential_of_isComonHom`,
`KarCfg.isComonHom_exponential`, `KarCfg.ofInterface` (from
`Lists/AtOne/Cfg/CofreeOneLiteral.lean`); `length_literalsOn` (from
`Lists/AtOne/Cfg/Injectivity.lean`); `InterfaceCfg`, `InterfaceCfg.OneOutput`,
`InterfaceCfg.exponential`, `InterfaceCfg.homEquivProg`, `InterfaceCfg.toSym`,
`InterfaceCfg.toSym_injective`, `InterfaceProg.of` (from `Lists/AtOne/Cfg/Interfaces.lean`);
`KarCfg` (from `Lists/AtOne/Cfg/Karoubi.lean`); `CfgSeries.literalCountPartOn`,
`CfgSeries.literalCountPartOn_of_supportedOn`, `InterfaceCfg.chiOne`,
`InterfaceCfg.chiOne_comp_chiOne`, `InterfaceCfg.toSym_comp_chiOne` (from
`Lists/AtOne/Cfg/OneLiteral.lean`); `InterfaceCfg.homEquivAt` (from
`Lists/AtOne/Cfg/Placements.lean`); `CfgSeries.exists_of_relabel_ne_zero` (from
`Lists/AtOne/Cfg/Relabelling.lean`); `InterfaceCfg.toSym_congr`, `InterfaceCfg.toSym_eq_relabel`
(from `Lists/AtOne/Cfg/TensorPlacements.lean`); `literalsOn` (from `Lists/AtOne/Identity.lean`);
`Interface.exists_embedding_avoid`, the field `Interface.symbols` (from
`Lists/AtOne/Prog/Interfaces.lean`); `Configuration.relabel`, `Configuration.relabel_mk` (from
`Lists/AtOne/Relabelling.lean`); `Configuration.heads`, `Configuration.heads_mk`,
`Configuration.literalCount`, `Configuration.literalCount_eq_countAt_out`,
`Configuration.literalCount_mk`, `Configuration.out`, `countAt`, `literalAt`, `literalAt_literal`
(from `Lists/AtOne/Series.lean`); `IsLiteralOn` (from `Lists/ConfigurationAlgebra/Algebra.lean`);
`Configuration`, `Configuration.ind` (from `Lists/ConfigurationAlgebra/Configuration.lean`).

Core declarations used: `GroundSemantics.relabelItem`, `Item.literal`, `Item.term`, the field
`Literal.sign`, the field `Literal.symbol`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

open TranscendentalSyntax GroundSemantics CategoryTheory MonoidalCategory Idempotents
open Contraction.Logic
open scoped ComonObj Contraction.AtOne.InterfaceCfg.Bimonoid

namespace Contraction

universe u

variable {S : Type u}

/-- **The literals at `y` of a relabelled configuration are those at `x`**, when exactly `x`,
among the symbols of the heads, goes to `y`. -/
theorem Configuration.literalCount_relabel_of_heads [DecidableEq S] {ρ : S → S} {x y : S}
    {E : Configuration S} (hρ : ∀ p ∈ E.heads, ρ p.2 = y ↔ p.2 = x) :
    (E.relabel ρ).literalCount y = E.literalCount x := by
  induction E using Configuration.ind with
  | h L =>
    rw [Configuration.relabel_mk, Configuration.literalCount_mk, Configuration.literalCount_mk,
      countAt, countAt]
    show (L.map (relabelItem ρ)).countP (literalAt y) = L.countP (literalAt x)
    rw [List.countP_map]
    refine List.countP_congr fun z hz => ?_
    cases z with
    | term u => exact Iff.rfl
    | literal l =>
      have hl := hρ (l.sign, l.symbol) (by rw [Configuration.heads_mk]; exact ⟨_, hz, rfl⟩)
      show literalAt y (.literal { l with symbol := ρ l.symbol }) = true ↔
        literalAt x (.literal l) = true
      simp only [literalAt_literal, decide_eq_true_eq]
      exact hl

open Classical in
/-- **The literals at the symbols of an injective family**, summed, are the literals on its range,
counted as in `AtOne.literalsOn`. -/
theorem Configuration.sum_literalCount_eq_length_literalsOn [DecidableEq S] {α : Type*}
    [Fintype α] {m : α → S} (hm : Function.Injective m) (E : Configuration S) :
    ∑ a, E.literalCount (m a) = (AtOne.literalsOn (Set.range m) E.out).length := by
  rw [AtOne.length_literalsOn]
  simp only [Configuration.literalCount_eq_countAt_out, countAt]
  generalize E.out = L
  induction L with
  | nil => simp
  | cons z L ih =>
    simp only [List.countP_cons]
    rw [Finset.sum_add_distrib, ih]
    congr 1
    cases z with
    | term u =>
      have hu : ¬IsLiteralOn (Set.range m) (Item.term u) := fun h => h
      rw [ite_eq_right fun h => hu (of_decide_eq_true h)]
      exact Finset.sum_eq_zero fun a _ => ite_eq_right (by simp)
    | literal l =>
      by_cases hl : l.symbol ∈ Set.range m
      · obtain ⟨a₀, ha₀⟩ := hl
        have hpl : IsLiteralOn (Set.range m) (Item.literal l) := ⟨a₀, ha₀⟩
        rw [ite_eq_left (decide_eq_true hpl)]
        refine Eq.trans (Finset.sum_eq_single a₀ (fun b _ hb => ?_)
          (fun h => absurd (Finset.mem_univ a₀) h)) ?_
        · exact ite_eq_right fun h => hb (hm (ha₀.trans (of_decide_eq_true h))).symm
        · exact ite_eq_left (decide_eq_true ha₀.symm)
      · have hnl : ¬IsLiteralOn (Set.range m) (Item.literal l) := hl
        rw [ite_eq_right fun h => hnl (of_decide_eq_true h)]
        exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h =>
          hl ⟨a, (of_decide_eq_true h).symm⟩

namespace AtOne

namespace InterfaceCfg

variable {Sym : Type u}

/-- **The morphisms into `(R, χ_1)`** (Paper III, Section 8, before Theorem 8.7): a morphism
`h : Q → R` of `Cfg` satisfies `h ≫ χ_1 = h` exactly when each of its configurations, read along
a placement `i`, has exactly one literal on the place of `R`. -/
theorem comp_chiOne_eq_self_iff [DecidableEq Sym] [Infinite Sym] {Q R : InterfaceCfg Sym}
    (i : Q.symbols ⊕ R.symbols ↪ Sym) (h : Q ⟶ R) :
    h ≫ chiOne R = h ↔ ∀ K, toSym i h K ≠ 0 → ∑ b, K.literalCount (i (Sum.inr b)) = 1 := by
  obtain ⟨j, hj⟩ : ∃ j : Q.symbols ↪ Sym, ∀ a, j a = i (Sum.inl a) :=
    ⟨Function.Embedding.inl.trans i, fun _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : R.symbols ↪ Sym, ∀ b, m b = i (Sum.inr b) :=
    ⟨Function.Embedding.inr.trans i, fun _ => rfl⟩
  have hjm : ∀ a b, j a ≠ m b := fun a b e =>
    Sum.inl_ne_inr (i.injective ((hj a).symm.trans (e.trans (hm b))))
  obtain ⟨c, hc⟩ := Interface.exists_embedding_avoid R.symbols (Finset.univ.map i)
  have hci : ∀ x b, i x ≠ c b := fun x b e =>
    hc b (Finset.mem_map.2 ⟨x, Finset.mem_univ x, e⟩)
  have hjc : ∀ a b, j a ≠ c b := fun a b => by rw [hj]; exact hci _ b
  have hmc : ∀ a b, m a ≠ c b := fun a b => by rw [hm]; exact hci _ b
  have hi : toSym i h = toSym (sumElimEmbedding j m hjm) h :=
    toSym_congr (by rintro (a | b); exacts [(hj a).symm, (hm b).symm]) h
  rw [hi]
  simp only [← hm]
  constructor
  · intro hh K hK
    have e := toSym_comp_chiOne j c m hjc hjm (fun a b e => hmc b a e.symm) h
    rw [hh] at e
    rw [e] at hK
    obtain ⟨K', rfl, hK'⟩ := CfgSeries.exists_of_relabel_ne_zero hK
    have hpart : CfgSeries.literalCountPartOn c 1 (toSym (sumElimEmbedding j c hjc) h) K' =
        if ∑ a, K'.literalCount (c a) = 1 then toSym (sumElimEmbedding j c hjc) h K' else 0 :=
      rfl
    by_cases hcount : ∑ a, K'.literalCount (c a) = 1
    swap
    · exact absurd (hpart.trans (ite_eq_right hcount)) hK'
    rw [hpart, ite_eq_left hcount] at hK'
    rw [← hcount]
    refine Finset.sum_congr rfl fun b _ => Configuration.literalCount_relabel_of_heads ?_
    intro p hp
    obtain ⟨x, hx, -⟩ := (homEquivAt (sumElimEmbedding j c hjc) h).2 K' hK' hp
    rcases x with a | a
    · have hpa : p.2 = j a := hx.symm
      have hext : Function.extend c m id (j a) = j a :=
        Function.extend_apply' _ _ _ fun ⟨b', hb'⟩ => hjc a b' hb'.symm
      rw [hpa, hext]
      exact iff_of_false (hjm a b) (hjc a b)
    · obtain ⟨a', hpa⟩ : ∃ a' : R.symbols, c a' = p.2 := ⟨a, hx⟩
      rw [← hpa, c.injective.extend_apply]
      exact ⟨fun e => congrArg c (m.injective e), fun e => congrArg m (c.injective e)⟩
  · intro H
    apply toSym_injective (sumElimEmbedding j c hjc)
    rw [toSym_comp_chiOne j m c hjm hjc hmc h,
      CfgSeries.literalCountPartOn_of_supportedOn (m := m) (n := 1) H]
    refine (toSym_eq_relabel _ (fun x => ?_) h).symm
    rcases x with a | b
    · simp only [sumElimEmbedding_apply, Sum.elim_inl]
      exact (Function.extend_apply' (f := m) c id (j a) fun ⟨b, hb⟩ => hjm a b hb.symm).symm
    · simp only [sumElimEmbedding_apply, Sum.elim_inr]
      exact (m.injective.extend_apply c id b).symm

/-- **The morphisms into `(R, χ_1)` are those with one output** (Paper III, Theorem 8.7(1)): a
morphism `h : Q → R` of `Cfg` satisfies `h ≫ χ_1 = h` exactly when, as a morphism of `Prog`, it
has one output, read along any placement. -/
theorem comp_chiOne_eq_self_iff_oneOutput [Infinite Sym] {Q R : InterfaceCfg Sym}
    (i : Q.symbols ⊕ R.symbols ↪ Sym) (h : Q ⟶ R) :
    h ≫ chiOne R = h ↔ OneOutput i (homEquivProg Q R h) := by
  classical
  rw [comp_chiOne_eq_self_iff i h]
  refine forall_congr' fun K => imp_congr Iff.rfl ?_
  rw [Configuration.sum_literalCount_eq_length_literalsOn
    (m := fun b => i (Sum.inr b)) (i.injective.comp Sum.inr_injective) K]

end InterfaceCfg

namespace KarCfg

variable {Sym : Type u} [Infinite Sym]

/-- **The morphisms of comonoids between interfaces are the exponentials of the morphisms with
one output** (Paper III, Theorem 8.7(1)): a morphism `g : (Q, id_Q) → (R, id_R)` is a morphism
of comonoids, for `(Q, [ ], e^{Δ_Q})` and `(R, [ ], e^{Δ_R})`, exactly when it is `e^f` for a
morphism `f : Q → R` of `Prog` with one output, read along any placement. -/
theorem isComonHom_iff_exists_oneOutput {Q R : InterfaceCfg Sym}
    (i : Q.symbols ⊕ R.symbols ↪ Sym) (g : ofInterface Q ⟶ ofInterface R) :
    IsComonHom g ↔ ∃ f : InterfaceProg.of Q ⟶ InterfaceProg.of R,
      InterfaceCfg.OneOutput i f ∧ g.f = InterfaceCfg.exponential f := by
  constructor
  · intro hg
    refine ⟨InterfaceCfg.homEquivProg Q R (g.f ≫ InterfaceCfg.chiOne R), ?_,
      eq_exponential_of_isComonHom g⟩
    rw [← InterfaceCfg.comp_chiOne_eq_self_iff_oneOutput]
    exact (Category.assoc _ _ _).trans (congrArg (g.f ≫ ·) (InterfaceCfg.chiOne_comp_chiOne R))
  · rintro ⟨f, hf, hg⟩
    have hh := (InterfaceCfg.comp_chiOne_eq_self_iff_oneOutput i
      ((InterfaceCfg.homEquivProg Q R).symm f)).2 (by rwa [Equiv.apply_symm_apply])
    have e : g = (toKaroubi (InterfaceCfg Sym)).map (InterfaceCfg.exponential
        (InterfaceCfg.homEquivProg Q R ((InterfaceCfg.homEquivProg Q R).symm f))) := by
      rw [Equiv.apply_symm_apply]
      exact Karoubi.hom_ext _ _ hg
    rw [e]
    exact isComonHom_exponential _ hh

end KarCfg

end AtOne

end Contraction
