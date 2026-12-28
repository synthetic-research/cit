import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Recorders
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Relabelling

/-!
# Splitting and merging at 1

Paper III (Logic) at main c21fa109, Section 8, the proof of Theorem 8.7 (LOG-132),
`app-proofs-configurations.tex`, Steps 1 to 3 except (F3), for an interface `R = {a}` with one
symbol and its copies: the parts `χ_n` of the identity, splitting (F1), merging (F2), the identity
(F4), and (F5) for one configuration. Everything is about series at 1 under the product in one set
of symbols, with the expectation `E_A` of `Cfg/Expectation.lean`, as in `Cfg/Wires.lean`. The
morphisms of Kar(Cfg) and the comonoid `(R, [ ], e^{Δ_R})` of (F3) are not read here.

* **Gadgets with one template each** (`CfgWires.ofFamily_templateGadgets`,
  `CfgSeries.expectCount_ofFamily_mul_prod_gadget`): beside a product of gadgets
  `[a^{-s}(y), h_l(y)]`, a configuration with the literals `a^s(t i)` on `a` has one contraction
  for each bijection `β` of its literals with the gadgets, with each `a^s(t i)` turned into
  `h_{β i}(t i)`. For one template, this is the count beside a power of the gadget
  (`CfgSeries.expectCount_ofFamily_mul_pow_gadget`).
* **(F1)** (`CfgSeries.expect_ofFamily_mul_exp_sum_wire`, from
  `CfgSeries.expect_ofFamily_mul_exp_sum_gadget`): executing `a` beside `e^{Δ^{(n)}}`, the
  exponential of the sum of the wires from `a` to the copies `b j`, gives the sum over the maps `κ`
  from the literals on `a` to the copies of the configuration with the literal `i` relabelled to
  `b (κ i)`, each of the weight `1`. The paper's positions of the literals are here the literals
  listed first, as `CfgSeries.exists_literals_first` lists them.
* **(F2) for literals listed first** (`CfgSeries.expect_ofFamily_mul_exp_sum_wire_copies`):
  merging copies with one literal each relabels those literals, by
  `CfgSeries.expect_single_mul_prod_exp_wire`. For every interface and any configuration whose
  literals on the copies have the signs of their wires, (F2) is
  `CfgSeries.expect_single_mul_prod_exp_wire` with `CfgSeries.exp_sum`, at main c21fa109; the
  form here, with the literals listed first, is the one that (F5) uses.
* **The parts `χ_n = w^n / n!`** (`CfgSeries.chiSeries`): they add up to the identity `e^w`
  (`CfgSeries.tsum_chiSeries`); executing `a` beside `χ_n` keeps the configurations with exactly
  `n` literals on `a`, relabelled (`CfgSeries.expect_mul_chiSeries`, from the power test
  `CfgSeries.expect_single_mul_single_pow_wire`), on either side of the wire
  (`CfgSeries.chiSeries_flip`); the composite of `χ_n` and `χ_m` is `χ_n` for `m = n` and `0`
  otherwise (`CfgSeries.expect_chiSeries_mul_chiSeries`); and `χ_1` on each of several copies
  keeps the configurations with exactly one literal on each
  (`CfgSeries.expect_single_mul_prod_chiSeries_one`).
* **(F4)** (`CfgSeries.expect_merge_chi_one_split`): splitting into `n` copies, keeping one literal
  on each copy by `χ_1`, and merging the copies gives `n! χ_n`, with no count (see its proof).
* **(F5) for one configuration** (`CfgSeries.expect_split_merge`): for a configuration with
  exactly one literal on each copy, listed in copy order, merging the copies and then splitting
  into two copies `b'` and `b''` is the sum, over the sets `A` of copies, of merging those in `A`
  into `b'` and the others into `b''`. The paper's (F5) composes this with `χ_1^{⊗n}`; that
  composite, which needs Step 1 for several copies, a listing of the literals of several copies
  and linearity, is not proved here.

Package declarations used: `CfgSeries.expect`, `CfgSeries.expectHom`, `CfgSeries.expect_empty`,
`CfgSeries.expect_expect`, `CfgSeries.expect_mul_of_supportedOn`, `CfgSeries.expect_single`,
`CfgSeries.expect_smul`, `CfgSeries.expect_tsum`, `CfgSeries.expect_zero`,
`CfgSeries.ofCount_single`, `Configuration.heads_ofFamily`, `expectCount` (from
`Lists/AtOne/Cfg/Expectation.lean`); `CfgSeries`, `CfgSeries.SupportedOn`, `CfgSeries.exp`,
`CfgSeries.exp_single`, `CfgSeries.exp_sum`, `CfgSeries.mul_smul'`, `CfgSeries.mul_tsum`,
`CfgSeries.pushforward_single`, `CfgSeries.pushforward_smul`, `CfgSeries.pushforward_tsum`,
`CfgSeries.single`, `CfgSeries.single_mul_single`, `CfgSeries.smul_mul'`,
`CfgSeries.supportedOn_single`, `CfgSeries.tsum_mul`, `CfgSeries.tsum_single` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.prod_single_one` (from
`Lists/AtOne/Cfg/Recorders.lean`); `CfgSeries.relabel` (from `Lists/AtOne/Cfg/Relabelling.lean`);
`CfgSeries.exists_literals_first`, `CfgSeries.expect_single_mul_prod_exp_wire`,
`CfgWires.card_equiv_eq`, `CfgWires.expectCount_family`, `CfgWires.family`,
`CfgWires.gadgetConfiguration`, `CfgWires.gadgets`, `CfgWires.heads_wireConfiguration`,
`CfgWires.ofFamily_gadgets_one`, `CfgWires.unifier`, `CfgWires.unifier_apply`,
`CfgWires.unifier_apply_of_not_mem`, `CfgWires.wireConfiguration`,
`CfgWires.wireConfiguration_eq_gadget`, `Configuration.literalCount_ofFamily_sum_elim`,
`Configuration.literalCount_wireConfiguration`, `Configuration.relabel_ofFamily`, `exists_bound`
(from `Lists/AtOne/Cfg/Wires.lean`); `Configuration.heads_relabel`, `Configuration.relabel`,
`Configuration.relabel_id`, `Configuration.relabel_mk`, `Configuration.relabel_mul`,
`Configuration.relabel_of_free`, `Configuration.relabel_relabel` (from
`Lists/AtOne/Relabelling.lean`); `Configuration.free_iff_heads`, `Configuration.heads`,
`Configuration.heads_mk`, `Configuration.heads_mul`, `Configuration.heads_one`,
`Configuration.heads_pow_subset`, `Configuration.literalCount`, `Configuration.literalCount_mk`,
`Configuration.literalCount_pow`, `countAt`, `literalAt`, `literalAt_literal` (from
`Lists/AtOne/Series.lean`); `Configuration.Free`, `Configuration.free_one`, `IsLiteralOn` (from
`Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration`, `Configuration.FVarOf`,
`Configuration.ind`, `Configuration.mk_perm`, `Configuration.ofFamily`,
`Configuration.ofFamily_comp_equiv`, `Configuration.ofFamily_sum_elim`,
`Configuration.ofMultiset_coe` (from `Lists/ConfigurationAlgebra/Configuration.lean`); `Item.head`,
`Item.subst_eq_self`, `isLiteralOn_iff_head` (from `Lists/ConfigurationAlgebra/Matching.lean`).

Core declarations used: `GroundSemantics.relabelItem`, `Item`, `Item.literal`, `Item.subst`,
`Item.vars`, the field `Literal.sign`, the field `Literal.symbol`, `Sign`, `Sign.flip`,
`Sign.flip_flip`, `Term`, `Term.subst`, `Term.subst_var`, `Term.var`, `Term.vars`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open TranscendentalSyntax GroundSemantics

universe u

variable {S : Type u}

/-- **Relabelling the literals listed first**: along a map that fixes the symbols outside `A`, the
literals listed first get the new symbols, and the other items, without a literal on `A`, stay. -/
theorem Configuration.relabel_ofFamily_literals {ι μ : Type*} [Fintype ι] [Fintype μ]
    {A : Set S} {ρ : S → S} (hρ : ∀ x ∉ A, ρ x = x) (sg : ι → Sign) (c : ι → S)
    (t : ι → Term S) {g : μ → Item S} (hg : ∀ q, ¬IsLiteralOn A (g q)) :
    (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨sg i, c i, t i⟩) g)).relabel ρ =
      Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨sg i, ρ (c i), t i⟩) g) := by
  rw [Configuration.relabel_ofFamily]
  congr 1
  funext y
  rcases y with i | q
  · rfl
  · show relabelItem ρ (g q) = g q
    have hq := hg q
    generalize g q = x at hq ⊢
    cases x with
    | term u => rfl
    | literal l =>
      have hl : ρ l.symbol = l.symbol := hρ l.symbol hq
      show Item.literal { l with symbol := ρ l.symbol } = Item.literal l
      rw [hl]

/-- Relabelling fixes the configuration `[ ]`. -/
theorem Configuration.relabel_one (ρ : S → S) : (1 : Configuration S).relabel ρ = 1 :=
  Configuration.relabel_of_free (Configuration.free_one Set.univ) ρ

/-- Relabelling keeps powers. -/
theorem Configuration.relabel_pow (ρ : S → S) (E : Configuration S) (n : ℕ) :
    (E ^ n).relabel ρ = E.relabel ρ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Configuration.relabel_one]
  | succ n ih => rw [pow_succ, pow_succ, Configuration.relabel_mul, ih]

/-- Relabelling keeps finite products. -/
theorem Configuration.relabel_prod {ι : Type*} (ρ : S → S) (s : Finset ι)
    (E : ι → Configuration S) : (∏ i ∈ s, E i).relabel ρ = ∏ i ∈ s, (E i).relabel ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Configuration.relabel_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Configuration.relabel_mul, ih]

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

/-- The literals at `y` of a relabelled configuration are those at `y`, along a map that sends
exactly `y` to `y`: `Configuration.literalCount_relabel_of_heads` with `x = y`. -/
theorem Configuration.literalCount_relabel [DecidableEq S] {ρ : S → S} {y : S}
    (hρ : ∀ x, ρ x = y ↔ x = y) (E : Configuration S) :
    (E.relabel ρ).literalCount y = E.literalCount y :=
  Configuration.literalCount_relabel_of_heads fun p _ => hρ p.2

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification GroundSemantics
open scoped ENNReal

universe u

namespace CfgWires

/-! ## Wires -/

section WireFacts

variable {S : Type u}

/-- A wire read from its other end: `[b^s(y), a^{-s}(y)]` is the wire of the sign `-s` from `b`
to `a`. -/
theorem wireConfiguration_flip (s : Sign) (a b : S) :
    wireConfiguration s.flip b a = wireConfiguration s a b := by
  rw [wireConfiguration, wireConfiguration, Sign.flip_flip]
  exact Configuration.mk_perm (List.Perm.swap _ _ [])

/-- Relabelling a wire relabels its ends. -/
theorem relabel_wireConfiguration (ρ : S → S) (s : Sign) (a b : S) :
    (wireConfiguration s a b).relabel ρ = wireConfiguration s (ρ a) (ρ b) := by
  rw [wireConfiguration, Configuration.relabel_mk]
  rfl

/-- The heads of a product of wires are heads of its wires. -/
theorem mem_heads_prod_wireConfiguration {ι : Type*} {U : Finset ι} {sg : ι → Sign}
    {a b : ι → S} {p : Sign × S}
    (hp : p ∈ (∏ j ∈ U, wireConfiguration (sg j) (a j) (b j)).heads) :
    ∃ j ∈ U, p = ((sg j).flip, a j) ∨ p = (sg j, b j) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Configuration.heads_one] at hp
    exact absurd hp (Set.notMem_empty p)
  | insert i U hi ih =>
    rw [Finset.prod_insert hi, Configuration.heads_mul] at hp
    rcases hp with hp | hp
    · exact ⟨i, Finset.mem_insert_self i U, heads_wireConfiguration.1 hp⟩
    · obtain ⟨j, hj, h⟩ := ih hp
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

end WireFacts

/-! ## Gadgets with one template each -/

section Templates

variable {S : Type u} {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
  {s : Sign} {a : S} {t : κ → Term S} {g : μ → Item S} {v : ν → ℕ}

/-- **Lone literals beside other items**: a list beside the lone literals `a^{-s}(y_j)` and the
items `e j` is the list with the items `e j` among its other items, beside the lone literals. -/
theorem ofFamily_loneFamily (e : ν → Item S) :
    Configuration.ofFamily (Sum.elim (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g)
        (Sum.elim (fun j => Item.literal ⟨s.flip, a, .var (v j)⟩) e)) =
      Configuration.ofFamily (family s a t (Sum.elim g e) v) := by
  let E : (κ ⊕ μ) ⊕ (ν ⊕ ν) ≃ (κ ⊕ (μ ⊕ ν)) ⊕ ν :=
    { toFun := fun x => match x with
        | .inl (.inl i) => .inl (.inl i)
        | .inl (.inr p) => .inl (.inr (.inl p))
        | .inr (.inl j) => .inr j
        | .inr (.inr j) => .inl (.inr (.inr j))
      invFun := fun x => match x with
        | .inl (.inl i) => .inl (.inl i)
        | .inl (.inr (.inl p)) => .inl (.inr p)
        | .inl (.inr (.inr j)) => .inr (.inr j)
        | .inr j => .inr (.inl j)
      left_inv := by rintro ((i | p) | (j | j)) <;> rfl
      right_inv := by rintro ((i | p | j) | j) <;> rfl }
  refine Eq.trans ?_ (Configuration.ofFamily_comp_equiv E _)
  congr 1
  funext x
  rcases x with ((i | p) | (j | j)) <;> rfl

/-- **The contraction beside gadgets with one template each**: along each bijection `β`, the item
`h_j(y_j)` of the gadget `j` becomes `h_j(t i)` for `j = β i`, so the contraction is the list with
each `a^s(t i)` turned into `h_{β i}(t i)`, for templates that commute with substitutions. -/
theorem ofFamily_subst_unifier_templates (hv : Function.Injective v)
    (hgv : ∀ p, ∀ x ∈ (g p).vars, x ∉ Set.range v) {h : ν → Term S → Item S}
    (hsub : ∀ j u θ, (h j u).subst θ = h j (u.subst θ)) (β : κ ≃ ν) :
    Configuration.ofFamily
        (fun p => ((Sum.elim g fun j => h j (.var (v j))) p).subst (unifier t v β)) =
      Configuration.ofFamily (Sum.elim (fun i => h (β i) (t i)) g) := by
  refine Eq.trans ?_ (Configuration.ofFamily_comp_equiv
    ((Equiv.sumComm μ ν).trans (Equiv.sumCongr β.symm (Equiv.refl μ))) _)
  congr 1
  funext p
  rcases p with q | j
  · exact Contraction.Item.subst_eq_self fun x hx => unifier_apply_of_not_mem β (hgv q x hx)
  · show (h j (.var (v j))).subst (unifier t v β) = h (β (β.symm j)) (t (β.symm j))
    rw [hsub, Term.subst_var, unifier_apply hv β, Equiv.apply_symm_apply]

end Templates

section Products

variable {S : Type u}

/-- The gadgets `[a^{-s}(y_l), h_l(y_l)]`, `l < n`, of the sign `s` on `a`, one template each, with
the variables `y_l = V + l`. -/
def templateGadgets (s : Sign) (a : S) {n : ℕ} (h : Fin n → Term S → Item S) (V : ℕ) :
    Fin n ⊕ Fin n → Item S :=
  Sum.elim (fun l => .literal ⟨s.flip, a, .var (V + l)⟩) fun l => h l (.var (V + l))

/-- **Products of gadgets**: `n` gadgets with distinct variables are the product of their
configurations, for templates that commute with substitutions and keep the variables. -/
theorem ofFamily_templateGadgets (s : Sign) (a : S) (V : ℕ) :
    ∀ {n : ℕ} (h : Fin n → Term S → Item S), (∀ l u θ, (h l u).subst θ = h l (u.subst θ)) →
      (∀ l u, (h l u).vars = u.vars) →
      Configuration.ofFamily (templateGadgets s a h V) = ∏ l, gadgetConfiguration s a (h l)
  | 0, h, _, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, Configuration.ofFamily, Finset.univ_eq_empty,
      Finset.empty_val, Multiset.map_zero, ← Multiset.coe_nil, Configuration.ofMultiset_coe]
    rfl
  | n + 1, h, hsub, hvars => by
    have hap : ∀ x, Configuration.FVarOf x (templateGadgets s a (fun l => h l.castSucc) V) →
        ¬Configuration.FVarOf x (gadgets s a (h (Fin.last n)) (V + n) 1) := by
      rintro x ⟨i, hi⟩ ⟨i', hi'⟩
      have hlt : ∀ j : Fin n, (j : ℕ) < n := fun j => j.isLt
      rcases i with j | j <;> rcases i' with j' | j' <;>
        simp only [templateGadgets, gadgets, Sum.elim_inl, Sum.elim_inr, hvars] at hi hi' <;>
        simp [TranscendentalSyntax.Item.vars, Term.vars] at hi hi' <;>
        have := hlt j <;> omega
    have he : templateGadgets s a h V =
        Sum.elim (templateGadgets s a (fun l => h l.castSucc) V)
            (gadgets s a (h (Fin.last n)) (V + n) 1) ∘
          ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
            (Equiv.sumSumSumComm _ _ _ _)) := by
      funext x
      rcases x with j | j <;> induction j using Fin.lastCases with
      | last => simp [templateGadgets, gadgets, Equiv.sumSumSumComm]
      | cast j => simp [templateGadgets, gadgets, Equiv.sumSumSumComm]
    rw [he, Configuration.ofFamily_comp_equiv, Configuration.ofFamily_sum_elim hap,
      ofFamily_templateGadgets s a V (fun l => h l.castSucc) (fun l => hsub _)
        (fun l => hvars _),
      ofFamily_gadgets_one (hsub _), Fin.prod_univ_castSucc]

end Products

end CfgWires

namespace CfgSeries

variable {S : Type u}

/-! ## Counts beside products of gadgets -/

/-- **The count beside a product of gadgets**: a configuration whose literals on `a` are
`a^s(t i)`, `k` of them, beside the gadgets `[a^{-s}(y), h_l(y)]`, `l < n`, has on `a` one
contraction for each bijection `β` of the literals with the gadgets: the configuration with each
`a^s(t i)` turned into `h_{β i}(t i)`. -/
theorem expectCount_ofFamily_mul_prod_gadget {a : S} {n : ℕ} {h : Fin n → Term S → Item S}
    (hh : ∀ l u, ¬IsLiteralOn {a} (h l u)) (hsub : ∀ l u θ, (h l u).subst θ = h l (u.subst θ))
    (hvars : ∀ l u, (h l u).vars = u.vars) (s : Sign) {k p : ℕ} (t : Fin k → Term S)
    (g : Fin p → Item S) (hg : ∀ q, ¬IsLiteralOn {a} (g q)) :
    expectCount {a}
        (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g) *
          ∏ l, CfgWires.gadgetConfiguration s a (h l)) =
      ∑ β : Fin k ≃ Fin n,
        Finsupp.single (Configuration.ofFamily (Sum.elim (fun i => h (β i) (t i)) g)) 1 := by
  classical
  obtain ⟨V₁, hV₁⟩ := exists_bound fun i => (t i).vars
  obtain ⟨V₂, hV₂⟩ := exists_bound fun q => (g q).vars
  have hv : Function.Injective fun j : Fin n => V₁ + V₂ + (j : ℕ) := fun j j' hj =>
    Fin.ext (by simpa using hj)
  have hap : ∀ x, Configuration.FVarOf x (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g) →
      ¬Configuration.FVarOf x (CfgWires.templateGadgets s a h (V₁ + V₂)) := by
    rintro x ⟨y, hy⟩ ⟨z, hz⟩
    have hx : x < V₁ + V₂ := by
      rcases y with i | q
      · have := hV₁ i x hy
        omega
      · have := hV₂ q x hy
        omega
    rcases z with j | j <;>
      simp only [CfgWires.templateGadgets, Sum.elim_inl, Sum.elim_inr, hvars] at hz <;>
      simp [TranscendentalSyntax.Item.vars, Term.vars] at hz <;>
      omega
  have hg' : ∀ p', ¬IsLiteralOn {a}
      ((Sum.elim g fun j : Fin n => h j (.var (V₁ + V₂ + (j : ℕ)))) p') := by
    rintro (q | j)
    exacts [hg q, hh _ _]
  rw [← CfgWires.ofFamily_templateGadgets s a (V₁ + V₂) h hsub hvars,
    ← Configuration.ofFamily_sum_elim hap, CfgWires.templateGadgets,
    CfgWires.ofFamily_loneFamily (v := fun j : Fin n => V₁ + V₂ + (j : ℕ)),
    CfgWires.expectCount_family hg' hv (fun i x hx ⟨j, hj⟩ => by
      have := hV₁ i x hx
      simp only at hj
      omega)]
  exact Finset.sum_congr rfl fun β _ => by
    rw [CfgWires.ofFamily_subst_unifier_templates hv (fun q x hx ⟨j, hj⟩ => by
      have := hV₂ q x hx
      simp only at hj
      omega) hsub β]

/-- **The count beside a power of a gadget**: `k!` times the configuration with each `a^s(t i)`
turned into `h(t i)` when the power is the number `k` of literals on `a`, and none otherwise. -/
theorem expectCount_ofFamily_mul_pow_gadget {a : S} {h : Term S → Item S}
    (hh : ∀ u, ¬IsLiteralOn {a} (h u)) (hsub : ∀ u θ, (h u).subst θ = h (u.subst θ))
    (hvars : ∀ u, (h u).vars = u.vars) (s : Sign) {k p : ℕ} (t : Fin k → Term S)
    (g : Fin p → Item S) (hg : ∀ q, ¬IsLiteralOn {a} (g q)) (n : ℕ) :
    expectCount {a}
        (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g) *
          CfgWires.gadgetConfiguration s a h ^ n) =
      (if k = n then k.factorial else 0) •
        Finsupp.single (Configuration.ofFamily (Sum.elim (fun i => h (t i)) g)) 1 := by
  rw [← Fin.prod_const n (CfgWires.gadgetConfiguration s a h),
    expectCount_ofFamily_mul_prod_gadget (h := fun _ => h) (fun _ => hh) (fun _ => hsub)
      (fun _ => hvars) s t g hg, Finset.sum_const, Finset.card_univ, CfgWires.card_equiv_eq,
    Fintype.card_fin, Fintype.card_fin]

/-- The expectation keeps finite sums. -/
theorem expect_sum (A : Set S) {ι : Type*} (s : Finset ι) (f : ι → CfgSeries S) :
    expect A (∑ i ∈ s, f i) = ∑ i ∈ s, expect A (f i) :=
  map_sum (expectHom A) f s

/-! ## Splitting: (F1) -/

/-- **(F1) for gadgets**: executing `a` on a configuration whose literals on `a` are `a^s(t i)`,
beside the exponential of a sum of gadgets `[a^{-s}(y), h_j(y)]`, is the sum over the maps `κ`
from the literals to the gadgets of the configuration with each `a^s(t i)` turned into
`h_{κ i}(t i)`, each of the weight `1`. The term of the power `n` is a sum over the words
`c` of length `n` in the gadgets and the bijections `β` of the literals with the letters of `c`;
it vanishes unless `n = k`, and then each map `κ = c ∘ β` arises `k!` times. -/
theorem expect_ofFamily_mul_exp_sum_gadget {ι : Type*} [Fintype ι] {a : S}
    {h : ι → Term S → Item S} (hh : ∀ j u, ¬IsLiteralOn {a} (h j u))
    (hsub : ∀ j u θ, (h j u).subst θ = h j (u.subst θ)) (hvars : ∀ j u, (h j u).vars = u.vars)
    (s : Sign) {k p : ℕ} (t : Fin k → Term S) (g : Fin p → Item S)
    (hg : ∀ q, ¬IsLiteralOn {a} (g q)) :
    expect {a}
        (single (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g)) 1 *
          exp (∑ j, single (CfgWires.gadgetConfiguration s a (h j)) 1)) =
      ∑ κ : Fin k → ι,
        single (Configuration.ofFamily (Sum.elim (fun i => h (κ i) (t i)) g)) 1 := by
  classical
  set K := Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g)
  set F : (Fin k → ι) → CfgSeries S := fun κ =>
    single (Configuration.ofFamily (Sum.elim (fun i => h (κ i) (t i)) g)) 1 with hF
  have hterm : ∀ N : ℕ, expect {a}
      (single K 1 * (∑ j, single (CfgWires.gadgetConfiguration s a (h j)) 1) ^ N) =
        ∑ c : Fin N → ι, ∑ β : Fin k ≃ Fin N, F (c ∘ β) := by
    intro N
    rw [← Fin.prod_const, Fintype.prod_sum, Finset.mul_sum, expect_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [prod_single_one, single_mul_single, mul_one, expect_single, one_smul,
      expectCount_ofFamily_mul_prod_gadget (h := fun l => h (c l)) (fun l => hh _)
        (fun l => hsub _) (fun l => hvars _) s t g hg, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [ofCount_single, Nat.cast_one]
    rfl
  rw [exp, mul_tsum, expect_tsum]
  simp only [mul_smul', expect_smul, hterm]
  rw [tsum_eq_single k fun N hN => by
    rw [Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun β _ =>
      (hN (by simpa using (Fintype.card_congr β).symm)).elim, smul_zero]]
  have hβ : ∀ β : Fin k ≃ Fin k, ∑ c : Fin k → ι, F (c ∘ β) = ∑ κ, F κ := fun β =>
    Fintype.sum_equiv (Equiv.arrowCongr β.symm (Equiv.refl ι)) _ _ fun c => rfl
  rw [Finset.sum_comm, Finset.sum_congr rfl fun β _ => hβ β, Finset.sum_const, Finset.card_univ,
    CfgWires.card_equiv_eq, ite_eq_left rfl, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    smul_smul, ENNReal.inv_mul_cancel (by exact_mod_cast k.factorial_ne_zero)
      (ENNReal.natCast_ne_top _), one_smul]

/-- **(F1)**: executing `a` on a configuration whose literals on `a` are `a^s(t i)`, beside the
exponential of the sum of the wires from `a` to copies `b j`, is the sum over the maps `κ` from the
literals to the copies of the configuration with each `a^s(t i)` relabelled to the copy `b (κ i)`,
each of the weight `1`. -/
theorem expect_ofFamily_mul_exp_sum_wire {ι : Type*} [Fintype ι] {a : S}
    {b : ι → S} (hb : ∀ j, b j ≠ a) (s : Sign) {k p : ℕ} (t : Fin k → Term S)
    (g : Fin p → Item S) (hg : ∀ q, ¬IsLiteralOn {a} (g q)) :
    expect {a}
        (single (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g)) 1 *
          exp (∑ j, single (CfgWires.wireConfiguration s a (b j)) 1)) =
      ∑ κ : Fin k → ι,
        single (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, b (κ i), t i⟩) g)) 1 :=
  expect_ofFamily_mul_exp_sum_gadget (h := fun j u => Item.literal ⟨s, b j, u⟩)
    (fun j _ => hb j) (fun _ _ _ => rfl) (fun _ _ => rfl) s t g hg

/-! ## Merging: (F2) for literals listed first -/

/-- **(F2) for literals listed first**: executing the copies `c l` on a configuration with one
literal `c_l^s(t l)` on each, beside the exponentials of the wires from `c l` to `d l`, relabels
each `c l` to `d l`; by `CfgSeries.expect_single_mul_prod_exp_wire`. -/
theorem expect_ofFamily_mul_exp_sum_wire_copies {n p : ℕ} {c d : Fin n → S} (s : Sign)
    (hc : Function.Injective c) (hcd : ∀ l l', d l' ≠ c l) (t : Fin n → Term S)
    (g : Fin p → Item S) (hg : ∀ q, ¬IsLiteralOn (Set.range c) (g q)) :
    expect (Set.range c)
        (single (Configuration.ofFamily (Sum.elim (fun l => Item.literal ⟨s, c l, t l⟩) g)) 1 *
          exp (∑ l, single (CfgWires.wireConfiguration s (c l) (d l)) 1)) =
      single (Configuration.ofFamily (Sum.elim (fun l => Item.literal ⟨s, d l, t l⟩) g)) 1 := by
  classical
  have hK : ∀ l ∈ (Finset.univ : Finset (Fin n)), ∀ s', (s', c l) ∈
      (Configuration.ofFamily (Sum.elim (fun l => Item.literal ⟨s, c l, t l⟩) g)).heads →
        s' = s := by
    intro l _ s' hs'
    rw [Configuration.heads_ofFamily] at hs'
    obtain ⟨i, hi⟩ := hs'
    rcases i with l' | q
    · simp only [Sum.elim_inl, Item.head, Option.some.injEq, Prod.mk.injEq] at hi
      exact hi.1.symm
    · exact absurd (isLiteralOn_iff_head.2 ⟨s', c l, hi, Set.mem_range_self l⟩) (hg q)
  have h := expect_single_mul_prod_exp_wire c d (fun _ => s) hc hcd Finset.univ _ hK
    (Function.extend c d id) (fun l _ => hc.extend_apply d id l)
    (fun z hz => Function.extend_apply' d id z fun ⟨l, hl⟩ => hz l (Finset.mem_univ l) hl)
  rw [Finset.coe_univ, Set.image_univ] at h
  rw [exp_sum, h, Configuration.relabel_ofFamily_literals (A := Set.range c)
    (fun z hz => Function.extend_apply' d id z fun ⟨l, hl⟩ => hz ⟨l, hl⟩) (fun _ => s) c t hg]
  simp only [hc.extend_apply]

/-! ## The parts `χ_n` -/

/-- **The part `χ_n` of the identity of one symbol** (Step 1): `w^n / n!` for the wire `w` of the
sign `s` from `a` to `b`. -/
noncomputable def chiSeries (s : Sign) (a b : S) (n : ℕ) : CfgSeries S :=
  (n.factorial : ℝ≥0∞)⁻¹ • single (CfgWires.wireConfiguration s a b ^ n) 1

/-- **The parts add up to the identity**: `∑_n χ_n = e^w`. -/
theorem tsum_chiSeries (s : Sign) (a b : S) :
    ∑' n, chiSeries s a b n = exp (single (CfgWires.wireConfiguration s a b) 1) := by
  rw [exp_single]
  rfl

/-- `χ_n` read from the other end of its wire. -/
theorem chiSeries_flip (s : Sign) (a b : S) (n : ℕ) :
    chiSeries s.flip b a n = chiSeries s a b n := by
  rw [chiSeries, chiSeries, CfgWires.wireConfiguration_flip]

/-- `χ_1` is its wire. -/
theorem chiSeries_one (s : Sign) (a b : S) :
    chiSeries s a b 1 = single (CfgWires.wireConfiguration s a b) 1 := by
  rw [chiSeries, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one]

/-- **The power test for a wire**: executing `a` on a configuration whose literals on `a` have the
sign `s`, beside the power `[a^{-s}(y), b^s(y)]^n` of the wire, gives `n!` times the configuration
with `a` relabelled to `b` when it has `n` literals on `a`, and `0` otherwise. -/
theorem expect_single_mul_single_pow_wire [DecidableEq S] {a b : S} (hab : b ≠ a) (s : Sign)
    (K : Configuration S) (hK : ∀ s', (s', a) ∈ K.heads → s' = s) (n : ℕ) :
    expect {a} (single K 1 * single (CfgWires.wireConfiguration s a b ^ n) 1) =
      (if K.literalCount a = n then (n.factorial : ℝ≥0∞) else 0) •
        single (K.relabel (Function.update id a b)) 1 := by
  obtain ⟨k, p, t, g, hKe, hg⟩ := exists_literals_first K hK
  have hrel := Configuration.relabel_ofFamily_literals (A := {a})
    (ρ := Function.update id a b)
    (fun x hx => Function.update_of_ne (fun h => hx (Set.mem_singleton_iff.2 h)) _ _)
    (fun _ => s) (fun _ => a) t hg
  rw [Function.update_self] at hrel
  rw [← hKe, hrel, single_mul_single, mul_one, expect_single, one_smul,
    CfgWires.wireConfiguration_eq_gadget,
    expectCount_ofFamily_mul_pow_gadget (a := a) (h := fun u => Item.literal ⟨s, b, u⟩)
      (fun _ => hab) (fun _ _ => rfl) (fun _ => rfl) s t g hg n,
    map_nsmul, ofCount_single, Nat.cast_one, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    Configuration.literalCount_ofFamily_sum_elim s t g hg]
  by_cases h : k = n
  · subst h
    simp
  · simp [h]

/-- The part of a series whose configurations have exactly `n` literals on `x`. -/
noncomputable def literalCountPart [DecidableEq S] (x : S) (n : ℕ) (σ : CfgSeries S) :
    CfgSeries S :=
  fun K => if K.literalCount x = n then σ K else 0

/-- **Composing with `χ_n` keeps the part with `n` literals** (Step 1, by (E3)): executing `a` on a
series whose literals on `a` have the sign `s`, beside `χ_n` of the wire from `a` to `b`, keeps the
configurations with exactly `n` literals on `a`, relabelled to `b`. -/
theorem expect_mul_chiSeries [DecidableEq S] {a b : S} (hab : b ≠ a) (s : Sign)
    (σ : CfgSeries S) (hσ : ∀ K, σ K ≠ 0 → ∀ s', (s', a) ∈ K.heads → s' = s) (n : ℕ) :
    expect {a} (σ * chiSeries s a b n) =
      relabel (Function.update id a b) (literalCountPart a n σ) := by
  conv_lhs => rw [← tsum_single σ]
  conv_rhs => rw [← tsum_single (literalCountPart a n σ)]
  rw [tsum_mul, expect_tsum]
  unfold relabel
  rw [pushforward_tsum]
  refine tsum_congr fun K => ?_
  rw [smul_mul', expect_smul, pushforward_smul, pushforward_single, chiSeries, mul_smul',
    expect_smul]
  by_cases hK : σ K = 0
  · simp [literalCountPart, hK]
  · rw [expect_single_mul_single_pow_wire hab s K (hσ K hK) n]
    simp only [literalCountPart]
    split_ifs with h
    · rw [smul_smul (n.factorial : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel
        (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _), one_smul]
    · simp

/-- **`χ_n ∘ χ_m` is `χ_n` for `m = n` and `0` otherwise** (Step 1). -/
theorem expect_chiSeries_mul_chiSeries {a b c : S} (hab : a ≠ b) (hcb : c ≠ b)
    (s : Sign) (n m : ℕ) :
    expect {b} (chiSeries s a b n * chiSeries s b c m) =
      if n = m then chiSeries s a c n else 0 := by
  classical
  have hK : ∀ s', (s', b) ∈ (CfgWires.wireConfiguration s a b ^ n).heads → s' = s := by
    intro s' hs'
    rcases CfgWires.heads_wireConfiguration.1 (Configuration.heads_pow_subset _ n hs') with h | h
    · exact absurd (Prod.mk.inj h).2 (Ne.symm hab)
    · exact (Prod.mk.inj h).1
  have hcount : (CfgWires.wireConfiguration s a b ^ n).literalCount b = n := by
    rw [Configuration.literalCount_pow, Configuration.literalCount_wireConfiguration,
      ite_eq_right hab, ite_eq_left rfl, zero_add, mul_one]
  have hrel : (CfgWires.wireConfiguration s a b ^ n).relabel (Function.update id b c) =
      CfgWires.wireConfiguration s a c ^ n := by
    rw [Configuration.relabel_pow, CfgWires.relabel_wireConfiguration, Function.update_self,
      Function.update_of_ne hab]
    rfl
  simp only [chiSeries]
  rw [smul_mul', mul_smul', expect_smul, expect_smul,
    expect_single_mul_single_pow_wire hcb s _ hK m, hcount, hrel]
  split_ifs with h
  · subst h
    rw [smul_smul ((n.factorial : ℝ≥0∞)⁻¹) (n.factorial : ℝ≥0∞), ENNReal.inv_mul_cancel
      (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _), one_smul]
  · simp

/-- **`χ_1` on each copy keeps one literal on each** (Step 1): executing the copies `b j`,
`j ∈ U`, on a configuration whose literals on them have the sign `s`, beside `χ_1` of the wires
from `b j` to `b' j`, gives the configuration relabelled to the `b' j` when it has exactly one
literal on each `b j`, and `0` otherwise; one copy at a time, by (E1) and (E2). -/
theorem expect_single_mul_prod_chiSeries_one [DecidableEq S] {T : Type*} (b b' : T → S)
    (s : Sign) (hb : Function.Injective b) (hbb' : ∀ j j', b' j' ≠ b j) (U : Finset T) :
    ∀ K : Configuration S, (∀ j ∈ U, ∀ s', (s', b j) ∈ K.heads → s' = s) →
      ∀ ρ : S → S, (∀ j ∈ U, ρ (b j) = b' j) → (∀ c, (∀ j ∈ U, b j ≠ c) → ρ c = c) →
        expect (b '' U) (single K 1 * ∏ j ∈ U, chiSeries s (b j) (b' j) 1) =
          if ∀ j ∈ U, K.literalCount (b j) = 1 then single (K.relabel ρ) 1 else 0 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro K _ ρ _ hρ
    have hid : ρ = id := funext fun c => hρ c fun j hj => absurd hj (Finset.notMem_empty j)
    rw [Finset.coe_empty, Set.image_empty, Finset.prod_empty, mul_one, expect_empty, hid,
      Configuration.relabel_id, ite_eq_left fun j hj => absurd hj (Finset.notMem_empty j)]
  | insert j₀ U hj₀ ih =>
    intro K hK ρ hρ₁ hρ₂
    set P := ∏ j ∈ U, chiSeries s (b j) (b' j) 1
    have hP : P.SupportedOn (Configuration.Free {b j₀}) := by
      have hPe : P = single (∏ j ∈ U, CfgWires.wireConfiguration s (b j) (b' j)) 1 := by
        simp only [P, chiSeries_one]
        exact prod_single_one _ _
      rw [hPe]
      refine supportedOn_single ?_ 1
      rw [Configuration.free_iff_heads]
      intro p hp hpb
      rw [Set.mem_singleton_iff] at hpb
      obtain ⟨j, hj, h | h⟩ := CfgWires.mem_heads_prod_wireConfiguration hp
      · rw [h] at hpb
        exact hj₀ (by rw [← hb hpb]; exact hj)
      · rw [h] at hpb
        exact hbb' j₀ j hpb
    have hu : ∀ j ∈ U, ∀ x, Function.update id (b j₀) (b' j₀) x = b j ↔ x = b j := by
      intro j hj x
      by_cases hx : x = b j₀
      · subst hx
        rw [Function.update_self]
        exact ⟨fun h => absurd h (hbb' j j₀), fun h => (hj₀ (by rw [hb h]; exact hj)).elim⟩
      · rw [Function.update_of_ne hx, id]
    have hK₁ : ∀ j ∈ U, ∀ s',
        (s', b j) ∈ (K.relabel (Function.update id (b j₀) (b' j₀))).heads → s' = s := by
      intro j hj s' hs'
      rw [Configuration.heads_relabel] at hs'
      obtain ⟨⟨s'', c⟩, hc, hq⟩ := hs'
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      obtain rfl : c = b j := (hu j hj c).1 hq
      exact hK j (Finset.mem_insert_of_mem hj) _ hc
    obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = Function.update ρ (b j₀) (b j₀) := ⟨_, rfl⟩
    have hcomp : ρ' ∘ Function.update id (b j₀) (b' j₀) = ρ := by
      funext c
      by_cases hc : c = b j₀
      · subst hc
        rw [Function.comp_apply, Function.update_self, hρ', Function.update_of_ne (hbb' j₀ j₀),
          hρ₂ (b' j₀) fun j _ => (hbb' j j₀).symm, hρ₁ j₀ (Finset.mem_insert_self j₀ U)]
      · rw [Function.comp_apply, Function.update_of_ne hc, id, hρ', Function.update_of_ne hc]
    have hρ₁' : ∀ j ∈ U, ρ' (b j) = b' j := fun j hj => by
      have hne : b j ≠ b j₀ := fun h => hj₀ (hb h ▸ hj)
      rw [hρ', Function.update_of_ne hne, hρ₁ j (Finset.mem_insert_of_mem hj)]
    have hρ₂' : ∀ c, (∀ j ∈ U, b j ≠ c) → ρ' c = c := fun c hc => by
      by_cases hcj : c = b j₀
      · subst hcj
        rw [hρ']
        exact Function.update_self _ _ _
      · rw [hρ', Function.update_of_ne hcj]
        refine hρ₂ c fun j hj => ?_
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact Ne.symm hcj
        · exact hc j hj
    have himg : (b '' ↑(insert j₀ U) : Set S) = {b j₀} ∪ b '' ↑U := by
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq]
    rw [Finset.prod_insert hj₀, himg, ← expect_expect,
      show single K 1 * (chiSeries s (b j₀) (b' j₀) 1 * P) =
        P * (single K 1 * chiSeries s (b j₀) (b' j₀) 1) by ring,
      expect_mul_of_supportedOn hP, chiSeries_one,
      ← pow_one (CfgWires.wireConfiguration s (b j₀) (b' j₀)),
      expect_single_mul_single_pow_wire (hbb' j₀ j₀) s K (hK j₀ (Finset.mem_insert_self j₀ U)) 1]
    by_cases h₁ : K.literalCount (b j₀) = 1
    · rw [ite_eq_left h₁, Nat.factorial_one, Nat.cast_one, one_smul, mul_comm,
        ih _ hK₁ ρ' hρ₁' hρ₂', Configuration.relabel_relabel, hcomp]
      have hiff : (∀ j ∈ U,
          (K.relabel (Function.update id (b j₀) (b' j₀))).literalCount (b j) = 1) ↔
            ∀ j ∈ insert j₀ U, K.literalCount (b j) = 1 := by
        rw [Finset.forall_mem_insert]
        exact ⟨fun h => ⟨h₁, fun j hj =>
            (Configuration.literalCount_relabel (hu j hj) K).symm.trans (h j hj)⟩,
          fun h j hj => (Configuration.literalCount_relabel (hu j hj) K).trans (h.2 j hj)⟩
      by_cases hU : ∀ j ∈ insert j₀ U, K.literalCount (b j) = 1
      · rw [ite_eq_left (hiff.2 hU), ite_eq_left hU]
      · rw [ite_eq_right (mt hiff.1 hU), ite_eq_right hU]
    · rw [ite_eq_right h₁, zero_smul, mul_zero, expect_zero,
        ite_eq_right fun h => h₁ (h j₀ (Finset.mem_insert_self j₀ U))]

/-! ## (F4) and (F5) -/

/-- **(F4)**: splitting `x` into the copies `b j`, keeping one literal on each copy by `χ_1` from
`b j` to `b' j`, and merging the copies `b' j` into `y` gives `n! χ_n` from `x` to `y`. The proof
needs no count: `χ_1` on the copies is the single configuration `∏ j W(b j → b' j)` of the wires;
the wires of the splitting, read backwards, relabel its ends `b j` to `x`, and the wires of the
merging relabel its ends `b' j` to `y`, each by `expect_single_mul_prod_exp_wire`; this leaves
`W(x → y)^n = w^n = n! χ_n`. -/
theorem expect_merge_chi_one_split {n : ℕ} {x y : S} {b b' : Fin n → S}
    (s : Sign) (hb : Function.Injective b) (hb' : Function.Injective b')
    (hbb' : ∀ j j', b j ≠ b' j') (hxb : ∀ j, x ≠ b j) (hxb' : ∀ j, x ≠ b' j)
    (hyb' : ∀ j, y ≠ b' j) :
    expect (Set.range b')
        (expect (Set.range b)
            (exp (∑ j, single (CfgWires.wireConfiguration s x (b j)) 1) *
              ∏ j, chiSeries s (b j) (b' j) 1) *
          exp (∑ j, single (CfgWires.wireConfiguration s (b' j) y) 1)) =
      (n.factorial : ℝ≥0∞) • chiSeries s x y n := by
  classical
  have hK : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ s',
      (s', b j) ∈ (∏ j, CfgWires.wireConfiguration s (b j) (b' j)).heads → s' = s.flip := by
    intro j _ s' hs'
    obtain ⟨j', -, h | h⟩ := CfgWires.mem_heads_prod_wireConfiguration hs'
    · exact (Prod.mk.inj h).1
    · exact absurd (Prod.mk.inj h).2 (hbb' j j')
  have h₁ := expect_single_mul_prod_exp_wire b (fun _ => x) (fun _ => s.flip) hb
    (fun j _ => hxb j) Finset.univ _ hK (Function.extend b (fun _ => x) id)
    (fun j _ => hb.extend_apply _ id j)
    (fun z hz => Function.extend_apply' _ id z fun ⟨j, hj⟩ => hz j (Finset.mem_univ j) hj)
  have hρ : ∀ j, Function.extend b (fun _ => x) id (b' j) = b' j := fun j =>
    Function.extend_apply' _ id _ fun ⟨j', hj'⟩ => hbb' j' j hj'
  rw [Finset.coe_univ, Set.image_univ, Configuration.relabel_prod] at h₁
  simp only [CfgWires.relabel_wireConfiguration, hb.extend_apply, hρ,
    CfgWires.wireConfiguration_flip] at h₁
  have hK' : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ s',
      (s', b' j) ∈ (∏ j, CfgWires.wireConfiguration s x (b' j)).heads → s' = s := by
    intro j _ s' hs'
    obtain ⟨j', -, h | h⟩ := CfgWires.mem_heads_prod_wireConfiguration hs'
    · exact absurd (Prod.mk.inj h).2.symm (hxb' j)
    · exact (Prod.mk.inj h).1
  have h₂ := expect_single_mul_prod_exp_wire b' (fun _ => y) (fun _ => s) hb'
    (fun j _ => hyb' j) Finset.univ _ hK' (Function.extend b' (fun _ => y) id)
    (fun j _ => hb'.extend_apply _ id j)
    (fun z hz => Function.extend_apply' _ id z fun ⟨j, hj⟩ => hz j (Finset.mem_univ j) hj)
  rw [Finset.coe_univ, Set.image_univ, Configuration.relabel_prod] at h₂
  simp only [CfgWires.relabel_wireConfiguration, hb'.extend_apply,
    Function.extend_apply' _ id _ fun ⟨j, hj⟩ => hxb' j hj.symm, id] at h₂
  have e₁ : expect (Set.range b)
      (exp (∑ j, single (CfgWires.wireConfiguration s x (b j)) 1) *
        ∏ j, chiSeries s (b j) (b' j) 1) =
      single (∏ j, CfgWires.wireConfiguration s x (b' j)) 1 := by
    simp only [chiSeries_one]
    rw [prod_single_one, mul_comm, exp_sum]
    exact h₁
  rw [e₁, exp_sum, h₂, chiSeries, smul_smul, ENNReal.mul_inv_cancel
    (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _), one_smul, Fin.prod_const]

/-- **(F5) for one configuration**: for a configuration with exactly one literal `c_l^s(t l)` on
each copy `c l`, listed in copy order, merging the copies into `y` and splitting `y` into the
copies `b'` and `b''` is the sum, over the sets `A` of copies, of merging the copies in `A` into
`b'` and the others into `b''`: by (F2) and (F1), both are the sum of the `2^n` relabellings of
the literals to `b'` and `b''`. The paper's (F5) composes this with `χ_1^{⊗n}`, which is not
done here. -/
theorem expect_split_merge {n p : ℕ} {c : Fin n → S} {y b' b'' : S} (s : Sign)
    (hc : Function.Injective c) (hcy : ∀ l, y ≠ c l) (hcb' : ∀ l, b' ≠ c l)
    (hcb'' : ∀ l, b'' ≠ c l) (hb'y : b' ≠ y) (hb''y : b'' ≠ y) (t : Fin n → Term S)
    (g : Fin p → Item S) (hg : ∀ q, ¬IsLiteralOn (Set.range c) (g q))
    (hgy : ∀ q, ¬IsLiteralOn {y} (g q)) :
    expect {y}
        (expect (Set.range c)
            (single (Configuration.ofFamily (Sum.elim (fun l => Item.literal ⟨s, c l, t l⟩) g)) 1 *
              exp (∑ l, single (CfgWires.wireConfiguration s (c l) y) 1)) *
          exp (single (CfgWires.wireConfiguration s y b') 1 +
            single (CfgWires.wireConfiguration s y b'') 1)) =
      ∑ A : Finset (Fin n),
        expect (Set.range c)
          (single (Configuration.ofFamily (Sum.elim (fun l => Item.literal ⟨s, c l, t l⟩) g)) 1 *
            exp (∑ l, single (CfgWires.wireConfiguration s (c l)
              (if l ∈ A then b' else b'')) 1)) := by
  classical
  have hsum : single (CfgWires.wireConfiguration s y b') 1 +
      single (CfgWires.wireConfiguration s y b'') 1 =
        ∑ j : Fin 2, single (CfgWires.wireConfiguration s y (![b', b''] j)) 1 := by
    simp [Fin.sum_univ_two]
  have hb : ∀ j : Fin 2, ![b', b''] j ≠ y := fun j => by
    fin_cases j <;> simp [hb'y, hb''y]
  have h2 : ∀ i : Fin 2, i ≠ 0 → i = 1 := by decide
  let e : (Fin n → Fin 2) ≃ Finset (Fin n) :=
    { toFun := fun κ => Finset.univ.filter fun l => κ l = 0
      invFun := fun A l => if l ∈ A then 0 else 1
      left_inv := fun κ => funext fun l => by
        by_cases h : κ l = 0
        · simp [h]
        · simp [h2 _ h]
      right_inv := fun A => Finset.ext fun l => by
        by_cases h : l ∈ A <;> simp [h] }
  rw [expect_ofFamily_mul_exp_sum_wire_copies (d := fun _ => y) s hc (fun l _ => hcy l) t g hg,
    hsum, expect_ofFamily_mul_exp_sum_wire hb s t g hgy]
  refine (Fintype.sum_equiv e _ _ fun κ => ?_).trans (Finset.sum_congr rfl fun A _ =>
    (expect_ofFamily_mul_exp_sum_wire_copies (d := fun l => if l ∈ A then b' else b'') s hc
      (fun l l' => by
        split_ifs
        exacts [hcb' l, hcb'' l]) t g hg).symm)
  have hsel : ∀ l, ![b', b''] (κ l) = if l ∈ e κ then b' else b'' := fun l => by
    by_cases h : κ l = 0
    · simp [e, h]
    · simp [e, h2 _ h]
  simp only [hsel]

end CfgSeries

end Contraction.AtOne
