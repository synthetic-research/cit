import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Injectivity
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Wires
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.ItemMaps

/-!
# Tests by lone literals at 1: deleting literals

Paper III (Logic) at main 67ceca11, the proof of Theorem 8.29 (LOG-468), item (3) at `=[ ]`,
`app-proofs-configurations.tex`: "A test `e^{[a^∓(y)]}` at a leaf with `k` literals of `K` meets
them through `k!` bijections, each binding only its own fresh variables, so the composite is a
constant times `∑_K f(K) K|_b`", and "A test `e^{[a^-(t')]}` meets `e^{[a^+(t)]}` [...] through
`n!` bijections at size `n`, so in `∑_n n!/(n!)^2 [ ] = e [ ]`". Executing a series at 1 beside
the exponential of the lone literal `[a^{-s}(y)]` deletes its literals `a^s(t)`, weights kept,
infinite ones included.

* **Lone literals** (`CfgLiterals.literalOf`, `CfgLiterals.literalConfiguration`,
  `CfgLiterals.literalOf_var`): the configuration `[a^t(u)]` of one literal with the argument `u`,
  and the lone literal `[a^t(y)]` for `u = y`.
* **Copies of a single literal** (`CfgLiterals.copies`, `CfgLiterals.ofFamily_copies`,
  `CfgLiterals.ofFamily_lones`): `n` copies of `[a^t(u)]`, for an argument `u` that is `y` or
  closed, with distinct variables, are its `n`-th power; so `n` lone literals with distinct
  variables are the `n`-th power of `[a^t(y)]`.
* **Deleting literals** (`Configuration.deleteOn`): the configuration of the items that are no
  literal on `A`, a filter of items (`Configuration.filterItems`). It keeps products, `[ ]`,
  finite products and powers (`Configuration.deleteOn_mul`, `Configuration.deleteOn_one`,
  `Configuration.deleteOnHom`, `Configuration.deleteOn_prod`, `Configuration.deleteOn_pow`),
  composes (`Configuration.deleteOn_deleteOn`), removes exactly the heads on `A`
  (`Configuration.mem_heads_deleteOn`), keeps the literals at a symbol outside `A`
  (`Configuration.literalCount_deleteOn_of_notMem`), and takes a literal on `A`, and a wire with
  both ends on `A`, to `[ ]` (`Configuration.deleteOn_literalOf_of_mem`,
  `Configuration.deleteOn_wireConfiguration_of_mem`).
* **One symbol** (`CfgSeries.expectCount_ofFamily_mul_pow_literal`,
  `CfgSeries.expect_ofFamily_mul_exp_literal`, `CfgSeries.expect_single_mul_exp_literal`,
  `CfgSeries.expect_mul_exp_literal`): by the count of `Cfg/Wires.lean` for lone literals
  (`CfgWires.expectCount_family_of_forall`), the complete matchings with `n` lone literals are the
  bijections from the `k` literals on `a`, each solvable and each with the contraction `K` without
  these literals, `k!` of them when `n = k` and none otherwise; the term with `k` lone literals is
  `k!/k!` times it (`CfgSeries.expect_single_mul_exp_of_expectCount`). **The power test**
  (`CfgSeries.expect_single_mul_single_pow_literal`): beside the power `[a^{-s}(y)]^n` alone, a
  configuration whose literals on `a` have the sign `s` gives `n!` times the configuration
  without them when it has `n` literals on `a`, and `0` otherwise.
* **Several symbols** (`CfgSeries.expect_single_mul_prod_exp_literal`,
  `CfgSeries.expect_mul_prod_exp_literal`): by (E1) and (E2), one symbol at a time, and for a
  series term by term: executing `A` beside the product of the exponentials of the lone literals
  is the image of the series along deleting (`CfgSeries.pushforward`).
* **The meet of dual exponentials** (`CfgSeries.expect_exp_literalOf_mul_exp_literal`,
  `CfgSeries.expect_exp_mul_exp_literal`): `E_a[e^{[a^t(u)]} · e^{[a^{-t}(y)]}] = e [ ]` for every
  argument `u`, where `e` is `expScalar 1`.
* **The configurations of products** (`CfgSeries.supportedOn_prod_exp_single`,
  `CfgSeries.supportedOn_prod_exp_literal`, `CfgSeries.le_prod_apply_prod`): those of a product
  of the exponentials of configurations `C a`, `a ∈ B`, are the products of powers of the `C a`,
  the lone literals at the symbols of `B` for instance, and a product of series has at least the
  product of the weights of the factors at the product of configurations.
* **The weights of products of exponentials** (`CfgSeries.exp_single_apply_pow`,
  `CfgSeries.prod_exp_single_apply_prod_pow`): when the products of powers of the `C i` are
  distinct, `∏_{i ∈ B} e^{C i}` has at `∏_{i ∈ B} C i ^ m i` the weight `∏_{i ∈ B} 1/(m i)!`,
  for every `m`, zero exponents included; one factorisation of the product has nonzero weight.

Core declarations used: `Item`, `Item.rename`, `Item.subst`, `Item.vars`, `Term.vars`, `Term.subst`,
`Term.mem_vars_subst`, `Sign`, `Sign.flip`. Package declarations used: `Configuration.filterItems`,
`Configuration.filterItems_mul`, `Configuration.filterItems_ofMultiset`,
`Configuration.filterItems_filterItems`, `Configuration.filterItems_congr`,
`Configuration.filterItems_of_forall`, `Configuration.filterItems_mk` (from
`Lists/ConfigurationAlgebra/ItemMaps.lean`); `Configuration.one_def` (from
`Lists/ConfigurationAlgebra/Configuration.lean`); `Configuration.literalCount`,
`Configuration.literalCount_mk`, `countAt` (from `Lists/AtOne/Series.lean`);
`IsLiteralOn`, `isLiteralOn_rename`, `isLiteralOn_union`, `isLiteralOn_iff_head`, `Item.head`,
`Item.subst_eq_self`, `Term.subst_eq_self`, `Configuration.mk`, `Configuration.ind`,
`Configuration.ofMultiset_coe`, `Configuration.ofFamily`, `Configuration.ofFamily_comp_equiv`,
`Configuration.ofFamily_sum_elim`, `Configuration.FVarOf`, `Configuration.mk_map_rename`,
`Configuration.heads`, `Configuration.heads_mul`, `Configuration.heads_one`, `Configuration.Free`,
`Configuration.free_iff_heads`, `Configuration.free_mul`, `Configuration.free_one` (from
`Lists/ConfigurationAlgebra/` and `Lists/AtOne/Series.lean`); `Configuration.ofFamily_sum_elim_eq`,
`exists_bound`, `CfgWires.family`, `CfgWires.expectCount_family_of_forall`,
`CfgWires.unifier_apply_of_not_mem`, `CfgWires.card_equiv_eq`, `CfgSeries.exists_literals_first`,
`CfgSeries.expect_single_mul_exp_of_expectCount`, `CfgWires.wireConfiguration`,
`Configuration.literalCount_ofFamily_sum_elim` (from `Lists/AtOne/Cfg/Wires.lean`);
`CfgSeries.pushforward`, `CfgSeries.pushforward_exp`, `CfgSeries.pushforward_single`,
`CfgSeries.pushforward_smul`, `CfgSeries.pushforward_tsum`, `CfgSeries.tsum_single`,
`CfgSeries.tsum_mul`, `CfgSeries.smul_mul'`, `CfgSeries.mul_apply`, `CfgSeries.single`,
`CfgSeries.single_eq_smul`, `CfgSeries.single_one_one`, `CfgSeries.single_apply_self`,
`CfgSeries.single_apply_of_ne`, `CfgSeries.smul_apply`, `CfgSeries.tsum_apply`,
`CfgSeries.one_apply_one`, `CfgSeries.exp_single`, `CfgSeries.SupportedOn`,
`CfgSeries.SupportedOn.prod`, `CfgSeries.SupportedOn.exp`, `CfgSeries.supportedOn_single`,
`CfgSeries.single_mul_single` (from `Lists/AtOne/Cfg/Product.lean`); `CfgSeries.expect_expect`,
`CfgSeries.expect_empty`, `CfgSeries.expect_tsum`, `CfgSeries.expect_smul`,
`CfgSeries.expect_mul_of_supportedOn`, `CfgSeries.expect_single`, `CfgSeries.ofCount_single`
(from `Lists/AtOne/Cfg/Expectation.lean`); `CfgSeries.expScalar`, `CfgSeries.exp_single_one`,
`CfgSeries.supportedOn_exp_single` (from `Lists/AtOne/Cfg/Injectivity.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u

/-! ## Lone literals -/

namespace CfgLiterals

variable {S : Type u}

/-- **The configuration of a single literal** `[a^t(u)]`. -/
def literalOf (t : Sign) (a : S) (u : Term S) : Configuration S :=
  Configuration.mk [.literal ⟨t, a, u⟩]

/-- **The configuration of a lone literal** `[a^t(y)]`. -/
def literalConfiguration (t : Sign) (a : S) : Configuration S :=
  Configuration.mk [.literal ⟨t, a, .var 0⟩]

/-- The lone literal is the single literal with the argument `y`. -/
theorem literalOf_var (t : Sign) (a : S) : literalOf t a (.var 0) = literalConfiguration t a :=
  rfl

/-- The one head of `[a^t(u)]` is `(t, a)`. -/
theorem mem_heads_literalOf {t : Sign} {a : S} {u : Term S} {p : Sign × S} :
    p ∈ (literalOf t a u).heads ↔ p = (t, a) := by
  simp [literalOf, listHeads, Item.head, eq_comm]

/-- The one head of `[a^t(y)]` is `(t, a)`. -/
theorem mem_heads_literalConfiguration {t : Sign} {a : S} {p : Sign × S} :
    p ∈ (literalConfiguration t a).heads ↔ p = (t, a) :=
  mem_heads_literalOf

/-- A lone literal with any variable is `[a^t(y)]`. -/
theorem mk_literal_var (t : Sign) (a : S) (V : ℕ) :
    Configuration.mk [.literal ⟨t, a, .var V⟩] = literalConfiguration t a := by
  have h : Item.rename (Equiv.swap 0 V) (.literal ⟨t, a, .var 0⟩ : Item S) =
      .literal ⟨t, a, .var V⟩ := by
    show Item.literal ⟨t, a, .var (Equiv.swap 0 V 0)⟩ = _
    rw [Equiv.swap_apply_left]
  rw [literalConfiguration, ← Configuration.mk_map_rename (Equiv.swap 0 V)
    [.literal ⟨t, a, .var 0⟩], List.map_cons, List.map_nil, h]

/-! ## Copies of a single literal -/

/-- The variables of a term with every variable turned into `m` are `m`. -/
theorem eq_of_mem_vars_subst_const {u : Term S} {m x : ℕ}
    (hx : x ∈ (u.subst fun _ => .var m).vars) : x = m := by
  obtain ⟨_, _, h⟩ := TranscendentalSyntax.Term.mem_vars_subst.1 hx
  simpa [Term.vars] using h

/-- `n` copies of the literal `a^t(u)`, the variables of the copy `j` turned into `V + j`. -/
def copies (t : Sign) (a : S) (u : Term S) (V n : ℕ) : Fin n → Item S :=
  fun j => .literal ⟨t, a, u.subst fun _ => .var (V + j)⟩

/-- A copy of a single literal whose argument is `y` or closed is the literal. -/
theorem mk_copy {u : Term S} (hu : u = .var 0 ∨ u.vars = []) (t : Sign) (a : S) (V : ℕ) :
    Configuration.mk [.literal ⟨t, a, u.subst fun _ => .var V⟩] = literalOf t a u := by
  rcases hu with rfl | hu
  · exact mk_literal_var t a V
  · rw [Contraction.Term.subst_eq_self fun x hx => by simp [hu] at hx]
    rfl

/-- **Powers of a single literal**: `n` copies of a single literal whose argument is `y` or
closed are its `n`-th power. -/
theorem ofFamily_copies {u : Term S} (hu : u = .var 0 ∨ u.vars = []) (t : Sign) (a : S)
    (V : ℕ) : ∀ n, Configuration.ofFamily (copies t a u V n) = literalOf t a u ^ n
  | 0 => by
    rw [pow_zero, Configuration.ofFamily, Finset.univ_eq_empty, Finset.empty_val,
      Multiset.map_zero, ← Multiset.coe_nil, Configuration.ofMultiset_coe]
    rfl
  | n + 1 => by
    have hap : ∀ x, Configuration.FVarOf x (copies t a u V n) →
        ¬Configuration.FVarOf x (copies t a u (V + n) 1) := by
      rintro x ⟨j, hj⟩ ⟨j', hj'⟩
      have h₁ := eq_of_mem_vars_subst_const (u := u) (m := V + j) hj
      have h₂ := eq_of_mem_vars_subst_const (u := u) (m := V + n + j') hj'
      have hlt : (j : ℕ) < n := j.isLt
      omega
    have he : copies t a u V (n + 1) = Sum.elim (copies t a u V n) (copies t a u (V + n) 1) ∘
        finSumFinEquiv.symm := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [copies]
      | cast j => simp [copies]
    rw [he, Configuration.ofFamily_comp_equiv, Configuration.ofFamily_sum_elim hap,
      ofFamily_copies hu t a V n, pow_succ]
    congr 1
    rw [Configuration.ofFamily, Fin.univ_val_map, List.ofFn_succ, List.ofFn_zero,
      Configuration.ofMultiset_coe, ← mk_copy hu t a (V + n)]
    rfl

/-- `n` lone literals `a^t(y)` with the variables `V, …, V + n - 1`. -/
def lones (t : Sign) (a : S) (V n : ℕ) : Fin n → Item S :=
  fun j => .literal ⟨t, a, .var (V + j)⟩

/-- **Powers of a lone literal**: `n` lone literals with distinct variables are the `n`-th power
of `[a^t(y)]`, as copies of `[a^t(y)]`. -/
theorem ofFamily_lones (t : Sign) (a : S) (V : ℕ) :
    ∀ n, Configuration.ofFamily (lones t a V n) = literalConfiguration t a ^ n := fun n => by
  rw [show lones t a V n = copies t a (.var 0) V n from rfl, ofFamily_copies (Or.inl rfl),
    literalOf_var]

end CfgLiterals

end Contraction.AtOne

/-! ## Deleting literals -/

namespace Contraction.Configuration

open TranscendentalSyntax

universe u

variable {S : Type u}

open Classical in
/-- **A configuration without its literals on `A`**: the configuration of its other items, its
terms and its literals on other symbols. -/
noncomputable def deleteOn (A : Set S) (E : Configuration S) : Configuration S :=
  E.filterItems (fun x => ¬IsLiteralOn A x) fun f x => by rw [isLiteralOn_rename]

/-- Deleting keeps products. -/
theorem deleteOn_mul (A : Set S) (C D : Configuration S) :
    (C * D).deleteOn A = C.deleteOn A * D.deleteOn A := by
  classical
  exact filterItems_mul _ C D

/-- Deleting keeps `[ ]`. -/
theorem deleteOn_one (A : Set S) : (1 : Configuration S).deleteOn A = 1 :=
  rfl

/-- Deleting nothing changes nothing. -/
theorem deleteOn_empty (E : Configuration S) : E.deleteOn ∅ = E := by
  classical
  exact filterItems_of_forall _ (fun x => by cases x <;> simp [IsLiteralOn]) E

/-- **Deleting twice** deletes the literals on both sets. -/
theorem deleteOn_deleteOn (A B : Set S) (E : Configuration S) :
    (E.deleteOn A).deleteOn B = E.deleteOn (A ∪ B) := by
  classical
  unfold deleteOn
  rw [filterItems_filterItems]
  exact filterItems_congr _ _ (fun x => by rw [isLiteralOn_union, not_or]) E

/-- **Deleting as a map of monoids**: deleting the literals on `A` keeps products and `[ ]`. -/
noncomputable def deleteOnHom (A : Set S) : Configuration S →* Configuration S where
  toFun := deleteOn A
  map_one' := deleteOn_one A
  map_mul' := deleteOn_mul A

/-- Deleting keeps finite products. -/
theorem deleteOn_prod {ι : Type*} (A : Set S) (B : Finset ι) (K : ι → Configuration S) :
    (∏ i ∈ B, K i).deleteOn A = ∏ i ∈ B, (K i).deleteOn A :=
  map_prod (deleteOnHom A) K B

/-- Deleting keeps powers. -/
theorem deleteOn_pow (A : Set S) (K : Configuration S) (n : ℕ) :
    (K ^ n).deleteOn A = K.deleteOn A ^ n :=
  map_pow (deleteOnHom A) K n

/-- **The heads of a configuration without its literals on `A`** are its heads outside `A`. -/
theorem mem_heads_deleteOn {A : Set S} {E : Configuration S} {q : Sign × S} :
    q ∈ (E.deleteOn A).heads ↔ q ∈ E.heads ∧ q.2 ∉ A := by
  classical
  induction E using Configuration.ind with
  | h L =>
    rw [deleteOn, filterItems_mk, heads_mk, heads_mk]
    simp only [listHeads, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨x, ⟨hx, hxA⟩, hq⟩
      exact ⟨⟨x, hx, hq⟩, fun hA => hxA (isLiteralOn_iff_head.2 ⟨q.1, q.2, hq, hA⟩)⟩
    · rintro ⟨⟨x, hx, hq⟩, hA⟩
      refine ⟨x, ⟨hx, fun hl => hA ?_⟩, hq⟩
      obtain ⟨s', f, hf, hfA⟩ := isLiteralOn_iff_head.1 hl
      obtain rfl : q = (s', f) := Option.some.inj (hq.symm.trans hf)
      exact hfA

/-- Deleting the literals of a list on `A` from it leaves its other items. -/
theorem deleteOn_ofFamily_sum_elim {A : Set S} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ι → Item S} {e' : κ → Item S} (he : ∀ i, IsLiteralOn A (e i))
    (he' : ∀ k, ¬IsLiteralOn A (e' k)) :
    (ofFamily (Sum.elim e e')).deleteOn A = ofFamily e' := by
  classical
  have h₁ : (Finset.univ.val.map e).filter (fun x => ¬IsLiteralOn A x) = 0 :=
    Multiset.filter_eq_nil.2 fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      exact not_not.2 (he i)
  have h₂ : (Finset.univ.val.map e').filter (fun x => ¬IsLiteralOn A x) =
      Finset.univ.val.map e' :=
    Multiset.filter_eq_self.2 fun x hx => by
      obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hx
      exact he' k
  rw [ofFamily_sum_elim_eq, deleteOn, filterItems_ofMultiset, Multiset.filter_add, h₁, h₂,
    zero_add]
  rfl

/-- Deleting the literals on `A` from a single literal on `A` leaves `[ ]`. -/
theorem deleteOn_literalOf_of_mem {A : Set S} {t : Sign} {a : S} (u : Term S) (ha : a ∈ A) :
    (AtOne.CfgLiterals.literalOf t a u).deleteOn A = 1 := by
  classical
  rw [AtOne.CfgLiterals.literalOf, deleteOn, filterItems_mk, one_def]
  congr 1
  simp [IsLiteralOn, ha]

/-- Deleting the literals on `A` from a lone literal on `A` leaves `[ ]`. -/
theorem deleteOn_literalConfiguration_of_mem {A : Set S} {t : Sign} {a : S} (ha : a ∈ A) :
    (AtOne.CfgLiterals.literalConfiguration t a).deleteOn A = 1 :=
  deleteOn_literalOf_of_mem (.var 0) ha

/-- Deleting the literals on `A` from a wire with both ends on `A` leaves `[ ]`. -/
theorem deleteOn_wireConfiguration_of_mem {A : Set S} {t : Sign} {a b : S} (ha : a ∈ A)
    (hb : b ∈ A) : (AtOne.CfgWires.wireConfiguration t a b).deleteOn A = 1 := by
  classical
  rw [AtOne.CfgWires.wireConfiguration, deleteOn, filterItems_mk, one_def]
  congr 1
  simp [IsLiteralOn, ha, hb]

/-- Deleting the literals on `A` keeps those at a symbol outside `A`. -/
theorem literalCount_deleteOn_of_notMem [DecidableEq S] {A : Set S} {a : S} (ha : a ∉ A)
    (E : Configuration S) : (E.deleteOn A).literalCount a = E.literalCount a := by
  classical
  induction E using Configuration.ind with
  | h L =>
    rw [deleteOn, filterItems_mk, literalCount_mk, literalCount_mk, countAt, countAt,
      List.countP_filter]
    congr 1
    funext x
    cases x with
    | term t => simp
    | literal y => by_cases hy : y.symbol = a <;> simp [IsLiteralOn, hy, ha]

end Contraction.Configuration

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u

namespace CfgSeries

variable {S : Type u}

/-! ## One symbol -/

/-- **One symbol, at one power**: a configuration whose literals on `a` are `a^s(t i)`, `k` of
them, beside the `n`-th power of the lone literal `[a^{-s}(y)]`, has on `a` the count `k!` times
the configuration of its other items when `n = k`, and none otherwise: one contraction for each
bijection of the literals (`CfgWires.expectCount_family_of_forall`). -/
theorem expectCount_ofFamily_mul_pow_literal {a : S} (s : Sign) {k p : ℕ} (t : Fin k → Term S)
    (g : Fin p → Item S) (hg : ∀ q, ¬IsLiteralOn {a} (g q)) (n : ℕ) :
    expectCount {a}
        (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g) *
          CfgLiterals.literalConfiguration s.flip a ^ n) =
      (if k = n then k.factorial else 0) • Finsupp.single (Configuration.ofFamily g) 1 := by
  classical
  obtain ⟨V₁, hV₁⟩ := exists_bound fun i => (t i).vars
  obtain ⟨V₂, hV₂⟩ := exists_bound fun q => (g q).vars
  have hv : Function.Injective fun j : Fin n => V₁ + V₂ + (j : ℕ) := fun j j' hj =>
    Fin.ext (by simpa using hj)
  have hap : ∀ x, Configuration.FVarOf x (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g) →
      ¬Configuration.FVarOf x (CfgLiterals.lones s.flip a (V₁ + V₂) n) := by
    rintro x ⟨y, hy⟩ ⟨j, hj⟩
    have hx : x < V₁ + V₂ := by
      rcases y with i | q
      · have := hV₁ i x hy
        omega
      · have := hV₂ q x hy
        omega
    simp [CfgLiterals.lones, TranscendentalSyntax.Item.vars, Term.vars] at hj
    omega
  have hgv : ∀ q, ∀ x ∈ (g q).vars, x ∉ Set.range fun j : Fin n => V₁ + V₂ + (j : ℕ) :=
    fun q x hx ⟨j, hj⟩ => by
      have := hV₂ q x hx
      simp only at hj
      omega
  rw [← CfgLiterals.ofFamily_lones s.flip a (V₁ + V₂) n, ← Configuration.ofFamily_sum_elim hap,
    show Sum.elim (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g)
        (CfgLiterals.lones s.flip a (V₁ + V₂) n) =
        CfgWires.family s a t g fun j : Fin n => V₁ + V₂ + (j : ℕ) from rfl,
    CfgWires.expectCount_family_of_forall hg hv (fun i x hx ⟨j, hj⟩ => by
      have := hV₁ i x hx
      simp only at hj
      omega) fun β => congrArg Configuration.ofFamily (funext fun q =>
        Contraction.Item.subst_eq_self fun x hx =>
          CfgWires.unifier_apply_of_not_mem β (hgv q x hx)),
    CfgWires.card_equiv_eq, Fintype.card_fin, Fintype.card_fin]

/-- **One symbol**: executing `a` on a configuration whose literals on `a` are `a^s(t i)`, beside
the exponential of the lone literal `[a^{-s}(y)]`, deletes them, weights kept: the term with `k`
lone literals is `k!/k!` times the configuration of the other items. -/
theorem expect_ofFamily_mul_exp_literal {a : S} (s : Sign) {k p : ℕ} (t : Fin k → Term S)
    (g : Fin p → Item S) (hg : ∀ q, ¬IsLiteralOn {a} (g q)) :
    expect {a}
        (single (Configuration.ofFamily (Sum.elim (fun i => Item.literal ⟨s, a, t i⟩) g)) 1 *
          exp (single (CfgLiterals.literalConfiguration s.flip a) 1)) =
      single (Configuration.ofFamily g) 1 :=
  expect_single_mul_exp_of_expectCount (expectCount_ofFamily_mul_pow_literal s t g hg)

/-- **One symbol, for a configuration**: executing `a` on a configuration beside the exponential
of `[a^{-s}(y)]` deletes its literals on `a`, when they have the sign `s`. -/
theorem expect_single_mul_exp_literal {a : S} (s : Sign) (K : Configuration S)
    (hK : ∀ s', (s', a) ∈ K.heads → s' = s) :
    expect {a} (single K 1 * exp (single (CfgLiterals.literalConfiguration s.flip a) 1)) =
      single (K.deleteOn {a}) 1 := by
  obtain ⟨k, p, t, g, hKe, hg⟩ := exists_literals_first K hK
  rw [← hKe, expect_ofFamily_mul_exp_literal s t g hg, Configuration.deleteOn_ofFamily_sum_elim
    (e := fun i => Item.literal ⟨s, a, t i⟩) (fun _ => Set.mem_singleton a) hg]

/-- **One symbol, for a series**: executing `a` on a series beside the exponential of
`[a^{-s}(y)]` is the image of the series along deleting the literals on `a`, when the literals
on `a` of its configurations of nonzero weight have the sign `s`; term by term. -/
theorem expect_mul_exp_literal {a : S} (s : Sign) (σ : CfgSeries S)
    (hσ : ∀ K, σ K ≠ 0 → ∀ s', (s', a) ∈ K.heads → s' = s) :
    expect {a} (σ * exp (single (CfgLiterals.literalConfiguration s.flip a) 1)) =
      pushforward (Configuration.deleteOn {a}) σ := by
  conv_lhs => rw [← tsum_single σ]
  conv_rhs => rw [← tsum_single σ]
  rw [tsum_mul, expect_tsum, pushforward_tsum]
  refine tsum_congr fun K => ?_
  rw [smul_mul', expect_smul, pushforward_smul, pushforward_single]
  by_cases hK : σ K = 0
  · rw [hK, zero_smul, zero_smul]
  · rw [expect_single_mul_exp_literal s K (hσ K hK)]

/-- **The power test**: executing `a` on a configuration whose literals on `a` have the sign `s`,
beside the power `[a^{-s}(y)]^n`, gives `n!` times the configuration without its literals on
`a` when it has `n` of them, one contraction for each bijection, and `0` otherwise. -/
theorem expect_single_mul_single_pow_literal [DecidableEq S] {a : S} (s : Sign)
    (K : Configuration S) (hK : ∀ s', (s', a) ∈ K.heads → s' = s) (n : ℕ) :
    expect {a} (single K 1 * single (CfgLiterals.literalConfiguration s.flip a ^ n) 1) =
      (if K.literalCount a = n then (n.factorial : ℝ≥0∞) else 0) •
        single (K.deleteOn {a}) 1 := by
  obtain ⟨k, p, t, g, hKe, hg⟩ := exists_literals_first K hK
  rw [← hKe, single_mul_single, mul_one, expect_single, one_smul,
    expectCount_ofFamily_mul_pow_literal s t g hg n, map_nsmul, ofCount_single, Nat.cast_one,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    Configuration.deleteOn_ofFamily_sum_elim (e := fun i => Item.literal ⟨s, a, t i⟩)
      (fun _ => Set.mem_singleton a) hg,
    Configuration.literalCount_ofFamily_sum_elim s t g hg]
  by_cases h : k = n
  · subst h
    simp
  · simp [h]

/-! ## Several symbols -/

/-- The literals of the exponential of a single literal are those of the literal. -/
theorem supportedOn_exp_literalOf (t : Sign) (a : S) (u : Term S) :
    (exp (single (CfgLiterals.literalOf t a u) 1)).SupportedOn
      fun K => K.heads ⊆ {(t, a)} :=
  SupportedOn.exp (fun K K' hK hK' => by
      rw [Configuration.heads_mul]
      exact Set.union_subset hK hK')
    (by rw [Configuration.heads_one]; exact Set.empty_subset _)
    (supportedOn_single (fun _ hp => CfgLiterals.mem_heads_literalOf.1 hp) 1)

/-- The literals of the exponential of a lone literal are those of the lone literal. -/
theorem supportedOn_exp_literal (t : Sign) (a : S) :
    (exp (single (CfgLiterals.literalConfiguration t a) 1)).SupportedOn
      fun K => K.heads ⊆ {(t, a)} :=
  supportedOn_exp_literalOf t a (.var 0)

/-- **Several symbols**: executing the symbols of `A` beside the product of the exponentials of
the lone literals `[a^{-sg a}(y)]` deletes the literals of a configuration on `A`, when those on
each `a` have the sign `sg a`; by (E1) and (E2), one symbol at a time. -/
theorem expect_single_mul_prod_exp_literal (sg : S → Sign) (A : Finset S) :
    ∀ K : Configuration S, (∀ a ∈ A, ∀ s', (s', a) ∈ K.heads → s' = sg a) →
      expect ↑A (single K 1 *
          ∏ a ∈ A, exp (single (CfgLiterals.literalConfiguration (sg a).flip a) 1)) =
        single (K.deleteOn ↑A) 1 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro K _
    rw [Finset.coe_empty, Finset.prod_empty, mul_one, expect_empty, Configuration.deleteOn_empty]
  | insert a₀ A ha₀ ih =>
    intro K hK
    set P := ∏ a ∈ A, exp (single (CfgLiterals.literalConfiguration (sg a).flip a) 1)
    have hfree : ∀ K K' : Configuration S, K.Free {a₀} → K'.Free {a₀} →
        (K * K').Free {a₀} := fun K K' hK hK' => Configuration.free_mul.2 ⟨hK, hK'⟩
    have hP : P.SupportedOn (Configuration.Free {a₀}) := by
      refine SupportedOn.prod hfree (Configuration.free_one _) A fun a ha => ?_
      refine (supportedOn_exp_literal _ a).mono fun E hE => ?_
      rw [Configuration.free_iff_heads]
      intro p hp hpa
      rw [Set.mem_singleton_iff] at hpa
      rw [Set.mem_singleton_iff.1 (hE hp)] at hpa
      exact ha₀ (hpa ▸ ha)
    have hK₁ : ∀ a ∈ A, ∀ s', (s', a) ∈ (K.deleteOn {a₀}).heads → s' = sg a :=
      fun a ha s' hs' =>
        hK a (Finset.mem_insert_of_mem ha) s' (Configuration.mem_heads_deleteOn.1 hs').1
    rw [Finset.prod_insert ha₀, Finset.coe_insert, Set.insert_eq, ← expect_expect,
      show single K 1 * (exp (single (CfgLiterals.literalConfiguration (sg a₀).flip a₀) 1) * P) =
        P * (single K 1 * exp (single (CfgLiterals.literalConfiguration (sg a₀).flip a₀) 1)) by
        ring,
      expect_mul_of_supportedOn hP,
      expect_single_mul_exp_literal (sg a₀) K (hK a₀ (Finset.mem_insert_self a₀ A)),
      mul_comm, ih _ hK₁, Configuration.deleteOn_deleteOn]

/-- **Executing beside lone literals deletes**: executing the symbols of `A` beside the product
of the exponentials of the lone literals `[a^{-sg a}(y)]` gives the image of the series along
deleting the literals on `A`, when the literals of its configurations of nonzero weight on each
`a ∈ A` have the sign `sg a`; term by term. -/
theorem expect_mul_prod_exp_literal (sg : S → Sign) (A : Finset S) (σ : CfgSeries S)
    (hσ : ∀ K, σ K ≠ 0 → ∀ a ∈ A, ∀ s', (s', a) ∈ K.heads → s' = sg a) :
    expect ↑A (σ * ∏ a ∈ A, exp (single (CfgLiterals.literalConfiguration (sg a).flip a) 1)) =
      pushforward (Configuration.deleteOn ↑A) σ := by
  conv_lhs => rw [← tsum_single σ]
  conv_rhs => rw [← tsum_single σ]
  rw [tsum_mul, expect_tsum, pushforward_tsum]
  refine tsum_congr fun K => ?_
  rw [smul_mul', expect_smul, pushforward_smul, pushforward_single]
  by_cases hK : σ K = 0
  · rw [hK, zero_smul, zero_smul]
  · rw [expect_single_mul_prod_exp_literal sg A K (hσ K hK)]

/-! ## The meet of dual exponentials -/

/-- **The meet of the exponential of a single literal and of the dual lone literal**:
`E_a[e^{[a^t(u)]} · e^{[a^{-t}(y)]}] = e [ ]`, where `e` is `expScalar 1`, for every argument
`u`: at the size `n`, the `n!` bijections of the literals, each with the contraction `[ ]`, of the
weight `1/(n!)^2`. -/
theorem expect_exp_literalOf_mul_exp_literal (t : Sign) (a : S) (u : Term S) :
    expect {a} (exp (single (CfgLiterals.literalOf t a u) 1) *
        exp (single (CfgLiterals.literalConfiguration t.flip a) 1)) = expScalar 1 • 1 := by
  rw [expect_mul_exp_literal t _ fun K hK s' hs' =>
      (Prod.mk.inj (Set.mem_singleton_iff.1 (supportedOn_exp_literalOf t a u K hK hs'))).1,
    pushforward_exp (Configuration.deleteOn_mul _) (Configuration.deleteOn_one _),
    pushforward_single,
    Configuration.deleteOn_literalOf_of_mem u (Set.mem_singleton a), exp_single_one,
    single_eq_smul, single_one_one]

/-- **The meet of the exponentials of two dual lone literals**:
`E_a[e^{[a^t(y)]} · e^{[a^{-t}(y)]}] = e [ ]`. -/
theorem expect_exp_mul_exp_literal (t : Sign) (a : S) :
    expect {a} (exp (single (CfgLiterals.literalConfiguration t a) 1) *
        exp (single (CfgLiterals.literalConfiguration t.flip a) 1)) = expScalar 1 • 1 :=
  expect_exp_literalOf_mul_exp_literal t a (.var 0)

/-! ## The configurations of products -/

/-- The configurations of a product of exponentials of configurations `C a`, `a ∈ B`, are the
products of their powers. -/
theorem supportedOn_prod_exp_single {T : Type*} (C : T → Configuration S) (B : Finset T) :
    (∏ a ∈ B, exp (single (C a) 1)).SupportedOn
      fun E => ∃ n : T → ℕ, E = ∏ a ∈ B, C a ^ n a := by
  classical
  have hP : ∀ E E' : Configuration S,
      (∃ n : T → ℕ, E = ∏ a ∈ B, C a ^ n a) → (∃ n : T → ℕ, E' = ∏ a ∈ B, C a ^ n a) →
      ∃ n : T → ℕ, E * E' = ∏ a ∈ B, C a ^ n a := by
    rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
    exact ⟨n + m, by rw [← Finset.prod_mul_distrib]; simp only [Pi.add_apply, pow_add]⟩
  have h1 : ∃ n : T → ℕ, (1 : Configuration S) = ∏ a ∈ B, C a ^ n a :=
    ⟨0, by simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one]⟩
  refine SupportedOn.prod hP h1 B fun a ha => SupportedOn.exp hP h1 (supportedOn_single
    ⟨Pi.single a 1, ?_⟩ 1)
  rw [Finset.prod_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero])
    fun h => absurd ha h, Pi.single_eq_same, pow_one]

/-- The configurations of a product of exponentials of lone literals at the symbols of `B` are
the products of powers of the lone literals. -/
theorem supportedOn_prod_exp_literal (sg : S → Sign) (B : Finset S) :
    (∏ a ∈ B, exp (single (CfgLiterals.literalConfiguration (sg a) a) 1)).SupportedOn
      fun E => ∃ n : S → ℕ, E = ∏ a ∈ B, CfgLiterals.literalConfiguration (sg a) a ^ n a :=
  supportedOn_prod_exp_single _ B

/-- The weight of a product of two series at a product of configurations is at least the product
of their weights. -/
theorem le_mul_apply (σ τ : CfgSeries S) (K K' : Configuration S) :
    σ K * τ K' ≤ (σ * τ) (K * K') := by
  rw [mul_apply]
  exact le_tsum (fun p : {p : Configuration S × Configuration S //
    p.1 * p.2 = K * K'} => σ p.1.1 * τ p.1.2) ⟨(K, K'), rfl⟩

/-- **The weight of a finite product** at a product of configurations is at least the product
of the weights of the factors. -/
theorem le_prod_apply_prod {ι : Type*} (B : Finset ι) (f : ι → CfgSeries S)
    (K : ι → Configuration S) : ∏ i ∈ B, f i (K i) ≤ (∏ i ∈ B, f i) (∏ i ∈ B, K i) := by
  classical
  induction B using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.prod_empty, ← single_one_one,
      single_apply_self]
  | insert i B hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mul_le_mul' le_rfl ih).trans (le_mul_apply _ _ _ _)

/-! ## The weights of products of exponentials -/

/-- **The weight of a power in an exponential**: `e^C` has at `C^n` the weight `1/n!`, when the
powers of `C` are distinct. -/
theorem exp_single_apply_pow {C : Configuration S} (hC : ∀ n n' : ℕ, C ^ n = C ^ n' → n = n')
    (n : ℕ) : exp (single C 1) (C ^ n) = (n.factorial : ℝ≥0∞)⁻¹ := by
  rw [exp_single, tsum_apply, tsum_eq_single n fun n' hn' => by
      rw [smul_apply, single_apply_of_ne (fun h => hn' (hC n n' h).symm) 1, mul_zero],
    smul_apply, single_apply_self, mul_one]

/-- **The weights of a product of exponentials**: when the products of powers of the
configurations `C i`, `i ∈ B`, are distinct, `∏_{i ∈ B} e^{C i}` has at `∏_{i ∈ B} C i ^ m i` the
weight `∏_{i ∈ B} 1/(m i)!`, for every `m`, zero exponents included. With
`CfgSeries.supportedOn_prod_exp_single`, its configurations of nonzero weight are exactly these
products. -/
theorem prod_exp_single_apply_prod_pow {ι : Type*} (B : Finset ι)
    (C : ι → Configuration S)
    (hC : ∀ m m' : ι → ℕ, ∏ i ∈ B, C i ^ m i = ∏ i ∈ B, C i ^ m' i → ∀ i ∈ B, m i = m' i)
    (m : ι → ℕ) :
    (∏ i ∈ B, exp (single (C i) 1)) (∏ i ∈ B, C i ^ m i) =
      ∏ i ∈ B, ((m i).factorial : ℝ≥0∞)⁻¹ := by
  classical
  have hsub : ∀ B' ⊆ B, ∀ n n' : ι → ℕ, ∏ i ∈ B', C i ^ n i = ∏ i ∈ B', C i ^ n' i →
      ∀ i ∈ B', n i = n' i := by
    intro B' hB' n n' h i hi
    have hext : ∀ n : ι → ℕ,
        ∏ j ∈ B, C j ^ (if j ∈ B' then n j else 0) = ∏ j ∈ B', C j ^ n j := fun n => by
      rw [← Finset.prod_subset hB' fun j _ hj => by rw [ite_eq_right hj, pow_zero]]
      exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_left hj]
    have h' := hC (fun j => if j ∈ B' then n j else 0) (fun j => if j ∈ B' then n' j else 0)
      (by rw [hext, hext, h]) i (hB' hi)
    simpa only [ite_eq_left hi] using h'
  suffices H : ∀ B' ⊆ B, (∏ i ∈ B', exp (single (C i) 1)) (∏ i ∈ B', C i ^ m i) =
      ∏ i ∈ B', ((m i).factorial : ℝ≥0∞)⁻¹ from H B subset_rfl
  intro B' hB'
  induction B' using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.prod_empty, one_apply_one]
  | insert i₀ B' hi₀ ih =>
    have hi₀B : {i₀} ⊆ B := Finset.singleton_subset_iff.2 (hB' (Finset.mem_insert_self i₀ B'))
    have hpow : ∀ n n' : ℕ, C i₀ ^ n = C i₀ ^ n' → n = n' := fun n n' h =>
      hsub {i₀} hi₀B (fun _ => n) (fun _ => n') (by
        rw [Finset.prod_singleton, Finset.prod_singleton]
        exact h) i₀ (Finset.mem_singleton_self i₀)
    rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀, Finset.prod_insert hi₀, mul_apply,
      tsum_eq_single ⟨(C i₀ ^ m i₀, ∏ i ∈ B', C i ^ m i), rfl⟩,
      ih ((Finset.subset_insert i₀ B').trans hB'), exp_single_apply_pow hpow]
    rintro ⟨⟨E₁, E₂⟩, hE⟩ hne
    by_contra h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h0
    obtain ⟨n, rfl⟩ := supportedOn_exp_single (C i₀) 1 E₁ h₁
    obtain ⟨m', rfl⟩ := supportedOn_prod_exp_single C B' E₂ h₂
    have hne' : ∀ j ∈ B', j ≠ i₀ := fun j hj h => hi₀ (h ▸ hj)
    have key := hsub (insert i₀ B') hB' (Function.update m' i₀ n) m (by
      rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀, Function.update_self,
        Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (hne' j hj)]]
      exact hE)
    have h₁' : n = m i₀ := by
      simpa only [Function.update_self] using key i₀ (Finset.mem_insert_self i₀ B')
    have h₂' : ∏ i ∈ B', C i ^ m' i = ∏ i ∈ B', C i ^ m i := Finset.prod_congr rfl fun j hj => by
      have h := key j (Finset.mem_insert_of_mem hj)
      rw [Function.update_of_ne (hne' j hj)] at h
      rw [h]
    subst h₁'
    exact hne (Subtype.ext (Prod.ext rfl h₂'))

end CfgSeries

end Contraction.AtOne
