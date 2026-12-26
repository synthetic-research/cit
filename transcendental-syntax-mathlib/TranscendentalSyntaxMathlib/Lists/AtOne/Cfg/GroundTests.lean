import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.LiteralTests

/-!
# Tests by ground literals at 1: binding the variables of lone literals

Paper III (Logic) at main 67ceca11, the proof of Theorem 8.29 (LOG-468), item (3) at `=[ ]`,
`app-proofs-configurations.tex`, step (S2): "The tests `e^{[a^+(c_0)]}` at the negative leaves of
`γ` outside `b` bind their variables to `c_0`, all matchings stay solvable, and the target of (B2)
has `c_0` exactly at the positive leaves of `γ` in `b`". Executing a configuration whose literals
on `a` are lone, with distinct variables, beside the exponential of the ground literal
`[a^{-s}(c)]`, for a closed term `c`, deletes these literals and binds their variables to `c` in
the other items, weights kept.

* **Families of products of single literals** (`CfgLiterals.exists_family_prod_literalOf`,
  `CfgLiterals.items_of_ofFamily_eq_prod_literalOf`): every family of the configuration
  `∏_{l ∈ B} [l^{t l}(u l)]^{n l}`, for arguments `u l` that are `y` or closed, has at each
  position a copy of one of the literals, and no variable at two positions. So the variables of
  a product of lone literals are distinct, and a ground literal stays ground in every family.
* **Deleting from a family** (`Configuration.deleteOn_ofFamily`): the family of the positions
  that are no literal on `A`.
* **Families of pairs** (`Configuration.ofMultiset_sum_of_apart`,
  `Configuration.ofFamily_eq_prod_pairs`, `CfgWires.mk_wire_var`): finitely many multisets of
  items, no two of which share a variable, have the product of their configurations as the
  configuration of their sum; so a family whose positions pair up, the pairs sharing no
  variable, has the product of the pairs as its configuration. A pair `[a^{-s}(y), b^s(y)]` is
  the wire from `a` to `b` of `Cfg/Wires.lean`, whatever the variable `y`. These serve the end
  of step (S2): each configuration is a product of wires.
* **One symbol** (`CfgSeries.expect_ofFamily_mul_exp_ground`): by the count of
  `Cfg/Wires.lean` with the roles of the two sides swapped: the `n` copies of the ground literal
  are the literals of the list, with the closed argument `c`, and the literals of the
  configuration on `a` are the lone literals. Every complete matching is a bijection, each
  solvable, and the unifier of each binds the variables of the lone literals to `c`
  (`groundSubst`); the term with `k` copies is `k!/k!` times the configuration of the other
  items, bound.
* **Several symbols** (`CfgSeries.expect_ofFamily_mul_prod_exp_ground`): by (E1) and (E2), one
  symbol at a time, when the lone literals on the symbols of `Q` have distinct variables, so that
  binding the variables on one symbol keeps the literals on the others lone.
* **Configurations that survive** (`CfgSeries.expect_mul_apply_ne_zero`): if executing a
  configuration `K` beside `T` gives one configuration `K'`, then executing a series beside `T`
  gives `K'` a nonzero weight when the series gives `K` one, as all weights are nonnegative.

The paper's matchings "stay solvable" also when a variable is shared by literals on two tested
symbols; here the distinct variables are a hypothesis, which the proof of (S2) establishes first
(`Cfg/Logic/GroundLiteralTypes.lean`).

Core declarations used: `Item`, `Item.rename`, `Item.subst`, `Item.vars`, `Term.subst`,
`Term.subst_comp`, `Term.subst_id`, `Term.subst_var`, `Term.vars`, `Sign`,
`Sign.flip`, `Sign.flip_flip`. Package declarations used: `IsLiteralOn`, `Configuration.mk`,
`Configuration.mk_map_rename`, `Configuration.ofFamily`, `Configuration.ofFamily_comp_equiv`,
`Configuration.ofFamily_sum_elim`, `Configuration.ofFamily_eq_ofFamily_iff`,
`Configuration.FVarOf`, `Configuration.MVarOf`, `Configuration.ofMultiset`,
`Configuration.ofMultiset_add_of_apart`, `Configuration.ofMultiset_coe`,
`Item.mem_vars_rename`, `Item.rename_perm_symm`, `Term.subst_eq_self`, `Configuration.Free`,
`Configuration.free_iff_heads`, `Configuration.free_mul`, `Configuration.free_one` (from
`Lists/ConfigurationAlgebra/` and `Lists/AtOne/Series.lean`); `exists_bound`, `CfgWires.family`,
`CfgWires.wireConfiguration`, `CfgWires.expectCount_family_of_forall`, `CfgWires.unifier_apply`,
`CfgWires.unifier_apply_of_not_mem`, `CfgWires.card_equiv_eq`,
`CfgSeries.expect_single_mul_exp_of_expectCount` (from `Lists/AtOne/Cfg/Wires.lean`);
`CfgLiterals.literalOf`, `CfgLiterals.copies`,
`CfgLiterals.ofFamily_copies`, `CfgLiterals.eq_of_mem_vars_subst_const`, `Configuration.deleteOn`,
`Configuration.deleteOn_ofFamily_sum_elim`, `CfgSeries.supportedOn_exp_literalOf` (from
`Lists/AtOne/Cfg/LiteralTests.lean`); `CfgSeries.single`, `CfgSeries.single_apply_self`,
`CfgSeries.exp`, `CfgSeries.smul_apply`, `CfgSeries.smul_mul'`, `CfgSeries.tsum_apply`,
`CfgSeries.tsum_mul`, `CfgSeries.tsum_single`, `CfgSeries.SupportedOn.prod` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.expect_expect`, `CfgSeries.expect_empty`,
`CfgSeries.expect_smul`, `CfgSeries.expect_tsum`, `CfgSeries.expect_mul_of_supportedOn` (from
`Lists/AtOne/Cfg/Expectation.lean`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-! ## Families of products of single literals -/

namespace CfgLiterals

variable {S : Type u}

/-- **A family of a product of single literals**: the copies of the literals `[l^{sg l}(u l)]`,
`n l` of them for each `l ∈ B`, with distinct variables, for arguments that are `y` or closed. -/
theorem exists_family_prod_literalOf (sg : S → Sign) (u : S → Term S) (n : S → ℕ)
    (B : Finset S) (hu : ∀ l ∈ B, u l = .var 0 ∨ (u l).vars = []) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → Item S),
      Configuration.ofFamily e = ∏ l ∈ B, literalOf (sg l) l (u l) ^ n l ∧
        (∀ k, ∃ l ∈ B, ∃ y, e k = .literal ⟨sg l, l, (u l).subst fun _ => .var y⟩) ∧
        ∀ k k' y, y ∈ (e k).vars → y ∈ (e k').vars → k = k' := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    clear hu
    refine ⟨Empty, inferInstance, Empty.elim, ?_, fun k => k.elim, fun k => k.elim⟩
    rw [Finset.prod_empty, Configuration.ofFamily, Finset.univ_eq_empty, Finset.empty_val,
      Multiset.map_zero, ← Multiset.coe_nil, Configuration.ofMultiset_coe]
    rfl
  | insert a B ha ih =>
    obtain ⟨ι, _, e, he, h₁, h₂⟩ := ih fun l hl => hu l (Finset.mem_insert_of_mem hl)
    obtain ⟨V, hV⟩ := exists_bound fun k => (e k).vars
    refine ⟨Fin (n a) ⊕ ι, inferInstance, Sum.elim (copies (sg a) a (u a) V (n a)) e, ?_, ?_,
      ?_⟩
    · have hap : ∀ x, Configuration.FVarOf x (copies (sg a) a (u a) V (n a)) →
          ¬Configuration.FVarOf x e := by
        rintro x ⟨j, hj⟩ ⟨k, hk⟩
        have h := eq_of_mem_vars_subst_const (u := u a) (m := V + j) hj
        have := hV k x hk
        omega
      rw [Configuration.ofFamily_sum_elim hap, ofFamily_copies (hu a (Finset.mem_insert_self a B)),
        he, Finset.prod_insert ha]
    · rintro (j | k)
      · exact ⟨a, Finset.mem_insert_self a B, V + j, rfl⟩
      · obtain ⟨l, hl, y, hy⟩ := h₁ k
        exact ⟨l, Finset.mem_insert_of_mem hl, y, hy⟩
    · rintro (j | k) (j' | k') y hy hy'
      · have h := eq_of_mem_vars_subst_const (u := u a) (m := V + j) hy
        have h' := eq_of_mem_vars_subst_const (u := u a) (m := V + j') hy'
        exact congrArg Sum.inl (Fin.ext (by omega))
      · have h := eq_of_mem_vars_subst_const (u := u a) (m := V + j) hy
        have := hV k' y hy'
        omega
      · have h := eq_of_mem_vars_subst_const (u := u a) (m := V + j') hy'
        have := hV k y hy
        omega
      · exact congrArg Sum.inr (h₂ k k' y hy hy')

/-- **The items of a product of single literals**: in every family of
`∏_{l ∈ B} [l^{sg l}(u l)]^{n l}`, for arguments that are `y` or closed, each position carries
a copy `l^{sg l}(u l[y ↦ y'])` of one of the literals, and no variable is at two positions. -/
theorem items_of_ofFamily_eq_prod_literalOf {sg : S → Sign} {u : S → Term S} {n : S → ℕ}
    {B : Finset S} (hu : ∀ l ∈ B, u l = .var 0 ∨ (u l).vars = []) {ι : Type*}
    [Fintype ι] {e : ι → Item S}
    (h : Configuration.ofFamily e = ∏ l ∈ B, literalOf (sg l) l (u l) ^ n l) :
    (∀ k, ∃ l ∈ B, ∃ y, e k = .literal ⟨sg l, l, (u l).subst fun _ => .var y⟩) ∧
      ∀ k k' y, y ∈ (e k).vars → y ∈ (e k').vars → k = k' := by
  obtain ⟨κ, _, e', he', h₁, h₂⟩ := exists_family_prod_literalOf sg u n B hu
  obtain ⟨β, σ, hβ⟩ := Configuration.ofFamily_eq_ofFamily_iff.1 (h.trans he'.symm)
  have he : ∀ i, e i = (e' (β i)).rename σ.symm := fun i => by
    rw [hβ i, Contraction.Item.rename_perm_symm]
  refine ⟨fun i => ?_, fun i i' y hy hy' => ?_⟩
  · obtain ⟨l, hl, y, hy⟩ := h₁ (β i)
    refine ⟨l, hl, σ.symm y, ?_⟩
    rw [he i, hy]
    show Item.literal ⟨sg l, l, ((u l).subst fun _ => .var y).subst _⟩ = _
    rw [Term.subst_comp]
    rfl
  · rw [he i, Contraction.Item.mem_vars_rename] at hy
    rw [he i', Contraction.Item.mem_vars_rename] at hy'
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨z', hz', hzz⟩ := hy'
    obtain rfl : z' = z := σ.symm.injective hzz
    exact β.injective (h₂ _ _ _ hz hz')

end CfgLiterals

end Contraction.AtOne

/-! ## Deleting from a family -/

namespace Contraction.Configuration

open TranscendentalSyntax

universe u

variable {S : Type u}

open Classical in
/-- **Deleting from a family**: deleting the literals on `A` from the configuration of a family
leaves the family of its other positions. -/
theorem deleteOn_ofFamily (A : Set S) {ι : Type*} [Fintype ι] (e : ι → Item S) :
    (ofFamily e).deleteOn A = ofFamily fun k : {k // ¬IsLiteralOn A (e k)} => e k := by
  classical
  have h : e ∘ Equiv.sumCompl (fun k => IsLiteralOn A (e k)) =
      Sum.elim (fun k : {k // IsLiteralOn A (e k)} => e k)
        fun k : {k // ¬IsLiteralOn A (e k)} => e k := by
    funext k
    rcases k with k | k <;> rfl
  rw [← ofFamily_comp_equiv (Equiv.sumCompl fun k => IsLiteralOn A (e k)) e, h]
  exact deleteOn_ofFamily_sum_elim (e := fun k : {k // IsLiteralOn A (e k)} => e k)
    (e' := fun k : {k // ¬IsLiteralOn A (e k)} => e k) (fun k => k.2) fun k => k.2

/-! ## Families of pairs -/

/-- **Products of multisets apart**: the configurations of finitely many multisets of items, no
two of which share a variable, multiply to the configuration of their sum. -/
theorem ofMultiset_sum_of_apart {ι : Type*} (A : Finset ι) (m : ι → Multiset (Item S))
    (h : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ x, MVarOf x (m i) → ¬MVarOf x (m j)) :
    ofMultiset (∑ i ∈ A, m i) = ∏ i ∈ A, ofMultiset (m i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    rfl
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ofMultiset_add_of_apart,
      ih fun i hi j hj hij => h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]
    rintro x hx ⟨e, he, hxe⟩
    obtain ⟨i, hi, hei⟩ := Multiset.mem_sum.1 he
    exact h a (Finset.mem_insert_self a A) i (Finset.mem_insert_of_mem hi)
      (fun hai => ha (hai ▸ hi)) x hx ⟨e, hei, hxe⟩

/-- **A family of pairs**: if the positions of a family are those of `A` and their images by
`P`, injective on `A`, and no two of the pairs `[e k, e (P k)]` share a variable, the
configuration of the family is the product of the configurations of the pairs. -/
theorem ofFamily_eq_prod_pairs {ι : Type*} [Fintype ι] (e : ι → Item S)
    (A : Finset ι) (P : ι → ι) (hPA : ∀ k ∈ A, P k ∉ A) (hP : Set.InjOn P ↑A)
    (hcover : ∀ j, j ∉ A → ∃ k ∈ A, P k = j)
    (hapart : ∀ k ∈ A, ∀ k' ∈ A, k ≠ k' → ∀ x,
      MVarOf x (↑[e k, e (P k)] : Multiset (Item S)) →
        ¬MVarOf x (↑[e k', e (P k')] : Multiset (Item S))) :
    ofFamily e = ∏ k ∈ A, mk [e k, e (P k)] := by
  classical
  have hdisj : Disjoint A (A.image P) := Finset.disjoint_left.2 fun j hjA hjP => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hjP
    exact hPA k hk hjA
  have huniv : (Finset.univ : Finset ι) = A.disjUnion (A.image P) hdisj := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_disjUnion, Finset.mem_image, true_iff]
    by_cases hj : j ∈ A
    · exact Or.inl hj
    · exact Or.inr (hcover j hj)
  have hsing : ∀ f : ι → Item S, ∑ k ∈ A, ({f k} : Multiset (Item S)) = A.val.map f :=
    fun f => by
      rw [← Multiset.sum_map_singleton (A.val.map f), Multiset.map_map]
      rfl
  have hpair : ∀ k, (↑[e k, e (P k)] : Multiset (Item S)) = {e k} + {e (P k)} := fun k => by
    rw [Multiset.singleton_add, ← Multiset.coe_singleton, Multiset.cons_coe]
  have hsum : Finset.univ.val.map e = ∑ k ∈ A, (↑[e k, e (P k)] : Multiset (Item S)) := by
    simp only [hpair]
    rw [Finset.sum_add_distrib, hsing e, hsing fun k => e (P k), huniv]
    show (A.val + (A.image P).val).map e = _
    rw [Multiset.map_add, Finset.image_val_of_injOn hP, Multiset.map_map, Function.comp_def]
  rw [ofFamily, hsum, ofMultiset_sum_of_apart A _ hapart]
  exact Finset.prod_congr rfl fun k _ => ofMultiset_coe _

end Contraction.Configuration

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v

variable {S : Type u}

/-- **A pair is a wire** (`Cfg/Wires.lean`): `[a^{-s}(y), b^s(y)]` is the wire of the sign `s`
from `a` to `b`, whatever the variable `y`. -/
theorem CfgWires.mk_wire_var (s : Sign) (a b : S) (y : ℕ) :
    Configuration.mk [.literal ⟨s.flip, a, .var y⟩, .literal ⟨s, b, .var y⟩] =
      CfgWires.wireConfiguration s a b := by
  rw [← Configuration.mk_map_rename (Equiv.swap y 0)]
  show Configuration.mk [.literal ⟨s.flip, a, .var (Equiv.swap y 0 y)⟩,
    .literal ⟨s, b, .var (Equiv.swap y 0 y)⟩] = _
  rw [Equiv.swap_apply_left]
  rfl

/-! ## Binding to a ground term -/

open Classical in
/-- **Binding to a ground term**: the substitution taking the variables of `X` to `c` and keeping
the others. -/
noncomputable def groundSubst (c : Term S) (X : Set ℕ) (y : ℕ) : Term S :=
  if y ∈ X then c else .var y

/-- `groundSubst c X` takes the variables of `X` to `c`. -/
theorem groundSubst_of_mem {c : Term S} {X : Set ℕ} {y : ℕ} (hy : y ∈ X) :
    groundSubst c X y = c := by
  classical
  rw [groundSubst, ite_eq_left hy]

/-- `groundSubst c X` keeps the variables outside `X`. -/
theorem groundSubst_of_not_mem {c : Term S} {X : Set ℕ} {y : ℕ} (hy : y ∉ X) :
    groundSubst c X y = .var y := by
  classical
  rw [groundSubst, ite_eq_right hy]

namespace CfgSeries

/-! ## One symbol -/

/-- **One symbol, a ground test**: executing `q` on the configuration of literals
`(a k)^{sg (a k)}(w k)` whose literals on `q` are lone, `w k = y_{x k}` with distinct variables,
beside the exponential of the ground literal `[q^{-sg q}(c)]`, for a closed term `c`, deletes them
and binds their variables to `c` in the other literals, weights kept. -/
theorem expect_ofFamily_mul_exp_ground [DecidableEq S] {ι : Type*} [Fintype ι] (sg : S → Sign)
    {c : Term S} (hc : c.vars = []) (q : S) (a : ι → S) (w : ι → Term S) (x : ι → ℕ)
    (hw : ∀ k, a k = q → w k = .var (x k)) (hx : Set.InjOn x {k | a k = q}) :
    expect {q} (single (Configuration.ofFamily fun k => .literal ⟨sg (a k), a k, w k⟩) 1 *
        exp (single (CfgLiterals.literalOf (sg q).flip q c) 1)) =
      single (Configuration.ofFamily fun k : {k // a k ≠ q} =>
        Item.literal ⟨sg (a k), a k, (w k).subst (groundSubst c (x '' {k | a k = q}))⟩) 1 := by
  classical
  let v : {k // a k = q} → ℕ := fun j => x j
  let g : {k // a k ≠ q} → Item S := fun p => .literal ⟨sg (a p), a p, w p⟩
  have hv : Function.Injective v := fun j j' h => Subtype.ext (hx j.2 j'.2 h)
  have hg : ∀ p, ¬IsLiteralOn {q} (g p) := fun p h => p.2 h
  have hθ : ∀ (n : ℕ) (β : Fin n ≃ {k // a k = q}),
      CfgWires.unifier (fun _ => c) v β = groundSubst c (x '' {k | a k = q}) := by
    intro n β
    funext y
    by_cases hy : y ∈ Set.range v
    · obtain ⟨j, rfl⟩ := hy
      rw [CfgWires.unifier_apply hv β j, groundSubst_of_mem (Set.mem_image_of_mem x j.2)]
    · rw [CfgWires.unifier_apply_of_not_mem β hy, groundSubst_of_not_mem]
      rintro ⟨k, hk, rfl⟩
      exact hy ⟨⟨k, hk⟩, rfl⟩
  refine expect_single_mul_exp_of_expectCount (k := Fintype.card {k // a k = q}) fun n => ?_
  have hcopies : CfgLiterals.literalOf (sg q).flip q c ^ n =
      Configuration.ofFamily fun _ : Fin n => Item.literal ⟨(sg q).flip, q, c⟩ := by
    rw [← CfgLiterals.ofFamily_copies (Or.inr hc) _ q 0 n]
    congr 1
    funext j
    show Item.literal ⟨_, _, c.subst _⟩ = _
    rw [Contraction.Term.subst_eq_self fun y hy => by simp [hc] at hy]
  have hap : ∀ y, Configuration.FVarOf y (fun k => Item.literal ⟨sg (a k), a k, w k⟩) →
      ¬Configuration.FVarOf y fun _ : Fin n => Item.literal ⟨(sg q).flip, q, c⟩ := by
    rintro y - ⟨i, hi⟩
    simp [TranscendentalSyntax.Item.vars, hc] at hi
  let E : (Fin n ⊕ {k // a k ≠ q}) ⊕ {k // a k = q} ≃ ι ⊕ Fin n :=
    { toFun := fun z => match z with
        | .inl (.inl i) => .inr i
        | .inl (.inr p) => .inl p.1
        | .inr j => .inl j.1
      invFun := fun z => match z with
        | .inl k => if h : a k = q then .inr ⟨k, h⟩ else .inl (.inr ⟨k, h⟩)
        | .inr i => .inl (.inl i)
      left_inv := by
        rintro ((i | p) | j)
        · rfl
        · simp [p.2]
        · simp [j.2]
      right_inv := by
        rintro (k | i)
        · by_cases h : a k = q <;> simp [h]
        · rfl }
  have hfam : Sum.elim (fun k => Item.literal ⟨sg (a k), a k, w k⟩)
      (fun _ : Fin n => Item.literal ⟨(sg q).flip, q, c⟩) ∘ E =
      CfgWires.family (sg q).flip q (fun _ => c) g v := by
    funext z
    rcases z with ((i | p) | j)
    · rfl
    · rfl
    · show Item.literal ⟨sg (a j), a j, w j⟩ = Item.literal ⟨(sg q).flip.flip, q, .var (x j)⟩
      rw [hw j j.2, Sign.flip_flip, j.2]
  rw [hcopies, ← Configuration.ofFamily_sum_elim hap, ← Configuration.ofFamily_comp_equiv E, hfam,
    CfgWires.expectCount_family_of_forall hg hv (fun i y hy => by simp [hc] at hy)
      fun β => by rw [hθ n β], CfgWires.card_equiv_eq, Fintype.card_fin]
  split_ifs with h₁ h₂ h₂
  · subst h₁
    rfl
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rw [zero_smul, zero_smul]

/-! ## Several symbols -/

/-- **Several symbols, ground tests**: executing the symbols of `Q` on the configuration of
literals `(a k)^{sg (a k)}(w k)` whose literals on `Q` are lone, `w k = y_{x k}` with distinct
variables, beside the exponentials of the ground literals `[l^{-sg l}(c)]`, `l ∈ Q`, for a closed
term `c`, deletes them and binds their variables to `c` in the other literals, weights kept; by
(E1) and (E2), one symbol at a time. -/
theorem expect_ofFamily_mul_prod_exp_ground [DecidableEq S] (sg : S → Sign) {c : Term S}
    (hc : c.vars = []) (Q : Finset S) :
    ∀ {ι : Type v} [Fintype ι] (a : ι → S) (w : ι → Term S) (x : ι → ℕ),
      (∀ k, a k ∈ Q → w k = .var (x k)) → Set.InjOn x {k | a k ∈ Q} →
      expect ↑Q (single (Configuration.ofFamily fun k => .literal ⟨sg (a k), a k, w k⟩) 1 *
          ∏ l ∈ Q, exp (single (CfgLiterals.literalOf (sg l).flip l c) 1)) =
        single (Configuration.ofFamily fun k : {k // a k ∉ Q} =>
          Item.literal ⟨sg (a k), a k, (w k).subst (groundSubst c (x '' {k | a k ∈ Q}))⟩) 1 := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    intro ι _ a w x _ _
    rw [Finset.coe_empty, Finset.prod_empty, mul_one, expect_empty]
    have hθ : groundSubst c (x '' {k | a k ∈ (∅ : Finset S)}) = Term.var := funext fun y => by
      rw [groundSubst_of_not_mem]
      rintro ⟨k, hk, -⟩
      exact Finset.notMem_empty _ hk
    simp only [hθ, Term.subst_id]
    exact congrArg (fun K => single K 1)
      (Configuration.ofFamily_comp_equiv (Equiv.subtypeUnivEquiv fun k =>
        Finset.notMem_empty (a k)) fun k => Item.literal ⟨sg (a k), a k, w k⟩).symm
  | insert q Q hq ih =>
    intro ι _ a w x hw hx
    set P := ∏ l ∈ Q, exp (single (CfgLiterals.literalOf (sg l).flip l c) 1)
    have hfree : ∀ K K' : Configuration S, K.Free {q} → K'.Free {q} →
        (K * K').Free {q} := fun K K' hK hK' => Configuration.free_mul.2 ⟨hK, hK'⟩
    have hP : P.SupportedOn (Configuration.Free {q}) := by
      refine SupportedOn.prod hfree (Configuration.free_one _) Q fun l hl => ?_
      refine (supportedOn_exp_literalOf _ l c).mono fun E hE => ?_
      rw [Configuration.free_iff_heads]
      intro p hp hpq
      rw [Set.mem_singleton_iff] at hpq
      rw [Set.mem_singleton_iff.1 (hE hp)] at hpq
      exact hq (hpq ▸ hl)
    set θq := groundSubst c (x '' {k | a k = q}) with hθq
    have hw' : ∀ k : {k // a k ≠ q}, a k ∈ Q → (w k).subst θq = .var (x k) := by
      intro k hk
      rw [hw k (Finset.mem_insert_of_mem hk), Term.subst_var, hθq, groundSubst_of_not_mem]
      rintro ⟨k', hk', hxk⟩
      have h := hx (Finset.mem_insert_of_mem hk) (Finset.mem_insert.2 (Or.inl hk')) hxk.symm
      exact k.2 (h ▸ hk')
    have hx' : Set.InjOn (fun k : {k // a k ≠ q} => x k) {k | a k ∈ Q} :=
      fun k hk k' hk' h => Subtype.ext (hx (Finset.mem_insert_of_mem hk)
        (Finset.mem_insert_of_mem hk') h)
    have key := ih (ι := {k // a k ≠ q}) (fun k => a k) (fun k => (w k).subst θq) (fun k => x k)
      hw' hx'
    rw [Finset.prod_insert hq, Finset.coe_insert, Set.insert_eq, ← expect_expect,
      show single (Configuration.ofFamily fun k => .literal ⟨sg (a k), a k, w k⟩) 1 *
          (exp (single (CfgLiterals.literalOf (sg q).flip q c) 1) * P) =
        P * (single (Configuration.ofFamily fun k => .literal ⟨sg (a k), a k, w k⟩) 1 *
          exp (single (CfgLiterals.literalOf (sg q).flip q c) 1)) by ring,
      expect_mul_of_supportedOn hP,
      expect_ofFamily_mul_exp_ground sg hc q a w x
        (fun k hk => hw k (Finset.mem_insert.2 (Or.inl hk)))
        (hx.mono fun k hk => show a k ∈ insert q Q from Finset.mem_insert.2 (Or.inl hk)),
      mul_comm, key]
    congr 1
    let E : {k' : {k // a k ≠ q} // a k'.1 ∉ Q} ≃ {k // a k ∉ insert q Q} :=
      { toFun := fun k' => ⟨k'.1.1, by simp [Finset.mem_insert, k'.1.2, k'.2]⟩
        invFun := fun k => ⟨⟨k.1, fun h => k.2 (Finset.mem_insert.2 (Or.inl h))⟩,
          fun h => k.2 (Finset.mem_insert_of_mem h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcomp : ∀ y, (θq y).subst (groundSubst c ((fun k : {k // a k ≠ q} => x k) ''
        {k | a k ∈ Q})) = groundSubst c (x '' {k | a k ∈ insert q Q}) y := by
      intro y
      by_cases hy : y ∈ x '' {k | a k = q}
      · obtain ⟨k, hk, rfl⟩ := hy
        rw [hθq, groundSubst_of_mem (Set.mem_image_of_mem x hk),
          Contraction.Term.subst_eq_self fun z hz => by simp [hc] at hz,
          groundSubst_of_mem (Set.mem_image_of_mem x
            (show a k ∈ insert q Q from Finset.mem_insert.2 (Or.inl hk)))]
      · rw [hθq, groundSubst_of_not_mem hy, Term.subst_var]
        by_cases hy' : y ∈ x '' {k | a k ∈ insert q Q}
        · obtain ⟨k, hk, rfl⟩ := hy'
          have hkq : a k ≠ q := fun h => hy ⟨k, h, rfl⟩
          rw [groundSubst_of_mem (Set.mem_image_of_mem (fun k : {k // a k ≠ q} => x k)
              (show (⟨k, hkq⟩ : {k // a k ≠ q}) ∈ {k : {k // a k ≠ q} | a k ∈ Q} from
                (Finset.mem_insert.1 hk).resolve_left hkq)),
            groundSubst_of_mem (Set.mem_image_of_mem x hk)]
        · rw [groundSubst_of_not_mem hy', groundSubst_of_not_mem]
          rintro ⟨k, hk, rfl⟩
          exact hy' ⟨k, Finset.mem_insert_of_mem hk, rfl⟩
    refine Eq.trans ?_ (Configuration.ofFamily_comp_equiv E _)
    congr 1
    funext k
    show Item.literal ⟨sg (a k.1.1), a k.1.1, ((w k.1.1).subst θq).subst _⟩ =
      Item.literal ⟨sg (a k.1.1), a k.1.1, (w k.1.1).subst _⟩
    rw [Term.subst_comp]
    congr 2
    exact congrArg (fun θ => Term.subst θ (w k.1.1)) (funext hcomp)

/-! ## Configurations that survive -/

/-- **A configuration survives execution**: if a configuration `K` of nonzero weight in `f`,
executed on `A` beside `T`, gives the configuration `K'`, then `K'` has nonzero weight in the
execution of `f` beside `T`, as all weights are nonnegative. -/
theorem expect_mul_apply_ne_zero {A : Set S} {f T : CfgSeries S} {K K' : Configuration S}
    (hK : f K ≠ 0) (h : expect A (single K 1 * T) = single K' 1) :
    expect A (f * T) K' ≠ 0 := by
  have hf : f * T = ∑' K'', f K'' • (single K'' 1 * T) := by
    conv_lhs => rw [← tsum_single f]
    rw [tsum_mul]
    simp only [smul_mul']
  rw [hf, expect_tsum]
  simp only [expect_smul, tsum_apply, smul_apply]
  refine (lt_of_lt_of_le ?_ (le_tsum (fun K'' => f K'' * expect A (single K'' 1 * T) K') K)).ne'
  rw [h, single_apply_self, mul_one]
  exact pos_iff_ne_zero.2 hK

end CfgSeries

end Contraction.AtOne
