import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Splitting
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.LiteralFree

/-!
# Executing beside wires: the identity law for many wires, fans and the bipartite law

Paper III (Logic) at main c21fa109, Section 8.2, the paragraph before Theorem 8.7 (LOG-132), and the
proof of Theorem 8.7. Facts on series at 1 under the product in one set of symbols, with the
expectation `E_A` of `Cfg/Expectation.lean`, as in `Cfg/Wires.lean` and `Cfg/Splitting.lean`: what
executing symbols does to exponentials of wires. `Cfg/Bimonoids.lean`, `Cfg/OneLiteral.lean` and
`Cfg/CofreeOneLiteral.lean` use them.

* **Relabelling** keeps exponentials, finite sums, `0`, sums of two and `[ ]`, and moves the ends
  of wires (`CfgSeries.relabel_exp`, `CfgSeries.relabel_finsetSum`, `CfgSeries.relabel_zero`,
  `CfgSeries.relabel_add`, `CfgSeries.relabel_one`, `CfgSeries.relabel_single_wire`,
  `CfgSeries.relabel_exp_sum_wire`).
* **The identity law for many wires** (`CfgSeries.expect_mul_exp_sum_wire`): executing the sources
  `a t` beside the exponential of the wires from each `a t` to `b t` relabels each `a t` to `b t`,
  when the literals on `a t` have the sign of its wire.
* **Fans** (`CfgSeries.expect_single_prod_wire_mul_exp_sum_wire`): executing `c` on a product of
  wires into `c`, beside the exponential of the wires out of `c`, gives the product of the sums of
  the wires through `c`, by (F1) of the proof of Theorem 8.7; products of wires with distinct
  variables are the configurations of their families (`CfgWires.wireFamily`,
  `CfgWires.ofFamily_wireFamily`).
* **The bipartite law** (`CfgSeries.expect_exp_sum_wire_mul_exp_sum_wire`): executing `c` on the
  exponential of the wires into `c`, beside the exponential of the wires out of `c`, gives the
  exponential of the wires through `c`; and for many symbols at once
  (`CfgSeries.expect_exp_sum_sum_wire_mul_exp_sum_sum_wire`).
* **Wires with no partner** (`CfgSeries.expect_exp_sum_wire_of_sources`): executing `A` on the
  exponential of wires out of `A`, with one sign at each symbol of `A`, gives `[ ]`, and
  `E_A[ ] = [ ]`
  (`CfgSeries.expect_one`).
* **No literal on `A`**: a wire with no end in `A`, and the exponential of a series with no literal
  on `A`, have no literal on `A` (`CfgSeries.free_wireConfiguration`,
  `CfgSeries.supportedOn_free_exp`); finite sums keep supports (`CfgSeries.SupportedOn.finsetSum`).

Package declarations used: `CfgSeries.expect`, `CfgSeries.expect_empty`, `CfgSeries.expect_expect`,
`CfgSeries.expect_mul_of_supportedOn`, `CfgSeries.expect_single`, `CfgSeries.expect_smul`,
`CfgSeries.expect_tsum`, `CfgSeries.ofCount_single` (from `Lists/AtOne/Cfg/Expectation.lean`);
`expectCount_of_free`, `expectCount_of_oneSignOn` (from `Lists/AtOne/Cfg/LiteralFree.lean`);
`CfgSeries`, `CfgSeries.SupportedOn`, `CfgSeries.SupportedOn.add`, `CfgSeries.SupportedOn.exp`,
`CfgSeries.SupportedOn.mul`, `CfgSeries.exp`, `CfgSeries.exp_add`, `CfgSeries.exp_sum`,
`CfgSeries.exp_zero`, `CfgSeries.ext`, `CfgSeries.pushforward_add`, `CfgSeries.pushforward_apply`,
`CfgSeries.pushforward_exp`, `CfgSeries.pushforward_one`, `CfgSeries.pushforward_single`,
`CfgSeries.pushforward_smul`, `CfgSeries.pushforward_tsum`, `CfgSeries.single`,
`CfgSeries.single_one_one`, `CfgSeries.smul_mul'`, `CfgSeries.supportedOn_single`,
`CfgSeries.supportedOn_zero`, `CfgSeries.tsum_mul`, `CfgSeries.tsum_single` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.prod_single_one` (from
`Lists/AtOne/Cfg/Recorders.lean`); `CfgSeries.relabel` (from `Lists/AtOne/Cfg/Relabelling.lean`);
`CfgSeries.expect_ofFamily_mul_exp_sum_wire`, `CfgSeries.expect_sum`,
`CfgWires.mem_heads_prod_wireConfiguration`, `CfgWires.relabel_wireConfiguration`,
`CfgWires.wireConfiguration_flip`, `Configuration.relabel_one` (from
`Lists/AtOne/Cfg/Splitting.lean`); `CfgSeries.expect_single_mul_prod_exp_wire`, `CfgWires.gadgets`,
`CfgWires.heads_wireConfiguration`, `CfgWires.ofFamily_gadgets_one`, `CfgWires.wireConfiguration`
(from `Lists/AtOne/Cfg/Wires.lean`); `Configuration.relabel_mul` (from
`Lists/AtOne/Relabelling.lean`); `Configuration.free_iff_heads`, `Configuration.heads` (from
`Lists/AtOne/Series.lean`); `Configuration.Free`, `Configuration.free_mul`, `Configuration.free_one`
(from `Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration`, `Configuration.FVarOf`,
`Configuration.ofFamily`, `Configuration.ofFamily_comp_equiv`, `Configuration.ofFamily_sum_elim`,
`Configuration.ofMultiset_coe` (from `Lists/ConfigurationAlgebra/Configuration.lean`).

Core declarations used: `Item`, `Item.literal`, `Item.vars`, `Sign`, `Sign.flip`, `Sign.flip_flip`,
`Term.var`, `Term.vars`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/
namespace Contraction.AtOne

open TranscendentalSyntax

universe u

namespace CfgWires

section Families

variable {S : Type u}

/-- The items of `n` wires `[u_l^{-s_l}(y_l), v_l^{s_l}(y_l)]`, `l < n`, with the variables
`y_l = V + l`. -/
def wireFamily {n : ℕ} (sg : Fin n → Sign) (u v : Fin n → S) (V : ℕ) :
    Fin n ⊕ Fin n → Item S :=
  Sum.elim (fun l => .literal ⟨(sg l).flip, u l, .var (V + l)⟩) fun l =>
    .literal ⟨sg l, v l, .var (V + l)⟩

/-- **Products of wires**: `n` wires with distinct variables are the product of their
configurations. -/
theorem ofFamily_wireFamily (V : ℕ) : ∀ {n : ℕ} (sg : Fin n → Sign) (u v : Fin n → S),
    Configuration.ofFamily (wireFamily sg u v V) = ∏ l, wireConfiguration (sg l) (u l) (v l)
  | 0, _, _, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, Configuration.ofFamily, Finset.univ_eq_empty,
      Finset.empty_val, Multiset.map_zero, ← Multiset.coe_nil, Configuration.ofMultiset_coe]
    rfl
  | n + 1, sg, u, v => by
    have hap : ∀ x, Configuration.FVarOf x (wireFamily (fun l => sg l.castSucc)
        (fun l => u l.castSucc) (fun l => v l.castSucc) V) →
        ¬Configuration.FVarOf x (gadgets (sg (Fin.last n)) (u (Fin.last n))
          (fun t => .literal ⟨sg (Fin.last n), v (Fin.last n), t⟩) (V + n) 1) := by
      rintro x ⟨i, hi⟩ ⟨i', hi'⟩
      have hlt : ∀ j : Fin n, (j : ℕ) < n := fun j => j.isLt
      rcases i with j | j <;> rcases i' with j' | j' <;>
        simp only [wireFamily, gadgets, Sum.elim_inl, Sum.elim_inr] at hi hi' <;>
        simp [TranscendentalSyntax.Item.vars, Term.vars] at hi hi' <;>
        have := hlt j <;> omega
    have he : wireFamily sg u v V =
        Sum.elim (wireFamily (fun l => sg l.castSucc) (fun l => u l.castSucc)
            (fun l => v l.castSucc) V)
            (gadgets (sg (Fin.last n)) (u (Fin.last n))
              (fun t => .literal ⟨sg (Fin.last n), v (Fin.last n), t⟩) (V + n) 1) ∘
          ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
            (Equiv.sumSumSumComm _ _ _ _)) := by
      funext x
      rcases x with j | j <;> induction j using Fin.lastCases with
      | last => simp [wireFamily, gadgets, Equiv.sumSumSumComm]
      | cast j => simp [wireFamily, gadgets, Equiv.sumSumSumComm]
    rw [he, Configuration.ofFamily_comp_equiv, Configuration.ofFamily_sum_elim hap,
      ofFamily_wireFamily V (fun l => sg l.castSucc) (fun l => u l.castSucc)
        (fun l => v l.castSucc),
      ofFamily_gadgets_one (fun _ _ => rfl), Fin.prod_univ_castSucc]
    rfl

end Families

end CfgWires

namespace CfgSeries

variable {S : Type u}

/-- Relabelling keeps exponentials. -/
theorem relabel_exp (ρ : S → S) (σ : CfgSeries S) : relabel ρ (exp σ) = exp (relabel ρ σ) :=
  pushforward_exp (Configuration.relabel_mul ρ) (Configuration.relabel_one ρ) σ

/-- Relabelling keeps finite sums. -/
theorem relabel_finsetSum {ι : Type*} (ρ : S → S) (s : Finset ι) (f : ι → CfgSeries S) :
    relabel ρ (∑ i ∈ s, f i) = ∑ i ∈ s, relabel ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    unfold relabel
    ext D
    simp [pushforward_apply]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    exact pushforward_add _ _ _

/-- Relabelling keeps zero. -/
theorem relabel_zero (ρ : S → S) : relabel ρ (0 : CfgSeries S) = 0 := by
  simpa only [Finset.sum_empty] using relabel_finsetSum ρ (∅ : Finset Unit) fun _ => 0

/-- Relabelling keeps sums of two. -/
theorem relabel_add (ρ : S → S) (σ τ : CfgSeries S) :
    relabel ρ (σ + τ) = relabel ρ σ + relabel ρ τ :=
  pushforward_add _ _ _

/-- Relabelling the series of one wire relabels its ends. -/
theorem relabel_single_wire (ρ : S → S) (s : Sign) (a b : S) :
    relabel ρ (single (CfgWires.wireConfiguration s a b) 1) =
      single (CfgWires.wireConfiguration s (ρ a) (ρ b)) 1 := by
  unfold relabel
  rw [pushforward_single, CfgWires.relabel_wireConfiguration]

/-- **The identity law for many wires**: executing the sources `a t` beside the exponential of
the wires from `a t` to `b t` relabels each `a t` to `b t`, when the literals of `σ` on `a t` have
the sign `sg t`. -/
theorem expect_mul_exp_sum_wire {T : Type*} [Fintype T] (a b : T → S) (sg : T → Sign)
    (ha : Function.Injective a) (hab : ∀ t t', b t' ≠ a t) (σ : CfgSeries S)
    (hσ : ∀ K, σ K ≠ 0 → ∀ t s', (s', a t) ∈ K.heads → s' = sg t) (ρ : S → S)
    (hρa : ∀ t, ρ (a t) = b t) (hρ : ∀ c, (∀ t, a t ≠ c) → ρ c = c) :
    expect (Set.range a)
        (σ * exp (∑ t, single (CfgWires.wireConfiguration (sg t) (a t) (b t)) 1)) =
      relabel ρ σ := by
  conv_lhs => rw [← tsum_single σ]
  conv_rhs => rw [← tsum_single σ]
  rw [tsum_mul, expect_tsum]
  unfold relabel
  rw [pushforward_tsum]
  refine tsum_congr fun K => ?_
  rw [smul_mul', expect_smul, pushforward_smul, pushforward_single]
  by_cases hK : σ K = 0
  · rw [hK, zero_smul, zero_smul]
  · congr 1
    have h := expect_single_mul_prod_exp_wire a b sg ha hab Finset.univ K
      (fun t _ s' hs' => hσ K hK t s' hs') ρ (fun t _ => hρa t)
      (fun c hc => hρ c fun t => hc t (Finset.mem_univ t))
    rw [Finset.coe_univ, Set.image_univ] at h
    rw [exp_sum, h]

/-- **A fan of wires into `c`, beside the wires out of `c`**: executing `c` on the product of
the wires from `y l` to `c`, beside the exponential of the wires from `c` to the copies `b j`,
is the product over `l` of the sums over `j` of the wires from `y l` to `b j`: each literal on `c`
goes to every copy, by (F1) of the proof of Theorem 8.7. -/
theorem expect_single_prod_wire_mul_exp_sum_wire {ι : Type*} [Fintype ι] {c : S} {n : ℕ}
    (s : Sign) (y : Fin n → S) (b : ι → S) (hy : ∀ l, y l ≠ c) (hb : ∀ j, b j ≠ c) :
    expect {c} (single (∏ l, CfgWires.wireConfiguration s (y l) c) 1 *
        exp (∑ j, single (CfgWires.wireConfiguration s c (b j)) 1)) =
      ∏ l, ∑ j, single (CfgWires.wireConfiguration s (y l) (b j)) 1 := by
  have hin : ∏ l, CfgWires.wireConfiguration s (y l) c =
      Configuration.ofFamily (Sum.elim (fun l : Fin n => Item.literal ⟨s, c, .var (0 + l)⟩)
        fun l => Item.literal ⟨s.flip, y l, .var (0 + l)⟩) := by
    have h := CfgWires.ofFamily_wireFamily 0 (fun _ : Fin n => s.flip) (fun _ => c) y
    simp only [CfgWires.wireFamily, Sign.flip_flip] at h
    rw [h]
    exact Finset.prod_congr rfl fun l _ => (CfgWires.wireConfiguration_flip s (y l) c).symm
  have hout : ∀ κ : Fin n → ι,
      Configuration.ofFamily (Sum.elim (fun l : Fin n => Item.literal ⟨s, b (κ l), .var (0 + l)⟩)
        fun l => Item.literal ⟨s.flip, y l, .var (0 + l)⟩) =
      ∏ l, CfgWires.wireConfiguration s (y l) (b (κ l)) := by
    intro κ
    have h := CfgWires.ofFamily_wireFamily 0 (fun _ : Fin n => s.flip) (fun l => b (κ l)) y
    simp only [CfgWires.wireFamily, Sign.flip_flip] at h
    rw [h]
    exact Finset.prod_congr rfl fun l _ => CfgWires.wireConfiguration_flip s (y l) (b (κ l))
  rw [hin, expect_ofFamily_mul_exp_sum_wire hb s (fun l => .var (0 + l))
    (fun l => Item.literal ⟨s.flip, y l, .var (0 + l)⟩)
    fun l => hy l]
  simp only [hout, ← prod_single_one]
  exact (Fintype.prod_sum fun l j => single (CfgWires.wireConfiguration s (y l) (b j)) 1).symm

/-- **The bipartite law**: executing `c` on the exponential of the wires from the `x i` to `c`
beside the exponential of the wires from `c` to the `b j` gives the exponential of the wires from
each `x i` to each `b j`. -/
theorem expect_exp_sum_wire_mul_exp_sum_wire {ι κ : Type*} [Fintype ι] [Fintype κ] {c : S}
    (s : Sign) (x : ι → S) (b : κ → S) (hx : ∀ i, x i ≠ c) (hb : ∀ j, b j ≠ c) :
    expect {c} (exp (∑ i, single (CfgWires.wireConfiguration s (x i) c) 1) *
        exp (∑ j, single (CfgWires.wireConfiguration s c (b j)) 1)) =
      exp (∑ i, ∑ j, single (CfgWires.wireConfiguration s (x i) (b j)) 1) := by
  have hterm : ∀ N : ℕ, expect {c} ((∑ i, single (CfgWires.wireConfiguration s (x i) c) 1) ^ N *
      exp (∑ j, single (CfgWires.wireConfiguration s c (b j)) 1)) =
        (∑ i, ∑ j, single (CfgWires.wireConfiguration s (x i) (b j)) 1) ^ N := by
    intro N
    rw [← Fin.prod_const, Fintype.prod_sum, Finset.sum_mul, expect_sum, ← Fin.prod_const,
      Fintype.prod_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [prod_single_one]
    exact expect_single_prod_wire_mul_exp_sum_wire s (fun l => x (w l)) b (fun l => hx (w l)) hb
  conv_lhs => rw [exp]
  rw [tsum_mul, expect_tsum]
  simp only [smul_mul', expect_smul, hterm]
  rfl

/-- `E_A[ ] = [ ]`. -/
theorem expect_one (A : Set S) : expect A (1 : CfgSeries S) = 1 := by
  rw [← single_one_one, expect_single, expectCount_of_free (Configuration.free_one A),
    ofCount_single, Nat.cast_one, one_smul]

/-- **Wires out of `A` with no partner**: executing `A` on the exponential of wires, each with its
source in `A` and its target outside, gives `[ ]`, when the wires give each symbol of `A` one
sign: no literal on `A` can be cut. -/
theorem expect_exp_sum_wire_of_sources {T : Type*} [Fintype T] (sg : T → Sign) (a b : T → S)
    {A : Set S} (ha : ∀ t, a t ∈ A) (hb : ∀ t, b t ∉ A)
    (hsa : ∀ t t', a t = a t' → sg t = sg t') :
    expect A (exp (∑ t, single (CfgWires.wireConfiguration (sg t) (a t) (b t)) 1)) = 1 := by
  classical
  have hterm : ∀ N, expect A
      ((∑ t, single (CfgWires.wireConfiguration (sg t) (a t) (b t)) 1) ^ (N + 1)) = 0 := by
    intro N
    rw [← Fin.prod_const, Fintype.prod_sum, expect_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [prod_single_one, expect_single, one_smul]
    have hone : ∀ f ∈ A, ∀ s s',
        (s, f) ∈ (∏ l, CfgWires.wireConfiguration (sg (w l)) (a (w l)) (b (w l))).heads →
        (s', f) ∈ (∏ l, CfgWires.wireConfiguration (sg (w l)) (a (w l)) (b (w l))).heads →
          s = s' := by
      intro f hf s s' hp hp'
      obtain ⟨l, -, h | h⟩ := CfgWires.mem_heads_prod_wireConfiguration hp <;>
        obtain ⟨l', -, h' | h'⟩ := CfgWires.mem_heads_prod_wireConfiguration hp' <;>
        simp only [Prod.mk.injEq] at h h'
      · rw [h.1, h'.1, hsa _ _ (h.2.symm.trans h'.2)]
      · exact absurd (h'.2 ▸ hf) (hb (w l'))
      · exact absurd (h.2 ▸ hf) (hb (w l))
      · exact absurd (h.2 ▸ hf) (hb (w l))
    rw [expectCount_of_oneSignOn hone]
    split_ifs with hfree
    · rw [Fin.prod_univ_succ, Configuration.free_mul] at hfree
      exact absurd (ha (w 0)) (hfree.1 _ (List.mem_cons_self ..))
    · rfl
  rw [exp, expect_tsum, tsum_eq_single 0 fun n hn => by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [expect_smul, hterm, smul_zero]]
  rw [pow_zero, expect_smul, expect_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]

/-- Relabelling the exponential of wires relabels their ends. -/
theorem relabel_exp_sum_wire {T : Type*} [Fintype T] (ρ : S → S) (sg : T → Sign)
    (a b : T → S) :
    relabel ρ (exp (∑ t, single (CfgWires.wireConfiguration (sg t) (a t) (b t)) 1)) =
      exp (∑ t, single (CfgWires.wireConfiguration (sg t) (ρ (a t)) (ρ (b t))) 1) := by
  rw [relabel_exp, relabel_finsetSum]
  simp only [relabel_single_wire]

/-- Relabelling keeps `[ ]`. -/
theorem relabel_one (ρ : S → S) : relabel ρ (1 : CfgSeries S) = 1 :=
  pushforward_one (Configuration.relabel_one ρ)

/-- A finite sum of series supported on a property is supported on it. -/
theorem SupportedOn.finsetSum {P : Configuration S → Prop} {ι : Type*} (s : Finset ι)
    {f : ι → CfgSeries S} (h : ∀ i ∈ s, (f i).SupportedOn P) :
    (∑ i ∈ s, f i).SupportedOn P :=
  Finset.sum_induction f (fun σ => σ.SupportedOn P) (fun _ _ hσ hτ => hσ.add hτ)
    supportedOn_zero h

/-- A wire whose two ends are outside `A` has no literal on `A`. -/
theorem free_wireConfiguration {A : Set S} {s : Sign} {a b : S} (ha : a ∉ A) (hb : b ∉ A) :
    (CfgWires.wireConfiguration s a b).Free A :=
  Configuration.free_iff_heads.2 fun p hp => by
    rcases CfgWires.heads_wireConfiguration.1 hp with rfl | rfl
    exacts [ha, hb]

/-- The exponential of any `σ` with no literal on `A` has no literal on `A`. -/
theorem supportedOn_free_exp {A : Set S} {σ : CfgSeries S}
    (hσ : σ.SupportedOn (Configuration.Free A)) :
    (exp σ).SupportedOn (Configuration.Free A) :=
  SupportedOn.exp (fun _ _ hK hK' => Configuration.free_mul.2 ⟨hK, hK'⟩)
    (Configuration.free_one A) hσ

/-- **The bipartite law on many symbols**: executing the symbols `c a` on the exponential of the
wires from each `x i a` to `c a` beside the exponential of the wires from `c a` to each `b j a`
gives the exponential of the wires from each `x i a` to each `b j a`. -/
theorem expect_exp_sum_sum_wire_mul_exp_sum_sum_wire {α ι κ : Type*} [Fintype α] [Fintype ι]
    [Fintype κ] (sg : α → Sign) {c : α → S} (hc : Function.Injective c) (x : ι → α → S)
    (b : κ → α → S) (hx : ∀ i a a', x i a ≠ c a') (hb : ∀ j a a', b j a ≠ c a') :
    expect (Set.range c)
        (exp (∑ a, ∑ i, single (CfgWires.wireConfiguration (sg a) (x i a) (c a)) 1) *
          exp (∑ a, ∑ j, single (CfgWires.wireConfiguration (sg a) (c a) (b j a)) 1)) =
      exp (∑ a, ∑ i, ∑ j, single (CfgWires.wireConfiguration (sg a) (x i a) (b j a)) 1) := by
  classical
  have key : ∀ U : Finset α, expect (c '' U)
      (exp (∑ a ∈ U, ∑ i, single (CfgWires.wireConfiguration (sg a) (x i a) (c a)) 1) *
        exp (∑ a ∈ U, ∑ j, single (CfgWires.wireConfiguration (sg a) (c a) (b j a)) 1)) =
      exp (∑ a ∈ U, ∑ i, ∑ j,
        single (CfgWires.wireConfiguration (sg a) (x i a) (b j a)) 1) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, Finset.sum_empty, Finset.sum_empty,
        Finset.sum_empty, exp_zero, mul_one, expect_empty]
    | insert a U ha ih =>
      have hfreeU : ∀ {σ : CfgSeries S}, σ =
          exp (∑ a ∈ U, ∑ i, single (CfgWires.wireConfiguration (sg a) (x i a) (c a)) 1) *
            exp (∑ a ∈ U, ∑ j, single (CfgWires.wireConfiguration (sg a) (c a) (b j a)) 1) →
          σ.SupportedOn (Configuration.Free {c a}) := by
        rintro σ rfl
        refine SupportedOn.mul (fun _ _ hK hK' => Configuration.free_mul.2 ⟨hK, hK'⟩)
          (supportedOn_free_exp (SupportedOn.finsetSum _ fun a' ha' =>
            SupportedOn.finsetSum _ fun i _ => supportedOn_single
              (free_wireConfiguration (fun h => hx i a' a h) fun h => ?_) 1))
          (supportedOn_free_exp (SupportedOn.finsetSum _ fun a' ha' =>
            SupportedOn.finsetSum _ fun j _ => supportedOn_single
              (free_wireConfiguration (fun h => ?_) fun h => hb j a' a h) 1))
        · exact ha (hc h ▸ ha')
        · exact ha (hc h ▸ ha')
      have hfreea : (exp (∑ i, ∑ j,
          single (CfgWires.wireConfiguration (sg a) (x i a) (b j a)) 1)).SupportedOn
            (Configuration.Free (c '' U)) :=
        supportedOn_free_exp (SupportedOn.finsetSum _ fun i _ =>
          SupportedOn.finsetSum _ fun j _ => supportedOn_single
            (free_wireConfiguration (A := c '' U) (fun ⟨a', _, h⟩ => hx i a a' h.symm)
              fun ⟨a', _, h⟩ => hb j a a' h.symm) 1)
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, ← expect_expect,
        Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, exp_add, exp_add,
        exp_add]
      have hre : exp (∑ i, single (CfgWires.wireConfiguration (sg a) (x i a) (c a)) 1) *
            exp (∑ a ∈ U, ∑ i, single (CfgWires.wireConfiguration (sg a) (x i a) (c a)) 1) *
          (exp (∑ j, single (CfgWires.wireConfiguration (sg a) (c a) (b j a)) 1) *
            exp (∑ a ∈ U, ∑ j, single (CfgWires.wireConfiguration (sg a) (c a) (b j a)) 1)) =
          (exp (∑ a ∈ U, ∑ i, single (CfgWires.wireConfiguration (sg a) (x i a) (c a)) 1) *
            exp (∑ a ∈ U, ∑ j, single (CfgWires.wireConfiguration (sg a) (c a) (b j a)) 1)) *
          (exp (∑ i, single (CfgWires.wireConfiguration (sg a) (x i a) (c a)) 1) *
            exp (∑ j, single (CfgWires.wireConfiguration (sg a) (c a) (b j a)) 1)) := by
        ring
      rw [hre, expect_mul_of_supportedOn (hfreeU rfl),
        expect_exp_sum_wire_mul_exp_sum_wire (sg a) (fun i => x i a) (fun j => b j a)
          (fun i => hx i a a) (fun j => hb j a a),
        mul_comm, expect_mul_of_supportedOn hfreea, ih, mul_comm]
  have h := key Finset.univ
  rwa [Finset.coe_univ, Set.image_univ] at h

end CfgSeries

end Contraction.AtOne
