import TranscendentalSyntaxMathlib.Width.LargestResiduals
import Mathlib.Tactic.Ring

/-!
# The largest residuals at rank two: the witness

The second half of Theorem "Largest residuals", being placed in Paper IV (Resources) Section 3.4
after Theorem "Polynomial residuals" (RES-018): for `h ≥ 1` and `m ≥ 2h + 1`, a path of
`h(h + 1)/2` balanced flows of rank at most `2`, with arguments of at most `m` nodes and height at
most `h` and with one symbol `c` besides their variables, whose residual has a left argument of
exactly `M(m, h)` nodes (`residual_witness`); the reversed path reaches it in the right argument
(`residual_witness_reversed`). With `residual_nodes_le`, `M(m, h)` is the largest size
(`largest_residuals`). With the remark after the theorem, for all `m ≥ 1` and `h`, the largest
size is `M(m, min(h, ⌊(m - 1)/2⌋))` (`largest_residuals_cap`): the witness at the height
`min(h, ⌊(m - 1)/2⌋)` when it is at least `1`, and the flow `[c, c]` otherwise.

The flows are the paper's: with `P_k(z)` (`atDepth`), which puts `z` at the depth `k`,
`F_k` (`openFlow`), `C_{k,d}` (`hangFlow`, with `d = k + 1 + e`), `J_k` (`closeFlow`) and `Z`
(`lastPath`), taken in the order `F_0, C_{0,1}, …, C_{0,h-2}, J_0, …, F_{h-2}, J_{h-2}, Z`; the
ground terms `X_d` (`hang`) have `a(d) - 1` nodes and height at most `h - d - 1`. Every solution
of the equations of the path sends its first argument to one ground term `U_0` (`top`), computed
from the last flow back to the first (`Matches`), and `|U_0| = 1 + f(0) = M(m, h)`.

Uses, from the core: `ResourcePath.Path` with `first`, `equations`, `allAbsent`, `freshScopes`,
`allRules`, `realizes` and `solves_of_realizes`; `ResourceClosure.principal_exists`,
`cappedRule`, `measure`, `Profile`; `FiniteUnification.Solves`, `Principal`, `solves_cons_iff`;
`ResourceOverlay.nodes`, `holes`, `Linear`, `Disjoint`; `ProtectedFork.height`;
`Term.subst_congr_of_absent`. From this package: `Width/ResidualCounts.lean`,
`Width/PathReversal.lean` and `Width/LargestResiduals.lean`.
-/

namespace Contraction
namespace Residuals

open TranscendentalSyntax ResourceOverlay ResourceClosure ResourcePath ProtectedFork
  FiniteUnification

variable {Symbol : Type*} {m h : ℕ}

/-! ### Paths that a solution must fill in one way -/

/-- `Matches p V`: computed from the last flow back to the first, each flow `[a, b]` has a
substitution `σ` with `a[σ] = V` and `b[σ]` the value of the rest, the variables of `a` occur in
`b`, and the left argument of the last flow is the ground term `V`. -/
def Matches : Path Symbol → Term Symbol → Prop
  | .one a _, V => ∀ ρ : ℕ → Term Symbol, a.subst ρ = V
  | .cons a b p, V => ∃ σ : ℕ → Term Symbol, a.subst σ = V ∧
      (∀ x, ¬ Term.Absent x a → ¬ Term.Absent x b) ∧ Matches p (b.subst σ)

theorem agree_of_subst_eq {ρ σ : ℕ → Term Symbol} :
    ∀ {t : Term Symbol}, t.subst ρ = t.subst σ → ∀ x, ¬ Term.Absent x t → ρ x = σ x
  | .var y, he, x, hx => by
    have hy : y = x := Classical.byContradiction hx
    subst hy
    simpa using he
  | .symbol _, _, _, hx => absurd trivial hx
  | .pair a b, he, x, hx => by
    simp only [Term.subst_pair, Term.pair.injEq] at he
    by_cases ha : Term.Absent x a
    · exact agree_of_subst_eq he.2 x fun hb => hx ⟨ha, hb⟩
    · exact agree_of_subst_eq he.1 x ha

/-- Every solution of the equations of a matched path sends its first argument to `V`. -/
theorem Matches.first_eq :
    ∀ {p : Path Symbol} {V : Term Symbol}, Matches p V →
      ∀ ρ, Solves p.equations ρ → p.first.subst ρ = V
  | .one _ _, _, hm, ρ, _ => hm ρ
  | .cons a b p, _, ⟨σ, ha, hv, hp⟩, ρ, hs => by
    obtain ⟨he, ht⟩ := (solves_cons_iff b p.first p.equations ρ).mp hs
    have hb : b.subst ρ = b.subst σ := he.trans (Matches.first_eq hp ρ ht)
    change a.subst ρ = _
    rw [← ha]
    exact Term.subst_congr_of_absent fun x hx => agree_of_subst_eq hb x (hv x hx)

theorem Matches.realizes :
    ∀ {p : Path Symbol} {V : Term Symbol}, Matches p V → ∃ y, p.realizes V y
  | .one _ b, _, hm => ⟨b.subst Term.var, Term.var, hm _, rfl⟩
  | .cons _ _ _, _, ⟨σ, ha, _, hp⟩ => by
    obtain ⟨y, hy⟩ := Matches.realizes hp
    exact ⟨y, σ, ha, hy⟩

/-- A matched path with fresh scopes has a principal unifier, and every principal unifier sends
its first argument to `V`. -/
theorem Matches.principal {p : Path Symbol} {V : Term Symbol} (hs : p.freshScopes)
    (hm : Matches p V) :
    (∃ μ, Principal p.equations μ) ∧ ∀ μ, Principal p.equations μ → p.first.subst μ = V := by
  obtain ⟨y, hy⟩ := hm.realizes
  obtain ⟨ρ, hρ, -, -⟩ := p.solves_of_realizes hs hy
  exact ⟨principal_exists ⟨ρ, hρ⟩, fun μ hμ => hm.first_eq μ hμ.1⟩

/-! ### Putting flows in front of a path, with fresh variables -/

/-- The number of flows of a path. -/
def flowCount : Path Symbol → ℕ
  | .one _ _ => 1
  | .cons _ _ p => flowCount p + 1

/-- The flow `f y₀ y₁` in front of `p`, with the variables `y₀ = 2n` and `y₁ = 2n + 1`, where `n`
is the number of flows of `p`. -/
def prepend (f : ℕ → ℕ → Term Symbol × Term Symbol) (p : Path Symbol) : Path Symbol :=
  .cons (f (2 * flowCount p) (2 * flowCount p + 1)).1 (f (2 * flowCount p) (2 * flowCount p + 1)).2
    p

/-- The variables of `p` are less than twice its number of flows. -/
def VarsBelow (p : Path Symbol) : Prop := ∀ x, 2 * flowCount p ≤ x → p.allAbsent x

theorem prepend_fresh {f : ℕ → ℕ → Term Symbol × Term Symbol} {p : Path Symbol}
    (hf : ∀ y₀ y₁ x, x ≠ y₀ → x ≠ y₁ → Term.Absent x (f y₀ y₁).1 ∧ Term.Absent x (f y₀ y₁).2)
    (hp : p.freshScopes ∧ VarsBelow p) : (prepend f p).freshScopes ∧ VarsBelow (prepend f p) := by
  refine ⟨⟨fun x hx => hp.2 x ?_, hp.1⟩, fun x hx => ?_⟩
  · apply Classical.byContradiction
    intro hlt
    exact hx (hf _ _ x (by omega) (by omega))
  · change 2 * (flowCount p + 1) ≤ x at hx
    exact ⟨(hf _ _ x (by omega) (by omega)).1, (hf _ _ x (by omega) (by omega)).2,
      hp.2 x (by omega)⟩

theorem prepend_matches {f : ℕ → ℕ → Term Symbol × Term Symbol} {p : Path Symbol}
    {V W : Term Symbol}
    (hf : ∀ y₀ y₁, y₀ ≠ y₁ → ∃ σ : ℕ → Term Symbol,
      (f y₀ y₁).1.subst σ = V ∧ (f y₀ y₁).2.subst σ = W)
    (hv : ∀ y₀ y₁ x, ¬ Term.Absent x (f y₀ y₁).1 → ¬ Term.Absent x (f y₀ y₁).2)
    (hp : Matches p W) : Matches (prepend f p) V := by
  obtain ⟨σ, h₁, h₂⟩ := hf (2 * flowCount p) (2 * flowCount p + 1) (by omega)
  exact ⟨σ, h₁, hv _ _, by rw [h₂]; exact hp⟩

/-! ### The terms of the witness -/

section Terms

variable (c : Symbol)

/-- `P_k(z)`: `z` at the depth `k`, with `P_0(z) = z` and `P_{k+1}(z) = (P_k(z), c)`. -/
def atDepth : ℕ → Term Symbol → Term Symbol
  | 0, z => z
  | k + 1, z => .pair (atDepth k z) (.symbol c)

/-- The ground term `(c, c)`. -/
def cc : Term Symbol := .pair (.symbol c) (.symbol c)

/-- A ground term of height at most `H` with `n` nodes, for odd `n ≤ 2^(H+1) - 1`. -/
def fill : ℕ → ℕ → Term Symbol
  | 0, _ => .symbol c
  | H + 1, n => if n ≤ 1 then .symbol c else
      .pair (fill H (min (n - 2) (2 ^ (H + 1) - 1))) (fill H (n - 1 - min (n - 2) (2 ^ (H + 1) - 1)))

/-- `X_d`: a ground term of height at most `h - d - 1` with `a(d) - 1` nodes. -/
def hang (m h d : ℕ) : Term Symbol := fill c (h - d - 1) (levelGain m h d - 1)

/-- `Ch_d` from `n = h - 1 - d`: `Ch_{h-1} = (c, c)` and `Ch_d = (Ch_{d+1}, X_d)`. -/
def chainAux (m h : ℕ) : ℕ → ℕ → Term Symbol
  | 0, _ => cc c
  | n + 1, d => .pair (chainAux m h n (d + 1)) (hang c m h d)

/-- `Ch_d`: the chain of the terms `X_d, …, X_{h-2}`, closed by `(c, c)`, with `1 + c(d)`
nodes. -/
def chain (m h d : ℕ) : Term Symbol := chainAux c m h (h - 1 - d) d

/-- `U_k` from `n = h - 1 - k`: `U_{h-1} = (c, c)` and `U_k = (Ch_{k+1}, U_{k+1})`. -/
def topAux (m h : ℕ) : ℕ → ℕ → Term Symbol
  | 0, _ => cc c
  | n + 1, k => .pair (chain c m h (k + 1)) (topAux m h n (k + 1))

/-- `U_k`, with `1 + f(k)` nodes; `U_0` is the left argument of the residual of the witness. -/
def top (m h k : ℕ) : Term Symbol := topAux c m h (h - 1 - k) k

/-- `F_k`, with the variables `y₀` and `y₁`: it opens a pair at the depth `k`. -/
def openFlow (k y₀ y₁ : ℕ) : Term Symbol × Term Symbol :=
  (atDepth c k (.pair (.var y₀) (.var y₁)), atDepth c k (.pair (.var y₁) (.var y₀)))

/-- `C_{k,d}` for `d = k + 1 + e`: it hangs `X_d` on the chain below the first component. -/
def hangFlow (m h k e y₀ y₁ : ℕ) : Term Symbol × Term Symbol :=
  (atDepth c k (.pair (.var y₀) (atDepth c e (.pair (.var y₁) (hang c m h (k + 1 + e))))),
    atDepth c k (.pair (.var y₀) (atDepth c (e + 1) (.var y₁))))

/-- `J_k`: it closes the chain with `(c, c)` at the depth `h - 1`. -/
def closeFlow (h k y₀ _y₁ : ℕ) : Term Symbol × Term Symbol :=
  (atDepth c k (.pair (.var y₀) (atDepth c (h - 2 - k) (cc c))), atDepth c (k + 1) (.var y₀))

/-- `Z`, the last flow. -/
def lastPath (h : ℕ) : Path Symbol := .one (atDepth c (h - 1) (cc c)) (.symbol c)

/-- The flows `C_{k,k+1+e}, …, C_{k,k+e+n}` in front of `q`. -/
def hangFlows (m h k : ℕ) : ℕ → ℕ → Path Symbol → Path Symbol
  | _, 0, q => q
  | e, n + 1, q => prepend (hangFlow c m h k e) (hangFlows m h k (e + 1) n q)

/-- The flows `F_k, C_{k,k+1}, …, C_{k,h-2}, J_k` in front of `q`. -/
def block (m h k : ℕ) (q : Path Symbol) : Path Symbol :=
  prepend (openFlow c k) (hangFlows c m h k 0 (h - 2 - k) (prepend (closeFlow c h k) q))

/-- The blocks `k = h - 1 - n, …, h - 2`, then `Z`. -/
def blocks (m h : ℕ) : ℕ → Path Symbol
  | 0 => lastPath c h
  | n + 1 => block c m h (h - 2 - n) (blocks m h n)

/-- The witness path of Theorem "Largest residuals". -/
def witnessPath (m h : ℕ) : Path Symbol := blocks c m h (h - 1)

end Terms

variable {c : Symbol}

/-! ### Facts about the terms -/

theorem ground_facts {t : Term Symbol} (ht : holes t = 0) :
    (∀ x, Term.Absent x t) ∧ Linear t ∧ (∀ σ : ℕ → Term Symbol, t.subst σ = t) ∧
      ∀ (f : ℕ → ℕ → ℕ) d, measure f d t = 0 := by
  induction t with
  | var _ => simp [holes] at ht
  | symbol _ => exact ⟨fun _ => trivial, trivial, fun _ => rfl, fun _ _ => rfl⟩
  | pair a b iha ihb =>
    simp only [holes] at ht
    obtain ⟨a1, a2, a3, a4⟩ := iha (by omega)
    obtain ⟨b1, b2, b3, b4⟩ := ihb (by omega)
    refine ⟨fun x => ⟨a1 x, b1 x⟩, ⟨a2, b2, fun x hx => absurd (a1 x) hx⟩, fun σ => ?_,
      fun f d => ?_⟩
    · rw [Term.subst_pair, a3, b3]
    · simp only [ResourceClosure.measure, a4, b4]

theorem atDepth_subst (k : ℕ) (z : Term Symbol) (σ : ℕ → Term Symbol) :
    (atDepth c k z).subst σ = atDepth c k (z.subst σ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [atDepth, Term.subst_pair, Term.subst_symbol, ih]

theorem nodes_atDepth (k : ℕ) (z : Term Symbol) : nodes (atDepth c k z) = 2 * k + nodes z := by
  induction k with
  | zero => simp [atDepth]
  | succ k ih => simp only [atDepth, nodes, ih]; omega

theorem height_atDepth (k : ℕ) (z : Term Symbol) : height (atDepth c k z) = k + height z := by
  induction k with
  | zero => simp [atDepth]
  | succ k ih => simp only [atDepth, height, ih]; omega

theorem holes_atDepth (k : ℕ) (z : Term Symbol) : holes (atDepth c k z) = holes z := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [atDepth, holes, ih]; omega

theorem measure_atDepth (f : ℕ → ℕ → ℕ) (k d : ℕ) (z : Term Symbol) :
    measure f d (atDepth c k z) = measure f (d + k) z := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    simp only [atDepth, ResourceClosure.measure, ih]
    rw [show d + 1 + k = d + (k + 1) by omega, Nat.add_zero]

theorem absent_atDepth (x k : ℕ) (z : Term Symbol) :
    Term.Absent x (atDepth c k z) ↔ Term.Absent x z := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    change Term.Absent x (atDepth c k z) ∧ True ↔ _
    rw [ih, and_true]

theorem linear_atDepth (k : ℕ) (z : Term Symbol) : Linear (atDepth c k z) ↔ Linear z := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    change Linear (atDepth c k z) ∧ True ∧ ResourceOverlay.Disjoint _ _ ↔ _
    rw [ih]
    exact ⟨fun hl => hl.1, fun hl => ⟨hl, trivial, fun _ _ => trivial⟩⟩

theorem disjoint_var_iff (y : ℕ) (w : Term Symbol) :
    ResourceOverlay.Disjoint (.var y) w ↔ Term.Absent y w := by
  constructor
  · intro hd
    exact hd y fun hy => hy rfl
  · intro hw x hx
    have hxy : y = x := Classical.byContradiction hx
    exact hxy ▸ hw

theorem fill_spec (H n : ℕ) (hn : n % 2 = 1) (hle : n + 1 ≤ 2 ^ (H + 1)) :
    nodes (fill c H n) = n ∧ height (fill c H n) ≤ H ∧ holes (fill c H n) = 0 := by
  induction H generalizing n with
  | zero =>
    have : n = 1 := by simp at hle; omega
    subst this
    exact ⟨rfl, le_rfl, rfl⟩
  | succ H ih =>
    by_cases h1 : n ≤ 1
    · have : n = 1 := by omega
      subst this
      exact ⟨rfl, Nat.zero_le _, rfl⟩
    · have hP : 2 ^ (H + 1 + 1) = 2 * 2 ^ (H + 1) := by rw [pow_succ]; ring
      have hQ : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [pow_succ]; ring
      have hpos := Nat.one_le_two_pow (n := H)
      obtain ⟨n1, k1, e1⟩ := ih (min (n - 2) (2 ^ (H + 1) - 1)) (by omega) (by omega)
      obtain ⟨n2, k2, e2⟩ := ih (n - 1 - min (n - 2) (2 ^ (H + 1) - 1)) (by omega) (by omega)
      have hf : fill c (H + 1) n = .pair (fill c H (min (n - 2) (2 ^ (H + 1) - 1)))
          (fill c H (n - 1 - min (n - 2) (2 ^ (H + 1) - 1))) := by
        simp only [fill, h1, ↓reduceIte]
      rw [hf]
      refine ⟨?_, ?_, ?_⟩
      · simp only [nodes, n1, n2]
        omega
      · simp only [height]
        omega
      · simp only [holes, e1, e2]

theorem largestOdd_mod (hm : 1 ≤ m) : largestOdd m % 2 = 1 := by
  unfold largestOdd
  split <;> omega

/-- `X_d` for `d ≤ h - 2`: `a(d) - 1` nodes, height at most `h - d - 1`, no variables, and the
left argument of `C_{k,d}`, with `2d + 1 + a(d)` nodes, has at most `m` nodes. -/
theorem hang_spec (hm : 2 * h + 1 ≤ m) {d : ℕ} (hd : d + 2 ≤ h) :
    nodes (hang c m h d) + 1 = levelGain m h d ∧ height (hang c m h d) + d + 1 ≤ h ∧
      holes (hang c m h d) = 0 ∧ 2 * d + 1 + levelGain m h d ≤ m := by
  have ho := largestOdd_mod (m := m) (by omega)
  have hle := largestOdd_le m
  have hge := le_largestOdd (show (2 * h + 1) % 2 = 1 by omega) hm
  have hP : 2 ^ (h - d) = 2 * 2 ^ (h - d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hQ : 2 ≤ 2 ^ (h - d - 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ h - d - 1 by omega)
    simpa using this
  have hl : levelGain m h d = min (largestOdd m - 1 - 2 * d) (2 ^ (h - d)) := rfl
  obtain ⟨n1, k1, e1⟩ := fill_spec (c := c) (h - d - 1) (levelGain m h d - 1) (by omega)
    (by rw [show h - d - 1 + 1 = h - d by omega]; omega)
  exact ⟨by unfold hang; omega, by unfold hang; omega, e1, by omega⟩

theorem chain_of_lt {d : ℕ} (hd : d + 1 < h) :
    chain c m h d = .pair (chain c m h (d + 1)) (hang c m h d) := by
  unfold chain
  rw [show h - 1 - d = (h - 1 - (d + 1)) + 1 by omega]
  rfl

theorem chain_of_le {d : ℕ} (hd : h ≤ d + 1) : chain c m h d = cc c := by
  unfold chain
  rw [show h - 1 - d = 0 by omega]
  rfl

theorem top_of_lt {k : ℕ} (hk : k + 1 < h) :
    top c m h k = .pair (chain c m h (k + 1)) (top c m h (k + 1)) := by
  unfold top
  rw [show h - 1 - k = (h - 1 - (k + 1)) + 1 by omega]
  rfl

theorem top_of_le {k : ℕ} (hk : h ≤ k + 1) : top c m h k = cc c := by
  unfold top
  rw [show h - 1 - k = 0 by omega]
  rfl

theorem nodes_chain (hm : 2 * h + 1 ≤ m) {d : ℕ} (hd : d + 1 ≤ h) :
    nodes (chain c m h d) = 1 + oneHoleBound m h d := by
  induction hn : h - 1 - d generalizing d with
  | zero =>
    rw [chain_of_le (by omega), oneHoleBound_of_lt (by omega), oneHoleBound_of_le (by omega)]
    have hge := le_largestOdd (show (2 * h + 1) % 2 = 1 by omega) hm
    have hl : levelGain m h d = min (largestOdd m - 1 - 2 * d) (2 ^ (h - d)) := rfl
    rw [show h - d = 1 by omega] at hl
    simp only [cc, nodes]
    omega
  | succ n ih =>
    rw [chain_of_lt (by omega), oneHoleBound_of_lt (by omega)]
    have h1 := ih (d := d + 1) (by omega) (by omega)
    have h2 := (hang_spec (c := c) hm (d := d) (by omega)).1
    simp only [nodes]
    omega

theorem nodes_top (hm : 2 * h + 1 ≤ m) {k : ℕ} (hk : k + 1 ≤ h) :
    nodes (top c m h k) = 1 + twoHoleBound m h k := by
  induction hn : h - 1 - k generalizing k with
  | zero =>
    rw [top_of_le (by omega), twoHoleBound_of_lt (by omega), oneHoleBound_of_le (by omega),
      twoHoleBound_of_le (by omega)]
    rfl
  | succ n ih =>
    rw [top_of_lt (by omega), twoHoleBound_of_lt (by omega)]
    have h1 := ih (k := k + 1) (by omega) (by omega)
    have h2 := nodes_chain (c := c) hm (d := k + 1) (by omega)
    simp only [nodes]
    omega

theorem holes_fill (H n : ℕ) : holes (fill c H n) = 0 := by
  induction H generalizing n with
  | zero => rfl
  | succ H ih =>
    unfold fill
    split
    · rfl
    · simp only [holes, ih]

theorem holes_hang (d : ℕ) : holes (hang c m h d) = 0 := holes_fill _ _

theorem holes_cc : holes (cc c) = 0 := rfl

/-! ### The flows: variables, values and the rules of the theorem -/

/-- The value of the right argument before `C_{k,k+1+e}`, and of `F_k` after it. -/
def hangValue (c : Symbol) (m h k e : ℕ) : Term Symbol :=
  atDepth c k (.pair (top c m h (k + 1)) (atDepth c e (chain c m h (k + 1 + e))))

theorem openFlow_vars (k y₀ y₁ x : ℕ) (h₀ : x ≠ y₀) (h₁ : x ≠ y₁) :
    Term.Absent x (openFlow c k y₀ y₁).1 ∧ Term.Absent x (openFlow c k y₀ y₁).2 := by
  simp only [openFlow, absent_atDepth]
  exact ⟨⟨Ne.symm h₀, Ne.symm h₁⟩, ⟨Ne.symm h₁, Ne.symm h₀⟩⟩

theorem hangFlow_vars (k e y₀ y₁ x : ℕ) (h₀ : x ≠ y₀) (h₁ : x ≠ y₁) :
    Term.Absent x (hangFlow c m h k e y₀ y₁).1 ∧ Term.Absent x (hangFlow c m h k e y₀ y₁).2 := by
  simp only [hangFlow, absent_atDepth]
  exact ⟨⟨Ne.symm h₀, by rw [absent_atDepth]; exact ⟨Ne.symm h₁, (ground_facts (holes_hang _)).1 x⟩⟩,
    ⟨Ne.symm h₀, by rw [absent_atDepth]; exact Ne.symm h₁⟩⟩

theorem closeFlow_vars (k y₀ y₁ x : ℕ) (h₀ : x ≠ y₀) (_h₁ : x ≠ y₁) :
    Term.Absent x (closeFlow c h k y₀ y₁).1 ∧ Term.Absent x (closeFlow c h k y₀ y₁).2 := by
  simp only [closeFlow, absent_atDepth]
  exact ⟨⟨Ne.symm h₀, by rw [absent_atDepth]; exact (ground_facts holes_cc).1 x⟩, Ne.symm h₀⟩

theorem openFlow_sub (k y₀ y₁ x : ℕ) :
    ¬ Term.Absent x (openFlow c k y₀ y₁).1 → ¬ Term.Absent x (openFlow c k y₀ y₁).2 := by
  simp only [openFlow, absent_atDepth]
  exact fun hx hr => hx ⟨hr.2, hr.1⟩

theorem hangFlow_sub (k e y₀ y₁ x : ℕ) :
    ¬ Term.Absent x (hangFlow c m h k e y₀ y₁).1 → ¬ Term.Absent x (hangFlow c m h k e y₀ y₁).2 := by
  simp only [hangFlow, absent_atDepth]
  intro hx hr
  have h2 : Term.Absent x (Term.var y₁ : Term Symbol) := (absent_atDepth x (e + 1) _).mp hr.2
  exact hx ⟨hr.1, (absent_atDepth x e _).mpr ⟨h2, (ground_facts (holes_hang _)).1 x⟩⟩

theorem closeFlow_sub (k y₀ y₁ x : ℕ) :
    ¬ Term.Absent x (closeFlow c h k y₀ y₁).1 → ¬ Term.Absent x (closeFlow c h k y₀ y₁).2 := by
  simp only [closeFlow, absent_atDepth]
  exact fun hx hr => hx ⟨hr, by rw [absent_atDepth]; exact (ground_facts holes_cc).1 x⟩

theorem openFlow_values {k : ℕ} (hk : k + 2 ≤ h) (y₀ y₁ : ℕ) (hy : y₀ ≠ y₁) :
    ∃ σ : ℕ → Term Symbol, (openFlow c k y₀ y₁).1.subst σ = atDepth c k (top c m h k) ∧
      (openFlow c k y₀ y₁).2.subst σ = hangValue c m h k 0 := by
  refine ⟨fun x => if x = y₀ then chain c m h (k + 1) else top c m h (k + 1), ?_, ?_⟩
  · simp only [openFlow, atDepth_subst, Term.subst_pair, Term.subst_var, ite_true, Ne.symm hy,
      ite_false]
    rw [top_of_lt (k := k) (by omega)]
  · simp only [openFlow, atDepth_subst, Term.subst_pair, Term.subst_var, ite_true, Ne.symm hy,
      ite_false]
    rfl

theorem hangFlow_values {k e : ℕ} (hd : k + 1 + e + 2 ≤ h) (y₀ y₁ : ℕ) (hy : y₀ ≠ y₁) :
    ∃ σ : ℕ → Term Symbol, (hangFlow c m h k e y₀ y₁).1.subst σ = hangValue c m h k e ∧
      (hangFlow c m h k e y₀ y₁).2.subst σ = hangValue c m h k (e + 1) := by
  refine ⟨fun x => if x = y₀ then top c m h (k + 1) else chain c m h (k + 1 + e + 1), ?_, ?_⟩
  · simp only [hangFlow, atDepth_subst, Term.subst_pair, Term.subst_var, ite_true, Ne.symm hy,
      ite_false, (ground_facts (holes_hang _)).2.2.1]
    rw [hangValue, chain_of_lt (d := k + 1 + e) (by omega)]
  · simp only [hangFlow, atDepth_subst, Term.subst_pair, Term.subst_var, ite_true, Ne.symm hy,
      ite_false]
    rfl

theorem closeFlow_values {k : ℕ} (hk : k + 2 ≤ h) (y₀ y₁ : ℕ) :
    ∃ σ : ℕ → Term Symbol, (closeFlow c h k y₀ y₁).1.subst σ = hangValue c m h k (h - 2 - k) ∧
      (closeFlow c h k y₀ y₁).2.subst σ = atDepth c (k + 1) (top c m h (k + 1)) := by
  refine ⟨fun _ => top c m h (k + 1), ?_, ?_⟩
  · simp only [closeFlow, atDepth_subst, Term.subst_pair, Term.subst_var,
      (ground_facts holes_cc).2.2.1]
    rw [hangValue, chain_of_le (d := k + 1 + (h - 2 - k)) (by omega)]
  · simp only [closeFlow, atDepth_subst, Term.subst_var]

theorem openFlow_rule (hm : 2 * h + 1 ≤ m) {k : ℕ} (hk : k + 2 ≤ h) (y₀ y₁ : ℕ)
    (hy : y₀ ≠ y₁) : rankTwoFlow m h (openFlow c k y₀ y₁).1 (openFlow c k y₀ y₁).2 := by
  refine ⟨⟨?_, ?_, fun f => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [openFlow, linear_atDepth]
    exact ⟨trivial, trivial, (disjoint_var_iff _ _).mpr (Ne.symm hy)⟩
  · rw [openFlow, linear_atDepth]
    exact ⟨trivial, trivial, (disjoint_var_iff _ _).mpr hy⟩
  · simp only [openFlow, measure_atDepth, ResourceClosure.measure]
    omega
  all_goals simp only [openFlow, holes_atDepth, nodes_atDepth, height_atDepth, holes, nodes,
    height]
  all_goals omega

theorem hangFlow_rule (hm : 2 * h + 1 ≤ m) {k e : ℕ} (hd : k + 1 + e + 2 ≤ h) (y₀ y₁ : ℕ)
    (hy : y₀ ≠ y₁) :
    rankTwoFlow m h (hangFlow c m h k e y₀ y₁).1 (hangFlow c m h k e y₀ y₁).2 := by
  obtain ⟨hn, hh, hg, hs⟩ := hang_spec (c := c) hm (d := k + 1 + e) (by omega)
  obtain ⟨ga, gl, -, gm⟩ := ground_facts hg
  refine ⟨⟨?_, ?_, fun f => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hangFlow, linear_atDepth]
    refine ⟨trivial, (linear_atDepth _ _).mpr ⟨trivial, gl, (disjoint_var_iff _ _).mpr (ga _)⟩,
      (disjoint_var_iff _ _).mpr ?_⟩
    rw [absent_atDepth]
    exact ⟨Ne.symm hy, ga _⟩
  · rw [hangFlow, linear_atDepth]
    refine ⟨trivial, (linear_atDepth _ _).mpr trivial, (disjoint_var_iff _ _).mpr ?_⟩
    rw [absent_atDepth]
    exact Ne.symm hy
  · simp only [hangFlow, measure_atDepth, ResourceClosure.measure, gm, ← Nat.add_assoc,
      Nat.add_zero]
  all_goals simp only [hangFlow, holes_atDepth, nodes_atDepth, height_atDepth, holes, nodes,
    height, hg]
  all_goals omega

theorem closeFlow_rule (hm : 2 * h + 1 ≤ m) {k : ℕ} (hk : k + 2 ≤ h) (y₀ y₁ : ℕ) :
    rankTwoFlow m h (closeFlow c h k y₀ y₁).1 (closeFlow c h k y₀ y₁).2 := by
  obtain ⟨ga, gl, -, gm⟩ := ground_facts (holes_cc (c := c))
  refine ⟨⟨?_, ?_, fun f => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [closeFlow, linear_atDepth]
    refine ⟨trivial, (linear_atDepth _ _).mpr gl, (disjoint_var_iff _ _).mpr ?_⟩
    rw [absent_atDepth]
    exact ga _
  · rw [closeFlow, linear_atDepth]
    trivial
  · simp only [closeFlow, measure_atDepth, ResourceClosure.measure, gm, ← Nat.add_assoc,
      Nat.add_zero]
  all_goals simp only [closeFlow, cc, holes_atDepth, nodes_atDepth, height_atDepth, holes, nodes,
    height]
  all_goals omega

theorem lastPath_rule (hh : 1 ≤ h) (hm : 2 * h + 1 ≤ m) :
    (lastPath c h).allRules (rankTwoFlow m h) := by
  obtain ⟨-, gl, -, gm⟩ := ground_facts (holes_cc (c := c))
  refine ⟨⟨(linear_atDepth _ _).mpr gl, trivial, fun f => ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [measure_atDepth, gm, ResourceClosure.measure]
  all_goals simp only [cc, holes_atDepth, nodes_atDepth, height_atDepth, holes, nodes, height]
  all_goals omega

/-! ### The path -/

theorem prepend_rules {f : ℕ → ℕ → Term Symbol × Term Symbol} {p : Path Symbol}
    (hf : ∀ y₀ y₁, y₀ ≠ y₁ → rankTwoFlow m h (f y₀ y₁).1 (f y₀ y₁).2)
    (hp : p.allRules (rankTwoFlow m h)) : (prepend f p).allRules (rankTwoFlow m h) :=
  ⟨hf _ _ (by omega), hp⟩

theorem hangFlows_facts (hm : 2 * h + 1 ≤ m) (k : ℕ) :
    ∀ n e (q : Path Symbol), k + 1 + e + n + 1 ≤ h →
      (Matches q (hangValue c m h k (e + n)) → Matches (hangFlows c m h k e n q)
        (hangValue c m h k e)) ∧
      (q.freshScopes ∧ VarsBelow q →
        (hangFlows c m h k e n q).freshScopes ∧ VarsBelow (hangFlows c m h k e n q)) ∧
      (q.allRules (rankTwoFlow m h) → (hangFlows c m h k e n q).allRules (rankTwoFlow m h)) ∧
      flowCount (hangFlows c m h k e n q) = flowCount q + n
  | 0, e, q, _ => ⟨id, id, id, rfl⟩
  | n + 1, e, q, hn => by
    obtain ⟨i1, i2, i3, i4⟩ := hangFlows_facts hm k n (e + 1) q (by omega)
    rw [show e + 1 + n = e + (n + 1) by omega] at i1
    refine ⟨fun hq => prepend_matches (hangFlow_values (by omega)) (hangFlow_sub k e) (i1 hq),
      fun hq => prepend_fresh (hangFlow_vars k e) (i2 hq),
      fun hq => prepend_rules (hangFlow_rule hm (by omega)) (i3 hq), ?_⟩
    change flowCount (hangFlows c m h k (e + 1) n q) + 1 = _
    omega

theorem block_facts (hm : 2 * h + 1 ≤ m) {k : ℕ} (hk : k + 2 ≤ h) (q : Path Symbol) :
    (Matches q (atDepth c (k + 1) (top c m h (k + 1))) →
      Matches (block c m h k q) (atDepth c k (top c m h k))) ∧
    (q.freshScopes ∧ VarsBelow q →
      (block c m h k q).freshScopes ∧ VarsBelow (block c m h k q)) ∧
    (q.allRules (rankTwoFlow m h) → (block c m h k q).allRules (rankTwoFlow m h)) ∧
    flowCount (block c m h k q) = flowCount q + (h - 2 - k) + 2 := by
  obtain ⟨i1, i2, i3, i4⟩ := hangFlows_facts (c := c) hm k (h - 2 - k) 0
    (prepend (closeFlow c h k) q) (by omega)
  rw [Nat.zero_add] at i1
  refine ⟨fun hq => prepend_matches (openFlow_values hk) (openFlow_sub k)
      (i1 (prepend_matches (fun y₀ y₁ _ => closeFlow_values hk y₀ y₁) (closeFlow_sub k) hq)),
    fun hq => prepend_fresh (openFlow_vars k) (i2 (prepend_fresh (closeFlow_vars k) hq)),
    fun hq => prepend_rules (openFlow_rule hm hk)
      (i3 (prepend_rules (fun y₀ y₁ _ => closeFlow_rule hm hk y₀ y₁) hq)), ?_⟩
  change flowCount (hangFlows c m h k 0 (h - 2 - k) (prepend (closeFlow c h k) q)) + 1 = _
  rw [i4]
  change flowCount q + 1 + (h - 2 - k) + 1 = _
  omega

theorem blocks_facts (hh : 1 ≤ h) (hm : 2 * h + 1 ≤ m) :
    ∀ n, n + 1 ≤ h →
      Matches (blocks c m h n) (atDepth c (h - 1 - n) (top c m h (h - 1 - n))) ∧
      (blocks c m h n).freshScopes ∧ VarsBelow (blocks c m h n) ∧
      (blocks c m h n).allRules (rankTwoFlow m h) ∧
      2 * flowCount (blocks c m h n) = (n + 1) * (n + 2)
  | 0, _ => by
    obtain ⟨ga, -, gs, -⟩ := ground_facts (holes_cc (c := c))
    refine ⟨fun ρ => ?_, trivial, fun x _ => ?_, lastPath_rule hh hm, rfl⟩
    · rw [atDepth_subst, gs, top_of_le (by omega)]
      rfl
    · exact ⟨(absent_atDepth _ _ _).mpr (ga x), trivial⟩
  | n + 1, hn => by
    obtain ⟨i1, i2, i3, i4, i5⟩ := blocks_facts hh hm n (by omega)
    obtain ⟨b1, b2, b3, b4⟩ := block_facts (c := c) hm (k := h - 2 - n) (by omega) (blocks c m h n)
    rw [show h - 2 - n + 1 = h - 1 - n by omega] at b1
    rw [show h - 1 - (n + 1) = h - 2 - n by omega]
    refine ⟨b1 i1, (b2 ⟨i2, i3⟩).1, (b2 ⟨i2, i3⟩).2, b3 i4, ?_⟩
    change 2 * flowCount (block c m h (h - 2 - n) (blocks c m h n)) = _
    rw [b4, show h - 2 - (h - 2 - n) = n by omega]
    calc 2 * (flowCount (blocks c m h n) + n + 2)
        = 2 * flowCount (blocks c m h n) + 2 * (n + 2) := by ring
      _ = (n + 1) * (n + 2) + 2 * (n + 2) := by rw [i5]
      _ = (n + 1 + 1) * (n + 1 + 2) := by ring

/-- **Theorem "Largest residuals"**, the witness (being placed in Paper IV (Resources)
Section 3.4 after Theorem "Polynomial residuals" (RES-018)): for `h ≥ 1` and `m ≥ 2h + 1`, the path
`F_0, C_{0,1}, …, C_{0,h-2}, J_0, …, F_{h-2}, J_{h-2}, Z` of `h(h + 1)/2` balanced flows of rank
at most `2`, with arguments of at most `m` nodes and height at most `h` and no shared variables,
has a principal product (Definition 2.4, RES-005), and every principal unifier sends its first
argument to the ground term `U_0` of `M(m, h)` nodes. -/
theorem residual_witness (c : Symbol) (hh : 1 ≤ h) (hm : 2 * h + 1 ≤ m) :
    (witnessPath c m h).freshScopes ∧ (witnessPath c m h).allRules (rankTwoFlow m h) ∧
      2 * flowCount (witnessPath c m h) = h * (h + 1) ∧
      (∃ μ, Principal (witnessPath c m h).equations μ) ∧
      ∀ μ, Principal (witnessPath c m h).equations μ →
        (witnessPath c m h).first.subst μ = top c m h 0 ∧
          nodes ((witnessPath c m h).first.subst μ) = largestResidual m h := by
  unfold witnessPath
  obtain ⟨i1, i2, -, i4, i5⟩ := blocks_facts (c := c) hh hm (h - 1) (by omega)
  rw [show h - 1 - (h - 1) = 0 by omega] at i1
  obtain ⟨hex, hall⟩ := Matches.principal i2 i1
  refine ⟨i2, i4, by rw [i5, show h - 1 + 1 = h by omega,
    show h - 1 + 2 = h + 1 by omega], hex, fun μ hμ => ⟨hall μ hμ, ?_⟩⟩
  rw [hall μ hμ, ← one_add_twoHoleBound_zero]
  exact nodes_top (c := c) hm (by omega)

/-- The reversed witness has a principal product, the same equations having the same principal
unifiers (`principal_reverse_iff`), and every principal unifier gives it a residual whose right
argument has `M(m, h)` nodes. -/
theorem residual_witness_reversed (c : Symbol) (hh : 1 ≤ h) (hm : 2 * h + 1 ≤ m) :
    (reversePath (witnessPath c m h)).freshScopes ∧
      (reversePath (witnessPath c m h)).allRules (rankTwoFlow m h) ∧
      (∃ μ, Principal (reversePath (witnessPath c m h)).equations μ) ∧
      ∀ μ, Principal (reversePath (witnessPath c m h)).equations μ →
        nodes ((reversePath (witnessPath c m h)).last.subst μ) = largestResidual m h := by
  obtain ⟨hs, hp, -, ⟨μ₀, hμ₀⟩, hall⟩ := residual_witness c hh hm
  refine ⟨freshScopes_reverse _ hs, (reversePath _).allRules_mono
    (fun _ _ hr => rankTwoFlow_symm hr) (allRules_reverse _ hp),
    ⟨μ₀, (principal_reverse_iff _ μ₀).mpr hμ₀⟩, fun μ hμ => ?_⟩
  rw [last_reverse]
  exact (hall μ ((principal_reverse_iff _ μ).mp hμ)).2

/-- **Theorem "Largest residuals"** (being placed in Paper IV (Resources) Section 3.4 after
Theorem "Polynomial residuals" (RES-018)): for `h ≥ 1` and `m ≥ 2h + 1`, among the residuals of
the paths of balanced flows of rank at most `2` whose arguments have at most `m` nodes and height
at most `h`, with fresh scopes and a principal product, the largest number of nodes of an
argument is `M(m, h)`, for any type of symbols with at least one symbol `c`. -/
theorem largest_residuals (c : Symbol) (hh : 1 ≤ h) (hm : 2 * h + 1 ≤ m) :
    (∀ p : Path Symbol, p.freshScopes → p.allRules (rankTwoFlow m h) →
      ∀ μ, Principal p.equations μ →
        nodes (p.first.subst μ) ≤ largestResidual m h ∧
          nodes (p.last.subst μ) ≤ largestResidual m h) ∧
    ∃ p : Path Symbol, p.freshScopes ∧ p.allRules (rankTwoFlow m h) ∧
      (∃ μ, Principal p.equations μ) ∧
      ∀ μ, Principal p.equations μ → nodes (p.first.subst μ) = largestResidual m h := by
  obtain ⟨hs, hp, -, hex, hall⟩ := residual_witness c hh hm
  exact ⟨fun p hs hp μ hμ => residual_nodes_le p hs hp hμ,
    witnessPath c m h, hs, hp, hex, fun μ hμ => (hall μ hμ).2⟩

/-- **Theorem "Largest residuals"** with the remark after it (being placed in Paper IV (Resources)
Section 3.4 after Theorem "Polynomial residuals" (RES-018)), for all `m ≥ 1` and `h`: the largest
number of nodes of an argument of a residual is `M(m, min(h, ⌊(m - 1)/2⌋))`; so it is
`M(m, ⌊(m - 1)/2⌋)` for `3 ≤ m < 2h + 1`, and `1` for `m ≤ 2`. Below the height `1` the flow
`[c, c]` alone reaches it. -/
theorem largest_residuals_cap (c : Symbol) (hm : 1 ≤ m) :
    (∀ p : Path Symbol, p.freshScopes → p.allRules (rankTwoFlow m h) →
      ∀ μ, Principal p.equations μ →
        nodes (p.first.subst μ) ≤ largestResidual m (min h ((m - 1) / 2)) ∧
          nodes (p.last.subst μ) ≤ largestResidual m (min h ((m - 1) / 2))) ∧
    ∃ p : Path Symbol, p.freshScopes ∧ p.allRules (rankTwoFlow m h) ∧
      (∃ μ, Principal p.equations μ) ∧
      ∀ μ, Principal p.equations μ →
        nodes (p.first.subst μ) = largestResidual m (min h ((m - 1) / 2)) := by
  refine ⟨fun p hs hp μ hμ => residual_nodes_le_cap p hs hp hμ, ?_⟩
  by_cases hk : 1 ≤ min h ((m - 1) / 2)
  · obtain ⟨hs, hp, -, hex, hall⟩ := residual_witness c (m := m) hk (by omega)
    refine ⟨witnessPath c m (min h ((m - 1) / 2)), hs,
      (witnessPath c m _).allRules_mono (fun a b hr => ?_) hp, hex, fun μ hμ => (hall μ hμ).2⟩
    have h1 := hr.2.2.2.1
    have h2 := hr.2.2.2.2
    exact ⟨hr.1, hr.2.1, hr.2.2.1, by omega, by omega⟩
  · rw [show min h ((m - 1) / 2) = 0 by omega]
    refine ⟨.one (.symbol c) (.symbol c), trivial,
      ⟨⟨trivial, trivial, fun _ => rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
      ⟨Term.var, principal_empty⟩, fun μ _ => ?_⟩
    all_goals simp [largestResidual, holes, nodes, height, Path.first]
    all_goals omega

end Residuals
end Contraction
