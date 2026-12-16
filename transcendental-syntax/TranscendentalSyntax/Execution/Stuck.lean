import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Interactions.Occurrences

/-!
# Stuck clauses

A clause can be *stuck*: it occurs in no interaction that is admissible and complete.

**Theorem** (`not_mem_instances_of_countLiterals_ne`). Let `K` be a clause and `s` a symbol such
that

* `K` has more literals `+s(…)` than literals `−s(…)`, or fewer;
* every clause of the programme with a literal of symbol `s` is `K`;
* each literal of `K` with symbol `s` is required by the completion.

Then no interaction that is admissible on `A` and complete has an instance of `K`. In such an
interaction every occurrence of an `s`-literal is required, hence linked, and only to a
complementary literal: an `s`-literal of the opposite sign. Links are disjoint, so they pair the
occurrences of `+s` with those of `−s`, and the `n ≥ 1` instances of `K` would give
`n · #(+s in K) = n · #(−s in K)`.

For closure the third condition holds once `s` is selected (`not_mem_instances_closed`). For
structural maximality it holds when each `s`-literal of `K` is complementary to a literal of `K`
(`not_mem_instances_maximal`).

The paper's clause `K = [−c(t), +c(t), +c(t), +e(u)]`, with `c ≠ e` and any terms `t` and `u`,
is stuck for both completions, wherever it is the only clause with a literal of symbol `c` and
`c` is selected (`stuckClause_not_mem_instances_closed`, `stuckClause_not_mem_instances_maximal`).

Sources. This is the paper's Lemma 3.3 (`lem:stuck`, item F35): "If K is the only star of Φ with a
ray of colour c, then no saturated ray-injective diagram over Φ contains K", for
`K = [−c, +c, +c, +e]` with every colour selected. The paper's proof counts the `2n` ports `+c`
and the `n` ports `−c` of `n` copies of `K`. Here the clause's terms are arbitrary, the selection
need only contain `c`, and the same count proves the general statement above, for closure as
well as for structural maximality (the paper's saturation, by its Fact 2.10).
-/

namespace TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

namespace Item

/-- The item is a literal with the sign `σ` and the symbol `s`. -/
def isLiteralWith [DecidableEq Symbol] (σ : Sign) (s : Symbol) : Item Symbol → Bool
  | .literal b => decide (b.sign = σ ∧ b.symbol = s)
  | .term _ => false

theorem isLiteralWith_eq_true [DecidableEq Symbol] {σ : Sign} {s : Symbol} {x : Item Symbol} :
    x.isLiteralWith σ s = true ↔ ∃ b, x = .literal b ∧ b.sign = σ ∧ b.symbol = s := by
  cases x <;> simp [isLiteralWith]

end Item

namespace Clause

/-- The number of literals of a clause with the sign `σ` and the symbol `s`. -/
def countLiterals [DecidableEq Symbol] (σ : Sign) (s : Symbol) (K : Clause Symbol) : Nat :=
  K.countP (Item.isLiteralWith σ s)

end Clause

namespace Interaction

section Counting

variable [DecidableEq Symbol] {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
  {K : Clause Symbol} {s : Symbol} {δ : Interaction ι}

private theorem sum_map_ite {α : Type _} (p : α → Bool) (n : Nat) (f : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x = if p x then n else 0) → (l.map f).sum = l.countP p * n
  | [], _ => by simp
  | x :: l, h => by
      rw [List.map_cons, List.sum_cons, List.countP_cons, h x List.mem_cons_self,
        sum_map_ite p n f l fun y hy => h y (List.mem_cons_of_mem x hy), Nat.add_mul]
      cases p x <;> simp [Nat.add_comm]

private theorem countP_clause
    (honly : ∀ (i : ι) (k : Nat) (b : Literal Symbol), (P i)[k]? = some (.literal b) →
      b.symbol = s → P i = K)
    (σ : Sign) (i : ι) :
    (P i).countP (Item.isLiteralWith σ s) = if P i = K then K.countLiterals σ s else 0 := by
  by_cases h : P i = K
  · simp [h, Clause.countLiterals]
  · simp only [h, ↓reduceIte]
    rw [List.countP_eq_zero]
    intro x hx hxtrue
    obtain ⟨b, rfl, -, hbs⟩ := Item.isLiteralWith_eq_true.mp hxtrue
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    exact h (honly i k b hk hbs)

omit [DecidableEq Symbol] in
private theorem countP_occurrences_eq_endpoints (hadm : δ.Admissible P A) (g : Item Symbol → Bool)
    (hlinked : ∀ o, (δ.item P o).any g = true → o ∈ δ.endpoints) :
    (δ.occurrences P).countP (fun o => (δ.item P o).any g) =
      δ.endpoints.countP (fun o => (δ.item P o).any g) := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (occurrences_nodup.sublist List.filter_sublist)
    (hadm.disjoint.sublist List.filter_sublist)]
  intro o
  simp only [List.mem_filter]
  constructor
  · rintro ⟨-, hq⟩
    exact ⟨hlinked o hq, hq⟩
  · rintro ⟨-, hq⟩
    refine ⟨?_, hq⟩
    cases hx : δ.item P o with
    | none => simp [hx] at hq
    | some x => exact mem_occurrences_of_item_eq_some hx

/-- In an admissible interaction, as many linked occurrences hold `+s` literals as hold `−s`
literals: each link joins two complementary literals, of opposite signs and one symbol. -/
private theorem countP_endpoints_balance (hadm : δ.Admissible P A) :
    δ.endpoints.countP (fun o => (δ.item P o).any (Item.isLiteralWith .pos s)) =
      δ.endpoints.countP (fun o => (δ.item P o).any (Item.isLiteralWith .neg s)) := by
  unfold endpoints
  rw [List.countP_flatMap, List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro l hl
  obtain ⟨a, b, ha, hb, -, hsign, hsym, -⟩ := hadm.complementary l hl
  have ha' := literal_eq_some.mp ha
  have hb' := literal_eq_some.mp hb
  simp only [Function.comp_apply, List.countP_cons, List.countP_nil, ha', hb', Option.any_some,
    Item.isLiteralWith]
  rw [← hsym]
  revert hsign
  cases a.sign <;> cases b.sign <;> by_cases hs : a.symbol = s <;> simp [hs]

/-- **Stuck clauses.** A clause whose literals of symbol `s` are unbalanced in sign, which is the
only clause of the programme with literals of symbol `s`, and whose `s`-literals are required,
has no instance in an interaction that is admissible and complete. -/
theorem not_mem_instances_of_countLiterals_ne
    (hcount : K.countLiterals .pos s ≠ K.countLiterals .neg s)
    (honly : ∀ (i : ι) (k : Nat) (b : Literal Symbol), (P i)[k]? = some (.literal b) →
      b.symbol = s → P i = K)
    (hreq : ∀ (k : Nat) (b : Literal Symbol), K[k]? = some (.literal b) → b.symbol = s →
      c.Requires P A b)
    (hadm : δ.Admissible P A) (hcomp : δ.Complete P A c) :
    ∀ i ∈ δ.instances, P i ≠ K := by
  intro i₀ hi₀ hK
  have hlinked : ∀ σ o, (δ.item P o).any (Item.isLiteralWith σ s) = true → o ∈ δ.endpoints := by
    intro σ o hq
    cases hx : δ.item P o with
    | none => simp [hx] at hq
    | some x =>
        rw [hx, Option.any_some] at hq
        obtain ⟨b, rfl, -, hbs⟩ := Item.isLiteralWith_eq_true.mp hq
        obtain ⟨j, -, hjk⟩ := item_eq_some.mp hx
        have hPj := honly j o.pos b hjk hbs
        exact hcomp o b (literal_eq_some.mpr hx) (hreq o.pos b (hPj ▸ hjk) hbs)
  have hT : ∀ σ, (δ.occurrences P).countP (fun o => (δ.item P o).any (Item.isLiteralWith σ s)) =
      δ.instances.countP (fun i => decide (P i = K)) * K.countLiterals σ s := by
    intro σ
    rw [countP_occurrences]
    exact sum_map_ite _ _ _ _ fun i _ => by simpa using countP_clause honly σ i
  have hbal := countP_endpoints_balance (s := s) hadm
  rw [← countP_occurrences_eq_endpoints hadm _ (hlinked .pos),
    ← countP_occurrences_eq_endpoints hadm _ (hlinked .neg), hT, hT] at hbal
  have hN : 0 < δ.instances.countP (fun i => decide (P i = K)) :=
    List.countP_pos_iff.mpr ⟨i₀, hi₀, by simp [hK]⟩
  exact hcount (Nat.eq_of_mul_eq_mul_left hN hbal)

/-- For closure, the `s`-literals are required once `s` is selected. -/
theorem not_mem_instances_closed (hs : A s)
    (hcount : K.countLiterals .pos s ≠ K.countLiterals .neg s)
    (honly : ∀ (i : ι) (k : Nat) (b : Literal Symbol), (P i)[k]? = some (.literal b) →
      b.symbol = s → P i = K)
    (hadm : δ.Admissible P A) (hcomp : δ.Complete P A .closed) :
    ∀ i ∈ δ.instances, P i ≠ K :=
  not_mem_instances_of_countLiterals_ne (A := A) (c := .closed) hcount honly
    (fun _ b _ hb => show A b.symbol from hb ▸ hs) hadm hcomp

/-- For structural maximality, the `s`-literals are required once `s` is selected and each is
complementary to a literal of `K`. -/
theorem not_mem_instances_maximal (hs : A s)
    (hcount : K.countLiterals .pos s ≠ K.countLiterals .neg s)
    (honly : ∀ (i : ι) (k : Nat) (b : Literal Symbol), (P i)[k]? = some (.literal b) →
      b.symbol = s → P i = K)
    (hpartner : ∀ (k : Nat) (b : Literal Symbol), K[k]? = some (.literal b) → b.symbol = s →
      ∃ (k' : Nat) (b' : Literal Symbol), K[k']? = some (.literal b') ∧ b.Complementary b')
    (hadm : δ.Admissible P A) (hcomp : δ.Complete P A .maximal) :
    ∀ i ∈ δ.instances, P i ≠ K := by
  intro i hi hK
  refine not_mem_instances_of_countLiterals_ne hcount honly ?_ hadm hcomp i hi hK
  intro k b hk hb
  obtain ⟨k', b', hk', hbb'⟩ := hpartner k b hk hb
  exact ⟨hb ▸ hs, i, k', b', hK ▸ hk', hbb'⟩

end Counting

section Paper

/-- The paper's stuck clause `[−c(t), +c(t), +c(t), +e(u)]`. -/
def stuckClause (c e : Symbol) (t u : Term Symbol) : Clause Symbol :=
  [.literal ⟨.neg, c, t⟩, .literal ⟨.pos, c, t⟩, .literal ⟨.pos, c, t⟩, .literal ⟨.pos, e, u⟩]

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {c e : Symbol} {t u : Term Symbol}
  {δ : Interaction ι}

theorem stuckClause_countLiterals [DecidableEq Symbol] (hce : c ≠ e) :
    (stuckClause c e t u).countLiterals .pos c = 2 ∧
      (stuckClause c e t u).countLiterals .neg c = 1 := by
  have hec : e ≠ c := fun h => hce h.symm
  simp [stuckClause, Clause.countLiterals, Item.isLiteralWith, hec]

/-- Each literal of symbol `c` of the stuck clause is complementary to another of its literals. -/
theorem stuckClause_partner (hce : c ≠ e) :
    ∀ (k : Nat) (b : Literal Symbol), (stuckClause c e t u)[k]? = some (.literal b) → b.symbol = c →
      ∃ (k' : Nat) (b' : Literal Symbol), (stuckClause c e t u)[k']? = some (.literal b') ∧
        b.Complementary b' := by
  have hneg : Literal.Complementary ⟨.neg, c, t⟩ ⟨.pos, c, t⟩ :=
    ⟨(fun h => nomatch h), rfl, Term.var, Term.var, rfl⟩
  intro k b hk hb
  match k, hk with
  | 0, hk =>
      simp only [stuckClause, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq]
        at hk
      subst hk
      exact ⟨1, _, rfl, hneg⟩
  | 1, hk =>
      simp only [stuckClause, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Item.literal.injEq] at hk
      subst hk
      exact ⟨0, _, rfl, hneg.symm⟩
  | 2, hk =>
      simp only [stuckClause, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Item.literal.injEq] at hk
      subst hk
      exact ⟨0, _, rfl, hneg.symm⟩
  | 3, hk =>
      simp only [stuckClause, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Item.literal.injEq] at hk
      subst hk
      exact absurd hb.symm hce
  | k + 4, hk => simp [stuckClause] at hk

/-- **The paper's Lemma 3.3, for closure.** Where `[−c(t), +c(t), +c(t), +e(u)]` is the only
clause with a literal of symbol `c`, and `c` is selected, no admissible interaction complete for
closure has an instance of it. -/
theorem stuckClause_not_mem_instances_closed (hce : c ≠ e) (hc : A c)
    (honly : ∀ (i : ι) (k : Nat) (b : Literal Symbol), (P i)[k]? = some (.literal b) →
      b.symbol = c → P i = stuckClause c e t u)
    (hadm : δ.Admissible P A) (hcomp : δ.Complete P A .closed) :
    ∀ i ∈ δ.instances, P i ≠ stuckClause c e t u := by
  classical
  have hcount := stuckClause_countLiterals (t := t) (u := u) hce
  exact not_mem_instances_closed hc (by rw [hcount.1, hcount.2]; decide) honly hadm hcomp

/-- **The paper's Lemma 3.3, for structural maximality.** Where `[−c(t), +c(t), +c(t), +e(u)]` is
the only clause with a literal of symbol `c`, and `c` is selected, no admissible interaction
complete for structural maximality has an instance of it. -/
theorem stuckClause_not_mem_instances_maximal (hce : c ≠ e) (hc : A c)
    (honly : ∀ (i : ι) (k : Nat) (b : Literal Symbol), (P i)[k]? = some (.literal b) →
      b.symbol = c → P i = stuckClause c e t u)
    (hadm : δ.Admissible P A) (hcomp : δ.Complete P A .maximal) :
    ∀ i ∈ δ.instances, P i ≠ stuckClause c e t u := by
  classical
  have hcount := stuckClause_countLiterals (t := t) (u := u) hce
  exact not_mem_instances_maximal hc (by rw [hcount.1, hcount.2]; decide) honly
    (stuckClause_partner hce) hadm hcomp

end Paper

end Interaction

end TranscendentalSyntax
