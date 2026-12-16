import TranscendentalSyntax.Terms.UnaryCounterIndexed
import TranscendentalSyntax.Terms.Lists

/-!
# Tagged independent counter tuples

A control state is a rigid symbol, and every coordinate has its own
tail variable.  Tuple notation is the existing nonassociative Term.list.
The local equations are those of `CyclicWord.LocalSolves` (in
`TranscendentalSyntax.Execution.CyclicWord`).
This module proves local adequacy, not interaction classification.
-/

namespace TranscendentalSyntax
namespace CounterTuple

universe u v
variable {Symbol : Type u} {ι : Type v}

open UnaryCounter (Rule wrap charge subst_wrap)

/-- Equality of mapped lists is exactly pointwise equality on their
shared index list; repetitions need not be excluded. -/
private theorem map_eq_iff_on {α : Type v} {β : Type u} (f g : α → β) (xs : List α) :
    xs.map f = xs.map g ↔ ∀ a ∈ xs, f a = g a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    constructor
    · intro h
      have he := List.cons.inj h
      intro k hk
      rcases List.mem_cons.mp hk with hka | hks
      · subst k
        exact he.1
      · exact ih.mp he.2 k hks
    · intro h
      have ha := h a (List.mem_cons_self)
      have ht := ih.mpr (fun k hk => h k (List.mem_cons_of_mem a hk))
      change f a :: xs.map f = g a :: xs.map g
      rw [ha, ht]

/-- A rigid control tag and d coordinate patterns using distinct
variables 0,...,d-1. Values of depth outside that range are ignored. -/
def tagged (c nil q : Symbol) (d : Nat) (depth : Nat → Nat) : Term Symbol :=
  .pair (.symbol q)
    (Term.list nil ((List.range d).map fun k => wrap c (depth k) (.var k)))

/-- All and only the control and coordinate equalities survive the
comparison of two instantiated tagged patterns. -/
theorem tagged_subst_eq_iff (c nil q q' : Symbol) (d : Nat)
    (a b : Nat → Nat) (σ τ : Nat → Term Symbol) :
    (tagged c nil q d a).subst σ = (tagged c nil q' d b).subst τ ↔
      q = q' ∧ ∀ k < d, wrap c (a k) (σ k) = wrap c (b k) (τ k) := by
  simp only [tagged, Term.subst_pair, Term.subst_symbol, Term.subst_list,
    List.map_map, Function.comp_def, subst_wrap, Term.subst_var,
    Term.pair.injEq, Term.symbol.injEq, Term.list_inj, map_eq_iff_on, List.mem_range]

/-- Indexed root patterns of a finite-dimensional counter rule.
The two control tags may differ, but each coordinate preserves its tail. -/
def patterns (c nil : Symbol) (d : Nat) (src dst : ι → Symbol)
    (r : ι → Nat → Rule) (i : ι) : Term Symbol × Term Symbol :=
  (tagged c nil (src i) d (fun k => (r i k).pop),
   tagged c nil (dst i) d (fun k => (r i k).push))

theorem patterns_link_iff (c nil : Symbol) (d : Nat) (src dst : ι → Symbol)
    (r : ι → Nat → Rule) (i l : ι) (σ τ : Nat → Term Symbol) :
    (patterns c nil d src dst r i).2.subst σ =
      (patterns c nil d src dst r l).1.subst τ ↔
    dst i = src l ∧ ∀ k < d,
      wrap c (r i k).push (σ k) = wrap c (r l k).pop (τ k) :=
  tagged_subst_eq_iff c nil (dst i) (src l) d
    (fun k => (r i k).push) (fun k => (r l k).pop) σ τ

/-- Control compatibility retains the original source indices and
includes the last-to-first link. -/
def ControlCompatible (src dst : ι → Symbol) (w : List ι) : Prop :=
  ∀ j < w.length, ∀ i l : ι,
    w[j]? = some i → w[(j + 1) % w.length]? = some l →
      dst i = src l

/-- Exact indexed local adequacy for independent counters with rigid
control states. Each coordinate's unary substitution family can be
chosen separately because its tail index is distinct. -/
theorem indexed_local_iff_control_and_charge (c nil base : Symbol) (d : Nat)
    (src dst : ι → Symbol) (r : ι → Nat → Rule) (w : List ι) (hw : w ≠ []) :
    (∃ σ : Nat → Nat → Term Symbol,
      ∀ j < w.length, ∀ i l : ι,
        w[j]? = some i → w[(j + 1) % w.length]? = some l →
        (patterns c nil d src dst r i).2.subst (σ j) =
          (patterns c nil d src dst r l).1.subst (σ ((j + 1) % w.length))) ↔
      ControlCompatible src dst w ∧
        ∀ k < d, charge (w.map fun i => r i k) = 0 := by
  constructor
  · rintro ⟨σ, hs⟩
    constructor
    · intro j hj i l hi hl
      exact ((patterns_link_iff c nil d src dst r i l _ _).mp
        (hs j hj i l hi hl)).1
    · intro k hk
      apply (UnaryCounter.indexed_local_iff_charge_zero c base
        (fun i => r i k) w hw).mp
      refine ⟨fun j _ => σ j k, ?_⟩
      intro j hj i l hi hl
      have h := ((patterns_link_iff c nil d src dst r i l _ _).mp
        (hs j hj i l hi hl)).2 k hk
      simpa [UnaryCounter.patterns] using h
  · rintro ⟨hc, hb⟩
    classical
    have hex : ∀ k : Nat, ∃ τ : Nat → Nat → Term Symbol, k < d →
        ∀ j < w.length, ∀ i l : ι,
          w[j]? = some i → w[(j + 1) % w.length]? = some l →
          (UnaryCounter.patterns c (r i k)).2.subst (τ j) =
            (UnaryCounter.patterns c (r l k)).1.subst (τ ((j + 1) % w.length)) := by
      intro k
      by_cases hk : k < d
      · obtain ⟨τ, ht⟩ := (UnaryCounter.indexed_local_iff_charge_zero c base
          (fun i => r i k) w hw).mpr (hb k hk)
        exact ⟨τ, fun _ => ht⟩
      · exact ⟨fun _ => Term.var, fun h => False.elim (hk h)⟩
    let σ : Nat → Nat → Term Symbol :=
      fun j k => (Classical.choose (hex k)) j 0
    refine ⟨σ, ?_⟩
    intro j hj i l hi hl
    apply (patterns_link_iff c nil d src dst r i l _ _).mpr
    refine ⟨hc j hj i l hi hl, ?_⟩
    intro k hk
    have h := Classical.choose_spec (hex k) hk j hj i l hi hl
    simpa [UnaryCounter.patterns, σ] using h

end CounterTuple
end TranscendentalSyntax
