import TranscendentalSyntax.Terms.Unification.PrincipalRenaming
import TranscendentalSyntax.Width.Chains.Closure
import TranscendentalSyntax.Width.Chains.Overlay
import TranscendentalSyntaxMathlib.Width.ProgrammeWords

/-!
# Slot forms: cuts, refinement, sink-slot form and the swap

The definitions of Paper IV (Resources) at main 556a49f3, Section 7.10 ("Slots and doubling"),
before Theorem "Slots" (rows 16 and 17 of Theorem 7.12), and the facts on refined flows that the
proof of rows 16 and 17 in `Width/SlotHeights.lean` uses.

* **Cuts with their sinks** (`Cut`, `Cut.IsCut`, `Cut.slots`, `Cut.Symmetric`, `Cut.NoSinks`). A
  cut `F` is the set of the leaves of a finite tree `T_F` in which each node is a leaf or has two
  children. Here the tree is kept with each leaf marked as a sink or not, so that one `Cut` is the
  pair of `F` and a set `Σ ⊆ F` of sinks; addresses are read with `false` for `1` and `true` for
  `2`. A term is cut by `c` (`F`-cut) when it has a pair at every node of the tree that is not a
  leaf; its slots are its subterms at the leaves, left to right, each with the mark of its leaf.
  `F` is symmetric with `Σ` closed under `a ↦ ā` exactly when both halves of the marked tree are
  the same (`Cut.Symmetric`).
* **Refinement** (`wildcard`, `Cut.pattern`, `Cut.refine`, `refineFlow`). A wildcard of a flow is
  a variable with exactly one place in it. Refining the flow at `F` replaces each wildcard at a
  node of `T_F` that is not a leaf by the term that is cut below that node, with new variables,
  all different, as its slots. The new variables are `newVar`: above every variable of the flow,
  and different for different sides and addresses (`addressCode`).
* **Sink-slot form and slot form** (`SinkSlots`, `SinkSlotForm`, `SlotForm`). Once refined, both
  arguments are cut by `c`. At each sink, the slot of the left argument is a variable with one
  place in it, which occurs in the right argument only as slots at sinks. Any two slots of the
  two arguments at leaves that are not sinks are the same term or have no common variable. Slot
  form is sink-slot form with no sinks.
* **The swap and `S'`** (`IsSwap`, `swapFlow`, `sinkSlots_swapFlow`). The swap is
  `[b⁻((y, y')), b⁺((y', y))]`. For the symmetric cut `node c₀ c₀`, `S'` is `[b⁻(U), b⁺(U')]`,
  with a new variable `s_a` at each slot `a` of `U` and `s_ā` at the slot `a` of `U'`, as in the
  proof of Theorem "Slots"(2) (Appendix A.6, "Slots and doubling: rows 16 to 21"). It is in
  sink-slot form.
* **A refined flow stands for its flow** (`Refines`, `refines_refineFlow`, `refines_swap`). Each
  instance of the refined flow is an instance of the flow. The completions at `F` of the two
  arguments of an instance of the flow form an instance of the refined flow (`Cut.complete`
  copies a variable or a symbol at a node of `T_F` that is not a leaf to both children). The same
  holds for `S'` and the swap. So the refined word realizes the completions of every pair that a
  word realizes (`realizes_complete`), and the word realizes every pair that the refined word
  realizes (`realizes_of_refines`). This is the paragraph "Wildcards" of the proof, read on
  realizations: a wildcard meets a term or another wildcard and constrains nothing.

Uses, from the core: `ResourceClosure.countVar`, `ResourceClosure.absent_iff_count_zero`,
`ResourceOverlay.Disjoint`, `Term.subst_congr_of_absent`, `Term.subst_comp`, `Term.subst_id`.
From this package: `Width/ProgrammeWords.lean` (`pathOfWord`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Cuts with their sinks -/

/-- **A cut with its sinks** (Paper IV (Resources) at main 556a49f3, Section 7.10): the tree `T_F`
of a cut `F`, each node a leaf or a node with two children, with each leaf marked as a sink
(`true`) or not (`false`). `F` is the set of its leaves, read as addresses over `{1, 2}` with
`false` for `1` and `true` for `2`, and `Σ` is the set of its marked leaves. -/
inductive Cut where
  /-- A leaf, a sink when marked `true`. -/
  | leaf (sink : Bool) : Cut
  /-- A node with two children. -/
  | node (l r : Cut) : Cut
  deriving DecidableEq, Repr

namespace Cut

/-- The depth of the tree of a cut. -/
def depth : Cut → Nat
  | leaf _ => 0
  | node l r => 1 + max l.depth r.depth

/-- **A symmetric cut with its sinks closed under `a ↦ ā`**: `F = 1F' ∪ 2F'` for a cut `F'`, and
`ā ∈ Σ` for each `a ∈ Σ`, where `ā` is `a` with its first letter exchanged. Both halves of the
tree are then the same marked tree. -/
def Symmetric (c : Cut) : Prop :=
  ∃ c₀ : Cut, c = node c₀ c₀

/-- No leaf is a sink: `Σ = ∅`. -/
def NoSinks : Cut → Prop
  | leaf s => s = false
  | node l r => l.NoSinks ∧ r.NoSinks

/-- **A term cut by `c`** (`F`-cut): a pair at every node of the tree that is not a leaf. -/
def IsCut : Cut → Term Symbol → Prop
  | leaf _, _ => True
  | node l r, .pair a b => l.IsCut a ∧ r.IsCut b
  | node _ _, .var _ => False
  | node _ _, .symbol _ => False

/-- **The slots** of a term at `c`, left to right, each with the mark of its leaf: for a term cut
by `c`, its subterms at the addresses of `F`. -/
def slots : Cut → Term Symbol → List (Bool × Term Symbol)
  | leaf s, t => [(s, t)]
  | node l r, .pair a b => l.slots a ++ r.slots b
  | node _ _, .var _ => []
  | node _ _, .symbol _ => []

/-- **The pattern** of `c` with the variables `g`: the term cut by `c` with the variable `g q` at
the leaf of address `q`. -/
def pattern : Cut → (List Bool → Nat) → Term Symbol
  | leaf _, g => .var (g [])
  | node l r, g => .pair (l.pattern fun q => g (false :: q)) (r.pattern fun q => g (true :: q))

/-- **The completion** of a term at `c`: below each node of the tree that is not a leaf, a
variable or a symbol is copied to both children, so that the result is cut by `c`. -/
def complete : Cut → Term Symbol → Term Symbol
  | leaf _, t => t
  | node l r, .pair a b => .pair (l.complete a) (r.complete b)
  | node l r, .var x => .pair (l.complete (.var x)) (r.complete (.var x))
  | node l r, .symbol s => .pair (l.complete (.symbol s)) (r.complete (.symbol s))

/-- **Refining a term at `c`**, for the wildcards `W` and the new variables `g`: each wildcard at
a node of the tree that is not a leaf is replaced by the pattern of the tree below that node, with
the variable `g q` at the leaf of address `q`; all else is kept. -/
def refine (W : Nat → Bool) : Cut → (List Bool → Nat) → Term Symbol → Term Symbol
  | leaf _, _, t => t
  | node l r, g, .pair a b =>
      .pair (l.refine W (fun q => g (false :: q)) a) (r.refine W (fun q => g (true :: q)) b)
  | node l r, g, .var x => if W x then (node l r).pattern g else .var x
  | node _ _, _, .symbol s => .symbol s

end Cut

/-- The subterm of a term at an address, read through its pairs; the term itself once a variable
or a symbol is reached. -/
def subtermAt : Term Symbol → List Bool → Term Symbol
  | t, [] => t
  | t, b :: q =>
    match t, b with
    | .pair a _, false => subtermAt a q
    | .pair _ a', true => subtermAt a' q
    | .var x, _ => .var x
    | .symbol s, _ => .symbol s

/-- The subterm at the empty address is the term itself. -/
@[simp] theorem subtermAt_nil (t : Term Symbol) : subtermAt t [] = t := by
  cases t <;> rfl

/-- The subterm of a pair at an address that starts with `false`, the paper's `1`, is that of
its left term. -/
@[simp] theorem subtermAt_pair_false (a b : Term Symbol) (q : List Bool) :
    subtermAt (.pair a b) (false :: q) = subtermAt a q := rfl

/-- The subterm of a pair at an address that starts with `true`, the paper's `2`, is that of
its right term. -/
@[simp] theorem subtermAt_pair_true (a b : Term Symbol) (q : List Bool) :
    subtermAt (.pair a b) (true :: q) = subtermAt b q := rfl

/-! ## New variables -/

/-- **A number for each address**, different for different addresses (bijective base two). -/
def addressCode : List Bool → Nat
  | [] => 0
  | false :: q => 2 * addressCode q + 1
  | true :: q => 2 * addressCode q + 2

/-- Different addresses have different numbers. -/
theorem addressCode_injective : ∀ {q q' : List Bool}, addressCode q = addressCode q' → q = q'
  | [], [], _ => rfl
  | [], false :: _, h => by simp only [addressCode] at h; omega
  | [], true :: _, h => by simp only [addressCode] at h; omega
  | false :: _, [], h => by simp only [addressCode] at h; omega
  | true :: _, [], h => by simp only [addressCode] at h; omega
  | false :: q, false :: q', h => by
      simp only [addressCode] at h
      rw [addressCode_injective (q := q) (q' := q') (by omega)]
  | false :: _, true :: _, h => by simp only [addressCode] at h; omega
  | true :: _, false :: _, h => by simp only [addressCode] at h; omega
  | true :: q, true :: q', h => by
      simp only [addressCode] at h
      rw [addressCode_injective (q := q) (q' := q') (by omega)]

/-- The largest variable of a term, `0` when it has none. -/
def maxVar : Term Symbol → Nat
  | .var x => x
  | .symbol _ => 0
  | .pair a b => max (maxVar a) (maxVar b)

/-- Every variable of a term is at most its largest variable. -/
theorem le_maxVar {x : Nat} : ∀ {t : Term Symbol}, ¬ Term.Absent x t → x ≤ maxVar t
  | .var y, h => by
      have hy : y = x := by
        by_contra hne
        exact h hne
      subst hy
      exact Nat.le_refl _
  | .symbol _, h => absurd (show Term.Absent x (.symbol _) from trivial) h
  | .pair a b, h => by
      by_cases ha : Term.Absent x a
      · have hb : ¬ Term.Absent x b := fun hb => h ⟨ha, hb⟩
        exact (le_maxVar hb).trans (Nat.le_max_right _ _)
      · exact (le_maxVar ha).trans (Nat.le_max_left _ _)

/-- **The new variables** of the refinement of the flow `(t, t')`, for the side `s` (`false` for
the left argument) and the address `q`: above every variable of the flow, and different for
different sides and addresses. -/
def newVar (t t' : Term Symbol) (s : Bool) (q : List Bool) : Nat :=
  max (maxVar t) (maxVar t') + 1 + (2 * addressCode q + if s then 1 else 0)

/-- Different sides or addresses give different new variables. -/
theorem newVar_injective {t t' : Term Symbol} {s s' : Bool} {q q' : List Bool}
    (h : newVar t t' s q = newVar t t' s' q') : s = s' ∧ q = q' := by
  unfold newVar at h
  cases s <;> cases s' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨rfl, addressCode_injective (by omega)⟩
  · omega
  · omega
  · exact ⟨rfl, addressCode_injective (by omega)⟩

/-- The new variables are above every variable of the flow. -/
theorem lt_newVar {t t' : Term Symbol} {x : Nat} (hx : ¬ Term.Absent x t ∨ ¬ Term.Absent x t')
    (s : Bool) (q : List Bool) : x < newVar t t' s q := by
  unfold newVar
  rcases hx with hx | hx
  · have := le_maxVar hx
    have := Nat.le_max_left (maxVar t) (maxVar t')
    omega
  · have := le_maxVar hx
    have := Nat.le_max_right (maxVar t) (maxVar t')
    omega

/-- **The wildcards** of the flow `(t, t')`: the variables with exactly one place in it. -/
def wildcard (t t' : Term Symbol) (x : Nat) : Bool :=
  countVar x t + countVar x t' == 1

/-- **Refining a flow at `c`** (Paper IV Section 7.10): each wildcard at a node of `T_F` that is
not a leaf is replaced by the term that is cut below that node, with new variables, all
different, as its slots. -/
def refineFlow (c : Cut) (e : Term Symbol × Term Symbol) : Term Symbol × Term Symbol :=
  (c.refine (wildcard e.1 e.2) (newVar e.1 e.2 false) e.1,
    c.refine (wildcard e.1 e.2) (newVar e.1 e.2 true) e.2)

/-! ## Sink-slot form, slot form and the swap -/

/-- **The conditions of sink-slot form** on a flow `[b⁻(u), b⁺(u')]` whose arguments are already
refined (Paper IV Section 7.10). -/
structure SinkSlots (c : Cut) (u u' : Term Symbol) : Prop where
  /-- The left argument is cut by `c`. -/
  cut_left : c.IsCut u
  /-- The right argument is cut by `c`. -/
  cut_right : c.IsCut u'
  /-- At each sink, the slot of `u` is a variable with one place in `u`, which occurs in `u'` only
  as slots at sinks. -/
  sink : ∀ w, (true, w) ∈ c.slots u → ∃ x, w = .var x ∧ countVar x u = 1 ∧
    ∀ s w', (s, w') ∈ c.slots u' → ¬ Term.Absent x w' → s = true ∧ w' = .var x
  /-- Any two of the slots of `u` and `u'` at leaves that are not sinks are the same term or have
  no common variable. -/
  working : ∀ w₁ w₂, ((false, w₁) ∈ c.slots u ∨ (false, w₁) ∈ c.slots u') →
    ((false, w₂) ∈ c.slots u ∨ (false, w₂) ∈ c.slots u') →
      w₁ = w₂ ∨ ResourceOverlay.Disjoint w₁ w₂

/-- **Sink-slot form** at a cut with its sinks (Paper IV Section 7.10): once refined at the cut,
the flow satisfies the conditions `SinkSlots`. The slots of the right argument at the sinks are
otherwise free. -/
def SinkSlotForm (c : Cut) (e : Term Symbol × Term Symbol) : Prop :=
  SinkSlots c (refineFlow c e).1 (refineFlow c e).2

/-- **Slot form** at a cut (Paper IV Section 7.10): sink-slot form with no sinks. -/
def SlotForm (c : Cut) (e : Term Symbol × Term Symbol) : Prop :=
  c.NoSinks ∧ SinkSlotForm c e

/-- **The swap** `S = [b⁻((y, y')), b⁺((y', y))]`, for two different variables. -/
def IsSwap (e : Term Symbol × Term Symbol) : Prop :=
  ∃ y y' : Nat, y ≠ y' ∧ e = (.pair (.var y) (.var y'), .pair (.var y') (.var y))

/-- The left half of `U` in `S'`: the pattern of `c₀` with even variables. -/
def swapLeft (c₀ : Cut) : Term Symbol :=
  c₀.pattern fun q => 2 * addressCode q

/-- The right half of `U` in `S'`: the pattern of `c₀` with odd variables. -/
def swapRight (c₀ : Cut) : Term Symbol :=
  c₀.pattern fun q => 2 * addressCode q + 1

/-- **The flow `S'`** of the proof of Theorem "Slots"(2), for the symmetric cut `node c₀ c₀`:
`[b⁻(U), b⁺(U')]`, where `U` has a new variable `s_a` at each slot `a` and `U'` has `s_ā` at the
slot `a`, so that `U'` is `U` with its two halves exchanged. -/
def swapFlow (c₀ : Cut) : Term Symbol × Term Symbol :=
  (.pair (swapLeft c₀) (swapRight c₀), .pair (swapRight c₀) (swapLeft c₀))

/-- **`ê` stands for `e` at `c`**: each instance of `ê` is an instance of `e`, and the
completions at `c` of the two arguments of an instance of `e` form an instance of `ê`. -/
def Refines (c : Cut) (e ê : Term Symbol × Term Symbol) : Prop :=
  (∀ ρ : Nat → Term Symbol, ∃ ρ' : Nat → Term Symbol,
    ê.1.subst ρ' = c.complete (e.1.subst ρ) ∧ ê.2.subst ρ' = c.complete (e.2.subst ρ)) ∧
  ∀ ρ' : Nat → Term Symbol, ∃ ρ : Nat → Term Symbol,
    e.1.subst ρ = ê.1.subst ρ' ∧ e.2.subst ρ = ê.2.subst ρ'

/-! ## Cuts, slots and patterns -/

namespace Cut

/-- A completion is cut. -/
theorem isCut_complete : ∀ (c : Cut) (t : Term Symbol), c.IsCut (c.complete t)
  | leaf _, _ => trivial
  | node l r, .pair a b => ⟨isCut_complete l a, isCut_complete r b⟩
  | node l r, .var _ => ⟨isCut_complete l _, isCut_complete r _⟩
  | node l r, .symbol _ => ⟨isCut_complete l _, isCut_complete r _⟩

/-- A pattern is cut. -/
theorem isCut_pattern : ∀ (c : Cut) (g : List Bool → Nat), c.IsCut (c.pattern g : Term Symbol)
  | leaf _, _ => trivial
  | node l r, _ => ⟨isCut_pattern l _, isCut_pattern r _⟩

/-- A cut term is the pattern with its slots in place of the variables. -/
theorem pattern_subst : ∀ (c : Cut) (g : List Bool → Nat) (σ : Nat → Term Symbol)
    (T : Term Symbol), c.IsCut T → (∀ q, σ (g q) = subtermAt T q) → (c.pattern g).subst σ = T
  | leaf _, _, _, _, _, h => (h []).trans (subtermAt_nil _)
  | node l r, g, σ, .pair A B, hT, h => by
      have hl := pattern_subst l (fun q => g (false :: q)) σ A hT.1 fun q => h (false :: q)
      have hr := pattern_subst r (fun q => g (true :: q)) σ B hT.2 fun q => h (true :: q)
      simp only [pattern, Term.subst_pair, hl, hr]
  | node _ _, _, _, .var _, hT, _ => hT.elim
  | node _ _, _, _, .symbol _, hT, _ => hT.elim

/-- A slot is a part of the term. -/
theorem not_absent_of_mem_slots {y : Nat} : ∀ {c : Cut} {t w : Term Symbol} {s : Bool},
    (s, w) ∈ c.slots t → ¬ Term.Absent y w → ¬ Term.Absent y t
  | leaf _, t, w, s, h, hy => by
      simp only [slots, List.mem_singleton, Prod.mk.injEq] at h
      rw [h.2] at hy
      exact hy
  | node l r, .pair a b, w, s, h, hy => by
      simp only [slots, List.mem_append] at h
      rcases h with h | h
      · exact fun hab => not_absent_of_mem_slots h hy hab.1
      · exact fun hab => not_absent_of_mem_slots h hy hab.2
  | node _ _, .var _, _, _, h, _ => by simp [slots] at h
  | node _ _, .symbol _, _, _, h, _ => by simp [slots] at h

/-- Every variable of a cut term lies in one of its slots. -/
theorem exists_slot_of_not_absent {y : Nat} : ∀ {c : Cut} {t : Term Symbol}, c.IsCut t →
    ¬ Term.Absent y t → ∃ s w, (s, w) ∈ c.slots t ∧ ¬ Term.Absent y w
  | leaf s, t, _, hy => ⟨s, t, List.mem_singleton_self _, hy⟩
  | node l r, .pair a b, hc, hy => by
      by_cases ha : Term.Absent y a
      · have hb : ¬ Term.Absent y b := fun hb => hy ⟨ha, hb⟩
        obtain ⟨s, w, hw, hyw⟩ := exists_slot_of_not_absent hc.2 hb
        exact ⟨s, w, List.mem_append_right _ hw, hyw⟩
      · obtain ⟨s, w, hw, hyw⟩ := exists_slot_of_not_absent hc.1 ha
        exact ⟨s, w, List.mem_append_left _ hw, hyw⟩
  | node _ _, .var _, hc, _ => hc.elim
  | node _ _, .symbol _, hc, _ => hc.elim

/-- Every slot of a pattern is one of its variables. -/
theorem exists_of_mem_slots_pattern : ∀ {c : Cut} {g : List Bool → Nat} {s : Bool}
    {w : Term Symbol}, (s, w) ∈ c.slots (c.pattern g) → ∃ q, w = .var (g q)
  | leaf _, g, s, w, h => by
      simp only [pattern, slots, List.mem_singleton, Prod.mk.injEq] at h
      exact ⟨[], h.2⟩
  | node l r, g, s, w, h => by
      simp only [pattern, slots, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨q, hq⟩ := exists_of_mem_slots_pattern h
        exact ⟨false :: q, hq⟩
      · obtain ⟨q, hq⟩ := exists_of_mem_slots_pattern h
        exact ⟨true :: q, hq⟩

/-- A variable that `g` does not give does not occur in the pattern. -/
theorem countVar_pattern_eq_zero {x : Nat} : ∀ {c : Cut} {g : List Bool → Nat},
    (∀ q, g q ≠ x) → countVar x (c.pattern g : Term Symbol) = 0
  | leaf _, g, h => by
      simp only [pattern, countVar]
      exact ite_eq_right (Ne.symm (h []))
  | node l r, g, h => by
      simp only [pattern, countVar]
      rw [countVar_pattern_eq_zero fun q => h (false :: q),
        countVar_pattern_eq_zero fun q => h (true :: q)]

/-- With different variables at different addresses, each variable occurs at most once in the
pattern. -/
theorem countVar_pattern_le {x : Nat} : ∀ {c : Cut} {g : List Bool → Nat},
    Function.Injective g → countVar x (c.pattern g : Term Symbol) ≤ 1
  | leaf _, g, _ => by
      simp only [pattern, countVar]
      split <;> omega
  | node l r, g, hg => by
      have hgl : Function.Injective fun q => g (false :: q) :=
        fun q q' h => List.cons_injective (hg h)
      have hgr : Function.Injective fun q => g (true :: q) :=
        fun q q' h => List.cons_injective (hg h)
      simp only [pattern, countVar]
      by_cases hx : ∃ q, g (false :: q) = x
      · obtain ⟨q, hq⟩ := hx
        have h0 : countVar x (r.pattern fun q => g (true :: q) : Term Symbol) = 0 :=
          countVar_pattern_eq_zero fun q' hq' => by
            have := hg (hq'.trans hq.symm)
            simp at this
        rw [h0]
        exact countVar_pattern_le hgl
      · have h0 : countVar x (l.pattern fun q => g (false :: q) : Term Symbol) = 0 :=
          countVar_pattern_eq_zero fun q hq => hx ⟨q, hq⟩
        rw [h0, Nat.zero_add]
        exact countVar_pattern_le hgr

/-- With different variables at different addresses, the variable of a slot of the pattern fixes
the mark of its leaf. -/
theorem mark_eq_of_pattern {x : Nat} : ∀ {c : Cut} {g : List Bool → Nat} {s s' : Bool},
    Function.Injective g → (s, (.var x : Term Symbol)) ∈ c.slots (c.pattern g) →
      (s', (.var x : Term Symbol)) ∈ c.slots (c.pattern g) → s = s'
  | leaf _, g, s, s', _, h, h' => by
      simp only [pattern, slots, List.mem_singleton, Prod.mk.injEq] at h h'
      rw [h.1, h'.1]
  | node l r, g, s, s', hg, h, h' => by
      have hgl : Function.Injective fun q => g (false :: q) :=
        fun q q' h => List.cons_injective (hg h)
      have hgr : Function.Injective fun q => g (true :: q) :=
        fun q q' h => List.cons_injective (hg h)
      simp only [pattern, slots, List.mem_append] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact mark_eq_of_pattern hgl h h'
      · obtain ⟨q, hq⟩ := exists_of_mem_slots_pattern h
        obtain ⟨q', hq'⟩ := exists_of_mem_slots_pattern h'
        have := hg ((Term.var.inj hq).symm.trans (Term.var.inj hq'))
        simp at this
      · obtain ⟨q, hq⟩ := exists_of_mem_slots_pattern h
        obtain ⟨q', hq'⟩ := exists_of_mem_slots_pattern h'
        have := hg ((Term.var.inj hq).symm.trans (Term.var.inj hq'))
        simp at this
      · exact mark_eq_of_pattern hgr h h'

/-! ## Refinement -/

/-- **The completion of an instance is an instance of the refinement**: if the refinement of `t`
at `c` is cut, then under a substitution that agrees with `ρ` on the variables of `t` and sends
each new variable `g q` to the subterm at `q` of the completion of `t[ρ]`, the refinement is that
completion. -/
theorem refine_subst_complete (W : Nat → Bool) : ∀ (c : Cut) (g : List Bool → Nat)
    (t : Term Symbol) (ρ ρ' : Nat → Term Symbol), c.IsCut (c.refine W g t) →
    (∀ x, ¬ Term.Absent x t → ρ' x = ρ x) →
    (∀ q, ρ' (g q) = subtermAt (c.complete (t.subst ρ)) q) →
    (c.refine W g t).subst ρ' = c.complete (t.subst ρ)
  | leaf _, _, _, _, _, _, hv, _ => Term.subst_congr_of_absent hv
  | node l r, g, .pair a b, ρ, ρ', hc, hv, hg => by
      have hl := refine_subst_complete W l (fun q => g (false :: q)) a ρ ρ' hc.1
        (fun x hx => hv x fun h => hx h.1) fun q => hg (false :: q)
      have hr := refine_subst_complete W r (fun q => g (true :: q)) b ρ ρ' hc.2
        (fun x hx => hv x fun h => hx h.2) fun q => hg (true :: q)
      simp only [refine, Term.subst_pair, complete, hl, hr]
  | node l r, g, .var x, ρ, ρ', hc, _, hg => by
      cases hW : W x with
      | false => simp [refine, hW, IsCut] at hc
      | true =>
        simp only [refine, hW, ↓reduceIte]
        exact pattern_subst (node l r) g ρ' _ (isCut_complete _ _) hg
  | node _ _, _, .symbol _, _, _, hc, _, _ => hc.elim

/-- **The refinement is an instance**: when each wildcard occurs at most once in `t`, the
refinement of `t` is `t` under a substitution that moves only wildcards of `t`. -/
theorem refine_eq_subst (W : Nat → Bool) : ∀ (c : Cut) (g : List Bool → Nat) (t : Term Symbol),
    (∀ y, W y = true → countVar y t ≤ 1) → ∃ σ : Nat → Term Symbol,
      c.refine W g t = t.subst σ ∧ ∀ y, σ y ≠ .var y → W y = true ∧ ¬ Term.Absent y t
  | leaf _, _, t, _ => ⟨Term.var, (Term.subst_id t).symm, fun _ h => absurd rfl h⟩
  | node l r, g, .pair a b, hW => by
      classical
      obtain ⟨σa, ha, hsa⟩ := refine_eq_subst W l (fun q => g (false :: q)) a fun y hy =>
        (Nat.le_add_right _ _).trans (hW y hy)
      obtain ⟨σb, hb, hsb⟩ := refine_eq_subst W r (fun q => g (true :: q)) b fun y hy =>
        (Nat.le_add_left _ _).trans (hW y hy)
      have hboth : ∀ y, W y = true → ¬ Term.Absent y a → Term.Absent y b := by
        intro y hy hya
        by_contra hyb
        have h2 := hW y hy
        have ca : countVar y a ≠ 0 := fun h => hya ((absent_iff_count_zero y a).mpr h)
        have cb : countVar y b ≠ 0 := fun h => hyb ((absent_iff_count_zero y b).mpr h)
        simp only [countVar] at h2
        omega
      refine ⟨fun y => if W y = true ∧ ¬ Term.Absent y a then σa y else σb y, ?_, ?_⟩
      · have e₁ : a.subst σa = a.subst fun y => if W y = true ∧ ¬ Term.Absent y a then σa y
            else σb y := by
          refine Term.subst_congr_of_absent fun y hy => ?_
          by_cases hy' : W y = true
          · simp [hy', hy]
          · have h1 : σa y = .var y := by
              by_contra h
              exact hy' (hsa y h).1
            have h2 : σb y = .var y := by
              by_contra h
              exact hy' (hsb y h).1
            simp [hy', h1, h2]
        have e₂ : b.subst σb = b.subst fun y => if W y = true ∧ ¬ Term.Absent y a then σa y
            else σb y := by
          refine Term.subst_congr_of_absent fun y hy => ?_
          have hn : ¬ (W y = true ∧ ¬ Term.Absent y a) := fun h => hy (hboth y h.1 h.2)
          simp only [hn, ↓reduceIte]
        simp only [refine, Term.subst_pair, ha, hb, e₁, e₂]
      · intro y hy
        by_cases hc : W y = true ∧ ¬ Term.Absent y a
        · exact ⟨hc.1, fun hab => hc.2 hab.1⟩
        · simp only [hc, ↓reduceIte] at hy
          obtain ⟨hy₁, hy₂⟩ := hsb y hy
          exact ⟨hy₁, fun hab => hy₂ hab.2⟩
  | node l r, g, .var x, _ => by
      classical
      cases hW : W x with
      | false =>
        refine ⟨Term.var, ?_, fun _ h => absurd rfl h⟩
        simp [refine, hW]
      | true =>
        refine ⟨fun y => if y = x then (node l r).pattern g else .var y, ?_, ?_⟩
        · simp [refine, hW]
        · intro y hy
          by_cases hyx : y = x
          · subst hyx
            exact ⟨hW, fun h => h rfl⟩
          · simp [hyx] at hy
  | node _ _, _, .symbol s, _ => ⟨Term.var, rfl, fun _ h => absurd rfl h⟩

end Cut

/-! ## A refined flow stands for its flow -/

/-- **A flow in sink-slot form is stood for by its refinement** (Paper IV, proof of Theorem
"Slots", paragraph "Wildcards"): the refinement is an instance of the flow, and the completions of
an instance of the flow form an instance of the refinement. -/
theorem refines_refineFlow {c : Cut} {e : Term Symbol × Term Symbol} (h : SinkSlotForm c e) :
    Refines c e (refineFlow c e) := by
  classical
  obtain ⟨t, t'⟩ := e
  constructor
  · intro ρ
    let ρ' : Nat → Term Symbol := fun y =>
      if hy : ∃ p : Bool × List Bool, newVar t t' p.1 p.2 = y then
        subtermAt (c.complete ((if hy.choose.1 then t' else t).subst ρ)) hy.choose.2
      else ρ y
    have hnew : ∀ s q, ρ' (newVar t t' s q) =
        subtermAt (c.complete ((if s then t' else t).subst ρ)) q := by
      intro s q
      have hy : ∃ p : Bool × List Bool, newVar t t' p.1 p.2 = newVar t t' s q := ⟨(s, q), rfl⟩
      obtain ⟨h1, h2⟩ := newVar_injective hy.choose_spec
      simp only [ρ', dite_eq_left hy, h1, h2]
    have hold : ∀ x, (¬ Term.Absent x t ∨ ¬ Term.Absent x t') → ρ' x = ρ x := by
      intro x hx
      have hn : ¬ ∃ p : Bool × List Bool, newVar t t' p.1 p.2 = x := by
        rintro ⟨p, hp⟩
        have := lt_newVar hx p.1 p.2
        omega
      simp only [ρ', dite_eq_right hn]
    refine ⟨ρ', ?_, ?_⟩
    · exact Cut.refine_subst_complete _ c _ t ρ ρ' h.cut_left (fun x hx => hold x (Or.inl hx))
        fun q => hnew false q
    · exact Cut.refine_subst_complete _ c _ t' ρ ρ' h.cut_right (fun x hx => hold x (Or.inr hx))
        fun q => hnew true q
  · intro ρ'
    have hW : ∀ y, wildcard t t' y = true → countVar y t + countVar y t' = 1 := fun y hy => by
      simpa [wildcard] using hy
    obtain ⟨σ₁, h₁, hs₁⟩ := Cut.refine_eq_subst (wildcard t t') c (newVar t t' false) t
      fun y hy => by have := hW y hy; omega
    obtain ⟨σ₂, h₂, hs₂⟩ := Cut.refine_eq_subst (wildcard t t') c (newVar t t' true) t'
      fun y hy => by have := hW y hy; omega
    let σ : Nat → Term Symbol := fun y =>
      if wildcard t t' y = true ∧ ¬ Term.Absent y t then σ₁ y else σ₂ y
    have e₁ : t.subst σ = t.subst σ₁ := by
      refine Term.subst_congr_of_absent fun y hy => ?_
      by_cases hy' : wildcard t t' y = true
      · simp [σ, hy', hy]
      · have h1 : σ₁ y = .var y := by
          by_contra h
          exact hy' (hs₁ y h).1
        have h2 : σ₂ y = .var y := by
          by_contra h
          exact hy' (hs₂ y h).1
        simp [σ, hy', h1, h2]
    have e₂ : t'.subst σ = t'.subst σ₂ := by
      refine Term.subst_congr_of_absent fun y hy => ?_
      have hn : ¬ (wildcard t t' y = true ∧ ¬ Term.Absent y t) := by
        rintro ⟨hw, hyt⟩
        have h2 := hW y hw
        have ca : countVar y t ≠ 0 := fun h => hyt ((absent_iff_count_zero y t).mpr h)
        have cb : countVar y t' ≠ 0 := fun h => hy ((absent_iff_count_zero y t').mpr h)
        omega
      simp only [σ, hn, ↓reduceIte]
    refine ⟨fun y => (σ y).subst ρ', ?_, ?_⟩
    · show t.subst _ = (c.refine (wildcard t t') (newVar t t' false) t).subst ρ'
      rw [h₁, ← e₁, Term.subst_comp]
    · show t'.subst _ = (c.refine (wildcard t t') (newVar t t' true) t').subst ρ'
      rw [h₂, ← e₂, Term.subst_comp]

/-- Different addresses give different even numbers. -/
theorem even_addressCode_injective : Function.Injective fun q : List Bool => 2 * addressCode q :=
  fun q q' h => addressCode_injective (by simp only at h; omega)

/-- Different addresses give different odd numbers. -/
theorem odd_addressCode_injective :
    Function.Injective fun q : List Bool => 2 * addressCode q + 1 :=
  fun q q' h => addressCode_injective (by simp only at h; omega)

/-- **The swap is stood for by `S'`** (Paper IV, proof of Theorem "Slots"(2)) at the symmetric cut
`node c₀ c₀`: an instance of `S'` exchanges the halves of a cut term, as the swap does, and the
completions of an instance of the swap form an instance of `S'`. -/
theorem refines_swap {c₀ : Cut} {e : Term Symbol × Term Symbol} (h : IsSwap e) :
    Refines (.node c₀ c₀) e (swapFlow c₀) := by
  classical
  obtain ⟨y, y', hne, rfl⟩ := h
  constructor
  · intro ρ
    let T₁ : Term Symbol := c₀.complete (ρ y)
    let T₂ : Term Symbol := c₀.complete (ρ y')
    let ρ' : Nat → Term Symbol := fun z =>
      if hz : ∃ q, 2 * addressCode q = z then subtermAt T₁ hz.choose
      else if hz' : ∃ q, 2 * addressCode q + 1 = z then subtermAt T₂ hz'.choose else .var z
    have h₁ : (swapLeft c₀ : Term Symbol).subst ρ' = T₁ :=
      Cut.pattern_subst c₀ _ ρ' T₁ (Cut.isCut_complete _ _) fun q => by
        have hz : ∃ q', 2 * addressCode q' = 2 * addressCode q := ⟨q, rfl⟩
        have hq := even_addressCode_injective hz.choose_spec
        simp only [ρ', dite_eq_left hz, hq]
    have h₂ : (swapRight c₀ : Term Symbol).subst ρ' = T₂ :=
      Cut.pattern_subst c₀ _ ρ' T₂ (Cut.isCut_complete _ _) fun q => by
        have hz : ¬ ∃ q', 2 * addressCode q' = 2 * addressCode q + 1 := by
          rintro ⟨q', hq'⟩
          omega
        have hz' : ∃ q', 2 * addressCode q' + 1 = 2 * addressCode q + 1 := ⟨q, rfl⟩
        have hq := odd_addressCode_injective hz'.choose_spec
        simp only [ρ', dite_eq_right hz, dite_eq_left hz', hq]
    refine ⟨ρ', ?_, ?_⟩
    · simp only [swapFlow, Term.subst_pair, Term.subst_var, Cut.complete, h₁, h₂, T₁, T₂]
    · simp only [swapFlow, Term.subst_pair, Term.subst_var, Cut.complete, h₁, h₂, T₁, T₂]
  · intro ρ'
    refine ⟨fun z => if z = y then (swapLeft c₀).subst ρ' else if z = y' then
      (swapRight c₀).subst ρ' else .var z, ?_, ?_⟩
    · simp [swapFlow, Ne.symm hne]
    · simp [swapFlow, Ne.symm hne]

/-- **`S'` is in sink-slot form** (Paper IV, proof of Theorem "Slots"(2)) at the symmetric cut
`node c₀ c₀` with its sinks: `s_a` has its other place at the slot `ā`, a sink when `a` is, and
all the slots are variables. -/
theorem sinkSlots_swapFlow (c₀ : Cut) :
    SinkSlots (.node c₀ c₀) (swapFlow c₀ : Term Symbol × Term Symbol).1 (swapFlow c₀).2 := by
  have hvar : ∀ {s : Bool} {w : Term Symbol}, ((s, w) ∈ c₀.slots (swapLeft c₀) ∨
      (s, w) ∈ c₀.slots (swapRight c₀)) → ∃ z, w = .var z := by
    intro s w h
    rcases h with h | h
    · obtain ⟨q, hq⟩ := Cut.exists_of_mem_slots_pattern h
      exact ⟨_, hq⟩
    · obtain ⟨q, hq⟩ := Cut.exists_of_mem_slots_pattern h
      exact ⟨_, hq⟩
  refine ⟨⟨Cut.isCut_pattern _ _, Cut.isCut_pattern _ _⟩,
    ⟨Cut.isCut_pattern _ _, Cut.isCut_pattern _ _⟩, ?_, ?_⟩
  · intro w hw
    simp only [swapFlow, Cut.slots, List.mem_append] at hw ⊢
    rcases hw with hw | hw
    · obtain ⟨q, rfl⟩ := Cut.exists_of_mem_slots_pattern hw
      refine ⟨_, rfl, ?_, ?_⟩
      · have h1 : countVar (2 * addressCode q) (swapLeft c₀ : Term Symbol) ≠ 0 := fun h =>
          Cut.not_absent_of_mem_slots hw (fun h' => h' rfl)
            ((absent_iff_count_zero _ _).mpr h)
        have h2 : countVar (2 * addressCode q) (swapLeft c₀ : Term Symbol) ≤ 1 :=
          Cut.countVar_pattern_le even_addressCode_injective
        have h3 : countVar (2 * addressCode q) (swapRight c₀ : Term Symbol) = 0 :=
          Cut.countVar_pattern_eq_zero fun q' => by omega
        simp only [countVar]
        omega
      · intro s w' hw' hx
        rcases hw' with hw' | hw'
        · obtain ⟨q', hq'⟩ := Cut.exists_of_mem_slots_pattern hw'
          have hq'' : w' = .var (2 * addressCode q' + 1) := hq'
          rw [hq''] at hx
          exact absurd (show 2 * addressCode q' + 1 ≠ 2 * addressCode q by omega) hx
        · obtain ⟨q', hq'⟩ := Cut.exists_of_mem_slots_pattern hw'
          have hq'' : w' = .var (2 * addressCode q') := hq'
          have hz : 2 * addressCode q' = 2 * addressCode q := by
            by_contra hne
            apply hx
            rw [hq'']
            exact hne
          have hw'' : w' = .var (2 * addressCode q) := by rw [hq'', hz]
          subst hw''
          exact ⟨Cut.mark_eq_of_pattern even_addressCode_injective hw' hw, rfl⟩
    · obtain ⟨q, rfl⟩ := Cut.exists_of_mem_slots_pattern hw
      refine ⟨_, rfl, ?_, ?_⟩
      · have h1 : countVar (2 * addressCode q + 1) (swapRight c₀ : Term Symbol) ≠ 0 := fun h =>
          Cut.not_absent_of_mem_slots hw (fun h' => h' rfl)
            ((absent_iff_count_zero _ _).mpr h)
        have h2 : countVar (2 * addressCode q + 1) (swapRight c₀ : Term Symbol) ≤ 1 :=
          Cut.countVar_pattern_le odd_addressCode_injective
        have h3 : countVar (2 * addressCode q + 1) (swapLeft c₀ : Term Symbol) = 0 :=
          Cut.countVar_pattern_eq_zero fun q' => by omega
        simp only [countVar]
        omega
      · intro s w' hw' hx
        rcases hw' with hw' | hw'
        · obtain ⟨q', hq'⟩ := Cut.exists_of_mem_slots_pattern hw'
          have hq'' : w' = .var (2 * addressCode q' + 1) := hq'
          have hz : 2 * addressCode q' + 1 = 2 * addressCode q + 1 := by
            by_contra hne
            apply hx
            rw [hq'']
            exact hne
          have hw'' : w' = .var (2 * addressCode q + 1) := by rw [hq'', hz]
          subst hw''
          exact ⟨Cut.mark_eq_of_pattern odd_addressCode_injective hw' hw, rfl⟩
        · obtain ⟨q', hq'⟩ := Cut.exists_of_mem_slots_pattern hw'
          have hq'' : w' = .var (2 * addressCode q') := hq'
          rw [hq''] at hx
          exact absurd (show 2 * addressCode q' ≠ 2 * addressCode q + 1 by omega) hx
  · intro w₁ w₂ h₁ h₂
    simp only [swapFlow, Cut.slots, List.mem_append] at h₁ h₂
    have e₁ : ∃ z, w₁ = .var z := by
      rcases h₁ with (h | h) | (h | h)
      · exact hvar (Or.inl h)
      · exact hvar (Or.inr h)
      · exact hvar (Or.inr h)
      · exact hvar (Or.inl h)
    have e₂ : ∃ z, w₂ = .var z := by
      rcases h₂ with (h | h) | (h | h)
      · exact hvar (Or.inl h)
      · exact hvar (Or.inr h)
      · exact hvar (Or.inr h)
      · exact hvar (Or.inl h)
    obtain ⟨z₁, rfl⟩ := e₁
    obtain ⟨z₂, rfl⟩ := e₂
    by_cases hz : z₁ = z₂
    · exact Or.inl (by rw [hz])
    · exact Or.inr fun x hx => by
        have : z₁ = x := by
          by_contra h
          exact hx h
        subst this
        exact Ne.symm hz

/-! ## Words of refined flows -/

/-- **The refined word realizes the completions**: if each flow of a word is stood for by its
refined flow at `c`, the refined word realizes the completions at `c` of every pair that the word
realizes. -/
theorem realizes_complete {c : Cut} {E Ê : ι → Term Symbol × Term Symbol} :
    ∀ (j : ι) (js : List ι), (∀ i ∈ j :: js, Refines c (E i) (Ê i)) →
      ∀ x y : Term Symbol, (pathOfWord E j js).realizes x y →
        (pathOfWord Ê j js).realizes (c.complete x) (c.complete y)
  | j, [], h, x, y, hr => by
      obtain ⟨ρ, h₁, h₂⟩ := hr
      obtain ⟨ρ', h₁', h₂'⟩ := (h j List.mem_cons_self).1 ρ
      exact ⟨ρ', by rw [h₁', h₁], by rw [h₂', h₂]⟩
  | j, j' :: js, h, x, y, hr => by
      obtain ⟨ρ, h₁, hp⟩ := hr
      obtain ⟨ρ', h₁', h₂'⟩ := (h j List.mem_cons_self).1 ρ
      refine ⟨ρ', by rw [h₁', h₁], ?_⟩
      rw [h₂']
      exact realizes_complete j' js (fun i hi => h i (List.mem_cons_of_mem _ hi)) _ _ hp

/-- **The word realizes what the refined word realizes**: if each flow of a word is stood for by
its refined flow, every pair that the refined word realizes is realized by the word. -/
theorem realizes_of_refines {c : Cut} {E Ê : ι → Term Symbol × Term Symbol} :
    ∀ (j : ι) (js : List ι), (∀ i ∈ j :: js, Refines c (E i) (Ê i)) →
      ∀ x y : Term Symbol, (pathOfWord Ê j js).realizes x y → (pathOfWord E j js).realizes x y
  | j, [], h, x, y, hr => by
      obtain ⟨ρ', h₁, h₂⟩ := hr
      obtain ⟨ρ, h₁', h₂'⟩ := (h j List.mem_cons_self).2 ρ'
      exact ⟨ρ, by rw [h₁', h₁], by rw [h₂', h₂]⟩
  | j, j' :: js, h, x, y, hr => by
      obtain ⟨ρ', h₁, hp⟩ := hr
      obtain ⟨ρ, h₁', h₂'⟩ := (h j List.mem_cons_self).2 ρ'
      refine ⟨ρ, by rw [h₁', h₁], ?_⟩
      rw [h₂']
      exact realizes_of_refines j' js (fun i hi => h i (List.mem_cons_of_mem _ hi)) _ _ hp

end GradedFlows
end Contraction
