import TranscendentalSyntax.Interactions.Slots
import TranscendentalSyntax.Width.Chains.PathClosure
import TranscendentalSyntax.Width.Patterns.FinitePatterns
import TranscendentalSyntaxMathlib.Unification.CutHeights
import TranscendentalSyntaxMathlib.Width.GradedFiniteness
import TranscendentalSyntaxMathlib.Width.RecordLows
import TranscendentalSyntaxMathlib.Width.SlotForms

/-!
# Slots: the flows of the words are bounded

Theorem "Slots"(1) of Paper IV (Resources) at main 556a49f3, Section 7.10 ("Slots and
doubling"), and the finiteness in its part (2), which give rows 16 and 17 of Theorem 7.12. The
definitions are in `Width/SlotForms.lean`.

The proof differs from the paper's. The paper follows the products of the refined flows: each
is again in sink-slot form, its roots lie among the common instances of sets of roots of the
flows, its sink terms have bounded size, and the swap is handled by `S'`. Here the bound is
proved on realizations, one step at a time.

* **Low common instances** (`commonBound`, `exists_common_instance`, `lowInstance`). The roots
  of a list `M` that a term `v` is an instance of have a common instance of height at most
  `commonBound M`: the common value of their copies, renamed apart, under a principal unifier of
  the equations that join the first copy to the others (`Unifiers.height_le_systemPairs`).
* **Low terms** (`Cut.LowFor`, `Cut.lowFill`, `Cut.height_le_of_lowFor`). A term is low for `x`
  at `c` when it is cut by `c`, holds the low common instance of the slot of `x` at each leaf
  that is not a sink, and holds a term of height at most `H` at each sink. Its height is at most
  `depth c + H`.
* **One step, made low** (`SinkSlots.step`). If `xl` is low for `u[ρ]`, then `xl = u[ρl]` for a
  substitution `ρl` under which `u'[ρl]` is low for `u'[ρ]`. The roots move to their low common
  instances, which agree wherever the old values agree. Each sink variable takes the term
  that faces it. The other variables of the sink slots of `u'` are fixed.
* **A word, made low** (`realizes_low`, `word_heights_le_of_refines`). Along a word of refined
  flows, a realization from a low term ends at a low term. Each word realizes the completions
  of its pairs in its refined word (`realizes_complete`), and the word realizes what the
  refined word realizes (`realizes_of_refines`). So every flow of a word has an instance of
  height at most `depth c + Hs + commonBound M`, and so has the flow itself.
* **The bound, computed** (`rootList`, `sinkHeightOf`, `slotsBound`, `slots_word_heights_le`).
  The roots and the sink heights are read off the refinements of the flows of a list of
  indices. The swap stands for `S'`, whose slots are variables.
* **Theorem "Slots"(1)** (`slots_coversProducts`), and **the finiteness in (2)**
  (`slots_word_flows_cover`). The flows of the words, and the products over a finite list of
  flows in sink-slot form, are finitely many, up to renaming: terms of bounded height over a
  finite list of symbols (`finite_variants`).

Uses, from the core: `ResourceClosure.principal_exists`, `ResourceAlphabet.finite_variants`,
`unslot_slot`, `Term.subst_rename`, `Term.subst_congr_of_absent`. From this package:
`Unification/UnifierHeight.lean` (`Unifiers.height_le_systemPairs`, `Unifiers.systemPairs`,
`Unifiers.Node`, `Unifiers.length_pairNodes_subst_var`), `Unification/CutHeights.lean`
(`Unifiers.height_le_height_subst`), `Width/GradedFiniteness.lean` (`nodes_pair_le`),
`Width/RecordLows.lean` (`allRules_pathOfWord`), `Width/WordStates.lean`
(`over_of_flowOf_rules`), `Width/ProgrammeWords.lean` (`pathOfWord`, `coversWords_iff`),
`Width/DisjointCertificate.lean` (`CoversProducts`), `Width/SharedValues.lean` (`FlowOf`,
`realizes_of_flowOf`), `Width/DisjointProducts.lean` (`realizes_one_iff`) and
`Width/Matchings.lean` (`le_foldr_max`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure ResourceOverlay ProtectedFork GroundBasis
  ResourceAlphabet FiniteUnification

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Heights under substitutions -/

/-- The value of a variable of a term is no higher than the term under the substitution. -/
theorem height_value_le {σ : Nat → Term Symbol} {y : Nat} :
    ∀ {t : Term Symbol}, ¬ Term.Absent y t → height (σ y) ≤ height (t.subst σ)
  | .var x, h => by
      have hx : x = y := by
        by_contra hne
        exact h hne
      subst hx
      exact Nat.le_refl _
  | .symbol _, h => absurd (show Term.Absent y (.symbol _) from trivial) h
  | .pair a b, h => by
      show height (σ y) ≤ 1 + max (height (a.subst σ)) (height (b.subst σ))
      by_cases ha : Term.Absent y a
      · have hb : ¬ Term.Absent y b := fun hb => h ⟨ha, hb⟩
        exact (height_value_le hb).trans ((Nat.le_max_right _ _).trans (Nat.le_add_left _ _))
      · exact (height_value_le ha).trans ((Nat.le_max_left _ _).trans (Nat.le_add_left _ _))

/-- A term under a substitution whose values on its variables have height at most `B` has height
at most its own height plus `B`. -/
theorem height_subst_le_of {σ : Nat → Term Symbol} {B : Nat} :
    ∀ {t : Term Symbol}, (∀ y, ¬ Term.Absent y t → height (σ y) ≤ B) →
      height (t.subst σ) ≤ height t + B
  | .var x, h => by
      have := h x fun hx => hx rfl
      show height (σ x) ≤ 0 + B
      omega
  | .symbol _, _ => Nat.zero_le _
  | .pair a b, h => by
      have ha := height_subst_le_of (σ := σ) (t := a) fun y hy => h y fun hab => hy hab.1
      have hb := height_subst_le_of (σ := σ) (t := b) fun y hy => h y fun hab => hy hab.2
      show 1 + max (height (a.subst σ)) (height (b.subst σ)) ≤ 1 + max (height a) (height b) + B
      have hm : max (height (a.subst σ)) (height (b.subst σ)) ≤ max (height a) (height b) + B :=
        Nat.max_le.mpr ⟨ha.trans (Nat.add_le_add_right (Nat.le_max_left _ _) _),
          hb.trans (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩
      omega

/-! ## Low common instances -/

/-- A member of a list is at most the sum of the list, through a map. -/
theorem le_sum_map_of_mem {α : Type*} {f : α → Nat} : ∀ {l : List α} {a : α}, a ∈ l →
    f a ≤ (l.map f).sum
  | _ :: _, _, .head _ => by simp only [List.map_cons, List.sum_cons]; omega
  | b :: l, a, .tail _ h => by
      have := le_sum_map_of_mem (f := f) h
      simp only [List.map_cons, List.sum_cons]
      omega

/-- A sum of at most `n` each is at most the length times `n`. -/
theorem sum_map_le_mul {α : Type*} (f : α → Nat) (n : Nat) : ∀ (l : List α),
    (∀ a ∈ l, f a ≤ n) → (l.map f).sum ≤ l.length * n
  | [], _ => by simp
  | a :: l, h => by
      have h₁ := h a List.mem_cons_self
      have h₂ := sum_map_le_mul f n l fun b hb => h b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

/-- Filtering a list does not increase a sum over it. -/
theorem sum_map_filter_le {α : Type*} (p : α → Bool) (f : α → Nat) : ∀ (l : List α),
    ((l.filter p).map f).sum ≤ (l.map f).sum
  | [] => by simp
  | a :: l => by
      have := sum_map_filter_le p f l
      by_cases ha : p a = true
      · simp only [List.filter_cons, ha, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons]
        omega

/-- **The bound on common instances** of the terms of `M`: twice the number of the terms times
their total number of pairs. -/
def commonBound (M : List (Term Symbol)) : Nat :=
  2 * M.length * (M.map fun r => (Unifiers.pairNodes r).length).sum

/-- **Terms with a common instance have a low one** (Paper IV, proof of Theorem "Slots",
paragraph "Counting"): if `v` is an instance of every term of `L`, the terms of `L` have a common
instance of height at most `commonBound L`. It is the common value of the copies of the terms,
renamed apart, under a principal unifier of the equations that join the first copy to each. -/
theorem exists_common_instance (L : List (Term Symbol)) (v : Term Symbol)
    (hL : ∀ r ∈ L, Instance v r) :
    ∃ w : Term Symbol, height w ≤ commonBound L ∧ ∀ r ∈ L, Instance w r := by
  classical
  cases L with
  | nil => exact ⟨.var 0, Nat.zero_le _, fun r hr => absurd hr List.not_mem_nil⟩
  | cons r₀ rs =>
    let r : Nat → Term Symbol := fun k => (r₀ :: rs).getD k (.var 0)
    have hrk : ∀ k (hk : k < (r₀ :: rs).length), r k = (r₀ :: rs)[k] := fun k hk => by
      simp only [r, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    have hr0 : ∀ k, ¬ k < (r₀ :: rs).length → r k = .var 0 := fun k hk => by
      simp only [r, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk),
        Option.getD_none]
    have hr : ∀ k, Instance v (r k) := by
      intro k
      by_cases hk : k < (r₀ :: rs).length
      · rw [hrk k hk]
        exact hL _ (List.getElem_mem hk)
      · rw [hr0 k hk]
        exact ⟨fun _ => v, rfl⟩
    let θ : Nat → Nat → Term Symbol := fun k => Classical.choose (hr k)
    have hθ : ∀ k, (r k).subst (θ k) = v := fun k => Classical.choose_spec (hr k)
    let σ : Nat → Term Symbol := fun z =>
      match unslot z with
      | some p => θ p.1 p.2
      | none => .var z
    have hσ : ∀ k x, σ (slot k x) = θ k x := fun k x => by simp only [σ, unslot_slot]
    have hcopy : ∀ k, ((r k).rename (slot k)).subst σ = v := by
      intro k
      rw [Term.subst_rename, show (fun x => σ (slot k x)) = θ k from funext (hσ k)]
      exact hθ k
    let eqs : List (Equation Symbol) := (List.range (r₀ :: rs).length).map fun k =>
      ((r 0).rename (slot 0), (r k).rename (slot k))
    have hsolve : Solves eqs σ := by
      intro e he
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp he
      exact (hcopy 0).trans (hcopy k).symm
    obtain ⟨μ, hμ⟩ := ResourceClosure.principal_exists ⟨σ, hsolve⟩
    refine ⟨((r 0).rename (slot 0)).subst μ, ?_, ?_⟩
    · have hnode : Unifiers.Node eqs ((r 0).rename (slot 0)) :=
        ⟨((r 0).rename (slot 0), (r 0).rename (slot 0)),
          List.mem_map.mpr ⟨0, List.mem_range.mpr (by simp), rfl⟩,
          Or.inl (Unifiers.Subterm.refl _)⟩
      refine (Unifiers.height_le_systemPairs hμ hnode).trans ?_
      have hS : ∀ k, (Unifiers.pairNodes (r k)).length ≤
          ((r₀ :: rs).map fun r => (Unifiers.pairNodes r).length).sum := by
        intro k
        by_cases hk : k < (r₀ :: rs).length
        · rw [hrk k hk]
          exact le_sum_map_of_mem (f := fun r => (Unifiers.pairNodes r).length)
            (List.getElem_mem hk)
        · rw [hr0 k hk]
          exact Nat.zero_le _
      have hlen : (Unifiers.systemPairs eqs).length = (eqs.map fun e =>
          (Unifiers.pairNodes e.1).length + (Unifiers.pairNodes e.2).length).sum := by
        simp only [Unifiers.systemPairs, List.length_flatMap, List.length_append]
      rw [hlen]
      refine (sum_map_le_mul _ (2 * ((r₀ :: rs).map fun r => (Unifiers.pairNodes r).length).sum)
        eqs fun e he => ?_).trans ?_
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp he
        simp only [Term.rename, Unifiers.length_pairNodes_subst_var]
        have h₁ := hS 0
        have h₂ := hS k
        omega
      · simp only [eqs, List.length_map, List.length_range, commonBound]
        rw [Nat.mul_left_comm, Nat.mul_assoc]
    · intro r' hr'
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr'
      have he : ((r 0).rename (slot 0), (r k).rename (slot k)) ∈ eqs :=
        List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
      have h := hμ.1 _ he
      refine ⟨fun x => μ (slot k x), ?_⟩
      rw [h, Term.subst_rename, hrk k hk]

/-- **The low common instance** of the terms of `M` of which `v` is an instance: a common
instance of them of height at most `commonBound M` (`exists_low_instance`). -/
theorem exists_low_instance (M : List (Term Symbol)) (v : Term Symbol) :
    ∃ w : Term Symbol, height w ≤ commonBound M ∧ ∀ r ∈ M, Instance v r → Instance w r := by
  classical
  obtain ⟨w, hw, hwL⟩ := exists_common_instance (M.filter fun r => decide (Instance v r)) v
    fun r hr => by simpa using (List.mem_filter.mp hr).2
  refine ⟨w, hw.trans ?_, fun r hr hv => hwL r (List.mem_filter.mpr ⟨hr, by simpa using hv⟩)⟩
  unfold commonBound
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (List.length_filter_le _ M))
    (sum_map_filter_le _ _ M)

/-- The low common instance of the terms of `M` of which `v` is an instance. -/
noncomputable def lowInstance (M : List (Term Symbol)) (v : Term Symbol) : Term Symbol :=
  Classical.choose (exists_low_instance M v)

/-- The low common instance has height at most `commonBound M`. -/
theorem height_lowInstance_le (M : List (Term Symbol)) (v : Term Symbol) :
    height (lowInstance M v) ≤ commonBound M :=
  (Classical.choose_spec (exists_low_instance M v)).1

/-- The low common instance is an instance of each term of `M` of which `v` is one. -/
theorem instance_lowInstance {M : List (Term Symbol)} {v r : Term Symbol} (hr : r ∈ M)
    (hv : Instance v r) : Instance (lowInstance M v) r :=
  (Classical.choose_spec (exists_low_instance M v)).2 r hr hv

/-! ## Low terms -/

namespace Cut

/-- The condition at one leaf of `LowFor`: at a sink, the slot of `xl` has height at most `H`;
at a leaf that is not a sink, it is `low` of the slot of `x`. -/
def lowSlot (low : Term Symbol → Term Symbol) (H : Nat) : Bool → Term Symbol → Term Symbol → Prop
  | true, xl, _ => height xl ≤ H
  | false, xl, x => xl = low x

/-- **A low term for `x`** at `c`: cut by `c` as `x` is, with `low` of the slot of `x` at each
leaf that is not a sink and a term of height at most `H` at each sink. -/
def LowFor (low : Term Symbol → Term Symbol) (H : Nat) : Cut → Term Symbol → Term Symbol → Prop
  | leaf s, xl, x => lowSlot low H s xl x
  | node l r, .pair a' b', .pair a b => l.LowFor low H a' a ∧ r.LowFor low H b' b
  | node _ _, .pair _ _, .var _ => False
  | node _ _, .pair _ _, .symbol _ => False
  | node _ _, .var _, _ => False
  | node _ _, .symbol _, _ => False

/-- The low term that fills the slots of `x`: `low` of the slot at each leaf that is not a sink,
the variable `0` at each sink. -/
def lowFill (low : Term Symbol → Term Symbol) : Cut → Term Symbol → Term Symbol
  | leaf true, _ => .var 0
  | leaf false, x => low x
  | node l r, .pair a b => .pair (l.lowFill low a) (r.lowFill low b)
  | node _ _, .var x => .var x
  | node _ _, .symbol s => .symbol s

/-- `lowFill` gives a low term for a cut term. -/
theorem lowFor_lowFill (low : Term Symbol → Term Symbol) (H : Nat) :
    ∀ (c : Cut) (x : Term Symbol), c.IsCut x → c.LowFor low H (c.lowFill low x) x
  | leaf true, _, _ => Nat.zero_le _
  | leaf false, _, _ => rfl
  | node l r, .pair a b, h => ⟨lowFor_lowFill low H l a h.1, lowFor_lowFill low H r b h.2⟩
  | node _ _, .var _, h => h.elim
  | node _ _, .symbol _, h => h.elim

/-- **A low term is low**: its height is at most the depth of the cut plus `H`, when `low`
gives terms of height at most `H`. -/
theorem height_le_of_lowFor {low : Term Symbol → Term Symbol} {H : Nat}
    (hlow : ∀ v, height (low v) ≤ H) :
    ∀ (c : Cut) (xl x : Term Symbol), c.LowFor low H xl x → height xl ≤ c.depth + H
  | leaf true, xl, _, h => (show height xl ≤ H from h).trans (Nat.le_add_left H 0)
  | leaf false, xl, x, h => by
      rw [show xl = low x from h]
      exact (hlow x).trans (Nat.le_add_left H 0)
  | node l r, .pair a' b', .pair a b, h => by
      have ha := height_le_of_lowFor hlow l a' a h.1
      have hb := height_le_of_lowFor hlow r b' b h.2
      show 1 + max (height a') (height b') ≤ 1 + max l.depth r.depth + H
      have hm : max (height a') (height b') ≤ max l.depth r.depth + H :=
        Nat.max_le.mpr ⟨ha.trans (Nat.add_le_add_right (Nat.le_max_left _ _) _),
          hb.trans (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩
      omega
  | node _ _, .pair _ _, .var _, h => h.elim
  | node _ _, .pair _ _, .symbol _, h => h.elim
  | node _ _, .var _, _, h => h.elim
  | node _ _, .symbol _, _, h => h.elim

/-- A cut term under two substitutions gives a low term for the other when each slot does. -/
theorem lowFor_subst {low : Term Symbol → Term Symbol} {H : Nat} {σ₁ σ₂ : Nat → Term Symbol} :
    ∀ (c : Cut) (t : Term Symbol), c.IsCut t →
      (∀ s w, (s, w) ∈ c.slots t → lowSlot low H s (w.subst σ₁) (w.subst σ₂)) →
      c.LowFor low H (t.subst σ₁) (t.subst σ₂)
  | leaf s, t, _, h => h s t (List.mem_singleton_self _)
  | node l r, .pair a b, hc, h =>
      ⟨lowFor_subst l a hc.1 fun s w hw => h s w (List.mem_append_left _ hw),
        lowFor_subst r b hc.2 fun s w hw => h s w (List.mem_append_right _ hw)⟩
  | node _ _, .var _, hc, _ => hc.elim
  | node _ _, .symbol _, hc, _ => hc.elim

/-- **The left argument of a step, made low**: let `u` be cut by `c`, with `w[Θ] = low (w[ρ])` for
each of its working slots `w`, and with a variable with one place in `u` at each sink. If `xl` is
low for `u[ρ]`, then `xl = u[σ]` for a substitution `σ` that agrees with `Θ` on the variables of
the working slots and sends each sink variable to a term of height at most `H`. -/
theorem exists_subst_of_lowFor {low : Term Symbol → Term Symbol} {H : Nat}
    {Θ ρ : Nat → Term Symbol} :
    ∀ (c : Cut) (u xl : Term Symbol), c.IsCut u →
      (∀ w, (false, w) ∈ c.slots u → w.subst Θ = low (w.subst ρ)) →
      (∀ w, (true, w) ∈ c.slots u → ∃ x, w = .var x ∧ countVar x u = 1) →
      c.LowFor low H xl (u.subst ρ) →
      ∃ σ : Nat → Term Symbol, u.subst σ = xl ∧
        (∀ y w, (false, w) ∈ c.slots u → ¬ Term.Absent y w → σ y = Θ y) ∧
        (∀ x, (true, .var x) ∈ c.slots u → height (σ x) ≤ H)
  | leaf true, u, xl, _, _, hs, hx => by
      classical
      obtain ⟨x, rfl, -⟩ := hs u (List.mem_singleton_self _)
      refine ⟨fun y => if y = x then xl else Θ y, by simp, ?_, ?_⟩
      · intro y w hw _
        simp [slots] at hw
      · intro x' hx'
        simp only [slots, List.mem_singleton, Prod.mk.injEq, Term.var.injEq, true_and] at hx'
        subst hx'
        simp only [↓reduceIte]
        exact hx
  | leaf false, u, xl, _, hw, _, hx => by
      refine ⟨Θ, ?_, fun _ _ _ _ => rfl, ?_⟩
      · rw [hw u (List.mem_singleton_self _)]
        exact (show xl = low (u.subst ρ) from hx).symm
      · intro x hx'
        simp [slots] at hx'
  | node l r, .pair a b, xl, hc, hw, hs, hx => by
      classical
      cases xl with
      | var _ => exact hx.elim
      | symbol _ => exact hx.elim
      | pair a' b' =>
        obtain ⟨hxa, hxb⟩ := hx
        have hsa : ∀ w, (true, w) ∈ l.slots a → ∃ x, w = .var x ∧ countVar x a = 1 := by
          intro w h
          obtain ⟨x, rfl, hx1⟩ := hs w (List.mem_append_left _ h)
          refine ⟨x, rfl, ?_⟩
          have h0 : countVar x a ≠ 0 := fun h0 =>
            not_absent_of_mem_slots h (fun h' => h' rfl) ((absent_iff_count_zero x a).mpr h0)
          have h1 : countVar x a + countVar x b = 1 := hx1
          omega
        have hsb : ∀ w, (true, w) ∈ r.slots b → ∃ x, w = .var x ∧ countVar x b = 1 := by
          intro w h
          obtain ⟨x, rfl, hx1⟩ := hs w (List.mem_append_right _ h)
          refine ⟨x, rfl, ?_⟩
          have h0 : countVar x b ≠ 0 := fun h0 =>
            not_absent_of_mem_slots h (fun h' => h' rfl) ((absent_iff_count_zero x b).mpr h0)
          have h1 : countVar x a + countVar x b = 1 := hx1
          omega
        obtain ⟨σa, ha, haΘ, haH⟩ := exists_subst_of_lowFor l a a' hc.1
          (fun w h => hw w (List.mem_append_left _ h)) hsa hxa
        obtain ⟨σb, hb, hbΘ, hbH⟩ := exists_subst_of_lowFor r b b' hc.2
          (fun w h => hw w (List.mem_append_right _ h)) hsb hxb
        have hsink : ∀ y, ¬ Term.Absent y a → ¬ Term.Absent y b → ∀ w,
            (true, w) ∈ (node l r).slots (.pair a b) → ¬ Term.Absent y w → False := by
          intro y hya hyb w hw' hyw
          obtain ⟨x, rfl, hx1⟩ := hs w hw'
          have hxy : x = y := by
            by_contra hne
            exact hyw hne
          subst hxy
          have ca : countVar x a ≠ 0 := fun h0 => hya ((absent_iff_count_zero x a).mpr h0)
          have cb : countVar x b ≠ 0 := fun h0 => hyb ((absent_iff_count_zero x b).mpr h0)
          have h1 : countVar x a + countVar x b = 1 := hx1
          omega
        have hwork : ∀ y, ¬ Term.Absent y a → ¬ Term.Absent y b → σa y = Θ y ∧ σb y = Θ y := by
          intro y hya hyb
          constructor
          · obtain ⟨s, w, hw', hyw⟩ := exists_slot_of_not_absent hc.1 hya
            cases s with
            | true => exact (hsink y hya hyb w (List.mem_append_left _ hw') hyw).elim
            | false => exact haΘ y w hw' hyw
          · obtain ⟨s, w, hw', hyw⟩ := exists_slot_of_not_absent hc.2 hyb
            cases s with
            | true => exact (hsink y hya hyb w (List.mem_append_right _ hw') hyw).elim
            | false => exact hbΘ y w hw' hyw
        refine ⟨fun y => if ¬ Term.Absent y a then σa y else σb y, ?_, ?_, ?_⟩
        · have e₁ : a.subst (fun y => if ¬ Term.Absent y a then σa y else σb y) = a' := by
            rw [← ha]
            refine Term.subst_congr_of_absent fun y hy => ?_
            simp only [hy, not_false_eq_true, ↓reduceIte]
          have e₂ : b.subst (fun y => if ¬ Term.Absent y a then σa y else σb y) = b' := by
            rw [← hb]
            refine Term.subst_congr_of_absent fun y hy => ?_
            by_cases hya : Term.Absent y a
            · simp only [hya, not_true_eq_false, ↓reduceIte]
            · simp only [hya, not_false_eq_true, ↓reduceIte]
              exact (hwork y hya hy).1.trans (hwork y hya hy).2.symm
          show Term.pair _ _ = Term.pair a' b'
          rw [e₁, e₂]
        · intro y w hw' hyw
          rcases List.mem_append.mp hw' with h | h
          · have hya : ¬ Term.Absent y a := not_absent_of_mem_slots h hyw
            simp only [hya, not_false_eq_true, ↓reduceIte]
            exact haΘ y w h hyw
          · have hyb : ¬ Term.Absent y b := not_absent_of_mem_slots h hyw
            by_cases hya : Term.Absent y a
            · simp only [hya, not_true_eq_false, ↓reduceIte]
              exact hbΘ y w h hyw
            · simp only [hya, not_false_eq_true, ↓reduceIte]
              exact (hwork y hya hyb).1
        · intro x hx'
          rcases List.mem_append.mp hx' with h | h
          · have hxa : ¬ Term.Absent x a := not_absent_of_mem_slots h fun h' => h' rfl
            simp only [hxa, not_false_eq_true, ↓reduceIte]
            exact haH x h
          · have hxa : Term.Absent x a := by
              obtain ⟨x', hx'', hx1⟩ := hs _ (List.mem_append_right _ h)
              have hxx : x' = x := (Term.var.inj hx'').symm
              subst hxx
              have cb : countVar x' b ≠ 0 := fun h0 =>
                not_absent_of_mem_slots h (fun h' => h' rfl) ((absent_iff_count_zero x' b).mpr h0)
              have h1 : countVar x' a + countVar x' b = 1 := hx1
              exact (absent_iff_count_zero x' a).mpr (by omega)
            simp only [hxa, not_true_eq_false, ↓reduceIte]
            exact hbH x h
  | node _ _, .var _, _, hc, _, _, _ => hc.elim
  | node _ _, .symbol _, _, hc, _, _, _ => hc.elim

end Cut

/-! ## One step, and a word, made low -/

/-- **One step, made low** (Paper IV, proof of Theorem "Slots", paragraph "Products of refined
flows", read on realizations). Let `[u, u']` satisfy the conditions of sink-slot form at `c`, let
`low v` be an instance of each working slot of which `v` is one, of height at most `HM`, and let
the sink slots of `u'` have height at most `Hs`. If `xl` is low for `u[ρ]`, then `xl = u[ρl]` for a
substitution `ρl` under which `u'[ρl]` is low for `u'[ρ]`. -/
theorem SinkSlots.step {c : Cut} {u u' : Term Symbol} (hu : SinkSlots c u u')
    {low : Term Symbol → Term Symbol} {HM Hs : Nat}
    (hlow : ∀ w, ((false, w) ∈ c.slots u ∨ (false, w) ∈ c.slots u') → ∀ v, Instance v w →
      Instance (low v) w)
    (hlowH : ∀ v, height (low v) ≤ HM) (hs : ∀ w, (true, w) ∈ c.slots u' → height w ≤ Hs)
    {ρ : Nat → Term Symbol} {xl : Term Symbol} (hx : c.LowFor low (Hs + HM) xl (u.subst ρ)) :
    ∃ ρl : Nat → Term Symbol,
      u.subst ρl = xl ∧ c.LowFor low (Hs + HM) (u'.subst ρl) (u'.subst ρ) := by
  classical
  let Work : Term Symbol → Prop := fun w => (false, w) ∈ c.slots u ∨ (false, w) ∈ c.slots u'
  let θ : Term Symbol → Nat → Term Symbol := fun w =>
    if h : Instance (low (w.subst ρ)) w then Classical.choose h else Term.var
  have hθ : ∀ w, Work w → w.subst (θ w) = low (w.subst ρ) := by
    intro w hw
    have h := hlow w hw (w.subst ρ) ⟨ρ, rfl⟩
    simp only [θ, dite_eq_left h]
    exact Classical.choose_spec h
  let Θ : Nat → Term Symbol := fun y =>
    if h : ∃ w, Work w ∧ ¬ Term.Absent y w then θ (Classical.choose h) y else .var y
  have hΘ : ∀ w, Work w → w.subst Θ = low (w.subst ρ) := by
    intro w hw
    rw [← hθ w hw]
    refine Term.subst_congr_of_absent fun y hy => ?_
    have h : ∃ w, Work w ∧ ¬ Term.Absent y w := ⟨w, hw, hy⟩
    obtain ⟨hw', hy'⟩ := Classical.choose_spec h
    have he : Classical.choose h = w := by
      rcases hu.working _ _ hw' hw with he | hd
      · exact he
      · exact absurd (hd y hy') hy
    simp only [Θ, dite_eq_left h, he]
  have hΘH : ∀ y, height (Θ y) ≤ HM := by
    intro y
    by_cases h : ∃ w, Work w ∧ ¬ Term.Absent y w
    · obtain ⟨hw', hy'⟩ := Classical.choose_spec h
      have h1 := height_value_le (σ := θ (Classical.choose h)) hy'
      rw [hθ _ hw'] at h1
      simp only [Θ, dite_eq_left h]
      exact h1.trans (hlowH _)
    · simp only [Θ, dite_eq_right h]
      exact Nat.zero_le _
  obtain ⟨σ, hσ, hσΘ, hσH⟩ := Cut.exists_subst_of_lowFor (Θ := Θ) c u xl hu.cut_left
    (fun w hw => hΘ w (Or.inl hw)) (fun w hw => by
      obtain ⟨x, hx, hc, -⟩ := hu.sink w hw
      exact ⟨x, hx, hc⟩) hx
  have hF1 : ∀ y, ¬ Term.Absent y u → (∀ w, (true, w) ∈ c.slots u → Term.Absent y w) →
      σ y = Θ y := by
    intro y hy hns
    obtain ⟨s, w, hw, hyw⟩ := Cut.exists_slot_of_not_absent hu.cut_left hy
    cases s with
    | true => exact absurd (hns w hw) hyw
    | false => exact hσΘ y w hw hyw
  refine ⟨fun y => if ¬ Term.Absent y u then σ y else Θ y, ?_, ?_⟩
  · rw [← hσ]
    refine Term.subst_congr_of_absent fun y hy => ?_
    simp only [hy, not_false_eq_true, ↓reduceIte]
  · refine Cut.lowFor_subst c u' hu.cut_right fun s w hw => ?_
    cases s with
    | false =>
      show w.subst _ = low (w.subst ρ)
      rw [← hΘ w (Or.inr hw)]
      refine Term.subst_congr_of_absent fun y hy => ?_
      by_cases hyu : Term.Absent y u
      · simp only [hyu, not_true_eq_false, ↓reduceIte]
      · simp only [hyu, not_false_eq_true, ↓reduceIte]
        refine hF1 y hyu fun w' hw' => ?_
        by_contra hyw'
        obtain ⟨x, rfl, -, hx'⟩ := hu.sink w' hw'
        have hxy : x = y := by
          by_contra hne
          exact hyw' hne
        subst hxy
        exact absurd (hx' false w hw hy).1 Bool.false_ne_true
    | true =>
      show height (w.subst _) ≤ Hs + HM
      by_cases hA : ∃ x, (true, Term.var x) ∈ c.slots u ∧ ¬ Term.Absent x w
      · obtain ⟨x, hxu, hxw⟩ := hA
        obtain ⟨x', hx'eq, -, hx'⟩ := hu.sink _ hxu
        have hxx : x' = x := (Term.var.inj hx'eq).symm
        subst hxx
        have hw' : w = .var x' := (hx' true w hw hxw).2
        subst hw'
        have hxu' : ¬ Term.Absent x' u := Cut.not_absent_of_mem_slots hxu fun h' => h' rfl
        show height (if ¬ Term.Absent x' u then σ x' else Θ x') ≤ Hs + HM
        simp only [hxu', not_false_eq_true, ↓reduceIte]
        exact hσH x' hxu
      · refine (height_subst_le_of fun y hy => ?_).trans (Nat.add_le_add_right (hs w hw) HM)
        by_cases hyu : Term.Absent y u
        · simp only [hyu, not_true_eq_false, ↓reduceIte]
          exact hΘH y
        · simp only [hyu, not_false_eq_true, ↓reduceIte]
          have hns : ∀ w', (true, w') ∈ c.slots u → Term.Absent y w' := by
            intro w' hw'
            by_contra hyw'
            obtain ⟨x, rfl, -, -⟩ := hu.sink w' hw'
            have hxy : x = y := by
              by_contra hne
              exact hyw' hne
            subst hxy
            exact hA ⟨x, hw', hy⟩
          rw [hF1 y hyu hns]
          exact hΘH y

/-- **A word of refined flows, made low**: along a word of flows that satisfy the conditions of
sink-slot form at `c`, a realization from `x` to `y` gives, from any term low for `x`, a
realization that ends at a term low for `y`. -/
theorem realizes_low {c : Cut} {Ê : ι → Term Symbol × Term Symbol} {J : ι → Prop}
    {low : Term Symbol → Term Symbol} {HM Hs : Nat}
    (hF : ∀ i, J i → SinkSlots c (Ê i).1 (Ê i).2)
    (hlow : ∀ i, J i → ∀ w, ((false, w) ∈ c.slots (Ê i).1 ∨ (false, w) ∈ c.slots (Ê i).2) →
      ∀ v, Instance v w → Instance (low v) w)
    (hlowH : ∀ v, height (low v) ≤ HM)
    (hs : ∀ i, J i → ∀ w, (true, w) ∈ c.slots (Ê i).2 → height w ≤ Hs) :
    ∀ (j : ι) (js : List ι), J j → (∀ j' ∈ js, J j') → ∀ x y xl : Term Symbol,
      (pathOfWord Ê j js).realizes x y → c.LowFor low (Hs + HM) xl x →
        ∃ yl, (pathOfWord Ê j js).realizes xl yl ∧ c.LowFor low (Hs + HM) yl y
  | j, [], hj, _, x, y, xl, hr, hx => by
      obtain ⟨ρ, h₁, h₂⟩ := hr
      subst h₁
      obtain ⟨ρl, hρl, hlo⟩ := (hF j hj).step (hlow j hj) hlowH (hs j hj) hx
      exact ⟨_, ⟨ρl, hρl, rfl⟩, h₂ ▸ hlo⟩
  | j, j' :: js, hj, hjs, x, y, xl, hr, hx => by
      obtain ⟨ρ, h₁, hp⟩ := hr
      subst h₁
      obtain ⟨ρl, hρl, hlo⟩ := (hF j hj).step (hlow j hj) hlowH (hs j hj) hx
      obtain ⟨yl, hyl, hlyl⟩ := realizes_low hF hlow hlowH hs j' js (hjs j' List.mem_cons_self)
        (fun i hi => hjs i (List.mem_cons_of_mem _ hi)) _ y _ hp hlo
      exact ⟨yl, ⟨ρl, hρl, hyl⟩, hlyl⟩

/-- **The flows of the words are low**: let each flow `E i` of a letter be stood for at `c` by a
flow `Ê i` that satisfies the conditions of sink-slot form, whose working slots are terms of `M`
or variables, and whose right sink slots have height at most `Hs`. Then both arguments of the
flow of every word have height at most `depth c + Hs + commonBound M`. -/
theorem word_heights_le_of_refines {c : Cut} {E Ê : ι → Term Symbol × Term Symbol}
    {J : ι → Prop} {M : List (Term Symbol)} {Hs : Nat}
    (hR : ∀ i, J i → Refines c (E i) (Ê i))
    (hF : ∀ i, J i → SinkSlots c (Ê i).1 (Ê i).2)
    (hroots : ∀ i, J i → ∀ w, ((false, w) ∈ c.slots (Ê i).1 ∨ (false, w) ∈ c.slots (Ê i).2) →
      w ∈ M ∨ ∃ x, w = .var x)
    (hs : ∀ i, J i → ∀ w, (true, w) ∈ c.slots (Ê i).2 → height w ≤ Hs) :
    ∀ (j : ι) (js : List ι), J j → (∀ j' ∈ js, J j') → ∀ a b : Term Symbol,
      FlowOf (pathOfWord E j js) a b →
        height a ≤ c.depth + (Hs + commonBound M) ∧ height b ≤ c.depth + (Hs + commonBound M) := by
  intro j js hj hjs a b hf
  have hall : ∀ i ∈ j :: js, Refines c (E i) (Ê i) := fun i hi =>
    hR i ((List.mem_cons.mp hi).elim (fun h => h ▸ hj) (hjs i))
  have hlow : ∀ i, J i → ∀ w, ((false, w) ∈ c.slots (Ê i).1 ∨ (false, w) ∈ c.slots (Ê i).2) →
      ∀ v, Instance v w → Instance (lowInstance M v) w := by
    intro i hi w hw v hv
    rcases hroots i hi w hw with hM | ⟨x, rfl⟩
    · exact instance_lowInstance hM hv
    · exact ⟨fun _ => lowInstance M v, rfl⟩
  have hc := realizes_complete j js hall a b (realizes_of_flowOf hf)
  obtain ⟨yl, hyl, hlyl⟩ := realizes_low hF hlow (height_lowInstance_le M) hs j js hj hjs _ _ _ hc
    (Cut.lowFor_lowFill _ _ c _ (Cut.isCut_complete c a))
  have hr := realizes_of_refines j js hall _ _ hyl
  obtain ⟨θ, hθ⟩ := (hf _ _).mpr hr
  simp only [Term.subst_pair, Term.pair.injEq] at hθ
  have hlowH : ∀ v, height (lowInstance M v) ≤ Hs + commonBound M := fun v =>
    (height_lowInstance_le M v).trans (Nat.le_add_left _ _)
  constructor
  · refine (Unifiers.height_le_height_subst θ a).trans ?_
    rw [hθ.1]
    exact Cut.height_le_of_lowFor hlowH c _ _ (Cut.lowFor_lowFill _ _ c _ (Cut.isCut_complete c a))
  · refine (Unifiers.height_le_height_subst θ b).trans ?_
    rw [hθ.2]
    exact Cut.height_le_of_lowFor hlowH c _ _ hlyl

/-! ## The bound, computed -/

namespace Cut

/-- The working slots of a term at `c`, left to right. -/
def workingSlotList (c : Cut) (t : Term Symbol) : List (Term Symbol) :=
  (c.slots t).filterMap fun p => if p.1 then none else some p.2

/-- The slots of a term at the sinks of `c`, left to right. -/
def sinkSlotList (c : Cut) (t : Term Symbol) : List (Term Symbol) :=
  (c.slots t).filterMap fun p => if p.1 then some p.2 else none

theorem mem_workingSlotList {c : Cut} {t w : Term Symbol} (h : (false, w) ∈ c.slots t) :
    w ∈ c.workingSlotList t :=
  List.mem_filterMap.mpr ⟨(false, w), h, rfl⟩

theorem mem_sinkSlotList {c : Cut} {t w : Term Symbol} (h : (true, w) ∈ c.slots t) :
    w ∈ c.sinkSlotList t :=
  List.mem_filterMap.mpr ⟨(true, w), h, rfl⟩

end Cut

/-- **The roots** of the refined flows of the indices of `js` at `c`: their working slots, in both
arguments. -/
def rootList (c : Cut) (E : ι → Term Symbol × Term Symbol) (js : List ι) : List (Term Symbol) :=
  js.flatMap fun i =>
    c.workingSlotList (refineFlow c (E i)).1 ++ c.workingSlotList (refineFlow c (E i)).2

/-- The largest height of a slot at a sink of the right argument of a refined flow of an index of
`js`. -/
def sinkHeightOf (c : Cut) (E : ι → Term Symbol × Term Symbol) (js : List ι) : Nat :=
  (js.flatMap fun i => (c.sinkSlotList (refineFlow c (E i)).2).map height).foldr max 0

/-- **The bound on the flows of the words** at the cut `c`, computed from the flows of the
indices of `js`: the depth of the cut, plus the largest height of a slot at a sink of a right
argument, plus the bound on the common instances of the roots. -/
def slotsBound (c : Cut) (E : ι → Term Symbol × Term Symbol) (js : List ι) : Nat :=
  c.depth + (sinkHeightOf c E js + commonBound (rootList c E js))

/-- Every slot of `S'` is a variable. -/
theorem exists_var_of_mem_slots_swapFlow {c₀ : Cut} {s : Bool} {w : Term Symbol}
    (h : (s, w) ∈ (Cut.node c₀ c₀).slots (swapFlow c₀ : Term Symbol × Term Symbol).1 ∨
      (s, w) ∈ (Cut.node c₀ c₀).slots (swapFlow c₀ : Term Symbol × Term Symbol).2) :
    ∃ x, w = .var x := by
  simp only [swapFlow, Cut.slots, List.mem_append] at h
  rcases h with (h | h) | (h | h) <;>
    exact (Cut.exists_of_mem_slots_pattern h).elim fun _ hq => ⟨_, hq⟩

/-- **Theorem "Slots", the bound on the flows of the words** (Paper IV (Resources) at main
556a49f3, Section 7.10, rows 16 and 17 of Theorem 7.12): let the flow of each letter in `J` be in
sink-slot form at the cut `c` with its sinks, or be the swap with `c` symmetric and its sinks
closed under `a ↦ ā`, and let `js₀` list the letters in `J`. Then both arguments of the flow of
every word in `J` have height at most `slotsBound c E js₀`. -/
theorem slots_word_heights_le {c : Cut} {E : ι → Term Symbol × Term Symbol} {J : ι → Prop}
    (hs : ∀ i, J i → SinkSlotForm c (E i) ∨ (IsSwap (E i) ∧ c.Symmetric))
    {js₀ : List ι} (hjs₀ : ∀ i, J i → i ∈ js₀) :
    ∀ (j : ι) (js : List ι), J j → (∀ j' ∈ js, J j') → ∀ a b : Term Symbol,
      FlowOf (pathOfWord E j js) a b →
        height a ≤ slotsBound c E js₀ ∧ height b ≤ slotsBound c E js₀ := by
  classical
  let Ê : ι → Term Symbol × Term Symbol := fun i =>
    if SinkSlotForm c (E i) then refineFlow c (E i)
    else if h : c.Symmetric then swapFlow (Classical.choose h) else E i
  have hcases : ∀ i, J i → (SinkSlotForm c (E i) ∧ Ê i = refineFlow c (E i)) ∨
      (IsSwap (E i) ∧ ∃ c₀, c = .node c₀ c₀ ∧ Ê i = swapFlow c₀) := by
    intro i hi
    by_cases h₁ : SinkSlotForm c (E i)
    · exact Or.inl ⟨h₁, by simp only [Ê, h₁, ↓reduceIte]⟩
    · rcases hs i hi with h | ⟨hsw, hsym⟩
      · exact absurd h h₁
      · refine Or.inr ⟨hsw, Classical.choose hsym, Classical.choose_spec hsym, ?_⟩
        simp only [Ê, h₁, ↓reduceIte, dite_eq_left hsym]
  have hR : ∀ i, J i → Refines c (E i) (Ê i) := by
    intro i hi
    rcases hcases i hi with ⟨h, he⟩ | ⟨hsw, c₀, hc₀, he⟩
    · rw [he]
      exact refines_refineFlow h
    · rw [he, hc₀]
      exact refines_swap hsw
  have hF : ∀ i, J i → SinkSlots c (Ê i).1 (Ê i).2 := by
    intro i hi
    rcases hcases i hi with ⟨h, he⟩ | ⟨hsw, c₀, hc₀, he⟩
    · rw [he]
      exact h
    · rw [he, hc₀]
      exact sinkSlots_swapFlow c₀
  have hroots : ∀ i, J i → ∀ w, ((false, w) ∈ c.slots (Ê i).1 ∨ (false, w) ∈ c.slots (Ê i).2) →
      w ∈ rootList c E js₀ ∨ ∃ x, w = .var x := by
    intro i hi w hw
    rcases hcases i hi with ⟨h, he⟩ | ⟨hsw, c₀, hc₀, he⟩
    · rw [he] at hw
      refine Or.inl (List.mem_flatMap.mpr ⟨i, hjs₀ i hi, ?_⟩)
      rcases hw with hw | hw
      · exact List.mem_append_left _ (Cut.mem_workingSlotList hw)
      · exact List.mem_append_right _ (Cut.mem_workingSlotList hw)
    · rw [he, hc₀] at hw
      exact Or.inr (exists_var_of_mem_slots_swapFlow hw)
  have hsk : ∀ i, J i → ∀ w, (true, w) ∈ c.slots (Ê i).2 → height w ≤ sinkHeightOf c E js₀ := by
    intro i hi w hw
    rcases hcases i hi with ⟨h, he⟩ | ⟨hsw, c₀, hc₀, he⟩
    · rw [he] at hw
      exact Matchings.le_foldr_max (List.mem_flatMap.mpr ⟨i, hjs₀ i hi,
        List.mem_map.mpr ⟨w, Cut.mem_sinkSlotList hw, rfl⟩⟩)
    · rw [he, hc₀] at hw
      obtain ⟨x, rfl⟩ := exists_var_of_mem_slots_swapFlow (Or.inr hw)
      exact Nat.zero_le _
  exact word_heights_le_of_refines hR hF hroots hsk

/-! ## Finitely many flows -/

/-- The flow of a word of one letter is the flow of the letter. -/
theorem flowOf_one (E : ι → Term Symbol × Term Symbol) (j : ι) :
    FlowOf (pathOfWord E j []) (E j).1 (E j).2 :=
  fun x y => (realizes_one_iff _ _ x y).symm

/-- Flows of bounded height over a list of symbols are, up to renaming, members of one list. -/
theorem exists_variant_of_heights_le {S : List Symbol} {B : Nat} {a b : Term Symbol}
    (ha : Over S a) (hb : Over S b) (hab : height a ≤ B ∧ height b ≤ B) :
    ∃ G ∈ enumerate S (2 ^ (B + 2)) (2 ^ (B + 2)), Variant (.pair a b) G :=
  finite_variants S _ (.pair a b) (fun s hs => (List.mem_append.mp hs).elim (ha s) (hb s))
    (nodes_pair_le (Nat.max_le.mpr hab))

/-- **The finiteness in Theorem "Slots"(2)** (Paper IV (Resources) at main 556a49f3,
Section 7.10): let the flow of each letter in `J` be in sink-slot form at the cut `c` with its
sinks, or be the swap with `c` symmetric and its sinks closed under `a ↦ ā`, and let `js₀` list
the letters in `J`. Then the flows of the words in `J` are finitely many, up to renaming. -/
theorem slots_word_flows_cover {c : Cut} {E : ι → Term Symbol × Term Symbol} {J : ι → Prop}
    (hs : ∀ i, J i → SinkSlotForm c (E i) ∨ (IsSwap (E i) ∧ c.Symmetric))
    {js₀ : List ι} (hjs₀ : ∀ i, J i → i ∈ js₀) :
    ∃ M : List (Term Symbol), ∀ (j : ι) (js : List ι), J j → (∀ j' ∈ js, J j') →
      ∀ a b : Term Symbol, FlowOf (pathOfWord E j js) a b → ∃ G ∈ M, Variant (.pair a b) G := by
  let S : List Symbol := js₀.flatMap fun i => symbols (E i).1 ++ symbols (E i).2
  have hS : ∀ i, J i → Over S (E i).1 ∧ Over S (E i).2 := fun i hi =>
    ⟨fun s hs => List.mem_flatMap.mpr ⟨i, hjs₀ i hi, List.mem_append_left _ hs⟩,
      fun s hs => List.mem_flatMap.mpr ⟨i, hjs₀ i hi, List.mem_append_right _ hs⟩⟩
  refine ⟨enumerate S (2 ^ (slotsBound c E js₀ + 2)) (2 ^ (slotsBound c E js₀ + 2)),
    fun j js hj hjs a b hf => ?_⟩
  have hover := over_of_flowOf_rules (allRules_pathOfWord E j js fun i hi =>
    hS i ((List.mem_cons.mp hi).elim (fun h => h ▸ hj) (hjs i))) hf
  exact exists_variant_of_heights_le hover.1 hover.2
    (slots_word_heights_le hs hjs₀ j js hj hjs a b hf)

/-- **Theorem "Slots"(1)** (Paper IV (Resources) at main 556a49f3, Section 7.10): the products
over a finite list of flows, all in sink-slot form at one cut with one set of sinks, are finitely
many, up to renaming. -/
theorem slots_coversProducts (c : Cut) (A : List (Term Symbol × Term Symbol))
    (hA : ∀ e ∈ A, SinkSlotForm c e) : ∃ L : List (Term Symbol), CoversProducts A L := by
  let E : Fin A.length → Term Symbol × Term Symbol := fun i => A.get i
  have hEA : ∀ i, E i ∈ A := fun i => List.get_mem A i
  have hAE : ∀ k ∈ A, ∃ i, E i = k := fun k hk => List.mem_iff_get.mp hk
  obtain ⟨M, hM⟩ := slots_word_flows_cover (E := E) (J := fun _ => True)
    (fun i _ => Or.inl (hA _ (hEA i))) (js₀ := List.finRange A.length)
    fun i _ => List.mem_finRange i
  exact ⟨M, (coversWords_iff hEA hAE M).mp fun j js a b hf =>
    hM j js trivial (fun _ _ => trivial) a b hf⟩

end GradedFlows
end Contraction
