import TranscendentalSyntaxMathlib.Width.DominantPositions
import TranscendentalSyntaxMathlib.Width.FlowAndSwap
import TranscendentalSyntaxMathlib.Width.LinearArguments
import TranscendentalSyntaxMathlib.Width.OneSidedSharing

/-!
# One flow and the swap: the flows that rows 11 and 12 settle

The last sentence of Corollary 7.21 "One flow and the swap" (RES-137) of Paper IV (Resources),
Section 7.9, with its proof (Appendix A.6): the condition of the corollary (`one_flow_and_swap`,
`Width/FlowAndSwap.lean`) holds for every flow exactly when it holds for the flows
`f = [b⁻(t), b⁺(t')]` such that `t` and `t'` are both nonlinear and neither of their sets of
variables contains the other (`forall_coversWords_flowAndSwap_iff_nonlinear`). So the corollary
for one-symbol programmes holds with that condition in place of its own
(`one_flow_and_swap_nonlinear`). For every other flow, `f + S` lies in row 11 or row 12 of
Table 5 of Theorem 7.12 "Decidable fragments" (RES-082), where (H) implies `UH`, so (H) makes the
flows of the words of `f + S` finitely many, up to renaming (`coversWords_flowAndSwap_of_rows`).

* **Two literals.** In the core's two-literal programme of flows on `b`, the positions on `R` are
  `0` and `1` (`positionOn_flowsOn`), and partners sit at different positions, as complementary
  literals have opposite signs (`complementary_flowsOn`).
* **Row 11** (`oneSidedMarking_flowsOn`): when the arguments at one position of a two-literal
  programme are linear, marking that position out and the other in is a one-sided marking. When
  `t'` is linear, the positive positions of `f + S` are marked out; when `t` is, the negative
  ones.
* **Row 12** (`dominantChoice_flowsOn`): when the variables of the argument at one position of
  each index are among those of its argument at the other position, that other position is
  dominant. When the variables of `t` are among those of `t'`, the positive positions of `f + S`
  are dominant; in the converse case, the negative ones.
* **The swap.** Its two arguments are linear (`linear_rotationFlow_one`) and have the same
  variables (`mem_vars_rotationFlow_one`), so each condition on `f` is the condition on `f + S`.

Readings: "linear" is the core's `ResourceOverlay.Linear`, in which no variable occurs twice, and
the set of variables of `t` is the list `t.vars`, read with membership. The statements hold for
every set `R` that contains `b`; the paper's is `{b}`. The paragraph after the corollary also
settles more flows by rows 13 to 15; those are not formalised here.

Uses, from the core: `Clause`; `Literal` with `Complementary`; `Term` with `vars` and `Absent`;
`ResourceOverlay.Linear`; `ResourceInteraction.programme`. From this package:
`Width/RouteFlows.lean` (`literalAt`, `argAt`, `PositionOn`, `HasPosition`, `OneSymbol`,
`literalAt_flowsOn_zero`, `literalAt_flowsOn_one`, `literalAt_flowsOn_eq_some`,
`hasPosition_flowsOn`, `oneSymbol_flowsOn`), `Width/WordMatchings.lean` (`flowsOn`),
`Width/Matchings.lean` (`SatisfiesH`, `UniformHeight`), `Width/ProgrammeWords.lean` (`Partners`,
`CoversWords`), `Width/LinearArguments.lean` (`Linear.eq_of_subtermAt_var`),
`Width/OneSidedSharing.lean` (`OneSidedMarking`, `oneSidedSharing_satisfiesH_iff`),
`Width/DominantPositions.lean` (`DominantChoice`, `dominantPositions_satisfiesH_iff`),
`Width/SlotProducts.lean` (`rotationFlow`), `Width/TwoClauseCounts.lean`
(`OneSymbol.uniformHeight_iff_words`) and `Width/FlowAndSwap.lean` (`flowAndSwap`,
`rotationFlow_one`, `one_flow_and_swap`). From Mathlib: `Fintype`. From Lean's library, besides
the rules of equality and of the connectives: `decide` with `of_decide_eq_false` and
`Decidable.of_not_not`, `true` and `false`, `Option.some` with `Option.some.inj` and
`Option.some_ne_none`, `List.mem_append` and `List.mem_singleton`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourceInteraction GradedFlows

universe u v

variable {ι : Type u} {Symbol : Type v} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol}

/-- **The positions of a two-literal programme**: its positions on `R` are `0` and `1`. This is the
field `only` of `oneSymbol_flowsOn` (`Width/RouteFlows.lean`), with the same proof, in a form that
does not ask that `R` hold `b`. -/
theorem positionOn_flowsOn {i : ι} {k : Nat} (h : PositionOn (programme (flowsOn b E)) R i k) :
    k = 0 ∨ k = 1 := by
  obtain ⟨a, ha, -⟩ := h
  rcases literalAt_flowsOn_eq_some ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [Or.inl rfl, Or.inr rfl]

/-- **Partners sit at different positions** of a two-literal programme, one at `0` and the other
at `1`, as complementary literals have opposite signs. -/
theorem complementary_flowsOn {j j' : ι} {p p' : Nat} {a a' : Literal Symbol}
    (ha : literalAt (programme (flowsOn b E)) j p = some a)
    (ha' : literalAt (programme (flowsOn b E)) j' p' = some a') (hc : a.Complementary a') :
    (p = 0 ∧ p' = 1) ∨ (p = 1 ∧ p' = 0) := by
  rcases literalAt_flowsOn_eq_some ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases literalAt_flowsOn_eq_some ha' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hc.1 rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hc.1 rfl).elim

/-- **Row 11 for a two-literal programme** (the proof of Corollary 7.21 in Appendix A.6): when the
arguments at the position `o`, `0` or `1`, are linear, marking the position `o` of every index out
and the other in is a one-sided marking. -/
theorem oneSidedMarking_flowsOn {o : Nat} (ho : o = 0 ∨ o = 1)
    (hlin : ∀ i, ResourceOverlay.Linear (argAt (programme (flowsOn b E)) i o)) :
    OneSidedMarking (programme (flowsOn b E)) R fun _ p => decide (p ≠ o) where
  partners ha ha' _ hc := by
    rcases ho with rfl | rfl <;>
      rcases complementary_flowsOn ha ha' hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  out_places {j p p' ω ω' y} _ _ hm hm' hω hω' := by
    have hp : p = o := Decidable.of_not_not (of_decide_eq_false hm)
    have hp' : p' = o := Decidable.of_not_not (of_decide_eq_false hm')
    subst hp hp'
    rw [Linear.eq_of_subtermAt_var (hlin j) hω hω']

/-- **Row 12 for a two-literal programme** (the proof of Corollary 7.21 in Appendix A.6): when, in
every index, the variables of the argument at the position `1 - d` are among those of the
argument at the position `d`, `0` or `1`, choosing the position `d` of every index is a choice of
dominant positions. -/
theorem dominantChoice_flowsOn (hR : R b) {d : Nat} (hd : d = 0 ∨ d = 1)
    (hsub : ∀ i, ∀ y ∈ (argAt (programme (flowsOn b E)) i (1 - d)).vars,
      y ∈ (argAt (programme (flowsOn b E)) i d).vars) :
    DominantChoice (programme (flowsOn b E)) R fun _ => some d where
  full {j p} h := by
    obtain rfl : d = p := Option.some.inj h
    refine ⟨?_, fun q hq y hy => ?_⟩
    · rcases hd with rfl | rfl
      exacts [⟨_, literalAt_flowsOn_zero b E j, hR⟩, ⟨_, literalAt_flowsOn_one b E j, hR⟩]
    · rcases positionOn_flowsOn hq with rfl | rfl <;> rcases hd with rfl | rfl
      exacts [hy, hsub j y hy, hsub j y hy, hy]
  ne_none _ _ _ := Option.some_ne_none d
  partners ha ha' _ hc := by
    rcases hd with rfl | rfl <;>
      rcases complementary_flowsOn ha ha' hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- **The arguments of the swap are linear.** -/
theorem linear_rotationFlow_one :
    ResourceOverlay.Linear (rotationFlow 1 : Term Symbol × Term Symbol).1 ∧
      ResourceOverlay.Linear (rotationFlow 1 : Term Symbol × Term Symbol).2 := by
  rw [rotationFlow_one]
  exact ⟨⟨trivial, trivial, fun x hx => by simp only [Term.Absent] at hx ⊢; omega⟩,
    ⟨trivial, trivial, fun x hx => by simp only [Term.Absent] at hx ⊢; omega⟩⟩

/-- **The arguments of the swap have the same variables.** -/
theorem mem_vars_rotationFlow_one {y : Nat} :
    y ∈ (rotationFlow 1 : Term Symbol × Term Symbol).1.vars ↔
      y ∈ (rotationFlow 1 : Term Symbol × Term Symbol).2.vars := by
  rw [rotationFlow_one]
  simp only [Term.vars, List.mem_append, List.mem_singleton]
  exact or_comm

/-- **The flows that rows 11 and 12 settle** (Corollary 7.21, its last sentence, with its proof in
Appendix A.6): when `t` or `t'` is linear, or the variables of one of them are among those of the
other, (H) for `f + S` on `R` makes the flows of the words of `f + S` finitely many, up to
renaming, as `f + S` then lies in row 11 or row 12, where (H) implies `UH`. -/
theorem coversWords_flowAndSwap_of_rows (hR : R b) {f : Term Symbol × Term Symbol}
    (hf : ResourceOverlay.Linear f.1 ∨ ResourceOverlay.Linear f.2 ∨
      (∀ y ∈ f.1.vars, y ∈ f.2.vars) ∨ ∀ y ∈ f.2.vars, y ∈ f.1.vars)
    (hH : SatisfiesH (programme (flowsOn b (flowAndSwap f))) R) :
    ∃ M, CoversWords (flowAndSwap f) M := by
  classical
  have hU : UniformHeight (programme (flowsOn b (flowAndSwap f))) R := by
    rcases hf with h | h | h | h
    · exact ⟨_, (oneSidedSharing_satisfiesH_iff b ⟨_, oneSidedMarking_flowsOn (Or.inl rfl)
        fun c => by cases c; exacts [linear_rotationFlow_one.1, h]⟩).mp hH⟩
    · exact ⟨_, (oneSidedSharing_satisfiesH_iff b ⟨_, oneSidedMarking_flowsOn (Or.inr rfl)
        fun c => by cases c; exacts [linear_rotationFlow_one.2, h]⟩).mp hH⟩
    · exact ⟨_, (dominantPositions_satisfiesH_iff (idx := [true, false])
        (fun c => by cases c <;> simp) b ⟨_, dominantChoice_flowsOn hR (Or.inr rfl)
          fun c y hy => by cases c; exacts [mem_vars_rotationFlow_one.mp hy, h y hy]⟩).mp hH⟩
    · exact ⟨_, (dominantPositions_satisfiesH_iff (idx := [true, false])
        (fun c => by cases c <;> simp) b ⟨_, dominantChoice_flowsOn hR (Or.inl rfl)
          fun c y hy => by cases c; exacts [mem_vars_rotationFlow_one.mpr hy, h y hy]⟩).mp hH⟩
  obtain ⟨M, hM⟩ := ((oneSymbol_flowsOn hR (flowAndSwap f)).uniformHeight_iff_words hH).mp hU
  exact ⟨M, fun j js a a' hw =>
    hM j js (hasPosition_flowsOn hR _ j) (fun j' _ => hasPosition_flowsOn hR _ j') a a' hw⟩

/-- **The last sentence of Corollary 7.21 "One flow and the swap"** (RES-137) of Paper IV
(Resources), Section 7.9, with its proof in Appendix A.6: the condition of `one_flow_and_swap`
holds for every flow exactly when it holds for the flows `f = [b⁻(t), b⁺(t')]` such that `t` and
`t'` are both nonlinear and neither of their sets of variables contains the other, as every other
flow satisfies it (`coversWords_flowAndSwap_of_rows`). -/
theorem forall_coversWords_flowAndSwap_iff_nonlinear (hR : R b) :
    (∀ f : Term Symbol × Term Symbol, (∀ c c', Partners (flowAndSwap f) c c') →
      SatisfiesH (programme (flowsOn b (flowAndSwap f))) R →
        ∃ M, CoversWords (flowAndSwap f) M) ↔
      ∀ f : Term Symbol × Term Symbol, ¬ ResourceOverlay.Linear f.1 →
        ¬ ResourceOverlay.Linear f.2 → ¬ (∀ y ∈ f.1.vars, y ∈ f.2.vars) →
          ¬ (∀ y ∈ f.2.vars, y ∈ f.1.vars) → (∀ c c', Partners (flowAndSwap f) c c') →
            SatisfiesH (programme (flowsOn b (flowAndSwap f))) R →
              ∃ M, CoversWords (flowAndSwap f) M := by
  refine ⟨fun h f _ _ _ _ => h f, fun h f hpart hH => ?_⟩
  by_cases hf : ResourceOverlay.Linear f.1 ∨ ResourceOverlay.Linear f.2 ∨
      (∀ y ∈ f.1.vars, y ∈ f.2.vars) ∨ ∀ y ∈ f.2.vars, y ∈ f.1.vars
  · exact coversWords_flowAndSwap_of_rows hR hf hH
  · obtain ⟨h₁, h'⟩ := not_or.mp hf
    obtain ⟨h₂, h''⟩ := not_or.mp h'
    obtain ⟨h₃, h₄⟩ := not_or.mp h''
    exact h f h₁ h₂ h₃ h₄ hpart hH

/-- **Corollary 7.21 "One flow and the swap", with its last sentence** (RES-137) of Paper IV
(Resources), Section 7.9, for one-symbol programmes: in `one_flow_and_swap`, it suffices that the
condition hold for the flows `f = [b⁻(t), b⁺(t')]` such that `t` and `t'` are both nonlinear and
neither of their sets of variables contains the other. -/
theorem one_flow_and_swap_nonlinear (hR : R b) :
    (∀ (κ : Type) [Fintype κ] (P : κ → Clause Symbol) (E : κ → Term Symbol × Term Symbol)
      (negAt posAt : κ → Nat), OneSymbol P R b E negAt posAt →
        (∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i') →
          SatisfiesH P R → UniformHeight P R) ↔
      ∀ f : Term Symbol × Term Symbol, ¬ ResourceOverlay.Linear f.1 →
        ¬ ResourceOverlay.Linear f.2 → ¬ (∀ y ∈ f.1.vars, y ∈ f.2.vars) →
          ¬ (∀ y ∈ f.2.vars, y ∈ f.1.vars) → (∀ c c', Partners (flowAndSwap f) c c') →
            SatisfiesH (programme (flowsOn b (flowAndSwap f))) R →
              ∃ M, CoversWords (flowAndSwap f) M :=
  (one_flow_and_swap hR).trans (forall_coversWords_flowAndSwap_iff_nonlinear hR)

end Matchings
end Contraction
