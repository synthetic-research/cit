import TranscendentalSyntaxMathlib.Unification.CutHeights
import TranscendentalSyntaxMathlib.Width.Cells
import TranscendentalSyntaxMathlib.Width.RepeatingContexts
import TranscendentalSyntaxMathlib.Width.TreeParts

/-!
# Repeating one context: heights

Proposition 7.18 "Repeating one context" (RES-121) of Paper IV (Resources), Section 7.8, second
claim, by the paragraph "Heights" of its proof (Appendix A.6), with no tree required: in the
setting of the proposition (`RepeatSetting`), when the closing of the context is solvable, one
`H` bounds the least heights of all the solvable `G_n` (`exists_height_bound`). The matchings
`G_n` and the first claim are in `Width/RepeatingContexts.lean`, and
`exists_period_and_height_bound` states the two claims together.

The paper cuts `G_n` at the two links of each copy `C_i` of the context, and reads the arguments
of `C_i` under a principal unifier of `G_n` off a principal unifier of `C` with the arguments of
`τ` and `β` made equal to copies of `λ_{i-1}` and `ρ_{n-i}`, which are finitely many up to
renaming. Here no unifier of `G_n` is computed:

* **Least heights, one argument at a time** (`hasGroundUnifier_of_forall`): a solvable
  interaction has a ground unifier within height `d` when each of its arguments has height at
  most `d` under some unifier, one for each argument. This is the fact "Least heights" of
  Appendix A.6, read argument by argument, through a principal unifier
  (`Unifiers.Principal.height_subst_le`). `Width/StepCycleDecision.lean` has the least height
  (`leastHeight`) and the fact itself (`hasGroundUnifier_iff_leastHeight_le`), whose `←`
  direction is the same construction; they are not used here, since they need decidable
  equality of symbols and a decidable `R`. With those instances, `exists_height_bound` bounds
  `leastHeight P R G_n`.
* **Values with one argument within a height** (`Part.ValuesWithin`): values at the two ends of a
  part under a unifier under which the argument at one given occurrence has height at most `K`.
  Unifiers of the two parts of a join glue into one of the join that keeps the arguments of each
  part (`Part.exists_unifier_join`, `Width/ContextChains.lean`), so such values pass to joins and
  chains (`valuesWithin_join_left`, `valuesWithin_join_right`, `valuesWithin_chain_add`). The
  gluing is the first claim of the fact "Cutting links" of Appendix A.6, on solvability, for one
  link, read on values; its second claim, on principal unifiers, is not stated.
* **Positions and numbers of copies** (`Part.occurrence_chain`, `Part.copyValues_add`,
  `Part.exists_lt_copyValues_iff`): an occurrence of a chain lies in its first part or in one of
  its copies; and when the values of copies repeat with a period `p` from `n₀` copies on, every
  number of copies has the values of a number below `n₀ + p`.
* **The sets `λ_j` and `ρ_j`** (`leftValues`, `rightValues`, `exists_values_lt`): the values at
  the exit of `A` followed by `j` copies of `C`, and at the entry of `j` copies of `C` followed
  by `B`. By the periodicity of the values of copies (`exists_copyValues_period`), some `m ≥ 1`
  has, for every `j`, some `j' < m` with the same two sets.
* **Finitely many bounded unifiers** (`exists_valuesWithin_bound`): when a property of the values
  at the two ends of a part depends on two numbers through finitely many cases, one unifier of
  the part is fixed in each case, and the largest height of an argument under one of them is a
  bound for all the cases.
* **Heights** (`exists_height_bound`): an argument of `G_n` lies in `A`, in a copy `C_i` or in
  `B`. Values at the two ends of that part, taken in the sets `λ` and `ρ` of the parts before and
  after it, come with one of the fixed unifiers, which glues with unifiers of the other parts. So
  the largest of the bounds for `A`, for `C` and for `B` bounds the least heights of all the
  solvable `G_n`.
* **Contexts of address trees** (`AddressTree.closing_eq_contextClosing`,
  `AddressTree.isContext_context`): the closing of the context of an address tree
  (`Width/TreeParts.lean`) is `contextClosing` of that context, and that context is a context
  (`IsContext`) with the top and the bottom of the closing link, by
  `IsContext.of_isMatching_contextClosing`. So the proposition applies to the contexts of the
  tree matchings of the proof of Proposition 7.17.

Readings.

* **Fixed unifiers.** The paper's bound is the largest height of an argument under principal
  unifiers of finitely many sets of equations. The bound here is the largest under one fixed
  unifier for each of finitely many cases, and it may be larger. The second claim asks for a bound
  only; the third stays by hand.
* **Grounding.** The paper's ground unifiers send the variables to `nil`, of height `0`. The
  core has no designated symbol `nil`: the ground unifiers here send the variables to the symbol
  of the literal at `τ`, also of height `0` (`Unifiers.height_subst_symbol`), so no other symbol
  and no hypothesis is needed.
* **Programmes and symbols.** As in `Width/RepeatingContexts.lean`, `P` is any family of clauses,
  of any index type, over symbols of any type, with no weights. This generalises "a finite
  programme over the infinite set of symbols of Paper III, whatever its weights".
* **No trees.** `C`, `A` and `B` are any matchings, as in `Width/RepeatingContexts.lean`.
* **All `n`.** The bound holds for every solvable `G_n`, also for `G_0`: `A` and `B` with the
  link from `α` to `β'` when both are given, a matching only when those literals are partners;
  the paper's `G_n` start at `n = 1`.
* **Computing the bound.** That the bound is computed from `A`, `B` and `C` is not formalised:
  its existence is stated.

Uses, from the core: `Interaction` with `instances`, `links`, `endpoints`, `argument`, `equations`,
`Solvable`, `occurrences`, `argument_eq_some`, `literal_eq_some` and `mem_occurrences_iff`;
`Occurrence` with `inst`, `pos`, `relabel`, `eq_mk` and `relabel_inst`; `Clause`; `Term` with
`subst`, `var`, `symbol`, `subst_comp` and `subst_rename`; `ProtectedFork.height`;
`FiniteUnification.Solves`, `Solves.compose`, `compose`; `ResourceClosure.principal_exists`.
From this package: `Width/ContextChains.lean` (`Part`, `Part.join`, `Part.join_instances`,
`Part.argument_join_of_lt`, `Part.argument_join_shift`, `Part.InRange`, `Part.EndValue`,
`Part.Values`, `Part.ValuesAt`, `Part.exists_unifier_join`, `Part.chain`, `Part.inRange_chain`,
`Part.copyValues`, `Part.copyValues_succ'`, `Part.values_chain`, `Part.values_entry_none`,
`Part.values_exit_none`), `Width/RepeatingContexts.lean` (`IsContext`, `IsContext.partners`,
`RepeatSetting`, `RepeatSetting.context`, `RepeatSetting.inRange`, `contextClosing`,
`leftChain`, `repeatMatching`, `solvable_repeatMatching_iff`, `exists_coversCopies`,
`exists_copyValues_period`, `exists_period`), `Width/Cells.lean` (`HasGroundUnifier`),
`Width/Matchings.lean` (`IsMatching`, `IsMatching.partners`, `IsMatching.disjoint`,
`le_foldr_max`), `Unification/CutHeights.lean` (`Unifiers.Principal.height_subst_le`),
`Unification/UnifierHeight.lean` (`Unifiers.height_subst_symbol`,
`Unifiers.absent_subst_symbol`), `Width/AddressTrees.lean` (`AddressTree`,
`AddressTree.toInteraction`, `AddressTree.WellFormed`, `AddressTree.Partners`,
`AddressTree.addresses`, `AddressTree.label`, `AddressTree.up`) and `Width/TreeParts.lean`
(`AddressTree.context`, `AddressTree.closingLink`, `AddressTree.closing`,
`AddressTree.isMatching_closing`). From Mathlib: `Finset.range`, `Finset.sup`, `Finset.le_sup`,
`Finset.mem_product`, `Finset.mem_range`, `Nat.strong_induction_on`. From Lean's library,
besides the rules of equality and of the connectives: `Option.map`, `Option.getD`,
`Option.map_eq_some_iff`, `List.map`, `List.foldr`, `List.mem_map`, `List.length_append`,
`List.mem_append_left`, `List.mem_append_right`, `List.mem_cons_self`, `List.mem_cons_of_mem`,
`List.mem_singleton_self`, `List.nodup_append`, `List.nodup_cons`, `List.flatMap_append`,
`List.flatMap_cons`, `List.flatMap_nil`, `List.append_nil`, `Nat.add_assoc`,
`Nat.add_lt_add_left`, `Nat.le_max_left`, `Nat.le_max_right`, `Nat.le_of_not_lt`, `Nat.le_trans`,
`Nat.lt_succ_of_lt`, `Nat.lt_succ_self`, `Nat.zero_add`, `max`, `exists_congr`, `and_congr`,
`and_congr_left` and `and_congr_right`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification ProtectedFork ResourceClosure

universe u v w
variable {ι : Type u} {Symbol : Type v} {P : ι → Clause Symbol} {R : Symbol → Prop}

/-! ## Least heights, one argument at a time -/

/-- **The arguments of an interaction have bounded heights under one substitution**: the largest
height of an argument under `ρ` bounds them all. -/
theorem exists_height_le (Γ : TranscendentalSyntax.Interaction ι) (ρ : Nat → Term Symbol) :
    ∃ K, ∀ o s, Γ.argument P o = some s → height (s.subst ρ) ≤ K := by
  refine ⟨((Γ.occurrences P).map fun o =>
    ((Γ.argument P o).map fun s => height (s.subst ρ)).getD 0).foldr max 0, fun o s hs => ?_⟩
  refine le_foldr_max (List.mem_map.mpr ⟨o, ?_, by simp [hs]⟩)
  obtain ⟨a, ha, -⟩ := Interaction.argument_eq_some.mp hs
  exact Interaction.mem_occurrences_iff.mpr ⟨_, Interaction.literal_eq_some.mp ha⟩

/-- **Least heights, one argument at a time** (the fact "Least heights" of Appendix A.6, "Cycle
rank one", read argument by argument): a solvable interaction has a ground unifier within height
`d` when each of its arguments has height at most `d` under some unifier of its equations, one
for each argument. Under a principal unifier every term has height at most its height under any
unifier (`Principal.height_subst_le`), and that unifier with its variables sent to the symbol `z`,
in the place of the paper's `nil`, is ground, with the same heights (`height_subst_symbol`). With
decidable equality of symbols and a decidable `R`, `hasGroundUnifier_iff_leastHeight_le`
(`Width/StepCycleDecision.lean`) states the fact through the least height, by the same
construction in its `←` direction. -/
theorem hasGroundUnifier_of_forall (z : Symbol) {Γ : TranscendentalSyntax.Interaction ι}
    (hs : Γ.Solvable P) {d : Nat}
    (h : ∀ o s, Γ.argument P o = some s →
      ∃ σ, Solves (Γ.equations P) σ ∧ height (s.subst σ) ≤ d) :
    HasGroundUnifier P R Γ d := by
  obtain ⟨μ, hμ⟩ := principal_exists hs
  refine ⟨compose μ fun _ => .symbol z, hμ.1.compose _,
    fun x y => Unifiers.absent_subst_symbol z y (μ x), fun o a ha _ => ?_⟩
  obtain ⟨σ, hσ, hle⟩ := h o _ (Interaction.argument_eq_some.mpr ⟨a, ha, rfl⟩)
  show height (Term.subst (fun x => Term.subst (fun _ => Term.symbol z) (μ x)) _) ≤ d
  rw [← Term.subst_comp, Unifiers.height_subst_symbol]
  exact (Unifiers.Principal.height_subst_le hμ hσ _).trans hle

/-! ## Values with one argument within a height -/

namespace Part

/-- **Values with one argument within a height**: `x` and `z` are the values at the entry and at
the exit of `p` under a unifier of its equations under which the argument at `o`, if there is one,
has height at most `K`. -/
def ValuesWithin (P : ι → Clause Symbol) (p : Part ι) (o : Occurrence) (K : Nat)
    (x z : Term Symbol) : Prop :=
  ∃ ρ, Solves (p.body.equations P) ρ ∧ EndValue P p.body p.entry ρ x ∧
    EndValue P p.body p.exit ρ z ∧ ∀ s, p.body.argument P o = some s → height (s.subst ρ) ≤ K

/-- Values within a height are values within every larger height. -/
theorem ValuesWithin.mono {p : Part ι} {o : Occurrence} {K K' : Nat} {x z : Term Symbol}
    (h : ValuesWithin P p o K x z) (hK : K ≤ K') : ValuesWithin P p o K' x z :=
  let ⟨ρ, hρ, hx, hz, hh⟩ := h
  ⟨ρ, hρ, hx, hz, fun s hs => Nat.le_trans (hh s hs) hK⟩

/-- **From the first part of a join**: values of `p` with the argument at `o` within a height,
glued with values of `q`, are values of the join with the same argument within the same height. -/
theorem valuesWithin_join_left {p q : Part ι} (hp : p.InRange) {o : Occurrence}
    (ho : o.inst < p.body.instances.length) {K : Nat} {x y z : Term Symbol}
    (h₁ : ValuesWithin P p o K x y) (h₂ : Values P q y z) : ValuesWithin P (p.join q) o K x z := by
  obtain ⟨ρ₁, h₁, hx, hy₁, hK⟩ := h₁
  obtain ⟨ρ₂, h₂, hy₂, hz⟩ := h₂
  obtain ⟨σ, hσ, hx', hz', e₁, -⟩ := exists_unifier_join hp h₁ hx hy₁ h₂ hy₂ hz
  refine ⟨σ, hσ, hx', hz', fun s hs => ?_⟩
  rw [argument_join_of_lt ho] at hs
  rw [e₁ _ _ hs]
  exact hK s hs

/-- **From the second part of a join**: values of `p`, glued with values of `q` with the argument
at `o` within a height, are values of the join with the argument at `o`, moved past the instances
of `p`, within the same height. -/
theorem valuesWithin_join_right {p q : Part ι} (hp : p.InRange) {o : Occurrence} {K : Nat}
    {x y z : Term Symbol} (h₁ : Values P p x y) (h₂ : ValuesWithin P q o K y z) :
    ValuesWithin P (p.join q) (o.relabel (p.body.instances.length + ·)) K x z := by
  obtain ⟨ρ₁, h₁, hx, hy₁⟩ := h₁
  obtain ⟨ρ₂, h₂, hy₂, hz, hK⟩ := h₂
  obtain ⟨σ, hσ, hx', hz', -, e₂⟩ := exists_unifier_join hp h₁ hx hy₁ h₂ hy₂ hz
  refine ⟨σ, hσ, hx', hz', fun s hs => ?_⟩
  rw [argument_join_shift] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := Option.map_eq_some_iff.mp hs
  rw [Term.subst_rename, e₂ _ _ hs₀]
  exact hK s₀ hs₀

/-- **Along copies**: values of a chain with the argument at one of its occurrences within a
height, followed by the values of `k` more copies, are values of the longer chain with the same
argument within the same height. -/
theorem valuesWithin_chain_add {a c : Part ι} (ha : a.InRange) (hc : c.InRange) {K : Nat}
    {w : Term Symbol} (k : Nat) {j : Nat} {o : Occurrence} {y z : Term Symbol}
    (ho : o.inst < (chain a c j).body.instances.length) (h : ValuesWithin P (chain a c j) o K w y)
    (hk : copyValues P c k y z) : ValuesWithin P (chain a c (j + k)) o K w z := by
  induction k generalizing j y with
  | zero => exact (show y = z from hk) ▸ h
  | succ k ih =>
    obtain ⟨y', hy, hk⟩ := hk
    have ho' : o.inst < (chain a c (j + 1)).body.instances.length := by
      simp only [chain, join_instances, List.length_append]
      omega
    rw [show j + (k + 1) = j + 1 + k by omega]
    exact ih ho' (valuesWithin_join_left (inRange_chain ha hc j) ho h hy) hk

/-! ## Positions and numbers of copies -/

/-- An occurrence at an instance `≥ k` is an occurrence moved past `k` instances. -/
theorem exists_eq_relabel {o : Occurrence} {k : Nat} (h : k ≤ o.inst) :
    ∃ o' : Occurrence, o = o'.relabel (k + ·) :=
  ⟨⟨o.inst - k, o.pos⟩, Occurrence.eq_mk (by show o.inst = k + (o.inst - k); omega) rfl⟩

/-- **Where an occurrence of a chain lies**: at an instance of its first part, or at an instance
of the copy that follows the first `i` copies, for some `i < n`. -/
theorem occurrence_chain {a c : Part ι} {n : Nat} {o : Occurrence}
    (ho : o.inst < (chain a c n).body.instances.length) :
    o.inst < a.body.instances.length ∨ ∃ i < n, ∃ o' : Occurrence,
      o = o'.relabel ((chain a c i).body.instances.length + ·) ∧
        o'.inst < c.body.instances.length := by
  induction n with
  | zero => exact Or.inl ho
  | succ n ih =>
    by_cases h : o.inst < (chain a c n).body.instances.length
    · rcases ih h with h' | ⟨i, hi, o', e, ho'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, o', e, ho'⟩
    · obtain ⟨o', rfl⟩ := exists_eq_relabel (Nat.le_of_not_lt h)
      refine Or.inr ⟨n, Nat.lt_succ_self n, o', rfl, ?_⟩
      simp only [chain, join_instances, List.length_append, Occurrence.relabel_inst] at ho
      omega

/-- **The values of `j + k` copies** are those of `j` copies followed by those of `k` more. -/
theorem copyValues_add {c : Part ι} (j : Nat) {k : Nat} {x z : Term Symbol} :
    copyValues P c (j + k) x z ↔ ∃ y, copyValues P c j x y ∧ copyValues P c k y z := by
  induction k generalizing z with
  | zero => simp [copyValues]
  | succ k ih =>
    rw [← Nat.add_assoc, copyValues_succ']
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨y, hy, hyw⟩ := ih.mp hw
      exact ⟨y, hy, copyValues_succ'.mpr ⟨w, hyw, hwz⟩⟩
    · rintro ⟨y, hy, h⟩
      obtain ⟨w, hyw, hwz⟩ := copyValues_succ'.mp h
      exact ⟨w, ih.mpr ⟨y, hy, hyw⟩, hwz⟩

/-- **Finitely many numbers of copies**: when the values of copies repeat with a period `p ≥ 1`
from `n₀` copies on, every number of copies has the values of a number below `n₀ + p`. -/
theorem exists_lt_copyValues_iff {c : Part ι} {n₀ p : Nat} (hp : 1 ≤ p)
    (h : ∀ n ≥ n₀, ∀ x y, copyValues P c (n + p) x y ↔ copyValues P c n x y) (j : Nat) :
    ∃ j' < n₀ + p, ∀ x y, copyValues P c j x y ↔ copyValues P c j' x y := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < n₀ + p
    · exact ⟨j, hj, fun _ _ => Iff.rfl⟩
    · obtain ⟨j', hj', e⟩ := ih (j - p) (by omega)
      refine ⟨j', hj', fun x y => ?_⟩
      rw [show j = j - p + p by omega]
      exact (h (j - p) (by omega) x y).trans (e x y)

end Part

/-! ## Finitely many bounded unifiers -/

/-- **One bound for finitely many cases**: if `S i k` depends on `i` and `k` only through
finitely many cases, there is one `K` such that, whenever `p` has values `x` and `z` with
`S i k x z`, it has values `x'` and `z'` with `S i k x' z'` under a unifier under which the
argument at any given occurrence has height at most `K`. In each case one unifier is fixed, if
there is one, and `K` is the largest height of an argument under one of them. -/
theorem exists_valuesWithin_bound {p : Part ι} {S : Nat → Nat → Term Symbol → Term Symbol → Prop}
    {m : Nat} (hS : ∀ i k, ∃ i' < m, ∃ k' < m, ∀ x z, S i k x z ↔ S i' k' x z) :
    ∃ K, ∀ i k o x z, S i k x z → Part.Values P p x z →
      ∃ x' z', S i k x' z' ∧ Part.ValuesWithin P p o K x' z' := by
  have h : ∀ i k, ∃ K, ∀ o x z, S i k x z → Part.Values P p x z →
      ∃ x' z', S i k x' z' ∧ Part.ValuesWithin P p o K x' z' := by
    intro i k
    by_cases hex : ∃ x z, S i k x z ∧ Part.Values P p x z
    · obtain ⟨x, z, hs, ρ, hρ, hx, hz⟩ := hex
      obtain ⟨K, hK⟩ := exists_height_le (P := P) p.body ρ
      exact ⟨K, fun o _ _ _ _ => ⟨x, z, hs, ρ, hρ, hx, hz, hK o⟩⟩
    · exact ⟨0, fun _ x z hs hv => absurd ⟨x, z, hs, hv⟩ hex⟩
  choose f hf using h
  refine ⟨((Finset.range m) ×ˢ (Finset.range m)).sup fun ik => f ik.1 ik.2,
    fun i k o x z hs hv => ?_⟩
  obtain ⟨i', hi', k', hk', e⟩ := hS i k
  obtain ⟨x', z', hs', hw⟩ := hf i' k' o x z ((e x z).mp hs) hv
  refine ⟨x', z', (e x' z').mpr hs', hw.mono ?_⟩
  exact Finset.le_sup (f := fun ik : Nat × Nat => f ik.1 ik.2) (b := (i', k'))
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi', Finset.mem_range.mpr hk'⟩)

/-! ## The sets `λ_j` and `ρ_j` -/

/-- **The values at the exit of the chain of `A` and `j` copies of `C`**: at `β` in the last copy,
or at `α` when `j = 0`. They are the instances of the paper's `λ_j`. -/
def leftValues (P : ι → Clause Symbol) (A : TranscendentalSyntax.Interaction ι)
    (α : Option Occurrence) (C : TranscendentalSyntax.Interaction ι) (τ β : Occurrence) (j : Nat)
    (x : Term Symbol) : Prop :=
  ∃ w, Part.ValuesAt P A α w ∧ Part.copyValues P ⟨C, some τ, some β⟩ j w x

/-- **The values at the entry of `j` copies of `C` followed by `B`**: at `τ` in the first copy, or
at `β'` when `j = 0`. They are the instances of the paper's `ρ_j`. -/
def rightValues (P : ι → Clause Symbol) (C : TranscendentalSyntax.Interaction ι)
    (τ β : Occurrence) (B : TranscendentalSyntax.Interaction ι) (β' : Option Occurrence) (j : Nat)
    (y : Term Symbol) : Prop :=
  ∃ z, Part.copyValues P ⟨C, some τ, some β⟩ j y z ∧ Part.ValuesAt P B β' z

/-- **The sets `λ_j` and `ρ_j` are finitely many**: when the closing of the context is solvable,
there is `m ≥ 1` such that, for every `j`, some `j' < m` has the same `λ` and the same `ρ`, by the
periodicity of the values of copies (`exists_copyValues_period`). -/
theorem exists_values_lt {C : TranscendentalSyntax.Interaction ι} {τ β : Occurrence}
    (hC : IsContext P R C τ β) (hc : (contextClosing C τ β).Solvable P)
    (A : TranscendentalSyntax.Interaction ι) (α : Option Occurrence)
    (B : TranscendentalSyntax.Interaction ι) (β' : Option Occurrence) :
    ∃ m ≥ 1, ∀ j, ∃ j' < m, (∀ x, leftValues P A α C τ β j x ↔ leftValues P A α C τ β j' x) ∧
      ∀ y, rightValues P C τ β B β' j y ↔ rightValues P C τ β B β' j' y := by
  obtain ⟨M, hM⟩ := exists_coversCopies hC hc
  obtain ⟨n₀, -, p, hp, -, hper⟩ := exists_copyValues_period hC hc hM
  refine ⟨n₀ + p, by omega, fun j => ?_⟩
  obtain ⟨j', hj', e⟩ := Part.exists_lt_copyValues_iff hp hper j
  exact ⟨j', hj', fun x => exists_congr fun w => and_congr_right fun _ => e w x,
    fun y => exists_congr fun z => and_congr_left fun _ => e y z⟩

/-! ## Heights -/

/-- **Proposition 7.18 "Repeating one context", second claim** (RES-121), by the paragraph
"Heights" of its proof: in the setting of the proposition, with no tree required, for a context `C`
whose closing is solvable, the least heights of the solvable `G_n` are bounded. The condition
`HasGroundUnifier P R Γ H` is that of Lemma 7.1(2) ("Clashes and cycles", RES-071) at `d = H`, and
the least `d` for which it holds is the least height of `Γ` (Section 7.1), so `H` bounds the least
heights of all the solvable `G_n`. The ground unifiers send the variables to the symbol of the
literal at `τ`, in the place of the paper's `nil`. With decidable equality of symbols and a
decidable `R`, `H` bounds `leastHeight P R G_n` (`hasGroundUnifier_iff_leastHeight_le`,
`Width/StepCycleDecision.lean`). -/
theorem exists_height_bound {A C B : TranscendentalSyntax.Interaction ι}
    {α β' : Option Occurrence} {τ β : Occurrence} (h : RepeatSetting P R A α C τ β B β')
    (hc : (contextClosing C τ β).Solvable P) :
    ∃ H, ∀ n, (repeatMatching A α C τ β B β' n).Solvable P →
      HasGroundUnifier P R (repeatMatching A α C τ β B β' n) H := by
  obtain ⟨ha, hcC⟩ := h.inRange
  obtain ⟨m, hm, hred⟩ := exists_values_lt h.context hc A α B β'
  obtain ⟨KA, hKA⟩ := exists_valuesWithin_bound (P := P) (p := ⟨A, none, α⟩) (m := m)
      (S := fun _ k _ x => rightValues P C τ β B β' k x) fun _ k => by
    obtain ⟨k', hk', -, e⟩ := hred k
    exact ⟨0, hm, k', hk', fun _ x => e x⟩
  obtain ⟨KC, hKC⟩ := exists_valuesWithin_bound (P := P) (p := ⟨C, some τ, some β⟩) (m := m)
      (S := fun i k x y => leftValues P A α C τ β i x ∧ rightValues P C τ β B β' k y)
      fun i k => by
    obtain ⟨i', hi', e, -⟩ := hred i
    obtain ⟨k', hk', -, e'⟩ := hred k
    exact ⟨i', hi', k', hk', fun x y => and_congr (e x) (e' y)⟩
  obtain ⟨KB, hKB⟩ := exists_valuesWithin_bound (P := P) (p := ⟨B, β', none⟩) (m := m)
      (S := fun i _ z _ => leftValues P A α C τ β i z) fun i _ => by
    obtain ⟨i', hi', e, -⟩ := hred i
    exact ⟨i', hi', 0, hm, fun z _ => e z⟩
  obtain ⟨_, b, -⟩ := h.context.partners
  refine ⟨max KA (max KC KB), fun n hs => hasGroundUnifier_of_forall b.symbol hs ?_⟩
  intro o s hos
  obtain ⟨x, z, hx, hxz, hz⟩ := (solvable_repeatMatching_iff h n).mp hs
  have hn := Part.inRange_chain ha hcC n
  suffices hW : ∃ K ≤ max KA (max KC KB), ∃ w w',
      Part.ValuesWithin P ((leftChain A α C τ β n).join ⟨B, β', none⟩) o K w w' by
    obtain ⟨K, hK, w, w', ρ, hρ, -, -, hh⟩ := hW
    exact ⟨ρ, hρ, Nat.le_trans (hh s hos) hK⟩
  by_cases hon : o.inst < (leftChain A α C τ β n).body.instances.length
  · rcases Part.occurrence_chain hon with hoA | ⟨i, hi, o', rfl, ho'⟩
    · -- in `A`
      obtain ⟨w', x', ⟨z', hx'z', hz'⟩, hW⟩ :=
        hKA 0 n o (.var 0) x ⟨z, hxz, hz⟩ (Part.values_entry_none.mpr hx)
      have hW' := Part.valuesWithin_chain_add ha hcC n (j := 0) hoA hW hx'z'
      rw [Nat.zero_add] at hW'
      exact ⟨KA, Nat.le_max_left _ _, w', .var 0,
        Part.valuesWithin_join_left hn hon hW' (Part.values_exit_none.mpr hz')⟩
    · -- in the copy of `C` after the first `i` copies
      obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - i - 1, by omega⟩
      obtain ⟨y', h₁, h₂⟩ := (Part.copyValues_add (i + 1)).mp hxz
      obtain ⟨y, hxy, hv⟩ := Part.copyValues_succ'.mp h₁
      obtain ⟨x', y'', ⟨⟨x₀, hx₀, hx₀x'⟩, z', hy''z', hz'⟩, hW⟩ :=
        hKC i k o' y y' ⟨⟨x, hx, hxy⟩, z, h₂, hz⟩ hv
      have hL : Part.Values P (leftChain A α C τ β i) (.var 0) x' :=
        (Part.values_chain ha hcC i).mpr ⟨x₀, Part.values_entry_none.mpr hx₀, hx₀x'⟩
      have hlt : (o'.relabel ((leftChain A α C τ β i).body.instances.length + ·)).inst <
          (leftChain A α C τ β (i + 1)).body.instances.length := by
        show (leftChain A α C τ β i).body.instances.length + o'.inst <
          ((leftChain A α C τ β i).body.instances ++ C.instances).length
        rw [List.length_append]
        exact Nat.add_lt_add_left ho' _
      have hW' := Part.valuesWithin_chain_add ha hcC k hlt
        (Part.valuesWithin_join_right (Part.inRange_chain ha hcC i) hL hW) hy''z'
      exact ⟨KC, Nat.le_trans (Nat.le_max_left KC KB) (Nat.le_max_right KA _), .var 0, .var 0,
        Part.valuesWithin_join_left hn hon hW' (Part.values_exit_none.mpr hz')⟩
  · -- in `B`
    obtain ⟨o', rfl⟩ := Part.exists_eq_relabel (Nat.le_of_not_lt hon)
    obtain ⟨z', z'', ⟨x', hx', hx'z'⟩, hW⟩ :=
      hKB n 0 o' z (.var 0) ⟨x, hx, hxz⟩ (Part.values_exit_none.mpr hz)
    have hL : Part.Values P (leftChain A α C τ β n) (.var 0) z' :=
      (Part.values_chain ha hcC n).mpr ⟨x', Part.values_entry_none.mpr hx', hx'z'⟩
    exact ⟨KB, Nat.le_trans (Nat.le_max_right KC KB) (Nat.le_max_right KA _), .var 0, z'',
      Part.valuesWithin_join_right hn hL hW⟩

/-- **Proposition 7.18 "Repeating one context"** (RES-121), both claims: in the setting of the
proposition, with no tree required, for a context `C` whose closing is solvable, there are
`n₀ ≥ 1` and `p ≥ 1` such that, for `n ≥ n₀`, `G_{n+p}` is solvable exactly when `G_n` is
(`exists_period`); and one `H` bounds the least heights of the solvable `G_n`
(`exists_height_bound`). -/
theorem exists_period_and_height_bound {A C B : TranscendentalSyntax.Interaction ι}
    {α β' : Option Occurrence} {τ β : Occurrence} (h : RepeatSetting P R A α C τ β B β')
    (hc : (contextClosing C τ β).Solvable P) :
    (∃ n₀ ≥ 1, ∃ p ≥ 1, ∀ n ≥ n₀,
      ((repeatMatching A α C τ β B β' (n + p)).Solvable P ↔
        (repeatMatching A α C τ β B β' n).Solvable P)) ∧
      ∃ H, ∀ n, (repeatMatching A α C τ β B β' n).Solvable P →
        HasGroundUnifier P R (repeatMatching A α C τ β B β' n) H :=
  ⟨exists_period h hc, exists_height_bound h hc⟩

/-! ## Contexts of address trees -/

/-- **A matching closed by one link is a context**: when `C` with the link from `β` to `τ` is a
matching, `C` is a context with top `τ` and bottom `β`. -/
theorem IsContext.of_isMatching_contextClosing {C : TranscendentalSyntax.Interaction ι}
    {τ β : Occurrence} (h : IsMatching P R (contextClosing C τ β)) : IsContext P R C τ β := by
  have hl : (contextClosing C τ β).links = C.links ++ [(β, τ)] := rfl
  have he : (contextClosing C τ β).endpoints = C.endpoints ++ [β, τ] := by
    simp only [Interaction.endpoints, hl, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  have hn := h.disjoint
  rw [he] at hn
  obtain ⟨hC, hβτ, hd⟩ := List.nodup_append.mp hn
  refine ⟨⟨fun l hl' => h.partners l (by rw [hl]; exact List.mem_append_left _ hl'), hC⟩,
    fun e => (List.nodup_cons.mp hβτ).1 (e ▸ List.mem_singleton_self β),
    fun hτ => hd τ hτ τ (List.mem_cons_of_mem β (List.mem_singleton_self τ)) rfl,
    fun hβ => hd β hβ β List.mem_cons_self rfl,
    h.partners (β, τ) (by rw [hl]; exact List.mem_append_right _ (List.mem_singleton_self _))⟩

namespace AddressTree

variable {α : Type w} [DecidableEq α]

/-- **The closing of the context of an address tree** (`Width/TreeParts.lean`) is
`contextClosing` of that context, with the top and the bottom of the closing link. -/
theorem closing_eq_contextClosing (T : AddressTree ι α) (g c₀ : List α) (x' : α) :
    T.closing g c₀ x' = contextClosing (T.context g c₀ x').toInteraction
      (T.closingLink g c₀ x').2 (T.closingLink g c₀ x').1 := rfl

/-- **The contexts of address trees are contexts**, with the top and the bottom of the closing
link, under the hypotheses of `isMatching_closing`: an address `g` other than the root, and a
descendant `x' :: (c₀ ++ g)` with the index of `g` and the position of its link to its parent. -/
theorem isContext_context {T : AddressTree ι α} (hT : T.WellFormed) (hp : T.Partners P R)
    {g c₀ : List α} {x' : α} (hg : g ∈ T.addresses) (hg₀ : g ≠ [])
    (hw : x' :: (c₀ ++ g) ∈ T.addresses)
    (hkey : T.label (x' :: (c₀ ++ g)) = T.label g ∧ T.up (x' :: (c₀ ++ g)) = T.up g) :
    IsContext P R (T.context g c₀ x').toInteraction (T.closingLink g c₀ x').2
      (T.closingLink g c₀ x').1 :=
  IsContext.of_isMatching_contextClosing
    (closing_eq_contextClosing T g c₀ x' ▸ isMatching_closing hT hp hg hg₀ hw hkey)

end AddressTree

end Matchings
end Contraction
