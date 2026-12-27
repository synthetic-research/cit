import TranscendentalSyntaxMathlib.Unification.CutHeights
import TranscendentalSyntaxMathlib.Width.ClosingValues
import TranscendentalSyntaxMathlib.Width.MachineWords
import TranscendentalSyntaxMathlib.Width.TokenWalks

/-!
# Heights of doubling machines

Theorem 7.35 ("Doubling machines") of Paper IV (Resources) at main 53df42cb, Section 7.10
("Slots and doubling"), in part, for a doubling machine `P` without halving slots, on `{b}`:
(d) ⟹ (b) ⟹ (c) ⟹ (d) of (1), and the upper bounds on the least `d` of (2).

* **Ground values, backwards** (`MachineFlow.exists_ground_left`, `swap_ground_step`,
  `DoublingMachine.exists_valuePairs`): along a word, ground values are chosen from its end, by
  Lemma "Levels" read on instances. At each step the right value has the term `Y_j^[k'_j]` at each
  slot `j`, for `k' = T_f(k)`, and the left value is `t[ρ]`, where `ρ` gives each variable `x` the
  value `W_x^[a_k(x)]`, with `W_x` the term `Y_j` of the slot `j` of `t'` whose variable lies in the
  piece of `x`, and the symbol `b` when there is none. Every slot then has height at most `B` when
  every level is at most `B` and every variable `u` of a pair slot has `a_k(u) + 1 ≤ B`: without
  halving slots, a variable of a pair slot lies in the piece of a double slot of `t'`, whose level
  is `a_k + 1`, or in a piece that holds no slot of `t'`.
* **Heights** (`DoublingMachine.satisfiesHeight_of_le`,
  `DoublingMachine.satisfiesHeight_of_bddAbove`,
  `DoublingMachine.satisfiesHeight_of_pieceLevel_ne`): so `P` satisfies `H_{r+B}`; with bounded
  levels, `H_{r+L+1}`, which gives (d) ⟹ (b); and `H_{r+L}` when no variable `u` of a pair slot
  of a flow `f` has `a_{T_w(0)}(u) = L`.
* **Finitely many flows** (`FiniteWordFlows`, `finiteWordFlows_of_uniformHeight`,
  `DoublingMachine.bddAbove_levels_of_finiteWordFlows`): (c) reads "some finite list of terms
  holds the flow of every word, up to renaming". `UH` gives it for finitely many flows
  (Proposition "Route flows"(1)), and it bounds the levels: the right argument of the flow of a
  word with a letter other than `S` is `u(T_w(0))`, up to renaming, at least `r + T_w(0)_s` high.

Uses, from the core: `Term`, `Term.subst`, `Term.Absent`; `GroundBasis.Instance`, `Variant`,
`Instance.refl`; `ResourceInteraction.programme`; `ProtectedFork.height`. From this package:
`Width/MachineFlows.lean` (`DoublingMachine`, `DoublingMachine.NoHalving`, `MachineFlow`, `Halving`,
`SlotJoined`, `SlotLinked`, `slotAt`, `pairBit`, `slotVar`, `fullTerm`, `fullTerm_congr`, `dbls`,
`bar`, `bar_bar`, `bar_lt`, `swapHalves_fullTerm`, `two_pow_succ_eq`), `Width/SlotForms.lean`
(`IsSwap`), `Width/MachineLevels.lean` (`KeptSlot`, `pieceLevel`, `mem_pieceSlots`, `flowLevels`,
`swapLevels`, `uTerm`, `wordLevels`, `levels`, `largestLevel`, `letterLevels_self`,
`letterLevels_of_ne`, `wordLevels_concat`, `wordLevels_swaps`, `SlotJoined.mono`,
`MachineFlow.instance_left_pieces`, `MachineFlow.subst_right_pieces`, `instance_uTerm_iff`,
`slots_of_eq`, `swap_step`, `pieceLevel_eq_of_slotJoined`), `Width/TokenGraph.lean`
(`MachineFlow.eq_of_slotJoined`), `Width/TokenWalks.lean` (`isGreatest_largestLevel`),
`Width/MachineWords.lean` (`DoublingMachine.exists_flowOf`, `DoublingMachine.variant_of_flowOf`),
`Width/SharedValues.lean` (`FlowOf`), `Width/ProgrammeWords.lean` (`pathOfWord`,
`isRoute_of_realizes`), `Width/GroundRoutes.lean` (`valuePairs`, `ValueStep`, `GroundWithin`,
`absent_subst_of_ground`), `Width/ClosingValues.lean` (`OneSymbol.satisfiesHeight_iff_routeValues`),
`Width/RouteHeights.lean` (`OneSymbol.route_flows_cover_of_height`), `Width/RouteFlows.lean`
(`oneSymbol_flowsOn`, `hasPosition_flowsOn`), `Width/WordMatchings.lean` (`flowsOn`),
`Width/Matchings.lean` (`SatisfiesHeight`, `UniformHeight`) and `Unification/CutHeights.lean`
(`height_le_height_subst`). From Mathlib: `Finset.sup_le`, `Relation.EqvGen.equivalence`,
`List.reverseRecOn`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourceInteraction GroundBasis

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Heights of doubles and of full terms -/

/-- `z^[n]` is `n` higher than `z`. -/
theorem height_dbls (z : Term Symbol) :
    ∀ n : Nat, ProtectedFork.height (dbls n z) = n + ProtectedFork.height z
  | 0 => (Nat.zero_add _).symm
  | n + 1 => by
    show 1 + max (ProtectedFork.height (dbls n z)) (ProtectedFork.height (dbls n z)) = _
    rw [Nat.max_self, height_dbls z n]
    omega

/-- A variable absent from `z` is absent from `z^[n]`. -/
theorem absent_dbls {y : Nat} {z : Term Symbol} (h : Term.Absent y z) :
    ∀ n : Nat, Term.Absent y (dbls n z)
  | 0 => h
  | n + 1 => ⟨absent_dbls h n, absent_dbls h n⟩

/-- A variable absent from `z^[n]` is absent from `z`. -/
theorem absent_of_absent_dbls {y : Nat} {z : Term Symbol} :
    ∀ n : Nat, Term.Absent y (dbls n z) → Term.Absent y z
  | 0, h => h
  | n + 1, h =>
    absent_of_absent_dbls n (show Term.Absent y (dbls n z) ∧ Term.Absent y (dbls n z) from h).1

/-- The term full to depth `r` whose slots have height at most `B` has height at most `r + B`. -/
theorem height_fullTerm_le {B : Nat} :
    ∀ (r : Nat) {g : Nat → Term Symbol}, (∀ s, s < 2 ^ r → ProtectedFork.height (g s) ≤ B) →
      ProtectedFork.height (fullTerm r g) ≤ r + B
  | 0, g, h => by
    show ProtectedFork.height (g 0) ≤ 0 + B
    rw [Nat.zero_add]
    exact h 0 (Nat.two_pow_pos 0)
  | r + 1, g, h => by
    have h2 := two_pow_succ_eq r
    have h1 := height_fullTerm_le r (g := g) fun s hs => h s (by omega)
    have h1' := height_fullTerm_le r (g := fun s => g (2 ^ r + s)) fun s hs => h _ (by omega)
    show 1 + max (ProtectedFork.height (fullTerm r g))
      (ProtectedFork.height (fullTerm r fun s => g (2 ^ r + s))) ≤ r + 1 + B
    have := Nat.max_le.mpr ⟨h1, h1'⟩
    omega

/-- A slot of the term full to depth `r` lies `r` below its top. -/
theorem le_height_fullTerm :
    ∀ (r : Nat) (g : Nat → Term Symbol) {s : Nat}, s < 2 ^ r →
      r + ProtectedFork.height (g s) ≤ ProtectedFork.height (fullTerm r g)
  | 0, g, s, hs => by
    obtain rfl : s = 0 := by simpa using hs
    exact Nat.le_of_eq (Nat.zero_add _)
  | r + 1, g, s, hs => by
    have h2 := two_pow_succ_eq r
    show r + 1 + _ ≤ 1 + max (ProtectedFork.height (fullTerm r g))
      (ProtectedFork.height (fullTerm r fun s => g (2 ^ r + s)))
    by_cases h : s < 2 ^ r
    · have h1 := le_height_fullTerm r g h
      have := Nat.le_max_left (ProtectedFork.height (fullTerm r g))
        (ProtectedFork.height (fullTerm r fun s => g (2 ^ r + s)))
      omega
    · have h1 : r + ProtectedFork.height (g (2 ^ r + (s - 2 ^ r))) ≤
          ProtectedFork.height (fullTerm r fun s => g (2 ^ r + s)) :=
        le_height_fullTerm r (fun s => g (2 ^ r + s)) (by omega)
      rw [show 2 ^ r + (s - 2 ^ r) = s by omega] at h1
      have := Nat.le_max_right (ProtectedFork.height (fullTerm r g))
        (ProtectedFork.height (fullTerm r fun s => g (2 ^ r + s)))
      omega

/-- A variable absent from every slot is absent from the full term. -/
theorem absent_fullTerm {y : Nat} :
    ∀ (r : Nat) {g : Nat → Term Symbol}, (∀ s, s < 2 ^ r → Term.Absent y (g s)) →
      Term.Absent y (fullTerm r g)
  | 0, g, h => h 0 (Nat.two_pow_pos 0)
  | r + 1, g, h => by
    have h2 := two_pow_succ_eq r
    exact ⟨absent_fullTerm r fun s hs => h s (by omega),
      absent_fullTerm r (g := fun s => g (2 ^ r + s)) fun s hs => h _ (by omega)⟩

/-- **A full term with ground slots of height at most `B` is ground within height `r + B`.** -/
theorem groundWithin_fullTerm {r B : Nat} {g : Nat → Term Symbol}
    (h : ∀ s, s < 2 ^ r → (∀ y, Term.Absent y (g s)) ∧ ProtectedFork.height (g s) ≤ B) :
    Matchings.GroundWithin (r + B) (fullTerm r g) :=
  ⟨fun y => absent_fullTerm r fun s hs => (h s hs).1 y,
    height_fullTerm_le r fun s hs => (h s hs).2⟩

/-- `u(k)` has height at least `r + k_s`, for each slot `s`. -/
theorem le_height_uTerm {r : Nat} {k : Nat → Nat} {s : Nat} (hs : s < 2 ^ r) :
    r + k s ≤ ProtectedFork.height (uTerm (Symbol := Symbol) r k) := by
  have h := le_height_fullTerm r (fun s => dbls (k s) (Term.var (Symbol := Symbol) s)) hs
  rw [height_dbls] at h
  exact Nat.le_trans (Nat.le_of_eq (by rfl)) h

/-- An instance is at least as high as the term. -/
theorem height_le_of_instance {x y : Term Symbol} (h : Instance x y) :
    ProtectedFork.height y ≤ ProtectedFork.height x := by
  obtain ⟨ρ, rfl⟩ := h
  exact Unifiers.height_le_height_subst ρ y

/-- `a_k(v)` is at most any bound of the entries of `k`. -/
theorem pieceLevel_le {r B : Nat} {t : Term Symbol} {k : Nat → Nat}
    (hk : ∀ s, s < 2 ^ r → k s ≤ B) (v : Nat) : pieceLevel r t k v ≤ B :=
  Finset.sup_le fun s hs => Nat.le_trans (Nat.sub_le _ _) (hk s (mem_pieceSlots.mp hs).1)

/-! ## Ground values, backwards -/

section Flow

variable {r : Nat} {f : Term Symbol × Term Symbol}

/-- **The backward step of a machine flow, on ground values within a height.** Let `f` be a machine
flow without halving slots and `k` a vector whose entries are at most `B`, such that each variable
`x` of a pair slot of `t` has `a_k(x) + 1 ≤ B`. For ground terms `Y_j` of height at most
`B - T_f(k)_j`, some `ρ` makes `t'[ρ]` the term with `Y_j^[T_f(k)_j]` at each slot `j`, and `t[ρ]`
the term with `X_s^[k_s]` at each slot `s`, for ground terms `X_s` of height at most `B - k_s`. -/
theorem MachineFlow.exists_ground_left (hf : MachineFlow r f)
    (hh : ∀ j, j < 2 ^ r → ¬ Halving r f j) (c : Symbol) {k : Nat → Nat} {B : Nat}
    (hk : ∀ s, s < 2 ^ r → k s ≤ B)
    (hpair : ∀ s x, s < 2 ^ r → pairBit (slotAt r f.1 s) = 1 →
      ¬ Term.Absent x (slotAt r f.1 s) → pieceLevel r f.1 k x + 1 ≤ B)
    {Y : Nat → Term Symbol}
    (hY : ∀ j, j < 2 ^ r → (∀ y, Term.Absent y (Y j)) ∧
      flowLevels r f k j + ProtectedFork.height (Y j) ≤ B) :
    ∃ ρ : Nat → Term Symbol,
      f.2.subst ρ = (fullTerm r fun j => dbls (flowLevels r f k j) (Y j)) ∧
      ∃ X : Nat → Term Symbol, f.1.subst ρ = (fullTerm r fun s => dbls (k s) (X s)) ∧
        ∀ s, s < 2 ^ r → (∀ y, Term.Absent y (X s)) ∧ k s + ProtectedFork.height (X s) ≤ B := by
  classical
  have heq := Relation.EqvGen.equivalence (SlotLinked r f.1 (KeptSlot r f.1 k))
  have huniq : ∀ {x j j'}, j < 2 ^ r → j' < 2 ^ r →
      SlotJoined r f.1 (KeptSlot r f.1 k) x (slotVar (slotAt r f.2 j)) →
      SlotJoined r f.1 (KeptSlot r f.1 k) x (slotVar (slotAt r f.2 j')) → j = j' := by
    intro x j j' hj hj' h h'
    by_contra hne
    exact hf.apart j j' hj hj' hne
      (SlotJoined.mono (fun _ _ => trivial) (heq.trans (heq.symm h) h'))
  obtain ⟨W, hW1, hW2, hW3⟩ : ∃ W : Nat → Term Symbol,
      (∀ j, j < 2 ^ r → W (slotVar (slotAt r f.2 j)) = Y j) ∧
      (∀ x x', SlotJoined r f.1 (KeptSlot r f.1 k) x x' → W x = W x') ∧
      ∀ x, (∀ y, Term.Absent y (W x)) ∧
        pieceLevel r f.1 k x + ProtectedFork.height (W x) ≤ B ∧
        ((∃ s, s < 2 ^ r ∧ pairBit (slotAt r f.1 s) = 1 ∧ ¬ Term.Absent x (slotAt r f.1 s)) →
          pieceLevel r f.1 k x + ProtectedFork.height (W x) + 1 ≤ B) := by
    refine ⟨fun x => if h : ∃ j, j < 2 ^ r ∧
        SlotJoined r f.1 (KeptSlot r f.1 k) x (slotVar (slotAt r f.2 j))
        then Y h.choose else .symbol c,
      fun j hj => ?_, fun x x' hxx' => ?_, fun x => ?_⟩
    · dsimp only
      split
      · next h => exact congrArg Y (huniq h.choose_spec.1 hj h.choose_spec.2 (heq.refl _))
      · next h => exact absurd ⟨j, hj, heq.refl _⟩ h
    · dsimp only
      split <;> split
      · next h h' => exact congrArg Y (huniq h.choose_spec.1 h'.choose_spec.1 h.choose_spec.2
          (heq.trans hxx' h'.choose_spec.2))
      · next h h' =>
        obtain ⟨j, hj, hjx⟩ := h
        exact absurd ⟨j, hj, heq.trans (heq.symm hxx') hjx⟩ h'
      · next h h' =>
        obtain ⟨j, hj, hjx⟩ := h'
        exact absurd ⟨j, hj, heq.trans hxx' hjx⟩ h
      · rfl
    · dsimp only
      split
      · next h =>
        obtain ⟨hj, hxj⟩ := h.choose_spec
        have hlev := pieceLevel_eq_of_slotJoined hxj
        obtain ⟨hYg, hYB⟩ := hY _ hj
        unfold flowLevels at hYB
        refine ⟨hYg, by omega, fun ⟨s, hs, hpb, hxs⟩ => ?_⟩
        have hd : pairBit (slotAt r f.2 h.choose) = 1 := by
          obtain ⟨v, hv | hv⟩ := hf.right _ hj
          · rw [hv] at hxj
            have e := hf.eq_of_slotJoined (hh _ hj) hv hxj
            subst e
            exact absurd ⟨x, hv, s, hs, hpb, hxs⟩ (hh _ hj)
          · rw [hv]
            rfl
        rw [hd] at hYB
        omega
      · next h =>
        have hle := pieceLevel_le (t := f.1) hk x
        refine ⟨fun _ => trivial, ?_, fun ⟨s, hs, hpb, hxs⟩ => ?_⟩
        · show pieceLevel r f.1 k x + 0 ≤ B
          omega
        · have := hpair s x hs hpb hxs
          show pieceLevel r f.1 k x + 0 + 1 ≤ B
          omega
  have hρg : ∀ x y, Term.Absent y (dbls (pieceLevel r f.1 k x) (W x)) :=
    fun x y => absent_dbls ((hW3 x).1 y) _
  obtain ⟨X, hX⟩ := instance_uTerm_iff.mp (hf.instance_left_pieces k hW2)
  refine ⟨_, hf.subst_right_pieces k hW1, X, hX, fun s hs => ?_⟩
  have hslot := slots_of_eq hf.full_left hX hs
  refine ⟨fun y => absent_of_absent_dbls (k s) ?_, ?_⟩
  · rw [← hslot]
    exact Matchings.absent_subst_of_ground hρg y _
  · rw [← height_dbls, ← hslot]
    rcases hf.left s hs with ⟨x, hx⟩ | ⟨x, x', hx⟩
    · rw [hx]
      show ProtectedFork.height (dbls (pieceLevel r f.1 k x) (W x)) ≤ B
      rw [height_dbls]
      exact (hW3 x).2.1
    · have hpb : pairBit (slotAt r f.1 s) = 1 := by
        rw [hx]
        rfl
      have h1 := (hW3 x).2.2 ⟨s, hs, hpb, by rw [hx]; exact fun h => h.1 rfl⟩
      have h1' := (hW3 x').2.2 ⟨s, hs, hpb, by rw [hx]; exact fun h => h.2 rfl⟩
      rw [hx]
      show 1 + max (ProtectedFork.height (dbls (pieceLevel r f.1 k x) (W x)))
        (ProtectedFork.height (dbls (pieceLevel r f.1 k x') (W x'))) ≤ B
      rw [height_dbls, height_dbls]
      have := Nat.max_le.mpr (And.intro (Nat.le_sub_one_of_lt (Nat.lt_of_succ_le h1))
        (Nat.le_sub_one_of_lt (Nat.lt_of_succ_le h1')))
      omega

end Flow

/-- **The backward step of the swap**: with `Y'_s := Y_{s̄}`, the term with `Y'_s^[k_s]` at each
slot `s` and the term with `Y_s^[T_S(k)_s]` at each slot `s` are the two arguments of an instance
of the swap. -/
theorem swap_ground_step {r : Nat} (hr : 1 ≤ r) {e : Term Symbol × Term Symbol} (he : IsSwap e)
    (k : Nat → Nat) (Y : Nat → Term Symbol) :
    ∃ τ : Nat → Term Symbol,
      e.1.subst τ = (fullTerm r fun s => dbls (k s) (Y (bar r s))) ∧
      e.2.subst τ = (fullTerm r fun s => dbls (swapLevels r k s) (Y s)) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  let g : Nat → Term Symbol := fun s => dbls (swapLevels (r' + 1) k s) (Y s)
  have e1 : (fullTerm (r' + 1) fun s => dbls (k s) (Y (bar (r' + 1) s))) =
      Term.pair (fullTerm r' fun s => g (2 ^ r' + s)) (fullTerm r' g) :=
    (fullTerm_congr _ fun s hs => by simp only [g, swapLevels, bar_bar hr hs]).trans
      (swapHalves_fullTerm r' g).symm
  obtain ⟨τ, h1, h2⟩ := (swap_step he
    (· = Term.pair (fullTerm r' fun s => g (2 ^ r' + s)) (fullTerm r' g))
    (Term.pair (fullTerm r' g) (fullTerm r' fun s => g (2 ^ r' + s)))).mpr ⟨_, _, rfl, rfl⟩
  exact ⟨τ, h1.trans e1.symm, h2⟩

/-- Values along a word, followed by one more step. -/
theorem valuePairs_concat {E : ι → Term Symbol × Term Symbol} {V : Term Symbol → Prop} :
    ∀ (w : List ι) {g g' g'' : Term Symbol} (i : ι), Matchings.valuePairs E V w g g' →
      Matchings.ValueStep E V i g' g'' → Matchings.valuePairs E V (w ++ [i]) g g''
  | [], _, _, _, _, h, hs => ⟨_, h ▸ hs, rfl⟩
  | _ :: w, _, _, _, i, ⟨g₁, hs₁, hw⟩, hs => ⟨g₁, hs₁, valuePairs_concat w i hw hs⟩

section Words

variable [DecidableEq ι] {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw : ι}

/-- **Ground values along a word, chosen from its end.** When every level is at most `B` and
every variable `x` of a pair slot of a flow has `a_{T_w(0)}(x) + 1 ≤ B` for every word `w`, every
word `w` has ground values within height `r + B` that end at the term with `Y_s^[T_w(0)_s]` at
each slot `s`, for any ground terms `Y_s` of height at most `B - T_w(0)_s`. -/
theorem DoublingMachine.exists_valuePairs (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (c : Symbol) {B : Nat}
    (hk : ∀ ℓ ∈ levels r E sw, ℓ ≤ B)
    (hpair : ∀ (w : List ι) (i : ι), i ≠ sw → ∀ s x, s < 2 ^ r →
      pairBit (slotAt r (E i).1 s) = 1 → ¬ Term.Absent x (slotAt r (E i).1 s) →
        pieceLevel r (E i).1 (wordLevels r E sw w fun _ => 0) x + 1 ≤ B) :
    ∀ (w : List ι) {Y : Nat → Term Symbol}, (∀ s, s < 2 ^ r → (∀ y, Term.Absent y (Y s)) ∧
        wordLevels r E sw w (fun _ => 0) s + ProtectedFork.height (Y s) ≤ B) →
      ∃ g, Matchings.valuePairs E (Matchings.GroundWithin (r + B)) w g
        (fullTerm r fun s => dbls (wordLevels r E sw w (fun _ => 0) s) (Y s)) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ => ⟨_, rfl⟩
  | append_singleton w i ih =>
    intro Y hY
    have hkw : ∀ s, s < 2 ^ r → wordLevels r E sw w (fun _ => 0) s ≤ B :=
      fun s hs => hk _ ⟨w, s, hs, rfl⟩
    rw [wordLevels_concat] at hY ⊢
    have hV : ∀ {k : Nat → Nat} {Z : Nat → Term Symbol}, (∀ s, s < 2 ^ r →
        (∀ y, Term.Absent y (Z s)) ∧ k s + ProtectedFork.height (Z s) ≤ B) →
        Matchings.GroundWithin (r + B) (fullTerm r fun s => dbls (k s) (Z s)) :=
      fun h => groundWithin_fullTerm fun s hs =>
        ⟨fun y => absent_dbls ((h s hs).1 y) _, by rw [height_dbls]; exact (h s hs).2⟩
    by_cases hi : i = sw
    · subst hi
      rw [letterLevels_self] at hY ⊢
      have hY' : ∀ s, s < 2 ^ r → (∀ y, Term.Absent y (Y (bar r s))) ∧
          wordLevels r E i w (fun _ => 0) s + ProtectedFork.height (Y (bar r s)) ≤ B := by
        intro s hs
        obtain ⟨h1, h2⟩ := hY (bar r s) (bar_lt r s)
        refine ⟨h1, ?_⟩
        rw [show wordLevels r E i w (fun _ => 0) s =
          swapLevels r (wordLevels r E i w fun _ => 0) (bar r s) by
            unfold swapLevels
            rw [bar_bar hP.one_le hs]]
        exact h2
      obtain ⟨g, hg⟩ := ih hY'
      obtain ⟨τ, h1, h2⟩ := swap_ground_step hP.one_le hP.swap
        (wordLevels r E i w fun _ => 0) Y
      exact ⟨g, valuePairs_concat w i hg ⟨hV hY', hV hY, τ, h1, h2⟩⟩
    · rw [letterLevels_of_ne hi] at hY ⊢
      obtain ⟨ρ, h2, X, h1, hX⟩ := (hP.machine i hi).exists_ground_left (hH i hi) c hkw
        (hpair w i hi) hY
      obtain ⟨g, hg⟩ := ih hX
      exact ⟨g, valuePairs_concat w i hg ⟨hV hX, hV hY, ρ, h1, h2⟩⟩

/-- **`H_{r+B}`**: a doubling machine without halving slots satisfies `H_{r+B}` on `{b}` when
every level is at most `B` and every variable `x` of a pair slot of a flow has
`a_{T_w(0)}(x) + 1 ≤ B` for every word `w`, possibly empty. -/
theorem DoublingMachine.satisfiesHeight_of_le (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol) {B : Nat}
    (hk : ∀ ℓ ∈ levels r E sw, ℓ ≤ B)
    (hpair : ∀ (w : List ι) (i : ι), i ≠ sw → ∀ s x, s < 2 ^ r →
      pairBit (slotAt r (E i).1 s) = 1 → ¬ Term.Absent x (slotAt r (E i).1 s) →
        pieceLevel r (E i).1 (wordLevels r E sw w fun _ => 0) x + 1 ≤ B) :
    Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) (r + B) := by
  rw [(Matchings.oneSymbol_flowsOn (R := (· = b)) rfl E).satisfiesHeight_iff_routeValues]
  intro j js _ _ _
  obtain ⟨g, hg⟩ := hP.exists_valuePairs hH b hk hpair (j :: js) (Y := fun _ => .symbol b)
    fun s hs => ⟨fun _ => trivial, by
      have := hk _ ⟨j :: js, s, hs, rfl⟩
      show _ + 0 ≤ B
      omega⟩
  exact ⟨g, _, hg⟩

/-- **Theorem 7.35(1), (d) ⟹ (b)**, at the height `r + L + 1` of (2): when the levels are
bounded, a doubling machine without halving slots satisfies `H_{r+L+1}` on `{b}`. -/
theorem DoublingMachine.satisfiesHeight_of_bddAbove (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol) (h : BddAbove (levels r E sw)) :
    Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) (r + largestLevel r E sw + 1) := by
  have hL := (isGreatest_largestLevel h).2
  have hk : ∀ ℓ ∈ levels r E sw, ℓ ≤ largestLevel r E sw + 1 :=
    fun ℓ hℓ => Nat.le_succ_of_le (hL hℓ)
  have h' := hP.satisfiesHeight_of_le hH b hk fun w _ _ s x _ _ _ => Nat.succ_le_succ
    (pieceLevel_le (fun s hs => hL ⟨w, s, hs, rfl⟩) x)
  rwa [← Nat.add_assoc] at h'

/-- **In Theorem 7.35(2), the height `r + L`**: when the levels are bounded and no variable `u` of
a pair slot of a flow `f` has `a_{T_w(0)}(u) = L` for a word `w`, possibly empty, a doubling
machine without halving slots satisfies `H_{r+L}` on `{b}`. -/
theorem DoublingMachine.satisfiesHeight_of_pieceLevel_ne (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol) (h : BddAbove (levels r E sw))
    (hne : ∀ (w : List ι) (i : ι), i ≠ sw → ∀ s x, s < 2 ^ r →
      pairBit (slotAt r (E i).1 s) = 1 → ¬ Term.Absent x (slotAt r (E i).1 s) →
        pieceLevel r (E i).1 (wordLevels r E sw w fun _ => 0) x ≠ largestLevel r E sw) :
    Matchings.SatisfiesHeight (programme (flowsOn b E)) (· = b) (r + largestLevel r E sw) := by
  have hL := (isGreatest_largestLevel h).2
  refine hP.satisfiesHeight_of_le hH b (fun ℓ hℓ => hL hℓ) fun w i hi s x hs hpb hx => ?_
  have h1 := pieceLevel_le (t := (E i).1) (fun s hs => hL ⟨w, s, hs, rfl⟩) x
  have h2 := hne w i hi s x hs hpb hx
  omega

/-- **Theorem 7.35(1), (d) ⟹ (b).** -/
theorem DoublingMachine.uniformHeight_of_bddAbove (hP : DoublingMachine r E sw)
    (hH : DoublingMachine.NoHalving r E sw) (b : Symbol) (h : BddAbove (levels r E sw)) :
    Matchings.UniformHeight (programme (flowsOn b E)) (· = b) :=
  ⟨_, hP.satisfiesHeight_of_bddAbove hH b h⟩

end Words

/-! ## Finitely many flows -/

/-- **(c) of Theorem 7.35(1)**: the flows of the words are finitely many, up to renaming: some
finite list of terms holds the pair `(a, a')` of the flow `[a, a']` of every word, up to
renaming. -/
def FiniteWordFlows (E : ι → Term Symbol × Term Symbol) : Prop :=
  ∃ M : List (Term Symbol), ∀ (j : ι) (js : List ι) (a a' : Term Symbol),
    FlowOf (pathOfWord E j js) a a' → ∃ G ∈ M, Variant (.pair a a') G

/-- **Theorem 7.35(1), (b) ⟹ (c)**, for finitely many flows: when the two-literal programme of the
flows `E` satisfies `UH` on `{b}`, the flows of its words are finitely many, up to renaming
(Proposition "Route flows"(1)). -/
theorem finiteWordFlows_of_uniformHeight [Fintype ι] (b : Symbol)
    {E : ι → Term Symbol × Term Symbol}
    (h : Matchings.UniformHeight (programme (flowsOn b E)) (· = b)) : FiniteWordFlows E := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨M, hM⟩ :=
    (Matchings.oneSymbol_flowsOn (R := (· = b)) rfl E).route_flows_cover_of_height hd
  have hpos := Matchings.hasPosition_flowsOn (R := (· = b)) rfl E
  exact ⟨M, fun j js a a' hf => hM j js (hpos j) (fun j' _ => hpos j')
    (isRoute_of_realizes E j js a a' ((hf a a').mp (Instance.refl _))) a a' hf⟩

/-- **Theorem 7.35(1), (c) ⟹ (d)**: when the flows of the words of a doubling machine are
finitely many, up to renaming, its levels are bounded, by the sum of the heights of the terms of
the list: the right argument of the flow of a word `w` with a letter other than `S` is
`u(T_w(0))`, up to renaming (Lemma "Levels"), whose height is at least `r + T_w(0)_s` for each
slot `s`. -/
theorem DoublingMachine.bddAbove_levels_of_finiteWordFlows [DecidableEq ι] {r : Nat}
    {E : ι → Term Symbol × Term Symbol} {sw : ι} (hP : DoublingMachine r E sw)
    (h : FiniteWordFlows E) : BddAbove (levels r E sw) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨(M.map ProtectedFork.height).sum, ?_⟩
  rintro _ ⟨w, s, hs, rfl⟩
  cases w with
  | nil => exact Nat.zero_le _
  | cons j js =>
    by_cases hall : ∀ i ∈ j :: js, i = sw
    · rw [wordLevels_swaps r E sw hall]
      exact Nat.zero_le _
    · have hex : ∃ i ∈ j :: js, i ≠ sw := by
        by_contra hno
        exact hall fun i hi => Classical.byContradiction fun hne => hno ⟨i, hi, hne⟩
      obtain ⟨a, a', hf⟩ := hP.exists_flowOf j js
      obtain ⟨G, hG, hGv⟩ := hM j js a a' hf
      have h1 := le_height_uTerm (Symbol := Symbol)
        (k := wordLevels r E sw (j :: js) fun _ => 0) hs
      have h2 := height_le_of_instance (hP.variant_of_flowOf hex hf).1
      have h3 : ProtectedFork.height a' ≤ ProtectedFork.height (Term.pair a a') := by
        show _ ≤ 1 + max _ _
        have := Nat.le_max_right (ProtectedFork.height a) (ProtectedFork.height a')
        omega
      have h4 := height_le_of_instance hGv.2
      have h5 : ∀ M' : List (Term Symbol), G ∈ M' →
          ProtectedFork.height G ≤ (M'.map ProtectedFork.height).sum := by
        intro M' hM'
        induction M' with
        | nil => simp at hM'
        | cons G' M' ih =>
          rw [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hM' with rfl | hM''
          · exact Nat.le_add_right _ _
          · exact Nat.le_trans (ih hM'') (Nat.le_add_left _ _)
      have h6 := h5 M hG
      omega

end GradedFlows
end Contraction
