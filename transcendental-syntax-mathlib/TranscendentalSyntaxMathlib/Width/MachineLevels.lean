import Mathlib.Order.Lattice.Nat
import TranscendentalSyntaxMathlib.Width.MachineFlows

/-!
# Levels of machine flows

Lemma 7.34 ("Levels") of Paper IV (Resources) at main 53df42cb, Section 7.10 ("Slots and
doubling"), for one machine flow, with the definitions of the levels before it. The words of a
doubling machine are in `Width/MachineWords.lean`.

* **Pieces and levels** (`KeptSlot`, `InPiece`, `pieceSlots`, `pieceLevel`, `flowLevels`,
  `swapLevels`, `letterLevels`, `wordLevels`, `levels`, `largestLevel`, `uTerm`). For `k ∈ ℕ^n`,
  `u(k)` is the term full to depth `r` with `z_s^[k_s]` at each slot `s`, here with `z_s := s`.
  In a machine flow `[b⁻(t), b⁺(t')]`, the piece of a variable `v` at `k` is the set of the slots
  of `t` joined to `v` in the graph that joins each slot of `t` to its variables, once the pair
  slots `s` with `k_s = 0` are taken out of it; `a_k(v)` is the largest `k_s - pr_s` over its
  slots, `0` when it is empty; `T_f(k)_j = dbl_j + a_k(v_j)`, `T_S(k)_s = k_{s̄}`, and `T_w`
  applies the maps of the letters of `w` in turn. The levels are the entries of the vectors
  `T_w(0)`, and `L` is the largest of them when they are bounded.
* **Lemma "Levels", read on instances** (`MachineFlow.rightValues_iff`): the right arguments
  `t'[ρ]` of the instances of `f` whose left argument `t[ρ]` is an instance of `u(k)` are the
  instances of `u(T_f(k))`. One direction uses only the shapes of the slots: the variables of a
  piece take one value under `ρ`, `X_s^[k_s - pr_s]` at each slot `s` of the piece
  (`MachineFlow.subst_eq_of_mem`, `MachineFlow.subst_eq_of_slotJoined`). The other gives each
  variable `x` the value `W_x^[a_k(x)]`, with `W` constant on the pieces and equal to the chosen
  value at the slot of `t'` whose variable lies in the piece; as the variables of different slots
  of `t'` lie in different components, that slot is unique.
* **Lemma "Levels"** (`MachineFlow.levels`): `u(k)` and `t`, renamed apart, unify, and for a
  principal unifier `θ`, `t'[θ]` is `u(T_f(k))`, up to renaming. For `a` apart from the flow and a
  principal unifier `θ` of `a ≐ t`, the instances of `t'[θ]` are the `t'[ρ]` with `t[ρ]` an
  instance of `a` (`instance_subst_principal_iff`).
* **Partners** (`MachineFlow.partners`): machine flows of depth `r` are partners. The paper proves
  this by a direct solution; here it follows from the lemma.

Uses, from the core: `Term.subst_var`, `Term.subst_pair`, `Term.subst_comp`,
`Term.subst_congr_of_absent`, `Term.Absent`; `FiniteUnification.Principal`, `Solves`;
`ResourceClosure.principal_exists`; `GroundBasis.Instance`, `Variant`, `Instance.refl`. From this
package: `Width/MachineFlows.lean`, `Width/SlotForms.lean` (`IsSwap`) and
`Width/DisjointProducts.lean` (`instance_iff_of_variant`). From Mathlib: `Finset.sup`,
`Finset.le_sup`, `Finset.exists_mem_eq_sup`, `Relation.EqvGen.equivalence`,
`Relation.EqvGen.mono`, `sSup` on `ℕ` and `List.reverseRecOn`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax FiniteUnification GroundBasis

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Pieces and levels -/

/-- The slot `s` of `t` is **kept** at `k`: it is not a pair slot with `k_s = 0`. -/
def KeptSlot (r : Nat) (t : Term Symbol) (k : Nat → Nat) (s : Nat) : Prop :=
  pairBit (slotAt r t s) = 0 ∨ k s ≠ 0

/-- **The slot `s` lies in the piece of the variable `v` at `k`**: the slot `s < 2^r` of `t` is
joined to `v` in the graph that joins each slot of `t` to its variables, once the pair slots with
`k_s = 0` are taken out of it. -/
def InPiece (r : Nat) (t : Term Symbol) (k : Nat → Nat) (v s : Nat) : Prop :=
  s < 2 ^ r ∧ KeptSlot r t k s ∧
    ∃ x, ¬ Term.Absent x (slotAt r t s) ∧ SlotJoined r t (KeptSlot r t k) x v

/-- **The piece of `v` at `k`**, as a finite set of slots. -/
noncomputable def pieceSlots (r : Nat) (t : Term Symbol) (k : Nat → Nat) (v : Nat) :
    Finset Nat := by
  classical
  exact (Finset.range (2 ^ r)).filter (InPiece r t k v)

/-- The slots of the piece. -/
theorem mem_pieceSlots {r : Nat} {t : Term Symbol} {k : Nat → Nat} {v s : Nat} :
    s ∈ pieceSlots r t k v ↔ InPiece r t k v s := by
  classical
  unfold pieceSlots
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- **`a_k(v)`**: the largest `k_s - pr_s` over the slots `s` of the piece of `v` at `k`, and `0`
when the piece is empty. -/
noncomputable def pieceLevel (r : Nat) (t : Term Symbol) (k : Nat → Nat) (v : Nat) : Nat :=
  (pieceSlots r t k v).sup fun s => k s - pairBit (slotAt r t s)

/-- **`T_f(k)`** for a machine flow `f = [b⁻(t), b⁺(t')]`: `T_f(k)_j = dbl_j + a_k(v_j)`. -/
noncomputable def flowLevels (r : Nat) (f : Term Symbol × Term Symbol) (k : Nat → Nat)
    (j : Nat) : Nat :=
  pairBit (slotAt r f.2 j) + pieceLevel r f.1 k (slotVar (slotAt r f.2 j))

/-- **`T_S(k)`**: `T_S(k)_s = k_{s̄}`. -/
def swapLevels (r : Nat) (k : Nat → Nat) (s : Nat) : Nat :=
  k (bar r s)

/-- **`u(k)`**: the term full to depth `r` with `z_s^[k_s]` at each slot `s`, for the variables
`z_s := s`. -/
def uTerm (r : Nat) (k : Nat → Nat) : Term Symbol :=
  fullTerm r fun s => dbls (k s) (.var s)

section Words

variable [DecidableEq ι]

/-- **The map of the letter `i`** of a doubling machine with the flows `E` and the swap index
`sw`: `T_S` for `sw`, and `T_{E i}` for the other letters. -/
noncomputable def letterLevels (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw i : ι)
    (k : Nat → Nat) : Nat → Nat :=
  if i = sw then swapLevels r k else flowLevels r (E i) k

/-- **`T_w`**: the maps of the letters of the word `w` applied in turn. -/
noncomputable def wordLevels (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι)
    (w : List ι) (k : Nat → Nat) : Nat → Nat :=
  w.foldl (fun k i => letterLevels r E sw i k) k

/-- **The levels** of a doubling machine: the entries of the vectors `T_w(0)`, for all the words
`w`, the empty one included; this changes nothing, as the one-letter word `S` has `T_S(0) = 0`. -/
def levels (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) : Set Nat :=
  {ℓ | ∃ (w : List ι) (s : Nat), s < 2 ^ r ∧ wordLevels r E sw w (fun _ => 0) s = ℓ}

/-- **`L`**, the largest level, when the levels are bounded. -/
noncomputable def largestLevel (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) : Nat :=
  sSup (levels r E sw)

/-- The map of the swap index. -/
theorem letterLevels_self (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι)
    (k : Nat → Nat) : letterLevels r E sw sw k = swapLevels r k := by
  simp [letterLevels]

/-- The map of a letter other than `S`. -/
theorem letterLevels_of_ne {r : Nat} {E : ι → Term Symbol × Term Symbol} {sw i : ι}
    (h : i ≠ sw) (k : Nat → Nat) : letterLevels r E sw i k = flowLevels r (E i) k := by
  simp [letterLevels, h]

/-- `T_{w i} = T_i ∘ T_w`. -/
theorem wordLevels_concat (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) (w : List ι)
    (i : ι) (k : Nat → Nat) :
    wordLevels r E sw (w ++ [i]) k = letterLevels r E sw i (wordLevels r E sw w k) := by
  simp only [wordLevels, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `T_w(0) = 0` for a word of swaps. -/
theorem wordLevels_swaps (r : Nat) (E : ι → Term Symbol × Term Symbol) (sw : ι) {w : List ι}
    (h : ∀ i ∈ w, i = sw) : wordLevels r E sw w (fun _ => 0) = fun _ => 0 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    rw [wordLevels_concat, ih fun i' hi' => h i' (List.mem_append_left _ hi'),
      h i (List.mem_append_right _ (List.mem_singleton_self _)), letterLevels_self]
    rfl

end Words

/-! ## The instances of `u(k)` -/

/-- **The instances of `u(k)`** are the terms full to depth `r` with a term `X_s^[k_s]` at each
slot `s`. -/
theorem instance_uTerm_iff {r : Nat} {k : Nat → Nat} {y : Term Symbol} :
    Instance y (uTerm r k) ↔ ∃ X : Nat → Term Symbol, y = fullTerm r fun s => dbls (k s) (X s) := by
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ⟨ρ, by rw [uTerm, subst_fullTerm]; simp only [subst_dbls, Term.subst_var]⟩
  · rintro ⟨X, rfl⟩
    exact ⟨X, by rw [uTerm, subst_fullTerm]; simp only [subst_dbls, Term.subst_var]⟩

/-- Every term full to depth `r` is an instance of `u(0)`. -/
theorem instance_uTerm_zero {r : Nat} {t : Term Symbol} (ht : IsFull r t) :
    Instance t (uTerm r fun _ => 0) :=
  instance_uTerm_iff.mpr ⟨slotAt r t, (fullTerm_slotAt r ht).symm⟩

/-- **Exchanging the halves of an instance of `u(k)`** gives the instances of `u(T_S(k))`. -/
theorem instance_swap_uTerm {r : Nat} (hr : 1 ≤ r) (k : Nat → Nat) (c d : Term Symbol) :
    Instance (.pair d c) (uTerm r (swapLevels r k)) ↔ Instance (.pair c d) (uTerm r k) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [instance_uTerm_iff, instance_uTerm_iff]
  constructor
  · rintro ⟨X, hX⟩
    let g : Nat → Term Symbol := fun s => dbls (k s) (X (bar (r + 1) s))
    have e : (fullTerm (r + 1) fun s => dbls (swapLevels (r + 1) k s) (X s)) =
        Term.pair (fullTerm r fun s => g (2 ^ r + s)) (fullTerm r g) :=
      (fullTerm_congr _ fun s hs => by simp only [g, swapLevels, bar_bar hr hs]).trans
        (swapHalves_fullTerm r g).symm
    rw [e] at hX
    obtain ⟨rfl, rfl⟩ := Term.pair.inj hX
    exact ⟨fun s => X (bar (r + 1) s), rfl⟩
  · rintro ⟨X, hX⟩
    obtain ⟨rfl, rfl⟩ := Term.pair.inj hX
    exact ⟨fun s => X (bar (r + 1) s), swapHalves_fullTerm r fun s => dbls (k s) (X s)⟩

/-- The instances of a pair of two different variables are the pairs. -/
theorem instance_pair_vars_iff {a b : Nat} (hab : a ≠ b) {y : Term Symbol} :
    Instance y (.pair (.var a) (.var b)) ↔ ∃ c d, y = .pair c d := by
  classical
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ⟨ρ a, ρ b, rfl⟩
  · rintro ⟨c, d, rfl⟩
    refine ⟨fun x => if x = a then c else d, ?_⟩
    simp [Ne.symm hab]

/-- **The swap step**: the right values of the swap on a set `P` of left values. -/
theorem swap_step {e : Term Symbol × Term Symbol} (he : IsSwap e) (P : Term Symbol → Prop)
    (y : Term Symbol) :
    (∃ ρ : Nat → Term Symbol, P (e.1.subst ρ) ∧ e.2.subst ρ = y) ↔
      ∃ c d, y = .pair c d ∧ P (.pair d c) := by
  classical
  obtain ⟨y₁, y₂, hne, rfl⟩ := he
  constructor
  · rintro ⟨ρ, hP, rfl⟩
    exact ⟨ρ y₂, ρ y₁, rfl, hP⟩
  · rintro ⟨c, d, rfl, hP⟩
    refine ⟨fun x => if x = y₂ then c else d, ?_, ?_⟩
    · simpa [hne] using hP
    · simp [hne]

/-! ## Lemma "Levels", read on instances -/

section Flow

variable {r : Nat} {f : Term Symbol × Term Symbol}

/-- The slots of `t` under `ρ`, when `t[ρ]` is the term full to depth `r` with `X_s^[k_s]` at each
slot `s`. -/
theorem slots_of_eq {t : Term Symbol} (ht : IsFull r t) {ρ : Nat → Term Symbol} {k : Nat → Nat}
    {X : Nat → Term Symbol} (h : t.subst ρ = fullTerm r fun s => dbls (k s) (X s)) {s : Nat}
    (hs : s < 2 ^ r) : (slotAt r t s).subst ρ = dbls (k s) (X s) := by
  rw [← slotAt_subst ht ρ hs, h, slotAt_fullTerm r _ hs]

/-- **The variables of a kept slot `s`** take the value `X_s^[k_s - pr_s]` when the slot `s` of
`t[ρ]` is `X_s^[k_s]`. -/
theorem MachineFlow.subst_eq_of_mem (hf : MachineFlow r f) {k : Nat → Nat}
    {ρ X : Nat → Term Symbol} (hX : ∀ s, s < 2 ^ r → (slotAt r f.1 s).subst ρ = dbls (k s) (X s))
    {s x : Nat} (hs : s < 2 ^ r) (hk : KeptSlot r f.1 k s) (hx : ¬ Term.Absent x (slotAt r f.1 s)) :
    ρ x = dbls (k s - pairBit (slotAt r f.1 s)) (X s) := by
  have e := hX s hs
  rcases hf.left s hs with ⟨y, hy⟩ | ⟨y, y', hy⟩
  · rw [hy] at e hx ⊢
    obtain rfl : y = x := Classical.byContradiction hx
    simpa [pairBit] using e
  · have hk' : k s ≠ 0 := Or.resolve_left hk (by simp [hy, pairBit])
    rw [hy] at e hx ⊢
    obtain ⟨m, hm⟩ : ∃ m, k s = m + 1 := ⟨k s - 1, by omega⟩
    rw [hm] at e ⊢
    obtain ⟨e₁, e₂⟩ := Term.pair.inj e
    simp only [pairBit, Nat.add_sub_cancel]
    by_cases hxy : y = x
    · subst hxy
      exact e₁
    · obtain rfl : y' = x := Classical.byContradiction fun h => hx (And.intro hxy h)
      exact e₂

/-- **The variables of a piece take one value.** -/
theorem MachineFlow.subst_eq_of_slotJoined (hf : MachineFlow r f) {k : Nat → Nat}
    {ρ X : Nat → Term Symbol} (hX : ∀ s, s < 2 ^ r → (slotAt r f.1 s).subst ρ = dbls (k s) (X s))
    {x x' : Nat} (h : SlotJoined r f.1 (KeptSlot r f.1 k) x x') : ρ x = ρ x' := by
  unfold SlotJoined at h
  induction h with
  | rel a b hab =>
    obtain ⟨s, hs, hk, ha, hb⟩ := hab
    rw [hf.subst_eq_of_mem hX hs hk ha, hf.subst_eq_of_mem hX hs hk hb]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A component of the graph on a set of slots lies in one of the graph on a larger set. -/
theorem SlotJoined.mono {t : Term Symbol} {A B : Nat → Prop} (hAB : ∀ s, A s → B s) {x x' : Nat}
    (h : SlotJoined r t A x x') : SlotJoined r t B x x' :=
  Relation.EqvGen.mono (fun _ _ ⟨s, hs, hA, ha, hb⟩ => ⟨s, hs, hAB s hA, ha, hb⟩) _ _ h

/-- Joined variables (`SlotJoined`) have the same piece, and so the same `a_k`. -/
theorem pieceLevel_eq_of_slotJoined {t : Term Symbol} {k : Nat → Nat} {v v' : Nat}
    (h : SlotJoined r t (KeptSlot r t k) v v') : pieceLevel r t k v = pieceLevel r t k v' := by
  have he := Relation.EqvGen.equivalence (SlotLinked r t (KeptSlot r t k))
  have hs : pieceSlots r t k v = pieceSlots r t k v' := Finset.ext fun s => by
    rw [mem_pieceSlots, mem_pieceSlots]
    exact ⟨fun ⟨hs, hk, x, hx, hxv⟩ => ⟨hs, hk, x, hx, he.trans hxv h⟩,
      fun ⟨hs, hk, x, hx, hxv⟩ => ⟨hs, hk, x, hx, he.trans hxv (he.symm h)⟩⟩
  unfold pieceLevel
  rw [hs]

/-- A slot of `t'` under `ρ` is `ρ(v_j)`, doubled when the slot is a double. -/
theorem MachineFlow.subst_slot_right (hf : MachineFlow r f) (ρ : Nat → Term Symbol) {j : Nat}
    (hj : j < 2 ^ r) :
    (slotAt r f.2 j).subst ρ = dbls (pairBit (slotAt r f.2 j)) (ρ (slotVar (slotAt r f.2 j))) := by
  obtain ⟨v, hv | hv⟩ := hf.right j hj <;> rw [hv] <;> rfl

/-- **Lemma "Levels", one direction**: when `t[ρ]` is an instance of `u(k)`, the term `t'[ρ]` is
an instance of `u(T_f(k))`. -/
theorem MachineFlow.instance_right_of_left (hf : MachineFlow r f) {k : Nat → Nat}
    {ρ : Nat → Term Symbol} (h : Instance (f.1.subst ρ) (uTerm r k)) :
    Instance (f.2.subst ρ) (uTerm r (flowLevels r f k)) := by
  obtain ⟨X, hX⟩ := instance_uTerm_iff.mp h
  have hX' : ∀ s, s < 2 ^ r → (slotAt r f.1 s).subst ρ = dbls (k s) (X s) :=
    fun s hs => slots_of_eq hf.full_left hX hs
  have hY : ∀ j, ∃ Y : Term Symbol, j < 2 ^ r →
      (slotAt r f.2 j).subst ρ = dbls (flowLevels r f k j) Y := by
    intro j
    by_cases hj : j < 2 ^ r
    · by_cases hne : (pieceSlots r f.1 k (slotVar (slotAt r f.2 j))).Nonempty
      · obtain ⟨s, hsm, hsup⟩ :=
          Finset.exists_mem_eq_sup _ hne fun s => k s - pairBit (slotAt r f.1 s)
        obtain ⟨hs, hk, x, hx, hxv⟩ := mem_pieceSlots.mp hsm
        refine ⟨X s, fun _ => ?_⟩
        rw [hf.subst_slot_right ρ hj, ← hf.subst_eq_of_slotJoined hX' hxv,
          hf.subst_eq_of_mem hX' hs hk hx, ← dbls_add]
        unfold flowLevels pieceLevel
        rw [hsup]
      · refine ⟨ρ (slotVar (slotAt r f.2 j)), fun _ => ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hf.subst_slot_right ρ hj]
        unfold flowLevels pieceLevel
        rw [hne, Finset.sup_empty]
        rfl
    · exact ⟨.var 0, fun h => absurd h hj⟩
  choose Y hY using hY
  refine instance_uTerm_iff.mpr ⟨Y, ?_⟩
  calc f.2.subst ρ = fullTerm r (slotAt r (f.2.subst ρ)) :=
        (fullTerm_slotAt r (isFull_subst ρ r hf.full_right)).symm
    _ = _ := fullTerm_congr r fun j hj => by rw [slotAt_subst hf.full_right ρ hj, hY j hj]

/-- Giving each variable `x` the value `W_x^[a_k(x)]`, with `W` constant on the pieces, makes
`t[ρ]` an instance of `u(k)`. -/
theorem MachineFlow.instance_left_pieces (hf : MachineFlow r f) (k : Nat → Nat)
    {W : Nat → Term Symbol} (hW : ∀ x x', SlotJoined r f.1 (KeptSlot r f.1 k) x x' → W x = W x') :
    Instance (f.1.subst fun x => dbls (pieceLevel r f.1 k x) (W x)) (uTerm r k) := by
  have heq := Relation.EqvGen.equivalence (SlotLinked r f.1 (KeptSlot r f.1 k))
  have hX : ∀ s, ∃ Xs : Term Symbol, s < 2 ^ r →
      (slotAt r f.1 s).subst (fun x => dbls (pieceLevel r f.1 k x) (W x)) = dbls (k s) Xs := by
    intro s
    by_cases hs : s < 2 ^ r
    · rcases hf.left s hs with ⟨y₀, hy⟩ | ⟨y₀, y₁, hy⟩
      · have hpb : pairBit (slotAt r f.1 s) = 0 := by simp [hy, pairBit]
        have hle : k s - pairBit (slotAt r f.1 s) ≤ pieceLevel r f.1 k y₀ :=
          Finset.le_sup (f := fun s => k s - pairBit (slotAt r f.1 s))
            (mem_pieceSlots.mpr ⟨hs, Or.inl hpb, y₀, by rw [hy]; exact fun h => h rfl,
              heq.refl _⟩)
        refine ⟨dbls (pieceLevel r f.1 k y₀ - k s) (W y₀), fun _ => ?_⟩
        rw [hy, ← dbls_add]
        simp only [Term.subst_var]
        congr 1
        omega
      · by_cases hk : k s = 0
        · exact ⟨(slotAt r f.1 s).subst _, fun _ => by rw [hk]; rfl⟩
        · have hkept : KeptSlot r f.1 k s := Or.inr hk
          have hpb : pairBit (slotAt r f.1 s) = 1 := by simp [hy, pairBit]
          have hle : k s - pairBit (slotAt r f.1 s) ≤ pieceLevel r f.1 k y₀ :=
            Finset.le_sup (f := fun s => k s - pairBit (slotAt r f.1 s))
              (mem_pieceSlots.mpr ⟨hs, hkept, y₀, by rw [hy]; exact fun h => h.1 rfl,
                heq.refl _⟩)
          have hJ : SlotJoined r f.1 (KeptSlot r f.1 k) y₀ y₁ := Relation.EqvGen.rel _ _
            ⟨s, hs, hkept, by rw [hy]; exact fun h => h.1 rfl, by rw [hy]; exact fun h => h.2 rfl⟩
          refine ⟨dbls (pieceLevel r f.1 k y₀ + 1 - k s) (W y₀), fun _ => ?_⟩
          rw [hy, ← dbls_add, show k s + (pieceLevel r f.1 k y₀ + 1 - k s) =
            pieceLevel r f.1 k y₀ + 1 by omega]
          simp only [Term.subst_pair, Term.subst_var]
          rw [← pieceLevel_eq_of_slotJoined hJ, ← hW _ _ hJ]
          rfl
    · exact ⟨.var 0, fun h => absurd h hs⟩
  choose X hX using hX
  refine instance_uTerm_iff.mpr ⟨X, ?_⟩
  calc _ = fullTerm r (slotAt r (f.1.subst fun x => dbls (pieceLevel r f.1 k x) (W x))) :=
        (fullTerm_slotAt r (isFull_subst _ r hf.full_left)).symm
    _ = _ := fullTerm_congr r fun s hs => by rw [slotAt_subst hf.full_left _ hs, hX s hs]

/-- With the same values, `t'[ρ]` has `Y_j^[T_f(k)_j]` at each slot `j` when `W` takes the value
`Y_j` at the variable of the slot `j` of `t'`. -/
theorem MachineFlow.subst_right_pieces (hf : MachineFlow r f) (k : Nat → Nat)
    {W Y : Nat → Term Symbol} (hW : ∀ j, j < 2 ^ r → W (slotVar (slotAt r f.2 j)) = Y j) :
    f.2.subst (fun x => dbls (pieceLevel r f.1 k x) (W x)) =
      fullTerm r fun j => dbls (flowLevels r f k j) (Y j) := by
  calc _ = fullTerm r (slotAt r (f.2.subst fun x => dbls (pieceLevel r f.1 k x) (W x))) :=
        (fullTerm_slotAt r (isFull_subst _ r hf.full_right)).symm
    _ = _ := fullTerm_congr r fun j hj => by
        rw [slotAt_subst hf.full_right _ hj, hf.subst_slot_right _ hj, hW j hj, ← dbls_add]
        rfl

/-- **Lemma "Levels", the other direction**: each instance of `u(T_f(k))` is `t'[ρ]` for a `ρ`
with `t[ρ]` an instance of `u(k)`. -/
theorem MachineFlow.exists_left_of_right (hf : MachineFlow r f) (k : Nat → Nat)
    {y : Term Symbol} (hy : Instance y (uTerm r (flowLevels r f k))) :
    ∃ ρ : Nat → Term Symbol, Instance (f.1.subst ρ) (uTerm r k) ∧ f.2.subst ρ = y := by
  classical
  obtain ⟨Y, rfl⟩ := instance_uTerm_iff.mp hy
  have heq := Relation.EqvGen.equivalence (SlotLinked r f.1 (KeptSlot r f.1 k))
  have huniq : ∀ {x j j'}, j < 2 ^ r → j' < 2 ^ r →
      SlotJoined r f.1 (KeptSlot r f.1 k) x (slotVar (slotAt r f.2 j)) →
      SlotJoined r f.1 (KeptSlot r f.1 k) x (slotVar (slotAt r f.2 j')) → j = j' := by
    intro x j j' hj hj' h h'
    by_contra hne
    exact hf.apart j j' hj hj' hne
      (SlotJoined.mono (fun _ _ => trivial) (heq.trans (heq.symm h) h'))
  obtain ⟨W, hW1, hW2⟩ : ∃ W : Nat → Term Symbol,
      (∀ j, j < 2 ^ r → W (slotVar (slotAt r f.2 j)) = Y j) ∧
        ∀ x x', SlotJoined r f.1 (KeptSlot r f.1 k) x x' → W x = W x' := by
    refine ⟨fun x => if h : ∃ j, j < 2 ^ r ∧
        SlotJoined r f.1 (KeptSlot r f.1 k) x (slotVar (slotAt r f.2 j))
        then Y h.choose else .var 0,
      fun j hj => ?_, fun x x' hxx' => ?_⟩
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
  exact ⟨_, hf.instance_left_pieces k hW2, hf.subst_right_pieces k hW1⟩

/-- **Lemma "Levels", read on instances** (Paper IV (Resources) at main 53df42cb, Section 7.10):
for a machine flow `f = [b⁻(t), b⁺(t')]` of depth `r` and `k ∈ ℕ^n`, the terms `t'[ρ]` with
`t[ρ]` an instance of `u(k)` are the instances of `u(T_f(k))`. -/
theorem MachineFlow.rightValues_iff (hf : MachineFlow r f) (k : Nat → Nat) (y : Term Symbol) :
    (∃ ρ : Nat → Term Symbol, Instance (f.1.subst ρ) (uTerm r k) ∧ f.2.subst ρ = y) ↔
      Instance y (uTerm r (flowLevels r f k)) := by
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    exact hf.instance_right_of_left hρ
  · exact hf.exists_left_of_right k

/-- **The right argument of a machine flow is `u(T_f(0))`, up to renaming**: they have the same
instances. -/
theorem MachineFlow.instance_right_iff (hf : MachineFlow r f) (y : Term Symbol) :
    Instance y f.2 ↔ Instance y (uTerm r (flowLevels r f fun _ => 0)) := by
  rw [← hf.rightValues_iff]
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ⟨ρ, instance_uTerm_zero (isFull_subst ρ r hf.full_left), rfl⟩
  · rintro ⟨ρ, -, rfl⟩
    exact ⟨ρ, rfl⟩

/-- The two arguments of a machine flow of depth `r ≥ 1` are pairs. -/
theorem MachineFlow.pairs (hf : MachineFlow r f) (hr : 1 ≤ r) :
    (∃ c d, f.1 = .pair c d) ∧ ∃ c d, f.2 = .pair c d := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨c, d, h, -⟩ := hf.full_left.eq_pair
  obtain ⟨c', d', h', -⟩ := hf.full_right.eq_pair
  exact ⟨⟨c, d, h⟩, c', d', h'⟩

/-- **The step of a machine flow from all the pairs**: its right values on pairs are the instances
of `u(T_f(0))`. -/
theorem MachineFlow.step_pairs (hf : MachineFlow r f) (hr : 1 ≤ r) (y : Term Symbol) :
    (∃ ρ : Nat → Term Symbol, (∃ c d, f.1.subst ρ = .pair c d) ∧ f.2.subst ρ = y) ↔
      Instance y (uTerm r (flowLevels r f fun _ => 0)) := by
  rw [← hf.instance_right_iff]
  obtain ⟨⟨c, d, hcd⟩, -⟩ := hf.pairs hr
  constructor
  · rintro ⟨ρ, -, rfl⟩
    exact ⟨ρ, rfl⟩
  · rintro ⟨ρ, rfl⟩
    exact ⟨ρ, ⟨c.subst ρ, d.subst ρ, by rw [hcd, Term.subst_pair]⟩, rfl⟩

/-- **Machine flows of depth `r` are partners** (Paper IV, the claims on doubling machines before
Lemma "Levels"): the right argument of `f` and the left argument of `f₂`, renamed apart, unify. -/
theorem MachineFlow.partners {f₂ : Term Symbol × Term Symbol} (hf : MachineFlow r f)
    (hf₂ : MachineFlow r f₂) : ∃ x, Instance x f.2 ∧ Instance x f₂.1 := by
  obtain ⟨ρ, hρ, -⟩ := hf₂.exists_left_of_right (flowLevels r f fun _ => 0) (Instance.refl _)
  exact ⟨_, (hf.instance_right_iff _).mpr hρ, ⟨ρ, rfl⟩⟩

end Flow

/-! ## Lemma "Levels" with principal unifiers -/

/-- A term `a` apart from `t`, with an instance `t[ρ]` of `a`, gives a solution of `a ≐ t` that
agrees with `ρ` off the variables of `a`. -/
theorem exists_solves_of_instance {a t : Term Symbol} {ρ : Nat → Term Symbol}
    (h : Instance (t.subst ρ) a) (hapart : ∀ x, ¬ Term.Absent x a → Term.Absent x t) :
    ∃ ν : Nat → Term Symbol, Solves [(a, t)] ν ∧ ∀ x, Term.Absent x a → ν x = ρ x := by
  classical
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun x => if Term.Absent x a then ρ x else σ x, ?_, fun x hx => by simp only [hx,
    ↓reduceIte]⟩
  intro e he
  rw [List.mem_singleton.mp he]
  show Term.subst _ a = Term.subst _ t
  calc Term.subst (fun x => if Term.Absent x a then ρ x else σ x) a = a.subst σ :=
        Term.subst_congr_of_absent fun x hx => by simp only [hx, ↓reduceIte]
    _ = t.subst ρ := hσ
    _ = Term.subst (fun x => if Term.Absent x a then ρ x else σ x) t :=
        Term.subst_congr_of_absent fun x hx => by
          have hxa : Term.Absent x a := Classical.byContradiction fun hxa => hx (hapart x hxa)
          simp only [hxa, ↓reduceIte]

/-- **The instances of `t'[θ]`** for a principal unifier `θ` of `a ≐ t`, with `a` apart from `t`
and `t'`: the terms `t'[ρ]` with `t[ρ]` an instance of `a`. -/
theorem instance_subst_principal_iff {a t t' : Term Symbol}
    (hapart : ∀ x, ¬ Term.Absent x a → Term.Absent x t ∧ Term.Absent x t')
    {θ : Nat → Term Symbol} (hθ : Principal [(a, t)] θ) (y : Term Symbol) :
    Instance y (t'.subst θ) ↔ ∃ ρ : Nat → Term Symbol, Instance (t.subst ρ) a ∧ t'.subst ρ = y := by
  constructor
  · rintro ⟨σ, rfl⟩
    have e : Term.subst θ a = Term.subst θ t := hθ.1 (a, t) (List.mem_singleton_self _)
    refine ⟨fun x => (θ x).subst σ, ⟨fun x => (θ x).subst σ, ?_⟩, (Term.subst_comp θ σ t').symm⟩
    rw [← Term.subst_comp, ← Term.subst_comp, e]
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨ν, hν, hνρ⟩ := exists_solves_of_instance hρ fun x hx => (hapart x hx).1
    obtain ⟨τ, hτ⟩ := hθ.2 ν hν
    refine ⟨τ, ?_⟩
    rw [Term.subst_comp]
    apply Term.subst_congr_of_absent
    intro x hx
    rw [← hτ x]
    exact hνρ x (Classical.byContradiction fun hxa => hx (hapart x hxa).2)

/-- **Lemma "Levels"** (Paper IV (Resources) at main 53df42cb, Section 7.10): let
`f = [b⁻(t), b⁺(t')]` be a machine flow of depth `r` and `k ∈ ℕ^n`. Then `u(k)` and `t`, renamed
apart, unify, and for a principal unifier `θ`, `t'[θ]` is `u(T_f(k))`, up to renaming. Here `a` is
`u(k)` renamed apart from the flow. -/
theorem MachineFlow.levels {r : Nat} {f : Term Symbol × Term Symbol} (hf : MachineFlow r f)
    (k : Nat → Nat) {a : Term Symbol} (ha : Variant a (uTerm r k))
    (hapart : ∀ x, ¬ Term.Absent x a → Term.Absent x f.1 ∧ Term.Absent x f.2) :
    (∃ θ, Principal [(a, f.1)] θ) ∧
      ∀ θ, Principal [(a, f.1)] θ → Variant (f.2.subst θ) (uTerm r (flowLevels r f k)) := by
  have hinst : ∀ ρ : Nat → Term Symbol,
      Instance (f.1.subst ρ) a ↔ Instance (f.1.subst ρ) (uTerm r k) :=
    fun _ => instance_iff_of_variant ha
  constructor
  · obtain ⟨ρ, hρ, -⟩ := hf.exists_left_of_right k (Instance.refl _)
    obtain ⟨ν, hν, -⟩ := exists_solves_of_instance ((hinst ρ).mpr hρ) fun x hx => (hapart x hx).1
    exact ResourceClosure.principal_exists ⟨ν, hν⟩
  · intro θ hθ
    have key : ∀ y, Instance y (f.2.subst θ) ↔ Instance y (uTerm r (flowLevels r f k)) :=
      fun y => by
        rw [instance_subst_principal_iff hapart hθ, ← hf.rightValues_iff]
        simp only [hinst]
    exact ⟨(key _).mp (Instance.refl _), (key _).mpr (Instance.refl _)⟩

end GradedFlows
end Contraction
