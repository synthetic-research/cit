import TranscendentalSyntaxMathlib.Width.GradedFlows
import TranscendentalSyntaxMathlib.Width.DisjointFlows

/-!
# Shift-graded flows and their products

Lemma "Shift-graded products" (RES-138), being placed in Paper IV (Resources) Section 7.9 ("Two
positions per index"), with the definition before it. A flow `[t, t']` is *shift-graded* when all
the places of each variable in `t` have one depth, and likewise in `t'`, and there is an integer
`sh`, its *shift*, such that each common variable sits in `t'` at its depth in `t` plus `sh`
(`ShiftGraded`). A disjoint flow (Proposition "Disjoint flows", RES-142) whose arguments have one
depth per variable is shift-graded with every shift (`shiftGraded_of_disjoint`); the paper gives it
the shift `0` (`shiftOf`). A flow that is not disjoint has one shift (`ShiftGraded.shift_unique`),
and the graded flows are the shift-graded flows of shift `0` (`shiftGraded_zero_iff`).

For flows `E_1, …, E_n` with no common variable and a principal product
`F = [u, u']` (Definition 2.4, RES-005, at main 1bc4e5e9), this module proves:

* part (1): `F` is shift-graded, and its shift can be taken to be the sum of any shifts of the
  `E_j` (`shiftGraded_product`); as placed, with the paper's shifts, if `F` is not disjoint, no
  `E_j` is and `sh(F) = sh(E_1) + … + sh(E_n)` (`shiftGraded_products`);
* part (2): `hgt(u) ≤ h + B` for every `B ≥ 0` above the numbers `-sh(F_{≤i})` of the products
  `F_{≤i}` of `E_1, …, E_i` that are not disjoint (`shiftGraded_products_left`); the least such
  `B` gives the bound as placed. It holds with `i < n` only, and with `h` bounding all the
  arguments but the right one of `E_n` (`left_height_le`);
* part (3), its mirror image, with the products `F_{≥i}` of `E_i, …, E_n`
  (`shiftGraded_products_right`), with `i > 1` only and without the left argument of `E_1`
  (`right_height_le`);
* with all shifts `0`, Proposition "Graded clauses"(2), first half (being placed in Paper IV
  Section 7 with row 14 of Table 5 of Theorem 7.12, RES-082): the statements of
  `principal_graded` and `graded_product` of `Width/GradedFlows.lean`, again
  (`principal_graded_of_shifts`, `graded_product_of_shifts`).

The proof is the truncation of `Width/GradedFlows.lean`, with one cut per link in place of one
cut for the whole path: the *levels* of the placed proof. The left argument of `E_j` is cut at
the depth `c_j` and its right argument at `c_{j+1} = c_j + sh(E_j)`, so that a common variable
keeps its remaining depth, and the two sides of each link are cut alike (`cut_step`,
`realizes_cut`). Reading the depths off the cut of a tall witness gives (1) (`levelled_bounds`).
For (2), a product `F_{≤i}` with `i < n` that is disjoint gives `u` up to renaming, by
Proposition "Disjoint flows"(1) (`disjoint_absorbs_back` of `Width/DisjointFlows.lean`); when there
is none, the cuts `c_j = h + B + sh(F_{≤ j-1})` fit every argument but the right one of `E_n`
(`realizes_cut_left`). Part (3) is the same from the right (`realizes_cut_right`). The cells of a
matching and Lemma 7.1 (RES-071), which the placed proof uses, are not needed.

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`allRules`, `allRules_mono`, `realizes` and `realizes_of_solves`; `ResourcePath.depthOK`,
`height_le_subst`; `ProtectedFork.height`; `ResourceOverlay.Disjoint`;
`ResourceClosure.principal_exists`; `FiniteUnification.Principal`, `compose`, `Solves.compose`;
`Term.subst_comp`, `Term.subst_pair`, `Term.subst_congr_of_absent`, `Term.Absent`. From
`Width/GradedFlows.lean`: `PlaceAt`, `Graded`, `flowHeight`, `maxHeight`, `depthOK_iff`,
`graded_iff_depthOK`, `not_absent_of_placeAt`, `truncate`, `truncate_subst`, `height_truncate`,
`fullTree`, `truncate_fullTree`, `height_fullTree`. From
`Width/DisjointFlows.lean`: `appendPath` and its lemmas, `pathLength`, `realizes_iff_instance`,
`disjoint_absorbs_front`, `disjoint_absorbs_back`, `flows_not_disjoint`, `height_of_variant`,
`solves_front`, `solves_back`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure FiniteUnification ProtectedFork

universe u
variable {Symbol : Type u}

/-! ## Places -/

/-- A place in a term at the depth `d` lies at most `height t` below `d`. -/
theorem placeAt_le {x i : Nat} :
    ∀ {d : Nat} {t : Term Symbol}, PlaceAt x i d t → i ≤ d + height t
  | _, .var _, ⟨_, hi⟩ => by
    change _ ≤ _ + 0
    omega
  | _, .symbol _, h => h.elim
  | d, .pair a b, .inl h => by
    have := placeAt_le h
    change i ≤ d + (1 + max (height a) (height b))
    omega
  | d, .pair a b, .inr h => by
    have := placeAt_le h
    change i ≤ d + (1 + max (height a) (height b))
    omega

/-- A variable that occurs in a term has a place in it. -/
theorem exists_placeAt {x : Nat} :
    ∀ {d : Nat} {t : Term Symbol}, ¬ Term.Absent x t → ∃ i, PlaceAt x i d t
  | d, .var _, h => ⟨d, Classical.byContradiction fun hne => h hne, rfl⟩
  | _, .symbol _, h => absurd trivial h
  | d, .pair a b, h => by
    by_cases ha : Term.Absent x a
    · obtain ⟨i, hi⟩ := exists_placeAt (d := d + 1) fun hb => h ⟨ha, hb⟩
      exact ⟨i, Or.inr hi⟩
    · obtain ⟨i, hi⟩ := exists_placeAt (d := d + 1) ha
      exact ⟨i, Or.inl hi⟩

/-! ## Shift-graded flows -/

/-- All the places of each variable in `t` have one depth. -/
def OneDepth (t : Term Symbol) : Prop :=
  ∀ x i j, PlaceAt x i 0 t → PlaceAt x j 0 t → i = j

/-- The flow `[a, b]` is *shift-graded with the shift `k`* (the definition before Lemma
"Shift-graded products", being placed in Paper IV Section 7.9): all the places of each variable in
`a` have one depth, and likewise in `b`, and each common variable sits in `b` at its depth in `a`
plus `k`. -/
def ShiftGraded (k : Int) (a b : Term Symbol) : Prop :=
  OneDepth a ∧ OneDepth b ∧ ∀ x i j, PlaceAt x i 0 a → PlaceAt x j 0 b → (j : Int) = i + k

/-- The flow `[a, b]` is *shift-graded*: it is so with some shift. -/
def IsShiftGraded (a b : Term Symbol) : Prop :=
  ∃ k, ShiftGraded k a b

theorem oneDepth_iff_graded (t : Term Symbol) : OneDepth t ↔ Graded t t := by
  constructor
  · intro h x i j hi hj
    exact h x i j (hi.elim id id) (hj.elim id id)
  · intro h x i j hi hj
    exact h x i j (Or.inl hi) (Or.inl hj)

/-- One depth map serves a term with one depth per variable. -/
theorem OneDepth.depthOK {t : Term Symbol} (h : OneDepth t) :
    ∃ δ : Nat → Nat, depthOK δ 0 t := by
  obtain ⟨δ, hδ, -⟩ := (graded_iff_depthOK t t).mp ((oneDepth_iff_graded t).mp h)
  exact ⟨δ, hδ⟩

/-- Swapping the two arguments negates the shift. -/
theorem ShiftGraded.swap {k : Int} {a b : Term Symbol} (h : ShiftGraded k a b) :
    ShiftGraded (-k) b a :=
  ⟨h.2.1, h.1, fun x i j hi hj => by
    have := h.2.2 x j i hj hi
    omega⟩

/-- **The graded flows are the shift-graded flows of shift `0`.** -/
theorem shiftGraded_zero_iff (a b : Term Symbol) : ShiftGraded 0 a b ↔ Graded a b := by
  constructor
  · rintro ⟨ha, hb, hab⟩ x i j hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact ha x i j hi hj
    · have := hab x i j hi hj
      omega
    · have := hab x j i hj hi
      omega
    · exact hb x i j hi hj
  · intro h
    refine ⟨fun x i j hi hj => h x i j (Or.inl hi) (Or.inl hj),
      fun x i j hi hj => h x i j (Or.inr hi) (Or.inr hj), fun x i j hi hj => ?_⟩
    have := h x i j (Or.inl hi) (Or.inr hj)
    omega

/-- A disjoint flow whose arguments have one depth per variable is shift-graded with every
shift. -/
theorem shiftGraded_of_disjoint {a b : Term Symbol} (ha : OneDepth a) (hb : OneDepth b)
    (hd : ResourceOverlay.Disjoint a b) (k : Int) : ShiftGraded k a b :=
  ⟨ha, hb, fun x _ _ hi hj =>
    absurd (hd x (not_absent_of_placeAt hi)) (not_absent_of_placeAt hj)⟩

/-- A flow that is not disjoint has a variable in both arguments. -/
theorem exists_common_of_not_disjoint {a b : Term Symbol}
    (h : ¬ ResourceOverlay.Disjoint a b) : ∃ x, ¬ Term.Absent x a ∧ ¬ Term.Absent x b := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro x hx
  apply Classical.byContradiction
  intro hb
  exact hn ⟨x, hx, hb⟩

/-- **A flow that is not disjoint has one shift.** -/
theorem ShiftGraded.shift_unique {k k' : Int} {a b : Term Symbol} (h : ShiftGraded k a b)
    (h' : ShiftGraded k' a b) (hd : ¬ ResourceOverlay.Disjoint a b) : k = k' := by
  obtain ⟨x, hxa, hxb⟩ := exists_common_of_not_disjoint hd
  obtain ⟨i, hi⟩ := exists_placeAt (d := 0) hxa
  obtain ⟨j, hj⟩ := exists_placeAt (d := 0) hxb
  have h₁ := h.2.2 x i j hi hj
  have h₂ := h'.2.2 x i j hi hj
  omega

/-- The shift `sh(E)` of a flow `E = [a, b]`, as placed: the shift of a shift-graded flow that is
not disjoint, and `0` otherwise. -/
noncomputable def shiftOf (a b : Term Symbol) : Int := by
  classical
  exact if h : ∃ k, ShiftGraded k a b ∧ ¬ ResourceOverlay.Disjoint a b then h.choose else 0

theorem shiftOf_eq {k : Int} {a b : Term Symbol} (h : ShiftGraded k a b)
    (hd : ¬ ResourceOverlay.Disjoint a b) : shiftOf a b = k := by
  have hex : ∃ k, ShiftGraded k a b ∧ ¬ ResourceOverlay.Disjoint a b := ⟨k, h, hd⟩
  unfold shiftOf
  rw [dite_eq_left hex]
  exact hex.choose_spec.1.shift_unique h hd

theorem shiftOf_of_disjoint {a b : Term Symbol} (hd : ResourceOverlay.Disjoint a b) :
    shiftOf a b = 0 := by
  have hex : ¬ ∃ k, ShiftGraded k a b ∧ ¬ ResourceOverlay.Disjoint a b :=
    fun ⟨_, _, hn⟩ => hn hd
  unfold shiftOf
  rw [dite_eq_right hex]

/-- A shift-graded flow is shift-graded with its shift `sh`. -/
theorem IsShiftGraded.shiftGraded_shiftOf {a b : Term Symbol} (h : IsShiftGraded a b) :
    ShiftGraded (shiftOf a b) a b := by
  obtain ⟨k, hk⟩ := h
  by_cases hd : ResourceOverlay.Disjoint a b
  · rw [shiftOf_of_disjoint hd]
    exact shiftGraded_of_disjoint hk.1 hk.2.1 hd 0
  · rw [shiftOf_eq hk hd]
    exact hk

/-! ## Shifts and heights along a path -/

/-- The sum of the shifts `k a b` of the flows `[a, b]` of a path. -/
def shiftSum (k : Term Symbol → Term Symbol → Int) : Path Symbol → Int
  | .one a b => k a b
  | .cons a b p => k a b + shiftSum k p

theorem shiftSum_appendPath (k : Term Symbol → Term Symbol → Int) (q r : Path Symbol) :
    shiftSum k (appendPath q r) = shiftSum k q + shiftSum k r := by
  induction q with
  | one _ _ => rfl
  | cons a b q ih =>
    change k a b + shiftSum k (appendPath q r) = k a b + shiftSum k q + shiftSum k r
    rw [ih]
    omega

theorem shiftSum_zero (p : Path Symbol) : shiftSum (fun _ _ => (0 : Int)) p = 0 := by
  induction p with
  | one _ _ => rfl
  | cons _ _ p ih =>
    change 0 + shiftSum (fun _ _ => (0 : Int)) p = 0
    rw [ih]
    rfl

/-- The sum of the sizes of the shifts of the flows of a path. -/
def shiftSize (k : Term Symbol → Term Symbol → Int) : Path Symbol → Nat
  | .one a b => (k a b).natAbs
  | .cons a b p => (k a b).natAbs + shiftSize k p

/-- The largest height of the arguments of a path, leaving out the right argument of its last
flow. -/
def leftHeight : Path Symbol → Nat
  | .one a _ => height a
  | .cons a b p => max (flowHeight a b) (leftHeight p)

/-- The largest height of the arguments of a path, leaving out the left argument of its first
flow. -/
def rightHeight : Path Symbol → Nat
  | .one _ b => height b
  | .cons _ b p => max (height b) (maxHeight p)

theorem maxHeight_appendPath (q r : Path Symbol) :
    maxHeight (appendPath q r) = max (maxHeight q) (maxHeight r) := by
  induction q with
  | one _ _ => rfl
  | cons a b q ih =>
    change max (flowHeight a b) (maxHeight (appendPath q r)) =
      max (max (flowHeight a b) (maxHeight q)) (maxHeight r)
    rw [ih]
    omega

theorem leftHeight_le_maxHeight (p : Path Symbol) : leftHeight p ≤ maxHeight p := by
  induction p with
  | one a b =>
    change height a ≤ max (height a) (height b)
    omega
  | cons a b p ih =>
    change max (flowHeight a b) (leftHeight p) ≤ max (flowHeight a b) (maxHeight p)
    omega

theorem rightHeight_le_maxHeight (p : Path Symbol) : rightHeight p ≤ maxHeight p := by
  cases p with
  | one a b =>
    change height b ≤ max (height a) (height b)
    omega
  | cons a b p =>
    change max (height b) (maxHeight p) ≤ max (max (height a) (height b)) (maxHeight p)
    omega

theorem maxHeight_le_of_allRules (p : Path Symbol) {h : Nat}
    (hp : p.allRules fun a b => flowHeight a b ≤ h) : maxHeight p ≤ h := by
  induction p with
  | one _ _ => exact hp
  | cons a b p ih =>
    change max (flowHeight a b) (maxHeight p) ≤ h
    have := ih hp.2
    have := hp.1
    omega

theorem maxHeight_le_leftHeight_appendPath (q r : Path Symbol) :
    maxHeight q ≤ leftHeight (appendPath q r) := by
  induction q with
  | one a b =>
    change flowHeight a b ≤ max (flowHeight a b) (leftHeight r)
    omega
  | cons a b q ih =>
    change max (flowHeight a b) (maxHeight q) ≤
      max (flowHeight a b) (leftHeight (appendPath q r))
    omega

theorem maxHeight_le_rightHeight_appendPath (q r : Path Symbol) :
    maxHeight r ≤ rightHeight (appendPath q r) := by
  cases q with
  | one a b =>
    change maxHeight r ≤ max (height b) (maxHeight r)
    omega
  | cons a b q =>
    change maxHeight r ≤ max (height b) (maxHeight (appendPath q r))
    rw [maxHeight_appendPath]
    omega

/-! ## Cutting along a path, one cut per link -/

/-- Cutting an instance of a term with one depth per variable at a depth at least its height
gives an instance of the term. -/
theorem cut_one (v : Nat) {a : Term Symbol} (ha : OneDepth a) {n : Nat} (hn : height a ≤ n)
    (ρ : Nat → Term Symbol) : ∃ σ : Nat → Term Symbol, truncate v n (a.subst ρ) = a.subst σ := by
  obtain ⟨δ, hδ⟩ := ha.depthOK
  refine ⟨fun x => truncate v (n - δ x) (ρ x), ?_⟩
  simpa only [Nat.sub_zero] using truncate_subst v n δ ρ a 0 hδ (by omega)

/-- **Cutting a shift-graded flow at two levels**: for a flow shift-graded with the shift `k`,
cutting the left argument of an instance at the depth `c` and the right one at `c + k` gives an
instance of the flow, when the cuts are at least the heights of the arguments. -/
theorem cut_step (v : Nat) {k : Int} {a b : Term Symbol} (h : ShiftGraded k a b) {c : Int}
    (ha : (height a : Int) ≤ c) (hb : (height b : Int) ≤ c + k) (ρ : Nat → Term Symbol) :
    ∃ σ : Nat → Term Symbol, truncate v c.toNat (a.subst ρ) = a.subst σ ∧
      truncate v (c + k).toNat (b.subst ρ) = b.subst σ := by
  classical
  obtain ⟨δa, hδa⟩ := h.1.depthOK
  obtain ⟨δb, hδb⟩ := h.2.1.depthOK
  refine ⟨fun x => if Term.Absent x a then truncate v ((c + k).toNat - δb x) (ρ x)
    else truncate v (c.toNat - δa x) (ρ x), ?_, ?_⟩
  · have e := truncate_subst v c.toNat δa ρ a 0 hδa (by omega)
    rw [Nat.sub_zero] at e
    rw [e]
    apply Term.subst_congr_of_absent
    intro x hx
    simp only [hx, ↓reduceIte]
  · have e := truncate_subst v (c + k).toNat δb ρ b 0 hδb (by omega)
    rw [Nat.sub_zero] at e
    rw [e]
    apply Term.subst_congr_of_absent
    intro x hx
    by_cases hxa : Term.Absent x a
    · simp only [hxa, ↓reduceIte]
    · simp only [hxa, ↓reduceIte]
      obtain ⟨i, hi⟩ := exists_placeAt (d := 0) hxa
      obtain ⟨j, hj⟩ := exists_placeAt (d := 0) hx
      have hi' := (depthOK_iff δa 0 a).mp hδa x i hi
      have hj' := (depthOK_iff δb 0 b).mp hδb x j hj
      have hij := h.2.2 x i j hi hj
      have hil := placeAt_le hi
      have hjl := placeAt_le hj
      rw [hi', hj']
      congr 1
      omega

/-- The flows of a path fit under the cuts that start at `c`: the left argument of each flow
`[a, b]` is cut at its level `c_j` and its right one at `c_j + k a b`, the level of the next
flow, and each cut is at least the height of what it cuts. -/
def UnderCuts (k : Term Symbol → Term Symbol → Int) : Int → Path Symbol → Prop
  | c, .one a b => (height a : Int) ≤ c ∧ (height b : Int) ≤ c + k a b
  | c, .cons a b p =>
    (height a : Int) ≤ c ∧ (height b : Int) ≤ c + k a b ∧ UnderCuts k (c + k a b) p

/-- `UnderCuts`, without the right argument of the last flow. -/
def UnderCutsLeft (k : Term Symbol → Term Symbol → Int) : Int → Path Symbol → Prop
  | c, .one a _ => (height a : Int) ≤ c
  | c, .cons a b p =>
    (height a : Int) ≤ c ∧ (height b : Int) ≤ c + k a b ∧ UnderCutsLeft k (c + k a b) p

/-- `UnderCuts`, without the left argument of the first flow. -/
def UnderCutsRight (k : Term Symbol → Term Symbol → Int) : Int → Path Symbol → Prop
  | c, .one a b => (height b : Int) ≤ c + k a b
  | c, .cons a b p => (height b : Int) ≤ c + k a b ∧ UnderCuts k (c + k a b) p

/-- **Cutting a realized pair, one cut per link**: if the flows of a path are shift-graded with
the shifts `k` and fit under the cuts from `c`, cutting the two ends of a realized pair at the
first and the last level gives a realized pair. -/
theorem realizes_cut (v : Nat) (k : Term Symbol → Term Symbol → Int) :
    ∀ (p : Path Symbol) (c : Int), p.allRules (fun a b => ShiftGraded (k a b) a b) →
      UnderCuts k c p → ∀ x y, p.realizes x y →
        p.realizes (truncate v c.toNat x) (truncate v (c + shiftSum k p).toNat y)
  | .one a b, c, hk, ⟨ha, hb⟩, x, y, ⟨ρ, hx, hy⟩ => by
    obtain ⟨σ, h₁, h₂⟩ := cut_step v hk ha hb ρ
    refine ⟨σ, by rw [← hx, h₁], ?_⟩
    rw [← hy]
    exact h₂.symm
  | .cons a b p, c, hk, ⟨ha, hb, hp⟩, x, y, ⟨ρ, hx, hr⟩ => by
    obtain ⟨σ, h₁, h₂⟩ := cut_step v hk.1 ha hb ρ
    have ih := realizes_cut v k p (c + k a b) hk.2 hp _ _ hr
    rw [h₂] at ih
    refine ⟨σ, by rw [← hx, h₁], ?_⟩
    have e : c + shiftSum k (.cons a b p) = c + k a b + shiftSum k p := by
      change c + (k a b + shiftSum k p) = _
      omega
    rw [e]
    exact ih

/-- Cutting the left end of a realized pair, when the flows fit under the cuts but for the right
argument of the last flow. -/
theorem realizes_cut_left (v : Nat) (k : Term Symbol → Term Symbol → Int) :
    ∀ (p : Path Symbol) (c : Int), p.allRules (fun a b => ShiftGraded (k a b) a b) →
      UnderCutsLeft k c p → ∀ x y, p.realizes x y → ∃ y', p.realizes (truncate v c.toNat x) y'
  | .one a b, c, hk, ha, x, _, ⟨ρ, hx, _⟩ => by
    change (height a : Int) ≤ c at ha
    obtain ⟨σ, h₁⟩ := cut_one v hk.1 (n := c.toNat) (by omega) ρ
    exact ⟨b.subst σ, σ, by rw [← hx, h₁], rfl⟩
  | .cons a b p, c, hk, ⟨ha, hb, hp⟩, x, y, ⟨ρ, hx, hr⟩ => by
    obtain ⟨σ, h₁, h₂⟩ := cut_step v hk.1 ha hb ρ
    obtain ⟨y', hy'⟩ := realizes_cut_left v k p (c + k a b) hk.2 hp _ _ hr
    rw [h₂] at hy'
    exact ⟨y', σ, by rw [← hx, h₁], hy'⟩

/-- Cutting the right end of a realized pair, when the flows fit under the cuts but for the left
argument of the first flow. -/
theorem realizes_cut_right (v : Nat) (k : Term Symbol → Term Symbol → Int) :
    ∀ (p : Path Symbol) (c : Int), p.allRules (fun a b => ShiftGraded (k a b) a b) →
      UnderCutsRight k c p → ∀ x y, p.realizes x y →
        ∃ x', p.realizes x' (truncate v (c + shiftSum k p).toNat y)
  | .one a b, c, hk, hb, _, y, ⟨ρ, _, hy⟩ => by
    change (height b : Int) ≤ c + k a b at hb
    obtain ⟨σ, h₁⟩ := cut_one v hk.2.1 (n := (c + k a b).toNat) (by omega) ρ
    refine ⟨a.subst σ, σ, rfl, ?_⟩
    rw [← hy]
    exact h₁.symm
  | .cons a b p, c, hk, ⟨hb, hp⟩, _, y, ⟨ρ, _, hr⟩ => by
    obtain ⟨σ, h₁⟩ := cut_one v hk.1.2.1 (n := (c + k a b).toNat) (by omega) ρ
    have ih := realizes_cut v k p (c + k a b) hk.2 hp _ _ hr
    rw [h₁] at ih
    refine ⟨a.subst σ, σ, rfl, ?_⟩
    have e : c + shiftSum k (.cons a b p) = c + k a b + shiftSum k p := by
      change c + (k a b + shiftSum k p) = _
      omega
    rw [e]
    exact ih

theorem underCuts_nonneg (k : Term Symbol → Term Symbol → Int) :
    ∀ (p : Path Symbol) (c : Int), UnderCuts k c p → 0 ≤ c ∧ 0 ≤ c + shiftSum k p
  | .one a b, c, ⟨ha, hb⟩ => by
    change 0 ≤ c ∧ 0 ≤ c + k a b
    omega
  | .cons a b p, c, ⟨ha, _, hp⟩ => by
    have := underCuts_nonneg k p (c + k a b) hp
    change 0 ≤ c ∧ 0 ≤ c + (k a b + shiftSum k p)
    omega

/-- Reading the depths off a cut of the tall witness, for a cut `n` at most the height `H` of
the witness: every place of `x` in `t` lies `height (θ x)` above the cut. -/
theorem placeAt_of_cut (v H : Nat) (θ : Nat → Term Symbol) :
    ∀ (t : Term Symbol) (d n : Nat), n ≤ H → d + height t ≤ n →
      truncate v (n - d) (t.subst fun _ => fullTree v H) = t.subst θ →
      ∀ x i, PlaceAt x i d t → height (θ x) + i = n
  | .var _, d, n, hn, hh, he, _, _, hp => by
    obtain ⟨rfl, rfl⟩ := hp
    change truncate v (n - _) (fullTree v H) = θ _ at he
    change _ + 0 ≤ n at hh
    rw [← he, truncate_fullTree, height_fullTree]
    omega
  | .symbol _, _, _, _, _, _, _, _, h => h.elim
  | .pair a b, d, n, hn, hh, he, x, i, h => by
    change d + (1 + max (height a) (height b)) ≤ n at hh
    have he' : n - d = (n - (d + 1)) + 1 := by omega
    rw [he', Term.subst_pair, truncate, Term.subst_pair] at he
    obtain ⟨h₁, h₂⟩ := Term.pair.inj he
    rcases h with h | h
    · exact placeAt_of_cut v H θ a (d + 1) n hn (by omega) h₁ x i h
    · exact placeAt_of_cut v H θ b (d + 1) n hn (by omega) h₂ x i h

/-- **Levels give the shift and the heights**: if the flows of a path with fresh scopes are
shift-graded with the shifts `k` and fit under the cuts from `c`, every principal product is
shift-graded with the sum of the shifts, its left argument has height at most `c` and its right
one at most `c` plus the sum. -/
theorem levelled_bounds (k : Term Symbol → Term Symbol → Int) (p : Path Symbol)
    (hs : p.freshScopes) (hk : p.allRules fun a b => ShiftGraded (k a b) a b) {c : Int}
    (hfit : UnderCuts k c p) {μ : Nat → Term Symbol} (hμ : Principal p.equations μ) :
    (height (p.first.subst μ) : Int) ≤ c ∧
      (height (p.last.subst μ) : Int) ≤ c + shiftSum k p ∧
      ShiftGraded (shiftSum k p) (p.first.subst μ) (p.last.subst μ) := by
  obtain ⟨hc, hc'⟩ := underCuts_nonneg k p c hfit
  obtain ⟨H, hH⟩ : ∃ H : Nat, H = c.toNat + (c + shiftSum k p).toNat := ⟨_, rfl⟩
  have hr := p.realizes_of_solves (compose μ fun _ => fullTree 0 H) (hμ.1.compose _)
  have e₁ : p.first.subst (compose μ fun _ => fullTree 0 H) =
      (p.first.subst μ).subst fun _ => fullTree 0 H :=
    (Term.subst_comp μ _ p.first).symm
  have e₂ : p.last.subst (compose μ fun _ => fullTree 0 H) =
      (p.last.subst μ).subst fun _ => fullTree 0 H :=
    (Term.subst_comp μ _ p.last).symm
  rw [e₁, e₂] at hr
  have hcut := realizes_cut 0 k p c hk hfit _ _ hr
  obtain ⟨θ, hθ⟩ := (realizes_iff_instance p hs hμ _ _).mp hcut
  rw [Term.subst_pair] at hθ
  obtain ⟨h₁, h₂⟩ := Term.pair.inj hθ
  have hu : height (p.first.subst μ) ≤ c.toNat := by
    have t₁ := height_le_subst θ (p.first.subst μ)
    have t₂ := height_truncate (Symbol := Symbol) 0 c.toNat
      ((p.first.subst μ).subst fun _ => fullTree 0 H)
    rw [← h₁] at t₂
    omega
  have hu' : height (p.last.subst μ) ≤ (c + shiftSum k p).toNat := by
    have t₁ := height_le_subst θ (p.last.subst μ)
    have t₂ := height_truncate (Symbol := Symbol) 0 (c + shiftSum k p).toNat
      ((p.last.subst μ).subst fun _ => fullTree 0 H)
    rw [← h₂] at t₂
    omega
  have du := placeAt_of_cut 0 H θ (p.first.subst μ) 0 c.toNat (by omega) (by omega)
    (by rw [Nat.sub_zero]; exact h₁.symm)
  have du' := placeAt_of_cut 0 H θ (p.last.subst μ) 0 (c + shiftSum k p).toNat (by omega)
    (by omega) (by rw [Nat.sub_zero]; exact h₂.symm)
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · intro x i j hi hj
    have := du x i hi
    have := du x j hj
    omega
  · intro x i j hi hj
    have := du' x i hi
    have := du' x j hj
    omega
  · intro x i j hi hj
    have := du x i hi
    have := du' x j hj
    omega

/-- High enough cuts fit any path. -/
theorem underCuts_of_le (k : Term Symbol → Term Symbol → Int) :
    ∀ (p : Path Symbol) (c : Int), ((maxHeight p + shiftSize k p : Nat) : Int) ≤ c →
      UnderCuts k c p
  | .one a b, c, h => by
    change ((max (height a) (height b) + (k a b).natAbs : Nat) : Int) ≤ c at h
    change (height a : Int) ≤ c ∧ (height b : Int) ≤ c + k a b
    omega
  | .cons a b p, c, h => by
    change ((max (max (height a) (height b)) (maxHeight p) +
      ((k a b).natAbs + shiftSize k p) : Nat) : Int) ≤ c at h
    exact ⟨by omega, by omega, underCuts_of_le k p (c + k a b) (by omega)⟩

/-! ## Part (1): products are shift-graded -/

/-- **Lemma "Shift-graded products"(1), for any shifts** (RES-138, being placed in Paper IV
(Resources) Section 7.9; principal products as in Definition 2.4, RES-005, at main 1bc4e5e9): if
the flows of a path with fresh scopes are shift-graded with the shifts `k`, every principal
product of them is shift-graded with the sum of the shifts. -/
theorem shiftGraded_product (k : Term Symbol → Term Symbol → Int) (p : Path Symbol)
    (hs : p.freshScopes) (hk : p.allRules fun a b => ShiftGraded (k a b) a b)
    {μ : Nat → Term Symbol} (hμ : Principal p.equations μ) :
    ShiftGraded (shiftSum k p) (p.first.subst μ) (p.last.subst μ) :=
  (levelled_bounds k p hs hk (underCuts_of_le k p _ (Int.le_refl _)) hμ).2.2

/-- **Lemma "Shift-graded products"(1)** (RES-138, being placed in Paper IV (Resources) Section
7.9, "Two positions per index"; principal products as in Definition 2.4, RES-005, at main
1bc4e5e9): the principal product `F` of shift-graded flows `E_1, …, E_n` with no common variable
is shift-graded. If it is not disjoint, then no `E_i` is disjoint, and
`sh(F) = sh(E_1) + … + sh(E_n)`. -/
theorem shiftGraded_products (p : Path Symbol) (hs : p.freshScopes)
    (hk : p.allRules IsShiftGraded) {μ : Nat → Term Symbol} (hμ : Principal p.equations μ) :
    IsShiftGraded (p.first.subst μ) (p.last.subst μ) ∧
      (¬ ResourceOverlay.Disjoint (p.first.subst μ) (p.last.subst μ) →
        p.allRules (fun a b => ¬ ResourceOverlay.Disjoint a b) ∧
          shiftOf (p.first.subst μ) (p.last.subst μ) = shiftSum shiftOf p) := by
  have hk' : p.allRules fun a b => ShiftGraded (shiftOf a b) a b :=
    p.allRules_mono (fun _ _ h => h.shiftGraded_shiftOf) hk
  have h₁ := shiftGraded_product shiftOf p hs hk' hμ
  exact ⟨⟨_, h₁⟩, fun hd => ⟨flows_not_disjoint p hs hμ hd, shiftOf_eq h₁ hd⟩⟩

/-! ## Parts (2) and (3): the heights -/

theorem underCutsLeft_of_cuts (k : Term Symbol → Term Symbol → Int) (h : Nat) :
    ∀ (p : Path Symbol) (c : Int), leftHeight p ≤ h → (h : Int) ≤ c →
      (∀ q r, p = appendPath q r → (h : Int) ≤ c + shiftSum k q) → UnderCutsLeft k c p
  | .one a _, c, hh, hc, _ => by
    change height a ≤ h at hh
    change (height a : Int) ≤ c
    omega
  | .cons a b p, c, hh, hc, hq => by
    change max (max (height a) (height b)) (leftHeight p) ≤ h at hh
    have h₁ := hq (.one a b) p rfl
    change (h : Int) ≤ c + k a b at h₁
    refine ⟨by omega, by omega,
      underCutsLeft_of_cuts k h p (c + k a b) (by omega) h₁ fun q r hqr => ?_⟩
    have := hq (.cons a b q) r (by rw [hqr]; rfl)
    change (h : Int) ≤ c + (k a b + shiftSum k q) at this
    omega

theorem underCuts_of_cuts (k : Term Symbol → Term Symbol → Int) (h : Nat) :
    ∀ (p : Path Symbol) (c : Int), maxHeight p ≤ h → (h : Int) ≤ c →
      (∀ q r, p = appendPath q r → (h : Int) ≤ c + shiftSum k q) →
      (h : Int) ≤ c + shiftSum k p → UnderCuts k c p
  | .one a b, c, hh, hc, _, hend => by
    change max (height a) (height b) ≤ h at hh
    change (h : Int) ≤ c + k a b at hend
    exact ⟨by omega, by omega⟩
  | .cons a b p, c, hh, hc, hq, hend => by
    change max (max (height a) (height b)) (maxHeight p) ≤ h at hh
    have h₁ := hq (.one a b) p rfl
    change (h : Int) ≤ c + k a b at h₁
    change (h : Int) ≤ c + (k a b + shiftSum k p) at hend
    refine ⟨by omega, by omega,
      underCuts_of_cuts k h p (c + k a b) (by omega) h₁ (fun q r hqr => ?_) (by omega)⟩
    have := hq (.cons a b q) r (by rw [hqr]; rfl)
    change (h : Int) ≤ c + (k a b + shiftSum k q) at this
    omega

theorem underCutsRight_of_cuts (k : Term Symbol → Term Symbol → Int) (h : Nat) :
    ∀ (p : Path Symbol) (c : Int), rightHeight p ≤ h →
      (∀ q r, p = appendPath q r → (h : Int) ≤ c + shiftSum k q) →
      (h : Int) ≤ c + shiftSum k p → UnderCutsRight k c p
  | .one a b, c, hh, _, hend => by
    change height b ≤ h at hh
    change (h : Int) ≤ c + k a b at hend
    change (height b : Int) ≤ c + k a b
    omega
  | .cons a b p, c, hh, hq, hend => by
    change max (height b) (maxHeight p) ≤ h at hh
    have h₁ := hq (.one a b) p rfl
    change (h : Int) ≤ c + k a b at h₁
    change (h : Int) ≤ c + (k a b + shiftSum k p) at hend
    refine ⟨by omega,
      underCuts_of_cuts k h p (c + k a b) (by omega) h₁ (fun q r hqr => ?_) (by omega)⟩
    have := hq (.cons a b q) r (by rw [hqr]; rfl)
    change (h : Int) ≤ c + (k a b + shiftSum k q) at this
    omega

theorem left_height_le_aux (k : Term Symbol → Term Symbol → Int) (h B : Nat) :
    ∀ (n : Nat) (p : Path Symbol), pathLength p ≤ n → p.freshScopes →
      p.allRules (fun a b => ShiftGraded (k a b) a b) → leftHeight p ≤ h →
      (∀ q r, p = appendPath q r → ∀ ν, Principal q.equations ν →
        ¬ ResourceOverlay.Disjoint (q.first.subst ν) (q.last.subst ν) →
        -shiftSum k q ≤ (B : Int)) →
      ∀ μ : Nat → Term Symbol, Principal p.equations μ → height (p.first.subst μ) ≤ h + B
  | 0, p, hn, _, _, _, _, _, _ => absurd hn (by have := pathLength_pos p; omega)
  | n + 1, p, hn, hs, hk, hh, hB, μ, hμ => by
    by_cases hD : ∃ q r, p = appendPath q r ∧ ∃ ν, Principal q.equations ν ∧
        ResourceOverlay.Disjoint (q.first.subst ν) (q.last.subst ν)
    · -- a product of the first flows, short of the last one, is disjoint: it gives `u`
      obtain ⟨q, r, rfl, ν, hν, hd⟩ := hD
      have hlen : pathLength q ≤ n := by
        rw [pathLength_appendPath] at hn
        have := pathLength_pos r
        omega
      obtain ⟨hsq, -, -⟩ := freshScopes_appendPath hs
      have hkq := ((allRules_appendPath q r _).mp hk).1
      have hhq : leftHeight q ≤ h :=
        Nat.le_trans (leftHeight_le_maxHeight q)
          (Nat.le_trans (maxHeight_le_leftHeight_appendPath q r) hh)
      have ih := left_height_le_aux k h B n q hlen hsq hkq hhq
        (fun q₁ r₁ hq => hB q₁ (appendPath r₁ r) (by rw [hq, appendPath_assoc])) ν hν
      obtain ⟨-, hv⟩ := disjoint_absorbs_back q r hs hμ hν hd
      rw [height_of_variant hv]
      exact ih
    · -- no such product is disjoint: cut every level at `h` plus at least `B`
      have hfit : UnderCutsLeft k ((h : Int) + B) p := by
        refine underCutsLeft_of_cuts k h p _ hh (by omega) fun q r hqr => ?_
        obtain ⟨ν, hν⟩ :=
          principal_exists ⟨μ, solves_front (q := q) (r := r) (by rw [← hqr]; exact hμ.1)⟩
        have := hB q r hqr ν hν fun hd => hD ⟨q, r, hqr, ν, hν, hd⟩
        omega
      obtain ⟨y', hy'⟩ := realizes_cut_left 0 k p _ hk hfit _ _ (p.realizes_of_solves μ hμ.1)
      obtain ⟨θ, hθ⟩ := (realizes_iff_instance p hs hμ _ _).mp hy'
      rw [Term.subst_pair] at hθ
      have t₁ := height_le_subst θ (p.first.subst μ)
      have t₂ := height_truncate (Symbol := Symbol) 0 ((h : Int) + B).toNat (p.first.subst μ)
      rw [← (Term.pair.inj hθ).1] at t₂
      omega

/-- **Lemma "Shift-graded products"(2), sharpened, for any shifts** (RES-138, being placed in
Paper IV (Resources) Section 7.9): let the flows of a path with fresh scopes be shift-graded with
the shifts `k`, and let all their arguments but the right one of the last flow have height at
most `h`. Let `B ≥ 0` be at least `-(k_1 + … + k_i)` for each product of the first `i` flows,
`i < n`, that is not disjoint. Then the left argument of every principal product has height at
most `h + B`. -/
theorem left_height_le (k : Term Symbol → Term Symbol → Int) (h B : Nat) (p : Path Symbol)
    (hs : p.freshScopes) (hk : p.allRules fun a b => ShiftGraded (k a b) a b)
    (hh : leftHeight p ≤ h)
    (hB : ∀ q r, p = appendPath q r → ∀ ν, Principal q.equations ν →
      ¬ ResourceOverlay.Disjoint (q.first.subst ν) (q.last.subst ν) →
      -shiftSum k q ≤ (B : Int))
    {μ : Nat → Term Symbol} (hμ : Principal p.equations μ) :
    height (p.first.subst μ) ≤ h + B :=
  left_height_le_aux k h B (pathLength p) p (Nat.le_refl _) hs hk hh hB μ hμ

theorem right_height_le_aux (k : Term Symbol → Term Symbol → Int) (h B : Nat) :
    ∀ (n : Nat) (p : Path Symbol), pathLength p ≤ n → p.freshScopes →
      p.allRules (fun a b => ShiftGraded (k a b) a b) → rightHeight p ≤ h →
      (∀ q r, p = appendPath q r → ∀ ν, Principal r.equations ν →
        ¬ ResourceOverlay.Disjoint (r.first.subst ν) (r.last.subst ν) →
        shiftSum k r ≤ (B : Int)) →
      ∀ μ : Nat → Term Symbol, Principal p.equations μ → height (p.last.subst μ) ≤ h + B
  | 0, p, hn, _, _, _, _, _, _ => absurd hn (by have := pathLength_pos p; omega)
  | n + 1, p, hn, hs, hk, hh, hB, μ, hμ => by
    by_cases hD : ∃ q r, p = appendPath q r ∧ ∃ ν, Principal r.equations ν ∧
        ResourceOverlay.Disjoint (r.first.subst ν) (r.last.subst ν)
    · -- a product of the last flows, short of the first one, is disjoint: it gives `u'`
      obtain ⟨q, r, rfl, ν, hν, hd⟩ := hD
      have hlen : pathLength r ≤ n := by
        rw [pathLength_appendPath] at hn
        have := pathLength_pos q
        omega
      obtain ⟨-, hsr, -⟩ := freshScopes_appendPath hs
      have hkr := ((allRules_appendPath q r _).mp hk).2
      have hhr : rightHeight r ≤ h :=
        Nat.le_trans (rightHeight_le_maxHeight r)
          (Nat.le_trans (maxHeight_le_rightHeight_appendPath q r) hh)
      have ih := right_height_le_aux k h B n r hlen hsr hkr hhr
        (fun q₁ r₁ hr => hB (appendPath q q₁) r₁ (by rw [hr, appendPath_assoc])) ν hν
      obtain ⟨-, hv⟩ := disjoint_absorbs_front q r hs hμ hν hd
      rw [height_of_variant hv]
      exact ih
    · -- no such product is disjoint: the last level is `h + B`
      have hfit : UnderCutsRight k ((h : Int) + B - shiftSum k p) p := by
        refine underCutsRight_of_cuts k h p _ hh (fun q r hqr => ?_) (by omega)
        obtain ⟨ν, hν⟩ :=
          principal_exists ⟨μ, solves_back (q := q) (r := r) (by rw [← hqr]; exact hμ.1)⟩
        have h₁ := hB q r hqr ν hν fun hd => hD ⟨q, r, hqr, ν, hν, hd⟩
        have h₂ : shiftSum k p = shiftSum k q + shiftSum k r := by
          rw [hqr, shiftSum_appendPath]
        omega
      obtain ⟨x', hx'⟩ := realizes_cut_right 0 k p _ hk hfit _ _ (p.realizes_of_solves μ hμ.1)
      obtain ⟨θ, hθ⟩ := (realizes_iff_instance p hs hμ _ _).mp hx'
      rw [Term.subst_pair] at hθ
      have t₁ := height_le_subst θ (p.last.subst μ)
      have t₂ := height_truncate (Symbol := Symbol) 0
        ((h : Int) + B - shiftSum k p + shiftSum k p).toNat (p.last.subst μ)
      rw [← (Term.pair.inj hθ).2] at t₂
      omega

/-- **Lemma "Shift-graded products"(3), sharpened, for any shifts** (RES-138, being placed in
Paper IV (Resources) Section 7.9): let the flows of a path with fresh scopes be shift-graded with
the shifts `k`, and let all their arguments but the left one of the first flow have height at
most `h`. Let `B ≥ 0` be at least `k_i + … + k_n` for each product of the last flows, from the
`i`-th with `i > 1`, that is not disjoint. Then the right argument of every principal product has
height at most `h + B`. -/
theorem right_height_le (k : Term Symbol → Term Symbol → Int) (h B : Nat) (p : Path Symbol)
    (hs : p.freshScopes) (hk : p.allRules fun a b => ShiftGraded (k a b) a b)
    (hh : rightHeight p ≤ h)
    (hB : ∀ q r, p = appendPath q r → ∀ ν, Principal r.equations ν →
      ¬ ResourceOverlay.Disjoint (r.first.subst ν) (r.last.subst ν) →
      shiftSum k r ≤ (B : Int))
    {μ : Nat → Term Symbol} (hμ : Principal p.equations μ) :
    height (p.last.subst μ) ≤ h + B :=
  right_height_le_aux k h B (pathLength p) p (Nat.le_refl _) hs hk hh hB μ hμ

/-- **Lemma "Shift-graded products"(2)** (RES-138, being placed in Paper IV (Resources) Section
7.9; principal products as in Definition 2.4, RES-005, at main 1bc4e5e9): let `E_1, …, E_n` be
shift-graded flows with no common variable, whose arguments have height at most `h`, with a
principal product `F = [u, u']`. Then `hgt(u) ≤ h + B` for every `B ≥ 0` with
`-sh(F_{≤i}) ≤ B` for the products `F_{≤i}` of `E_1, …, E_i` that are not disjoint; the least such
`B` is `max ({0} ∪ {-sh(F_{≤i}) : F_{≤i} not disjoint})`, the bound as placed. -/
theorem shiftGraded_products_left (p : Path Symbol) (hs : p.freshScopes)
    (hk : p.allRules IsShiftGraded) (h : Nat) (hh : p.allRules fun a b => flowHeight a b ≤ h)
    (B : Nat)
    (hB : ∀ q, (q = p ∨ ∃ r, p = appendPath q r) → ∀ ν, Principal q.equations ν →
      ¬ ResourceOverlay.Disjoint (q.first.subst ν) (q.last.subst ν) →
      -shiftOf (q.first.subst ν) (q.last.subst ν) ≤ (B : Int))
    {μ : Nat → Term Symbol} (hμ : Principal p.equations μ) :
    height (p.first.subst μ) ≤ h + B := by
  have hk' : p.allRules fun a b => ShiftGraded (shiftOf a b) a b :=
    p.allRules_mono (fun _ _ h => h.shiftGraded_shiftOf) hk
  refine left_height_le shiftOf h B p hs hk'
    (Nat.le_trans (leftHeight_le_maxHeight p) (maxHeight_le_of_allRules p hh)) ?_ hμ
  intro q r hqr ν hν hnd
  have hs' : (appendPath q r).freshScopes := by
    rw [← hqr]
    exact hs
  have hk'' : (appendPath q r).allRules IsShiftGraded := by
    rw [← hqr]
    exact hk
  obtain ⟨hsq, -, -⟩ := freshScopes_appendPath hs'
  have hkq := ((allRules_appendPath q r _).mp hk'').1
  have he := ((shiftGraded_products q hsq hkq hν).2 hnd).2
  have := hB q (Or.inr ⟨r, hqr⟩) ν hν hnd
  rw [he] at this
  exact this

/-- **Lemma "Shift-graded products"(3)** (RES-138, being placed in Paper IV (Resources) Section
7.9): with `E_1, …, E_n`, `h` and `F = [u, u']` as in (2), `hgt(u') ≤ h + B` for every `B ≥ 0`
with `sh(F_{≥i}) ≤ B` for the products `F_{≥i}` of `E_i, …, E_n` that are not disjoint. -/
theorem shiftGraded_products_right (p : Path Symbol) (hs : p.freshScopes)
    (hk : p.allRules IsShiftGraded) (h : Nat) (hh : p.allRules fun a b => flowHeight a b ≤ h)
    (B : Nat)
    (hB : ∀ r, (r = p ∨ ∃ q, p = appendPath q r) → ∀ ν, Principal r.equations ν →
      ¬ ResourceOverlay.Disjoint (r.first.subst ν) (r.last.subst ν) →
      shiftOf (r.first.subst ν) (r.last.subst ν) ≤ (B : Int))
    {μ : Nat → Term Symbol} (hμ : Principal p.equations μ) :
    height (p.last.subst μ) ≤ h + B := by
  have hk' : p.allRules fun a b => ShiftGraded (shiftOf a b) a b :=
    p.allRules_mono (fun _ _ h => h.shiftGraded_shiftOf) hk
  refine right_height_le shiftOf h B p hs hk'
    (Nat.le_trans (rightHeight_le_maxHeight p) (maxHeight_le_of_allRules p hh)) ?_ hμ
  intro q r hqr ν hν hnd
  have hs' : (appendPath q r).freshScopes := by
    rw [← hqr]
    exact hs
  have hk'' : (appendPath q r).allRules IsShiftGraded := by
    rw [← hqr]
    exact hk
  obtain ⟨-, hsr, -⟩ := freshScopes_appendPath hs'
  have hkr := ((allRules_appendPath q r _).mp hk'').2
  have he := ((shiftGraded_products r hsr hkr hν).2 hnd).2
  have := hB r (Or.inr ⟨q, hqr⟩) ν hν hnd
  rw [he] at this
  exact this

/-! ## All shifts `0`: graded flows -/

/-- **With all shifts `0`, Lemma "Shift-graded products" gives Proposition "Graded clauses"(2),
first half** (being placed in Paper IV (Resources) Section 7, with row 14 of Table 5 of Theorem
7.12, RES-082): the statement of `principal_graded`, from parts (1), (2) and (3). -/
theorem principal_graded_of_shifts (p : Path Symbol) (hs : p.freshScopes) (H : Nat)
    (hp : p.allRules fun a b => Graded a b ∧ flowHeight a b ≤ H)
    {μ : Nat → Term Symbol} (hμ : Principal p.equations μ) :
    Graded (p.first.subst μ) (p.last.subst μ) ∧
      flowHeight (p.first.subst μ) (p.last.subst μ) ≤ H := by
  have hk : p.allRules fun a b => ShiftGraded ((fun _ _ => (0 : Int)) a b) a b :=
    p.allRules_mono (fun a b h => (shiftGraded_zero_iff a b).mpr h.1) hp
  have hmax : maxHeight p ≤ H := maxHeight_le_of_allRules p (p.allRules_mono (fun _ _ h => h.2) hp)
  have hg := shiftGraded_product _ p hs hk hμ
  rw [shiftSum_zero] at hg
  have hl := left_height_le _ H 0 p hs hk (Nat.le_trans (leftHeight_le_maxHeight p) hmax)
    (fun q _ _ _ _ _ => by rw [shiftSum_zero q]; omega) hμ
  have hr := right_height_le _ H 0 p hs hk (Nat.le_trans (rightHeight_le_maxHeight p) hmax)
    (fun _ r _ _ _ _ => by rw [shiftSum_zero r]; omega) hμ
  refine ⟨(shiftGraded_zero_iff _ _).mp hg, ?_⟩
  unfold flowHeight
  omega

/-- The statement of `graded_product` (Proposition "Graded clauses"(2), first half, for two
flows), from Lemma "Shift-graded products" with all shifts `0`. -/
theorem graded_product_of_shifts {a b c e : Term Symbol} (h₁ : Graded a b) (h₂ : Graded c e)
    (hd : ∀ x, ¬ Term.Absent x (.pair a b) → Term.Absent x c ∧ Term.Absent x e)
    {μ : Nat → Term Symbol} (hm : Principal [(b, c)] μ) :
    Graded (a.subst μ) (e.subst μ) ∧
      flowHeight (a.subst μ) (e.subst μ) ≤ max (flowHeight a b) (flowHeight c e) :=
  principal_graded_of_shifts (.cons a b (.one c e)) ⟨hd, trivial⟩ _
    ⟨⟨h₁, Nat.le_max_left _ _⟩, ⟨h₂, Nat.le_max_right _ _⟩⟩ hm

end GradedFlows
end Contraction
