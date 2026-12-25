import TranscendentalSyntaxMathlib.Width.ResidualCounts
import TranscendentalSyntax.Width.Chains.PathClosure

/-!
# The room of a term, and one step of a product

The upper bound of Theorem "Largest residuals", being placed in Paper IV (Resources) Section 3.4
after Theorem "Polynomial residuals" (RES-018), is proved by a potential instead of the paper's
tree of regions. The *room* of a term at the depth `d` is the sum of `c(e)` over its variable
occurrences, at the depths `e` they have when the term sits at the depth `d` (`holeRoom`), plus
the largest `f(e) - c(e)` over them (`extraRoom`). This module proves:

* the appendix Lemmas "Room below a height" (`nodes_add_one_le_pow`, its first half) and
  "Regions with at most one hole", in the form `nodes_add_holeRoom_le`: a term `t` with at most
  one variable, of at most `m_o - 2d` nodes and height at most `h - d`, has
  `|t| + c(depth of its variable) ≤ 1 + c(d)`;
* the bound for at most two variables, `nodes_add_room_le`: `|t| + room ≤ 1 + f(d)`, which takes
  the place of Lemma "Regions with two holes" and of the induction over the tree of regions;
* one step of a product, `overlay_room_le`: if a term `t` of a flow, with at most two
  variables, is overlaid on a term `S` (Lemma 2.5, RES-006, `Overlay`), the overlay has no more
  nodes plus room than `S`. Every region of the step (Lemma "Regions", being placed with the
  theorem) is the subterm of `t` at a variable of `S`, so this is where the regions are counted;
* the invariance of nodes, height and room under renamings (`renames_invariants`), and of room
  under balance (`Profile.room_eq`), and the count `|B[τ]| + |A| = |A[τ]| + |B|` for two terms
  with the same variables at the same depths (`Profile.nodes_subst`);
* `step_room`: one flow added to a balanced pair, the step of the path induction.

Uses, from the core: `Term`, `Term.subst`, `Term.subst_comp`, `Term.Absent`;
`ResourceOverlay.nodes`, `holes`, `nodes_pos`, `Overlay`, `Linear`, `Disjoint`,
`overlay_exists`, `Overlay.realize`, `Overlay.agrees`; `ProtectedFork.height`;
`ResourceClosure.measure`, `Profile`, `Profile.subst`, `Profile.holes_eq`, `subst_eq_on_occ`;
`FiniteUnification.Principal`, `FactorsThrough.subst_eq`. From this package: the numbers of
`Width/ResidualCounts.lean`.
-/

namespace Contraction
namespace Residuals

open TranscendentalSyntax ResourceOverlay ResourceClosure ProtectedFork FiniteUnification

variable {Symbol : Type*} {m h : ℕ}

/-- The sum of `c(e)` over the variable occurrences of `t`, at the depths `e` they have when `t`
sits at the depth `d`. -/
def holeRoom (m h d : ℕ) (t : Term Symbol) : ℕ :=
  measure (fun _ e => oneHoleBound m h e) d t

/-- The largest `f(e) - c(e)` over the variable occurrences of `t`, at the depths `e` they have
when `t` sits at the depth `d`; `0` when `t` has no variable. -/
def extraRoom (m h : ℕ) : ℕ → Term Symbol → ℕ
  | d, .var _ => twoHoleExtra m h d
  | _, .symbol _ => 0
  | d, .pair a b => max (extraRoom m h (d + 1) a) (extraRoom m h (d + 1) b)

/-- The room of `t` at the depth `d`: what the steps of a product can still add below it. -/
def room (m h d : ℕ) (t : Term Symbol) : ℕ := holeRoom m h d t + extraRoom m h d t

@[simp] theorem holeRoom_var (d x : ℕ) :
    holeRoom m h d (.var x : Term Symbol) = oneHoleBound m h d := rfl

@[simp] theorem holeRoom_symbol (d : ℕ) (s : Symbol) : holeRoom m h d (.symbol s) = 0 := rfl

@[simp] theorem holeRoom_pair (d : ℕ) (a b : Term Symbol) :
    holeRoom m h d (.pair a b) = holeRoom m h (d + 1) a + holeRoom m h (d + 1) b := rfl

@[simp] theorem extraRoom_var (d x : ℕ) :
    extraRoom m h d (.var x : Term Symbol) = twoHoleExtra m h d := rfl

@[simp] theorem extraRoom_symbol (d : ℕ) (s : Symbol) : extraRoom m h d (.symbol s) = 0 := rfl

@[simp] theorem extraRoom_pair (d : ℕ) (a b : Term Symbol) :
    extraRoom m h d (.pair a b) = max (extraRoom m h (d + 1) a) (extraRoom m h (d + 1) b) := rfl

theorem extraRoom_le (d : ℕ) (t : Term Symbol) : extraRoom m h d t ≤ twoHoleExtra m h d := by
  induction t generalizing d with
  | var _ => exact le_rfl
  | symbol _ => exact Nat.zero_le _
  | pair a b iha ihb =>
    have h1 := iha (d + 1)
    have h2 := ihb (d + 1)
    have h3 := twoHoleExtra_succ_le m h d
    rw [extraRoom_pair]
    omega

theorem room_of_ground {t : Term Symbol} (ht : holes t = 0) (d : ℕ) :
    holeRoom m h d t = 0 ∧ extraRoom m h d t = 0 := by
  induction t generalizing d with
  | var _ => simp [holes] at ht
  | symbol _ => exact ⟨rfl, rfl⟩
  | pair a b iha ihb =>
    simp only [holes] at ht
    obtain ⟨h1, h2⟩ := iha (by omega) (d + 1)
    obtain ⟨h3, h4⟩ := ihb (by omega) (d + 1)
    rw [holeRoom_pair, extraRoom_pair, h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

/-- The first half of the appendix Lemma "Room below a height": a term of height at most `H` has
at most `2^(H+1) - 1` nodes. -/
theorem nodes_add_one_le_pow (t : Term Symbol) : nodes t + 1 ≤ 2 ^ (height t + 1) := by
  induction t with
  | var _ => simp [nodes, height]
  | symbol _ => simp [nodes, height]
  | pair a b iha ihb =>
    have hmax : height (Term.pair a b) + 1 = (max (height a) (height b) + 1) + 1 := by
      simp only [height]
      omega
    rw [hmax, pow_succ]
    have ha := Nat.pow_le_pow_right (show 0 < 2 by omega)
      (show height a + 1 ≤ max (height a) (height b) + 1 by omega)
    have hb := Nat.pow_le_pow_right (show 0 < 2 by omega)
      (show height b + 1 ≤ max (height a) (height b) + 1 by omega)
    simp only [nodes]
    omega

/-- The arithmetic of a pair with a component without variables, for
`nodes_add_holeRoom_le`. -/
private theorem pair_one_hole {d na nb ra hb : ℕ} (hd : d < h)
    (hn : 1 + na + nb ≤ largestOdd m - 2 * d) (hna : 0 < na)
    (ia : na + ra ≤ 1 + oneHoleBound m h (d + 1))
    (cap : nb + 1 ≤ 2 ^ (hb + 1)) (hhb : hb + 1 ≤ h - d) :
    1 + na + nb + ra ≤ 1 + oneHoleBound m h d := by
  rw [oneHoleBound_of_lt hd]
  have pw := Nat.pow_le_pow_right (show 0 < 2 by omega) hhb
  have hl : levelGain m h d = min (largestOdd m - 1 - 2 * d) (2 ^ (h - d)) := rfl
  omega

/-- The appendix Lemma "Regions with at most one hole", as a potential: a term `t` with at most
one variable, of at most `m_o - 2d` nodes and height at most `h - d`, has
`|t| + c(d + e) ≤ 1 + c(d)` when its variable lies at the depth `e` in `t`, and `|t| ≤ 1 + c(d)`
without a variable. No hypothesis on `m` and `h` is needed. -/
theorem nodes_add_holeRoom_le (t : Term Symbol) (d : ℕ)
    (hn : nodes t ≤ largestOdd m - 2 * d) (hh : d + height t ≤ h) (hk : holes t ≤ 1) :
    nodes t + holeRoom m h d t ≤ 1 + oneHoleBound m h d := by
  induction t generalizing d with
  | var _ => simp [nodes]
  | symbol _ => simp [nodes]
  | pair a b iha ihb =>
    simp only [nodes] at hn ⊢
    simp only [height] at hh
    simp only [holes] at hk
    have hd : d < h := by omega
    have hna := nodes_pos a
    have hnb := nodes_pos b
    rw [holeRoom_pair]
    rcases Nat.eq_zero_or_pos (holes b) with hb0 | hb0
    · have ia := iha (d + 1) (by omega) (by omega) (by omega)
      rw [(room_of_ground hb0 (d + 1)).1]
      have := pair_one_hole (m := m) hd hn hna ia (nodes_add_one_le_pow b) (by omega)
      omega
    · have ib := ihb (d + 1) (by omega) (by omega) (by omega)
      rw [(room_of_ground (show holes a = 0 by omega) (d + 1)).1]
      have := pair_one_hole (m := m) hd (by omega) hnb ib (nodes_add_one_le_pow a) (by omega)
      omega

/-- The bound for at most two variables: a term `t` with at most two variables, of at most
`m_o - 2d` nodes and height at most `h - d`, has `|t| + room ≤ 1 + f(d)`. With the step
`overlay_room_le` it takes the place of the appendix Lemma "Regions with two holes" and of the
induction over the tree of regions in the proof of Theorem "Largest residuals". -/
theorem nodes_add_room_le (t : Term Symbol) (d : ℕ)
    (hn : nodes t ≤ largestOdd m - 2 * d) (hh : d + height t ≤ h) (hk : holes t ≤ 2) :
    nodes t + room m h d t ≤ 1 + twoHoleBound m h d := by
  induction t generalizing d with
  | var _ =>
    simp only [nodes, room, holeRoom_var, extraRoom_var]
    have := oneHoleBound_add_twoHoleExtra m h d
    omega
  | symbol _ => simp [nodes, room]
  | pair a b iha ihb =>
    simp only [nodes] at hn ⊢
    simp only [height] at hh
    simp only [holes] at hk
    have hd : d < h := by omega
    have hna := nodes_pos a
    have hnb := nodes_pos b
    rw [twoHoleBound_of_lt hd]
    simp only [room, holeRoom_pair, extraRoom_pair]
    have hsum := oneHoleBound_add_twoHoleExtra m h (d + 1)
    rcases (show (holes a ≤ 1 ∧ holes b ≤ 1) ∨ (holes a = 2 ∧ holes b = 0) ∨
        (holes a = 0 ∧ holes b = 2) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ia := nodes_add_holeRoom_le (m := m) (h := h) a (d + 1) (by omega) (by omega) h1
      have ib := nodes_add_holeRoom_le (m := m) (h := h) b (d + 1) (by omega) (by omega) h2
      have ea := extraRoom_le (m := m) (h := h) (d + 1) a
      have eb := extraRoom_le (m := m) (h := h) (d + 1) b
      omega
    · have ia := iha (d + 1) (by omega) (by omega) (by omega)
      have ib := nodes_add_holeRoom_le (m := m) (h := h) b (d + 1) (by omega) (by omega) (by omega)
      obtain ⟨g1, g2⟩ := room_of_ground (m := m) (h := h) h2 (d + 1)
      simp only [room] at ia
      rw [g1, g2] at *
      omega
    · have ib := ihb (d + 1) (by omega) (by omega) (by omega)
      have ia := nodes_add_holeRoom_le (m := m) (h := h) a (d + 1) (by omega) (by omega) (by omega)
      obtain ⟨g1, g2⟩ := room_of_ground (m := m) (h := h) h1 (d + 1)
      simp only [room] at ib
      rw [g1, g2] at *
      omega

/-- An overlay on a term without variables has no variables. -/
theorem overlay_ground {S t Ov : Term Symbol} (hO : Overlay S t Ov) (ht : holes t = 0) :
    holes Ov = 0 := by
  induction hO with
  | left _ _ => exact ht
  | right _ _ => simp [holes] at ht
  | symbol _ => rfl
  | pair _ _ ih₁ ih₂ =>
    simp only [holes] at ht ⊢
    rw [ih₁ (by omega), ih₂ (by omega)]

/-- The overlay has no larger `f - c` at its variables than the term it is laid on: the
variables of a region lie below the variable of `S` that it fills, and `f - c` does not
increase with the depth. -/
theorem overlay_extraRoom_le {S t Ov : Term Symbol} (hO : Overlay S t Ov) (d : ℕ) :
    extraRoom m h d Ov ≤ extraRoom m h d S := by
  induction hO generalizing d with
  | left _ b => exact extraRoom_le d b
  | right _ _ => exact le_rfl
  | symbol _ => exact le_rfl
  | pair _ _ ih₁ ih₂ =>
    simp only [extraRoom_pair]
    have h1 := ih₁ (d + 1)
    have h2 := ih₂ (d + 1)
    omega

/-- One step of a product: the term `t` of a flow, with at most two variables, at most
`m_o - 2d` nodes and height at most `h - d`, overlaid on the term `S` (Lemma 2.5, RES-006), gives
an overlay with no more nodes plus room than `S`, and no more nodes plus `holeRoom` when `t` has
at most one variable. The regions of the step (Lemma "Regions", being placed in Paper IV
Section 3.4) are the subterms of `t` at the variables of `S`: the case `left`. -/
theorem overlay_room_le {S t Ov : Term Symbol} (hO : Overlay S t Ov) (d : ℕ)
    (hn : nodes t ≤ largestOdd m - 2 * d) (hh : d + height t ≤ h) (hk : holes t ≤ 2) :
    nodes Ov + room m h d Ov ≤ nodes S + room m h d S ∧
      (holes t ≤ 1 → nodes Ov + holeRoom m h d Ov ≤ nodes S + holeRoom m h d S) := by
  induction hO generalizing d with
  | left _ b =>
    have h1 := nodes_add_room_le (m := m) (h := h) b d hn hh hk
    have hsum := oneHoleBound_add_twoHoleExtra m h d
    refine ⟨?_, fun h2 => ?_⟩
    · simp only [room, holeRoom_var, extraRoom_var, nodes] at h1 ⊢
      omega
    · have := nodes_add_holeRoom_le (m := m) (h := h) b d hn hh h2
      simp only [holeRoom_var, nodes]
      omega
  | right _ _ => exact ⟨le_rfl, fun _ => le_rfl⟩
  | symbol _ => exact ⟨le_rfl, fun _ => le_rfl⟩
  | @pair a₁ a₂ b₁ b₂ c₁ c₂ h₁ h₂ ih₁ ih₂ =>
    simp only [nodes] at hn ⊢
    simp only [height] at hh
    simp only [holes] at hk ⊢
    have hn₁ := nodes_pos b₁
    have hn₂ := nodes_pos b₂
    have e₁ := overlay_extraRoom_le (m := m) (h := h) h₁ (d + 1)
    have e₂ := overlay_extraRoom_le (m := m) (h := h) h₂ (d + 1)
    simp only [room, holeRoom_pair, extraRoom_pair]
    refine ⟨?_, fun hk1 => ?_⟩
    · rcases (show (holes b₁ ≤ 1 ∧ holes b₂ ≤ 1) ∨ (holes b₁ = 2 ∧ holes b₂ = 0) ∨
          (holes b₁ = 0 ∧ holes b₂ = 2) by omega) with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · have i1 := (ih₁ (d + 1) (by omega) (by omega) (by omega)).2 k1
        have i2 := (ih₂ (d + 1) (by omega) (by omega) (by omega)).2 k2
        omega
      · have i1 := (ih₁ (d + 1) (by omega) (by omega) (by omega)).1
        have i2 := (ih₂ (d + 1) (by omega) (by omega) (by omega)).2 (by omega)
        have g := (room_of_ground (m := m) (h := h) (overlay_ground h₂ k2) (d + 1)).2
        simp only [room] at i1
        omega
      · have i1 := (ih₁ (d + 1) (by omega) (by omega) (by omega)).2 (by omega)
        have i2 := (ih₂ (d + 1) (by omega) (by omega) (by omega)).1
        have g := (room_of_ground (m := m) (h := h) (overlay_ground h₁ k1) (d + 1)).2
        simp only [room] at i2
        omega
    · have i1 := (ih₁ (d + 1) (by omega) (by omega) (by omega)).2 (by omega)
      have i2 := (ih₂ (d + 1) (by omega) (by omega) (by omega)).2 (by omega)
      omega

/-- `θ` sends every variable of `s` to a variable. -/
def Renames (θ : ℕ → Term Symbol) (s : Term Symbol) : Prop :=
  ∀ x, ¬ Term.Absent x s → ∃ y, θ x = .var y

/-- A renaming keeps the nodes, the variables, the height and the room of a term. -/
theorem renames_invariants {θ : ℕ → Term Symbol} {s : Term Symbol} (hr : Renames θ s) :
    nodes (s.subst θ) = nodes s ∧ holes (s.subst θ) = holes s ∧
      height (s.subst θ) = height s ∧
      ∀ d, holeRoom m h d (s.subst θ) = holeRoom m h d s ∧
        extraRoom m h d (s.subst θ) = extraRoom m h d s := by
  induction s with
  | var x =>
    obtain ⟨y, hy⟩ := hr x (fun hx => hx rfl)
    simp only [Term.subst_var, hy]
    exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | symbol _ => exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | pair a b iha ihb =>
    obtain ⟨n1, k1, t1, r1⟩ := iha fun x hx => hr x fun he => hx he.1
    obtain ⟨n2, k2, t2, r2⟩ := ihb fun x hx => hr x fun he => hx he.2
    refine ⟨?_, ?_, ?_, fun d => ?_⟩
    · rw [Term.subst_pair, nodes, nodes, n1, n2]
    · rw [Term.subst_pair, holes, holes, k1, k2]
    · rw [Term.subst_pair, height, height, t1, t2]
    · rw [Term.subst_pair, holeRoom_pair, extraRoom_pair, holeRoom_pair, extraRoom_pair,
        (r1 (d + 1)).1, (r2 (d + 1)).1, (r1 (d + 1)).2, (r2 (d + 1)).2]
      exact ⟨rfl, rfl⟩

/-- Two terms that are instances of each other differ by a renaming. -/
theorem renames_of_mutual {s t : Term Symbol} {θ σ : ℕ → Term Symbol} (h₁ : s.subst θ = t)
    (h₂ : t.subst σ = s) : Renames θ s := by
  intro x hx
  have hfix : s.subst (fun z => (θ z).subst σ) = s := by
    rw [← Term.subst_comp, h₁, h₂]
  have hv := subst_eq_on_occ hfix x hx
  cases hθ : θ x with
  | var y => exact ⟨y, rfl⟩
  | symbol _ => simp [hθ] at hv
  | pair _ _ => simp [hθ] at hv

/-- Two terms that are instances of each other have the same nodes, variables, height and
room. -/
theorem mutual_invariants {s t : Term Symbol} {θ σ : ℕ → Term Symbol} (h₁ : s.subst θ = t)
    (h₂ : t.subst σ = s) :
    nodes t = nodes s ∧ holes t = holes s ∧ height t = height s ∧
      ∀ d, room m h d t = room m h d s := by
  obtain ⟨n, k, e, r⟩ := renames_invariants (m := m) (h := h) (renames_of_mutual h₁ h₂)
  rw [h₁] at n k e r
  exact ⟨n, k, e, fun d => by simp only [room, (r d).1, (r d).2]⟩

/-- A threshold form of `extraRoom`: it is at least `k` exactly when `k = 0` or some variable
lies at a depth where `f - c` is at least `k`. -/
theorem le_extraRoom_iff (k d : ℕ) (t : Term Symbol) :
    k ≤ extraRoom m h d t ↔
      k = 0 ∨ 0 < measure (fun _ e => if k ≤ twoHoleExtra m h e then 1 else 0) d t := by
  induction t generalizing d with
  | var _ =>
    simp only [extraRoom_var, ResourceClosure.measure]
    split <;> omega
  | symbol _ =>
    simp only [extraRoom_symbol, ResourceClosure.measure]
    omega
  | pair a b iha ihb =>
    simp only [extraRoom_pair, ResourceClosure.measure, le_max_iff, iha, ihb]
    omega

/-- Balance keeps the room: two terms with the same variables at the same depths
(`Profile`, Definition 2.3, RES-004) have the same room. -/
theorem Profile.room_eq {A B : Term Symbol} (hp : Profile A B) :
    room m h 0 A = room m h 0 B := by
  have hh : holeRoom m h 0 A = holeRoom m h 0 B := hp _
  have key : ∀ k, k ≤ extraRoom m h 0 A ↔ k ≤ extraRoom m h 0 B := fun k => by
    rw [le_extraRoom_iff, le_extraRoom_iff, hp]
  have he : extraRoom m h 0 A = extraRoom m h 0 B :=
    le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)
  simp only [room, hh, he]

/-- The nodes that a substitution adds to a term: `|T[τ]| + holes(T) = |T| + ∑ |τ(x)|`, over
the variable occurrences `x` of `T`. -/
theorem nodes_subst_add_holes (τ : ℕ → Term Symbol) (d : ℕ) (T : Term Symbol) :
    nodes (T.subst τ) + holes T = nodes T + measure (fun x _ => nodes (τ x)) d T := by
  induction T generalizing d with
  | var _ => simp only [Term.subst_var, holes, nodes, ResourceClosure.measure]; omega
  | symbol _ => simp only [Term.subst_symbol, holes, nodes, ResourceClosure.measure]
  | pair a b iha ihb =>
    have h1 := iha (d + 1)
    have h2 := ihb (d + 1)
    simp only [Term.subst_pair, holes, nodes, ResourceClosure.measure]
    omega

/-- Two terms with the same variables at the same depths gain the same number of nodes under
any substitution: `|B[τ]| + |A| = |A[τ]| + |B|`. With Lemma "Regions" (2), being placed in
Paper IV Section 3.4, this is why a step adds to the far argument of a balanced product what its
regions add to the near one. -/
theorem Profile.nodes_subst {A B : Term Symbol} (hp : Profile A B) (τ : ℕ → Term Symbol) :
    nodes (B.subst τ) + nodes A = nodes (A.subst τ) + nodes B := by
  have ha := nodes_subst_add_holes τ 0 A
  have hb := nodes_subst_add_holes τ 0 B
  have hm : measure (fun x _ => nodes (τ x)) 0 A = measure (fun x _ => nodes (τ x)) 0 B := hp _
  have hk := hp.holes_eq
  omega

/-- One flow added to a balanced pair, the step of the proof of Theorem "Largest residuals"
(being placed in Paper IV Section 3.4): let `O` and `E` be the arguments of a balanced product
(`E` linear), and `[F, G]` a balanced flow (`G` linear, with no variable of `E`, at most two
variables, at most `m_o` nodes and height at most `h`), and `τ` a principal unifier of `G` and
`E`. Then the new product `[F[τ], O[τ]]` has `|O[τ]| + room(F[τ]) ≤ |O| + room(E)`. -/
theorem step_room {O E F G : Term Symbol} {τ : ℕ → Term Symbol}
    (hOE : Profile O E) (hFG : Profile F G) (hE : Linear E) (hG : Linear G)
    (hd : Disjoint E G) (hτ : Principal [(G, E)] τ)
    (hn : nodes G ≤ largestOdd m) (hh : height G ≤ h) (hk : holes G ≤ 2) :
    nodes (O.subst τ) + room m h 0 (F.subst τ) ≤ nodes O + room m h 0 E := by
  have he : E.subst τ = G.subst τ := (hτ.1 (G, E) (List.mem_singleton_self _)).symm
  obtain ⟨Ov, hOv⟩ := overlay_exists he
  obtain ⟨ρ, hρE, hρG⟩ := hOv.realize hE hG hd
  have hsol : Solves [(G, E)] ρ := by
    intro e he'
    rw [List.mem_singleton] at he'
    subst he'
    exact hρG.trans hρE.symm
  obtain ⟨θ, hθ⟩ := hτ.2 ρ hsol
  have h₁ : (E.subst τ).subst θ = Ov := by
    rw [← hρE]
    exact (FactorsThrough.subst_eq hθ E).symm
  have h₂ : Ov.subst τ = E.subst τ := hOv.agrees τ he
  obtain ⟨n, -, -, r⟩ := mutual_invariants (m := m) (h := h) h₁ h₂
  have hF : room m h 0 (F.subst τ) = room m h 0 (E.subst τ) := by
    rw [Profile.room_eq (hFG.subst τ), he]
  have hgain := Profile.nodes_subst hOE τ
  have hstep := (overlay_room_le (m := m) (h := h) hOv 0 (by omega) (by omega) hk).1
  rw [hF, ← r 0]
  omega

end Residuals
end Contraction
