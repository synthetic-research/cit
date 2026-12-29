import TranscendentalSyntaxMathlib.Width.AddressAutomaton
import TranscendentalSyntaxMathlib.Width.ProductsInStages
import TranscendentalSyntaxMathlib.Width.WalkMatchings

/-!
# Tracks along words

Proposition 7.24 "One orbit" (RES-132) of Paper IV (Resources), Section 7.9 ("Two positions per
index"), with its proof (Appendix A.6), for the words over indices `i` with pairs of terms
`E i = (t_i, t'_i)`: those of a one-symbol programme with its flows, and the routes of every
programme of the proposition, read as words of steps (R1). These are the steps of the proof that
follow one more index. A word `w` has the flow
`[L_w, R_w]`, defined up to renaming (`FlowOf`); a variable of `R_w` that also occurs in `L_w` is
*shared*. Part (2) of the proposition follows the depths at which the shared variables sit in
`L_w`.

* **Part (1), its first sentence** (`variant_args_of_step`): the right argument of the flow of
  `w i` depends only on the right argument of the flow of `w` and on `i`, up to renaming; so does
  the left argument of the flow of `i w` on the left argument of the flow of `w`. On the words of
  steps, this is the first sentence of part (1) for the routes of every programme of the
  proposition (`variant_right_of_route_step`).
* **One more index** (`flowOf_pathOf_pair`): with `σ` a principal unifier of `R_w ≐ t_i`, renamed
  apart for the places `0` and `1`, `L_{w i} = L_w[σ]` and `R_{w i} = t'_i[σ]`. The unifier sends
  a variable of `L_w` that `R_w` does not share to a fresh variable (`fresh_of_absent`), so the
  height of `L_{w i}` exceeds that of `L_w` only below the shared variables, by at most the pairs
  of `R_w` and `t_i` (`height_step_le`).
* **Addresses** (`exists_var_of_subtermAt_subst`, `exists_var_of_variant`): a variable at an
  address of `t[θ]` sits in the value `θ z` of a variable `z` at an address of `t`, the address in
  `t[θ]` being the address in `θ z` followed by that of `z`; a renaming carries a variable at an
  address to a variable at the same address.
* **Track steps** (`TrackStep`, `TrackChain`): the depth graph of the proof, with its vertices
  read as the flows `[z, R]` that mark one variable `z` of a right argument `R`, up to renaming. A
  step by `i` takes a flow `[Z, R']` of the path of `[z, R]` and `E i`, which carries `z` to `Z`
  and gives the next right argument `R'`, and marks a variable `z'` of `Z` that `R'` shares, at an
  address of `Z` whose length is the weight of the step. A step depends on `[z, R]` only up to
  renaming (`TrackStep.of_variant`): "the state of `w j` depends only on that of `w` and on `j`".
* **Tracks, backwards and forwards**: every shared variable of `L_{w i}` comes by a step from a
  shared variable of `L_w`, its address longer by the weight of the step
  (`exists_trackStep_of_flowOf_append`); and a track from the marked flow of a variable of `L_w`
  along a word `u` leads to a variable of `L_{w u}`, its address longer by the weight of the track
  (`exists_flowOf_of_trackChain`).

Not proved here: the second sentence of part (1), and part (2); Proposition 7.24 stays by hand
until they are.

Readings.

* (R1) The words are those of `Width/ProgrammeWords.lean`, `j :: js` with the path of their flows
  (`pathOfWord`), over any indices `i` with pairs of terms `E i`. For every programme of the
  proposition, take for indices the steps `s = (r, r')` of `Width/WalkMatchings.lean` (`Step`),
  with `E s = (t_r, t_{r'})` (`argAt`), the arguments of the step flow `E_s` of Section 7.9; the
  symbol of `E_s` plays no part in products. A route `s_1 ⋯ s_n` is then a word of steps, and
  its flow is a flow of the path of that word. In a one-symbol programme the routes are also
  read as the words of indices, whose steps go from the negative position to the positive one,
  and as the words read backwards: a route goes one way or the other, and the flow of a word
  read backwards is the flow of the word with its arguments exchanged. One more step backwards
  after a word read backwards is one more index at the front of the word.
* (R2) "Renamed apart" renames a term for the place `j` by `z ↦ Nat.pair j z` (`renameAt`), as
  `apartFrom` does. A variable of `L_w` that is not shared lies outside the equation, and every
  principal unifier sends it to a variable that occurs in no other of its values
  (`fresh_of_absent`), as the proof says with Paper I's Lemma A.1, "Variables outside the
  equations".
* (R3) A state of the proof is "the term R_w with its shared variables marked", and a vertex of
  its depth graph a state with one marked variable. Here a vertex is the flow `[z, R]`; the other
  shared variables need no mark, as a step marks only a variable that the next right argument
  shares, and every shared variable of `L_{w i}` is so marked from one of `L_w`. A step may mark
  `z'` at any address of `Z`, with the length of that address as weight, while an edge of the
  proof takes the largest depth; the largest weights agree.

Uses, from the core: `Clause`; `GroundBasis.Instance`, `Instance.refl` and `GroundBasis.Variant`;
`ProtectedFork.height`; `Term` with `pair`, `symbol`, `var` and `subst`, `Term.pair.injEq`,
`Term.subst_comp`, `Term.subst_pair`, `Term.subst_var` and `Term.var.inj`; `Term.Absent` and
`Term.absent_subst_var`; `FiniteUnification.Principal`, `Unused`, `Principal.injective_unused` and
`Principal.var_of_unused`; `ResourcePath.Path` with `cons` and `realizes`. From this package:
`Unification/UnifierHeight.lean` (`Unifiers.Subterm`, `Subterm.refl`, `Unifiers.pairNodes`,
`systemPairs`, `height_le_systemPairs`, `length_pairNodes_subst_var`), `Width/Rounds.lean`
(`Address`, `subtermAt`, `subtermAt_cons_eq_some`, `length_add_height_le`),
`Width/AddressAutomaton.lean` (`subtermAt_append`, `subtermAt_pair_append`, `subtermAt_subst`,
`eq_nil_of_subtermAt_eq_some`), `Width/SharedValues.lean` (`FlowOf`, `pathOf`, `flowOf_product`,
`exists_flowOf_iff`, `exists_flowOf_of_realizes`, `realizes_of_flowOf`, `variant_of_flowOf`),
`Width/RenamingApart.lean` (`renameAt`, `apartFrom`, `Renamed`, `renamed_apartFrom`,
`freshScopes_apartFrom`, `absent_renameAt`, `place_of_present`, `realizes_cons_iff`,
`realizes_of_renamed`), `Width/DisjointFlows.lean` (`realizes_appendPath`, `variant_symm`,
`height_of_variant`), `Width/DisjointProducts.lean` (`variant_left`, `instance_iff_of_variant`,
`realizes_one_iff`), `Width/ProductsInStages.lean` (`absent_subst_iff`, `principal_unused_absent`),
`Width/ProgrammeWords.lean` (`pathOfWord`, `pathOfWord_append`, `flowOf_appendPath_iff`,
`instance_right`), `Width/WalkMatchings.lean` (`Step` with `index`, `entry` and `exit`),
`Width/RouteFlows.lean` (`argAt`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath FiniteUnification GroundBasis ProtectedFork Matchings

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Addresses -/

/-- **A variable of a term under a substitution sits in the value of a variable**: a variable `y`
at the address `γ` of `t[θ]` is at an address `δ` of the value `θ z` of a variable `z` of `t` at
an address `β`, with `γ = δ ++ β`, addresses being read from the place up to the root. -/
theorem exists_var_of_subtermAt_subst (θ : Nat → Term Symbol) (t : Term Symbol) {γ : Address}
    {y : Nat} (h : subtermAt (t.subst θ) γ = some (.var y)) :
    ∃ (z : Nat) (δ β : Address), γ = δ ++ β ∧ subtermAt t β = some (.var z) ∧
      subtermAt (θ z) δ = some (.var y) := by
  have key : ∀ (γ : Address) {s : Term Symbol}, subtermAt (t.subst θ) γ = some s →
      (∃ s₀, subtermAt t γ = some s₀ ∧ s₀.subst θ = s) ∨
        ∃ (z : Nat) (δ β : Address), γ = δ ++ β ∧ subtermAt t β = some (.var z) ∧
          subtermAt (θ z) δ = some s := by
    intro γ
    induction γ with
    | nil =>
      intro s hs
      exact Or.inl ⟨t, rfl, Option.some.inj hs⟩
    | cons b α ih =>
      intro s hs
      obtain ⟨l, r, hα, rfl⟩ := subtermAt_cons_eq_some.mp hs
      rcases ih hα with ⟨s₀, h₀, he⟩ | ⟨z, δ, β, rfl, hβ, hδ⟩
      · cases s₀ with
        | var z =>
          exact Or.inr ⟨z, [b], α, rfl, h₀,
            subtermAt_cons_eq_some.mpr ⟨l, r, congrArg some he, rfl⟩⟩
        | symbol _ => cases he
        | pair l₀ r₀ =>
          rw [Term.subst_pair, Term.pair.injEq] at he
          refine Or.inl ⟨if b then r₀ else l₀, subtermAt_cons_eq_some.mpr ⟨l₀, r₀, h₀, rfl⟩, ?_⟩
          cases b
          · exact he.1
          · exact he.2
      · exact Or.inr ⟨z, b :: δ, β, rfl, hβ, subtermAt_cons_eq_some.mpr ⟨l, r, hδ, rfl⟩⟩
  rcases key γ h with ⟨s₀, h₀, he⟩ | h'
  · cases s₀ with
    | var z => exact ⟨z, [], γ, rfl, h₀, congrArg some he⟩
    | symbol _ => cases he
    | pair _ _ => cases he
  · exact h'

/-- **A renaming carries a variable at an address**: when `[s, t]` and `[s', t']` are renamings
of each other and `z` is the variable of `s` at the address `δ`, the subterm of `s'` at `δ` is a
variable `z'`, the flows `[z, t]` and `[z', t']` are renamings of each other, and `z'` occurs in
`t'` when `z` occurs in `t`. -/
theorem exists_var_of_variant {s t s' t' : Term Symbol} (h : Variant (.pair s t) (.pair s' t'))
    {δ : Address} {z : Nat} (hz : subtermAt s δ = some (.var z)) :
    ∃ z', subtermAt s' δ = some (.var z') ∧ Variant (.pair (.var z) t) (.pair (.var z') t') ∧
      (¬ Term.Absent z t → ¬ Term.Absent z' t') := by
  obtain ⟨⟨ρ', hρ'⟩, ⟨ρ, hρ⟩⟩ := h
  rw [Term.subst_pair, Term.pair.injEq] at hρ hρ'
  have h₁ : subtermAt s' δ = some (ρ z) := by
    rw [← hρ.1]
    exact subtermAt_subst ρ hz
  have h₂ : some (Term.var z) = some ((ρ z).subst ρ') := by
    rw [← hz, ← hρ'.1]
    exact subtermAt_subst ρ' h₁
  cases hz' : ρ z with
  | var z' =>
    rw [hz'] at h₁ h₂
    have hz'' : ρ' z' = .var z := (Option.some.inj h₂).symm
    refine ⟨z', h₁, ⟨⟨ρ', ?_⟩, ⟨ρ, ?_⟩⟩, fun ht ht' => ?_⟩
    · rw [Term.subst_pair, Term.subst_var, hz'', hρ'.2]
    · rw [Term.subst_pair, Term.subst_var, hz', hρ.2]
    · rw [← hρ.2, absent_subst_iff] at ht'
      have h₃ := ht' z ht
      rw [hz'] at h₃
      exact h₃ rfl
  | symbol _ =>
    rw [hz'] at h₂
    simp at h₂
  | pair _ _ =>
    rw [hz'] at h₂
    simp at h₂

/-! ## One more index -/

/-- **The flow of two flows** (`L_{w i} = L_w[σ]` and `R_{w i} = t'_i[σ]` in the proof of
Proposition 7.24): for flows `[a, b]` and `[c, d]`, renamed apart for the places `0` and `1`, and
a principal unifier `σ` of `b ≐ c` so renamed, `[a[σ], d[σ]]` is a flow of the path of `[a, b]`
and `[c, d]`. -/
theorem flowOf_pathOf_pair (a b c d : Term Symbol) {σ : Nat → Term Symbol}
    (hσ : Principal [(renameAt 0 b, renameAt 1 c)] σ) :
    FlowOf (pathOf (a, b) [(c, d)]) ((renameAt 0 a).subst σ) ((renameAt 1 d).subst σ) :=
  flowOf_product (w := apartFrom 0 (pathOf (a, b) [(c, d)])) (freshScopes_apartFrom _ 0)
    (fun x y => (realizes_of_renamed (renamed_apartFrom _ 0) x y).symm) hσ

/-- **Variables outside the equation are renamed to fresh ones** (reading (R2)): let `σ`
be a principal unifier of `b ≐ c`, renamed apart for the places `0` and `1`. A variable `z` that
is absent from `b` is sent, from the place `0`, to a variable `w` that occurs in no term renamed
for the place `1` and then substituted by `σ`. -/
theorem fresh_of_absent {b c : Term Symbol} {σ : Nat → Term Symbol}
    (hσ : Principal [(renameAt 0 b, renameAt 1 c)] σ) {z : Nat} (hz : Term.Absent z b) :
    ∃ w, σ (Nat.pair 0 z) = .var w ∧ ∀ d : Term Symbol, Term.Absent w ((renameAt 1 d).subst σ) := by
  have hpl : ∀ {x : Nat}, (Nat.unpair x).1 = 1 → x ≠ Nat.pair 0 z := fun hx he => by
    simp [he] at hx
  have hu : Unused (Nat.pair 0 z) [(renameAt 0 b, renameAt 1 c)] := by
    intro e he
    rw [List.mem_singleton.mp he]
    refine ⟨Term.absent_subst_var fun y hy he' => hy ?_, absent_renameAt (by simp) c⟩
    rw [(Nat.pair_eq_pair.mp he').2]
    exact hz
  obtain ⟨θ, hθ⟩ := hσ.var_of_unused
  obtain ⟨w, hw, -⟩ := hθ _ hu
  refine ⟨w, hw, fun d => (absent_subst_iff σ w _).mpr fun v hv => ?_⟩
  have hv1 := place_of_present hv
  by_cases hvu : Unused v [(renameAt 0 b, renameAt 1 c)]
  · obtain ⟨w', hw', -⟩ := hθ v hvu
    rw [hw']
    intro hww
    exact hpl hv1 (hσ.injective_unused hvu hu (by rw [hw', hw, hww]))
  · exact principal_unused_absent hσ hu hw hvu

/-- **The height after one more flow** (the bound `hgt(L_{w j}) ≤ max(hgt(L_w), p_w + B)` in the
proof of Proposition 7.24(2)): let `σ` be a principal unifier of `b ≐ c`, renamed apart for the
places `0` and `1`. If `a` has height at most `D`, and the depth of every variable of `a` that `b`
shares, plus the pairs of `b` and of `c`, is at most `D`, then `a[σ]`, renamed for the place `0`,
has height at most `D`. -/
theorem height_step_le {b c : Term Symbol} {σ : Nat → Term Symbol}
    (hσ : Principal [(renameAt 0 b, renameAt 1 c)] σ) :
    ∀ (a : Term Symbol) {D : Nat}, (∀ (γ : Address) (z : Nat), subtermAt a γ = some (.var z) →
      ¬ Term.Absent z b →
        γ.length + (Unifiers.pairNodes b).length + (Unifiers.pairNodes c).length ≤ D) →
      height a ≤ D → height ((renameAt 0 a).subst σ) ≤ D
  | .var z, D, h, _ => by
    by_cases hz : Term.Absent z b
    · obtain ⟨w, hw, -⟩ := fresh_of_absent hσ hz
      show height (σ (Nat.pair 0 z)) ≤ D
      rw [hw]
      exact Nat.zero_le D
    · have hsub : ∀ t : Term Symbol, ¬ Term.Absent (Nat.pair 0 z) t →
          Unifiers.Subterm (.var (Nat.pair 0 z)) t := by
        intro t
        induction t with
        | var x =>
          intro hx
          have hx' : x = Nat.pair 0 z := Classical.byContradiction fun hne => hx hne
          rw [hx']
          exact Unifiers.Subterm.refl _
        | symbol _ => intro hx; exact absurd trivial hx
        | pair l r ihl ihr =>
          intro hx
          by_cases hl : Term.Absent (Nat.pair 0 z) l
          · exact Or.inr (Or.inr (ihr fun hr => hx ⟨hl, hr⟩))
          · exact Or.inr (Or.inl (ihl hl))
      have hb : ¬ Term.Absent (Nat.pair 0 z) (renameAt 0 b) := fun h' =>
        (absent_subst_iff (fun y => Term.var (Nat.pair 0 y)) (Nat.pair 0 z) b).mp h' z hz rfl
      have hh := Unifiers.height_le_systemPairs hσ
        ⟨_, List.mem_singleton_self _, Or.inl (hsub _ hb)⟩
      have hK : (Unifiers.systemPairs [(renameAt 0 b, renameAt 1 c)]).length =
          (Unifiers.pairNodes b).length + (Unifiers.pairNodes c).length := by
        simp [Unifiers.systemPairs, renameAt, Unifiers.length_pairNodes_subst_var]
      rw [hK] at hh
      have h₀ := h [] z rfl hz
      rw [List.length_nil, Nat.zero_add] at h₀
      exact hh.trans h₀
  | .symbol _, _, _, _ => Nat.zero_le _
  | .pair l r, D, h, hD => by
    change 1 + max (height l) (height r) ≤ D at hD
    have hl := height_step_le hσ l (D := D - 1) (fun γ z hγ hz => by
      have h₀ := h (γ ++ [false]) z (by rw [subtermAt_pair_append]; exact hγ) hz
      rw [List.length_append, List.length_singleton] at h₀
      omega) (by omega)
    have hr := height_step_le hσ r (D := D - 1) (fun γ z hγ hz => by
      have h₀ := h (γ ++ [true]) z (by rw [subtermAt_pair_append]; exact hγ) hz
      rw [List.length_append, List.length_singleton] at h₀
      omega) (by omega)
    change 1 + max (height ((renameAt 0 l).subst σ)) (height ((renameAt 0 r).subst σ)) ≤ D
    omega

/-! ## Tracks -/

/-- **A step of a track** (the edges of the depth graph in the proof of Proposition 7.24(2);
reading (R3)): the flow `[z, R]` marks the variable `z` of a right argument `R`. After the index
`i`, a flow `[Z, R']` of the path of `[z, R]` and of the flow `E i` carries `z` to `Z` and gives
the next right argument `R'`; a variable `z'` of `Z` at the address `δ` that `R'` shares is marked
next, `k = δ.length` deeper. -/
def TrackStep (E : ι → Term Symbol × Term Symbol) (i : ι) (z : Nat) (R : Term Symbol)
    (k z' : Nat) (R' : Term Symbol) : Prop :=
  ∃ (Z : Term Symbol) (δ : Address), FlowOf (pathOf (.var z, R) [E i]) Z R' ∧
    subtermAt Z δ = some (.var z') ∧ ¬ Term.Absent z' R' ∧ δ.length = k

/-- **A step depends on the marked flow only up to renaming** (in the proof, "the state of `w j`
depends only on that of `w` and on `j`"): a step from `[z, R]` is a step, of the same weight and
to the same marked flow, from every renaming `[y, Q]` of `[z, R]`. -/
theorem TrackStep.of_variant {E : ι → Term Symbol × Term Symbol} {i : ι} {z k z' y : Nat}
    {R R' Q : Term Symbol} (h : TrackStep E i z R k z' R')
    (hv : Variant (.pair (.var z) R) (.pair (.var y) Q)) : TrackStep E i y Q k z' R' := by
  obtain ⟨Z, δ, hf, hδ, hz', hk⟩ := h
  have hr : Renamed (pathOf (.var z, R) [E i]) (pathOf (.var y, Q) [E i]) :=
    ⟨variant_symm hv, ⟨Instance.refl _, Instance.refl _⟩⟩
  exact ⟨Z, δ, fun x x' => (hf x x').trans (realizes_of_renamed hr x x'), hδ, hz', hk⟩

/-- **A track** (the paths of the depth graph in the proof of Proposition 7.24(2)): steps along
the indices of a word `u`, from the marked flow `[z, R]` to `[z', R']`, of total weight `n`. -/
inductive TrackChain (E : ι → Term Symbol × Term Symbol) (z : Nat) (R : Term Symbol) :
    List ι → Nat → Nat → Term Symbol → Prop
  /-- The empty track. -/
  | nil : TrackChain E z R [] 0 z R
  /-- A track followed by one more step. -/
  | snoc {u : List ι} {n z' : Nat} {R' : Term Symbol} {i : ι} {k z'' : Nat} {R'' : Term Symbol} :
      TrackChain E z R u n z' R' → TrackStep E i z' R' k z'' R'' →
        TrackChain E z R (u ++ [i]) (n + k) z'' R''

/-- **One more index, backwards** (proof of Proposition 7.24(2)): let `[L', R']` be a flow of the
word `w i`. Then `w` has a flow `[L, R]` such that
* every bound `D` on the height of `L` and on the depths of its variables that `R` shares, plus
  the pairs of `R` and of the left argument of `E i`, bounds the height of `L'`;
* every variable `z'` of `L'` at an address `γ'` that `R'` shares comes from a variable `z` of
  `L` at an address `γ` that `R` shares, by a track step from `[z, R]` of weight `k` to a renaming
  of `[z', R']`; `γ'` has the length `k + γ.length`, and `k` is at most the pairs of `R` and of
  the left argument of `E i`. -/
theorem exists_trackStep_of_flowOf_append {E : ι → Term Symbol × Term Symbol} {j i : ι}
    {js : List ι} {L' R' : Term Symbol} (hf : FlowOf (pathOfWord E j (js ++ [i])) L' R') :
    ∃ L R, FlowOf (pathOfWord E j js) L R ∧
      (∀ D, (∀ (γ : Address) (z : Nat), subtermAt L γ = some (.var z) → ¬ Term.Absent z R →
          γ.length + (Unifiers.pairNodes R).length + (Unifiers.pairNodes (E i).1).length ≤ D) →
        height L ≤ D → height L' ≤ D) ∧
      ∀ (γ' : Address) (z' : Nat), subtermAt L' γ' = some (.var z') → ¬ Term.Absent z' R' →
        ∃ (γ : Address) (z k z₁ : Nat) (R₁ : Term Symbol), subtermAt L γ = some (.var z) ∧
          ¬ Term.Absent z R ∧ TrackStep E i z R k z₁ R₁ ∧
          Variant (.pair (.var z₁) R₁) (.pair (.var z') R') ∧ γ'.length = k + γ.length ∧
          k ≤ (Unifiers.pairNodes R).length + (Unifiers.pairNodes (E i).1).length := by
  rw [pathOfWord_append] at hf
  obtain ⟨m, hm, -⟩ := (realizes_appendPath _ _ _ _).mp (realizes_of_flowOf hf)
  obtain ⟨L, R, hLR⟩ := exists_flowOf_of_realizes hm
  have hq : FlowOf (pathOfWord E i []) (E i).1 (E i).2 := fun x y =>
    (realizes_one_iff _ _ x y).symm
  have hf₂ := (flowOf_appendPath_iff hLR hq L' R').mp hf
  obtain ⟨σ, hσ⟩ := (exists_flowOf_iff _).mp ⟨L', R', hf₂⟩
  have hv := variant_of_flowOf hf₂ (flowOf_pathOf_pair L R (E i).1 (E i).2 hσ)
  refine ⟨L, R, hLR, fun D hD hL => ?_, fun γ' z' hγ' hz' => ?_⟩
  · rw [height_of_variant (variant_left hv)]
    exact height_step_le hσ L hD hL
  · obtain ⟨z₁, hz₁, hv₁, hs₁⟩ := exists_var_of_variant hv hγ'
    have hθ : (renameAt 0 L).subst σ = L.subst fun y => σ (Nat.pair 0 y) :=
      Term.subst_comp _ _ L
    rw [hθ] at hz₁
    obtain ⟨z, δ, γ, rfl, hγ, hδ⟩ := exists_var_of_subtermAt_subst _ L hz₁
    change subtermAt (σ (Nat.pair 0 z)) δ = some (.var z₁) at hδ
    have hzR : ¬ Term.Absent z R := fun hzR => by
      obtain ⟨w, hw, hfresh⟩ := fresh_of_absent hσ hzR
      rw [hw] at hδ
      have hδ0 := eq_nil_of_subtermAt_eq_some rfl hδ
      subst hδ0
      have hwz : w = z₁ := Term.var.inj (Option.some.inj hδ)
      exact hs₁ hz' (by rw [← hwz]; exact hfresh (E i).2)
    have hk := height_step_le hσ (.var z)
      (D := (Unifiers.pairNodes R).length + (Unifiers.pairNodes (E i).1).length)
      (fun γ₀ z₀ h₀ _ => by rw [eq_nil_of_subtermAt_eq_some rfl h₀]; simp) (Nat.zero_le _)
    refine ⟨γ, z, δ.length, z₁, (renameAt 1 (E i).2).subst σ, hγ, hzR,
      ⟨σ (Nat.pair 0 z), δ, flowOf_pathOf_pair (.var z) R (E i).1 (E i).2 hσ, hδ, hs₁ hz', rfl⟩,
      variant_symm hv₁, List.length_append, ?_⟩
    exact (Nat.le_add_right _ _).trans ((length_add_height_le hδ).trans hk)

/-- **Tracks, forwards** (proof of Proposition 7.24(2)): let `[L, R]` be a flow of a word `w`,
with a variable `z` of `L` at the address `γ`, and let `[z, R]` be a renaming of `[y, Q]`. A
track from `[y, Q]` along a word `u`, of weight `n`, to `[y', Q']` gives the word `w u` a flow
`[L', R']` with a variable `z'` of `L'` at an address of length `n + γ.length`, and `[z', R']` is
a renaming of `[y', Q']`. -/
theorem exists_flowOf_of_trackChain {E : ι → Term Symbol × Term Symbol} {y : Nat}
    {Q : Term Symbol} {u : List ι} {n y' : Nat} {Q' : Term Symbol}
    (hc : TrackChain E y Q u n y' Q') :
    ∀ {j : ι} {js : List ι} {L R : Term Symbol} {γ : Address} {z : Nat},
      FlowOf (pathOfWord E j js) L R → subtermAt L γ = some (.var z) →
      Variant (.pair (.var z) R) (.pair (.var y) Q) →
      ∃ (L' R' : Term Symbol) (γ' : Address) (z' : Nat),
        FlowOf (pathOfWord E j (js ++ u)) L' R' ∧ subtermAt L' γ' = some (.var z') ∧
        γ'.length = n + γ.length ∧ Variant (.pair (.var z') R') (.pair (.var y') Q') := by
  induction hc with
  | nil =>
    intro j js L R γ z hf hγ hv
    exact ⟨L, R, γ, z, by rw [List.append_nil]; exact hf, hγ, (Nat.zero_add _).symm, hv⟩
  | @snoc u n y₁ Q₁ i k y₂ Q₂ _ hs ih =>
    intro j js L R γ z hf hγ hv
    obtain ⟨L₁, R₁, γ₁, z₁, hf₁, hγ₁, hlen₁, hv₁⟩ := ih hf hγ hv
    obtain ⟨Z, δ, hZ, hδ, -, hk⟩ := hs.of_variant (variant_symm hv₁)
    obtain ⟨σ, hσ⟩ := (exists_flowOf_iff _).mp ⟨Z, Q₂, hZ⟩
    obtain ⟨z₂, hz₂, hv₂, -⟩ := exists_var_of_variant
      (variant_of_flowOf hZ (flowOf_pathOf_pair (.var z₁) R₁ (E i).1 (E i).2 hσ)) hδ
    have hq : FlowOf (pathOfWord E i []) (E i).1 (E i).2 := fun x x' =>
      (realizes_one_iff _ _ x x').symm
    have h₁ : subtermAt ((renameAt 0 L₁).subst σ) γ₁ = some (σ (Nat.pair 0 z₁)) :=
      subtermAt_subst σ (subtermAt_subst _ hγ₁)
    refine ⟨(renameAt 0 L₁).subst σ, (renameAt 1 (E i).2).subst σ, δ ++ γ₁, z₂, ?_, ?_, ?_,
      variant_symm hv₂⟩
    · rw [← List.append_assoc, pathOfWord_append]
      exact (flowOf_appendPath_iff hf₁ hq _ _).mpr (flowOf_pathOf_pair L₁ R₁ (E i).1 (E i).2 hσ)
    · rw [subtermAt_append, h₁]
      exact hz₂
    · rw [List.length_append, hk, hlen₁]
      omega

/-! ## Part (1), its first sentence -/

/-- **Proposition 7.24(1), its first sentence** (RES-132; reading (R1)): the right
argument of the flow of a word `w i` depends, up to renaming, only on the right argument of the
flow of `w` and on `i`; and the left argument of the flow of `i w`, the right argument of the flow
of `w` read backwards followed by `i` read backwards, only on the left argument of the flow of `w`
and on `i`. For the routes of every programme, read as words of steps, see
`variant_right_of_route_step`. -/
theorem variant_args_of_step {E : ι → Term Symbol × Term Symbol} {i j j₂ : ι} {js js₂ : List ι}
    {L R L₂ R₂ : Term Symbol} (hf : FlowOf (pathOfWord E j js) L R)
    (hf₂ : FlowOf (pathOfWord E j₂ js₂) L₂ R₂) :
    (Variant R R₂ → ∀ L' R' L₂' R₂' : Term Symbol, FlowOf (pathOfWord E j (js ++ [i])) L' R' →
      FlowOf (pathOfWord E j₂ (js₂ ++ [i])) L₂' R₂' → Variant R' R₂') ∧
    (Variant L L₂ → ∀ L' R' L₂' R₂' : Term Symbol, FlowOf (pathOfWord E i (j :: js)) L' R' →
      FlowOf (pathOfWord E i (j₂ :: js₂)) L₂' R₂' → Variant L' L₂') := by
  have hright : ∀ {p : Path Symbol} {a b : Term Symbol}, FlowOf p a b →
      ∀ y, Instance y b ↔ ∃ x, p.realizes x y := fun {p a b} h y => by
    constructor
    · rintro ⟨ρ, rfl⟩
      exact ⟨a.subst ρ, (h _ _).mp ⟨ρ, rfl⟩⟩
    · rintro ⟨x, hx⟩
      exact instance_right ((h x y).mpr hx)
  have hleft : ∀ {p : Path Symbol} {a b : Term Symbol}, FlowOf p a b →
      ∀ x, Instance x a ↔ ∃ y, p.realizes x y := fun {p a b} h x => by
    constructor
    · rintro ⟨ρ, rfl⟩
      exact ⟨b.subst ρ, (h _ _).mp ⟨ρ, rfl⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨ρ, hρ⟩ := (h x y).mpr hy
      rw [Term.subst_pair, Term.pair.injEq] at hρ
      exact ⟨ρ, hρ.1⟩
  have hcons : ∀ (a b : Term Symbol) (p : Path Symbol) (y : Term Symbol),
      (∃ x, (Path.cons a b p).realizes x y) ↔ ∃ m, Instance m b ∧ p.realizes m y := by
    intro a b p y
    simp only [realizes_cons_iff]
    constructor
    · rintro ⟨x, m, hxm, hm⟩
      exact ⟨m, instance_right hxm, hm⟩
    · rintro ⟨m, ⟨ρ, rfl⟩, hm⟩
      exact ⟨a.subst ρ, b.subst ρ, ⟨ρ, Term.subst_pair ρ a b⟩, hm⟩
  have hcons' : ∀ (a b : Term Symbol) (p : Path Symbol) (x : Term Symbol),
      (∃ y, (Path.cons a b p).realizes x y) ↔
        ∃ m, Instance (.pair x m) (.pair a b) ∧ ∃ y, p.realizes m y := by
    intro a b p x
    simp only [realizes_cons_iff]
    exact ⟨fun ⟨y, m, h₁, h₂⟩ => ⟨m, h₁, y, h₂⟩, fun ⟨m, h₁, y, h₂⟩ => ⟨y, m, h₁, h₂⟩⟩
  have hq : FlowOf (pathOfWord E i []) (E i).1 (E i).2 := fun x y =>
    (realizes_one_iff _ _ x y).symm
  refine ⟨fun hR L' R' L₂' R₂' h₁ h₂ => ?_, fun hL L' R' L₂' R₂' h₁ h₂ => ?_⟩
  · rw [pathOfWord_append] at h₁ h₂
    have key : ∀ y, Instance y R' ↔ Instance y R₂' := fun y =>
      (hright ((flowOf_appendPath_iff hf hq _ _).mp h₁) y).trans ((hcons L R _ y).trans
        ((exists_congr fun m => and_congr (instance_iff_of_variant hR) Iff.rfl).trans
          ((hcons L₂ R₂ _ y).symm.trans
            (hright ((flowOf_appendPath_iff hf₂ hq _ _).mp h₂) y).symm)))
    exact ⟨(key R').mp (Instance.refl _), (key R₂').mpr (Instance.refl _)⟩
  · have key : ∀ x, Instance x L' ↔ Instance x L₂' := fun x =>
      (hleft h₁ x).trans ((hcons' _ _ _ x).trans
        ((exists_congr fun m => and_congr Iff.rfl ((hleft hf m).symm.trans
          ((instance_iff_of_variant hL).trans (hleft hf₂ m)))).trans
          ((hcons' _ _ _ x).symm.trans (hleft h₂ x).symm)))
    exact ⟨(key L').mp (Instance.refl _), (key L₂').mpr (Instance.refl _)⟩

/-- **Proposition 7.24(1), its first sentence, for every programme** (RES-132; reading (R1)):
take for indices the steps `s = (r, r')` of a programme `P` (`Step`), with the arguments
`E s = (t_r, t_{r'})` of the step flow `E_s` (`argAt`), so that a route is a word of steps. The
right argument of the flow of a route `ρ s` depends, up to renaming, only on the right argument
of the flow of `ρ` and on `s`. -/
theorem variant_right_of_route_step (P : ι → Clause Symbol) {s₁ s₂ s : Step ι}
    {ss₁ ss₂ : List (Step ι)} {L₁ R₁ L₂ R₂ L₁' R₁' L₂' R₂' : Term Symbol}
    (hf₁ : FlowOf (pathOfWord (fun x => (argAt P x.index x.entry, argAt P x.index x.exit)) s₁
      ss₁) L₁ R₁)
    (hf₂ : FlowOf (pathOfWord (fun x => (argAt P x.index x.entry, argAt P x.index x.exit)) s₂
      ss₂) L₂ R₂) (hv : Variant R₁ R₂)
    (h₁ : FlowOf (pathOfWord (fun x => (argAt P x.index x.entry, argAt P x.index x.exit)) s₁
      (ss₁ ++ [s])) L₁' R₁')
    (h₂ : FlowOf (pathOfWord (fun x => (argAt P x.index x.entry, argAt P x.index x.exit)) s₂
      (ss₂ ++ [s])) L₂' R₂') : Variant R₁' R₂' :=
  (variant_args_of_step hf₁ hf₂).1 hv L₁' R₁' L₂' R₂' h₁ h₂

end GradedFlows
end Contraction
