import TranscendentalSyntax.Width.Chains.PathClosure
import TranscendentalSyntaxMathlib.Width.HeightDecision
import TranscendentalSyntaxMathlib.Width.RoutePowers

/-!
# Closed routes close when the routes have values

Proposition 7.5(1) (RES-075) of Paper IV (Resources) at main 1bc4e5e9, "`H_d` holds exactly when
every tree matching has a ground unifier within height `d`", read on the one-symbol programmes of
`Width/RouteFlows.lean` with any indices (Section 7.9, "Two positions per index", being placed).
The tree matchings of a one-symbol programme are the paths of its routes, so the criterion of
`Width/GroundRoutes.lean` loses its clause on closed routes: `H_d` holds exactly when every route
has ground values within height `d` along it (`OneSymbol.satisfiesHeight_iff_routeValues`). The
printed proof follows a walk of cells into the tree covering of a matching; this one uses neither
cells nor coverings, but the powers of the closed routes and their symmetry.

* **The cyclic system** (`cycleEquations`, `solves_of_steps`, `rotateSlots`, `solves_rotate`):
  values along a power `ρ^K` of a word `ρ` of length `n` that end where they begin solve the
  equations of its `K n` places in a cycle, the variables of each place renamed apart by `slot`.
  The rotation of the places by one copy of `ρ` keeps the solutions, and brings every variable
  back after `K` steps (`rotateSlots_iterate`).
* **A symmetric system has a symmetric ground solution** (`exists_invariant_solution`): a principal
  unifier `θ` of the system, rotated, is a solution, so it is `θ` followed by a substitution `η`.
  This `η` cannot lower the weight of a term (`weight`, `weight_le_subst`), and the weights return
  after `K` steps, so `η` keeps the weight of every `θ v` and sends its variables to variables
  (`var_of_weight_subst_le`). Sending every variable of `θ` to one symbol then gives a ground
  solution that the rotation keeps, no higher than any solution (`height_subst_symbol`).
* **The word closes** (`closing_of_invariant`, `closing_of_cycle`): a solution that the rotation
  keeps gives values along `ρ` that end where they begin, within the heights of the solution. So
  `ρ` closes within height `d` when one of its powers does (`closing_of_power`), the converse of
  `realizes_powerTail` (`Width/RoutePowers.lean`) for values within a height.
* **Some power closes** (`closing_of_powers`): when every power of `ρ` has values within height
  `d`, the values along `ρ^(N + 1)`, with every symbol outside the flows replaced by one symbol
  (`valuePairs_project`), lie among the `N` ground values within height `d` over the remaining
  symbols (`groundValues`). Two of them at the ends of copies of `ρ` agree, and the values between
  them close a power of `ρ`.
* **`H_d` on the routes** (`closing_of_routes`, `OneSymbol.satisfiesHeight_iff_routeValues`): the
  powers of a closed route are routes (`isClosedRoute_powerTail`), so a closed route closes within
  height `d` when every route has values within height `d`.

Closed routes are still needed for (H), which fixes no height: in `[a⁻(y), a⁺((y, y'))]` on `{a}`
(Paper IV, after Proposition 7.4) every route has values, but the closed route of one letter asks
for `y ≐ (y, y')`.

Uses, from the core: `ResourceClosure.principal_exists`; `FiniteUnification.Equation`, `Solves`,
`Principal`, `FactorsThrough`; `ResourcePath.height_le_subst`; `Term.subst_comp`,
`Term.subst_congr_of_absent`, `Term.subst_rename`, `Term.rename`, `Term.Absent`; `slot`, `unslot`,
`unslot_slot`, `renameSlots`, `renameSlots_slot`; `ResourceAlphabet.project`;
`ProtectedFork.height`. From Lean's library and Mathlib: `Function.iterate_succ_apply'`,
`monotone_nat_of_le_succ`, `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`, `Nat.mod_add_mod`,
`Nat.mod_mod_of_dvd`. From this package: `Width/GroundRoutes.lean` (`GroundWithin`, `ValueStep`,
`valuePairs`, `valuePairs_of_values`, `values_of_valuePairs`, `absent_subst_of_ground`,
`OneSymbol.satisfiesHeight_iff_valuePairs`), `Width/HeightDecision.lean` (`groundValues`,
`groundWithin_of_mem`, `project_mem_groundValues`, `valuePairs_project`, `flowSymbols`,
`over_flowSymbols`), `Width/RoutePowers.lean` (`powerTail`, `isClosedRoute_powerTail`),
`Width/ProgrammeWords.lean` (`IsRoute`, `IsClosedRoute`), `Width/RouteFlows.lean` (`OneSymbol`,
`HasPosition`) and `Width/Matchings.lean` (`SatisfiesHeight`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourceInteraction FiniteUnification GroundBasis ProtectedFork
  ResourceAlphabet GradedFlows

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## A weight that only maps of variables to variables keep -/

/-- The **weight** of a term: `1` for a variable, `2` for a symbol, and `2` more than the weights
of its two children for a pair. -/
def weight : Term Symbol → Nat
  | .var _ => 1
  | .symbol _ => 2
  | .pair a b => weight a + weight b + 2

/-- Every term has weight at least `1`, and only a variable has weight `1`. -/
theorem one_le_weight : ∀ t : Term Symbol, 1 ≤ weight t
  | .var _ => Nat.le_refl 1
  | .symbol _ => Nat.le_succ 1
  | .pair a b => by
    show 1 ≤ weight a + weight b + 2
    omega

/-- A substitution never lowers the weight. -/
theorem weight_le_subst (η : Nat → Term Symbol) :
    ∀ t : Term Symbol, weight t ≤ weight (t.subst η)
  | .var x => one_le_weight (η x)
  | .symbol _ => Nat.le_refl _
  | .pair a b => by
    have ha := weight_le_subst η a
    have hb := weight_le_subst η b
    show weight a + weight b + 2 ≤ weight (a.subst η) + weight (b.subst η) + 2
    omega

/-- **A substitution that does not raise the weight of a term sends its variables to variables.** -/
theorem var_of_weight_subst_le {η : Nat → Term Symbol} :
    ∀ {t : Term Symbol}, weight (t.subst η) ≤ weight t →
      ∀ y, ¬ Term.Absent y t → ∃ z, η y = .var z
  | .var x, h, y, hy => by
    have hxy : x = y := by
      by_contra hne
      exact hy hne
    subst hxy
    change weight (η x) ≤ 1 at h
    cases hx : η x with
    | var z => exact ⟨z, rfl⟩
    | symbol _ =>
      rw [hx] at h
      change 2 ≤ 1 at h
      exact absurd h (by omega)
    | pair a b =>
      rw [hx] at h
      change weight a + weight b + 2 ≤ 1 at h
      exact absurd h (by omega)
  | .symbol _, _, _, hy => absurd trivial hy
  | .pair a b, h, y, hy => by
    have ha := weight_le_subst η a
    have hb := weight_le_subst η b
    change weight (a.subst η) + weight (b.subst η) + 2 ≤ weight a + weight b + 2 at h
    by_cases hya : Term.Absent y a
    · exact var_of_weight_subst_le (t := b) (by omega) y fun hyb => hy ⟨hya, hyb⟩
    · exact var_of_weight_subst_le (t := a) (by omega) y hya

/-- Sending every variable to a symbol keeps the height. -/
theorem height_subst_symbol (c : Symbol) :
    ∀ t : Term Symbol, height (t.subst fun _ => .symbol c) = height t
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair a b => by
    change 1 + max (height (a.subst fun _ => .symbol c)) (height (b.subst fun _ => .symbol c)) =
      1 + max (height a) (height b)
    rw [height_subst_symbol c a, height_subst_symbol c b]

/-! ## A symmetric system has a symmetric ground solution -/

/-- **A symmetric system has a symmetric ground solution**: let a map `τ` of variables keep the
solutions of a system of equations, and bring every variable `v` with `W v` back after `k ≥ 1`
steps. If the system has a solution `ρ₀`, it has a ground solution `σ` that `τ` keeps on these
variables, and that is no higher than `ρ₀` on any term: a principal unifier with every variable
sent to the symbol `c`. -/
theorem exists_invariant_solution {eqs : List (Equation Symbol)} (τ : Nat → Nat)
    (hτ : ∀ ρ : Nat → Term Symbol, Solves eqs ρ → Solves eqs fun v => ρ (τ v))
    {k : Nat} (hk : 0 < k) {W : Nat → Prop} (hper : ∀ v, W v → τ^[k] v = v)
    {ρ₀ : Nat → Term Symbol} (h₀ : Solves eqs ρ₀) (c : Symbol) :
    ∃ σ : Nat → Term Symbol, Solves eqs σ ∧ (∀ v, W v → σ (τ v) = σ v) ∧
      (∀ v y, Term.Absent y (σ v)) ∧
      ∀ t : Term Symbol, height (t.subst σ) ≤ height (t.subst ρ₀) := by
  obtain ⟨θ, hθs, hθ⟩ := ResourceClosure.principal_exists ⟨ρ₀, h₀⟩
  obtain ⟨η, hη⟩ : ∃ η : Nat → Term Symbol, ∀ x, θ (τ x) = Term.subst η (θ x) :=
    hθ _ (hτ θ hθs)
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : Nat → Term Symbol, ∀ x, ρ₀ x = Term.subst η₀ (θ x) := hθ ρ₀ h₀
  have hcomp : ∀ t : Term Symbol,
      t.subst (fun v => (θ v).subst fun _ => .symbol c) = (t.subst θ).subst fun _ => .symbol c :=
    fun t => (Term.subst_comp θ _ t).symm
  refine ⟨fun v => (θ v).subst fun _ => .symbol c, fun e he => ?_, fun v hv => ?_,
    fun v y => absent_subst_of_ground (σ := fun _ => Term.symbol c) (fun _ _ => trivial) y (θ v),
    fun t => ?_⟩
  · rw [hcomp, hcomp, hθs e he]
  · have hmono : Monotone fun m => weight (θ (τ^[m] v)) := by
      refine monotone_nat_of_le_succ fun m => ?_
      show weight (θ (τ^[m] v)) ≤ weight (θ (τ^[m + 1] v))
      rw [Function.iterate_succ_apply', hη]
      exact weight_le_subst η _
    have h1 : weight (θ (τ^[1] v)) ≤ weight (θ (τ^[k] v)) := hmono (show 1 ≤ k from hk)
    rw [Function.iterate_one, hper v hv, hη] at h1
    have hvar := var_of_weight_subst_le h1
    show (θ (τ v)).subst (fun _ => Term.symbol c) = (θ v).subst fun _ => Term.symbol c
    rw [hη, Term.subst_comp]
    refine Term.subst_congr_of_absent fun y hy => ?_
    obtain ⟨z, hz⟩ := hvar y hy
    show (η y).subst (fun _ => Term.symbol c) = Term.symbol c
    rw [hz]
    rfl
  · rw [hcomp, height_subst_symbol]
    have hρ : t.subst ρ₀ = (t.subst θ).subst η₀ := by
      rw [Term.subst_comp]
      exact congrArg (fun σ => t.subst σ) (funext hη₀)
    rw [hρ]
    exact ResourcePath.height_le_subst η₀ _

/-! ## The cyclic system of a power of a word -/

/-- The equations of `L` places in a cycle, with the letter `c t` at the place `t`: the right
argument of the flow at each place, with its variables renamed apart by `slot`, equals the left
argument at the next place, the last place followed by the first. -/
def cycleEquations (E : ι → Term Symbol × Term Symbol) (c : Nat → ι) (L : Nat) :
    List (Equation Symbol) :=
  (List.range L).map fun t =>
    ((E (c t)).2.rename (slot t), (E (c (t + 1))).1.rename (slot ((t + 1) % L)))

/-- The substitution of the variables renamed apart by place: `slot t x` takes the value of `x`
under the substitution `τs t` of the place `t`. -/
def placeSubst (τs : Nat → Nat → Term Symbol) (v : Nat) : Term Symbol :=
  match unslot v with
  | some (t, x) => τs t x
  | none => .var v

theorem placeSubst_slot (τs : Nat → Nat → Term Symbol) (t x : Nat) :
    placeSubst τs (slot t x) = τs t x := by
  simp [placeSubst]

/-- **Steps around a cycle solve the cyclic system**: steps at the `L` places, each ending where
the next begins, and the last where the first begins. -/
theorem solves_of_steps {E : ι → Term Symbol × Term Symbol} {c : Nat → ι} {L : Nat}
    (hcL : c L = c 0) (τs : Nat → Nat → Term Symbol) (l r : Nat → Term Symbol)
    (hst : ∀ t < L, (E (c t)).1.subst (τs t) = l t ∧ (E (c t)).2.subst (τs t) = r t)
    (hlk : ∀ t, t + 1 < L → r t = l (t + 1)) (hcl : r (L - 1) = l 0) :
    Solves (cycleEquations E c L) (placeSubst τs) := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  have ht : t < L := List.mem_range.mp ht
  show ((E (c t)).2.rename (slot t)).subst (placeSubst τs) =
    ((E (c (t + 1))).1.rename (slot ((t + 1) % L))).subst (placeSubst τs)
  simp only [Term.subst_rename, placeSubst_slot]
  rw [(hst t ht).2]
  by_cases h : t + 1 < L
  · rw [Nat.mod_eq_of_lt h, (hst (t + 1) h).1, hlk t h]
  · have he : t + 1 = L := by omega
    rw [he, Nat.mod_self, hcL, (hst 0 (by omega)).1, ← hcl]
    congr 1
    omega

/-- The rotation of the places of a cycle of `L` places by `n`, on the variables renamed apart by
place: `slot t x` goes to `slot ((t + n) % L) x`. -/
def rotateSlots (n L : Nat) : Nat → Nat :=
  renameSlots fun t => (t + n) % L

theorem rotateSlots_slot (n L t x : Nat) :
    rotateSlots n L (slot t x) = slot ((t + n) % L) x :=
  renameSlots_slot _ t x

/-- After `m` steps, the rotation has moved the places by `m n`. -/
theorem rotateSlots_iterate (n L x : Nat) :
    ∀ m t, t < L → (rotateSlots n L)^[m] (slot t x) = slot ((t + m * n) % L) x
  | 0, t, ht => by simp [Nat.mod_eq_of_lt ht]
  | m + 1, t, ht => by
    rw [Function.iterate_succ_apply', rotateSlots_iterate n L x m t ht, rotateSlots_slot,
      Nat.mod_add_mod]
    have h : t + m * n + n = t + (m + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [h]

/-- **The rotation by `n` places keeps the solutions** of the cyclic system, when the letters
repeat every `n` places and also every `L` places. -/
theorem solves_rotate {E : ι → Term Symbol × Term Symbol} {c : Nat → ι} {n L : Nat}
    (hL : 0 < L) (hc : ∀ t, c (t % L) = c t) (hcn : ∀ t, c (t + n) = c t)
    {ρ : Nat → Term Symbol} (hρ : Solves (cycleEquations E c L) ρ) :
    Solves (cycleEquations E c L) fun v => ρ (rotateSlots n L v) := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  have h := hρ _ (List.mem_map.mpr ⟨(t + n) % L, List.mem_range.mpr (Nat.mod_lt _ hL), rfl⟩)
  change ((E (c ((t + n) % L))).2.rename (slot ((t + n) % L))).subst ρ =
    ((E (c ((t + n) % L + 1))).1.rename (slot (((t + n) % L + 1) % L))).subst ρ at h
  show ((E (c t)).2.rename (slot t)).subst (fun v => ρ (rotateSlots n L v)) =
    ((E (c (t + 1))).1.rename (slot ((t + 1) % L))).subst (fun v => ρ (rotateSlots n L v))
  simp only [Term.subst_rename, rotateSlots_slot] at h ⊢
  have h1 : c ((t + n) % L) = c t := by rw [hc, hcn]
  have h2 : c ((t + n) % L + 1) = c (t + 1) := by
    rw [← hc, Nat.mod_add_mod, hc, Nat.add_right_comm, hcn]
  have h3 : ((t + 1) % L + n) % L = ((t + n) % L + 1) % L := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  rw [h1, h2] at h
  rw [h3]
  exact h

/-! ## The letters of the powers of a word -/

/-- The letter at the place `t` of the powers of the word `j :: js`: the one at `t mod n`, for `n`
the length of the word. -/
def cycleLetter (j : ι) (js : List ι) (t : Nat) : ι :=
  (j :: js).getD (t % (js.length + 1)) j

theorem cycleLetter_add_mul (j : ι) (js : List ι) (t q : Nat) :
    cycleLetter j js (t + q * (js.length + 1)) = cycleLetter j js t := by
  simp only [cycleLetter, Nat.add_mul_mod_self_right]

theorem cycleLetter_add (j : ι) (js : List ι) (t : Nat) :
    cycleLetter j js (t + (js.length + 1)) = cycleLetter j js t := by
  have h := cycleLetter_add_mul j js t 1
  rwa [Nat.one_mul] at h

theorem cycleLetter_mod (j : ι) (js : List ι) (K t : Nat) :
    cycleLetter j js (t % (K * (js.length + 1))) = cycleLetter j js t := by
  simp only [cycleLetter, Nat.mod_mod_of_dvd t (Nat.dvd_mul_left (js.length + 1) K)]

theorem getElem?_cycleLetter (j : ι) (js : List ι) {t : Nat} (ht : t < js.length + 1) :
    (j :: js)[t]? = some (cycleLetter j js t) := by
  rw [cycleLetter, Nat.mod_eq_of_lt ht, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using ht)]
  rfl

theorem length_powerTail (j : ι) (js : List ι) :
    ∀ m, (j :: powerTail j js m).length = (m + 1) * (js.length + 1)
  | 0 => by simp [powerTail]
  | m + 1 => by
    have h := length_powerTail j js m
    simp only [powerTail, List.length_cons, List.length_append] at h ⊢
    rw [Nat.add_mul (m + 1) 1, Nat.one_mul, ← h]
    omega

theorem mem_of_mem_powerTail {j i : ι} {js : List ι} :
    ∀ {m}, i ∈ j :: powerTail j js m → i ∈ j :: js
  | 0, h => h
  | m + 1, h => by
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact List.mem_cons_self
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_cons_of_mem _ h
      · exact mem_of_mem_powerTail h

/-- The letters of the powers of `j :: js` are the `cycleLetter`s. -/
theorem getElem?_powerTail (j : ι) (js : List ι) :
    ∀ m t, t < (m + 1) * (js.length + 1) →
      (j :: powerTail j js m)[t]? = some (cycleLetter j js t)
  | 0, t, ht => getElem?_cycleLetter j js (t := t) (by simpa using ht)
  | m + 1, t, ht => by
    have hw : j :: powerTail j js (m + 1) = (j :: js) ++ (j :: powerTail j js m) := rfl
    rw [hw]
    by_cases hlt : t < js.length + 1
    · rw [List.getElem?_append_left (by simpa using hlt)]
      exact getElem?_cycleLetter j js hlt
    · have hge : (j :: js).length ≤ t := by simp; omega
      rw [List.getElem?_append_right hge]
      have hlen : (j :: js).length = js.length + 1 := rfl
      rw [hlen]
      have ht' : t - (js.length + 1) < (m + 1) * (js.length + 1) := by
        rw [Nat.add_mul (m + 1) 1, Nat.one_mul] at ht
        omega
      rw [getElem?_powerTail j js m _ ht']
      have h := cycleLetter_add j js (t - (js.length + 1))
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [h]

/-! ## A word closes when its powers have values -/

/-- **A solution of the cyclic system of `ρ^K` that the rotation keeps closes `ρ`**: it gives
values along `ρ = j :: js` that end where they begin, within the heights of the solution. -/
theorem closing_of_invariant {E : ι → Term Symbol × Term Symbol} {j : ι} {js : List ι}
    {K d : Nat} (hK : 0 < K) {σ : Nat → Term Symbol}
    (hs : Solves (cycleEquations E (cycleLetter j js) (K * (js.length + 1))) σ)
    (hinv : ∀ x, σ (rotateSlots (js.length + 1) (K * (js.length + 1)) (slot 0 x)) = σ (slot 0 x))
    (hg : ∀ v y, Term.Absent y (σ v))
    (hh : ∀ t < K * (js.length + 1),
      height (((E (cycleLetter j js t)).1.rename (slot t)).subst σ) ≤ d) :
    ∃ g, valuePairs E (GroundWithin d) (j :: js) g g := by
  have hL : 0 < K * (js.length + 1) := Nat.mul_pos hK (Nat.succ_pos _)
  have hnL : js.length + 1 ≤ K * (js.length + 1) := Nat.le_mul_of_pos_left _ hK
  let l : Nat → Term Symbol := fun t =>
    ((E (cycleLetter j js t)).1.rename (slot (t % (K * (js.length + 1))))).subst σ
  have hl : ∀ t, GroundWithin d (l t) := by
    intro t
    refine ⟨fun y => absent_subst_of_ground (fun v y => hg v y) y _, ?_⟩
    have h := hh _ (Nat.mod_lt t hL)
    rwa [cycleLetter_mod] at h
  have hstep : ∀ t < js.length + 1, ValueStep E (GroundWithin d) (cycleLetter j js t) (l t)
      (l (t + 1)) := by
    intro t ht
    have htL : t % (K * (js.length + 1)) = t := Nat.mod_eq_of_lt (by omega)
    refine ⟨hl t, hl (t + 1), fun x => σ (slot t x), ?_, ?_⟩
    · show _ = ((E (cycleLetter j js t)).1.rename (slot (t % (K * (js.length + 1))))).subst σ
      rw [htL, Term.subst_rename]
    · have he := hs _ (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩)
      change ((E (cycleLetter j js t)).2.rename (slot t)).subst σ =
        ((E (cycleLetter j js (t + 1))).1.rename (slot ((t + 1) % (K * (js.length + 1))))).subst σ
        at he
      rw [Term.subst_rename] at he
      exact he
  have hclose : l (js.length + 1) = l 0 := by
    show ((E (cycleLetter j js (js.length + 1))).1.rename
        (slot ((js.length + 1) % (K * (js.length + 1))))).subst σ =
      ((E (cycleLetter j js 0)).1.rename (slot (0 % (K * (js.length + 1))))).subst σ
    have h0 : cycleLetter j js (js.length + 1) = cycleLetter j js 0 := by
      simpa using cycleLetter_add j js 0
    rw [h0, Nat.zero_mod, Term.subst_rename, Term.subst_rename]
    congr 1
    funext x
    rw [← hinv x, rotateSlots_slot, Nat.zero_add]
  have hv : valuePairs E (GroundWithin d) (j :: js) (l 0) (l (js.length + 1)) :=
    valuePairs_of_values E (GroundWithin d) j js l (fun t => l (t + 1))
    (fun k i hi => by
      have hk : k < js.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simpa using this
      rw [getElem?_cycleLetter j js hk] at hi
      cases hi
      exact hstep k hk)
    (fun _ _ => rfl)
  rw [hclose] at hv
  exact ⟨l 0, hv⟩

/-- **Values around `K` copies of a word close the word**: steps of the flows at the `K n` places
of `ρ^K`, `ρ = j :: js` of length `n`, each ending where the next begins and the last where the
first begins, with left values within height `d`, give values along `ρ` within height `d` that end
where they begin. -/
theorem closing_of_cycle {E : ι → Term Symbol × Term Symbol} {j : ι} {js : List ι} {K d : Nat}
    (hK : 0 < K) (τs : Nat → Nat → Term Symbol) (l r : Nat → Term Symbol)
    (hst : ∀ t < K * (js.length + 1),
      (E (cycleLetter j js t)).1.subst (τs t) = l t ∧ (E (cycleLetter j js t)).2.subst (τs t) = r t)
    (hh : ∀ t < K * (js.length + 1), height (l t) ≤ d)
    (hlk : ∀ t, t + 1 < K * (js.length + 1) → r t = l (t + 1))
    (hcl : r (K * (js.length + 1) - 1) = l 0) (c₀ : Symbol) :
    ∃ g, valuePairs E (GroundWithin d) (j :: js) g g := by
  have hL : 0 < K * (js.length + 1) := Nat.mul_pos hK (Nat.succ_pos _)
  have hcL : cycleLetter j js (K * (js.length + 1)) = cycleLetter j js 0 := by
    have h := cycleLetter_add_mul j js 0 K
    rwa [Nat.zero_add] at h
  obtain ⟨σ, hσs, hσinv, hσg, hσh⟩ :=
    exists_invariant_solution (rotateSlots (js.length + 1) (K * (js.length + 1)))
      (fun ρ hρ => solves_rotate hL (cycleLetter_mod j js K) (cycleLetter_add j js) hρ)
      hK (W := fun v => ∃ t < K * (js.length + 1), ∃ x, v = slot t x)
      (fun v ⟨t, ht, x, hv⟩ => by
        rw [hv, rotateSlots_iterate _ _ x _ t ht, Nat.add_mod_right, Nat.mod_eq_of_lt ht])
      (solves_of_steps hcL τs l r hst hlk hcl) c₀
  refine closing_of_invariant hK hσs (fun x => hσinv _ ⟨0, hL, x, rfl⟩) hσg (fun t ht => ?_)
  refine (hσh _).trans ?_
  rw [Term.subst_rename]
  simp only [placeSubst_slot]
  rw [(hst t ht).1]
  exact hh t ht

/-- **A word closes within height `d` when one of its powers does**: values within height `d`
along `ρ^(K + 1)` that end where they begin give such values along `ρ`. This is the converse of
`realizes_powerTail` (`Width/RoutePowers.lean`) for values within a height. -/
theorem closing_of_power (E : ι → Term Symbol × Term Symbol) (d : Nat) (c₀ : Symbol) (j : ι)
    (js : List ι) (K : Nat)
    (h : ∃ g, valuePairs E (GroundWithin d) (j :: powerTail j js K) g g) :
    ∃ g, valuePairs E (GroundWithin d) (j :: js) g g := by
  obtain ⟨g, hv⟩ := h
  obtain ⟨l, r, hl0, hrl, hst, hlk⟩ := values_of_valuePairs E _ j _ _ _ hv
  have hlen := length_powerTail j js K
  simp only [List.length_cons] at hlen
  have hτ : ∀ s, ∃ τ : Nat → Term Symbol, s < (K + 1) * (js.length + 1) →
      GroundWithin d (l s) ∧ (E (cycleLetter j js s)).1.subst τ = l s ∧
        (E (cycleLetter j js s)).2.subst τ = r s := by
    intro s
    by_cases hs : s < (K + 1) * (js.length + 1)
    · obtain ⟨h1, -, τ, h3, h4⟩ := hst s _ (getElem?_powerTail j js K s hs)
      exact ⟨τ, fun _ => ⟨h1, h3, h4⟩⟩
    · exact ⟨fun _ => .var 0, fun h => absurd h hs⟩
  choose τs hτs using hτ
  have hend : (K + 1) * (js.length + 1) - 1 = (powerTail j js K).length := by omega
  exact closing_of_cycle (K := K + 1) (Nat.succ_pos K) τs l r (fun t ht => (hτs t ht).2)
    (fun t ht => (hτs t ht).1.2) (fun t ht => hlk t (by omega))
    (by rw [hend, hrl, hl0]) c₀

/-- **A word whose powers all have values within height `d` closes within height `d`.** The
values along `ρ^(N + 1)`, with every symbol outside the flows of `ρ` and `c₀` replaced by `c₀`,
are among the `N` ground values within height `d` over those symbols; two of them at the ends of
copies of `ρ` agree, and the values between them close a power of `ρ` (`closing_of_cycle`). -/
theorem closing_of_powers (E : ι → Term Symbol × Term Symbol) (d : Nat) (c₀ : Symbol) (j : ι)
    (js : List ι)
    (hpow : ∀ m, ∃ g g', valuePairs E (GroundWithin d) (j :: powerTail j js m) g g') :
    ∃ g, valuePairs E (GroundWithin d) (j :: js) g g := by
  classical
  let G := groundValues (flowSymbols c₀ E (j :: js)) d
  obtain ⟨g, g', hv⟩ := hpow G.card
  have hvG := valuePairs_project (V' := (· ∈ G))
    (fun t ht => project_mem_groundValues List.mem_cons_self ht)
    (fun i hi => over_flowSymbols (mem_of_mem_powerTail hi)) hv
  obtain ⟨l, r, -, -, hst, hlk⟩ := values_of_valuePairs E _ j _ _ _ hvG
  have hlen := length_powerTail j js G.card
  simp only [List.length_cons] at hlen
  have hτ : ∀ s, ∃ τ : Nat → Term Symbol, s < (G.card + 1) * (js.length + 1) →
      l s ∈ G ∧ (E (cycleLetter j js s)).1.subst τ = l s ∧
        (E (cycleLetter j js s)).2.subst τ = r s := by
    intro s
    by_cases hs : s < (G.card + 1) * (js.length + 1)
    · obtain ⟨h1, -, τ, h3, h4⟩ := hst s _ (getElem?_powerTail j js G.card s hs)
      exact ⟨τ, fun _ => ⟨h1, h3, h4⟩⟩
    · exact ⟨fun _ => .var 0, fun h => absurd h hs⟩
  choose τs hτs using hτ
  have key : ∀ a b, a < b → b ≤ G.card →
      l (a * (js.length + 1)) = l (b * (js.length + 1)) →
      ∃ g, valuePairs E (GroundWithin d) (j :: js) g g := by
    intro a b hab hb heq
    have hbn : b * (js.length + 1) ≤ G.card * (js.length + 1) := Nat.mul_le_mul_right _ hb
    have hGn : G.card * (js.length + 1) + (js.length + 1) = (G.card + 1) * (js.length + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hKn : (b - a) * (js.length + 1) + a * (js.length + 1) = b * (js.length + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hab.le]
    have hL : 0 < (b - a) * (js.length + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
    have hplace : ∀ t < (b - a) * (js.length + 1),
        a * (js.length + 1) + t < (G.card + 1) * (js.length + 1) := by
      intro t ht
      omega
    have hletter : ∀ t, cycleLetter j js (a * (js.length + 1) + t) = cycleLetter j js t := by
      intro t
      rw [Nat.add_comm]
      exact cycleLetter_add_mul j js t a
    refine closing_of_cycle (K := b - a) (by omega) (fun t => τs (a * (js.length + 1) + t))
      (fun t => l (a * (js.length + 1) + t)) (fun t => r (a * (js.length + 1) + t))
      (fun t ht => by
        obtain ⟨-, h3, h4⟩ := hτs _ (hplace t ht)
        rw [hletter] at h3 h4
        exact ⟨h3, h4⟩)
      (fun t ht => (groundWithin_of_mem (hτs _ (hplace t ht)).1).2)
      (fun t ht => by
        show r (a * (js.length + 1) + t) = l (a * (js.length + 1) + (t + 1))
        rw [hlk _ (by have := hplace (t + 1) ht; omega)]
        rfl)
      (by
        show r (a * (js.length + 1) + ((b - a) * (js.length + 1) - 1)) =
          l (a * (js.length + 1))
        have hs : a * (js.length + 1) + ((b - a) * (js.length + 1) - 1) + 1 =
            b * (js.length + 1) := by
          omega
        rw [hlk _ (by omega), hs, heq]) c₀
  have hmaps : Set.MapsTo (fun q => l (q * (js.length + 1)))
      (Finset.range (G.card + 1) : Set Nat) (G : Set (Term Symbol)) := by
    intro q hq
    have hq : q < G.card + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hq)
    exact Finset.mem_coe.mpr (hτs (q * (js.length + 1))
      (Nat.mul_lt_mul_of_pos_right hq (Nat.succ_pos _))).1
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
  have ha' : a ≤ G.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hb' : b ≤ G.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact key a b h hb' heq
  · exact key b a h ha' heq.symm

/-! ## `H_d` on the routes alone -/

/-- **Closed routes close when routes have values** (Proposition 7.5(1), RES-075, of Paper IV at
main 1bc4e5e9, read on routes): if every route of indices with `Pos` has ground values within
height `d` along it, every closed route of such indices has such values that end where they begin.
The powers of a closed route are routes (`isClosedRoute_powerTail`), and `closing_of_powers`
applies. -/
theorem closing_of_routes (E : ι → Term Symbol × Term Symbol) (d : Nat) (c₀ : Symbol)
    (Pos : ι → Prop)
    (hroutes : ∀ j js, Pos j → (∀ j' ∈ js, Pos j') → IsRoute E j js →
      ∃ g g', valuePairs E (GroundWithin d) (j :: js) g g')
    {j : ι} {js : List ι} (hj : Pos j) (hjs : ∀ j' ∈ js, Pos j') (hcl : IsClosedRoute E j js) :
    ∃ g, valuePairs E (GroundWithin d) (j :: js) g g :=
  closing_of_powers E d c₀ j js fun m =>
    hroutes j (powerTail j js m) hj
      (fun i hi => by
        rcases List.mem_cons.mp (mem_of_mem_powerTail (List.mem_cons_of_mem j hi)) with h | h
        · exact h ▸ hj
        · exact hjs i h)
      (isClosedRoute_powerTail hcl m).1

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {b : Symbol}
  {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}

/-- **`H_d` on the routes alone** (Proposition 7.5(1), RES-075, of Paper IV at main 1bc4e5e9,
read on the one-symbol programmes being placed in Section 7.9): a one-symbol programme satisfies
`H_d` on `R` exactly when every route of indices with a position on `R` has ground values within
height `d` along it. The closed routes of `OneSymbol.satisfiesHeight_iff_valuePairs` close by
`closing_of_routes`. -/
theorem OneSymbol.satisfiesHeight_iff_routeValues (hP : OneSymbol P R b E negAt posAt) {d : Nat} :
    SatisfiesHeight P R d ↔
      ∀ j js, HasPosition P R j → (∀ j' ∈ js, HasPosition P R j') → IsRoute E j js →
        ∃ g g', valuePairs E (GroundWithin d) (j :: js) g g' := by
  rw [hP.satisfiesHeight_iff_valuePairs]
  exact ⟨fun h => h.1, fun h => ⟨h, fun j js hj hjs hcl =>
    closing_of_routes E d b (HasPosition P R) h hj hjs hcl⟩⟩

end Matchings
end Contraction
