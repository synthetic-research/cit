import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import TranscendentalSyntaxMathlib.Width.OneSymbolData
import TranscendentalSyntaxMathlib.Width.RouteHeights
import TranscendentalSyntaxMathlib.Width.TreeCoverings
import TranscendentalSyntaxMathlib.Width.TreeParts

/-!
# Cycle rank one

Proposition 7.17 "Cycle rank one" (RES-120) of Paper IV (Resources), Section 7.8 ("Reductions"),
parts (1) and (2), by the proof of Appendix A.6 ("Cycle rank one"), for a finite programme `P`
and any set `R` of symbols:

* (1) `satisfiesHeight_of_cycleRankOne`: if `P` satisfies (H) on `R`, and every connected matching
  of cycle rank `1` has a ground unifier within height `D`, then `P` satisfies `H_d` on `R` for
  `d := cycleRankBound P R D`, which is the paper's `d = e'_{|pos|+1}`.
* (2) `uniformHeight_iff_cycleRankOne`: `P` satisfies `UH` on `R` exactly when it satisfies (H) on
  `R` and the least heights of its connected matchings of cycle rank `1` are bounded.

Part (3), on indices with at most two positions on `R` and the matchings of closed walks, stays
by hand.

The measures are the paper's: `sizeOnR P R` is `|P|`, the sum of the sizes (numbers of nodes) of
the arguments on `R`; `maxPositionsOnR P R` is `δ`, the largest number of positions on `R` of an
index; `positionCount P R` is `|pos|`, the number of positions on `R`. From `e = e_{k-1}`,
`instanceBound` is `e'_k = e + 2|P| + δ 2^(e+1)`, and `keyBound` gives `e_k`, with `e_0 = 0` and
`e_k = e'_k + D + 2^(D+1) + 2^(e'_k + 1)`.

The proof follows the paper on the address trees of `Width/AddressTrees.lean`, which the tree
coverings of Proposition 7.5(1) give (`exists_treeCovering_of_not_satisfiesHeight`): step (a),
one instance from its children (`AddressTree.exists_solvedOn_of_children`); step (b), an instance
from a descendant with its key, through the closing of the context between them
(`AddressTree.exists_solvedOn_of_context`), and the induction on the number of keys
(`AddressTree.exists_solvedOn_of_keys`); step (c), the root
(`AddressTree.exists_familyWithin_of_cycleRankOne`). Where the paper takes tidy principal unifiers
of the parts, the families of the parts are glued into one family, a principal unifier of the
glued system is taken, and the links are cut with the facts of `Unification/CutHeights.lean`.
The cut systems are counted in pairs, at most the paper's sizes, and steps (a) and (b) end at
the paper's e'_k and e_k, so `d` is the paper's.

Uses, from the core: `Interaction`, `Literal`, `nodes`, `slot`, `slot_inj`, `Term.rename`,
`Term.Absent`, `Term.absent_subst_var`, `FiniteUnification.Solves`, `Solves.of_subset`,
`solves_append_iff`, `Principal.var_of_unused`, `transform`, `Unused`,
`ResourceClosure.principal_exists`; `ProtectedFork.height`.
From this package: `Unification/UnifierHeight.lean` (`pairNodes`, `systemPairs`,
`nodes_eq_pairs`, `height_le_pairs`, `length_pairNodes_subst_var`), `Unification/CutHeights.lean`
(`Principal.height_subst_le`, `Principal.exists_cut`,
`length_pairNodes_subst_of_vars`, `length_systemPairs`),
`Width/TreeParts.lean` (`SolvedOn`, `equationsAt`, `linkEquation_eq_some`, `inside`, `children`,
`solvedOn_below_of_children`, `solvedOn_familyOf`, `mem_inside_subtree_iff`,
`mem_inside_context_iff`, `mem_equationsAt_congr`, `solvable_equationsAt`, `isMatching_closing`,
`connected_closing`, `cycleRank_closing`, `hasGroundUnifier_of_closeWith`,
`FamilyWithin.solvedOn_context`, `SolvedOn.exists_familyWithin`), `Width/AddressTrees.lean`
(`AddressTree`, `WellFormed`, `Partners`, `FamilyWithin`, `index_inj`,
`WellFormed.hasGroundUnifier_iff`), `Width/TreeCoverings.lean`
(`exists_treeCovering_of_not_satisfiesHeight`), `Width/OneSymbolData.lean` (`argAt`),
`Width/RouteHeights.lean` (`length_pairNodes_lt_pow`), `Width/RouteFlows.lean` (`literalAt`,
`PositionOn`, `lt_length_of_literalAt`), `Width/Cells.lean` (`HasGroundUnifier`) and
`Width/Matchings.lean` (`IsMatching`, `Connected`, `cycleRank`, `SatisfiesH`, `SatisfiesHeight`,
`UniformHeight`, `SatisfiesHeight.satisfiesH`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork ResourceOverlay FiniteUnification
open scoped BigOperators

universe u v w

variable {ι : Type u} {Symbol : Type v}

/-! ## The measures of the paper -/

section Measures

variable (P : ι → Clause Symbol) (R : Symbol → Prop)

open scoped Classical in
/-- **The positions on `R`** of the index `j`: those that hold a literal whose symbol is in `R`. -/
noncomputable def positionsOnR (j : ι) : Finset Nat :=
  (Finset.range (P j).length).filter (PositionOn P R j)

variable [Fintype ι]

/-- **`|P|`**: the sum of the sizes of the arguments on `R` (Paper IV, Section 7, opening). -/
noncomputable def sizeOnR : Nat :=
  ∑ j, ∑ p ∈ positionsOnR P R j, nodes (argAt P j p)

/-- **`δ`**: the largest number of positions on `R` of an index. -/
noncomputable def maxPositionsOnR : Nat :=
  Finset.univ.sup fun j => (positionsOnR P R j).card

/-- **`|pos|`**: the number of positions on `R` (Paper IV, Section 7, opening). -/
noncomputable def positionCount : Nat :=
  ∑ j, (positionsOnR P R j).card

open scoped Classical in
/-- The keys that an instance can have: the positions on `R`, with their indices. -/
noncomputable def keysOnR : Finset (ι × Nat) :=
  Finset.univ.biUnion fun j => (positionsOnR P R j).image fun p => (j, p)

end Measures

/-- **`e'_k`** from `e = e_{k-1}`: `e + 2|P| + δ 2^(e+1)`, for `s = |P|` and `δ`. -/
def instanceBound (s δ e : Nat) : Nat := e + 2 * s + δ * 2 ^ (e + 1)

/-- **`e_k`**: `e_0 = 0` and `e_k = e'_k + D + 2^(D+1) + 2^(e'_k + 1)`. -/
def keyBound (s δ D : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => instanceBound s δ (keyBound s δ D k) + D + 2 ^ (D + 1) +
      2 ^ (instanceBound s δ (keyBound s δ D k) + 1)

/-- **The height of Proposition 7.17(1)**: `d = e'_{|pos|+1}`, computed from `P`, `R` and `D`. -/
noncomputable def cycleRankBound [Fintype ι] (P : ι → Clause Symbol) (R : Symbol → Prop)
    (D : Nat) : Nat :=
  instanceBound (sizeOnR P R) (maxPositionsOnR P R)
    (keyBound (sizeOnR P R) (maxPositionsOnR P R) D (positionCount P R))

section MeasureFacts

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- The positions on `R` of `j` are the positions that `PositionOn` names. -/
theorem mem_positionsOnR {j : ι} {p : Nat} : p ∈ positionsOnR P R j ↔ PositionOn P R j p := by
  classical
  unfold positionsOnR
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨a, ha, hR⟩ := h
    exact ⟨lt_length_of_literalAt ha, a, ha, hR⟩

/-- At a position that holds a literal, `argAt` is the argument of the literal. -/
theorem argAt_of_literalAt {j : ι} {p : Nat} {a : Literal Symbol}
    (h : literalAt P j p = some a) : argAt P j p = a.arg := by
  simp only [argAt, h, Option.map_some, Option.getD_some]

variable [Fintype ι]

/-- The arguments on `R` of one index have sizes that add up to at most `|P|`. -/
theorem sum_nodes_le_sizeOnR (j : ι) :
    ∑ p ∈ positionsOnR P R j, nodes (argAt P j p) ≤ sizeOnR P R :=
  Finset.single_le_sum (f := fun j => ∑ p ∈ positionsOnR P R j, nodes (argAt P j p))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- An index has at most `δ` positions on `R`. -/
theorem card_positionsOnR_le (j : ι) : (positionsOnR P R j).card ≤ maxPositionsOnR P R :=
  Finset.le_sup (f := fun j => (positionsOnR P R j).card) (Finset.mem_univ j)

/-- Every position on `R`, with its index, is a key. -/
theorem mem_keysOnR {j : ι} {p : Nat} (h : PositionOn P R j p) : (j, p) ∈ keysOnR P R := by
  classical
  unfold keysOnR
  rw [Finset.mem_biUnion]
  exact ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨p, mem_positionsOnR.mpr h, rfl⟩⟩

/-- There are at most `|pos|` keys. -/
theorem card_keysOnR_le : (keysOnR P R).card ≤ positionCount P R := by
  classical
  unfold keysOnR positionCount
  exact le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j _ => Finset.card_image_le)

end MeasureFacts

/-! ## Sums over lists -/

/-- A sum over the values that a partial function takes on a list is at most a sum over the list,
when each value is at most the term of its element. -/
theorem sum_filterMap_le {β : Type*} {γ : Type*} {f : β → Option γ} {w : γ → Nat} {v : β → Nat} :
    ∀ {l : List β}, (∀ a ∈ l, ∀ b, f a = some b → w b ≤ v a) →
      ((l.filterMap f).map w).sum ≤ (l.map v).sum
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_filterMap_le (l := l) fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    cases hfa : f a with
    | none =>
      rw [List.filterMap_cons_none hfa]
      simp only [List.map_cons, List.sum_cons]
      omega
    | some b =>
      rw [List.filterMap_cons_some hfa]
      have hb := h a List.mem_cons_self b hfa
      simp only [List.map_cons, List.sum_cons]
      omega

/-- A sum over a list without repetitions, of terms read at distinct places of a finite set, is at
most the sum over the set, with the constant `K` added once for each place. -/
theorem sum_map_le_of_injOn {β : Type*} {l : List β} (hl : l.Nodup)
    (f : β → Nat) (u : Nat → Nat) (K : Nat) {s : Finset Nat} (hf : ∀ a ∈ l, f a ∈ s)
    (hinj : ∀ a ∈ l, ∀ a' ∈ l, f a = f a' → a = a') :
    (l.map fun a => u (f a) + K).sum ≤ ∑ p ∈ s, u p + s.card * K := by
  classical
  have hinj' : Set.InjOn f ↑l.toFinset := by
    intro a ha a' ha' hd
    exact hinj a (List.mem_toFinset.mp ha) a' (List.mem_toFinset.mp ha') hd
  calc (l.map fun a => u (f a) + K).sum = ∑ a ∈ l.toFinset, (u (f a) + K) :=
        (List.sum_toFinset _ hl).symm
    _ = ∑ p ∈ l.toFinset.image f, (u p + K) :=
        (Finset.sum_image (f := fun p => u p + K) hinj').symm
    _ ≤ ∑ p ∈ s, (u p + K) :=
        Finset.sum_le_sum_of_subset
          (Finset.image_subset_iff.mpr fun a ha => hf a (List.mem_toFinset.mp ha))
    _ = ∑ p ∈ s, u p + s.card * K := by
        rw [Finset.sum_add_distrib, Finset.sum_const_nat fun _ _ => rfl]

namespace AddressTree

variable {α : Type w} [DecidableEq α] {P : ι → Clause Symbol} {R : Symbol → Prop}
  {T : AddressTree ι α}

/-! ## Positions of links -/

omit [DecidableEq α] in
/-- The argument of an address at the position of its link to its parent is on `R`. -/
theorem Partners.symbol_up (hp : T.Partners P R) {x : α} {t : List α}
    (h : x :: t ∈ T.addresses) {b : Literal Symbol}
    (hb : literalAt P (T.label (x :: t)) (T.up (x :: t)) = some b) : R b.symbol := by
  obtain ⟨a, b', -, hb', hR, hab⟩ := hp h
  rw [hb] at hb'
  cases hb'
  exact hab.2.1 ▸ hR

omit [DecidableEq α] in
/-- The argument of the parent at the position of a link to a child is on `R`. -/
theorem Partners.symbol_down (hp : T.Partners P R) {x : α} {t : List α}
    (h : x :: t ∈ T.addresses) {a : Literal Symbol}
    (ha : literalAt P (T.label t) (T.down (x :: t)) = some a) : R a.symbol := by
  obtain ⟨a', b, ha', -, hR, -⟩ := hp h
  rw [ha] at ha'
  cases ha'
  exact hR

omit [DecidableEq α] in
/-- The position of the link of an address to its parent is a position on `R` of its index. -/
theorem Partners.positionOn_up (hp : T.Partners P R) {x : α} {t : List α}
    (h : x :: t ∈ T.addresses) : PositionOn P R (T.label (x :: t)) (T.up (x :: t)) := by
  obtain ⟨a, b, -, hb, hR, hab⟩ := hp h
  exact ⟨b, hb, hab.2.1 ▸ hR⟩

omit [DecidableEq α] in
/-- The position of the link of a child to its parent is a position on `R` of the parent's index. -/
theorem Partners.positionOn_down (hp : T.Partners P R) {x : α} {t : List α}
    (h : x :: t ∈ T.addresses) : PositionOn P R (T.label t) (T.down (x :: t)) := by
  obtain ⟨a, b, ha, -, hR, -⟩ := hp h
  exact ⟨a, ha, hR⟩

/-- The children of `g` are the addresses `x :: g` of the tree. -/
theorem mem_children_iff {g c : List α} :
    c ∈ T.children g ↔ ∃ x, c = x :: g ∧ x :: g ∈ T.addresses := by
  rw [mem_children]
  constructor
  · rintro ⟨hc, hc0, hct⟩
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hc0
    simp only [List.tail_cons] at hct
    rw [hct] at hc
    exact ⟨x, by rw [hct], hc⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨hx, List.cons_ne_nil _ _, rfl⟩

/-! ## Variables of one instance -/

/-- **The variables of the instance at `g` are unused** by the links of addresses other than `g`
whose parents are not `g` either. -/
theorem unused_equationsAt (hT : T.WellFormed) {g : List α} (hg : g ∈ T.addresses)
    {as : List (List α)}
    (has : ∀ x t, x :: t ∈ as → x :: t ∈ T.addresses ∧ t ≠ g ∧ x :: t ≠ g) (y : Nat) :
    Unused (slot (T.index g) y) (T.equationsAt P as) := by
  intro q hq
  obtain ⟨a, ha, hq⟩ := List.mem_filterMap.mp hq
  cases a with
  | nil => simp [linkEquation] at hq
  | cons x t =>
    obtain ⟨b, b', -, -, rfl⟩ := linkEquation_eq_some.mp hq
    obtain ⟨hw, ht, hxt⟩ := has x t ha
    have hne : ∀ {c : List α}, c ∈ T.addresses → c ≠ g →
        ∀ z, slot (T.index c) z ≠ slot (T.index g) y :=
      fun hc hcg z hz => hcg (index_inj hc hg (slot_inj.mp hz).1)
    exact ⟨Term.absent_subst_var fun z _ => hne (hT.tail hw) ht z,
      Term.absent_subst_var fun z _ => hne hw hxt z⟩

omit [DecidableEq α] in
/-- Under a substitution that sends the variables `slot i y` to variables, a term renamed by
`slot i` keeps its number of pairs. -/
theorem length_pairNodes_rename_subst {κ : Nat → Term Symbol} {i : Nat}
    (hκ : ∀ y, ∃ w, κ (slot i y) = .var w) (s : Term Symbol) :
    (Unifiers.pairNodes ((s.rename (slot i)).subst κ)).length =
      (Unifiers.pairNodes s).length := by
  have hv : ∀ v, ¬ Term.Absent v (s.rename (slot i)) → ∃ w, κ v = .var w := by
    intro v hv
    have hz : ∃ z, slot i z = v := by
      by_contra hz
      exact hv (Term.absent_subst_var fun z _ e => hz ⟨z, e⟩)
    obtain ⟨z, rfl⟩ := hz
    exact hκ z
  rw [Unifiers.length_pairNodes_subst_of_vars hv]
  exact Unifiers.length_pairNodes_subst_var (slot i) s

omit [DecidableEq α] in
/-- A choice of families, one for each element of a list that has one. -/
theorem exists_families {Q : List α → (List α → Nat → Term Symbol) → Prop}
    {l : List (List α)} (h : ∀ c ∈ l, ∃ F, Q c F) :
    ∃ G : List α → List α → Nat → Term Symbol, ∀ c ∈ l, Q c (G c) := by
  classical
  have h' : ∀ c, ∃ F : List α → Nat → Term Symbol, c ∈ l → Q c F := by
    intro c
    by_cases hc : c ∈ l
    · obtain ⟨F, hF⟩ := h c hc
      exact ⟨F, fun _ => hF⟩
    · exact ⟨fun _ y => .var y, fun h => absurd h hc⟩
  exact Classical.axiomOfChoice h'

/-! ## (a) One instance -/

variable [Fintype ι]

/-- **Step (a), one instance**: if the subtree of each child of `g` has a family within height
`e`, then the subtree at `g` has one within `e + 2|P| + δ 2^(e+1)`. The families of the children
are glued, a principal unifier `κ` of the links below the children is taken, and the links from
`g` to its children are cut: `κ` sends the variables of `g` to variables, so their equations have
at most `|P| + δ 2^e` pairs under `κ`. -/
theorem exists_solvedOn_of_children (hT : T.WellFormed) (hp : T.Partners P R)
    (hH : SatisfiesH P R) {g : List α} (hg : g ∈ T.addresses) {e : Nat}
    (G : List α → List α → Nat → Term Symbol)
    (hG : ∀ c ∈ T.children g, T.SolvedOn P R (fun a => c <:+ a) e (G c)) :
    ∃ F, T.SolvedOn P R (fun a => g <:+ a)
      (instanceBound (sizeOnR P R) (maxPositionsOnR P R) e) F := by
  have hB := solvedOn_below_of_children hT G hG
  have hθ' := hB.solves hT
  obtain ⟨κ, hκ⟩ := ResourceClosure.principal_exists ⟨_, hθ'⟩
  have hsolv : ∃ ρ, Solves (T.equationsAt P (T.inside fun a => g <:+ a ∧ a ≠ g) ++
      T.equationsAt P (T.children g)) ρ := by
    rw [← equationsAt_append]
    refine solvable_equationsAt hT hp hH fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact (mem_inside.mp ha).1
    · exact (mem_children.mp ha).1
  obtain ⟨θ, hθ, hθh⟩ := Unifiers.Principal.exists_cut hκ hsolv
  have hvar : ∀ y, ∃ w, κ (slot (T.index g) y) = .var w := by
    obtain ⟨θ₀, hθ₀⟩ := hκ.var_of_unused
    intro y
    have hu := unused_equationsAt (P := P) hT hg (as := T.inside fun a => g <:+ a ∧ a ≠ g)
      (fun x t h => by
        obtain ⟨hw, ⟨-, hne⟩, -, htg⟩ := mem_inside.mp h
        exact ⟨hw, htg, hne⟩) y
    obtain ⟨w, hw, -⟩ := hθ₀ _ hu
    exact ⟨w, hw⟩
  have hpairs : (Unifiers.systemPairs (transform κ (T.equationsAt P (T.children g)))).length ≤
      sizeOnR P R + maxPositionsOnR P R * 2 ^ e := by
    have e1 : (Unifiers.systemPairs (transform κ (T.equationsAt P (T.children g)))).length =
        ((T.equationsAt P (T.children g)).map fun q =>
          (Unifiers.pairNodes (q.1.subst κ)).length +
            (Unifiers.pairNodes (q.2.subst κ)).length).sum := by
      rw [Unifiers.length_systemPairs, transform, List.map_map]
      rfl
    rw [e1]
    refine le_trans (sum_filterMap_le (v := fun c =>
      (Unifiers.pairNodes (argAt P (T.label g) (T.down c))).length + 2 ^ e) ?_) ?_
    · intro c hc q hq
      obtain ⟨x, rfl, hcT⟩ := mem_children_iff.mp hc
      obtain ⟨b, b', hb, hb', rfl⟩ := linkEquation_eq_some.mp hq
      have h1 := length_pairNodes_rename_subst hvar b.arg
      have h2 : height ((b'.arg.rename (slot (T.index (x :: g)))).subst κ) ≤ e :=
        le_trans (Unifiers.Principal.height_subst_le hκ hθ' _)
          (hB.height_le hcT ⟨List.suffix_cons x g, List.cons_ne_self x g⟩ hb'
            (hp.symbol_up hcT hb'))
      have h3 := length_pairNodes_lt_pow
        ((b'.arg.rename (slot (T.index (x :: g)))).subst κ)
      have h4 : 2 ^ height ((b'.arg.rename (slot (T.index (x :: g)))).subst κ) ≤ 2 ^ e :=
        Nat.pow_le_pow_right (by omega) h2
      dsimp only
      rw [argAt_of_literalAt hb]
      omega
    · have hnd : (T.children g).Nodup := hT.nodup.filter _
      have hmem : ∀ c ∈ T.children g, T.down c ∈ positionsOnR P R (T.label g) := by
        intro c hc
        obtain ⟨x, rfl, hcT⟩ := mem_children_iff.mp hc
        exact mem_positionsOnR.mpr (hp.positionOn_down hcT)
      have hinj : ∀ c ∈ T.children g, ∀ c' ∈ T.children g, T.down c = T.down c' → c = c' := by
        intro c hc c' hc' hd
        obtain ⟨x, rfl, hcT⟩ := mem_children_iff.mp hc
        obtain ⟨x', rfl, hcT'⟩ := mem_children_iff.mp hc'
        rw [hT.siblings hcT hcT' hd]
      have hs : ((T.children g).map fun c =>
          (Unifiers.pairNodes (argAt P (T.label g) (T.down c))).length + 2 ^ e).sum ≤
          ∑ p ∈ positionsOnR P R (T.label g),
            (Unifiers.pairNodes (argAt P (T.label g) p)).length +
          (positionsOnR P R (T.label g)).card * 2 ^ e :=
        sum_map_le_of_injOn hnd T.down
          (fun p => (Unifiers.pairNodes (argAt P (T.label g) p)).length) (2 ^ e) hmem hinj
      have hsum : ∑ p ∈ positionsOnR P R (T.label g),
          (Unifiers.pairNodes (argAt P (T.label g) p)).length ≤ sizeOnR P R :=
        le_trans (Finset.sum_le_sum fun p _ => by
          have := Unifiers.nodes_eq_pairs (argAt P (T.label g) p)
          omega) (sum_nodes_le_sizeOnR _)
      have hmul : (positionsOnR P R (T.label g)).card * 2 ^ e ≤ maxPositionsOnR P R * 2 ^ e :=
        Nat.mul_le_mul_right _ (card_positionsOnR_le _)
      omega
  refine ⟨T.familyOf θ, solvedOn_familyOf ?_ ?_⟩
  · refine Solves.of_subset (fun q hq => ?_) hθ
    rw [← equationsAt_append]
    exact (mem_equationsAt_congr (fun x t => mem_inside_subtree_iff) q).mp hq
  · intro a ha hs p b hb hR
    have h1 := hθh (b.arg.rename (slot (T.index a)))
    have h2 : height ((b.arg.rename (slot (T.index a))).subst κ) ≤ max (sizeOnR P R) e := by
      by_cases hag : a = g
      · have hvar' : ∀ y, ∃ w, κ (slot (T.index a) y) = .var w := by
          rw [hag]
          exact hvar
        have k1 := Unifiers.height_le_pairs ((b.arg.rename (slot (T.index a))).subst κ)
        rw [length_pairNodes_rename_subst hvar'] at k1
        have k2 := Unifiers.nodes_eq_pairs b.arg
        have k3 : nodes (argAt P (T.label a) p) ≤ sizeOnR P R :=
          le_trans (Finset.single_le_sum (f := fun p => nodes (argAt P (T.label a) p))
            (fun _ _ => Nat.zero_le _) (mem_positionsOnR.mpr ⟨b, hb, hR⟩))
            (sum_nodes_le_sizeOnR _)
        rw [argAt_of_literalAt hb] at k3
        exact le_trans (by omega) (le_max_left _ _)
      · exact le_trans (le_trans (Unifiers.Principal.height_subst_le hκ hθ' _)
          (hB.height_le ha ⟨hs, hag⟩ hb hR)) (le_max_right _ _)
    have hX : maxPositionsOnR P R * 2 ^ (e + 1) = 2 * (maxPositionsOnR P R * 2 ^ e) := by
      rw [Nat.pow_succ']
      exact Nat.mul_left_comm _ _ _
    have hmax : max (sizeOnR P R) e ≤ sizeOnR P R + e :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    unfold instanceBound
    omega

/-! ## (b) Contexts and keys -/

omit [DecidableEq α] [Fintype ι] in
/-- **Step (b), a context**: let `g` be an address other than the root and `x' :: (c₀ ++ g)` a
descendant with the key of `g` (the same index and the same position of the link to the parent),
whose subtree has a family within height `e'`. If every connected matching of cycle rank `1` has
a ground unifier within height `D`, then the subtree at `g` has a family within
`e' + D + 2^(D+1) + 2^(e'+1)`. The closing of the context between them is such a matching; its
family and that of the descendant are glued, a principal unifier of their links is taken, and the
link of the descendant to its parent is cut. -/
theorem exists_solvedOn_of_context (hT : T.WellFormed) (hp : T.Partners P R)
    (hH : SatisfiesH P R) {D : Nat}
    (hD : ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ → Connected Γ →
      cycleRank Γ = 1 → HasGroundUnifier P R Γ D)
    {g c₀ : List α} {x' : α} (hg : g ∈ T.addresses) (hg₀ : g ≠ [])
    (hw : x' :: (c₀ ++ g) ∈ T.addresses)
    (hkey : T.label (x' :: (c₀ ++ g)) = T.label g ∧ T.up (x' :: (c₀ ++ g)) = T.up g)
    {e' : Nat} {F₂ : List α → Nat → Term Symbol}
    (h₂ : T.SolvedOn P R (fun a => x' :: (c₀ ++ g) <:+ a) e' F₂) :
    ∃ F, T.SolvedOn P R (fun a => g <:+ a) (e' + D + 2 ^ (D + 1) + 2 ^ (e' + 1)) F := by
  classical
  obtain ⟨F₁, hF₁⟩ := (hT.context g c₀ x').hasGroundUnifier_iff.mp
    (hasGroundUnifier_of_closeWith (hD _ (isMatching_closing hT hp hg hg₀ hw hkey)
      (connected_closing hT g c₀ x') (cycleRank_closing hT g c₀ x')))
  have hC := FamilyWithin.solvedOn_context hT hg hF₁
  obtain ⟨F, hF⟩ : ∃ F : List α → Nat → Term Symbol, ∀ a, F a =
      if x' :: (c₀ ++ g) <:+ a then F₂ a else F₁ (a.take (a.length - g.length)) :=
    ⟨_, fun _ => rfl⟩
  have hFC : T.SolvedOn P R (fun a => g <:+ a ∧ ¬ x' :: (c₀ ++ g) <:+ a) D F :=
    hC.congr fun a ha => by rw [hF, ite_eq_right ha.2]
  have hF2 : T.SolvedOn P R (fun a => x' :: (c₀ ++ g) <:+ a) e' F :=
    h₂.congr fun a ha => by rw [hF, ite_eq_left ha]
  have hθ' : Solves (T.equationsAt P
      (T.inside (fun a => g <:+ a ∧ ¬ x' :: (c₀ ++ g) <:+ a) ++
        T.inside (fun a => x' :: (c₀ ++ g) <:+ a))) (T.globalOf F) := by
    rw [equationsAt_append, solves_append_iff]
    exact ⟨hFC.solves hT, hF2.solves hT⟩
  obtain ⟨κ, hκ⟩ := ResourceClosure.principal_exists ⟨_, hθ'⟩
  have hsolv : ∃ ρ, Solves (T.equationsAt P
      (T.inside (fun a => g <:+ a ∧ ¬ x' :: (c₀ ++ g) <:+ a) ++
        T.inside (fun a => x' :: (c₀ ++ g) <:+ a)) ++
      T.equationsAt P [x' :: (c₀ ++ g)]) ρ := by
    rw [← equationsAt_append]
    refine solvable_equationsAt hT hp hH fun a ha => ?_
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | ha) | rfl
    · exact (mem_inside.mp ha).1
    · exact (mem_inside.mp ha).1
    · exact hw
  obtain ⟨θ, hθ, hθh⟩ := Unifiers.Principal.exists_cut hκ hsolv
  have hc₀ : c₀ ++ g ∈ T.addresses := hT.tail hw
  have hc₀C : g <:+ c₀ ++ g ∧ ¬ x' :: (c₀ ++ g) <:+ c₀ ++ g := by
    refine ⟨List.suffix_append c₀ g, fun h => ?_⟩
    have hl := h.length_le
    simp only [List.length_cons] at hl
    omega
  have hpairs :
      (Unifiers.systemPairs (transform κ (T.equationsAt P [x' :: (c₀ ++ g)]))).length ≤
        2 ^ D + 2 ^ e' := by
    have e1 :
        (Unifiers.systemPairs (transform κ (T.equationsAt P [x' :: (c₀ ++ g)]))).length =
          ((T.equationsAt P [x' :: (c₀ ++ g)]).map fun q =>
            (Unifiers.pairNodes (q.1.subst κ)).length +
              (Unifiers.pairNodes (q.2.subst κ)).length).sum := by
      rw [Unifiers.length_systemPairs, transform, List.map_map]
      rfl
    rw [e1]
    refine le_trans (sum_filterMap_le (v := fun _ => 2 ^ D + 2 ^ e') ?_) (by simp)
    intro c hc q hq
    rw [List.mem_singleton] at hc
    subst hc
    obtain ⟨b, b', hb, hb', rfl⟩ := linkEquation_eq_some.mp hq
    have h1 : height ((b.arg.rename (slot (T.index (c₀ ++ g)))).subst κ) ≤ D :=
      le_trans (Unifiers.Principal.height_subst_le hκ hθ' _)
        (hFC.height_le hc₀ hc₀C hb (hp.symbol_down hw hb))
    have h2 : height ((b'.arg.rename (slot (T.index (x' :: (c₀ ++ g))))).subst κ) ≤ e' :=
      le_trans (Unifiers.Principal.height_subst_le hκ hθ' _)
        (hF2.height_le hw List.suffix_rfl hb' (hp.symbol_up hw hb'))
    have h3 := length_pairNodes_lt_pow
      ((b.arg.rename (slot (T.index (c₀ ++ g)))).subst κ)
    have h4 := length_pairNodes_lt_pow
      ((b'.arg.rename (slot (T.index (x' :: (c₀ ++ g))))).subst κ)
    have h5 : 2 ^ height ((b.arg.rename (slot (T.index (c₀ ++ g)))).subst κ) ≤ 2 ^ D :=
      Nat.pow_le_pow_right (by omega) h1
    have h6 : 2 ^ height ((b'.arg.rename (slot (T.index (x' :: (c₀ ++ g))))).subst κ) ≤
        2 ^ e' :=
      Nat.pow_le_pow_right (by omega) h2
    dsimp only
    omega
  refine ⟨T.familyOf θ, solvedOn_familyOf ?_ ?_⟩
  · refine Solves.of_subset (fun q hq => ?_) hθ
    rw [← equationsAt_append]
    exact (mem_equationsAt_congr (fun x t => mem_inside_context_iff hw) q).mp hq
  · intro a ha hs p b hb hR
    have h1 := hθh (b.arg.rename (slot (T.index a)))
    have h2 : height ((b.arg.rename (slot (T.index a))).subst κ) ≤ max D e' := by
      refine le_trans (Unifiers.Principal.height_subst_le hκ hθ' _) ?_
      by_cases h' : x' :: (c₀ ++ g) <:+ a
      · exact le_trans (hF2.height_le ha h' hb hR) (le_max_right _ _)
      · exact le_trans (hFC.height_le ha ⟨hs, h'⟩ hb hR) (le_max_left _ _)
    have hD2 : 2 ^ (D + 1) = 2 * 2 ^ D := Nat.pow_succ'
    have he2 : 2 ^ (e' + 1) = 2 * 2 ^ e' := Nat.pow_succ'
    have hmax : max D e' ≤ D + e' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega

omit [DecidableEq α] in
/-- **Step (b), the induction on keys**: if the keys of the addresses in the subtree at `g`, an
address other than the root, lie in a set of at most `k` keys, then that subtree has a family
within `e_k`. The address `g'` of the greatest length below `g` with the key of `g` has children
whose subtrees have fewer keys; step (a) solves the subtree at `g'`, and, when `g'` is not `g`,
the context between them solves the subtree at `g`. -/
theorem exists_solvedOn_of_keys (hT : T.WellFormed) (hp : T.Partners P R)
    (hH : SatisfiesH P R) {D : Nat}
    (hD : ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ → Connected Γ →
      cycleRank Γ = 1 → HasGroundUnifier P R Γ D) :
    ∀ (k : Nat) (K : Finset (ι × Nat)) (g : List α), K.card ≤ k → g ∈ T.addresses → g ≠ [] →
      (∀ a ∈ T.addresses, g <:+ a → (T.label a, T.up a) ∈ K) →
      ∃ F, T.SolvedOn P R (fun a => g <:+ a)
        (keyBound (sizeOnR P R) (maxPositionsOnR P R) D k) F
  | 0, K, g, hK, hg, _, hkeys => by
    have h0 : 0 < K.card := Finset.card_pos.mpr ⟨_, hkeys g hg List.suffix_rfl⟩
    omega
  | k + 1, K, g, hK, hg, hg₀, hkeys => by
    classical
    have hrK : (T.label g, T.up g) ∈ K := hkeys g hg List.suffix_rfl
    let S : Finset (List α) := T.addresses.toFinset.filter fun a =>
      g <:+ a ∧ (T.label a, T.up a) = (T.label g, T.up g)
    have hgS : g ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg, List.suffix_rfl, rfl⟩
    obtain ⟨g', hg'S, hmax⟩ := Finset.exists_max_image S List.length ⟨g, hgS⟩
    obtain ⟨hg'T, hgg', hkey'⟩ : g' ∈ T.addresses ∧ g <:+ g' ∧
        (T.label g', T.up g') = (T.label g, T.up g) := by
      have h := Finset.mem_filter.mp hg'S
      exact ⟨List.mem_toFinset.mp h.1, h.2.1, h.2.2⟩
    have hch : ∀ c ∈ T.children g', ∃ F, T.SolvedOn P R (fun a => c <:+ a)
        (keyBound (sizeOnR P R) (maxPositionsOnR P R) D k) F := by
      intro c hc
      obtain ⟨y, rfl, hcT⟩ := mem_children_iff.mp hc
      refine exists_solvedOn_of_keys hT hp hH hD k (K.erase (T.label g, T.up g)) (y :: g') ?_ hcT
        (List.cons_ne_nil _ _) ?_
      · rw [Finset.card_erase_of_mem hrK]
        omega
      · intro a ha hca
        have hga : g <:+ a := hgg'.trans ((List.suffix_cons y g').trans hca)
        refine Finset.mem_erase.mpr ⟨fun hra => ?_, hkeys a ha hga⟩
        have haS : a ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hga, hra⟩
        have h1 := hmax a haS
        have h2 := hca.length_le
        simp only [List.length_cons] at h2
        omega
    obtain ⟨G, hG⟩ := exists_families hch
    obtain ⟨F₂, hF₂⟩ := exists_solvedOn_of_children hT hp hH hg'T G hG
    by_cases hgg : g' = g
    · rw [hgg] at hF₂
      refine ⟨F₂, hF₂.mono ?_⟩
      simp only [keyBound]
      exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))
    · obtain ⟨d, hd⟩ := hgg'
      have hd0 : d ≠ [] := by
        rintro rfl
        exact hgg hd.symm
      obtain ⟨x', c₀, rfl⟩ := List.exists_cons_of_ne_nil hd0
      rw [List.cons_append] at hd
      subst hd
      have hkey : T.label (x' :: (c₀ ++ g)) = T.label g ∧ T.up (x' :: (c₀ ++ g)) = T.up g :=
        Prod.mk.inj hkey'
      obtain ⟨F, hF⟩ := exists_solvedOn_of_context hT hp hH hD hg hg₀ hg'T hkey hF₂
      refine ⟨F, ?_⟩
      simp only [keyBound]
      exact hF

/-! ## (c) The root -/

omit [DecidableEq α] in
/-- **Step (c), the root**: under (H), if every connected matching of cycle rank `1` has a ground
unifier within height `D`, every well-formed address tree whose links join partners has a family
within the height `d` of Proposition 7.17(1). The subtrees of the children of the root have at
most `|pos|` keys, so step (b) bounds them by `e_{|pos|}`, and step (a) gives `e'_{|pos|+1}`. -/
theorem exists_familyWithin_of_cycleRankOne (z : Symbol) (hT : T.WellFormed)
    (hp : T.Partners P R) (hH : SatisfiesH P R) {D : Nat}
    (hD : ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ → Connected Γ →
      cycleRank Γ = 1 → HasGroundUnifier P R Γ D) :
    ∃ F, FamilyWithin P R T (cycleRankBound P R D) F := by
  classical
  have hch : ∀ c ∈ T.children [], ∃ F, T.SolvedOn P R (fun a => c <:+ a)
      (keyBound (sizeOnR P R) (maxPositionsOnR P R) D (positionCount P R)) F := by
    intro c hc
    obtain ⟨y, rfl, hcT⟩ := mem_children_iff.mp hc
    refine exists_solvedOn_of_keys hT hp hH hD _ (keysOnR P R) [y] card_keysOnR_le hcT
      (List.cons_ne_nil _ _) fun a ha hca => ?_
    have ha0 : a ≠ [] := by
      rintro rfl
      exact List.cons_ne_nil _ _ (List.suffix_nil.mp hca)
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ha0
    exact mem_keysOnR (hp.positionOn_up ha)
  obtain ⟨G, hG⟩ := exists_families hch
  obtain ⟨F, hF⟩ := exists_solvedOn_of_children hT hp hH hT.root_mem G hG
  exact (hF.anti (S' := fun _ => True) fun a _ => List.nil_suffix).exists_familyWithin hT z

end AddressTree

/-! ## Proposition 7.17 -/

/-- **Proposition 7.17(1), cycle rank one**: let a finite programme `P` satisfy (H) on `R`, and let
every connected matching of cycle rank `1` have a ground unifier within height `D`. Then `P`
satisfies `H_d` on `R` for `d = cycleRankBound P R D`, the paper's `e'_{|pos|+1}`. The symbol `z`
plays the paper's `nil`. -/
theorem satisfiesHeight_of_cycleRankOne [Fintype ι] (z : Symbol) {P : ι → Clause Symbol}
    {R : Symbol → Prop} (hH : SatisfiesH P R) {D : Nat}
    (hD : ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ → Connected Γ →
      cycleRank Γ = 1 → HasGroundUnifier P R Γ D) :
    SatisfiesHeight P R (cycleRankBound P R D) := by
  by_contra h
  obtain ⟨T, hT, hp, hno⟩ := exists_treeCovering_of_not_satisfiesHeight z h
  exact hno (AddressTree.exists_familyWithin_of_cycleRankOne z hT hp hH hD)

/-- **Proposition 7.17(2)**: a finite programme satisfies `UH` on `R` exactly when it satisfies (H)
on `R` and the least heights of its connected matchings of cycle rank `1` are bounded. -/
theorem uniformHeight_iff_cycleRankOne [Fintype ι] [Nonempty Symbol] {P : ι → Clause Symbol}
    {R : Symbol → Prop} :
    UniformHeight P R ↔ SatisfiesH P R ∧ ∃ D, ∀ Γ : TranscendentalSyntax.Interaction ι,
      IsMatching P R Γ → Connected Γ → cycleRank Γ = 1 → HasGroundUnifier P R Γ D := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨hd.satisfiesH, d, fun Γ hΓ _ _ => hd Γ hΓ⟩
  · rintro ⟨hH, D, hD⟩
    exact ⟨_, satisfiesHeight_of_cycleRankOne (Classical.arbitrary Symbol) hH hD⟩

end Matchings
end Contraction
