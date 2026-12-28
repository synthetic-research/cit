import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntaxMathlib.Width.Codings
import TranscendentalSyntaxMathlib.Width.Matchings
import TranscendentalSyntaxMathlib.Width.WordMatchings

/-!
# Tiles

Lemma 7.11, "Codings" (RES-081), of Paper IV (Resources) at main c21fa109, Section 7.6
("Comparing words"), with its proof in Appendix A.6.6, parts (4) and (5), on tiles; parts (1) to
(3) are in `Width/Codings.lean`. For addresses `ω` and `ω'`, the tiles on `{a}` are
`E⁺_{ω,ω'} = [a⁻((y, y')), a⁺((κ_ω(y), κ_{ω'}(y')))]` and `E⁻_{ω,ω'}`, the same with the two
arguments exchanged.

* **Tiles** (`tilePlus`, `IsTilePlus`, `IsTileMinus`): a tile is given by its two arguments, on
  pairwise different variables (`TileVars`); tiles exist for any two addresses
  (`exists_isTilePlus`, `exists_isTileMinus`).
* **(4)** (`flowOf_tilesPlus`, `flowOf_tilesMinus`): along a path of instances of tiles
  `E⁺_{ω_1,ω'_1}, …, E⁺_{ω_n,ω'_n}`, each linked from its positive occurrence to the negative
  occurrence of the next, the path realises exactly the instances of the pair of the arguments of
  a tile `E⁺_{ω_n⋯ω_1, ω'_n⋯ω'_1}`; with tiles `E⁻`, those of a tile `E⁻_{ω_1⋯ω_n, ω'_1⋯ω'_n}`.
  The instances of one tile are the pairs that wrap along its addresses
  (`instance_iff_wraps_of_isTilePlus`, `instance_iff_wraps_of_isTileMinus`), and wrapping
  composes (`wraps_comp_iff`, `realizes_tilesPlus_iff`, `realizes_tilesMinus_iff`).
* **(5)** (`not_solvable_selfLink_of_tile`, `not_satisfiesH_of_tile`): the link between the two
  occurrences of one instance of a tile asks `(y, y') ≐ (κ_ω(y), κ_{ω'}(y'))`, which has no
  unifier as `κ_ω(y)` holds `y` properly (`not_wraps_self`). So every programme with a tile on a
  symbol of `R` violates (H) on `R`.

**Readings.**
* In (4), "the equations of the links say that the last positive argument is
  `(κ_{ω_n⋯ω_1}(y), κ_{ω'_n⋯ω'_1}(y'))`, for the variables `y, y'` of the first instance" is read
  as: the path realises exactly the instances of that pair (`FlowOf`), whatever the names of its
  fresh variables. The paths are those of the words of indices (`pathOfWord`), and the tiles of a
  path may use any variables, the same or not.
* The paper's tiles have nonempty addresses. (4) holds for any addresses, and (5) needs one of
  the two addresses of the tile to be nonempty.
* In (5), the programme is any family of clauses, and a tile is the clause
  `[a⁻(K.1), a⁺(K.2)]` of one index, for a tile `K`.

Uses, from the core: `Term` with its constructors, `Term.subst_pair`, `Term.subst_var`,
`Term.pair.inj`, `Term.pair.injEq`, `Path.one`, `Path.cons`, `Path.realizes`, `Instance`,
`Instance.refl`, `Clause`, `Item.literal`, `Sign.neg`, `Sign.pos`, `Interaction.Solvable`,
`Interaction.admissible_reindex_iff`, `Interaction.solvable_reindex_iff`,
`ResourceInteraction.programme`. From this package: `Width/Codings.lean` (`wrapAlong`,
`wrapAlong_append`, `wrapAlong_ne_self`, `kappa`, `subst_kappa`), `Width/Matchings.lean`
(`SatisfiesH`, `admissible_iff`), `Width/WordMatchings.lean` (`flowsOn`, `wordMatching`,
`admissible_wordMatching`, `cycle_solvable_iff`), `Width/ProgrammeWords.lean` (`pathOfWord`),
`Width/SharedValues.lean` (`FlowOf`), `Width/RenamingApart.lean` (`realizes_cons_iff`),
`Width/DisjointProducts.lean` (`realizes_one_iff`, `instance_pair_swap`),
`Width/ClosingRotation.lean` (`flowCloses_iff`). From Mathlib: `Function.update`,
`Function.update_self`, `Function.update_of_ne`. From Lean's library, besides the rules of
equality and of the connectives: `Prod.fst`, `Prod.snd`, `Prod.swap`, `Prod.swap_swap`,
`List.map`, `List.length`, `List.zip`, `List.range'`, `List.flatMap`, `List.reverse`,
`List.take`, `List.drop`, `List.Nodup`, `List.map_cons`, `List.map_append`, `List.map_map`,
`List.map_take`, `List.map_drop`, `List.take_left`, `List.drop_left`, `List.take_append_drop`,
`List.append_inj`, `List.map_congr_left`, `List.map_fst_zip`, `List.map_snd_zip`,
`List.range'_append`, `List.nodup_range'`, `List.nodup_cons`, `List.reverse_cons`,
`List.reverse_singleton`, `List.flatMap_cons`, `List.flatMap_append`, `List.flatMap_singleton`,
`List.mem_cons_self`, `List.mem_cons_of_mem`, `List.cons.injEq`, `List.zip_unzip`,
`List.unzip_fst`, `List.unzip_snd`, `Nat.one_mul`, `exists_congr`, `and_congr`, `and_comm`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ResourceInteraction GroundBasis GradedFlows

universe u v

variable {Symbol : Type u}

/-! ## Tiles -/

/-- **The tile `E⁺_{ω,ω'}`** (Lemma 7.11), as the pair of its arguments, on the variables `y` and
`y'`: from `(y, y')` to `(κ_ω(y), κ_{ω'}(y'))`. -/
def tilePlus (y y' : Nat) (ω ω' : List (Bool × Nat)) : Term Symbol × Term Symbol :=
  (.pair (.var y) (.var y'), .pair (kappa ω (.var y)) (kappa ω' (.var y')))

/-- The variables of a tile, `y`, `y'` and the fresh variables of its two contexts, are pairwise
different. -/
def TileVars (y y' : Nat) (ω ω' : List (Bool × Nat)) : Prop :=
  (y :: y' :: (ω.map Prod.snd ++ ω'.map Prod.snd)).Nodup

/-- **`K` is a tile `E⁺_{w,w'}`** for the addresses `w` and `w'`: the pair `tilePlus` on pairwise
different variables, its two contexts along `w` and `w'`. -/
def IsTilePlus (w w' : List Bool) (K : Term Symbol × Term Symbol) : Prop :=
  ∃ y y' ω ω', TileVars y y' ω ω' ∧ ω.map Prod.fst = w ∧ ω'.map Prod.fst = w' ∧
    K = tilePlus y y' ω ω'

/-- **`K` is a tile `E⁻_{w,w'}`**: the tile `E⁺_{w,w'}` with its two arguments exchanged, from
`(κ_ω(y), κ_{ω'}(y'))` to `(y, y')`. -/
def IsTileMinus (w w' : List Bool) (K : Term Symbol × Term Symbol) : Prop :=
  IsTilePlus w w' K.swap

/-- **Wrapping along two addresses**: `x` is a pair `(u, u')`, and `z` is the pair of `u` and `u'`
placed along `w` and `w'`, with any terms beside the two paths. -/
def Wraps (w w' : List Bool) (x z : Term Symbol) : Prop :=
  ∃ u u' c c', c.map Prod.fst = w ∧ c'.map Prod.fst = w' ∧ x = .pair u u' ∧
    z = .pair (wrapAlong c u) (wrapAlong c' u')

/-- Lists of pairs with the same first components and the same second components are equal. -/
theorem eq_of_map_fst_of_map_snd {α β : Type*} {l₁ l₂ : List (α × β)}
    (h : l₁.map Prod.fst = l₂.map Prod.fst) (h' : l₁.map Prod.snd = l₂.map Prod.snd) :
    l₁ = l₂ := by
  rw [← List.zip_unzip l₁, ← List.zip_unzip l₂, List.unzip_fst, List.unzip_snd, List.unzip_fst,
    List.unzip_snd, h, h']

/-- Pairwise different variables can be sent to any terms at once. -/
theorem exists_subst_map_eq :
    ∀ {ns : List Nat}, ns.Nodup → ∀ {gs : List (Term Symbol)}, ns.length = gs.length →
      ∃ σ : Nat → Term Symbol, ns.map σ = gs
  | [], _, [], _ => ⟨Term.var, rfl⟩
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h
  | n :: ns, hn, g :: gs, h => by
    obtain ⟨hn₁, hn₂⟩ := List.nodup_cons.mp hn
    obtain ⟨σ, hσ⟩ := exists_subst_map_eq hn₂ (gs := gs) (by simpa using h)
    have he : ns.map (Function.update σ n g) = ns.map σ :=
      List.map_congr_left fun m hm => Function.update_of_ne (by rintro rfl; exact hn₁ hm) _ _
    exact ⟨Function.update σ n g, by rw [List.map_cons, Function.update_self, he, hσ]⟩

/-- **The instances of a tile `E⁺`** (proof of Lemma 7.11(4)): the pairs `(x, z)` that are
instances of its two arguments are those in which `z` wraps `x` along its addresses. -/
theorem instance_iff_wraps_of_isTilePlus {w w' : List Bool} {K : Term Symbol × Term Symbol}
    (hK : IsTilePlus w w' K) (x z : Term Symbol) :
    Instance (.pair x z) (.pair K.1 K.2) ↔ Wraps w w' x z := by
  obtain ⟨y, y', ω, ω', hv, rfl, rfl, rfl⟩ := hK
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [tilePlus, Term.subst_pair, Term.subst_var, subst_kappa, Term.pair.injEq] at hσ
    obtain ⟨rfl, rfl⟩ := hσ
    exact ⟨σ y, σ y', _, _, by rw [List.map_map]; rfl, by rw [List.map_map]; rfl, rfl, rfl⟩
  · rintro ⟨u, u', c, c', hc, hc', rfl, rfl⟩
    have hl : c.length = ω.length := by simpa using congrArg List.length hc
    have hl' : c'.length = ω'.length := by simpa using congrArg List.length hc'
    obtain ⟨σ, hσ⟩ := exists_subst_map_eq hv
      (gs := u :: u' :: (c.map Prod.snd ++ c'.map Prod.snd)) (by simp [hl, hl'])
    simp only [List.map_cons, List.map_append, List.map_map, List.cons.injEq] at hσ
    obtain ⟨hy, hy', hσ⟩ := hσ
    obtain ⟨h₁, h₂⟩ := List.append_inj hσ (by simp [hl])
    have e₁ : ω.map (fun p => (p.1, σ p.2)) = c :=
      eq_of_map_fst_of_map_snd (by rw [List.map_map, hc]; rfl) (by rw [List.map_map, ← h₁]; rfl)
    have e₂ : ω'.map (fun p => (p.1, σ p.2)) = c' :=
      eq_of_map_fst_of_map_snd (by rw [List.map_map, hc']; rfl)
        (by rw [List.map_map, ← h₂]; rfl)
    refine ⟨σ, ?_⟩
    simp only [tilePlus, Term.subst_pair, Term.subst_var, subst_kappa, hy, hy', e₁, e₂]

/-- **The instances of a tile `E⁻`** (proof of Lemma 7.11(4)): the pairs `(x, z)` that are
instances of its two arguments are those in which `x` wraps `z` along its addresses. -/
theorem instance_iff_wraps_of_isTileMinus {w w' : List Bool} {K : Term Symbol × Term Symbol}
    (hK : IsTileMinus w w' K) (x z : Term Symbol) :
    Instance (.pair x z) (.pair K.1 K.2) ↔ Wraps w w' z x :=
  (instance_pair_swap x z K.1 K.2).trans (instance_iff_wraps_of_isTilePlus hK z x)

/-- **Wrapping composes** (proof of Lemma 7.11(4)): wrapping along `w₁, w₁'`, then along
`w₂, w₂'`, is wrapping along `w₂w₁, w₂'w₁'`. -/
theorem wraps_comp_iff {w₁ w₁' w₂ w₂' : List Bool} {x z : Term Symbol} :
    (∃ m, Wraps w₁ w₁' x m ∧ Wraps w₂ w₂' m z) ↔ Wraps (w₂ ++ w₁) (w₂' ++ w₁') x z := by
  constructor
  · rintro ⟨m, ⟨u, u', c₁, c₁', rfl, rfl, rfl, rfl⟩, ⟨v, v', c₂, c₂', rfl, rfl, hm, rfl⟩⟩
    obtain ⟨rfl, rfl⟩ := Term.pair.inj hm
    exact ⟨u, u', c₂ ++ c₁, c₂' ++ c₁', List.map_append .., List.map_append .., rfl,
      by rw [wrapAlong_append, wrapAlong_append]⟩
  · rintro ⟨u, u', c, c', hc, hc', rfl, rfl⟩
    refine ⟨.pair (wrapAlong (c.drop w₂.length) u) (wrapAlong (c'.drop w₂'.length) u'),
      ⟨u, u', _, _, ?_, ?_, rfl, rfl⟩,
      ⟨_, _, c.take w₂.length, c'.take w₂'.length, ?_, ?_, rfl, ?_⟩⟩
    · rw [List.map_drop, hc, List.drop_left]
    · rw [List.map_drop, hc', List.drop_left]
    · rw [List.map_take, hc, List.take_left]
    · rw [List.map_take, hc', List.take_left]
    · rw [← wrapAlong_append, ← wrapAlong_append, List.take_append_drop, List.take_append_drop]

/-! ## Lemma 7.11(4): paths of tiles -/

variable {ι : Type v} {E : ι → Term Symbol × Term Symbol} {w w' : ι → List Bool}

/-- **The relation of a path of tiles `E⁺`** (proof of Lemma 7.11(4)): along the word `j js` of
tiles `E⁺_{w_i, w'_i}`, the path realises exactly the pairs in which the last argument wraps the
first along `w_n ⋯ w_1` and `w'_n ⋯ w'_1`. -/
theorem realizes_tilesPlus_iff :
    ∀ (j : ι) (js : List ι), (∀ i ∈ j :: js, IsTilePlus (w i) (w' i) (E i)) → ∀ x z,
      ((pathOfWord E j js).realizes x z ↔
        Wraps ((j :: js).reverse.flatMap w) ((j :: js).reverse.flatMap w') x z)
  | j, [], hE, x, z => by
    rw [show pathOfWord E j [] = .one (E j).1 (E j).2 from rfl, realizes_one_iff,
      instance_iff_wraps_of_isTilePlus (hE j List.mem_cons_self), List.reverse_singleton,
      List.flatMap_singleton, List.flatMap_singleton]
  | j, k :: ks, hE, x, z => by
    rw [show pathOfWord E j (k :: ks) = .cons (E j).1 (E j).2 (pathOfWord E k ks) from rfl,
      realizes_cons_iff, List.reverse_cons (a := j), List.flatMap_append, List.flatMap_append,
      List.flatMap_singleton, List.flatMap_singleton, ← wraps_comp_iff]
    exact exists_congr fun m =>
      and_congr (instance_iff_wraps_of_isTilePlus (hE j List.mem_cons_self) x m)
        (realizes_tilesPlus_iff k ks (fun i hi => hE i (List.mem_cons_of_mem _ hi)) m z)

/-- **The relation of a path of tiles `E⁻`** (proof of Lemma 7.11(4)): along the word `j js` of
tiles `E⁻_{w_i, w'_i}`, the path realises exactly the pairs in which the first argument wraps the
last along `w_1 ⋯ w_n` and `w'_1 ⋯ w'_n`. -/
theorem realizes_tilesMinus_iff :
    ∀ (j : ι) (js : List ι), (∀ i ∈ j :: js, IsTileMinus (w i) (w' i) (E i)) → ∀ x z,
      ((pathOfWord E j js).realizes x z ↔
        Wraps ((j :: js).flatMap w) ((j :: js).flatMap w') z x)
  | j, [], hE, x, z => by
    rw [show pathOfWord E j [] = .one (E j).1 (E j).2 from rfl, realizes_one_iff,
      instance_iff_wraps_of_isTileMinus (hE j List.mem_cons_self), List.flatMap_singleton,
      List.flatMap_singleton]
  | j, k :: ks, hE, x, z => by
    rw [show pathOfWord E j (k :: ks) = .cons (E j).1 (E j).2 (pathOfWord E k ks) from rfl,
      realizes_cons_iff, List.flatMap_cons (x := j), List.flatMap_cons (x := j),
      ← wraps_comp_iff]
    exact exists_congr fun m =>
      (and_congr (instance_iff_wraps_of_isTileMinus (hE j List.mem_cons_self) x m)
        (realizes_tilesMinus_iff k ks (fun i hi => hE i (List.mem_cons_of_mem _ hi)) m z)).trans
        and_comm

/-- **Lemma 7.11(4), tiles `E⁺`** ("Codings", RES-081): along the word `j js` of tiles
`E⁺_{w_i, w'_i}`, each instance linked from its positive occurrence to the negative occurrence of
the next, the path realises exactly the instances of the two arguments of a tile
`E⁺_{w_n⋯w_1, w'_n⋯w'_1}`: its last positive argument is `(κ_{w_n⋯w_1}(y), κ_{w'_n⋯w'_1}(y'))`
for the variables `y, y'` of its first instance. -/
theorem flowOf_tilesPlus {j : ι} {js : List ι}
    (hE : ∀ i ∈ j :: js, IsTilePlus (w i) (w' i) (E i)) {K : Term Symbol × Term Symbol}
    (hK : IsTilePlus ((j :: js).reverse.flatMap w) ((j :: js).reverse.flatMap w') K) :
    FlowOf (pathOfWord E j js) K.1 K.2 := fun x z =>
  (instance_iff_wraps_of_isTilePlus hK x z).trans (realizes_tilesPlus_iff j js hE x z).symm

/-- **Lemma 7.11(4), tiles `E⁻`** ("Codings", RES-081): along the word `j js` of tiles
`E⁻_{w_i, w'_i}`, the path realises exactly the instances of the two arguments of a tile
`E⁻_{w_1⋯w_n, w'_1⋯w'_n}`: its first negative argument is `(κ_{w_1⋯w_n}(y), κ_{w'_1⋯w'_n}(y'))`
for the variables `y, y'` of its last instance. -/
theorem flowOf_tilesMinus {j : ι} {js : List ι}
    (hE : ∀ i ∈ j :: js, IsTileMinus (w i) (w' i) (E i)) {K : Term Symbol × Term Symbol}
    (hK : IsTileMinus ((j :: js).flatMap w) ((j :: js).flatMap w') K) :
    FlowOf (pathOfWord E j js) K.1 K.2 := fun x z =>
  (instance_iff_wraps_of_isTileMinus hK x z).trans (realizes_tilesMinus_iff j js hE x z).symm

/-- **Tiles exist for any two addresses**: `E⁺_{w,w'}` on the variables `0` and `1`, with the
fresh variables `2, 3, …`. -/
theorem exists_isTilePlus (w w' : List Bool) :
    ∃ K : Term Symbol × Term Symbol, IsTilePlus w w' K := by
  refine ⟨_, 0, 1, w.zip (List.range' 2 w.length),
    w'.zip (List.range' (2 + w.length) w'.length), ?_, List.map_fst_zip (by simp),
    List.map_fst_zip (by simp), rfl⟩
  have h₁ : (w.zip (List.range' 2 w.length)).map Prod.snd = List.range' 2 w.length :=
    List.map_snd_zip (by simp)
  have h₂ : (w'.zip (List.range' (2 + w.length) w'.length)).map Prod.snd =
      List.range' (2 + w.length) w'.length :=
    List.map_snd_zip (by simp)
  have h := List.range'_append (s := 2) (m := w.length) (n := w'.length) (step := 1)
  rw [Nat.one_mul] at h
  rw [TileVars, h₁, h₂, h]
  simp [List.nodup_range']

/-- **Tiles `E⁻` exist for any two addresses.** -/
theorem exists_isTileMinus (w w' : List Bool) :
    ∃ K : Term Symbol × Term Symbol, IsTileMinus w w' K :=
  let ⟨K, hK⟩ := exists_isTilePlus (Symbol := Symbol) w w'
  ⟨K.swap, by rw [IsTileMinus, Prod.swap_swap]; exact hK⟩

/-! ## Lemma 7.11(5): the self-link of a tile -/

/-- No pair `(z, z)` wraps along two addresses one of which is not empty. -/
theorem not_wraps_self {w w' : List Bool} (hne : w ≠ [] ∨ w' ≠ []) (z : Term Symbol) :
    ¬ Wraps w w' z z := by
  rintro ⟨u, u', c, c', rfl, rfl, rfl, h⟩
  obtain ⟨h₁, h₂⟩ := Term.pair.inj h
  rcases hne with hw | hw
  · exact wrapAlong_ne_self (fun hc => hw (by simp [hc])) u h₁.symm
  · exact wrapAlong_ne_self (fun hc => hw (by simp [hc])) u' h₂.symm

/-- The second argument of a tile `E⁺` is an instance of its first: `(κ_ω(y), κ_{ω'}(y'))` is
`(y, y')` with `y` and `y'` sent to the two contexts. -/
theorem instance_kappa_pair {y y' : Nat} {ω ω' : List (Bool × Nat)} (hv : TileVars y y' ω ω') :
    Instance (.pair (kappa ω (.var y)) (kappa ω' (.var y')) : Term Symbol)
      (.pair (.var y) (.var y')) := by
  have hyy : y ≠ y' := fun h => by simp [TileVars, h] at hv
  refine ⟨Function.update (Function.update Term.var y (kappa ω (.var y))) y' (kappa ω' (.var y')),
    ?_⟩
  simp only [Term.subst_pair, Term.subst_var, Function.update_self, Function.update_of_ne hyy]

/-- The two positions of a tile are partners, also within one instance. -/
theorem partners_self_of_tile {K : Term Symbol × Term Symbol} {w w' : List Bool}
    (hK : IsTilePlus w w' K ∨ IsTileMinus w w' K) : ∃ x, Instance x K.2 ∧ Instance x K.1 := by
  rcases hK with ⟨y, y', ω, ω', hv, -, -, rfl⟩ | ⟨y, y', ω, ω', hv, -, -, hK⟩
  · exact ⟨_, Instance.refl _, instance_kappa_pair hv⟩
  · obtain rfl : K = (tilePlus y y' ω ω').swap := by rw [← hK, Prod.swap_swap]
    exact ⟨_, instance_kappa_pair hv, Instance.refl _⟩

/-- **Lemma 7.11(5), the self-link** ("Codings", RES-081): in the programme of the pairs `E` on a
symbol `a`, if the pair of `j` is a tile with a nonempty address, the link between the two
occurrences of one instance of `j` has no unifier. It asks `(y, y') ≐ (κ_ω(y), κ_{ω'}(y'))`, and
`κ_ω(y)` holds `y` properly. -/
theorem not_solvable_selfLink_of_tile {a : Symbol} {j : ι} {v v' : List Bool}
    (hK : IsTilePlus v v' (E j) ∨ IsTileMinus v v' (E j)) (hne : v ≠ [] ∨ v' ≠ []) :
    ¬ (wordMatching j [] true).Solvable (programme (flowsOn a E)) := by
  intro h
  rw [cycle_solvable_iff (E := E) (b := a) (A := fun _ => True) (j := j) (js := []) trivial
    ⟨trivial, partners_self_of_tile hK⟩, flowCloses_iff] at h
  obtain ⟨z, hz⟩ := h
  rw [show pathOfWord E j [] = .one (E j).1 (E j).2 from rfl, realizes_one_iff] at hz
  rcases hK with hK | hK
  · exact not_wraps_self hne z ((instance_iff_wraps_of_isTilePlus hK z z).mp hz)
  · exact not_wraps_self hne z ((instance_iff_wraps_of_isTileMinus hK z z).mp hz)

/-- **Lemma 7.11(5)** ("Codings", RES-081): every programme with a tile violates (H). If the clause
of the index `j` is a tile `[a⁻(K.1), a⁺(K.2)]` with a nonempty address, on a symbol `a` of `R`,
the self-link of one instance of `j` is a matching on `R` with no unifier. -/
theorem not_satisfiesH_of_tile {P : ι → Clause Symbol} {R : Symbol → Prop} {a : Symbol}
    (ha : R a) {j : ι} {K : Term Symbol × Term Symbol} {v v' : List Bool}
    (hK : IsTilePlus v v' K ∨ IsTileMinus v v' K) (hne : v ≠ [] ∨ v' ≠ [])
    (hP : P j = [.literal ⟨.neg, a, K.1⟩, .literal ⟨.pos, a, K.2⟩]) :
    ¬ SatisfiesH P R := by
  intro hH
  have he : ∀ i : Unit, P j = programme (flowsOn a fun _ : Unit => K) i := fun _ => hP
  have hA := admissible_wordMatching (E := fun _ : Unit => K) (j := ()) (js := [])
    (closed := true) ha trivial fun _ => partners_self_of_tile hK
  rw [← Interaction.admissible_reindex_iff (e := fun _ : Unit => j) he] at hA
  exact not_solvable_selfLink_of_tile (E := fun _ : Unit => K) hK hne
    ((Interaction.solvable_reindex_iff (e := fun _ : Unit => j) he _).mp
      (hH _ (admissible_iff.mp hA).1))

end Matchings
end Contraction
