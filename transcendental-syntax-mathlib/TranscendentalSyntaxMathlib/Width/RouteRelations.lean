import Mathlib.Data.List.Chain
import TranscendentalSyntaxMathlib.Width.ProgrammeWords

/-!
# Finitely many closed routes give finitely many routes

Being placed in Paper IV (Resources) Section 7.9 ("Two positions per index"), the proof of
Proposition "Route flows"(1) (RES-130) passes from the flows of the closed routes to the flows of
all the routes: "if the flows of the closed routes are finitely many, up to renaming, so are the
flows of the routes". This module proves it on relations, with no hypothesis (H):

* **The pairs realized by a word** (`wordPairs`, `wordPairs_append`): those of the path of the
  word, the empty word realizing the pairs `(x, x)`; the pairs of a word followed by a word are
  those of the first composed with those of the second (`relComp`).
* **Splitting at a letter** (`split_at_first`, `split_at_last`): a word in which the letter `x`
  occurs is `u c x t`, where `x` does not occur in `u` nor in `t`, and `c` is empty or begins with
  `x`.
  When the word is a route, `c` is a closed route from `x`, and `u` and `t` are routes over the
  other letters (`isRoute_iff_isChain`).
* **Routes over finitely many letters** (`route_relations`): when the pairs realized by the
  closed routes form a finite list of relations, so do the pairs realized by the routes over a
  finite list of letters, by induction on the list, splitting each route at the first letter of
  the list.
* **Flows** (`route_flows_cover`): when the flows of the closed routes are finitely many, up to
  renaming, so are the flows of the routes over a finite list of letters. One flow, chosen for
  each relation, covers every route of that relation, as in `coversWords_of_relations`
  (`Width/FlowAndRotationCount.lean`).

Uses, from the core: `ResourcePath.Path.realizes`; `GroundBasis.Instance`, `Variant`. From
Mathlib: `List.IsChain`, `List.isChain_append`, `List.isChain_cons_cons`. From this package:
`Width/ProgrammeWords.lean` (`pathOfWord`, `pathOfWord_append`, `Partners`, `IsRoute`,
`IsClosedRoute`), `Width/DisjointFlows.lean` (`realizes_appendPath`), `Width/SharedValues.lean`
(`FlowOf`, `exists_flowOf_of_realizes`) and `Width/DisjointProducts.lean`
(`instance_iff_of_variant`, `variant_of_instances`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath GroundBasis

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## The pairs realized by a word -/

/-- **The pairs realized by a word**: those that the path of the word realizes; the empty word
realizes the pairs `(x, x)`. -/
def wordPairs (E : ι → Term Symbol × Term Symbol) : List ι → Term Symbol → Term Symbol → Prop
  | [] => fun x y => x = y
  | j :: js => (pathOfWord E j js).realizes

/-- Two relations composed: `x` is related to `z` through some `y`. -/
def relComp (Q Q' : Term Symbol → Term Symbol → Prop) (x z : Term Symbol) : Prop :=
  ∃ y, Q x y ∧ Q' y z

/-- **The pairs of a word followed by a word** are those of the first composed with those of the
second. -/
theorem wordPairs_append (E : ι → Term Symbol × Term Symbol) :
    ∀ l l' : List ι, wordPairs E (l ++ l') = relComp (wordPairs E l) (wordPairs E l')
  | [], l' => by
    funext x z
    apply propext
    constructor
    · intro h
      exact ⟨x, rfl, h⟩
    · rintro ⟨y, hxy, h⟩
      change x = y at hxy
      subst hxy
      exact h
  | j :: js, [] => by
    funext x z
    apply propext
    rw [List.append_nil]
    constructor
    · intro h
      exact ⟨z, h, rfl⟩
    · rintro ⟨y, h, hyz⟩
      change y = z at hyz
      subst hyz
      exact h
  | j :: js, j' :: js' => by
    funext x z
    show (pathOfWord E j (js ++ j' :: js')).realizes x z = _
    rw [pathOfWord_append]
    exact propext (realizes_appendPath _ _ x z)

/-! ## Splitting a word at a letter -/

/-- A word in which `x` occurs is `u x r`, where `x` does not occur in `u`. -/
theorem split_at_first {x : ι} : ∀ {w : List ι}, x ∈ w → ∃ u r, w = u ++ x :: r ∧ x ∉ u
  | y :: w, h => by
    by_cases hy : y = x
    · exact ⟨[], w, by rw [hy]; rfl, List.not_mem_nil⟩
    · obtain ⟨u, r, rfl, hu⟩ :=
        split_at_first ((List.mem_cons.mp h).resolve_left fun h' => hy h'.symm)
      refine ⟨y :: u, r, rfl, fun h' => ?_⟩
      rcases List.mem_cons.mp h' with h'' | h''
      · exact hy h''.symm
      · exact hu h''

/-- A word in which `x` occurs is `c x t`, where `x` does not occur in `t`. -/
theorem split_at_last {x : ι} : ∀ {w : List ι}, x ∈ w → ∃ c t, w = c ++ x :: t ∧ x ∉ t
  | y :: w, h => by
    by_cases hw : x ∈ w
    · obtain ⟨c, t, rfl, ht⟩ := split_at_last hw
      exact ⟨y :: c, t, rfl, ht⟩
    · have hy : x = y := (List.mem_cons.mp h).resolve_right hw
      exact ⟨[], w, by rw [hy]; rfl, hw⟩

/-- A route is a word each of whose letters is followed by a partner. -/
theorem isRoute_iff_isChain (E : ι → Term Symbol × Term Symbol) :
    ∀ (j : ι) (js : List ι), IsRoute E j js ↔ List.IsChain (Partners E) (j :: js)
  | j, [] => by simp [IsRoute]
  | j, j' :: js => by
    rw [List.isChain_cons_cons, ← isRoute_iff_isChain E j' js]
    exact Iff.rfl

/-! ## The routes over finitely many letters -/

/-- **The pairs realized by the routes over finitely many letters are finitely many relations**
when those of the closed routes are: for each list `L` of letters, the routes whose letters are
in `L` and satisfy `Pos` realize the relations of a finite list. -/
theorem route_relations (E : ι → Term Symbol × Term Symbol) (Pos : ι → Prop)
    (CR : List (Term Symbol → Term Symbol → Prop))
    (hCR : ∀ j js, Pos j → (∀ j' ∈ js, Pos j') → IsClosedRoute E j js →
      wordPairs E (j :: js) ∈ CR) :
    ∀ L : List ι, ∃ RL : List (Term Symbol → Term Symbol → Prop), ∀ w : List ι, w ≠ [] →
      (∀ j ∈ w, j ∈ L ∧ Pos j) → List.IsChain (Partners E) w → wordPairs E w ∈ RL
  | [] => ⟨[], fun w hw hL _ => by
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil w hw
      exact absurd (hL j hj).1 List.not_mem_nil⟩
  | x :: L' => by
    obtain ⟨RL, hRL⟩ := route_relations E Pos CR hCR L'
    refine ⟨RL ++ (wordPairs E [] :: RL).flatMap fun Qu => (wordPairs E [] :: CR).flatMap
      fun Qc => (wordPairs E [] :: RL).map fun Qt =>
        relComp Qu (relComp Qc (relComp (wordPairs E [x]) Qt)), fun w hw hL hc => ?_⟩
    have hother : ∀ v : List ι, x ∉ v → (∀ j ∈ v, j ∈ x :: L' ∧ Pos j) →
        ∀ j ∈ v, j ∈ L' ∧ Pos j := by
      intro v hxv hv j hj
      refine ⟨(List.mem_cons.mp (hv j hj).1).resolve_left fun h => hxv (h ▸ hj), (hv j hj).2⟩
    have hopt : ∀ v : List ι, x ∉ v → (∀ j ∈ v, j ∈ x :: L' ∧ Pos j) →
        List.IsChain (Partners E) v → wordPairs E v ∈ wordPairs E [] :: RL := by
      intro v hxv hv hcv
      cases v with
      | nil => exact List.mem_cons_self
      | cons j v' =>
        exact List.mem_cons_of_mem _
          (hRL _ (List.cons_ne_nil _ _) (hother _ hxv hv) hcv)
    by_cases hx : x ∈ w
    · obtain ⟨u, r, rfl, hu⟩ := split_at_first hx
      obtain ⟨c, t, hct, ht⟩ := split_at_last (List.mem_cons_self (a := x) (l := r))
      rw [hct] at hc hL
      rw [hct]
      rw [List.isChain_append] at hc
      obtain ⟨hcu, hcr, -⟩ := hc
      rw [List.isChain_append] at hcr
      obtain ⟨hcc, hcxt, hlink⟩ := hcr
      have hLu : ∀ j ∈ u, j ∈ x :: L' ∧ Pos j := fun j hj => hL j (List.mem_append_left _ hj)
      have hLt : ∀ j ∈ t, j ∈ x :: L' ∧ Pos j := fun j hj => hL j (by simp [hj])
      have hct' : wordPairs E c ∈ wordPairs E [] :: CR := by
        cases c with
        | nil => exact List.mem_cons_self
        | cons c₀ c' =>
          have hc₀ : c₀ = x := (List.cons.inj hct).1.symm
          subst hc₀
          refine List.mem_cons_of_mem _ (hCR c₀ c' (hL c₀ (by simp)).2
            (fun j' hj' => (hL j' (by simp [hj'])).2) ⟨(isRoute_iff_isChain E c₀ c').mpr hcc, ?_⟩)
          apply hlink
          · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil c₀ c')]
            exact rfl
          · exact rfl
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hopt u hu hLu hcu,
        List.mem_flatMap.mpr ⟨wordPairs E c, hct', List.mem_map.mpr
          ⟨wordPairs E t, hopt t ht hLt hcxt.tail, ?_⟩⟩⟩)
      rw [wordPairs_append, wordPairs_append, show x :: t = [x] ++ t from rfl, wordPairs_append]
    · exact List.mem_append_left _ (hRL w hw (hother w hx hL) hc)

/-- **Proposition "Route flows"(1), from closed routes to routes** (RES-130, being placed in
Paper IV Section 7.9): when the flows of the closed routes whose letters satisfy `Pos` are, up to
renaming, members of a finite list, so are the flows of all the routes whose letters satisfy
`Pos`, provided these letters are those of a finite list `L`. -/
theorem route_flows_cover (E : ι → Term Symbol × Term Symbol) (Pos : ι → Prop) (L : List ι)
    (hL : ∀ j, Pos j → j ∈ L) {M : List (Term Symbol)}
    (hM : ∀ j js, Pos j → (∀ j' ∈ js, Pos j') → IsClosedRoute E j js → ∀ a a',
      FlowOf (pathOfWord E j js) a a' → ∃ G ∈ M, Variant (.pair a a') G) :
    ∃ M' : List (Term Symbol), ∀ j js, Pos j → (∀ j' ∈ js, Pos j') → IsRoute E j js → ∀ a a',
      FlowOf (pathOfWord E j js) a a' → ∃ G ∈ M', Variant (.pair a a') G := by
  let CR : List (Term Symbol → Term Symbol → Prop) :=
    (fun _ _ => False) :: M.map fun G x y => Instance (.pair x y) G
  have hCR : ∀ j js, Pos j → (∀ j' ∈ js, Pos j') → IsClosedRoute E j js →
      wordPairs E (j :: js) ∈ CR := by
    intro j js hj hjs hr
    by_cases he : ∃ x y, (pathOfWord E j js).realizes x y
    · obtain ⟨x, y, hxy⟩ := he
      obtain ⟨a, a', hf⟩ := exists_flowOf_of_realizes hxy
      obtain ⟨G, hG, hv⟩ := hM j js hj hjs hr a a' hf
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨G, hG, ?_⟩)
      funext x y
      exact propext ((instance_iff_of_variant hv).symm.trans (hf x y))
    · have h0 : wordPairs E (j :: js) = fun _ _ => False := by
        funext x y
        exact propext ⟨fun h => he ⟨x, y, h⟩, False.elim⟩
      rw [h0]
      exact List.mem_cons_self
  obtain ⟨RL, hRL⟩ := route_relations E Pos CR hCR L
  have : Nonempty (Term Symbol × Term Symbol) := ⟨(.var 0, .var 0)⟩
  let pick : (Term Symbol → Term Symbol → Prop) → Term Symbol := fun Q =>
    let c := Classical.epsilon fun c : Term Symbol × Term Symbol =>
      ∀ x y, Instance (.pair x y) (.pair c.1 c.2) ↔ Q x y
    .pair c.1 c.2
  refine ⟨RL.map pick, fun j js hj hjs hr a a' hf => ?_⟩
  have hw := hRL (j :: js) (List.cons_ne_nil _ _)
    (fun j' hj' => by
      rcases List.mem_cons.mp hj' with rfl | h'
      · exact ⟨hL _ hj, hj⟩
      · exact ⟨hL _ (hjs j' h'), hjs j' h'⟩)
    ((isRoute_iff_isChain E j js).mp hr)
  have hc := Classical.epsilon_spec (p := fun c : Term Symbol × Term Symbol =>
    ∀ x y, Instance (.pair x y) (.pair c.1 c.2) ↔ wordPairs E (j :: js) x y) ⟨(a, a'), hf⟩
  exact ⟨pick (wordPairs E (j :: js)), List.mem_map_of_mem hw,
    variant_of_instances fun x y => (hf x y).trans (hc x y).symm⟩

end GradedFlows
end Contraction
