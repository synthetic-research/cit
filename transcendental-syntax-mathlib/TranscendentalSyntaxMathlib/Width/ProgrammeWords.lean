import TranscendentalSyntaxMathlib.Width.CertificateEquivalence
import TranscendentalSyntaxMathlib.Width.ClosingRotation

/-!
# Words of a programme

The words and routes of a one-symbol programme, being placed in Paper IV (Resources) Section 7.9
("Two positions per index") before Proposition "Route flows", read as paths, with flows and
principal products as in Definition 2.4 (RES-005) of Paper IV at main 1bc4e5e9: a start on
Theorem "Shift-graded clauses" (RES-139), being placed in the same section. In a one-symbol
programme each index `j` has the flow `E_j = [t_j, t'_j]` from its negative position to its
positive one; the symbol is left out, as in the other modules of `Width/`.

* **Words as paths** (`pathOfWord`). The word `j_1 ⋯ j_n`, `n ≥ 1`, is the path
  `E_{j_1}, …, E_{j_n}`, and the path of `w w'` is that of `w` followed by that of `w'`
  (`pathOfWord_append`). The flow of a word is a flow of its path (`FlowOf`); it is defined exactly
  when the principal product of `E_{j_1}, …, E_{j_n}`, renamed apart, is (`exists_flowOf_iff`).
* **The flows of the words form a semigroup** (`realizes_appendPath_of_flowOf`,
  `flowOf_appendPath_iff`): the flow of `w w'` is the principal product of the flows of `w` and
  of `w'`, and it is defined exactly when that product is.
* **Routes** (`Partners`, `IsRoute`, `IsClosedRoute`). The positive position of `j` is a partner
  of the negative position of `j'` when `t'_j` and `t_{j'}`, renamed apart, unify; a word is a
  route when each index is followed by a partner, and a closed route when, moreover, the last
  index is followed by the first. A word that realizes some pair, in particular one whose flow is
  defined, is a route (`isRoute_of_realizes`); one whose flow is defined and closes is a closed
  route (`isClosedRoute_of_flowCloses`); and when every positive position is a partner of every
  negative one, every word is a closed route (`isClosedRoute_of_partners`).
* **Closing** (`flowCloses_iff_solvable`): the equations of a path with fresh scopes together
  with the link from its last instance to its first are solvable exactly when its flow is defined
  and closes, the sentence of Section 7.9 on the matching of a closed route, here without
  staged unification. Closing depends only on the cyclic word: the flow of `w w'` is defined and
  closes exactly when that of `w' w` is (`flowCloses_pathOfWord_comm`).
* **Words and products** (`coversWords_iff`): when the flows `E_j` are, up to the order and
  repetitions, the members of a list `A`, the flows of the words are finitely many, up to
  renaming, exactly when the products over `A` are (`CoversWords`, `CoversProducts`). So
  Proposition "Disjoint flows" (RES-142) and its certificate apply to the words of a programme
  (`certificate_iff_words`).

The core has its own reading of words and of the matchings of two-literal clauses:
`ResourceScanner.wordPath`, with each flow renamed by `slot`, and `ResourceInteraction.readPath`,
the path of an ordered connected matching, with the same solutions when the matching is not a
cycle (`ResourceInteraction.read_solves_iff`). `pathOfWord` keeps the flows as they are, since the
relation of a path does not depend on the names of its variables.

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`realizes`, `realizes_of_solves` and `solves_of_realizes`; `FiniteUnification.Principal`,
`Solves`, `solves_cons_iff`; `GroundBasis.Instance`, `Variant`, `Instance.refl`;
`Term.subst_pair`, `Term.pair.inj`. From this package: `Width/DisjointFlows.lean` (`appendPath`,
`realizes_appendPath`, `variant_trans`), `Width/DisjointProducts.lean` (`TakenFrom`,
`realizes_one_iff`), `Width/RenamingApart.lean` (`Renamed`, `apartFrom`, `renamed_apartFrom`,
`freshScopes_apartFrom`, `realizes_of_renamed`, `realizes_cons_iff`, `principal_of_realizes`),
`Width/DisjointCertificate.lean` (`CoversProducts`, `ProductOver`, `OneFlow`),
`Width/SharedValues.lean` (`FlowOf`, `pathOf`, `flowOf_product`, `variant_of_flowOf`,
`realizes_of_flowOf`, `instance_first`, `instance_last`), `Width/ClosingRotation.lean`
(`FlowCloses`, `flowCloses_iff`, `flowCloses_appendPath_comm`) and
`Width/CertificateEquivalence.lean` (`takenFrom_renamed`, `CertificatePrime`,
`certificate_iff`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure FiniteUnification GroundBasis

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Words as paths -/

/-- **The path of a word** `j :: js` of a one-symbol programme with the flows `E`: the flows of
its indices, in order, as they are. Renaming them apart (`apartFrom`) changes no pair that the
path realizes. -/
def pathOfWord (E : ι → Term Symbol × Term Symbol) (j : ι) (js : List ι) : Path Symbol :=
  pathOf (E j) (js.map E)

theorem pathOf_append (L : Term Symbol × Term Symbol) :
    ∀ (K : Term Symbol × Term Symbol) (Ks Ls : List (Term Symbol × Term Symbol)),
      pathOf K (Ks ++ L :: Ls) = appendPath (pathOf K Ks) (pathOf L Ls)
  | _, [], _ => rfl
  | K, K' :: Ks, Ls => by
    show Path.cons K.1 K.2 (pathOf K' (Ks ++ L :: Ls)) = _
    rw [pathOf_append L K' Ks Ls]
    rfl

/-- The path of the word `w w'` is that of `w` followed by that of `w'`. -/
theorem pathOfWord_append (E : ι → Term Symbol × Term Symbol) (j : ι) (js : List ι) (j' : ι)
    (js' : List ι) :
    pathOfWord E j (js ++ j' :: js') = appendPath (pathOfWord E j js) (pathOfWord E j' js') := by
  unfold pathOfWord
  rw [List.map_append, List.map_cons]
  exact pathOf_append _ _ _ _

theorem first_pathOfWord (E : ι → Term Symbol × Term Symbol) (j : ι) :
    ∀ js : List ι, (pathOfWord E j js).first = (E j).1
  | [] => rfl
  | _ :: _ => rfl

theorem last_pathOfWord (E : ι → Term Symbol × Term Symbol) :
    ∀ (j : ι) (js : List ι),
      (pathOfWord E j js).last = (E ((j :: js).getLast (List.cons_ne_nil j js))).2
  | _, [] => rfl
  | _, j' :: js => last_pathOfWord E j' js

/-! ## The flows of the words form a semigroup -/

/-- **The flow of a path followed by a path is the principal product of their flows**: if
`[a, b]` is a flow of `p` and `[c, d]` one of `q`, the path `p` followed by `q` realizes what the
path `[a, b], [c, d]` realizes. -/
theorem realizes_appendPath_of_flowOf {p q : Path Symbol} {a b c d : Term Symbol}
    (hp : FlowOf p a b) (hq : FlowOf q c d) (x y : Term Symbol) :
    (appendPath p q).realizes x y ↔ (pathOf (a, b) [(c, d)]).realizes x y := by
  rw [realizes_appendPath]
  show _ ↔ (Path.cons a b (.one c d)).realizes x y
  rw [realizes_cons_iff]
  exact exists_congr fun z =>
    and_congr (hp x z).symm ((hq z y).symm.trans (realizes_one_iff c d z y).symm)

/-- **The flows of the words form a semigroup**: the flow of `w w'` is the principal product of
the flows of `w` and `w'`, and it is defined exactly when that product is. -/
theorem flowOf_appendPath_iff {p q : Path Symbol} {a b c d : Term Symbol} (hp : FlowOf p a b)
    (hq : FlowOf q c d) (e f : Term Symbol) :
    FlowOf (appendPath p q) e f ↔ FlowOf (pathOf (a, b) [(c, d)]) e f :=
  forall_congr' fun x => forall_congr' fun y =>
    iff_congr Iff.rfl (realizes_appendPath_of_flowOf hp hq x y)

/-! ## Routes -/

/-- The positive position of the index `j` is a **partner** of the negative position of `j'`:
the right argument of `E_j` and the left argument of `E_{j'}`, renamed apart, unify, that is,
they have a common instance. -/
def Partners (E : ι → Term Symbol × Term Symbol) (j j' : ι) : Prop :=
  ∃ x : Term Symbol, Instance x (E j).2 ∧ Instance x (E j').1

/-- A word is a **route** when each of its indices is followed by a partner. -/
def IsRoute (E : ι → Term Symbol × Term Symbol) : ι → List ι → Prop
  | _, [] => True
  | j, j' :: js => Partners E j j' ∧ IsRoute E j' js

/-- A route is **closed** when its last index is also followed by its first. -/
def IsClosedRoute (E : ι → Term Symbol × Term Symbol) (j : ι) (js : List ι) : Prop :=
  IsRoute E j js ∧ Partners E ((j :: js).getLast (List.cons_ne_nil j js)) j

theorem instance_right {x z a b : Term Symbol} (h : Instance (.pair x z) (.pair a b)) :
    Instance z b := by
  obtain ⟨ρ, hρ⟩ := h
  rw [Term.subst_pair] at hρ
  exact ⟨ρ, (Term.pair.inj hρ).2⟩

/-- **A word that realizes some pair is a route**; in particular a word whose flow is defined. -/
theorem isRoute_of_realizes (E : ι → Term Symbol × Term Symbol) :
    ∀ (j : ι) (js : List ι) (x y : Term Symbol), (pathOfWord E j js).realizes x y → IsRoute E j js
  | _, [], _, _, _ => trivial
  | j, j' :: js, x, y, h => by
    change (Path.cons (E j).1 (E j).2 (pathOfWord E j' js)).realizes x y at h
    rw [realizes_cons_iff] at h
    obtain ⟨z, hz, hzy⟩ := h
    have hz' := instance_first hzy
    rw [first_pathOfWord] at hz'
    exact ⟨⟨z, instance_right hz, hz'⟩, isRoute_of_realizes E j' js z y hzy⟩

/-- **A word whose flow is defined and closes is a closed route.** -/
theorem isClosedRoute_of_flowCloses (E : ι → Term Symbol × Term Symbol) (j : ι) (js : List ι)
    (h : FlowCloses (pathOfWord E j js)) : IsClosedRoute E j js := by
  obtain ⟨z, hz⟩ := (flowCloses_iff _).mp h
  have h₁ := instance_first hz
  have h₂ := instance_last hz
  rw [first_pathOfWord] at h₁
  rw [last_pathOfWord] at h₂
  exact ⟨isRoute_of_realizes E j js z z hz, z, h₂, h₁⟩

/-- **When every positive position is a partner of every negative one, every word is a closed
route** (being placed in Paper IV Section 7.9, before Proposition "Route flows"). -/
theorem isClosedRoute_of_partners {E : ι → Term Symbol × Term Symbol}
    (h : ∀ j j', Partners E j j') (j : ι) (js : List ι) : IsClosedRoute E j js := by
  refine ⟨?_, h _ _⟩
  induction js generalizing j with
  | nil => trivial
  | cons j' js ih => exact ⟨h j j', ih j'⟩

/-! ## Closing -/

/-- **Closing a route** (being placed in Paper IV (Resources) Section 7.9, before Proposition
"Route flows": "The matching of a closed route adds to its path the link from the last instance
to the first ... it is solvable exactly when `E_ρ` is defined and closes"). For a path with fresh
scopes, its equations together with the equation of the link from its last instance to its first
are solvable exactly when the flow of the path is defined and closes. -/
theorem flowCloses_iff_solvable {p : Path Symbol} (hs : p.freshScopes) :
    FlowCloses p ↔ ∃ σ : Nat → Term Symbol, Solves ((p.last, p.first) :: p.equations) σ := by
  rw [flowCloses_iff]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨σ, hσ, h₁, h₂⟩ := p.solves_of_realizes hs hz
    exact ⟨σ, (solves_cons_iff _ _ _ σ).mpr ⟨h₂.trans h₁.symm, hσ⟩⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨he, hσ⟩ := (solves_cons_iff _ _ _ σ).mp hσ
    have h := p.realizes_of_solves σ hσ
    rw [he] at h
    exact ⟨_, h⟩

/-- **Closing depends only on the cyclic word**: the flow of `w w'` is defined and closes exactly
when that of `w' w` is. -/
theorem flowCloses_pathOfWord_comm (E : ι → Term Symbol × Term Symbol) (j : ι) (js : List ι)
    (j' : ι) (js' : List ι) :
    FlowCloses (pathOfWord E j (js ++ j' :: js')) ↔ FlowCloses (pathOfWord E j' (js' ++ j :: js)) := by
  rw [pathOfWord_append, pathOfWord_append]
  exact flowCloses_appendPath_comm _ _

/-! ## Words and products -/

/-- The flows of the words of the programme with the flows `E` are, up to renaming, members of
the list `M`. -/
def CoversWords (E : ι → Term Symbol × Term Symbol) (M : List (Term Symbol)) : Prop :=
  ∀ (j : ι) (js : List ι) (a b : Term Symbol), FlowOf (pathOfWord E j js) a b →
    ∃ G ∈ M, Variant (.pair a b) G

theorem takenFrom_pathOfWord {E : ι → Term Symbol × Term Symbol}
    {A : List (Term Symbol × Term Symbol)} (hEA : ∀ i, E i ∈ A) :
    ∀ (j : ι) (js : List ι), TakenFrom A (pathOfWord E j js)
  | j, [] => ⟨E j, hEA j, Instance.refl _, Instance.refl _⟩
  | j, j' :: js => ⟨⟨E j, hEA j, Instance.refl _, Instance.refl _⟩, takenFrom_pathOfWord hEA j' js⟩

/-- A path taken from the list `A` of the flows of the indices is a word, renamed flow by flow. -/
theorem exists_word {E : ι → Term Symbol × Term Symbol} {A : List (Term Symbol × Term Symbol)}
    (hAE : ∀ k ∈ A, ∃ i, E i = k) :
    ∀ {p : Path Symbol}, TakenFrom A p → ∃ (j : ι) (js : List ι), Renamed (pathOfWord E j js) p
  | .one a b, hp => by
    obtain ⟨k, hk, hv⟩ := hp
    obtain ⟨i, rfl⟩ := hAE k hk
    exact ⟨i, [], hv⟩
  | .cons a b p, hp => by
    obtain ⟨⟨k, hk, hv⟩, hp⟩ := hp
    obtain ⟨i, rfl⟩ := hAE k hk
    obtain ⟨j, js, h⟩ := exists_word hAE hp
    exact ⟨i, j :: js, hv, h⟩

/-- **The flows of the words are the products over the flows of the indices**: when the flows
`E_j` are, up to the order and repetitions, the members of the list `A`, a list `M` covers the
flows of the words, up to renaming, exactly when it covers the products over `A`. So the flows of
the words are finitely many exactly when the products over `A` are, and Proposition
"Disjoint flows" (RES-142, being placed in Paper IV Section 7.9) applies to words. -/
theorem coversWords_iff {E : ι → Term Symbol × Term Symbol} {A : List (Term Symbol × Term Symbol)}
    (hEA : ∀ i, E i ∈ A) (hAE : ∀ k ∈ A, ∃ i, E i = k) (M : List (Term Symbol)) :
    CoversWords E M ↔ CoversProducts A M := by
  constructor
  · intro h p hs hp μ hμ
    obtain ⟨j, js, hr⟩ := exists_word hAE hp
    exact h j js _ _ (flowOf_product hs (fun x y => (realizes_of_renamed hr x y).symm) hμ)
  · intro h j js a b hf
    have hs := freshScopes_apartFrom (pathOfWord E j js) 0
    have hq : TakenFrom A (apartFrom 0 (pathOfWord E j js)) :=
      takenFrom_renamed (renamed_apartFrom _ 0) (takenFrom_pathOfWord hEA j js)
    have hr : ∀ x y, (apartFrom 0 (pathOfWord E j js)).realizes x y ↔
        (pathOfWord E j js).realizes x y :=
      fun x y => (realizes_of_renamed (renamed_apartFrom _ 0) x y).symm
    obtain ⟨μ, hμ⟩ := principal_of_realizes hs ((hr a b).mpr (realizes_of_flowOf hf))
    obtain ⟨G, hG, hv⟩ := h _ hs hq μ hμ
    exact ⟨G, hG, variant_trans (variant_of_flowOf hf (flowOf_product hs hr hμ)) hv⟩

/-- **The certificate for the words of a programme** (Proposition "Disjoint flows"(3′), RES-142,
being placed in Paper IV Section 7.9, with `certificate_iff`): let the flows `E_j` be, up to the
order and repetitions, `g` and the members of `B`, where the products over `B` are finitely many,
up to renaming. The flows of the words are finitely many, up to renaming, exactly when, for some
`N ≥ 1`, every principal product of `g, G_1, g, …, G_{N-1}, g`, each `G_i` a product over `B` or
left out, is undefined, disjoint, or, up to renaming, a product over `g :: B` of a path with fewer
than `N` flows outside `B`. -/
theorem certificate_iff_words {E : ι → Term Symbol × Term Symbol}
    {g : Term Symbol × Term Symbol} {B : List (Term Symbol × Term Symbol)}
    (hEA : ∀ i, E i ∈ g :: B) (hAE : ∀ k ∈ g :: B, ∃ i, E i = k)
    (hB : ∃ L : List (Term Symbol), CoversProducts B L) :
    (∃ M : List (Term Symbol), CoversWords E M) ↔
      ∃ N : Nat, 1 ≤ N ∧ CertificatePrime g B (OneFlow (ProductOver B)) N := by
  rw [← certificate_iff g B hB]
  exact exists_congr fun M => coversWords_iff hEA hAE M

end GradedFlows
end Contraction
