import TranscendentalSyntaxMathlib.Width.SharedValues

/-!
# Closing, rotated

Lemma "Shared values"(2) (RES-141), being placed in Paper IV (Resources) Section 7.9 ("Two
positions per index"), with Definition 2.4 (RES-005) of Paper IV at main 1bc4e5e9. Let
`g = [t, t']` be a flow, `t'` a `k`-tuple, `X` a term that holds the common variables of `t` and
`t'` (the lemma's tuple `x̄`), `K_e` the shared-value flows and `C_k` the rotation of `k`-tuples.
For `e ≡ a + b` modulo `k`, the flow `C_k^a F C_k^b`, for the flow `F` of a word of part (1) with
the product `A`, closes exactly when the principal product `A K_e` is defined and closes
(`shared_values_closes`); and `C_k^a g C_k^b` closes exactly when `K_e` is defined and closes
(`shared_values_closes_one`).

* **Closing.** Section 7.9 says that a flow `[u, u']` *closes* when the equation `u ≐ u'`, with the
  variables shared as they are, has a unifier (`Closes`). This is the relation of the flow meeting
  the diagonal (`closes_iff_diagonal`). So the flow of a path is defined and closes
  (`FlowCloses`) exactly when the path realizes a pair `(z, z)` (`flowCloses_iff`): no flow needs
  computing.
* **Closing is invariant under cyclic rotation** (`diagonal_appendPath_comm`,
  `diagonal_withFront_comm`): `q` followed by `r` realizes some `(z, z)` exactly when `r`
  followed by `q` does.
* **The rotations go to the end** (`diagonal_rotations`): on a path whose right sides are
  `k`-tuples, `C_k^a p C_k^b` closes exactly when `p C_k^e` does, for `e ≡ a + b` modulo `k`.
* **The halves of `g`** (`diagonal_flowWord`, `diagonal_flow`): with `π = [t, X]` and
  `π' = [X, t']`, the word `π A π'` followed by `c` closes exactly when `A π' c π` does, as
  `π' c π` is the part across `c`; for `c = C_k^e` that part is the path of `K_e`
  (`realizes_sharedPart_rotation`).

The bounds `0 ≤ a, b < k` and the hypothesis that `t` is a `k`-tuple are not used: `a`, `b` and
`e` are any numbers with `(a + b) % k = e % k`.

Uses, from the core: `ResourcePath.Path` with `last` and `realizes`; `GroundBasis.Instance`,
`Variant`; `Term.subst`, `Term.subst_pair`, `Term.pair.inj`. From Lean's library and Mathlib:
`List.rotate_rotate`, `List.rotate_mod`, `List.rotate_zero`, `List.length_rotate`,
`List.length_map`, `List.Forall₂`. From this package:
`Width/DisjointFlows.lean` (`appendPath`, `realizes_appendPath`, `last_appendPath`, `withFront`,
`withBack`), `Width/DisjointProducts.lean` (`realizes_one_iff`), `Width/RenamingApart.lean`
(`realizes_cons_iff`), `Width/DisjointCertificate.lean` (`optRealizes`, `realizes_withFront`,
`realizes_withBack`) and `Width/SharedValues.lean` (`FlowOf`, `exists_flowOf_of_realizes`,
`instance_last`, `split_at_shared`, `flowWord`, `sharedPart`, `sharedWord`, `realizes_flowWord`,
`pathOf`, `tuple`, `subst_tuple`, `tuple_injective`, `rotationPower`, `realizes_rotationPath`,
`sharedValuePath`, `realizes_sharedPart_rotation`, `SharedValueFlow`, `rotationWord`,
`flowOf_parts_of_shared`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure FiniteUnification GroundBasis

universe u
variable {Symbol : Type u}

/-! ## Closing -/

/-- **A flow closes** (being placed in Paper IV (Resources) Section 7.9, before Proposition
"Route flows"): the flow `[u, u']` closes when the equation `u ≐ u'`, with the variables shared as
they are, has a unifier. -/
def Closes (u u' : Term Symbol) : Prop :=
  ∃ σ : Nat → Term Symbol, u.subst σ = u'.subst σ

/-- **A flow closes exactly when its relation meets the diagonal**: when some pair `(z, z)` is an
instance of it. -/
theorem closes_iff_diagonal (u u' : Term Symbol) :
    Closes u u' ↔ ∃ z, Instance (.pair z z) (.pair u u') := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨u.subst σ, σ, by rw [Term.subst_pair, hσ]⟩
  · rintro ⟨z, σ, hσ⟩
    rw [Term.subst_pair] at hσ
    obtain ⟨h₁, h₂⟩ := Term.pair.inj hσ
    exact ⟨σ, h₁.trans h₂.symm⟩

/-- Renamed flows close together. -/
theorem closes_of_variant {u u' w w' : Term Symbol} (h : Variant (.pair u u') (.pair w w'))
    (hc : Closes u u') : Closes w w' := by
  rw [closes_iff_diagonal] at hc ⊢
  obtain ⟨z, hz⟩ := hc
  exact ⟨z, hz.trans h.1⟩

/-- A flow of a path closes exactly when the path realizes a pair `(z, z)`. -/
theorem closes_iff_of_flowOf {p : Path Symbol} {a b : Term Symbol} (h : FlowOf p a b) :
    Closes a b ↔ ∃ z, p.realizes z z := by
  rw [closes_iff_diagonal]
  exact exists_congr fun z => h z z

/-- The flow of the path `p` is defined and closes. -/
def FlowCloses (p : Path Symbol) : Prop :=
  ∃ a b : Term Symbol, FlowOf p a b ∧ Closes a b

/-- **The flow of a path is defined and closes exactly when the relation of the path meets the
diagonal.** -/
theorem flowCloses_iff (p : Path Symbol) : FlowCloses p ↔ ∃ z, p.realizes z z := by
  constructor
  · rintro ⟨a, b, h, hc⟩
    exact (closes_iff_of_flowOf h).mp hc
  · rintro ⟨z, hz⟩
    obtain ⟨a, b, h⟩ := exists_flowOf_of_realizes hz
    exact ⟨a, b, h, (closes_iff_of_flowOf h).mpr ⟨z, hz⟩⟩

/-- Paths that realize the same pairs close together. -/
theorem flowCloses_congr {p q : Path Symbol} (h : ∀ x y, p.realizes x y ↔ q.realizes x y) :
    FlowCloses p ↔ FlowCloses q := by
  rw [flowCloses_iff, flowCloses_iff]
  exact exists_congr fun z => h z z

/-! ## Closing is invariant under cyclic rotation -/

/-- **Closing is invariant under cyclic rotation**: `q` followed by `r` realizes a pair `(z, z)`
exactly when `r` followed by `q` does. -/
theorem diagonal_appendPath_comm (q r : Path Symbol) :
    (∃ z, (appendPath q r).realizes z z) ↔ ∃ z, (appendPath r q).realizes z z := by
  simp only [realizes_appendPath]
  exact ⟨fun ⟨z, w, h₁, h₂⟩ => ⟨w, z, h₂, h₁⟩, fun ⟨z, w, h₁, h₂⟩ => ⟨w, z, h₂, h₁⟩⟩

/-- Closing is invariant under cyclic rotation, with a part that may be left out. -/
theorem diagonal_withFront_comm (X : Option (Path Symbol)) (r : Path Symbol) :
    (∃ z, (withFront X r).realizes z z) ↔ ∃ z, (withBack r X).realizes z z := by
  simp only [realizes_withFront, realizes_withBack]
  exact ⟨fun ⟨z, w, h₁, h₂⟩ => ⟨w, z, h₂, h₁⟩, fun ⟨z, w, h₁, h₂⟩ => ⟨w, z, h₂, h₁⟩⟩

/-- **The flow of `q` followed by `r` closes exactly when that of `r` followed by `q` does.** -/
theorem flowCloses_appendPath_comm (q r : Path Symbol) :
    FlowCloses (appendPath q r) ↔ FlowCloses (appendPath r q) := by
  rw [flowCloses_iff, flowCloses_iff]
  exact diagonal_appendPath_comm q r

/-! ## The rotations go to the end -/

/-- `C_k^e` on a `k`-tuple moves its slots by `e`. -/
theorem optRealizes_rotationPower (nil : Symbol) (L : List (Term Symbol)) (e : Nat)
    (y : Term Symbol) :
    optRealizes (rotationPower nil L.length e) (tuple nil L) y ↔ y = tuple nil (L.rotate e) := by
  cases e with
  | zero =>
    rw [List.rotate_zero]
    exact eq_comm
  | succ e =>
    change (rotationPath nil L.length e).realizes (tuple nil L) y ↔ _
    rw [realizes_rotationPath]
    constructor
    · rintro ⟨l, -, hl, rfl⟩
      obtain rfl := tuple_injective nil hl
      rfl
    · rintro rfl
      exact ⟨L, rfl, rfl, rfl⟩

/-- **The rotations go to the end.** On a path whose right sides are `k`-tuples, `C_k^a p C_k^b`
realizes a pair `(z, z)` exactly when `p C_k^e` does, for `e ≡ a + b` modulo `k`. -/
theorem diagonal_rotations (nil : Symbol) (k : Nat) {p : Path Symbol}
    (hp : ∀ x y, p.realizes x y → ∃ L : List (Term Symbol), L.length = k ∧ y = tuple nil L)
    {a b e : Nat} (he : (a + b) % k = e % k) :
    (∃ z, (withFront (rotationPower nil k a) (withBack p (rotationPower nil k b))).realizes z z) ↔
      ∃ z, (withBack p (rotationPower nil k e)).realizes z z := by
  simp only [realizes_withFront, realizes_withBack]
  -- on a `k`-tuple, `b` rotations and then `a` move the slots by `e`
  have hrot : ∀ L : List (Term Symbol), L.length = k →
      (L.rotate b).rotate a = L.rotate e := by
    intro L hL
    rw [List.rotate_rotate, ← List.rotate_mod L (b + a), ← List.rotate_mod L e, hL,
      Nat.add_comm b a, he]
  constructor
  · rintro ⟨z, w, hzw, v, hwv, hvz⟩
    obtain ⟨L, hL, rfl⟩ := hp w v hwv
    subst hL
    rw [optRealizes_rotationPower] at hvz
    subst hvz
    have hza := hzw
    rw [← List.length_rotate L b, optRealizes_rotationPower] at hza
    refine ⟨w, tuple nil L, hwv, ?_⟩
    rw [optRealizes_rotationPower, hza, hrot L rfl]
  · rintro ⟨z, v, hzv, hvz⟩
    obtain ⟨L, hL, rfl⟩ := hp z v hzv
    subst hL
    rw [optRealizes_rotationPower] at hvz
    subst hvz
    refine ⟨tuple nil (L.rotate b), tuple nil (L.rotate e), ?_, tuple nil L, hzv, ?_⟩
    · have h := (optRealizes_rotationPower nil (L.rotate b) a (tuple nil (L.rotate e))).mpr
        (by rw [hrot L rfl])
      rw [List.length_rotate] at h
      exact h
    · rw [optRealizes_rotationPower]

/-! ## The halves of `g` -/

theorem last_flowWord (t t' : Term Symbol) :
    ∀ cs : List (Option (Path Symbol)), (flowWord t t' cs).last = t'
  | [] => rfl
  | none :: cs => last_flowWord t t' cs
  | some q :: cs => (last_appendPath q _).trans (last_flowWord t t' cs)

/-- The right sides of a `k`-tuple flow `[s, (s'_1, …, s'_k)]` followed by nothing are
`k`-tuples. -/
theorem tuple_of_instance (nil : Symbol) (l' : List (Term Symbol)) {y : Term Symbol}
    (h : Instance y (tuple nil l')) : ∃ L : List (Term Symbol), L.length = l'.length ∧ y = tuple nil L := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨l'.map (·.subst σ), List.length_map _, by rw [← hσ, subst_tuple]⟩

/-- **The halves of `g`, for a word followed by a path.** When `X` holds every common variable of
`t` and `t'`, the word `g c_1 g ⋯ c_(n-1) g` followed by `d` realizes a pair `(z, z)` exactly when
its parts `π' c_1 π ⋯ π' c_(n-1) π`, followed by the part `π' d π`, realize a pair `(u, u)`: with
`π = [t, X]` and `π' = [X, t']`, the word is `π A π'`, and `π A π' d` closes exactly when
`A π' d π` does. -/
theorem diagonal_flowWord {t t' X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v t' → ¬ Term.Absent v X)
    (c : Option (Path Symbol)) (cs : List (Option (Path Symbol))) (d : Option (Path Symbol)) :
    (∃ z, (withBack (flowWord t t' (c :: cs)) d).realizes z z) ↔
      ∃ u, (appendPath (sharedWord t t' X c cs) (sharedPart t t' X d)).realizes u u := by
  simp only [realizes_withBack, realizes_flowWord hX cs c, realizes_appendPath, sharedPart,
    realizes_cons_iff, realizes_withFront, realizes_one_iff]
  constructor
  · rintro ⟨z, y, ⟨u, v, hzu, huv, hvy⟩, hyz⟩
    exact ⟨u, v, huv, y, hvy, z, hyz, hzu⟩
  · rintro ⟨u, v, huv, y, hvy, z, hyz, hzu⟩
    exact ⟨z, y, ⟨u, v, hzu, huv, hvy⟩, hyz⟩

/-- **The halves of `g`, for `g` followed by a path.** When `X` holds every common variable of `t`
and `t'`, the flow `[t, t']` followed by `d` realizes a pair `(z, z)` exactly when the part
`π' d π` realizes a pair `(u, u)`. -/
theorem diagonal_flow {t t' X : Term Symbol}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v t' → ¬ Term.Absent v X)
    (d : Option (Path Symbol)) :
    (∃ z, (withBack (.one t t') d).realizes z z) ↔ ∃ u, (sharedPart t t' X d).realizes u u := by
  simp only [realizes_withBack, sharedPart, realizes_cons_iff, realizes_withFront,
    realizes_one_iff, split_at_shared hX]
  constructor
  · rintro ⟨z, y, ⟨u, hzu, huy⟩, hyz⟩
    exact ⟨u, y, huy, z, hyz, hzu⟩
  · rintro ⟨u, y, huy, z, hyz, hzu⟩
    exact ⟨z, y, ⟨u, hzu, huy⟩, hyz⟩

/-! ## Lemma "Shared values"(2) -/

/-- The pairs of `[a, b]` followed by `d`, for a flow `[a, b]` of `p`, are those of `p` followed by
`d`. -/
theorem realizes_withBack_flowOf {p : Path Symbol} {a b : Term Symbol} (h : FlowOf p a b)
    (d : Option (Path Symbol)) (x y : Term Symbol) :
    (withBack (.one a b) d).realizes x y ↔ (withBack p d).realizes x y := by
  rw [realizes_withBack, realizes_withBack]
  exact exists_congr fun z => and_congr_left fun _ => (realizes_one_iff a b x z).trans (h x z)

/-- **Lemma "Shared values"(2), for the words of part (1)** (RES-141, being placed in Paper IV
(Resources) Section 7.9, "Two positions per index"). Let `F` be the flow of the word
`g C_k^(e_1) g ⋯ C_k^(e_(n-1)) g` of `g + C_k`, `n ≥ 2`, and `A` the principal product of the
shared-value flows `K_(e_1), …, K_(e_(n-1))`. For `e ≡ a + b` modulo `k`, the flow
`C_k^a F C_k^b` is defined and closes exactly when `K_e` and the principal product `A K_e` are
defined and `A K_e` closes. Here `X` holds every common variable of `t` and `t'`; the bounds
`a, b < k` and a `k`-tuple `t` are not needed. -/
theorem shared_values_closes (nil : Symbol) {t X : Term Symbol} {l' : List (Term Symbol)}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    {e₁ : Nat} {es : List Nat} {K : Term Symbol × Term Symbol}
    {Ks : List (Term Symbol × Term Symbol)}
    (hK : List.Forall₂ (SharedValueFlow nil t X l') (e₁ :: es) (K :: Ks))
    {A : Term Symbol × Term Symbol} (hA : FlowOf (pathOf K Ks) A.1 A.2)
    {f f' : Term Symbol} (hF : FlowOf (rotationWord nil t l' (e₁ :: es)) f f')
    {a b e : Nat} (he : (a + b) % l'.length = e % l'.length) :
    FlowCloses (withFront (rotationPower nil l'.length a)
        (withBack (.one f f') (rotationPower nil l'.length b))) ↔
      ∃ Ke : Term Symbol × Term Symbol, SharedValueFlow nil t X l' e Ke ∧
        FlowCloses (pathOf A [Ke]) := by
  -- the parts of the word realize the pairs of `A`
  have hA' := (flowOf_parts_of_shared nil hK A.1 A.2).mp hA
  -- the right sides of `F` are `k`-tuples
  have hp : ∀ x y, (Path.one f f').realizes x y →
      ∃ L : List (Term Symbol), L.length = l'.length ∧ y = tuple nil L := by
    intro x y hxy
    have hw := instance_last ((hF x y).mp ((realizes_one_iff f f' x y).mp hxy))
    rw [rotationWord, last_flowWord] at hw
    exact tuple_of_instance nil l' hw
  rw [flowCloses_iff, diagonal_rotations nil l'.length hp he]
  have hw : (∃ z, (withBack (.one f f') (rotationPower nil l'.length e)).realizes z z) ↔
      ∃ z, (withBack (rotationWord nil t l' (e₁ :: es)) (rotationPower nil l'.length e)).realizes
        z z :=
    exists_congr fun z => realizes_withBack_flowOf hF _ z z
  rw [hw, rotationWord, List.map_cons, diagonal_flowWord hX]
  simp only [realizes_appendPath]
  constructor
  · rintro ⟨u, v, huv, hvu⟩
    rw [realizes_sharedPart_rotation] at hvu
    obtain ⟨κ, κ', hκ⟩ := exists_flowOf_of_realizes hvu
    refine ⟨(κ, κ'), hκ, (flowCloses_iff _).mpr ⟨u, ?_⟩⟩
    show (Path.cons A.1 A.2 (.one κ κ')).realizes u u
    rw [realizes_cons_iff]
    exact ⟨v, (hA' u v).mpr huv, (realizes_one_iff κ κ' v u).mpr ((hκ v u).mpr hvu)⟩
  · rintro ⟨Ke, hKe, hc⟩
    obtain ⟨u, hu⟩ := (flowCloses_iff _).mp hc
    change (Path.cons A.1 A.2 (.one Ke.1 Ke.2)).realizes u u at hu
    rw [realizes_cons_iff] at hu
    obtain ⟨v, huv, hvu⟩ := hu
    refine ⟨u, v, (hA' u v).mp huv, ?_⟩
    rw [realizes_sharedPart_rotation]
    exact (hKe v u).mp ((realizes_one_iff _ _ v u).mp hvu)

/-- **Lemma "Shared values"(2), for `g`** (RES-141, being placed in Paper IV (Resources) Section
7.9, "Two positions per index"). For `e ≡ a + b` modulo `k`, the flow `C_k^a g C_k^b` is defined
and closes exactly when the shared-value flow `K_e` is defined and closes. Here `X` holds every
common variable of `t` and `t'`; the bounds `a, b < k` and a `k`-tuple `t` are not needed. -/
theorem shared_values_closes_one (nil : Symbol) {t X : Term Symbol} {l' : List (Term Symbol)}
    (hX : ∀ v, ¬ Term.Absent v t → ¬ Term.Absent v (tuple nil l') → ¬ Term.Absent v X)
    {a b e : Nat} (he : (a + b) % l'.length = e % l'.length) :
    FlowCloses (withFront (rotationPower nil l'.length a)
        (withBack (.one t (tuple nil l')) (rotationPower nil l'.length b))) ↔
      ∃ Ke : Term Symbol × Term Symbol, SharedValueFlow nil t X l' e Ke ∧ Closes Ke.1 Ke.2 := by
  have hp : ∀ x y, (Path.one t (tuple nil l')).realizes x y →
      ∃ L : List (Term Symbol), L.length = l'.length ∧ y = tuple nil L := by
    intro x y hxy
    exact tuple_of_instance nil l' (instance_last hxy)
  rw [flowCloses_iff, diagonal_rotations nil l'.length hp he, diagonal_flow hX]
  constructor
  · rintro ⟨u, hu⟩
    rw [realizes_sharedPart_rotation] at hu
    obtain ⟨κ, κ', hκ⟩ := exists_flowOf_of_realizes hu
    exact ⟨(κ, κ'), hκ, (closes_iff_of_flowOf hκ).mpr ⟨u, hu⟩⟩
  · rintro ⟨Ke, hKe, hc⟩
    obtain ⟨u, hu⟩ := (closes_iff_of_flowOf hKe).mp hc
    exact ⟨u, (realizes_sharedPart_rotation nil t X l' e u u).mpr hu⟩

end GradedFlows
end Contraction
