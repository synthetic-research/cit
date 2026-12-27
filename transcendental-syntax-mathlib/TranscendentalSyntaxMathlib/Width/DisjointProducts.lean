import TranscendentalSyntaxMathlib.Width.DisjointFlows

/-!
# Counting disjoint products

Proposition "Disjoint flows", part (2) (RES-142), being placed in Paper IV (Resources) Section 7.9
("Two positions per index"): for a finite set `A` of flows, a *product over `A`* is a principal
product (Definition 2.4, RES-005, at main 1bc4e5e9), defined, of flows of `A` renamed apart. If
the products over `A` that are not disjoint are `N` in number, up to renaming, the disjoint ones
are at most `((N + 1) |A|)²` in number (`disjoint_products_cover`).

As in `Width/GradedFiniteness.lean`, a finite set of flows is a list `A` of pairs of terms, a flow
taken from `A` is a renamed copy of a member of `A`, the products of a path are those of its
principal unifiers, and "at most `N` in number, up to renaming" is "covered, up to renaming, by a
list of `N` terms", each flow `[u, u']` read as the term `(u, u')`.

The proof is the counting of the placed proof, on the relations of `Width/DisjointFlows.lean`.
Let `F` be a disjoint product over `A`, and `E_1, …, E_i` its shortest first flows whose product
is disjoint. By Proposition "Disjoint flows"(1), the left argument of `F` is, up to renaming,
that of this product, whose relation is the instances of a product over `A` that is not
disjoint, or of nothing, followed by those of a flow of `A`: so it is one of `(N + 1) |A|`
terms, up to renaming (`left_candidate`). The same holds for the right argument
(`right_candidate`), and a disjoint flow is fixed, up to renaming, by its two arguments up to
renaming (`variant_pair_of_disjoint`).

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`allRules`, `realizes` and `realizes_of_solves`; `ResourceOverlay.Disjoint`;
`ResourceClosure.principal_exists`; `FiniteUnification.Principal`, `principal_empty`;
`GroundBasis.Instance`, `Variant`, `Instance.refl`, `Instance.trans`; `Term.subst_pair`,
`Term.subst_id`, `Term.subst_congr_of_absent`, `Term.Absent`. From `Width/DisjointFlows.lean`:
`appendPath` and its lemmas, `pathLength`, `realizes_appendPath`, `realizes_iff_instance`,
`disjoint_absorbs_front`, `disjoint_absorbs_back`, `variant_of_principal`, `variant_symm`,
`variant_trans`, `solves_front`, `solves_back`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure FiniteUnification GroundBasis

universe u
variable {Symbol : Type u}

/-! ## Renamings of flows -/

theorem variant_left {a b c e : Term Symbol} (h : Variant (.pair a b) (.pair c e)) :
    Variant a c := by
  obtain ⟨⟨θ, hθ⟩, ⟨σ, hσ⟩⟩ := h
  rw [Term.subst_pair] at hθ hσ
  exact ⟨⟨θ, (Term.pair.inj hθ).1⟩, ⟨σ, (Term.pair.inj hσ).1⟩⟩

theorem variant_right {a b c e : Term Symbol} (h : Variant (.pair a b) (.pair c e)) :
    Variant b e := by
  obtain ⟨⟨θ, hθ⟩, ⟨σ, hσ⟩⟩ := h
  rw [Term.subst_pair] at hθ hσ
  exact ⟨⟨θ, (Term.pair.inj hθ).2⟩, ⟨σ, (Term.pair.inj hσ).2⟩⟩

/-- Renamings have the same instances. -/
theorem instance_iff_of_variant {r s t : Term Symbol} (h : Variant s t) :
    Instance r s ↔ Instance r t :=
  ⟨fun hr => hr.trans h.1, fun hr => hr.trans h.2⟩

/-- Two flows with the same instances are renamings of each other. -/
theorem variant_of_instances {c c' u u' : Term Symbol}
    (h : ∀ x y, Instance (.pair x y) (.pair c c') ↔ Instance (.pair x y) (.pair u u')) :
    Variant (.pair c c') (.pair u u') :=
  ⟨(h c c').mp (Instance.refl _), (h u u').mpr (Instance.refl _)⟩

/-- Merging two instances of the two arguments of a disjoint flow. -/
theorem instance_pair_of_disjoint {f f' g g' : Term Symbol} (hd : ResourceOverlay.Disjoint g g')
    (h : Instance f g) (h' : Instance f' g') : Instance (.pair f f') (.pair g g') := by
  classical
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  refine ⟨fun z => if Term.Absent z g then θ' z else θ z, ?_⟩
  rw [Term.subst_pair, ← hθ, ← hθ']
  congr 1
  · apply Term.subst_congr_of_absent
    intro z hz
    simp only [hz, ↓reduceIte]
  · apply Term.subst_congr_of_absent
    intro z hz
    have hzg : Term.Absent z g := Classical.byContradiction fun hn => hz (hd z hn)
    simp only [hzg, ↓reduceIte]

/-- **A disjoint flow is fixed, up to renaming, by its two arguments up to renaming.** -/
theorem variant_pair_of_disjoint {f f' g g' : Term Symbol} (hf : ResourceOverlay.Disjoint f f')
    (hg : ResourceOverlay.Disjoint g g') (h : Variant f g) (h' : Variant f' g') :
    Variant (.pair f f') (.pair g g') :=
  ⟨instance_pair_of_disjoint hg h.1 h'.1, instance_pair_of_disjoint hf h.2 h'.2⟩

/-- The pairs realized by a path of one flow are its instances. -/
theorem realizes_one_iff (a b x y : Term Symbol) :
    (Path.one a b).realizes x y ↔ Instance (.pair x y) (.pair a b) := by
  constructor
  · rintro ⟨ρ, h₁, h₂⟩
    exact ⟨ρ, by rw [Term.subst_pair, h₁, h₂]⟩
  · rintro ⟨θ, h⟩
    rw [Term.subst_pair] at h
    exact ⟨θ, (Term.pair.inj h).1, (Term.pair.inj h).2⟩

/-- The instances of a pair of pairs, with the two sides of both pairs exchanged. -/
theorem instance_pair_swap (x y a b : Term Symbol) :
    Instance (.pair x y) (.pair a b) ↔ Instance (.pair y x) (.pair b a) := by
  constructor <;>
  · rintro ⟨ρ, hρ⟩
    rw [Term.subst_pair] at hρ
    obtain ⟨h₁, h₂⟩ := Term.pair.inj hρ
    exact ⟨ρ, by rw [Term.subst_pair, h₁, h₂]⟩

/-- A path of one flow has, up to renaming, that flow as its product. -/
theorem variant_one {a b : Term Symbol} {μ : Nat → Term Symbol}
    (hμ : Principal (Path.one a b).equations μ) (t : Term Symbol) : Variant (t.subst μ) t := by
  have h := variant_of_principal hμ (principal_empty (Symbol := Symbol)) t
  rw [Term.subst_id] at h
  exact h

/-- Every path is one flow, or a shorter path followed by one flow. -/
theorem exists_snoc : ∀ p : Path Symbol,
    (∃ a b, p = .one a b) ∨ ∃ q a b, p = appendPath q (.one a b)
  | .one a b => .inl ⟨a, b, rfl⟩
  | .cons a b p => by
    rcases exists_snoc p with ⟨c, e, rfl⟩ | ⟨q, c, e, rfl⟩
    · exact .inr ⟨.one a b, c, e, rfl⟩
    · exact .inr ⟨.cons a b q, c, e, rfl⟩

/-! ## Lists of all pairs -/

/-- The values of `f` at all pairs of an element of `xs` and an element of `ys`. -/
def allPairs {α β γ : Type u} (f : α → β → γ) : List α → List β → List γ
  | [], _ => []
  | x :: xs, ys => ys.map (f x) ++ allPairs f xs ys

theorem length_allPairs {α β γ : Type u} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β), (allPairs f xs ys).length = xs.length * ys.length
  | [], _ => by simp [allPairs]
  | x :: xs, ys => by
    simp only [allPairs, List.length_append, List.length_map, List.length_cons,
      length_allPairs f xs ys]
    rw [Nat.succ_mul, Nat.add_comm]

theorem mem_allPairs {α β γ : Type u} (f : α → β → γ) :
    ∀ {xs : List α} {ys : List β} {x : α} {y : β}, x ∈ xs → y ∈ ys → f x y ∈ allPairs f xs ys
  | x' :: xs, ys, x, y, hx, hy => by
    simp only [allPairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl ⟨y, hy, rfl⟩
    · exact .inr (mem_allPairs f hx hy)

/-! ## The candidates -/

/-- The left argument, up to renaming, of a product whose relation is the instances of `G` (or
nothing) followed by those of the flow `e`. -/
noncomputable def leftCandidate (G : Option (Term Symbol)) (e : Term Symbol × Term Symbol) :
    Term Symbol := by
  classical
  exact match G with
  | none => e.1
  | some G =>
    if h : ∃ u u' : Term Symbol, ∀ x y, Instance (.pair x y) (.pair u u') ↔
        ∃ z, Instance (.pair x z) G ∧ Instance (.pair z y) (.pair e.1 e.2) then h.choose
    else e.1

/-- The right argument, up to renaming, of a product whose relation is the instances of the
flow `e` followed by those of `G` (or nothing). -/
noncomputable def rightCandidate (G : Option (Term Symbol)) (e : Term Symbol × Term Symbol) :
    Term Symbol := by
  classical
  exact match G with
  | none => e.2
  | some G =>
    if h : ∃ u' u : Term Symbol, ∀ x y, Instance (.pair x y) (.pair u u') ↔
        ∃ z, Instance (.pair x z) (.pair e.1 e.2) ∧ Instance (.pair z y) G then h.choose
    else e.2

/-- A disjoint flow with, up to renaming, the arguments `u` and `w`, when there is one. -/
noncomputable def pairCandidate (u w : Term Symbol) : Term Symbol := by
  classical
  exact if h : ∃ f f' : Term Symbol, ResourceOverlay.Disjoint f f' ∧ Variant f u ∧ Variant f' w
    then .pair h.choose h.choose_spec.choose else .pair u w

/-- The flows of a path are taken from the list `A`. -/
def TakenFrom (A : List (Term Symbol × Term Symbol)) (p : Path Symbol) : Prop :=
  p.allRules fun a b => ∃ g ∈ A, Variant (.pair a b) (.pair g.1 g.2)

/-- The list `L` covers, up to renaming, the products over `A` that are not disjoint. -/
def CoversNotDisjoint (A : List (Term Symbol × Term Symbol)) (L : List (Term Symbol)) : Prop :=
  ∀ p : Path Symbol, p.freshScopes → TakenFrom A p → ∀ μ : Nat → Term Symbol,
    Principal p.equations μ → ¬ ResourceOverlay.Disjoint (p.first.subst μ) (p.last.subst μ) →
    ∃ G ∈ L, Variant (.pair (p.first.subst μ) (p.last.subst μ)) G

theorem left_candidate (A : List (Term Symbol × Term Symbol)) (L : List (Term Symbol))
    (hL : CoversNotDisjoint A L) :
    ∀ (n : Nat) (p : Path Symbol), pathLength p ≤ n → p.freshScopes → TakenFrom A p →
      ∀ μ : Nat → Term Symbol, Principal p.equations μ →
      ResourceOverlay.Disjoint (p.first.subst μ) (p.last.subst μ) →
      ∃ u ∈ allPairs leftCandidate (none :: L.map some) A, Variant (p.first.subst μ) u
  | 0, p, hn, _, _, _, _, _ => absurd hn (by cases p <;> simp [pathLength])
  | n + 1, p, hn, hs, hA, μ, hμ, hd => by
    rcases exists_snoc p with ⟨a, b, rfl⟩ | ⟨q, a, b, rfl⟩
    · -- one flow: its left argument
      obtain ⟨g, hg, hv⟩ := hA
      exact ⟨leftCandidate none g, mem_allPairs _ List.mem_cons_self hg,
        variant_trans (variant_one hμ a) (variant_left hv)⟩
    · obtain ⟨hsq, -, -⟩ := freshScopes_appendPath hs
      obtain ⟨hAq, ⟨g, hg, hv⟩⟩ := (allRules_appendPath q (.one a b) _).mp hA
      obtain ⟨ν, hν⟩ := principal_exists ⟨μ, solves_front hμ.1⟩
      by_cases hdq : ResourceOverlay.Disjoint (q.first.subst ν) (q.last.subst ν)
      · -- the first flows already have a disjoint product
        obtain ⟨-, hvq⟩ := disjoint_absorbs_back q (.one a b) hs hμ hν hdq
        obtain ⟨u, hu, hvu⟩ :=
          left_candidate A L hL n q
            (by have := pathLength_pos (Path.one a b); rw [pathLength_appendPath] at hn; omega)
            hsq hAq ν hν hdq
        exact ⟨u, hu, variant_trans hvq hvu⟩
      · -- the product of the first flows is not disjoint: it is covered by `L`
        obtain ⟨G, hG, hvG⟩ := hL q hsq hAq ν hν hdq
        have hrel : ∀ x y, Instance (.pair x y)
            (.pair ((appendPath q (.one a b)).first.subst μ)
              ((appendPath q (.one a b)).last.subst μ)) ↔
            ∃ z, Instance (.pair x z) G ∧ Instance (.pair z y) (.pair g.1 g.2) := by
          intro x y
          rw [← realizes_iff_instance _ hs hμ, realizes_appendPath]
          constructor
          · rintro ⟨z, h₁, h₂⟩
            exact ⟨z, (instance_iff_of_variant hvG).mp ((realizes_iff_instance q hsq hν _ _).mp h₁),
              (instance_iff_of_variant hv).mp ((realizes_one_iff a b z y).mp h₂)⟩
          · rintro ⟨z, h₁, h₂⟩
            exact ⟨z, (realizes_iff_instance q hsq hν _ _).mpr
                ((instance_iff_of_variant hvG).mpr h₁),
              (realizes_one_iff a b z y).mpr ((instance_iff_of_variant hv).mpr h₂)⟩
        have hex : ∃ u u' : Term Symbol, ∀ x y, Instance (.pair x y) (.pair u u') ↔
            ∃ z, Instance (.pair x z) G ∧ Instance (.pair z y) (.pair g.1 g.2) := ⟨_, _, hrel⟩
        refine ⟨leftCandidate (some G) g,
          mem_allPairs _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hG)) hg, ?_⟩
        have hspec := hex.choose_spec.choose_spec
        have hvc := variant_of_instances fun x y => (hspec x y).trans (hrel x y).symm
        have hc : leftCandidate (some G) g = hex.choose := by
          unfold leftCandidate
          simp only [dite_eq_left hex]
        rw [hc]
        exact variant_symm (variant_left hvc)

theorem right_candidate (A : List (Term Symbol × Term Symbol)) (L : List (Term Symbol))
    (hL : CoversNotDisjoint A L) :
    ∀ (n : Nat) (p : Path Symbol), pathLength p ≤ n → p.freshScopes → TakenFrom A p →
      ∀ μ : Nat → Term Symbol, Principal p.equations μ →
      ResourceOverlay.Disjoint (p.first.subst μ) (p.last.subst μ) →
      ∃ w ∈ allPairs rightCandidate (none :: L.map some) A, Variant (p.last.subst μ) w
  | 0, p, hn, _, _, _, _, _ => absurd hn (by cases p <;> simp [pathLength])
  | n + 1, .one a b, _, _, hA, μ, hμ, _ => by
    obtain ⟨g, hg, hv⟩ := hA
    exact ⟨rightCandidate none g, mem_allPairs _ List.mem_cons_self hg,
      variant_trans (variant_one hμ b) (variant_right hv)⟩
  | n + 1, .cons a b r, hn, hs, hA, μ, hμ, hd => by
    change (appendPath (.one a b) r).freshScopes at hs
    change Principal (appendPath (.one a b) r).equations μ at hμ
    obtain ⟨⟨g, hg, hv⟩, hAr⟩ := hA
    obtain ⟨-, hsr, -⟩ := freshScopes_appendPath hs
    obtain ⟨ν, hν⟩ := principal_exists ⟨μ, solves_back hμ.1⟩
    by_cases hdr : ResourceOverlay.Disjoint (r.first.subst ν) (r.last.subst ν)
    · -- the last flows already have a disjoint product
      obtain ⟨-, hvr⟩ := disjoint_absorbs_front (.one a b) r hs hμ hν hdr
      obtain ⟨w, hw, hvw⟩ :=
        right_candidate A L hL n r (by change pathLength r + 1 ≤ n + 1 at hn; omega) hsr hAr ν
          hν hdr
      exact ⟨w, hw, variant_trans hvr hvw⟩
    · -- the product of the last flows is not disjoint: it is covered by `L`
      obtain ⟨G, hG, hvG⟩ := hL r hsr hAr ν hν hdr
      have hrel : ∀ x y, Instance (.pair x y)
          (.pair ((appendPath (.one a b) r).first.subst μ)
            ((appendPath (.one a b) r).last.subst μ)) ↔
          ∃ z, Instance (.pair x z) (.pair g.1 g.2) ∧ Instance (.pair z y) G := by
        intro x y
        rw [← realizes_iff_instance _ hs hμ, realizes_appendPath]
        constructor
        · rintro ⟨z, h₁, h₂⟩
          exact ⟨z, (instance_iff_of_variant hv).mp ((realizes_one_iff a b x z).mp h₁),
            (instance_iff_of_variant hvG).mp ((realizes_iff_instance r hsr hν _ _).mp h₂)⟩
        · rintro ⟨z, h₁, h₂⟩
          exact ⟨z, (realizes_one_iff a b x z).mpr ((instance_iff_of_variant hv).mpr h₁),
            (realizes_iff_instance r hsr hν _ _).mpr ((instance_iff_of_variant hvG).mpr h₂)⟩
      have hex : ∃ u' u : Term Symbol, ∀ x y, Instance (.pair x y) (.pair u u') ↔
          ∃ z, Instance (.pair x z) (.pair g.1 g.2) ∧ Instance (.pair z y) G :=
        ⟨_, _, hrel⟩
      refine ⟨rightCandidate (some G) g,
        mem_allPairs _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hG)) hg, ?_⟩
      have hspec := hex.choose_spec.choose_spec
      have hvc := variant_of_instances fun x y => (hspec x y).trans (hrel x y).symm
      have hc : rightCandidate (some G) g = hex.choose := by
        unfold rightCandidate
        simp only [dite_eq_left hex]
      rw [hc]
      exact variant_symm (variant_right hvc)

/-- **Proposition "Disjoint flows"(2)** (RES-142, being placed in Paper IV (Resources) Section
7.9, "Two positions per index"; principal products as in Definition 2.4, RES-005, at main
1bc4e5e9): let `A` be a finite set of flows. If a list of `N` terms covers, up to renaming, the
products over `A` that are not disjoint, a list of `((N + 1) |A|)²` terms covers, up to renaming,
the disjoint ones. -/
theorem disjoint_products_cover (A : List (Term Symbol × Term Symbol)) (L : List (Term Symbol))
    (hL : CoversNotDisjoint A L) :
    ∃ M : List (Term Symbol), M.length = ((L.length + 1) * A.length) ^ 2 ∧
      ∀ p : Path Symbol, p.freshScopes → TakenFrom A p → ∀ μ : Nat → Term Symbol,
        Principal p.equations μ → ResourceOverlay.Disjoint (p.first.subst μ) (p.last.subst μ) →
        ∃ F ∈ M, Variant (.pair (p.first.subst μ) (p.last.subst μ)) F := by
  refine ⟨allPairs pairCandidate (allPairs leftCandidate (none :: L.map some) A)
    (allPairs rightCandidate (none :: L.map some) A), ?_, fun p hs hA μ hμ hd => ?_⟩
  · simp only [length_allPairs, List.length_cons, List.length_map]
    rw [Nat.pow_two]
  · obtain ⟨u, hu, hvu⟩ := left_candidate A L hL _ p (Nat.le_refl _) hs hA μ hμ hd
    obtain ⟨w, hw, hvw⟩ := right_candidate A L hL _ p (Nat.le_refl _) hs hA μ hμ hd
    refine ⟨pairCandidate u w, mem_allPairs _ hu hw, ?_⟩
    have hex : ∃ f f' : Term Symbol, ResourceOverlay.Disjoint f f' ∧ Variant f u ∧ Variant f' w :=
      ⟨_, _, hd, hvu, hvw⟩
    have hc : pairCandidate u w = .pair hex.choose hex.choose_spec.choose := by
      unfold pairCandidate
      simp only [dite_eq_left hex]
    rw [hc]
    obtain ⟨hd', hv₁, hv₂⟩ := hex.choose_spec.choose_spec
    exact variant_pair_of_disjoint hd hd' (variant_trans hvu (variant_symm hv₁))
      (variant_trans hvw (variant_symm hv₂))

end GradedFlows
end Contraction
