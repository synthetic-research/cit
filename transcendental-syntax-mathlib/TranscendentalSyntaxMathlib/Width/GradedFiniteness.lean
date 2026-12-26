import TranscendentalSyntaxMathlib.Width.GradedFlows
import TranscendentalSyntaxMathlib.Width.Potential
import TranscendentalSyntax.Width.Patterns.Alphabet
import TranscendentalSyntax.Width.Patterns.FinitePatterns

/-!
# Finitely many graded products

Proposition "Graded clauses"(2), second half, being placed in Paper IV (Resources) Section 7
with row 14 ("graded") of Table 5 of Theorem 7.12 (RES-082), at main 1bc4e5e9: the principal
products (Definition 2.4, RES-005) of any number of flows taken from a finite set of graded
flows are finitely many, up to renaming (`finite_graded_products`).

The proof is the one of the placed text. A principal product of graded flows of height at most
`H` is graded, of height at most `H` (`Width/GradedFlows.lean`); a principal unifier adds no
symbol (the core's `principal_over`); and the terms of bounded size over a finite list of
symbols are finitely many up to renaming (the core's `finite_variants`). Bounded height replaces
the size bound of rank two that the core's `finite_capped_support` uses: a flow of height at
most `H` packs into a term of at most `2^(H+2)` nodes (`nodes_pair_le`). So the finite list
depends only on the height and the symbols, not on the number of flows
(`finite_graded_products_over`): it is the core's list `enumerate S (2^(H+2)) (2^(H+2))` of
bounded patterns over the symbols `S` (`graded_products_cover`). A flow taken from the finite set is any renaming of one of
its members: renamings keep gradedness, height and symbols (`graded_of_variant`,
`flowHeight_of_variant`, `over_of_variant`). No symbol is assumed to exist.

Uses, from the core: `ResourceAlphabet.Over`, `principal_over`, `enumerate`, `finite_variants`;
`GroundBasis.symbols`, `Variant`, `Instance`; `ResourcePath.Path` with `first`, `last`,
`equations`, `freshScopes` and `allRules`, `balancedRule`, `height_le_subst`;
`ProtectedFork.height`; `ResourceOverlay.nodes`; `FiniteUnification.Principal`. From this
package: `Width/GradedFlows.lean` (`Graded`, `PlaceAt`, `flowHeight`, `balancedRule_iff`,
`principal_balancedRule`, `not_absent_of_placeAt`), `Width/Potential.lean` (`Renames`,
`renames_of_mutual`) and `Unification/UnifierHeight.lean` (`nodes_add_one_le_pow`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceOverlay ProtectedFork FiniteUnification
  ResourceAlphabet GroundBasis

universe u
variable {Symbol : Type u}

/-! ## Renamings keep gradedness, height and symbols -/

/-- A substitution that sends `x` to the variable `y` sends the places of `x` to places of `y`. -/
theorem placeAt_subst {σ : Nat → Term Symbol} {x y i : Nat} (hy : σ x = .var y) :
    ∀ {d : Nat} {t : Term Symbol}, PlaceAt x i d t → PlaceAt y i d (t.subst σ)
  | _, .var _, ⟨hz, hd⟩ => by
    subst hz
    rw [Term.subst_var, hy]
    exact ⟨rfl, hd⟩
  | _, .symbol _, h => h.elim
  | _, .pair _ _, .inl h => .inl (placeAt_subst hy h)
  | _, .pair _ _, .inr h => .inr (placeAt_subst hy h)

/-- A flow whose image under a renaming of its variables is graded is graded. -/
theorem graded_of_subst {σ : Nat → Term Symbol} {a b : Term Symbol}
    (hr : Residuals.Renames σ (.pair a b)) (h : Graded (a.subst σ) (b.subst σ)) : Graded a b := by
  intro x i j hi hj
  have hx : ¬ Term.Absent x (.pair a b) := fun ha =>
    hi.elim (fun hi => not_absent_of_placeAt hi ha.1) (fun hi => not_absent_of_placeAt hi ha.2)
  obtain ⟨y, hy⟩ := hr x hx
  exact h y i j (hi.imp (placeAt_subst hy) (placeAt_subst hy))
    (hj.imp (placeAt_subst hy) (placeAt_subst hy))

/-- **A renamed copy of a graded flow is graded.** -/
theorem graded_of_variant {a b c e : Term Symbol}
    (hv : Variant (.pair a b) (.pair c e)) (h : Graded c e) : Graded a b := by
  obtain ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ := hv
  have hr := Residuals.renames_of_mutual hσ hρ
  obtain ⟨ha, hb⟩ := Term.pair.inj hσ
  exact graded_of_subst hr (by rw [ha, hb]; exact h)

/-- A renamed copy of a flow has its height. -/
theorem flowHeight_of_variant {a b c e : Term Symbol}
    (hv : Variant (.pair a b) (.pair c e)) : flowHeight a b = flowHeight c e := by
  obtain ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ := hv
  obtain ⟨ha, hb⟩ := Term.pair.inj hσ
  obtain ⟨hc, he⟩ := Term.pair.inj hρ
  have h1 := height_le_subst σ a
  have h2 := height_le_subst σ b
  have h3 := height_le_subst ρ c
  have h4 := height_le_subst ρ e
  rw [ha] at h1
  rw [hb] at h2
  rw [hc] at h3
  rw [he] at h4
  unfold flowHeight
  omega

/-- The symbols of a term occur in each of its instances. -/
theorem over_of_subst {S : List Symbol} {σ : Nat → Term Symbol} :
    ∀ {t : Term Symbol}, Over S (t.subst σ) → Over S t
  | .var _, _ => fun _ ha => by simp [symbols] at ha
  | .symbol _, h => h
  | .pair _ _, h => fun s hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact over_of_subst (fun s' hs' => h s' (List.mem_append_left _ hs')) s hs
    · exact over_of_subst (fun s' hs' => h s' (List.mem_append_right _ hs')) s hs

/-- A renamed copy of a flow over the symbols `S` is over `S`. -/
theorem over_of_variant {S : List Symbol} {a b c e : Term Symbol}
    (hv : Variant (.pair a b) (.pair c e)) (h : Over S (.pair c e)) : Over S (.pair a b) := by
  obtain ⟨-, ⟨σ, hσ⟩⟩ := hv
  exact over_of_subst (by rw [hσ]; exact h)

theorem over_pair {S : List Symbol} {a b : Term Symbol} :
    Over S (.pair a b) ↔ Over S a ∧ Over S b := by
  constructor
  · intro h
    exact ⟨fun s hs => h s (List.mem_append_left _ hs), fun s hs => h s (List.mem_append_right _ hs)⟩
  · rintro ⟨ha, hb⟩ s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact ha s hs
    · exact hb s hs

/-! ## The symbols of a path -/

theorem allRules_over_first {S : List Symbol} :
    ∀ {p : Path Symbol}, p.allRules (fun a b => Over S (.pair a b)) → Over S p.first
  | .one _ _, h => (over_pair.mp h).1
  | .cons _ _ _, h => (over_pair.mp h.1).1

theorem allRules_over_last {S : List Symbol} :
    ∀ {p : Path Symbol}, p.allRules (fun a b => Over S (.pair a b)) → Over S p.last
  | .one _ _, h => (over_pair.mp h).2
  | .cons _ _ p, h => allRules_over_last (p := p) h.2

theorem allRules_over_equations {S : List Symbol} :
    ∀ {p : Path Symbol}, p.allRules (fun a b => Over S (.pair a b)) →
      ∀ e ∈ p.equations, Over S e.1 ∧ Over S e.2
  | .one _ _, _ => fun _ he => by simp [Path.equations] at he
  | .cons _ _ p, h => fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨(over_pair.mp h.1).2, allRules_over_first h.2⟩
    · exact allRules_over_equations h.2 e he

/-! ## Finiteness -/

/-- A flow of height at most `H`, packed into one term, has at most `2^(H+2)` nodes. -/
theorem nodes_pair_le {H : Nat} {a b : Term Symbol} (h : flowHeight a b ≤ H) :
    nodes (.pair a b) ≤ 2 ^ (H + 2) := by
  have hA := Unifiers.nodes_add_one_le_pow a
  have hB := Unifiers.nodes_add_one_le_pow b
  unfold flowHeight at h
  have pA : 2 ^ (height a + 1) ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have pB : 2 ^ (height b + 1) ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (H + 2) = 2 * 2 ^ (H + 1) := by rw [Nat.pow_succ]; omega
  change 1 + nodes a + nodes b ≤ 2 ^ (H + 2)
  omega

/-- The principal products of graded flows of height at most `H` lie, up to renaming, in one
finite list: the terms of at most `2^(H+2)` nodes over the symbols `S`, with as many variables,
once the product is over `S`. -/
theorem graded_products_cover (S : List Symbol) (H : Nat) (p : Path Symbol)
    (hs : p.freshScopes) (hp : p.allRules (balancedRule H)) {μ : Nat → Term Symbol}
    (hm : Principal p.equations μ) (hover : Over S (.pair (p.first.subst μ) (p.last.subst μ))) :
    ∃ u ∈ enumerate S (2 ^ (H + 2)) (2 ^ (H + 2)),
      Variant (.pair (p.first.subst μ) (p.last.subst μ)) u := by
  have hb := (balancedRule_iff H _ _).mp (principal_balancedRule p hs H hp hm)
  exact finite_variants S _ _ hover (nodes_pair_le hb.2)

/-- **Finitely many graded products, over given symbols** (Proposition "Graded clauses"(2),
second half, being placed in Paper IV (Resources) Section 7): one finite list covers, up to
renaming, the principal products of all paths with fresh scopes whose flows are graded, of
height at most `H`, with their symbols in `S`, whatever their number. -/
theorem finite_graded_products_over (S : List Symbol) (c : Symbol) (hc : c ∈ S) (H : Nat) :
    ∃ L : List (Term Symbol), ∀ p : Path Symbol, p.freshScopes →
      p.allRules (fun a b => balancedRule H a b ∧ Over S (.pair a b)) →
      ∀ μ : Nat → Term Symbol, Principal p.equations μ →
        ∃ u ∈ L, Variant (.pair (p.first.subst μ) (p.last.subst μ)) u := by
  refine ⟨enumerate S (2 ^ (H + 2)) (2 ^ (H + 2)), fun p hs hp μ hm => ?_⟩
  have hov : p.allRules fun a b => Over S (.pair a b) := p.allRules_mono (fun _ _ h => h.2) hp
  apply graded_products_cover S H p hs (p.allRules_mono (fun _ _ h => h.1) hp) hm
  exact principal_over S c hc p.equations μ hm (allRules_over_equations hov)
    (.pair p.first p.last) (over_pair.mpr ⟨allRules_over_first hov, allRules_over_last hov⟩)

/-- The largest height of the flows of a list. -/
def listHeight : List (Term Symbol × Term Symbol) → Nat
  | [] => 0
  | g :: G => max (flowHeight g.1 g.2) (listHeight G)

theorem flowHeight_le_listHeight :
    ∀ {G : List (Term Symbol × Term Symbol)}, ∀ g ∈ G, flowHeight g.1 g.2 ≤ listHeight G
  | [], _, hg => by simp at hg
  | g' :: G, g, hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (flowHeight_le_listHeight g hg) (Nat.le_max_right _ _)

/-- **Proposition "Graded clauses"(2), second half** (being placed in Paper IV (Resources)
Section 7, with the principal product of Definition 2.4, RES-005, at main 1bc4e5e9): the
principal products of any number of flows taken from a finite set `G` of graded flows are
finitely many, up to renaming. A flow taken from `G` is a renamed copy of a member of `G`, and
the flows of a path share no variable. -/
theorem finite_graded_products (G : List (Term Symbol × Term Symbol))
    (hG : ∀ g ∈ G, Graded g.1 g.2) :
    ∃ L : List (Term Symbol), ∀ p : Path Symbol, p.freshScopes →
      p.allRules (fun a b => ∃ g ∈ G, Variant (.pair a b) (.pair g.1 g.2)) →
      ∀ μ : Nat → Term Symbol, Principal p.equations μ →
        ∃ u ∈ L, Variant (.pair (p.first.subst μ) (p.last.subst μ)) u := by
  let S : List Symbol := G.flatMap fun g => symbols (.pair g.1 g.2)
  let H := listHeight G
  have hrule : ∀ a b : Term Symbol, (∃ g ∈ G, Variant (.pair a b) (.pair g.1 g.2)) →
      balancedRule H a b ∧ Over S (.pair a b) := by
    rintro a b ⟨g, hg, hv⟩
    refine ⟨(balancedRule_iff H a b).mpr ⟨graded_of_variant hv (hG g hg), ?_⟩, ?_⟩
    · rw [flowHeight_of_variant hv]
      exact flowHeight_le_listHeight g hg
    · exact over_of_variant hv fun s hs => List.mem_flatMap.mpr ⟨g, hg, hs⟩
  rcases isEmpty_or_nonempty Symbol with hE | hne
  · refine ⟨enumerate S (2 ^ (H + 2)) (2 ^ (H + 2)), fun p hs hp μ hm => ?_⟩
    exact graded_products_cover S H p hs (p.allRules_mono (fun a b h => (hrule a b h).1) hp) hm
      fun s _ => (hE.false s).elim
  · obtain ⟨c⟩ := hne
    obtain ⟨L, hL⟩ := finite_graded_products_over (c :: S) c List.mem_cons_self H
    refine ⟨L, fun p hs hp μ hm => hL p hs (p.allRules_mono (fun a b h => ?_) hp) μ hm⟩
    obtain ⟨h1, h2⟩ := hrule a b h
    exact ⟨h1, fun s hs => List.mem_cons_of_mem c (h2 s hs)⟩

end GradedFlows
end Contraction
