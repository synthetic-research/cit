import TranscendentalSyntaxMathlib.Width.AddressAutomaton
import TranscendentalSyntaxMathlib.Width.PrunedUnifiers

/-!
# The site graph

The site graph of a matching, from Paper IV (Resources) at main 2318641a, Appendix A.6 ("Forced
labels"), before Lemma A.29, "Forced labels" (RES-114), with the first step of its proof. Lemma
A.29 itself is in `Width/ForcedLabels.lean`, and Lemma A.30, "Paths and runs" (RES-115), in
`Width/SitePaths.lean`.

* **Sites and labels** (`SiteLabel`, `labelOf`, `LabelledSite`): a site of `Γ` is an occurrence
  `(γ, r)` with an address `ω`. It is labelled when the argument `t_r^γ` has at `ω` a subterm that
  is not a variable; its label is the symbol of the subterm, or `pair`.
* **The site graph** (`SiteMove`, `ForcedAt`): a link move joins `((γ, r), ω)` and `((γ', r'), ω)`
  when a link joins the two occurrences. A sharing move joins `((γ, r), ω₁ω)` and `((γ, r'), ω₂ω)`
  when `t_r|_{ω₁}` and `t_{r'}|_{ω₂}` are one variable, at two different places (`VarPlaceOn`). A
  label is forced at a site when a path of moves joins a labelled site with that label to it. The
  moves go both ways (`SiteMove.symm`), and no sharing move leaves a labelled site
  (`LabelledSite.not_share`).
* **Pairs above forced labels** (`ForcedAt.parent`): a label forced at a site forces `pair` at its
  parent, the first step of the proof of Lemma A.29.

**Positions.** The sites here lie at the positions whose literals have a symbol in `R`, as in
`Width/PrunedUnifiers.lean`: a labelled site and the two places of a sharing move are on `R`. The
paper's sites lie at every position. They are the sites for the predicate true, and a matching on
`R` is a matching on it (`IsMatching.mono`); at an occurrence on `R`, the two notions agree
(`TermAt.of_onR`).

**Addresses** are read from the place up to the root, as in `Width/Rounds.lean`: the child `b` of
the site at `ω` is at `b :: ω`, and the paper's `ω₁ω`, `ω₁` first from the root, is `ω ++ ω₁`.

Uses, from the core: `Interaction` with `literal` and `Linked`, `Linked.symm`, `slot`,
`Term.rename`, `Term.subst`. From this package: `Width/Rounds.lean` (`Address`, `Place`,
`subtermAt`, `TermAt`), `Width/AddressAutomaton.lean` (`subtermAt_append`,
`eq_nil_of_subtermAt_eq_some`), `Width/PrunedUnifiers.lean` (`VarPlaceOn`) and
`Width/Matchings.lean` (`IsMatching`). From Mathlib: `Relation.ReflTransGen`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Labels -/

/-- **A label** (Appendix A.6, "Forced labels"): a symbol, or the word pair. -/
inductive SiteLabel (Symbol : Type v) where
  /-- A symbol. -/
  | symbol (a : Symbol)
  /-- The word pair. -/
  | pair

/-- **The label of a term**: its symbol, or `pair`. A variable has no label. -/
def labelOf : Term Symbol → Option (SiteLabel Symbol)
  | .var _ => none
  | .symbol a => some (.symbol a)
  | .pair _ _ => some .pair

/-- A substitution keeps the label of a term that has one. -/
theorem labelOf_subst (θ : Nat → Term Symbol) {u : Term Symbol} {ℓ : SiteLabel Symbol}
    (h : labelOf u = some ℓ) : labelOf (u.subst θ) = some ℓ := by
  cases u with
  | var _ => exact nomatch h
  | symbol _ => exact h
  | pair _ _ => exact h

/-! ## The site graph -/

section SiteGraph

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (Γ : TranscendentalSyntax.Interaction ι)

/-- **A labelled site** `(o, ω)` of `Γ` with the label `ℓ` (Appendix A.6): the argument of the
literal on `R` at `o`, renamed by its instance, has at `ω` a subterm that is not a variable, with
the label `ℓ`. -/
def LabelledSite (s : Occurrence × Address) (ℓ : SiteLabel Symbol) : Prop :=
  ∃ u, TermAt P R Γ ⟨s.1, s.2⟩ u ∧ labelOf u = some ℓ

/-- **The moves of the site graph** of `Γ` (Appendix A.6), between sites: occurrences, each with
an address. -/
inductive SiteMove : Occurrence × Address → Occurrence × Address → Prop
  /-- A link move: a link joins the two occurrences, and the address is kept. -/
  | link {o o' : Occurrence} {ω : Address} : Γ.Linked o o' → SiteMove (o, ω) (o', ω)
  /-- A sharing move: the two sites lie at one address `ζ` below two different places of one
  variable, the paper's `ω₁ω` and `ω₂ω`. -/
  | share {x : Nat} {s s' : Occurrence × Address} (ζ : Address) : VarPlaceOn P R Γ x s →
      VarPlaceOn P R Γ x s' → s ≠ s' → SiteMove (s.1, ζ ++ s.2) (s'.1, ζ ++ s'.2)

/-- **A label forced at a site** (Appendix A.6): a path of moves joins a labelled site with that
label to the site. -/
def ForcedAt (s : Occurrence × Address) (ℓ : SiteLabel Symbol) : Prop :=
  ∃ s₀, LabelledSite P R Γ s₀ ℓ ∧ Relation.ReflTransGen (SiteMove P R Γ) s₀ s

end SiteGraph

section Paths

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {s s' : Occurrence × Address} {ℓ : SiteLabel Symbol}

/-- A matching on `R` is a matching on every larger predicate, such as the predicate true, whose
sites are the paper's sites at every position. -/
theorem IsMatching.mono {R' : Symbol → Prop} (hR : ∀ a, R a → R' a) (hΓ : IsMatching P R Γ) :
    IsMatching P R' Γ where
  partners l hl := by
    obtain ⟨a, b, ha, hb, hRa, hc⟩ := hΓ.partners l hl
    exact ⟨a, b, ha, hb, hR _ hRa, hc⟩
  disjoint := hΓ.disjoint

/-- A subterm of an argument at an occurrence whose literal has a symbol in `R` is on `R`, as are
the sites and the places of variables there. -/
theorem TermAt.of_onR {R' : Symbol → Prop} {p : Place} {u : Term Symbol}
    (h : TermAt P R' Γ p u) (hp : ∃ a, Γ.literal P p.occ = some a ∧ R a.symbol) :
    TermAt P R Γ p u := by
  obtain ⟨a, ha, -, hu⟩ := h
  obtain ⟨b, hb, hR⟩ := hp
  rw [ha, Option.some.injEq] at hb
  subst hb
  exact ⟨a, ha, hR, hu⟩

/-- The moves go both ways. -/
theorem SiteMove.symm (h : SiteMove P R Γ s s') : SiteMove P R Γ s' s := by
  cases h with
  | link hl => exact .link hl.symm
  | share ζ hs hs' hne => exact .share ζ hs' hs (Ne.symm hne)

/-- A labelled site has its label forced at it. -/
theorem LabelledSite.forcedAt (h : LabelledSite P R Γ s ℓ) : ForcedAt P R Γ s ℓ :=
  ⟨s, h, .refl⟩

/-- A forced label passes along a move. -/
theorem ForcedAt.of_move (h : ForcedAt P R Γ s ℓ) (hm : SiteMove P R Γ s s') :
    ForcedAt P R Γ s' ℓ :=
  let ⟨s₀, h₀, hp⟩ := h
  ⟨s₀, h₀, hp.tail hm⟩

/-- **No sharing move leaves a labelled site**: a place of a variable is a leaf of its argument,
so no labelled site lies at it or below it. -/
theorem LabelledSite.not_share {x : Nat} {t : Occurrence × Address} {ζ : Address}
    (h : LabelledSite P R Γ (t.1, ζ ++ t.2) ℓ) (ht : VarPlaceOn P R Γ x t) : False := by
  obtain ⟨u, ⟨a, ha, -, hu⟩, hl⟩ := h
  obtain ⟨a', ha', -, hx⟩ := ht
  change Γ.literal P t.1 = some a at ha
  change Γ.literal P t.1 = some a' at ha'
  rw [ha, Option.some.injEq] at ha'
  subst ha'
  change subtermAt (a.arg.rename (slot t.1.inst)) (ζ ++ t.2) = some u at hu
  change subtermAt (a.arg.rename (slot t.1.inst)) t.2 = some (.var x) at hx
  rw [subtermAt_append, hx] at hu
  change subtermAt (Term.var x) ζ = some u at hu
  have hζ : ζ = [] := eq_nil_of_subtermAt_eq_some rfl hu
  subst hζ
  cases hu
  exact nomatch hl

end Paths

/-! ## Pairs above forced labels -/

section Parents

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}

/-- Above a subterm of an argument, at a nonempty distance, the argument has a pair. -/
theorem TermAt.labelledSite_pair {o : Occurrence} {κ ω : Address} {u : Term Symbol}
    (hκ : κ ≠ []) (h : TermAt P R Γ ⟨o, κ ++ ω⟩ u) : LabelledSite P R Γ (o, ω) .pair := by
  obtain ⟨a, ha, hR, hu⟩ := h
  change subtermAt (a.arg.rename (slot o.inst)) (κ ++ ω) = some u at hu
  rw [subtermAt_append] at hu
  obtain ⟨v, hv, hvu⟩ := Option.bind_eq_some_iff.mp hu
  cases v with
  | var y => exact absurd (eq_nil_of_subtermAt_eq_some rfl hvu) hκ
  | symbol b => exact absurd (eq_nil_of_subtermAt_eq_some rfl hvu) hκ
  | pair l r => exact ⟨_, ⟨a, ha, hR, hv⟩, rfl⟩

/-- **A label forced at a site forces `pair` at its parent** (proof of Lemma A.29). At a labelled
site the parent is a pair of the argument. The property passes along link moves, which keep the
addresses, and along sharing moves: the parent of a site below a place of a variable is below the
place, or is the pair just above it. -/
theorem ForcedAt.parent {ℓ : SiteLabel Symbol} {o : Occurrence} {b : Bool} {ω : Address}
    (h : ForcedAt P R Γ (o, b :: ω) ℓ) : ForcedAt P R Γ (o, ω) .pair := by
  obtain ⟨s₀, h₀, hp⟩ := h
  suffices key : ∀ s, Relation.ReflTransGen (SiteMove P R Γ) s₀ s → ∀ o' b' ω',
      s = (o', b' :: ω') → ForcedAt P R Γ (o', ω') .pair from key _ hp o b ω rfl
  intro s hs
  induction hs with
  | refl =>
    rintro o' b' ω' rfl
    obtain ⟨u, hu, -⟩ := h₀
    exact (TermAt.labelledSite_pair (κ := [b']) (List.cons_ne_nil _ _) hu).forcedAt
  | tail _ hm ih =>
    intro o' b' ω' hs₂
    cases hm with
    | @link o₁ o₂ ω₁ hl =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs₂
      exact (ih o₁ b' ω' rfl).of_move (.link hl)
    | @share x t t' ζ ht ht' hne =>
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hs₂
      cases ζ with
      | nil =>
        rw [List.nil_append] at h₂
        have hu : TermAt P R Γ ⟨o', [b'] ++ ω'⟩ (.var x) := by
          rw [← h₁, List.singleton_append, ← h₂]
          exact ht'
        exact (TermAt.labelledSite_pair (List.cons_ne_nil _ _) hu).forcedAt
      | cons c ζ' =>
        rw [List.cons_append, List.cons.injEq] at h₂
        obtain ⟨rfl, h₂⟩ := h₂
        have hm' : SiteMove P R Γ (t.1, ζ' ++ t.2) (t'.1, ζ' ++ t'.2) := .share ζ' ht ht' hne
        rw [h₁, h₂] at hm'
        exact (ih t.1 c (ζ' ++ t.2) rfl).of_move hm'

end Parents

end Matchings
end Contraction
