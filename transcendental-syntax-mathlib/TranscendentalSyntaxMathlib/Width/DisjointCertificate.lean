import TranscendentalSyntaxMathlib.Width.RenamingApart

/-!
# The disjoint certificate

Proposition "Disjoint flows", part (3) (RES-142), being placed in Paper IV (Resources) Section 7.9
("Two positions per index"), the certificate that Section 9.3 applies to `f + S` and to the sum of
the two shared-value flows: let `A = B ∪ {g}`, where the products over `B` are finitely many, up to
renaming, and let `N ≥ 1`. If every principal product of `g, G_1, g, G_2, …, G_{N-1}, g`, where
each `G_i` is a product over `B` or is left out, is undefined or disjoint, then the products over
`A` are finitely many, up to renaming (`disjoint_certificate`).

As in `Width/DisjointProducts.lean`, a finite set of flows is a list of pairs of terms, a *product
over `A`* is a principal product (Definition 2.4, RES-005, at main 1bc4e5e9) of a path with fresh
scopes whose flows are renamed copies of members of `A` (`TakenFrom`), and "finitely many, up to
renaming" is "covered, up to renaming, by a list of terms" (`CoversProducts`), each flow `[u, u']`
read as the term `(u, u')`. The path `g, G_1, g, …, G_{N-1}, g` is `GapShape g gap N`: `N` flows
that rename `g`, and between two of them a part with the property `gap`, or nothing.

The proof is the counting of the placed proof, on the relations of `Width/DisjointFlows.lean`.
* A path whose flows are taken from `B ∪ {g}` either has a part `g, W_1, g, …, W_{N-1}, g`, each
  `W_i` a path taken from `B` or nothing, or realizes the relation `X_0 g X_1 g ⋯ g X_r` with
  `r < N`, each `X_i` the instances of a member of a cover of the products over `B`, or the
  identity (`dichotomy`, by splitting at the first flow that is not from `B`, `split_first`).
* In the first case the part is disjoint, so the whole product is, by part (1) (`disjoint_flows`).
* In the second, the product is, up to renaming, the one flow with that relation that its
  *signature* `[X_0, …, X_r]` names (`sigCandidate`, `variant_sigCandidate`). So the products
  that are not disjoint are covered by one flow per signature, and part (2)
  (`disjoint_products_cover`) covers the disjoint ones (`certificate_cover`).
* The hypothesis of the proposition, on the flows `G_i`, gives the one on the paths `W_i`: the
  product of each `W_i` is a product over `B`, so it can serve as `G_i`, and the path
  `g, G_1, g, …, g`, renamed apart, realizes what `g, W_1, g, …, g` does (`word_of_flow`, with
  `Width/RenamingApart.lean`).

The bound is explicit: with `L` a cover of `ℓ` terms of the products over `B`, a list of
`K + ((K + 1)(|B| + 1))²` terms covers the products over `A`, where `K = s + s² + ⋯ + s^N` and
`s = ℓ + 1` (`certificate_cover`). It is enough to check the hypothesis for the `G_i` of one such
cover (`disjoint_certificate_of_cover`), finitely many principal products, and the hypothesis at
`N` gives it at `N + 1` (`certificate_succ`).

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`allRules`, `realizes` and `realizes_of_solves`; `ResourceOverlay.Disjoint`;
`ResourceClosure.principal_exists`; `FiniteUnification.Principal`, `Solves`;
`GroundBasis.Instance`, `Variant`, `Instance.refl`. From this package: `Width/DisjointFlows.lean`
(`appendPath` and its lemmas, `pathLength`, `withFront`, `withBack`, `realizes_appendPath`,
`realizes_iff_instance`, `disjoint_flows`, `disjoint_absorbs_front`, `variant_trans`,
`solves_front`, `solves_back`), `Width/DisjointProducts.lean` (`TakenFrom`, `CoversNotDisjoint`,
`allPairs`, `realizes_one_iff`, `instance_iff_of_variant`, `variant_of_instances`,
`disjoint_products_cover`) and
`Width/RenamingApart.lean` (`Renamed`, `exists_apart`, `realizes_cons_iff`,
`principal_of_realizes`, `disjoint_iff_of_realizes_iff`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure FiniteUnification GroundBasis

universe u
variable {Symbol : Type u}

/-! ## Products over a finite set of flows -/

/-- The list `L` covers, up to renaming, the products over `A`: the principal products of the
paths with fresh scopes whose flows are taken from `A`. -/
def CoversProducts (A : List (Term Symbol × Term Symbol)) (L : List (Term Symbol)) : Prop :=
  ∀ p : Path Symbol, p.freshScopes → TakenFrom A p → ∀ μ : Nat → Term Symbol,
    Principal p.equations μ → ∃ G ∈ L, Variant (.pair (p.first.subst μ) (p.last.subst μ)) G

/-- The flow `[c, d]` is, up to renaming, a product over `B`. -/
def ProductOver (B : List (Term Symbol × Term Symbol)) (c d : Term Symbol) : Prop :=
  ∃ q : Path Symbol, q.freshScopes ∧ TakenFrom B q ∧ ∃ μ : Nat → Term Symbol,
    Principal q.equations μ ∧ Variant (.pair c d) (.pair (q.first.subst μ) (q.last.subst μ))

/-- A path of one flow `[c, d]` with the property `P`. -/
def OneFlow (P : Term Symbol → Term Symbol → Prop) (w : Path Symbol) : Prop :=
  ∃ c d : Term Symbol, w = .one c d ∧ P c d

/-- The path `m` holds `g, W_1, g, …, W_{n-1}, g`: `n` flows that rename `g`, and between two of
them a part `W_i` with the property `gap`, or nothing. -/
inductive GapShape (g : Term Symbol × Term Symbol) (gap : Path Symbol → Prop) :
    Nat → Path Symbol → Prop
  /-- One flow that renames `g`. -/
  | single {a b : Term Symbol} : Variant (.pair a b) (.pair g.1 g.2) → GapShape g gap 1 (.one a b)
  /-- A flow that renames `g`, directly followed by the next one. -/
  | adjacent {a b : Term Symbol} {n : Nat} {m : Path Symbol} :
      Variant (.pair a b) (.pair g.1 g.2) → GapShape g gap n m → GapShape g gap (n + 1) (.cons a b m)
  /-- A flow that renames `g`, followed by a part `w`, then by the next one. -/
  | through {a b : Term Symbol} {n : Nat} {w m : Path Symbol} :
      Variant (.pair a b) (.pair g.1 g.2) → gap w → GapShape g gap n m →
      GapShape g gap (n + 1) (.cons a b (appendPath w m))

/-! ## Parts of a path -/

/-- A part that may be left out is taken from `B`. -/
def OptTaken (B : List (Term Symbol × Term Symbol)) : Option (Path Symbol) → Prop
  | none => True
  | some x => TakenFrom B x

/-- The pairs that a part realizes; the identity when it is left out. -/
def optRealizes : Option (Path Symbol) → Term Symbol → Term Symbol → Prop
  | none, x, y => x = y
  | some p, x, y => p.realizes x y

/-- The number of flows of a part that may be left out. -/
def optLength : Option (Path Symbol) → Nat
  | none => 0
  | some p => pathLength p

/-- The flow `[a, b]` followed by the part `X`. -/
def consOpt (a b : Term Symbol) : Option (Path Symbol) → Path Symbol
  | none => .one a b
  | some x => .cons a b x

theorem realizes_withFront (X : Option (Path Symbol)) (r : Path Symbol) (x y : Term Symbol) :
    (withFront X r).realizes x y ↔ ∃ z, optRealizes X x z ∧ r.realizes z y := by
  cases X with
  | none => exact ⟨fun h => ⟨x, rfl, h⟩, by rintro ⟨z, rfl, h⟩; exact h⟩
  | some q => exact realizes_appendPath q r x y

theorem realizes_withBack (m : Path Symbol) (Y : Option (Path Symbol)) (x y : Term Symbol) :
    (withBack m Y).realizes x y ↔ ∃ z, m.realizes x z ∧ optRealizes Y z y := by
  cases Y with
  | none => exact ⟨fun h => ⟨y, h, rfl⟩, by rintro ⟨z, h, rfl⟩; exact h⟩
  | some r => exact realizes_appendPath m r x y

theorem withFront_withBack (X : Option (Path Symbol)) (m : Path Symbol)
    (Y : Option (Path Symbol)) : withFront X (withBack m Y) = withBack (withFront X m) Y := by
  cases X <;> cases Y <;> simp only [withFront, withBack, appendPath_assoc]

theorem cons_withBack (a b : Term Symbol) (q : Path Symbol) (Y : Option (Path Symbol)) :
    Path.cons a b (withBack q Y) = withBack (.cons a b q) Y := by
  cases Y <;> rfl

theorem pathLength_withFront (X : Option (Path Symbol)) (r : Path Symbol) :
    pathLength (withFront X r) = optLength X + pathLength r := by
  cases X with
  | none => simp only [withFront, optLength, Nat.zero_add]
  | some q => exact pathLength_appendPath q r

/-- The parts of a path with a part in front, with fresh scopes and solved by `ρ`. -/
theorem parts_withFront {X : Option (Path Symbol)} {r : Path Symbol}
    (hs : (withFront X r).freshScopes) {ρ : Nat → Term Symbol}
    (h : Solves (withFront X r).equations ρ) :
    r.freshScopes ∧ Solves r.equations ρ ∧
      ∀ x, X = some x → x.freshScopes ∧ Solves x.equations ρ := by
  cases X with
  | none => exact ⟨hs, h, fun _ hx => by cases hx⟩
  | some q =>
    obtain ⟨hq, hr, -⟩ := freshScopes_appendPath hs
    refine ⟨hr, solves_back h, fun x hx => ?_⟩
    cases hx
    exact ⟨hq, solves_front h⟩

/-- The first part of a path with a part after it, with fresh scopes and solved by `ρ`. -/
theorem parts_withBack {m : Path Symbol} {Y : Option (Path Symbol)}
    (hs : (withBack m Y).freshScopes) {ρ : Nat → Term Symbol}
    (h : Solves (withBack m Y).equations ρ) : m.freshScopes ∧ Solves m.equations ρ := by
  cases Y with
  | none => exact ⟨hs, h⟩
  | some r => exact ⟨(freshScopes_appendPath hs).1, solves_front h⟩

/-! ## Splitting at the first flow outside `B` -/

/-- **A path taken from `B ∪ {g}` is taken from `B`, or splits at its first flow that is not
from `B`**, which renames `g`: `X, [a, b], Y`, with `X` taken from `B` or left out. -/
theorem split_first (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol)) :
    ∀ p : Path Symbol, TakenFrom (g :: B) p → TakenFrom B p ∨
      ∃ (X : Option (Path Symbol)) (a b : Term Symbol) (Y : Option (Path Symbol)),
        p = withFront X (withBack (.one a b) Y) ∧ OptTaken B X ∧
          Variant (.pair a b) (.pair g.1 g.2) ∧ OptTaken (g :: B) Y
  | .one a b, hA => by
    by_cases hB : ∃ h ∈ B, Variant (.pair a b) (.pair h.1 h.2)
    · exact .inl hB
    · right
      obtain ⟨h, hh, hv⟩ := hA
      rcases List.mem_cons.mp hh with rfl | hh
      · exact ⟨none, a, b, none, rfl, trivial, hv, trivial⟩
      · exact absurd ⟨h, hh, hv⟩ hB
  | .cons a b p, hA => by
    obtain ⟨⟨h, hh, hv⟩, hp⟩ := hA
    by_cases hB : ∃ h ∈ B, Variant (.pair a b) (.pair h.1 h.2)
    · rcases split_first g B p hp with hpB | ⟨X, c, d, Y, rfl, hX, hcd, hY⟩
      · exact .inl ⟨hB, hpB⟩
      · right
        refine ⟨some (consOpt a b X), c, d, Y, ?_, ?_, hcd, hY⟩
        · cases X <;> rfl
        · cases X with
          | none => exact hB
          | some x => exact ⟨hB, hX⟩
    · right
      rcases List.mem_cons.mp hh with rfl | hh
      · exact ⟨none, a, b, some p, rfl, trivial, hv, hp⟩
      · exact absurd ⟨h, hh, hv⟩ hB

/-! ## Signatures -/

/-- The lists of `k` members of `S`. -/
def listsOfLength {α : Type u} (S : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => allPairs List.cons S (listsOfLength S k)

theorem length_listsOfLength {α : Type u} (S : List α) :
    ∀ k : Nat, (listsOfLength S k).length = S.length ^ k
  | 0 => rfl
  | k + 1 => by
    rw [listsOfLength, length_allPairs, length_listsOfLength S k, Nat.pow_succ, Nat.mul_comm]

theorem mem_listsOfLength {α : Type u} (S : List α) :
    ∀ s : List α, (∀ x ∈ s, x ∈ S) → s ∈ listsOfLength S s.length
  | [], _ => List.mem_singleton.mpr rfl
  | x :: s, h => mem_allPairs List.cons (h x List.mem_cons_self)
      (mem_listsOfLength S s fun y hy => h y (List.mem_cons_of_mem x hy))

/-- The lists of `1` to `n` members of `S`. -/
def listsUpTo {α : Type u} (S : List α) : Nat → List (List α)
  | 0 => []
  | n + 1 => listsUpTo S n ++ listsOfLength S (n + 1)

/-- `s + s² + ⋯ + sⁿ`. -/
def powerSum (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => powerSum s n + s ^ (n + 1)

theorem length_listsUpTo {α : Type u} (S : List α) :
    ∀ n : Nat, (listsUpTo S n).length = powerSum S.length n
  | 0 => rfl
  | n + 1 => by
    rw [listsUpTo, List.length_append, length_listsUpTo S n, length_listsOfLength, powerSum]

theorem mem_listsUpTo {α : Type u} (S : List α) {s : List α} (hs : ∀ x ∈ s, x ∈ S) :
    ∀ n : Nat, 1 ≤ s.length → s.length ≤ n → s ∈ listsUpTo S n
  | 0, h₁, h₂ => absurd h₂ (by omega)
  | n + 1, h₁, h₂ => by
    rcases Nat.lt_or_ge s.length (n + 1) with h | h
    · exact List.mem_append_left _ (mem_listsUpTo S hs n h₁ (by omega))
    · have he : s.length = n + 1 := by omega
      exact List.mem_append_right _ (he ▸ mem_listsOfLength S s hs)

/-- The relation of a part that is a product over `B`, or left out: the instances of the flow
`G`, packed as the term `(u, u')`, or the identity. -/
def partRel : Option (Term Symbol) → Term Symbol → Term Symbol → Prop
  | none, x, y => x = y
  | some G, x, y => Instance (.pair x y) G

/-- The relation `X_0 g X_1 g ⋯ g X_r` of the signature `[X_0, …, X_r]`. -/
def sigRel (g : Term Symbol × Term Symbol) :
    List (Option (Term Symbol)) → Term Symbol → Term Symbol → Prop
  | [], x, y => x = y
  | [X], x, y => partRel X x y
  | X :: Y :: s, x, y => ∃ z w, partRel X x z ∧ Instance (.pair z w) (.pair g.1 g.2) ∧
      sigRel g (Y :: s) w y

/-- One flow, packed as the term `(u, u')`, whose instances are the relation of the signature
`s`, when there is one. -/
noncomputable def sigCandidate (g : Term Symbol × Term Symbol)
    (s : List (Option (Term Symbol))) : Term Symbol := by
  classical
  exact if h : ∃ u u' : Term Symbol, ∀ x y, Instance (.pair x y) (.pair u u') ↔ sigRel g s x y
    then .pair h.choose h.choose_spec.choose else .var 0

/-- **A product is, up to renaming, the flow that its signature names.** -/
theorem variant_sigCandidate (g : Term Symbol × Term Symbol) (s : List (Option (Term Symbol)))
    {p : Path Symbol} (hs : p.freshScopes) {μ : Nat → Term Symbol} (hμ : Principal p.equations μ)
    (h : ∀ x y, p.realizes x y ↔ sigRel g s x y) :
    Variant (.pair (p.first.subst μ) (p.last.subst μ)) (sigCandidate g s) := by
  have hrel : ∀ x y, Instance (.pair x y) (.pair (p.first.subst μ) (p.last.subst μ)) ↔
      sigRel g s x y := fun x y => (realizes_iff_instance p hs hμ x y).symm.trans (h x y)
  have hex : ∃ u u' : Term Symbol, ∀ x y, Instance (.pair x y) (.pair u u') ↔ sigRel g s x y :=
    ⟨_, _, hrel⟩
  have hc : sigCandidate g s = .pair hex.choose hex.choose_spec.choose := by
    unfold sigCandidate
    simp only [dite_eq_left hex]
  rw [hc]
  exact variant_of_instances fun x y => (hrel x y).trans (hex.choose_spec.choose_spec x y).symm

/-- The relation of a part taken from `B`, solvable with fresh scopes, or left out, is that of a
member of a cover `L` of the products over `B`, or the identity. -/
theorem partRel_of_part (B : List (Term Symbol × Term Symbol)) (L : List (Term Symbol))
    (hL : CoversProducts B L) (X : Option (Path Symbol)) (hX : OptTaken B X)
    (hp : ∀ x, X = some x → x.freshScopes ∧ ∃ ρ : Nat → Term Symbol, Solves x.equations ρ) :
    ∃ X₀ ∈ (none :: L.map some), ∀ x y, optRealizes X x y ↔ partRel X₀ x y := by
  cases X with
  | none => exact ⟨none, List.mem_cons_self, fun _ _ => Iff.rfl⟩
  | some q =>
    obtain ⟨hs, ρ, hρ⟩ := hp q rfl
    obtain ⟨ν, hν⟩ := principal_exists ⟨ρ, hρ⟩
    obtain ⟨G, hG, hv⟩ := hL q hs hX ν hν
    exact ⟨some G, List.mem_cons_of_mem _ (List.mem_map_of_mem hG), fun x y =>
      (realizes_iff_instance q hs hν x y).trans (instance_iff_of_variant hv)⟩

/-! ## The dichotomy -/

/-- **A solvable path taken from `B ∪ {g}` has a part `g, W_1, g, …, W_{n-1}, g`, or realizes the
relation of a signature of at most `n` parts.** Each `W_i` is a path taken from `B` or nothing,
and each part of the signature is a member of a cover `L` of the products over `B`, or nothing. -/
theorem dichotomy (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol))
    (L : List (Term Symbol)) (hL : CoversProducts B L) :
    ∀ (k n : Nat) (p : Path Symbol), pathLength p ≤ k → 1 ≤ n → p.freshScopes →
      TakenFrom (g :: B) p → ∀ ρ : Nat → Term Symbol, Solves p.equations ρ →
      (∃ (X : Option (Path Symbol)) (m : Path Symbol) (Y : Option (Path Symbol)),
          p = withFront X (withBack m Y) ∧ OptTaken B X ∧ GapShape g (TakenFrom B) n m) ∨
      ∃ s : List (Option (Term Symbol)), 1 ≤ s.length ∧ s.length ≤ n ∧
        (∀ X ∈ s, X ∈ (none :: L.map some)) ∧ ∀ x y, p.realizes x y ↔ sigRel g s x y
  | 0, _, p, hk, _, _, _, _, _ => absurd hk (by have := pathLength_pos p; omega)
  | k + 1, n, p, hk, hn, hs, hA, ρ, hρ => by
    rcases split_first g B p hA with hB | ⟨X, a, b, Y, rfl, hX, hab, hY⟩
    · -- every flow is taken from `B`: a product over `B`
      right
      obtain ⟨μ, hμ⟩ := principal_exists ⟨ρ, hρ⟩
      obtain ⟨G, hG, hv⟩ := hL p hs hB μ hμ
      refine ⟨[some G], Nat.le_refl _, hn, fun X hX => ?_, fun x y => ?_⟩
      · rw [List.mem_singleton.mp hX]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem hG)
      · exact (realizes_iff_instance p hs hμ x y).trans (instance_iff_of_variant hv)
    · -- the first flow outside `B` renames `g`
      obtain ⟨hsr, hρr, hpX⟩ := parts_withFront hs hρ
      obtain ⟨X₀, hX₀, hXrel⟩ := partRel_of_part B L hL X hX
        fun x hx => ⟨(hpX x hx).1, ρ, (hpX x hx).2⟩
      rcases n with _ | n
      · omega
      rcases n with _ | n
      · -- one copy of `g` is asked for: the flow `[a, b]` alone
        exact .inl ⟨X, .one a b, Y, rfl, hX, .single hab⟩
      cases Y with
      | none =>
        -- `X, [a, b]`: the signature `[X_0, nothing]`
        right
        refine ⟨[X₀, none], Nat.succ_le_succ (Nat.zero_le _),
          Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)), fun Z hZ => ?_, fun x y => ?_⟩
        · rcases List.mem_cons.mp hZ with rfl | hZ
          · exact hX₀
          · rw [List.mem_singleton.mp hZ]
            exact List.mem_cons_self
        · rw [realizes_withFront]
          constructor
          · rintro ⟨z, hz, hy⟩
            exact ⟨z, y, (hXrel x z).mp hz,
              (instance_iff_of_variant hab).mp ((realizes_one_iff a b z y).mp hy), rfl⟩
          · rintro ⟨z, w, hz, hw, rfl⟩
            exact ⟨z, (hXrel x z).mpr hz,
              (realizes_one_iff a b z _).mpr ((instance_iff_of_variant hab).mpr hw)⟩
      | some q =>
        -- `X, [a, b], q`: recurse on `q`, which holds one copy of `g` fewer
        obtain ⟨-, hsq⟩ := hsr
        have hρq : Solves q.equations ρ := solves_back (q := .one a b) (r := q) hρr
        have hlen : pathLength q ≤ k := by
          have h₁ := pathLength_withFront X (withBack (.one a b) (some q))
          have h₂ : pathLength (withBack (.one a b) (some q)) = pathLength q + 1 := rfl
          omega
        rcases dichotomy g B L hL k (n + 1) q hlen (by omega) hsq hY ρ hρq with
          ⟨X', m', Y', rfl, hX', hm'⟩ | ⟨s, h₁, h₂, h₃, hrel⟩
        · left
          refine ⟨X, .cons a b (withFront X' m'), Y', ?_, hX, ?_⟩
          · show withFront X (Path.cons a b (withFront X' (withBack m' Y'))) = _
            rw [withFront_withBack X' m' Y', cons_withBack]
          · cases X' with
            | none => exact .adjacent hab hm'
            | some x' => exact .through hab hX' hm'
        · right
          cases s with
          | nil => exact absurd h₁ (Nat.not_succ_le_zero 0)
          | cons Y₀ s =>
            refine ⟨X₀ :: Y₀ :: s, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ h₂,
              fun Z hZ => ?_, fun x y => ?_⟩
            · rcases List.mem_cons.mp hZ with rfl | hZ
              · exact hX₀
              · exact h₃ Z hZ
            · rw [realizes_withFront]
              change (∃ z, optRealizes X x z ∧ (Path.cons a b q).realizes z y) ↔ _
              constructor
              · rintro ⟨z, hz, hy⟩
                obtain ⟨w, hw, hwy⟩ := (realizes_cons_iff a b q z y).mp hy
                exact ⟨z, w, (hXrel x z).mp hz, (instance_iff_of_variant hab).mp hw,
                  (hrel w y).mp hwy⟩
              · rintro ⟨z, w, hz, hw, hwy⟩
                exact ⟨z, (hXrel x z).mpr hz, (realizes_cons_iff a b q z y).mpr
                  ⟨w, (instance_iff_of_variant hab).mpr hw, (hrel w y).mpr hwy⟩⟩

/-! ## The certificate, on paths -/

/-- **Proposition "Disjoint flows"(3), on paths, with a bound** (RES-142, being placed in Paper IV
(Resources) Section 7.9, "Two positions per index"; principal products as in Definition 2.4,
RES-005, at main 1bc4e5e9). Let `L`, a list of `ℓ` terms, cover the products over `B`, and let
`N ≥ 1`. If every path `g, W_1, g, …, W_{N-1}, g`, each `W_i` a path taken from `B` or left out,
with fresh scopes, has only disjoint principal products, then a list of
`K + ((K + 1)(|B| + 1))²` terms covers the products over `B ∪ {g}`, with
`K = s + s² + ⋯ + s^N` and `s = ℓ + 1`. -/
theorem certificate_cover (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol))
    (L : List (Term Symbol)) (hL : CoversProducts B L) (N : Nat) (hN : 1 ≤ N)
    (h : ∀ m : Path Symbol, GapShape g (TakenFrom B) N m → m.freshScopes →
      ∀ μ : Nat → Term Symbol, Principal m.equations μ →
      ResourceOverlay.Disjoint (m.first.subst μ) (m.last.subst μ)) :
    ∃ M : List (Term Symbol),
      M.length = powerSum (L.length + 1) N +
        ((powerSum (L.length + 1) N + 1) * (B.length + 1)) ^ 2 ∧
      CoversProducts (g :: B) M := by
  -- the products that are not disjoint: one flow per signature
  have hL' : CoversNotDisjoint (g :: B)
      ((listsUpTo (none :: L.map some) N).map (sigCandidate g)) := by
    intro p hs hA μ hμ hnd
    rcases dichotomy g B L hL (pathLength p) N p (Nat.le_refl _) hN hs hA μ hμ.1 with
      ⟨X, m, Y, rfl, -, hm⟩ | ⟨s, h₁, h₂, h₃, hrel⟩
    · -- a part `g, W_1, g, …, g` is disjoint, so the whole product is
      exfalso
      apply hnd
      obtain ⟨hsmY, hρmY, -⟩ := parts_withFront hs hμ.1
      obtain ⟨hsm, hρm⟩ := parts_withBack hsmY hρmY
      have hs' : (withBack (withFront X m) Y).freshScopes := by
        rw [← withFront_withBack]
        exact hs
      have hρ' : Solves (withBack (withFront X m) Y).equations μ := by
        rw [← withFront_withBack]
        exact hμ.1
      obtain ⟨hsl, hρl⟩ := parts_withBack hs' hρ'
      obtain ⟨μm, hμm⟩ := principal_exists ⟨μ, hρm⟩
      obtain ⟨μl, hμl⟩ := principal_exists ⟨μ, hρl⟩
      obtain ⟨μi, hμi⟩ := principal_exists ⟨μ, hρmY⟩
      exact (disjoint_flows X m Y hs hμ hμm (h m hm hsm μm hμm) hμl hμi).1
    · exact ⟨sigCandidate g s, List.mem_map_of_mem (mem_listsUpTo _ h₃ N h₁ h₂),
        variant_sigCandidate g s hs hμ hrel⟩
  -- the disjoint ones, by part (2)
  obtain ⟨M', hM'len, hM'⟩ := disjoint_products_cover (g :: B) _ hL'
  refine ⟨(listsUpTo (none :: L.map some) N).map (sigCandidate g) ++ M', ?_,
    fun p hs hA μ hμ => ?_⟩
  · rw [List.length_append, hM'len, List.length_map, length_listsUpTo]
    simp only [List.length_cons, List.length_map]
  · by_cases hd : ResourceOverlay.Disjoint (p.first.subst μ) (p.last.subst μ)
    · obtain ⟨F, hF, hv⟩ := hM' p hs hA μ hμ hd
      exact ⟨F, List.mem_append_right _ hF, hv⟩
    · obtain ⟨F, hF, hv⟩ := hL' p hs hA μ hμ hd
      exact ⟨F, List.mem_append_left _ hF, hv⟩

/-- **The certificate at `N` gives it at `N + 1`**: if every path `g, W_1, g, …, W_{N-1}, g`,
`N ≥ 1`, has only disjoint principal products, so does every path with one copy of `g` more, by
part (1). So the `N` of the proposition can always be taken larger. -/
theorem certificate_succ (g : Term Symbol × Term Symbol) (gap : Path Symbol → Prop) {N : Nat}
    (hN : 1 ≤ N)
    (h : ∀ m : Path Symbol, GapShape g gap N m → m.freshScopes →
      ∀ μ : Nat → Term Symbol, Principal m.equations μ →
      ResourceOverlay.Disjoint (m.first.subst μ) (m.last.subst μ)) :
    ∀ m : Path Symbol, GapShape g gap (N + 1) m → m.freshScopes →
      ∀ μ : Nat → Term Symbol, Principal m.equations μ →
      ResourceOverlay.Disjoint (m.first.subst μ) (m.last.subst μ) := by
  -- the last `N` copies of `g` form a part with the shape, after a part in front
  have key : ∀ (k : Nat) (m : Path Symbol), GapShape g gap k m → k = N + 1 →
      ∃ q m₁ : Path Symbol, m = appendPath q m₁ ∧ GapShape g gap N m₁ := by
    intro k m hm hk
    cases hm with
    | single _ => omega
    | @adjacent a b n m₁ _ hm₁ =>
      obtain rfl : n = N := by omega
      exact ⟨.one a b, m₁, rfl, hm₁⟩
    | @through a b n w m₁ _ _ hm₁ =>
      obtain rfl : n = N := by omega
      exact ⟨.cons a b w, m₁, rfl, hm₁⟩
  intro m hm hs μ hμ
  obtain ⟨q, m₁, rfl, hm₁⟩ := key (N + 1) m hm rfl
  obtain ⟨-, hs₁, -⟩ := freshScopes_appendPath hs
  obtain ⟨μ₁, hμ₁⟩ := principal_exists ⟨μ, solves_back hμ.1⟩
  exact (disjoint_absorbs_front q m₁ hs hμ hμ₁ (h m₁ hm₁ hs₁ μ₁ hμ₁)).1

/-! ## From the flows `G_i` to the paths `W_i` -/

/-- **The path `g, W_1, g, …, g` realizes what a path `g, G_1, g, …, g` does**, with each `G_i`
a flow with the property `P`, when `P` holds for every product over `B`: `G_i` is the product of
`W_i`. -/
theorem flows_of_gaps (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol))
    (P : Term Symbol → Term Symbol → Prop)
    (hP : ∀ q : Path Symbol, q.freshScopes → TakenFrom B q → ∀ ν : Nat → Term Symbol,
      Principal q.equations ν → P (q.first.subst ν) (q.last.subst ν))
    {n : Nat} {m : Path Symbol} (hm : GapShape g (TakenFrom B) n m) :
    m.freshScopes → ∀ ρ : Nat → Term Symbol, Solves m.equations ρ →
      ∃ m' : Path Symbol, GapShape g (OneFlow P) n m' ∧
        ∀ x y, m'.realizes x y ↔ m.realizes x y := by
  induction hm with
  | single hab => exact fun _ _ _ => ⟨_, .single hab, fun _ _ => Iff.rfl⟩
  | @adjacent a b n m₁ hab _ ih =>
    intro hs ρ hρ
    obtain ⟨-, hs₁⟩ := hs
    obtain ⟨m₁', h₁, hrel⟩ := ih hs₁ ρ (solves_back (q := .one a b) (r := m₁) hρ)
    refine ⟨.cons a b m₁', .adjacent hab h₁, fun x y => ?_⟩
    rw [realizes_cons_iff, realizes_cons_iff]
    exact exists_congr fun z => and_congr_right fun _ => hrel z y
  | @through a b n w m₁ hab hw _ ih =>
    intro hs ρ hρ
    have hρwm : Solves (appendPath w m₁).equations ρ :=
      solves_back (q := .one a b) (r := appendPath w m₁) hρ
    obtain ⟨-, hswm⟩ := hs
    obtain ⟨hsw, hs₁, -⟩ := freshScopes_appendPath hswm
    obtain ⟨ν, hν⟩ := principal_exists ⟨ρ, solves_front hρwm⟩
    obtain ⟨m₁', h₁, hrel⟩ := ih hs₁ ρ (solves_back hρwm)
    refine ⟨.cons a b (appendPath (.one (w.first.subst ν) (w.last.subst ν)) m₁'),
      .through (w := .one (w.first.subst ν) (w.last.subst ν)) hab
        ⟨_, _, rfl, hP w hsw hw ν hν⟩ h₁, fun x y => ?_⟩
    rw [realizes_cons_iff, realizes_cons_iff]
    refine exists_congr fun z => and_congr_right fun _ => ?_
    rw [realizes_appendPath, realizes_appendPath]
    refine exists_congr fun v => and_congr ?_ (hrel v y)
    rw [realizes_one_iff, realizes_iff_instance w hsw hν]

/-- **The shape `g, G_1, g, …, g` with flows `G_i` is kept under renaming flow by flow**, when
`P` is. -/
theorem gapShape_of_renamed (g : Term Symbol × Term Symbol) (P : Term Symbol → Term Symbol → Prop)
    (hPv : ∀ c d c' d', P c d → Variant (.pair c' d') (.pair c d) → P c' d') {n : Nat}
    {m : Path Symbol} (hm : GapShape g (OneFlow P) n m) :
    ∀ m' : Path Symbol, Renamed m m' → GapShape g (OneFlow P) n m' := by
  induction hm with
  | single hab =>
    intro m' hr
    cases m' with
    | one c d => exact .single (variant_trans hr hab)
    | cons _ _ _ => exact False.elim hr
  | adjacent hab _ ih =>
    intro m' hr
    cases m' with
    | one _ _ => exact False.elim hr
    | cons c d q =>
      obtain ⟨hv, hr'⟩ := hr
      exact .adjacent (variant_trans hv hab) (ih q hr')
  | @through a b n w m₁ hab hw _ ih =>
    intro m' hr
    obtain ⟨c, d, rfl, hcd⟩ := hw
    cases m' with
    | one _ _ => exact False.elim hr
    | cons a' b' q =>
      obtain ⟨hv, hr'⟩ := hr
      cases q with
      | one _ _ => exact False.elim hr'
      | cons c' d' q' =>
        obtain ⟨hv', hr''⟩ := hr'
        exact .through (w := .one c' d') (variant_trans hv hab)
          ⟨c', d', rfl, hPv c d c' d' hcd hv'⟩ (ih q' hr'')

/-- **The hypothesis on the flows `G_i` gives the one on the paths `W_i`**, when `P` holds for
every product over `B` and is kept under renaming: the path `g, G_1, g, …, g`, renamed apart,
realizes what `g, W_1, g, …, g` does, so the two are disjoint together. -/
theorem word_of_flow (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol))
    (P : Term Symbol → Term Symbol → Prop)
    (hP : ∀ q : Path Symbol, q.freshScopes → TakenFrom B q → ∀ ν : Nat → Term Symbol,
      Principal q.equations ν → P (q.first.subst ν) (q.last.subst ν))
    (hPv : ∀ c d c' d', P c d → Variant (.pair c' d') (.pair c d) → P c' d') {N : Nat}
    (h : ∀ m : Path Symbol, GapShape g (OneFlow P) N m → m.freshScopes →
      ∀ μ : Nat → Term Symbol, Principal m.equations μ →
      ResourceOverlay.Disjoint (m.first.subst μ) (m.last.subst μ)) :
    ∀ m : Path Symbol, GapShape g (TakenFrom B) N m → m.freshScopes →
      ∀ μ : Nat → Term Symbol, Principal m.equations μ →
      ResourceOverlay.Disjoint (m.first.subst μ) (m.last.subst μ) := by
  intro m hm hs μ hμ
  obtain ⟨m', hm', hrel⟩ := flows_of_gaps g B P hP hm hs μ hμ.1
  obtain ⟨q, hq, hren, hqrel⟩ := exists_apart m'
  have hqm : ∀ x y, q.realizes x y ↔ m.realizes x y := fun x y => (hqrel x y).trans (hrel x y)
  obtain ⟨ν, hν⟩ := principal_of_realizes hq ((hqm _ _).mpr (m.realizes_of_solves μ hμ.1))
  exact (disjoint_iff_of_realizes_iff hq hs hqm hν hμ).mp
    (h q (gapShape_of_renamed g P hPv hm' q hren) hq ν hν)

/-! ## The proposition -/

/-- **Proposition "Disjoint flows"(3)** (RES-142, being placed in Paper IV (Resources) Section 7.9,
"Two positions per index"; flows and their principal products as in Definition 2.4, RES-005, at
main 1bc4e5e9). Let `A = B ∪ {g}`, where the products over `B` are finitely many, up to renaming,
and let `N ≥ 1`. If every principal product of `g, G_1, g, G_2, …, G_{N-1}, g`, where each `G_i`
is a product over `B` or is left out, is undefined or disjoint, then the products over `A` are
finitely many, up to renaming. Here the flows `g, G_1, g, …` are renamed apart (a path with fresh
scopes), each `g` stands for any renaming of `g`, and each `G_i` for any renaming of a product
over `B`. -/
theorem disjoint_certificate (g : Term Symbol × Term Symbol)
    (B : List (Term Symbol × Term Symbol)) (hB : ∃ L : List (Term Symbol), CoversProducts B L)
    (N : Nat) (hN : 1 ≤ N)
    (h : ∀ m : Path Symbol, GapShape g (OneFlow (ProductOver B)) N m → m.freshScopes →
      ∀ μ : Nat → Term Symbol, Principal m.equations μ →
      ResourceOverlay.Disjoint (m.first.subst μ) (m.last.subst μ)) :
    ∃ M : List (Term Symbol), CoversProducts (g :: B) M := by
  obtain ⟨L, hL⟩ := hB
  obtain ⟨M, -, hM⟩ := certificate_cover g B L hL N hN
    (word_of_flow g B (ProductOver B)
      (fun q hs hq ν hν => ⟨q, hs, hq, ν, hν, Instance.refl _, Instance.refl _⟩)
      (fun _ _ _ _ ⟨q, hs, hq, ν, hν, hv⟩ hv' => ⟨q, hs, hq, ν, hν, variant_trans hv' hv⟩) h)
  exact ⟨M, hM⟩

/-- **Proposition "Disjoint flows"(3) as a finite check** (RES-142, being placed in Paper IV
(Resources) Section 7.9): it is enough that the hypothesis hold when each `G_i` is a member of a
list `L` covering the products over `B` (a renaming of it), or is left out; up to renaming, these
are finitely many principal products, one for each choice of `G_1, …, G_{N-1}`. The products over
`B ∪ {g}` are then covered by `K + ((K + 1)(|B| + 1))²` terms, `K = s + s² + ⋯ + s^N`,
`s = |L| + 1`. -/
theorem disjoint_certificate_of_cover (g : Term Symbol × Term Symbol)
    (B : List (Term Symbol × Term Symbol)) (L : List (Term Symbol)) (hL : CoversProducts B L)
    (N : Nat) (hN : 1 ≤ N)
    (h : ∀ m : Path Symbol, GapShape g (OneFlow fun c d => ∃ G ∈ L, Variant (.pair c d) G) N m →
      m.freshScopes → ∀ μ : Nat → Term Symbol, Principal m.equations μ →
      ResourceOverlay.Disjoint (m.first.subst μ) (m.last.subst μ)) :
    ∃ M : List (Term Symbol),
      M.length = powerSum (L.length + 1) N +
        ((powerSum (L.length + 1) N + 1) * (B.length + 1)) ^ 2 ∧
      CoversProducts (g :: B) M :=
  certificate_cover g B L hL N hN
    (word_of_flow g B _ (fun q hs hq ν hν => hL q hs hq ν hν)
      (fun _ _ _ _ ⟨G, hG, hv⟩ hv' => ⟨G, hG, variant_trans hv' hv⟩) h)

end GradedFlows
end Contraction
