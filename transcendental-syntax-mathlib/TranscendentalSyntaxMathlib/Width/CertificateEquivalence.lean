import TranscendentalSyntaxMathlib.Width.DisjointCertificate
import Mathlib.Data.List.Perm.Subperm

/-!
# The disjoint certificate as an equivalence

Proposition "Disjoint flows", part (3) (RES-142), being placed in Paper IV (Resources) Section 7.9
("Two positions per index"), certifies that the products over `A = B ∪ {g}` are finitely many,
up to renaming, when the products over `B` are: every principal product of
`g, G_1, g, …, G_{N-1}, g`, each `G_i` a product over `B` or left out, is undefined or disjoint
(`disjoint_certificate`). That hypothesis is sufficient, not necessary
(`placed_certificate_not_necessary`: for `A = {1}`, with `1 = [y, y]`, there is one product, and
no product `1 ⋯ 1` is disjoint). With one more alternative it is an equivalence.

* **(3′)** (`CertificatePrime`): every principal product of `g, G_1, g, …, G_{N-1}, g`, each `G_i`
  a product over `B` or left out, is undefined, disjoint, or, up to renaming, a product over `A`
  of a path with fewer than `N` flows outside `B` (`ShortProduct`, `outsideCount`).
* **The equivalence** (`certificate_iff`, on flows `G_i` as placed; `certificate_iff_paths`, on
  paths `W_i` taken from `B`): when the products over `B` are finitely many, the products over
  `A` are finitely many exactly when (3′) holds for some `N ≥ 1`.
* **Sufficiency** (`certificate_prime_cover`), with the bound of `certificate_cover`: by induction
  on the number of flows outside `B`. A path with at least `N` of them has a part
  `g, W_1, g, …, g` (`exists_gapShape`); its product is disjoint, and then so is the whole
  product, by part (1), or it is that of a path with fewer flows outside `B`, which replaces the
  part and keeps the relation of the whole path (`reduce_products`). The products with fewer
  than `N` flows outside `B` realize the relations of signatures (`short_covered`).
* **Necessity** (`certificate_prime_of_cover`), with `N = M + 1` for a cover of `M` terms: of the
  `N` suffixes of `g, W_1, g, …, g` that start with a copy of `g`, two have the same member of
  the cover, so the longer one can be replaced by the shorter one (`classes_or_shortcut`). It
  gives more than (3′): every defined product of the shape is, up to renaming, a product with
  fewer than `N` flows outside `B`; the products over `B` need not be finitely many.
* **Beside the placed (3).** The placed hypothesis is (3′) with the alternative "disjoint" alone
  (`certificatePrime_of_disjoint`), and (3′) with the alternative "short" alone is an equivalence
  too (`certificate_short_iff`).

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `freshScopes`,
`allRules`, `realizes` and `realizes_of_solves`; `ResourceOverlay.Disjoint`;
`ResourceClosure.principal_exists`; `FiniteUnification.Principal`, `Solves`;
`GroundBasis.Instance`, `Variant`, `Instance.refl`; `Term.subst_pair`, `Term.pair.inj`,
`Term.var.inj`. From Lean's library, Batteries and Mathlib: `List.Nodup`, `List.nodup_cons`,
`List.nodup_nil`, `List.Nodup.subperm`, `List.Subperm.length_le`. From this package:
`Width/DisjointFlows.lean` (`appendPath`, `pathLength_pos`, `allRules_appendPath`,
`realizes_appendPath`, `realizes_iff_instance`, `disjoint_iff_realizes`,
`disjoint_iff_rectangle`, `Rectangle`, `disjoint_flows`, `variant_symm`, `variant_trans`,
`withFront`, `withBack`), `Width/DisjointProducts.lean` (`TakenFrom`, `CoversNotDisjoint`,
`disjoint_products_cover`, `realizes_one_iff`, `instance_iff_of_variant`,
`variant_of_instances`), `Width/RenamingApart.lean` (`Renamed`, `apartFrom`, `variant_renameAt`,
`renamed_apartFrom`, `freshScopes_apartFrom`, `realizes_of_renamed`, `exists_apart`,
`realizes_cons_iff`, `principal_of_realizes`, `variant_of_realizes_iff`,
`disjoint_iff_of_realizes_iff`) and `Width/DisjointCertificate.lean` (`CoversProducts`,
`ProductOver`, `OneFlow`, `GapShape`, `OptTaken`, `withFront_withBack`, `cons_withBack`,
`pathLength_withFront`, `parts_withFront`, `parts_withBack`, `split_first`, `dichotomy`,
`sigCandidate`, `variant_sigCandidate`, `listsUpTo`, `mem_listsUpTo`, `length_listsUpTo`,
`powerSum`, `flows_of_gaps`, `gapShape_of_renamed`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure FiniteUnification GroundBasis

universe u
variable {Symbol : Type u}

/-! ## Paths taken from a list -/

theorem allRules_imp {P Q : Term Symbol → Term Symbol → Prop} (h : ∀ a b, P a b → Q a b) :
    ∀ {p : Path Symbol}, p.allRules P → p.allRules Q
  | .one a b, hp => h a b hp
  | .cons a b _, hp => ⟨h a b hp.1, allRules_imp h hp.2⟩

theorem takenFrom_mono {A A' : List (Term Symbol × Term Symbol)} (h : ∀ x ∈ A, x ∈ A')
    {p : Path Symbol} (hp : TakenFrom A p) : TakenFrom A' p :=
  allRules_imp (fun _ _ ⟨k, hk, hv⟩ => ⟨k, h k hk, hv⟩) hp

/-- A path renamed flow by flow from a path taken from `A` is taken from `A`. -/
theorem takenFrom_renamed {A : List (Term Symbol × Term Symbol)} :
    ∀ {p q : Path Symbol}, Renamed p q → TakenFrom A p → TakenFrom A q
  | .one _ _, .one _ _, h, hp => by
    obtain ⟨k, hk, hv⟩ := hp
    exact ⟨k, hk, variant_trans h hv⟩
  | .cons _ _ _, .cons _ _ _, h, hp => by
    obtain ⟨hv, hr⟩ := h
    obtain ⟨⟨k, hk, hk'⟩, hp⟩ := hp
    exact ⟨⟨k, hk, variant_trans hv hk'⟩, takenFrom_renamed hr hp⟩
  | .one _ _, .cons _ _ _, h, _ => False.elim h
  | .cons _ _ _, .one _ _, h, _ => False.elim h

theorem takenFrom_withFront (A : List (Term Symbol × Term Symbol)) (X : Option (Path Symbol))
    (r : Path Symbol) : TakenFrom A (withFront X r) ↔ OptTaken A X ∧ TakenFrom A r := by
  cases X with
  | none => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | some x => exact allRules_appendPath x r _

theorem takenFrom_withBack (A : List (Term Symbol × Term Symbol)) (m : Path Symbol)
    (Y : Option (Path Symbol)) : TakenFrom A (withBack m Y) ↔ TakenFrom A m ∧ OptTaken A Y := by
  cases Y with
  | none => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | some y => exact allRules_appendPath m y _

theorem optTaken_mono {A A' : List (Term Symbol × Term Symbol)} (h : ∀ x ∈ A, x ∈ A') :
    ∀ {X : Option (Path Symbol)}, OptTaken A X → OptTaken A' X
  | none, _ => trivial
  | some _, hx => takenFrom_mono h hx

/-- When `g` is taken from `B`, a path taken from `g :: B` is taken from `B`. -/
theorem takenFrom_of_inside {g : Term Symbol × Term Symbol} {B : List (Term Symbol × Term Symbol)}
    (hg : ∃ h ∈ B, Variant (.pair g.1 g.2) (.pair h.1 h.2)) {p : Path Symbol}
    (hp : TakenFrom (g :: B) p) : TakenFrom B p := by
  refine allRules_imp (fun a b ⟨k, hk, hv⟩ => ?_) hp
  rcases List.mem_cons.mp hk with rfl | hk
  · obtain ⟨h, hh, hgh⟩ := hg
    exact ⟨h, hh, variant_trans hv hgh⟩
  · exact ⟨k, hk, hv⟩

/-! ## Flows outside `B` -/

open Classical in
/-- `0` when the flow `[a, b]` is taken from `B`, and `1` when it is not. -/
noncomputable def outsideOne (B : List (Term Symbol × Term Symbol)) (a b : Term Symbol) : Nat :=
  if ∃ h ∈ B, Variant (.pair a b) (.pair h.1 h.2) then 0 else 1

/-- **The number of flows of a path outside `B`**: those that are not taken from `B`. -/
noncomputable def outsideCount (B : List (Term Symbol × Term Symbol)) : Path Symbol → Nat
  | .one a b => outsideOne B a b
  | .cons a b p => outsideOne B a b + outsideCount B p

/-- The number of flows outside `B` of a part that may be left out. -/
noncomputable def optOutside (B : List (Term Symbol × Term Symbol)) : Option (Path Symbol) → Nat
  | none => 0
  | some x => outsideCount B x

theorem outsideOne_le (B : List (Term Symbol × Term Symbol)) (a b : Term Symbol) :
    outsideOne B a b ≤ 1 := by
  unfold outsideOne
  split <;> omega

theorem outsideOne_of_mem {B : List (Term Symbol × Term Symbol)} {a b : Term Symbol}
    (h : ∃ k ∈ B, Variant (.pair a b) (.pair k.1 k.2)) : outsideOne B a b = 0 := by
  unfold outsideOne
  exact ite_eq_left h

theorem outsideOne_of_not_mem {B : List (Term Symbol × Term Symbol)} {a b : Term Symbol}
    (h : ¬ ∃ k ∈ B, Variant (.pair a b) (.pair k.1 k.2)) : outsideOne B a b = 1 := by
  unfold outsideOne
  exact ite_eq_right h

/-- Renamed flows are outside `B` together. -/
theorem outsideOne_of_variant {B : List (Term Symbol × Term Symbol)} {a b c d : Term Symbol}
    (h : Variant (.pair c d) (.pair a b)) : outsideOne B c d = outsideOne B a b := by
  by_cases hab : ∃ k ∈ B, Variant (.pair a b) (.pair k.1 k.2)
  · obtain ⟨k, hk, hv⟩ := hab
    rw [outsideOne_of_mem ⟨k, hk, hv⟩, outsideOne_of_mem ⟨k, hk, variant_trans h hv⟩]
  · rw [outsideOne_of_not_mem hab, outsideOne_of_not_mem fun ⟨k, hk, hv⟩ =>
      hab ⟨k, hk, variant_trans (variant_symm h) hv⟩]

theorem outsideCount_appendPath (B : List (Term Symbol × Term Symbol)) (q r : Path Symbol) :
    outsideCount B (appendPath q r) = outsideCount B q + outsideCount B r := by
  induction q with
  | one a b => rfl
  | cons a b q ih =>
    change outsideOne B a b + outsideCount B (appendPath q r) =
      outsideOne B a b + outsideCount B q + outsideCount B r
    rw [ih, Nat.add_assoc]

theorem outsideCount_withFront (B : List (Term Symbol × Term Symbol)) (X : Option (Path Symbol))
    (r : Path Symbol) : outsideCount B (withFront X r) = optOutside B X + outsideCount B r := by
  cases X with
  | none => exact (Nat.zero_add _).symm
  | some x => exact outsideCount_appendPath B x r

theorem outsideCount_withBack (B : List (Term Symbol × Term Symbol)) (m : Path Symbol)
    (Y : Option (Path Symbol)) : outsideCount B (withBack m Y) = outsideCount B m + optOutside B Y := by
  cases Y with
  | none => exact (Nat.add_zero _).symm
  | some y => exact outsideCount_appendPath B m y

/-- A path taken from `B` has no flow outside `B`. -/
theorem outsideCount_of_takenFrom {B : List (Term Symbol × Term Symbol)} :
    ∀ {p : Path Symbol}, TakenFrom B p → outsideCount B p = 0
  | .one _ _, h => outsideOne_of_mem h
  | .cons _ _ _, h => by
    change outsideOne B _ _ + outsideCount B _ = 0
    rw [outsideOne_of_mem h.1, outsideCount_of_takenFrom h.2]

theorem optOutside_of_optTaken {B : List (Term Symbol × Term Symbol)} :
    ∀ {X : Option (Path Symbol)}, OptTaken B X → optOutside B X = 0
  | none, _ => rfl
  | some _, h => outsideCount_of_takenFrom h

/-- Paths renamed flow by flow have the same number of flows outside `B`. -/
theorem outsideCount_renamed {B : List (Term Symbol × Term Symbol)} :
    ∀ {p q : Path Symbol}, Renamed p q → outsideCount B q = outsideCount B p
  | .one _ _, .one _ _, h => outsideOne_of_variant h
  | .cons _ _ _, .cons _ _ _, h => by
    change outsideOne B _ _ + outsideCount B _ = outsideOne B _ _ + outsideCount B _
    rw [outsideOne_of_variant h.1, outsideCount_renamed h.2]
  | .one _ _, .cons _ _ _, h => False.elim h
  | .cons _ _ _, .one _ _, h => False.elim h

/-- A path taken from `g :: B` with a flow outside `B`: then `g` is not taken from `B`. -/
theorem outside_of_count {g : Term Symbol × Term Symbol} {B : List (Term Symbol × Term Symbol)}
    {p : Path Symbol} (hp : TakenFrom (g :: B) p) (hc : 1 ≤ outsideCount B p) :
    ¬ ∃ h ∈ B, Variant (.pair g.1 g.2) (.pair h.1 h.2) := fun hg => by
  rw [outsideCount_of_takenFrom (takenFrom_of_inside hg hp)] at hc
  exact absurd hc (by omega)

/-! ## The shape `g, W_1, g, …, g`, counted -/

/-- A path `g, W_1, g, …, g`, each `W_i` taken from `B`, is taken from `g :: B`. -/
theorem takenFrom_gapShape {g : Term Symbol × Term Symbol} {B : List (Term Symbol × Term Symbol)}
    {n : Nat} {m : Path Symbol} (hm : GapShape g (TakenFrom B) n m) : TakenFrom (g :: B) m := by
  induction hm with
  | single hab => exact ⟨g, List.mem_cons_self, hab⟩
  | adjacent hab _ ih => exact ⟨⟨g, List.mem_cons_self, hab⟩, ih⟩
  | @through a b n w m₁ hab hw _ ih =>
    exact ⟨⟨g, List.mem_cons_self, hab⟩, (allRules_appendPath w m₁ _).mpr
      ⟨takenFrom_mono (fun _ hx => List.mem_cons_of_mem _ hx) hw, ih⟩⟩

/-- **A path `g, W_1, g, …, g` with `n` copies of `g` has `n` flows outside `B`**, when `g` is
not taken from `B`. -/
theorem outsideCount_gapShape {g : Term Symbol × Term Symbol}
    {B : List (Term Symbol × Term Symbol)} (hg : ¬ ∃ h ∈ B, Variant (.pair g.1 g.2) (.pair h.1 h.2))
    {n : Nat} {m : Path Symbol} (hm : GapShape g (TakenFrom B) n m) : outsideCount B m = n := by
  have hout : ∀ {a b : Term Symbol}, Variant (.pair a b) (.pair g.1 g.2) → outsideOne B a b = 1 :=
    fun hab => outsideOne_of_not_mem fun ⟨k, hk, hv⟩ =>
      hg ⟨k, hk, variant_trans (variant_symm hab) hv⟩
  induction hm with
  | single hab => exact hout hab
  | @adjacent a b n m₁ hab _ ih =>
    change outsideOne B a b + outsideCount B m₁ = n + 1
    rw [hout hab, ih, Nat.add_comm]
  | @through a b n w m₁ hab hw _ ih =>
    change outsideOne B a b + outsideCount B (appendPath w m₁) = n + 1
    rw [hout hab, outsideCount_appendPath, outsideCount_of_takenFrom hw, ih]
    omega

/-- **A path taken from `g :: B` with at least `n ≥ 1` flows outside `B` has a part
`g, W_1, g, …, W_{n-1}, g`**, each `W_i` taken from `B` or left out, after a part taken from
`B`. -/
theorem exists_gapShape (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol)) :
    ∀ (k : Nat) (p : Path Symbol), pathLength p ≤ k → TakenFrom (g :: B) p →
      ∀ n : Nat, 1 ≤ n → n ≤ outsideCount B p →
      ∃ (X : Option (Path Symbol)) (m : Path Symbol) (Y : Option (Path Symbol)),
        p = withFront X (withBack m Y) ∧ OptTaken B X ∧ GapShape g (TakenFrom B) n m
  | 0, p, hk, _, _, _, _ => absurd hk (by have := pathLength_pos p; omega)
  | k + 1, p, hk, hA, n, hn, hc => by
    rcases split_first g B p hA with hB | ⟨X, a, b, Y, rfl, hX, hab, hY⟩
    · rw [outsideCount_of_takenFrom hB] at hc
      omega
    · rw [outsideCount_withFront, outsideCount_withBack, optOutside_of_optTaken hX] at hc
      have h₁ : outsideCount B (.one a b) ≤ 1 := outsideOne_le B a b
      rcases n with _ | n
      · omega
      rcases n with _ | n
      · exact ⟨X, .one a b, Y, rfl, hX, .single hab⟩
      cases Y with
      | none => exact absurd hc (by simp only [optOutside]; omega)
      | some q =>
        have hlen : pathLength q ≤ k := by
          have h₂ := pathLength_withFront X (withBack (.one a b) (some q))
          have h₃ : pathLength (withBack (.one a b) (some q)) = pathLength q + 1 := rfl
          omega
        have hcq : n + 1 ≤ outsideCount B q := by simp only [optOutside] at hc; omega
        obtain ⟨X', m', Y', rfl, hX', hm'⟩ := exists_gapShape g B k q hlen hY (n + 1) (by omega) hcq
        refine ⟨X, .cons a b (withFront X' m'), Y', ?_, hX, ?_⟩
        · show withFront X (Path.cons a b (withFront X' (withBack m' Y'))) = _
          rw [withFront_withBack X' m' Y', cons_withBack]
        · cases X' with
          | none => exact .adjacent hab hm'
          | some x' => exact .through hab hX' hm'

/-! ## (3′): undefined, disjoint, or a product with fewer flows outside `B` -/

/-- The relation `R` is realized, with fresh scopes, by a path taken from `g :: B` with fewer than
`n` flows outside `B`. -/
def RelBelow (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol)) (n : Nat)
    (R : Term Symbol → Term Symbol → Prop) : Prop :=
  ∃ q : Path Symbol, q.freshScopes ∧ TakenFrom (g :: B) q ∧ outsideCount B q < n ∧
    ∀ x y, q.realizes x y ↔ R x y

/-- **The flow `[c, d]` is, up to renaming, a product over `g :: B` of a path with fewer than `N`
flows outside `B`.** -/
def ShortProduct (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol)) (N : Nat)
    (c d : Term Symbol) : Prop :=
  ∃ q : Path Symbol, q.freshScopes ∧ TakenFrom (g :: B) q ∧ outsideCount B q < N ∧
    ∃ ν : Nat → Term Symbol, Principal q.equations ν ∧
      Variant (.pair c d) (.pair (q.first.subst ν) (q.last.subst ν))

/-- **(3′)**: every principal product of a path `g, W_1, g, …, W_{N-1}, g` with fresh scopes,
each `W_i` with the property `gap` or left out, is disjoint, or, up to renaming, a product over
`g :: B` of a path with fewer than `N` flows outside `B`. An undefined product has no principal
unifier. -/
def CertificatePrime (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol))
    (gap : Path Symbol → Prop) (N : Nat) : Prop :=
  ∀ m : Path Symbol, GapShape g gap N m → m.freshScopes → ∀ μ : Nat → Term Symbol,
    Principal m.equations μ →
    ResourceOverlay.Disjoint (m.first.subst μ) (m.last.subst μ) ∨
      ShortProduct g B N (m.first.subst μ) (m.last.subst μ)

/-- Renamed flows are disjoint together. -/
theorem disjoint_of_variant {c d c' d' : Term Symbol} (h : Variant (.pair c' d') (.pair c d))
    (hd : ResourceOverlay.Disjoint c d) : ResourceOverlay.Disjoint c' d' :=
  (disjoint_iff_rectangle c' d').mpr (Rectangle.congr (fun _ _ => (instance_iff_of_variant h).symm)
    ((disjoint_iff_rectangle c d).mp hd))

theorem shortProduct_of_variant {g : Term Symbol × Term Symbol}
    {B : List (Term Symbol × Term Symbol)} {N : Nat} {c d c' d' : Term Symbol}
    (h : Variant (.pair c' d') (.pair c d)) (hs : ShortProduct g B N c d) :
    ShortProduct g B N c' d' := by
  obtain ⟨q, hq, hqA, hqc, ν, hν, hv⟩ := hs
  exact ⟨q, hq, hqA, hqc, ν, hν, variant_trans h hv⟩

/-- A product with the relation of a path realized below `N` is a short product. -/
theorem shortProduct_of_relBelow {g : Term Symbol × Term Symbol}
    {B : List (Term Symbol × Term Symbol)} {N : Nat} {m : Path Symbol} (hm : m.freshScopes)
    {μ : Nat → Term Symbol} (hμ : Principal m.equations μ) (h : RelBelow g B N m.realizes) :
    ShortProduct g B N (m.first.subst μ) (m.last.subst μ) := by
  obtain ⟨q, hq, hqA, hqc, hqm⟩ := h
  obtain ⟨ν, hν⟩ := principal_of_realizes hq ((hqm _ _).mpr (m.realizes_of_solves μ hμ.1))
  exact ⟨q, hq, hqA, hqc, ν, hν,
    variant_of_realizes_iff hm hq (fun x y => (hqm x y).symm) hμ hν⟩

/-! ## Sufficiency -/

/-- **Every product over `g :: B` is disjoint or a short product**, under (3′) on paths: by
induction on the number of flows outside `B`. A path with at least `N` of them has a part
`g, W_1, g, …, g`; if its product is disjoint, so is the whole product (part (1)); otherwise it
is that of a path with fewer flows outside `B`, which replaces the part, renamed apart, and keeps
the relation of the whole path. -/
theorem reduce_products (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol))
    (N : Nat) (hN : 1 ≤ N) (h : CertificatePrime g B (TakenFrom B) N) :
    ∀ (c : Nat) (p : Path Symbol), outsideCount B p ≤ c → p.freshScopes →
      TakenFrom (g :: B) p → ∀ μ : Nat → Term Symbol, Principal p.equations μ →
      ResourceOverlay.Disjoint (p.first.subst μ) (p.last.subst μ) ∨
        ShortProduct g B N (p.first.subst μ) (p.last.subst μ)
  | 0, p, hc, hs, hA, μ, hμ => .inr ⟨p, hs, hA, by omega, μ, hμ, Instance.refl _, Instance.refl _⟩
  | c + 1, p, hc, hs, hA, μ, hμ => by
    by_cases hlt : outsideCount B p < N
    · exact .inr ⟨p, hs, hA, hlt, μ, hμ, Instance.refl _, Instance.refl _⟩
    have hge : N ≤ outsideCount B p := by omega
    obtain ⟨X, m, Y, rfl, hX, hm⟩ := exists_gapShape g B _ _ (Nat.le_refl _) hA N hN hge
    have hg := outside_of_count hA (by omega)
    obtain ⟨hsmY, hρmY, -⟩ := parts_withFront hs hμ.1
    obtain ⟨hsm, hρm⟩ := parts_withBack hsmY hρmY
    obtain ⟨μm, hμm⟩ := principal_exists ⟨μ, hρm⟩
    rcases h m hm hsm μm hμm with hd | ⟨q, hq, hqA, hqc, ν, hν, hv⟩
    · -- the part is disjoint, so the whole product is (part (1))
      left
      have hs' : (withBack (withFront X m) Y).freshScopes := by
        rw [← withFront_withBack]
        exact hs
      have hρ' : Solves (withBack (withFront X m) Y).equations μ := by
        rw [← withFront_withBack]
        exact hμ.1
      obtain ⟨-, hρl⟩ := parts_withBack hs' hρ'
      obtain ⟨μl, hμl⟩ := principal_exists ⟨μ, hρl⟩
      obtain ⟨μi, hμi⟩ := principal_exists ⟨μ, hρmY⟩
      exact (disjoint_flows X m Y hs hμ hμm hd hμl hμi).1
    · -- the part has the product of `q`, with fewer flows outside `B`: replace it
      have hmq : ∀ x y, q.realizes x y ↔ m.realizes x y := fun x y => by
        rw [realizes_iff_instance m hsm hμm, realizes_iff_instance q hq hν]
        exact (instance_iff_of_variant hv).symm
      have hrel : ∀ x y, (withFront X (withBack q Y)).realizes x y ↔
          (withFront X (withBack m Y)).realizes x y := by
        intro x y
        simp only [realizes_withFront, realizes_withBack, hmq]
      obtain ⟨r, hr, hren, hrr⟩ := exists_apart (withFront X (withBack q Y))
      have hrA : TakenFrom (g :: B) r := by
        refine takenFrom_renamed hren ?_
        rw [takenFrom_withFront, takenFrom_withBack] at hA ⊢
        exact ⟨hA.1, hqA, hA.2.2⟩
      have hrc : outsideCount B r < outsideCount B (withFront X (withBack m Y)) := by
        rw [outsideCount_renamed hren, outsideCount_withFront, outsideCount_withBack,
          outsideCount_withFront, outsideCount_withBack, outsideCount_gapShape hg hm]
        omega
      have hrp : ∀ x y, r.realizes x y ↔ (withFront X (withBack m Y)).realizes x y :=
        fun x y => (hrr x y).trans (hrel x y)
      obtain ⟨ν', hν'⟩ := principal_of_realizes hr ((hrp _ _).mpr
        ((withFront X (withBack m Y)).realizes_of_solves μ hμ.1))
      have hvar := variant_of_realizes_iff hs hr (fun x y => (hrp x y).symm) hμ hν'
      rcases reduce_products g B N hN h c r (by omega) hr hrA ν' hν' with hd' | hsp
      · exact .inl ((disjoint_iff_of_realizes_iff hs hr (fun x y => (hrp x y).symm) hμ hν').mpr hd')
      · exact .inr (shortProduct_of_variant hvar hsp)

/-- **A short product is covered by the signatures**: a path taken from `g :: B` with fewer than
`N` flows outside `B` realizes the relation `X_0 g X_1 ⋯ g X_r`, `r < N`, of a signature whose
parts are members of a cover `L` of the products over `B`, or nothing. -/
theorem short_covered (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol))
    (L : List (Term Symbol)) (hL : CoversProducts B L) (N : Nat) (hN : 1 ≤ N) {c d : Term Symbol}
    (h : ShortProduct g B N c d) :
    ∃ F ∈ (listsUpTo (none :: L.map some) N).map (sigCandidate g), Variant (.pair c d) F := by
  obtain ⟨q, hq, hqA, hqc, ν, hν, hv⟩ := h
  by_cases hg : ∃ h ∈ B, Variant (.pair g.1 g.2) (.pair h.1 h.2)
  · -- `g` is taken from `B`: `q` is a path over `B`
    obtain ⟨G, hG, hvG⟩ := hL q hq (takenFrom_of_inside hg hqA) ν hν
    have hmem : [some G] ∈ listsUpTo (none :: L.map some) N :=
      mem_listsUpTo _ (fun X hX => by
        rw [List.mem_singleton.mp hX]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem hG)) N (Nat.le_refl _) hN
    refine ⟨sigCandidate g [some G], List.mem_map_of_mem hmem,
      variant_trans hv (variant_sigCandidate g [some G] hq hν fun x y => ?_)⟩
    exact (realizes_iff_instance q hq hν x y).trans (instance_iff_of_variant hvG)
  · rcases dichotomy g B L hL (pathLength q) N q (Nat.le_refl _) hN hq hqA ν hν.1 with
      ⟨X, m, Y, rfl, -, hm⟩ | ⟨s, h₁, h₂, h₃, hrel⟩
    · rw [outsideCount_withFront, outsideCount_withBack, outsideCount_gapShape hg hm] at hqc
      omega
    · exact ⟨sigCandidate g s, List.mem_map_of_mem (mem_listsUpTo _ h₃ N h₁ h₂),
        variant_trans hv (variant_sigCandidate g s hq hν hrel)⟩

/-- **(3′) suffices, on paths, with a bound** (Proposition "Disjoint flows"(3), RES-142, being
placed in Paper IV (Resources) Section 7.9, with one more alternative; principal products as in
Definition 2.4, RES-005, at main 1bc4e5e9). Let `L`, a list of `ℓ` terms, cover the products over
`B`, and `N ≥ 1`. If every principal product of a path `g, W_1, g, …, W_{N-1}, g` with fresh
scopes, each `W_i` taken from `B` or left out, is disjoint or, up to renaming, a product over
`g :: B` of a path with fewer than `N` flows outside `B`, then a list of
`K + ((K + 1)(|B| + 1))²` terms covers the products over `g :: B`, with `K = s + s² + ⋯ + s^N` and
`s = ℓ + 1`: the bound of `certificate_cover`. -/
theorem certificate_prime_cover (g : Term Symbol × Term Symbol)
    (B : List (Term Symbol × Term Symbol)) (L : List (Term Symbol)) (hL : CoversProducts B L)
    (N : Nat) (hN : 1 ≤ N) (h : CertificatePrime g B (TakenFrom B) N) :
    ∃ M : List (Term Symbol),
      M.length = powerSum (L.length + 1) N +
        ((powerSum (L.length + 1) N + 1) * (B.length + 1)) ^ 2 ∧
      CoversProducts (g :: B) M := by
  have hL' : CoversNotDisjoint (g :: B)
      ((listsUpTo (none :: L.map some) N).map (sigCandidate g)) := by
    intro p hs hA μ hμ hnd
    rcases reduce_products g B N hN h _ p (Nat.le_refl _) hs hA μ hμ with hd | hsp
    · exact absurd hd hnd
    · exact short_covered g B L hL N hN hsp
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

/-- **From the flows `G_i` to the paths `W_i`, for a property kept under renaming**: if every
principal product of `g, G_1, g, …, g`, each `G_i` a flow with the property `P`, has the property
`Φ`, so has every principal product of `g, W_1, g, …, g`, each `W_i` a path taken from `B`, when
`P` holds for every product over `B` and both properties are kept under renaming. With `Φ` "disjoint"
this is `word_of_flow`. -/
theorem gapShape_transfer (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol))
    (P : Term Symbol → Term Symbol → Prop)
    (hP : ∀ q : Path Symbol, q.freshScopes → TakenFrom B q → ∀ ν : Nat → Term Symbol,
      Principal q.equations ν → P (q.first.subst ν) (q.last.subst ν))
    (hPv : ∀ c d c' d', P c d → Variant (.pair c' d') (.pair c d) → P c' d')
    (Φ : Term Symbol → Term Symbol → Prop)
    (hΦ : ∀ c d c' d', Φ c d → Variant (.pair c' d') (.pair c d) → Φ c' d') {N : Nat}
    (h : ∀ m : Path Symbol, GapShape g (OneFlow P) N m → m.freshScopes →
      ∀ μ : Nat → Term Symbol, Principal m.equations μ → Φ (m.first.subst μ) (m.last.subst μ)) :
    ∀ m : Path Symbol, GapShape g (TakenFrom B) N m → m.freshScopes →
      ∀ μ : Nat → Term Symbol, Principal m.equations μ → Φ (m.first.subst μ) (m.last.subst μ) := by
  intro m hm hs μ hμ
  obtain ⟨m', hm', hrel⟩ := flows_of_gaps g B P hP hm hs μ hμ.1
  obtain ⟨q, hq, hren, hqrel⟩ := exists_apart m'
  have hqm : ∀ x y, q.realizes x y ↔ m.realizes x y := fun x y => (hqrel x y).trans (hrel x y)
  obtain ⟨ν, hν⟩ := principal_of_realizes hq ((hqm _ _).mpr (m.realizes_of_solves μ hμ.1))
  exact hΦ _ _ _ _ (h q (gapShape_of_renamed g P hPv hm' q hren) hq ν hν)
    (variant_of_realizes_iff hs hq (fun x y => (hqm x y).symm) hμ hν)

/-- (3′) on the flows `G_i`, as placed, gives (3′) on the paths `W_i`. -/
theorem certificatePrime_of_flows (g : Term Symbol × Term Symbol)
    (B : List (Term Symbol × Term Symbol)) {N : Nat}
    (h : CertificatePrime g B (OneFlow (ProductOver B)) N) :
    CertificatePrime g B (TakenFrom B) N :=
  gapShape_transfer g B (ProductOver B)
    (fun q hs hq ν hν => ⟨q, hs, hq, ν, hν, Instance.refl _, Instance.refl _⟩)
    (fun _ _ _ _ ⟨q, hs, hq, ν, hν, hv⟩ hv' => ⟨q, hs, hq, ν, hν, variant_trans hv' hv⟩)
    (fun c d => ResourceOverlay.Disjoint c d ∨ ShortProduct g B N c d)
    (fun _ _ _ _ hΦ hv => hΦ.imp (disjoint_of_variant hv) (shortProduct_of_variant hv)) h

/-! ## Necessity -/

/-- A part in front: if `m₁` is realized below `n`, so is `P` followed by `m₁` below `n + 1`, when
`P` realizes what a path `P'` taken from `g :: B` with at most one flow outside `B` does. -/
theorem relBelow_front {g : Term Symbol × Term Symbol} {B : List (Term Symbol × Term Symbol)}
    {P P' m₁ : Path Symbol} {n : Nat} (hP' : TakenFrom (g :: B) P') (hc : outsideCount B P' ≤ 1)
    (hPP : ∀ x y, P'.realizes x y ↔ P.realizes x y) (h : RelBelow g B n m₁.realizes) :
    RelBelow g B (n + 1) (appendPath P m₁).realizes := by
  obtain ⟨q₁, -, hq₁A, hq₁c, hq₁r⟩ := h
  obtain ⟨r, hr, hren, hrr⟩ := exists_apart (appendPath P' q₁)
  refine ⟨r, hr, takenFrom_renamed hren ((allRules_appendPath P' q₁ _).mpr ⟨hP', hq₁A⟩), ?_,
    fun x y => ?_⟩
  · rw [outsideCount_renamed hren, outsideCount_appendPath]
    omega
  · rw [hrr, realizes_appendPath, realizes_appendPath]
    exact exists_congr fun z => and_congr (hPP x z) (hq₁r z y)

/-- **A path `g, W_1, g, …, g` with `n` copies of `g` realizes what a path taken from `g :: B`
with at most `n` flows outside `B` does**, when each part `W_i` realizes what a path taken from
`B` does. -/
theorem exists_over_of_gapShape {g : Term Symbol × Term Symbol}
    {B : List (Term Symbol × Term Symbol)} {gap : Path Symbol → Prop}
    (hgap : ∀ w, gap w → ∃ q : Path Symbol, TakenFrom B q ∧ ∀ x y, q.realizes x y ↔ w.realizes x y)
    {n : Nat} {m : Path Symbol} (hm : GapShape g gap n m) :
    ∃ q : Path Symbol, TakenFrom (g :: B) q ∧ outsideCount B q ≤ n ∧
      ∀ x y, q.realizes x y ↔ m.realizes x y := by
  induction hm with
  | @single a b hab =>
    exact ⟨.one a b, ⟨g, List.mem_cons_self, hab⟩, outsideOne_le B a b, fun _ _ => Iff.rfl⟩
  | @adjacent a b n m₁ hab _ ih =>
    obtain ⟨q₁, hq₁, hc₁, hr₁⟩ := ih
    refine ⟨.cons a b q₁, ⟨⟨g, List.mem_cons_self, hab⟩, hq₁⟩, ?_, fun x y => ?_⟩
    · change outsideOne B a b + outsideCount B q₁ ≤ n + 1
      have := outsideOne_le B a b
      omega
    · rw [realizes_cons_iff, realizes_cons_iff]
      exact exists_congr fun z => and_congr_right fun _ => hr₁ z y
  | @through a b n w m₁ hab hw _ ih =>
    obtain ⟨q₁, hq₁, hc₁, hr₁⟩ := ih
    obtain ⟨qw, hqw, hrw⟩ := hgap w hw
    refine ⟨.cons a b (appendPath qw q₁), ⟨⟨g, List.mem_cons_self, hab⟩,
      (allRules_appendPath qw q₁ _).mpr
        ⟨takenFrom_mono (fun _ hx => List.mem_cons_of_mem _ hx) hqw, hq₁⟩⟩, ?_, fun x y => ?_⟩
    · change outsideOne B a b + outsideCount B (appendPath qw q₁) ≤ n + 1
      rw [outsideCount_appendPath, outsideCount_of_takenFrom hqw]
      have := outsideOne_le B a b
      omega
    · rw [realizes_cons_iff, realizes_cons_iff]
      refine exists_congr fun z => and_congr_right fun _ => ?_
      rw [realizes_appendPath, realizes_appendPath]
      exact exists_congr fun v => and_congr (hrw z v) (hr₁ v y)

/-- The same, renamed apart: the relation of `g, W_1, g, …, g` is realized below `n + 1`. -/
theorem relBelow_of_gapShape {g : Term Symbol × Term Symbol}
    {B : List (Term Symbol × Term Symbol)} {gap : Path Symbol → Prop}
    (hgap : ∀ w, gap w → ∃ q : Path Symbol, TakenFrom B q ∧ ∀ x y, q.realizes x y ↔ w.realizes x y)
    {n : Nat} {m : Path Symbol} (hm : GapShape g gap n m) : RelBelow g B (n + 1) m.realizes := by
  obtain ⟨q, hq, hc, hr⟩ := exists_over_of_gapShape hgap hm
  obtain ⟨r, hr', hren, hrr⟩ := exists_apart q
  refine ⟨r, hr', takenFrom_renamed hren hq, ?_, fun x y => (hrr x y).trans (hr x y)⟩
  rw [outsideCount_renamed hren]
  omega

/-- A relation realized below `n` by a solvable path is, when a list `M` covers the products over
`g :: B`, the instances of a member of `M`. -/
theorem class_of_relBelow {g : Term Symbol × Term Symbol} {B : List (Term Symbol × Term Symbol)}
    {M : List (Term Symbol)} (hM : CoversProducts (g :: B) M) {n : Nat}
    {R : Term Symbol → Term Symbol → Prop} (h : RelBelow g B n R) (hR : ∃ x y, R x y) :
    ∃ G ∈ M, ∀ x y, Instance (.pair x y) G ↔ R x y := by
  obtain ⟨q, hq, hqA, -, hqR⟩ := h
  obtain ⟨x, y, hxy⟩ := hR
  obtain ⟨ν, hν⟩ := principal_of_realizes hq ((hqR x y).mpr hxy)
  obtain ⟨G, hG, hv⟩ := hM q hq hqA ν hν
  exact ⟨G, hG, fun x y => (instance_iff_of_variant hv).symm.trans
    ((realizes_iff_instance q hq hν x y).symm.trans (hqR x y))⟩

/-- **The pigeonhole on the suffixes.** For a path `g, W_1, g, …, g` with `n` copies of `g` that
realizes some pair, either its relation is realized below `n`, or its `n` suffixes that start
with a copy of `g` have `n` different members of the cover `M`, each with its instances realized
below `n + 1`. -/
theorem classes_or_shortcut {g : Term Symbol × Term Symbol} {B : List (Term Symbol × Term Symbol)}
    {gap : Path Symbol → Prop}
    (hgap : ∀ w, gap w → ∃ q : Path Symbol, TakenFrom B q ∧ ∀ x y, q.realizes x y ↔ w.realizes x y)
    {M : List (Term Symbol)} (hM : CoversProducts (g :: B) M) {n : Nat} {m : Path Symbol}
    (hm : GapShape g gap n m) (hr : ∃ x y, m.realizes x y) :
    RelBelow g B n m.realizes ∨
      ∃ cls : List (Term Symbol), cls.length = n ∧ cls.Nodup ∧ (∀ G ∈ cls, G ∈ M) ∧
        ∀ G ∈ cls, RelBelow g B (n + 1) fun x y => Instance (.pair x y) G := by
  -- the member of the cover of `m` itself
  have hclass : ∀ {k : Nat} {m : Path Symbol}, GapShape g gap k m → (∃ x y, m.realizes x y) →
      ∃ G ∈ M, RelBelow g B (k + 1) (fun x y => Instance (.pair x y) G) ∧
        ∀ x y, Instance (.pair x y) G ↔ m.realizes x y := by
    intro k m hm hr
    have hb := relBelow_of_gapShape hgap hm
    obtain ⟨G, hG, hGm⟩ := class_of_relBelow hM hb hr
    obtain ⟨q, hq, hqA, hqc, hqr⟩ := hb
    exact ⟨G, hG, ⟨q, hq, hqA, hqc, fun x y => (hqr x y).trans (hGm x y).symm⟩, hGm⟩
  -- a step: `m` is `P` followed by `m₁`, with `P` realized by a path with one flow outside `B`
  have hstep : ∀ {k : Nat} {P P' m₁ : Path Symbol}, GapShape g gap (k + 1) (appendPath P m₁) →
      TakenFrom (g :: B) P' → outsideCount B P' ≤ 1 → (∀ x y, P'.realizes x y ↔ P.realizes x y) →
      (∃ x y, (appendPath P m₁).realizes x y) →
      (RelBelow g B k m₁.realizes ∨
        ∃ cls : List (Term Symbol), cls.length = k ∧ cls.Nodup ∧ (∀ G ∈ cls, G ∈ M) ∧
          ∀ G ∈ cls, RelBelow g B (k + 1) fun x y => Instance (.pair x y) G) →
      RelBelow g B (k + 1) (appendPath P m₁).realizes ∨
        ∃ cls : List (Term Symbol), cls.length = k + 1 ∧ cls.Nodup ∧ (∀ G ∈ cls, G ∈ M) ∧
          ∀ G ∈ cls, RelBelow g B (k + 1 + 1) fun x y => Instance (.pair x y) G := by
    intro k P P' m₁ hm hP' hc hPP hr ih
    rcases ih with hb | ⟨cls, hlen, hnd, hsub, hcls⟩
    · exact .inl (relBelow_front hP' hc hPP hb)
    obtain ⟨G, hG, hGb, hGm⟩ := hclass hm hr
    by_cases hGc : G ∈ cls
    · -- a shorter suffix has the same member: it replaces `m`
      left
      obtain ⟨q, hq, hqA, hqc, hqr⟩ := hcls G hGc
      exact ⟨q, hq, hqA, hqc, fun x y => (hqr x y).trans (hGm x y)⟩
    · right
      refine ⟨G :: cls, by rw [List.length_cons, hlen], List.nodup_cons.mpr ⟨hGc, hnd⟩,
        fun G' hG' => ?_, fun G' hG' => ?_⟩
      · rcases List.mem_cons.mp hG' with rfl | hG'
        · exact hG
        · exact hsub G' hG'
      · rcases List.mem_cons.mp hG' with rfl | hG'
        · exact hGb
        · obtain ⟨q, hq, hqA, hqc, hqr⟩ := hcls G' hG'
          exact ⟨q, hq, hqA, by omega, hqr⟩
  induction hm with
  | @single a b hab =>
    obtain ⟨G, hG, hGb, -⟩ := hclass (.single hab) hr
    refine .inr ⟨[G], rfl, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun G' hG' => ?_, fun G' hG' => ?_⟩
    · rw [List.mem_singleton.mp hG']
      exact hG
    · rw [List.mem_singleton.mp hG']
      exact hGb
  | @adjacent a b k m₁ hab hm₁ ih =>
    obtain ⟨x, y, hxy⟩ := hr
    obtain ⟨z, -, hzy⟩ := (realizes_cons_iff a b m₁ x y).mp hxy
    have hP : TakenFrom (g :: B) (.one a b) := ⟨g, List.mem_cons_self, hab⟩
    exact hstep (P := .one a b) (P' := .one a b) (.adjacent hab hm₁) hP
      (outsideOne_le B a b) (fun _ _ => Iff.rfl) ⟨x, y, hxy⟩ (ih ⟨z, y, hzy⟩)
  | @through a b k w m₁ hab hw hm₁ ih =>
    obtain ⟨x, y, hxy⟩ := hr
    obtain ⟨z, -, hzy⟩ := (realizes_cons_iff a b (appendPath w m₁) x y).mp hxy
    obtain ⟨v, -, hvy⟩ := (realizes_appendPath w m₁ z y).mp hzy
    obtain ⟨qw, hqw, hrw⟩ := hgap w hw
    have hP : TakenFrom (g :: B) (.cons a b qw) :=
      ⟨⟨g, List.mem_cons_self, hab⟩, takenFrom_mono (fun _ hx => List.mem_cons_of_mem _ hx) hqw⟩
    refine hstep (P := .cons a b w) (P' := .cons a b qw) (.through hab hw hm₁) hP
      ?_ (fun x y => ?_) ⟨x, y, hxy⟩ (ih ⟨v, y, hvy⟩)
    · change outsideOne B a b + outsideCount B qw ≤ 1
      rw [outsideCount_of_takenFrom hqw]
      exact outsideOne_le B a b
    · rw [realizes_cons_iff, realizes_cons_iff]
      exact exists_congr fun z => and_congr_right fun _ => hrw z y

/-- **(3′) is necessary, in a stronger form**: if a list of `M` terms covers the products over
`g :: B`, every path `g, W_1, g, …, g` with `M + 1` copies of `g` that realizes some pair, each
`W_i` realizing what a path taken from `B` realizes, realizes what a path taken from `g :: B`
with at most `M` flows outside `B` does. -/
theorem relBelow_of_cover {g : Term Symbol × Term Symbol} {B : List (Term Symbol × Term Symbol)}
    {gap : Path Symbol → Prop}
    (hgap : ∀ w, gap w → ∃ q : Path Symbol, TakenFrom B q ∧ ∀ x y, q.realizes x y ↔ w.realizes x y)
    {M : List (Term Symbol)} (hM : CoversProducts (g :: B) M) {m : Path Symbol}
    (hm : GapShape g gap (M.length + 1) m) (hr : ∃ x y, m.realizes x y) :
    RelBelow g B (M.length + 1) m.realizes := by
  rcases classes_or_shortcut hgap hM hm hr with hb | ⟨cls, hlen, hnd, hsub, -⟩
  · exact hb
  · have := (List.Nodup.subperm hnd hsub).length_le
    omega

/-- **Proposition "Disjoint flows"(3′) is necessary** (RES-142, being placed in Paper IV
(Resources) Section 7.9, with one more alternative; principal products as in Definition 2.4,
RES-005, at main 1bc4e5e9). If a list of `M` terms covers the products over `g :: B`, up to
renaming, then at `N = M + 1` every principal product of `g, G_1, g, …, G_{N-1}, g`, each `G_i`
a product over `B` or left out, is, up to renaming, a product over `g :: B` of a path with fewer
than `N` flows outside `B`; the alternative "disjoint" is not needed, and neither is a cover of
the products over `B`. -/
theorem certificate_prime_of_cover (g : Term Symbol × Term Symbol)
    (B : List (Term Symbol × Term Symbol)) (M : List (Term Symbol))
    (hM : CoversProducts (g :: B) M) :
    ∀ m : Path Symbol, GapShape g (OneFlow (ProductOver B)) (M.length + 1) m → m.freshScopes →
      ∀ μ : Nat → Term Symbol, Principal m.equations μ →
      ShortProduct g B (M.length + 1) (m.first.subst μ) (m.last.subst μ) := by
  intro m hm hs μ hμ
  refine shortProduct_of_relBelow hs hμ (relBelow_of_cover (fun w hw => ?_) hM hm
    ⟨_, _, m.realizes_of_solves μ hμ.1⟩)
  obtain ⟨c, d, rfl, q, hq, hqB, ν, hν, hv⟩ := hw
  exact ⟨q, hqB, fun x y => (realizes_iff_instance q hq hν x y).trans
    ((instance_iff_of_variant hv).symm.trans (realizes_one_iff c d x y).symm)⟩

/-- **(3′) is necessary, on paths**: as `certificate_prime_of_cover`, for the paths
`g, W_1, g, …, g` with each `W_i` taken from `B` or left out. -/
theorem certificate_prime_paths_of_cover (g : Term Symbol × Term Symbol)
    (B : List (Term Symbol × Term Symbol)) (M : List (Term Symbol))
    (hM : CoversProducts (g :: B) M) :
    ∀ m : Path Symbol, GapShape g (TakenFrom B) (M.length + 1) m → m.freshScopes →
      ∀ μ : Nat → Term Symbol, Principal m.equations μ →
      ShortProduct g B (M.length + 1) (m.first.subst μ) (m.last.subst μ) :=
  fun m hm hs μ hμ => shortProduct_of_relBelow hs hμ
    (relBelow_of_cover (fun w hw => ⟨w, hw, fun _ _ => Iff.rfl⟩) hM hm
      ⟨_, _, m.realizes_of_solves μ hμ.1⟩)

/-! ## The equivalence -/

/-- **Proposition "Disjoint flows"(3′), the certificate as an equivalence** (RES-142, being placed
in Paper IV (Resources) Section 7.9, "Two positions per index"; flows and principal products as in
Definition 2.4, RES-005, at main 1bc4e5e9). Let `A = B ∪ {g}`, where the products over `B` are
finitely many, up to renaming. The products over `A` are finitely many, up to renaming, exactly
when, for some `N ≥ 1`, every principal product of `g, G_1, g, …, G_{N-1}, g`, each `G_i` a
product over `B` or left out, is undefined, disjoint, or, up to renaming, a product over `A` of a
path with fewer than `N` flows outside `B`. -/
theorem certificate_iff (g : Term Symbol × Term Symbol) (B : List (Term Symbol × Term Symbol))
    (hB : ∃ L : List (Term Symbol), CoversProducts B L) :
    (∃ M : List (Term Symbol), CoversProducts (g :: B) M) ↔
      ∃ N : Nat, 1 ≤ N ∧ CertificatePrime g B (OneFlow (ProductOver B)) N := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M.length + 1, Nat.succ_le_succ (Nat.zero_le _),
      fun m hm hs μ hμ => .inr (certificate_prime_of_cover g B M hM m hm hs μ hμ)⟩
  · rintro ⟨N, hN, h⟩
    obtain ⟨L, hL⟩ := hB
    obtain ⟨M, -, hM⟩ := certificate_prime_cover g B L hL N hN (certificatePrime_of_flows g B h)
    exact ⟨M, hM⟩

/-- **The certificate as an equivalence, on paths**: as `certificate_iff`, with each `W_i` a path
taken from `B` or left out. -/
theorem certificate_iff_paths (g : Term Symbol × Term Symbol)
    (B : List (Term Symbol × Term Symbol)) (hB : ∃ L : List (Term Symbol), CoversProducts B L) :
    (∃ M : List (Term Symbol), CoversProducts (g :: B) M) ↔
      ∃ N : Nat, 1 ≤ N ∧ CertificatePrime g B (TakenFrom B) N := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M.length + 1, Nat.succ_le_succ (Nat.zero_le _),
      fun m hm hs μ hμ => .inr (certificate_prime_paths_of_cover g B M hM m hm hs μ hμ)⟩
  · rintro ⟨N, hN, h⟩
    obtain ⟨L, hL⟩ := hB
    obtain ⟨M, -, hM⟩ := certificate_prime_cover g B L hL N hN h
    exact ⟨M, hM⟩

/-- **The placed hypothesis of part (3) is (3′) with its alternative "disjoint" alone.** -/
theorem certificatePrime_of_disjoint {g : Term Symbol × Term Symbol}
    {B : List (Term Symbol × Term Symbol)} {gap : Path Symbol → Prop} {N : Nat}
    (h : ∀ m : Path Symbol, GapShape g gap N m → m.freshScopes → ∀ μ : Nat → Term Symbol,
      Principal m.equations μ → ResourceOverlay.Disjoint (m.first.subst μ) (m.last.subst μ)) :
    CertificatePrime g B gap N :=
  fun m hm hs μ hμ => .inl (h m hm hs μ hμ)

/-- **(3′) without the alternative "disjoint" is an equivalence too** (RES-142, being placed in
Paper IV Section 7.9): when the products over `B` are finitely many, up to renaming, the products
over `g :: B` are finitely many exactly when, for some `N ≥ 1`, every principal product of
`g, G_1, g, …, G_{N-1}, g`, each `G_i` a product over `B` or left out, is, up to renaming, a
product over `g :: B` of a path with fewer than `N` flows outside `B`. -/
theorem certificate_short_iff (g : Term Symbol × Term Symbol)
    (B : List (Term Symbol × Term Symbol)) (hB : ∃ L : List (Term Symbol), CoversProducts B L) :
    (∃ M : List (Term Symbol), CoversProducts (g :: B) M) ↔
      ∃ N : Nat, 1 ≤ N ∧ ∀ m : Path Symbol, GapShape g (OneFlow (ProductOver B)) N m →
        m.freshScopes → ∀ μ : Nat → Term Symbol, Principal m.equations μ →
        ShortProduct g B N (m.first.subst μ) (m.last.subst μ) := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M.length + 1, Nat.succ_le_succ (Nat.zero_le _), certificate_prime_of_cover g B M hM⟩
  · rintro ⟨N, hN, h⟩
    exact (certificate_iff g B hB).mpr ⟨N, hN, fun m hm hs μ hμ => .inr (h m hm hs μ hμ)⟩

/-! ## The placed (3) is not necessary -/

/-- A renaming of the flow `1 = [y, y]` relates each term with itself, and only with itself. -/
theorem instance_unit {a b : Term Symbol} (h : Variant (.pair a b) (.pair (.var 0) (.var 0)))
    (x y : Term Symbol) : Instance (.pair x y) (.pair a b) ↔ x = y := by
  rw [instance_iff_of_variant h]
  constructor
  · rintro ⟨ρ, hρ⟩
    rw [Term.subst_pair] at hρ
    obtain ⟨h₁, h₂⟩ := Term.pair.inj hρ
    exact h₁.symm.trans h₂
  · rintro rfl
    exact ⟨fun _ => x, rfl⟩

/-- A path whose flows are renamings of `1` realizes the identity. -/
theorem realizes_unit :
    ∀ {p : Path Symbol}, TakenFrom [((.var 0, .var 0) : Term Symbol × Term Symbol)] p →
      ∀ x y, p.realizes x y ↔ x = y
  | .one a b, hp, x, y => by
    obtain ⟨k, hk, hv⟩ := hp
    rw [List.mem_singleton.mp hk] at hv
    rw [realizes_one_iff]
    exact instance_unit hv x y
  | .cons a b p, hp, x, y => by
    obtain ⟨⟨k, hk, hv⟩, hp⟩ := hp
    rw [List.mem_singleton.mp hk] at hv
    rw [realizes_cons_iff]
    constructor
    · rintro ⟨z, h₁, h₂⟩
      exact ((instance_unit hv x z).mp h₁).trans ((realizes_unit hp z y).mp h₂)
    · rintro rfl
      exact ⟨x, (instance_unit hv x x).mpr rfl, (realizes_unit hp x x).mpr rfl⟩

/-- `n + 1` copies of `1`. -/
def unitPath : Nat → Path Symbol
  | 0 => .one (.var 0) (.var 0)
  | n + 1 => .cons (.var 0) (.var 0) (unitPath n)

theorem gapShape_unitPath (gap : Path Symbol → Prop) :
    ∀ n j : Nat, GapShape ((.var 0, .var 0) : Term Symbol × Term Symbol) gap (n + 1)
      (apartFrom j (unitPath n))
  | 0, j => .single (variant_symm (variant_renameAt j _ _))
  | n + 1, j => .adjacent (variant_symm (variant_renameAt j _ _)) (gapShape_unitPath gap n (j + 1))

theorem takenFrom_unitPath :
    ∀ n : Nat, TakenFrom [((.var 0, .var 0) : Term Symbol × Term Symbol)] (unitPath n)
  | 0 => ⟨_, List.mem_singleton_self _, Instance.refl _, Instance.refl _⟩
  | n + 1 => ⟨⟨_, List.mem_singleton_self _, Instance.refl _, Instance.refl _⟩, takenFrom_unitPath n⟩

/-- **The placed hypothesis of Proposition "Disjoint flows"(3) is sufficient, not necessary**
(RES-142, being placed in Paper IV (Resources) Section 7.9). Take `B` empty and `g = 1 = [y, y]`.
The products over `B` are finitely many (there are none), and those over `A = {1}` are finitely
many (all are renamings of `1`); but at no `N ≥ 1` is every principal product of
`g, G_1, g, …, G_{N-1}, g` undefined or disjoint, as `1 ⋯ 1` is a renaming of `1`. The
equivalence `certificate_iff` holds here with (3′). -/
theorem placed_certificate_not_necessary :
    CoversProducts ([] : List (Term Symbol × Term Symbol)) [] ∧
    CoversProducts [((.var 0, .var 0) : Term Symbol × Term Symbol)] [.pair (.var 0) (.var 0)] ∧
    (∀ N : Nat, 1 ≤ N → ∃ m : Path Symbol,
      GapShape ((.var 0, .var 0) : Term Symbol × Term Symbol) (OneFlow (ProductOver [])) N m ∧
        m.freshScopes ∧ ∃ μ : Nat → Term Symbol, Principal m.equations μ ∧
          ¬ ResourceOverlay.Disjoint (m.first.subst μ) (m.last.subst μ)) ∧
    ∃ N : Nat, 1 ≤ N ∧
      CertificatePrime ((.var 0, .var 0) : Term Symbol × Term Symbol) [] (OneFlow (ProductOver [])) N := by
  have hB : CoversProducts ([] : List (Term Symbol × Term Symbol)) [] := by
    intro p _ hA
    exfalso
    cases p with
    | one a b =>
      obtain ⟨k, hk, -⟩ := hA
      cases hk
    | cons a b q =>
      obtain ⟨⟨k, hk, -⟩, -⟩ := hA
      cases hk
  have hA : CoversProducts [((.var 0, .var 0) : Term Symbol × Term Symbol)]
      [.pair (.var 0) (.var 0)] := by
    intro p hs hp μ hμ
    refine ⟨.pair (.var 0) (.var 0), List.mem_singleton_self _, variant_of_instances fun x y => ?_⟩
    rw [← realizes_iff_instance p hs hμ, realizes_unit hp]
    exact (instance_unit ⟨Instance.refl _, Instance.refl _⟩ x y).symm
  refine ⟨hB, hA, fun N hN => ?_, (certificate_iff _ _ ⟨[], hB⟩).mp ⟨_, hA⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hrel : ∀ x y : Term Symbol, (apartFrom 0 (unitPath (Symbol := Symbol) n)).realizes x y ↔
      x = y := fun x y =>
    (realizes_of_renamed (renamed_apartFrom (unitPath n) 0) x y).symm.trans
      (realizes_unit (takenFrom_unitPath n) x y)
  have hs := freshScopes_apartFrom (unitPath (Symbol := Symbol) n) 0
  obtain ⟨μ, hμ⟩ := principal_of_realizes hs ((hrel (.var 0) (.var 0)).mpr rfl)
  refine ⟨apartFrom 0 (unitPath n), gapShape_unitPath _ n 0, hs, μ, hμ, fun hd => ?_⟩
  have hR := (disjoint_iff_realizes _ hs hμ).mp hd
  have h01 := (hrel _ _).mp (hR (.var 0) (.var 0) (.var 1) (.var 1) ((hrel _ _).mpr rfl)
    ((hrel _ _).mpr rfl))
  exact absurd (Term.var.inj h01) (by omega)

end GradedFlows
end Contraction
