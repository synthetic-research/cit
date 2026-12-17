import TranscendentalSyntax.Width.Chains.PathClosure
import TranscendentalSyntax.Ground.Basis

/-!
# Disjoint flows

Proposition "Disjoint flows" (RES-142), part (1), being placed in Paper IV (Resources) Section 7.9
("Two positions per index"): a flow is *disjoint* when its two arguments share no variable (the
core's `ResourceOverlay.Disjoint`). Let the principal product `F` of flows `E_1, …, E_n`
(Definition 2.4, RES-005, at main 1bc4e5e9) be defined, and let the principal product of
`E_i, …, E_l` be disjoint. Then `F` is disjoint, its left argument is, up to renaming, that of
the principal product of `E_1, …, E_l`, and its right argument that of `E_i, …, E_n`
(`disjoint_flows`). So if `F` is not disjoint, no `E_i` is (`flows_not_disjoint`).

The placed proof cites Paper I's Lemma A.1 (STR-178), "Variables outside the equations", with
the products in stages of Lemma 2.6 (RES-007). This module reads a path instead as a relation:
the pairs of terms that a path realizes, with independent substitutions at its flows
(`ResourcePath.Path.realizes`).
* With fresh scopes, these pairs are the instances of the principal product
  (`realizes_iff_instance`), and the pairs of a path `q` followed by a path `r` are those of `q`
  composed with those of `r` (`realizes_appendPath`).
* A flow is disjoint exactly when its instances form a *rectangle*: a relation that relates each
  of its left sides with each of its right sides (`disjoint_iff_rectangle`). This is the
  "rectangle" of the research record of Lemma D2.
* A rectangle composed with any relation, on either side, is a rectangle, and keeps its sides
  (`Rectangle.comp_left`, `Rectangle.comp_right`, `Rectangle.left_sides`,
  `Rectangle.right_sides`). So a disjoint product absorbs the flows in front of it and after it
  (`disjoint_absorbs_front`, `disjoint_absorbs_back`).

Paper I's lemma is in Lean in parts: (1) and (2) are the core's `Principal.var_of_unused` and
`Principal.injective_unused`, and (3) is `principal_unused_absent` of `Width/ProductsInStages.lean`.
The relational proof needs none of them: it uses only that a principal unifier factors every
solution, and that fresh scopes let independent solutions merge.

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `allAbsent`,
`freshScopes`, `allRules`, `realizes`, `realizes_of_solves`, `solves_of_realizes` and
`endpoint_factor`; `ResourceOverlay.Disjoint`; `ResourceClosure.principal_exists`,
`principal_mutual`, `subst_eq_on_occ`, `count_le_subst`, `absent_iff_count_zero`, `countVar`;
`FiniteUnification.Principal`, `principal_empty`, `Solves`, `compose`, `Solves.compose`,
`Solves.of_subset`; `GroundBasis.Instance`, `Variant`, `Instance.refl`, `Instance.trans`;
`Term.subst_comp`, `Term.subst_id`, `Term.subst_congr_of_absent`, `Term.absent_subst_var`,
`Term.Absent`; `ProtectedFork.height`, `ResourcePath.height_le_subst`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure FiniteUnification GroundBasis
  ProtectedFork

universe u
variable {Symbol : Type u}

/-! ## Paths one after the other -/

/-- The path `q` followed by the path `r`: the flows of `q`, then those of `r`. -/
def appendPath : Path Symbol → Path Symbol → Path Symbol
  | .one a b, r => .cons a b r
  | .cons a b q, r => .cons a b (appendPath q r)

/-- The number of flows of a path. -/
def pathLength : Path Symbol → Nat
  | .one _ _ => 1
  | .cons _ _ p => pathLength p + 1

theorem pathLength_pos (p : Path Symbol) : 0 < pathLength p := by
  cases p <;> simp [pathLength]

theorem pathLength_appendPath (q r : Path Symbol) :
    pathLength (appendPath q r) = pathLength q + pathLength r := by
  induction q with
  | one _ _ => simp only [appendPath, pathLength]; omega
  | cons _ _ q ih =>
    change pathLength (appendPath q r) + 1 = pathLength q + 1 + pathLength r
    omega

theorem first_appendPath (q r : Path Symbol) : (appendPath q r).first = q.first := by
  cases q <;> rfl

theorem last_appendPath (q r : Path Symbol) : (appendPath q r).last = r.last := by
  induction q with
  | one _ _ => rfl
  | cons _ _ _ ih => exact ih

/-- The equations of `q` followed by `r`: those of `q`, the link from `q` to `r`, and those
of `r`. -/
theorem equations_appendPath (q r : Path Symbol) :
    (appendPath q r).equations = q.equations ++ (q.last, r.first) :: r.equations := by
  induction q with
  | one _ _ => rfl
  | cons a b q ih =>
    change (b, (appendPath q r).first) :: (appendPath q r).equations =
      (b, q.first) :: (q.equations ++ (q.last, r.first) :: r.equations)
    rw [first_appendPath, ih]

theorem appendPath_assoc (q m r : Path Symbol) :
    appendPath (appendPath q m) r = appendPath q (appendPath m r) := by
  induction q with
  | one _ _ => rfl
  | cons a b q ih => exact congrArg (Path.cons a b) ih

theorem allAbsent_appendPath (q r : Path Symbol) (x : Nat) :
    (appendPath q r).allAbsent x ↔ q.allAbsent x ∧ r.allAbsent x := by
  induction q with
  | one _ _ => exact and_assoc.symm
  | cons _ _ _ ih =>
    change _ ∧ _ ∧ _ ↔ (_ ∧ _ ∧ _) ∧ _
    rw [ih]
    simp only [and_assoc]

theorem allRules_appendPath (q r : Path Symbol) (P : Term Symbol → Term Symbol → Prop) :
    (appendPath q r).allRules P ↔ q.allRules P ∧ r.allRules P := by
  induction q with
  | one _ _ => exact Iff.rfl
  | cons _ _ _ ih =>
    change _ ∧ _ ↔ (_ ∧ _) ∧ _
    rw [ih, and_assoc]

/-- With fresh scopes, both parts have fresh scopes, and no variable of the first part occurs in
the second. -/
theorem freshScopes_appendPath {q r : Path Symbol} (h : (appendPath q r).freshScopes) :
    q.freshScopes ∧ r.freshScopes ∧ ∀ x, ¬ q.allAbsent x → r.allAbsent x := by
  induction q with
  | one a b =>
    obtain ⟨hd, hr⟩ := h
    exact ⟨trivial, hr, fun x hx => hd x hx⟩
  | cons a b q ih =>
    obtain ⟨hd, hqr⟩ := h
    obtain ⟨hq, hr, hqr'⟩ := ih hqr
    refine ⟨⟨fun x hx => ((allAbsent_appendPath q r x).mp (hd x hx)).1, hq⟩, hr, fun x hx => ?_⟩
    by_cases hab : Term.Absent x (.pair a b)
    · exact hqr' x fun hq' => hx ⟨hab.1, hab.2, hq'⟩
    · exact ((allAbsent_appendPath q r x).mp (hd x hab)).2

/-- A solution of the equations of `q` followed by `r` solves those of `q`. -/
theorem solves_front {q r : Path Symbol} {ρ : Nat → Term Symbol}
    (h : Solves (appendPath q r).equations ρ) : Solves q.equations ρ := by
  rw [equations_appendPath] at h
  exact Solves.of_subset (fun e he => List.mem_append_left _ he) h

/-- A solution of the equations of `q` followed by `r` solves those of `r`. -/
theorem solves_back {q r : Path Symbol} {ρ : Nat → Term Symbol}
    (h : Solves (appendPath q r).equations ρ) : Solves r.equations ρ := by
  rw [equations_appendPath] at h
  exact Solves.of_subset
    (fun e he => List.mem_append_right _ (List.mem_cons_of_mem _ he)) h

/-- The pairs realized by `q` followed by `r` are those of `q` composed with those of `r`. -/
theorem realizes_appendPath (q r : Path Symbol) (x y : Term Symbol) :
    (appendPath q r).realizes x y ↔ ∃ z, q.realizes x z ∧ r.realizes z y := by
  induction q generalizing x with
  | one a b =>
    constructor
    · rintro ⟨ρ, ha, hr⟩
      exact ⟨b.subst ρ, ⟨ρ, ha, rfl⟩, hr⟩
    · rintro ⟨z, ⟨ρ, ha, hb⟩, hr⟩
      exact ⟨ρ, ha, by rw [hb]; exact hr⟩
  | cons a b q ih =>
    constructor
    · rintro ⟨ρ, ha, hr⟩
      obtain ⟨z, hq, hr'⟩ := (ih (b.subst ρ)).mp hr
      exact ⟨z, ⟨ρ, ha, hq⟩, hr'⟩
    · rintro ⟨z, ⟨ρ, ha, hq⟩, hr⟩
      exact ⟨ρ, ha, (ih (b.subst ρ)).mpr ⟨z, hq, hr⟩⟩

/-! ## Renamings -/

theorem variant_symm {s t : Term Symbol} (h : Variant s t) : Variant t s := ⟨h.2, h.1⟩

theorem variant_trans {s t w : Term Symbol} (h₁ : Variant s t) (h₂ : Variant t w) :
    Variant s w :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Two principal unifiers of one system give renamings of each other on every term. -/
theorem variant_of_principal {E : List (Equation Symbol)} {μ ν : Nat → Term Symbol}
    (hμ : Principal E μ) (hν : Principal E ν) (t : Term Symbol) :
    Variant (t.subst μ) (t.subst ν) := by
  obtain ⟨θ, σ, h₁, h₂⟩ := principal_mutual hμ hν t
  exact ⟨⟨σ, h₂⟩, ⟨θ, h₁⟩⟩

/-- A renaming has the height of the term. -/
theorem height_of_variant {s t : Term Symbol} (h : Variant s t) : height s = height t := by
  obtain ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ := h
  have h₁ := height_le_subst ρ t
  have h₂ := height_le_subst σ s
  rw [hρ] at h₁
  rw [hσ] at h₂
  omega

/-! ## Paths as relations -/

/-- **With fresh scopes, the pairs that a path realizes are the instances of its principal
product** (Definition 2.4, RES-005, at main 1bc4e5e9): `(x, y)` is realized exactly when it is
`(u[θ], u'[θ])` for the product `[u, u']` and some substitution `θ`. -/
theorem realizes_iff_instance (p : Path Symbol) (hs : p.freshScopes) {μ : Nat → Term Symbol}
    (hm : Principal p.equations μ) (x y : Term Symbol) :
    p.realizes x y ↔ Instance (.pair x y) (.pair (p.first.subst μ) (p.last.subst μ)) := by
  constructor
  · intro h
    obtain ⟨ν, hn, hf, hl⟩ := p.solves_of_realizes hs h
    obtain ⟨θ, hθf, hθl⟩ := p.endpoint_factor hm hn
    exact ⟨θ, by rw [Term.subst_pair, ← hθf, ← hθl, hf, hl]⟩
  · rintro ⟨θ, hθ⟩
    rw [Term.subst_pair] at hθ
    obtain ⟨hx, hy⟩ := Term.pair.inj hθ
    have h := p.realizes_of_solves (compose μ θ) (hm.1.compose θ)
    have e₁ : p.first.subst (compose μ θ) = x := by
      rw [← hx]
      exact (Term.subst_comp μ θ p.first).symm
    have e₂ : p.last.subst (compose μ θ) = y := by
      rw [← hy]
      exact (Term.subst_comp μ θ p.last).symm
    rw [e₁, e₂] at h
    exact h

/-- A relation is a *rectangle* when it relates each of its left sides with each of its right
sides. -/
def Rectangle (R : Term Symbol → Term Symbol → Prop) : Prop :=
  ∀ x y x' y', R x y → R x' y' → R x y'

theorem Rectangle.congr {R S : Term Symbol → Term Symbol → Prop} (h : ∀ x y, R x y ↔ S x y)
    (hR : Rectangle R) : Rectangle S :=
  fun x y x' y' h₁ h₂ => (h x y').mp (hR x y x' y' ((h x y).mpr h₁) ((h x' y').mpr h₂))

/-- A rectangle after any relation gives a rectangle. -/
theorem Rectangle.comp_left {R S : Term Symbol → Term Symbol → Prop} (hS : Rectangle S) :
    Rectangle fun x y => ∃ z, R x z ∧ S z y := by
  rintro x y x' y' ⟨z, hxz, hzy⟩ ⟨z', -, hzy'⟩
  exact ⟨z, hxz, hS z y z' y' hzy hzy'⟩

/-- A rectangle before any relation gives a rectangle. -/
theorem Rectangle.comp_right {R S : Term Symbol → Term Symbol → Prop} (hR : Rectangle R) :
    Rectangle fun x y => ∃ z, R x z ∧ S z y := by
  rintro x y x' y' ⟨z, hxz, -⟩ ⟨z', hxz', hzy'⟩
  exact ⟨z', hR x z x' z' hxz hxz', hzy'⟩

/-- A rectangle followed by a relation, when the composite relates something, keeps the left
sides of the rectangle. -/
theorem Rectangle.left_sides {R S : Term Symbol → Term Symbol → Prop} (hR : Rectangle R)
    {x₀ y₀ : Term Symbol} (h₀ : ∃ z, R x₀ z ∧ S z y₀) {x z : Term Symbol} (hx : R x z) :
    ∃ y, ∃ z, R x z ∧ S z y := by
  obtain ⟨z₀, h₁, h₂⟩ := h₀
  exact ⟨y₀, z₀, hR x z x₀ z₀ hx h₁, h₂⟩

/-- A rectangle after a relation, when the composite relates something, keeps the right sides
of the rectangle. -/
theorem Rectangle.right_sides {R S : Term Symbol → Term Symbol → Prop} (hS : Rectangle S)
    {x₀ y₀ : Term Symbol} (h₀ : ∃ z, R x₀ z ∧ S z y₀) {z y : Term Symbol} (hy : S z y) :
    ∃ x, ∃ z, R x z ∧ S z y := by
  obtain ⟨z₀, h₁, h₂⟩ := h₀
  exact ⟨x₀, z₀, h₁, hS z₀ y₀ z y h₂ hy⟩

/-- **A flow is disjoint exactly when its instances form a rectangle**: when any two of its
instances `(u[θ], u'[θ])` and `(u[θ'], u'[θ'])` give a third, `(u[θ], u'[θ'])`. -/
theorem disjoint_iff_rectangle (u u' : Term Symbol) :
    ResourceOverlay.Disjoint u u' ↔ Rectangle fun x y => Instance (.pair x y) (.pair u u') := by
  constructor
  · rintro hd x y x' y' ⟨θ, hθ⟩ ⟨θ', hθ'⟩
    classical
    rw [Term.subst_pair] at hθ hθ'
    obtain ⟨hx, -⟩ := Term.pair.inj hθ
    obtain ⟨-, hy'⟩ := Term.pair.inj hθ'
    refine ⟨fun z => if Term.Absent z u then θ' z else θ z, ?_⟩
    rw [Term.subst_pair, ← hx, ← hy']
    congr 1
    · apply Term.subst_congr_of_absent
      intro z hz
      simp only [hz, ↓reduceIte]
    · apply Term.subst_congr_of_absent
      intro z hz
      have hzu : Term.Absent z u := Classical.byContradiction fun hn => hz (hd z hn)
      simp only [hzu, ↓reduceIte]
  · intro hR x hx
    apply Classical.byContradiction
    intro hx'
    have h₂ : Instance (.pair (u.subst fun z => .var (z + x + 1))
        (u'.subst fun z => .var (z + x + 1))) (.pair u u') :=
      ⟨fun z => .var (z + x + 1), rfl⟩
    obtain ⟨θ, hθ⟩ := hR _ _ _ _ (Instance.refl _) h₂
    rw [Term.subst_pair] at hθ
    obtain ⟨hu, hu'⟩ := Term.pair.inj hθ
    have hfix : θ x = .var x := subst_eq_on_occ hu x hx
    have hcount := count_le_subst hfix u'
    rw [hu'] at hcount
    have hab : Term.Absent x (u'.subst fun z => .var (z + x + 1)) :=
      Term.absent_subst_var fun _ _ => by omega
    have hz := (absent_iff_count_zero _ _).mp hab
    have hpos : countVar x u' ≠ 0 := fun h => hx' ((absent_iff_count_zero _ _).mpr h)
    omega

/-- With fresh scopes, a principal product of a path is disjoint exactly when the relation of the
path is a rectangle; so whether it is disjoint does not depend on the principal unifier. -/
theorem disjoint_iff_realizes (p : Path Symbol) (hs : p.freshScopes) {μ : Nat → Term Symbol}
    (hm : Principal p.equations μ) :
    ResourceOverlay.Disjoint (p.first.subst μ) (p.last.subst μ) ↔ Rectangle p.realizes := by
  rw [disjoint_iff_rectangle]
  exact ⟨Rectangle.congr fun x y => (realizes_iff_instance p hs hm x y).symm,
    Rectangle.congr fun x y => realizes_iff_instance p hs hm x y⟩

/-! ## Disjoint products absorb -/

/-- **A disjoint product absorbs the flows in front of it** (Proposition "Disjoint flows"(1),
RES-142, being placed in Paper IV (Resources) Section 7.9, with `i > 1` and `l = n`): if the
principal product of `m` is disjoint, so is that of `q` followed by `m`, with, up to renaming,
the right argument of the product of `m`. -/
theorem disjoint_absorbs_front (q m : Path Symbol) (hs : (appendPath q m).freshScopes)
    {μ μm : Nat → Term Symbol} (hμ : Principal (appendPath q m).equations μ)
    (hμm : Principal m.equations μm)
    (hd : ResourceOverlay.Disjoint (m.first.subst μm) (m.last.subst μm)) :
    ResourceOverlay.Disjoint ((appendPath q m).first.subst μ) ((appendPath q m).last.subst μ) ∧
      Variant ((appendPath q m).last.subst μ) (m.last.subst μm) := by
  obtain ⟨-, hsm, -⟩ := freshScopes_appendPath hs
  have hRm : Rectangle m.realizes := (disjoint_iff_realizes m hsm hμm).mp hd
  have hRp : Rectangle (appendPath q m).realizes :=
    Rectangle.congr (fun x y => (realizes_appendPath q m x y).symm) hRm.comp_left
  refine ⟨(disjoint_iff_realizes _ hs hμ).mpr hRp, ?_, ?_⟩
  · -- the right argument of the whole product is an instance of that of `m`
    obtain ⟨z, -, hz⟩ :=
      (realizes_appendPath q m _ _).mp ((appendPath q m).realizes_of_solves μ hμ.1)
    obtain ⟨θ, hθ⟩ := (realizes_iff_instance m hsm hμm _ _).mp hz
    rw [Term.subst_pair] at hθ
    exact ⟨θ, (Term.pair.inj hθ).2⟩
  · -- and conversely, as the rectangle keeps the right sides of `m`
    obtain ⟨x, hx⟩ := Rectangle.right_sides hRm
      ((realizes_appendPath q m _ _).mp ((appendPath q m).realizes_of_solves μ hμ.1))
      (m.realizes_of_solves μm hμm.1)
    obtain ⟨θ, hθ⟩ :=
      (realizes_iff_instance _ hs hμ _ _).mp ((realizes_appendPath q m _ _).mpr hx)
    rw [Term.subst_pair] at hθ
    exact ⟨θ, (Term.pair.inj hθ).2⟩

/-- **A disjoint product absorbs the flows after it** (Proposition "Disjoint flows"(1), RES-142,
being placed in Paper IV (Resources) Section 7.9, with `i = 1` and `l < n`): if the principal
product of `m` is disjoint, so is that of `m` followed by `r`, with, up to renaming, the left
argument of the product of `m`. -/
theorem disjoint_absorbs_back (m r : Path Symbol) (hs : (appendPath m r).freshScopes)
    {μ μm : Nat → Term Symbol} (hμ : Principal (appendPath m r).equations μ)
    (hμm : Principal m.equations μm)
    (hd : ResourceOverlay.Disjoint (m.first.subst μm) (m.last.subst μm)) :
    ResourceOverlay.Disjoint ((appendPath m r).first.subst μ) ((appendPath m r).last.subst μ) ∧
      Variant ((appendPath m r).first.subst μ) (m.first.subst μm) := by
  obtain ⟨hsm, -, -⟩ := freshScopes_appendPath hs
  have hRm : Rectangle m.realizes := (disjoint_iff_realizes m hsm hμm).mp hd
  have hRp : Rectangle (appendPath m r).realizes :=
    Rectangle.congr (fun x y => (realizes_appendPath m r x y).symm) hRm.comp_right
  refine ⟨(disjoint_iff_realizes _ hs hμ).mpr hRp, ?_, ?_⟩
  · obtain ⟨z, hz, -⟩ :=
      (realizes_appendPath m r _ _).mp ((appendPath m r).realizes_of_solves μ hμ.1)
    obtain ⟨θ, hθ⟩ := (realizes_iff_instance m hsm hμm _ _).mp hz
    rw [Term.subst_pair] at hθ
    exact ⟨θ, (Term.pair.inj hθ).1⟩
  · obtain ⟨y, hy⟩ := Rectangle.left_sides hRm
      ((realizes_appendPath m r _ _).mp ((appendPath m r).realizes_of_solves μ hμ.1))
      (m.realizes_of_solves μm hμm.1)
    obtain ⟨θ, hθ⟩ :=
      (realizes_iff_instance _ hs hμ _ _).mp ((realizes_appendPath m r _ _).mpr hy)
    rw [Term.subst_pair] at hθ
    exact ⟨θ, (Term.pair.inj hθ).1⟩

/-! ## The proposition -/

/-- The path `m` with the path `q` in front of it, when there is one. -/
def withFront : Option (Path Symbol) → Path Symbol → Path Symbol
  | none, m => m
  | some q, m => appendPath q m

/-- The path `m` followed by the path `r`, when there is one. -/
def withBack (m : Path Symbol) : Option (Path Symbol) → Path Symbol
  | none => m
  | some r => appendPath m r

/-- **Proposition "Disjoint flows"(1)** (RES-142, being placed in Paper IV (Resources)
Section 7.9, "Two positions per index"; flows and their principal products as in Definition
2.4, RES-005, at main 1bc4e5e9). The flows `E_1, …, E_n` are those of `q`, then `m`, then `r`:
`q` holds `E_1, …, E_{i-1}` (none when `i = 1`), `m` holds `E_i, …, E_l`, and `r` holds
`E_{l+1}, …, E_n` (none when `l = n`). Let the principal product `F` of all of them be defined
(`μ`), with fresh scopes, and let the principal product of `E_i, …, E_l` (`μm`) be disjoint.
Then `F` is disjoint, its left argument is, up to renaming, that of the principal product of
`E_1, …, E_l` (`μl`), and its right argument that of `E_i, …, E_n` (`μi`), whichever principal
unifiers are taken. -/
theorem disjoint_flows (q : Option (Path Symbol)) (m : Path Symbol) (r : Option (Path Symbol))
    (hs : (withFront q (withBack m r)).freshScopes) {μ μm μl μi : Nat → Term Symbol}
    (hμ : Principal (withFront q (withBack m r)).equations μ) (hμm : Principal m.equations μm)
    (hd : ResourceOverlay.Disjoint (m.first.subst μm) (m.last.subst μm))
    (hμl : Principal (withFront q m).equations μl) (hμi : Principal (withBack m r).equations μi) :
    ResourceOverlay.Disjoint ((withFront q (withBack m r)).first.subst μ)
        ((withFront q (withBack m r)).last.subst μ) ∧
      Variant ((withFront q (withBack m r)).first.subst μ) ((withFront q m).first.subst μl) ∧
      Variant ((withFront q (withBack m r)).last.subst μ) ((withBack m r).last.subst μi) := by
  cases q with
  | none =>
    cases r with
    | none =>
      change Principal m.equations μ at hμ
      change Principal m.equations μl at hμl
      change Principal m.equations μi at hμi
      change m.freshScopes at hs
      refine ⟨(disjoint_iff_realizes m hs hμ).mpr ((disjoint_iff_realizes m hs hμm).mp hd),
        variant_of_principal hμ hμl _, variant_of_principal hμ hμi _⟩
    | some r =>
      change Principal (appendPath m r).equations μ at hμ
      change Principal m.equations μl at hμl
      change Principal (appendPath m r).equations μi at hμi
      change (appendPath m r).freshScopes at hs
      obtain ⟨hdis, hv⟩ := disjoint_absorbs_back m r hs hμ hμm hd
      exact ⟨hdis, variant_trans hv (variant_of_principal hμm hμl _),
        variant_of_principal hμ hμi _⟩
  | some q =>
    cases r with
    | none =>
      change Principal (appendPath q m).equations μ at hμ
      change Principal (appendPath q m).equations μl at hμl
      change Principal m.equations μi at hμi
      change (appendPath q m).freshScopes at hs
      obtain ⟨hdis, hv⟩ := disjoint_absorbs_front q m hs hμ hμm hd
      exact ⟨hdis, variant_of_principal hμ hμl _,
        variant_trans hv (variant_of_principal hμm hμi _)⟩
    | some r =>
      change Principal (appendPath q (appendPath m r)).equations μ at hμ
      change Principal (appendPath q m).equations μl at hμl
      change Principal (appendPath m r).equations μi at hμi
      change (appendPath q (appendPath m r)).freshScopes at hs
      obtain ⟨-, hsmr, -⟩ := freshScopes_appendPath hs
      -- `m` followed by `r` is disjoint, so `q` in front of it is absorbed
      obtain ⟨hdmr, -⟩ := disjoint_absorbs_back m r hsmr hμi hμm hd
      obtain ⟨hdis, hvr⟩ := disjoint_absorbs_front q (appendPath m r) hs hμ hμi hdmr
      -- read the same path as `q` and `m`, followed by `r`
      have hs' : (appendPath (appendPath q m) r).freshScopes := by
        rw [appendPath_assoc]
        exact hs
      have hμ' : Principal (appendPath (appendPath q m) r).equations μ := by
        rw [appendPath_assoc]
        exact hμ
      obtain ⟨hsqm, -, -⟩ := freshScopes_appendPath hs'
      obtain ⟨hdqm, -⟩ := disjoint_absorbs_front q m hsqm hμl hμm hd
      obtain ⟨-, hvl⟩ := disjoint_absorbs_back (appendPath q m) r hs' hμ' hμl hdqm
      rw [appendPath_assoc] at hvl
      exact ⟨hdis, hvl, hvr⟩

/-- **If the product is not disjoint, no flow is** (Proposition "Disjoint flows"(1), RES-142,
with `i = l`, being placed in Paper IV (Resources) Section 7.9; the first half of the second
sentence of Lemma "Shift-graded products"(1), RES-138): when the principal product of a path with
fresh scopes is not disjoint, no flow of the path is disjoint. -/
theorem flows_not_disjoint (p : Path Symbol) (hs : p.freshScopes) {μ : Nat → Term Symbol}
    (hμ : Principal p.equations μ)
    (hF : ¬ ResourceOverlay.Disjoint (p.first.subst μ) (p.last.subst μ)) :
    p.allRules fun a b => ¬ ResourceOverlay.Disjoint a b := by
  induction p generalizing μ with
  | one a b =>
    intro hd
    apply hF
    have h₀ : Principal (Path.one a b).equations Term.var := principal_empty
    refine (disjoint_iff_realizes _ hs hμ).mpr ((disjoint_iff_realizes _ hs h₀).mp ?_)
    change ResourceOverlay.Disjoint (a.subst Term.var) (b.subst Term.var)
    rw [Term.subst_id, Term.subst_id]
    exact hd
  | cons a b p ih =>
    change Principal (appendPath (.one a b) p).equations μ at hμ
    change (appendPath (.one a b) p).freshScopes at hs
    have h₀ : Principal (Path.one a b).equations Term.var := principal_empty
    refine ⟨fun hd => hF ?_, ?_⟩
    · refine (disjoint_absorbs_back (.one a b) p hs hμ h₀ ?_).1
      change ResourceOverlay.Disjoint (a.subst Term.var) (b.subst Term.var)
      rw [Term.subst_id, Term.subst_id]
      exact hd
    · obtain ⟨-, hsp, -⟩ := freshScopes_appendPath hs
      obtain ⟨ν, hν⟩ := principal_exists ⟨μ, solves_back hμ.1⟩
      exact ih hsp hν fun hd => hF (disjoint_absorbs_front _ p hs hμ hν hd).1

end GradedFlows
end Contraction
