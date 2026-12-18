import TranscendentalSyntaxMathlib.Width.DisjointProducts
import Mathlib.Data.Nat.Pairing

/-!
# Renaming flows apart, and paths read as relations

Products of flows are taken "renamed apart" (Definition 2.4, RES-005, of Paper IV (Resources) at
main 1bc4e5e9): before the principal product of `E_1, …, E_n` is formed, the flows are given
variables that no other flow has. This module renames any path apart, and shows that a path is
known, up to renaming, from the relation of the pairs of terms that it realizes, as
`Width/DisjointFlows.lean` reads it.

* **Renaming apart.** The `j`-th flow of a path is renamed by `z ↦ Nat.pair j z` (`renameAt`);
  the path so renamed (`apartFrom`) has fresh scopes (`freshScopes_apartFrom`), and each of its
  flows is a renaming of the flow at its place (`renamed_apartFrom`).
* **Paths flow by flow renamed** (`Renamed`) realize the same pairs (`realizes_of_renamed`),
  whether or not their flows are apart.
* **Relations decide products.** Two paths with fresh scopes that realize the same pairs are both
  solvable or both not (`principal_of_realizes`), their principal products are renamings of each
  other (`variant_of_realizes_iff`), and one is disjoint exactly when the other is
  (`disjoint_iff_of_realizes_iff`). With fresh scopes, the realized pairs are the instances of the
  principal product (`realizes_iff_instance`), so this is the "products in stages" of Lemma 2.6
  (RES-007) up to renaming, for any grouping of the flows.

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `allAbsent`,
`freshScopes`, `realizes`, `realizes_of_solves`, `solves_of_realizes`; `ResourceOverlay.Disjoint`;
`ResourceClosure.principal_exists`; `FiniteUnification.Principal`, `Solves`; `GroundBasis.Instance`,
`Variant`; `Term.subst_comp`, `Term.subst_id`, `Term.absent_subst_var`, `Term.Absent`. From
Mathlib: `Nat.pair`, `Nat.unpair`, `Nat.unpair_pair`. From this package: `Width/DisjointFlows.lean`
(`appendPath`, `realizes_appendPath`, `realizes_iff_instance`, `disjoint_iff_realizes`,
`Rectangle.congr`, `variant_symm`, `variant_trans`) and `Width/DisjointProducts.lean`
(`realizes_one_iff`, `instance_iff_of_variant`, `variant_of_instances`).
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath ResourceClosure FiniteUnification GroundBasis

universe u
variable {Symbol : Type u}

/-! ## Renaming for a place -/

/-- The term `t` with each variable `z` renamed `Nat.pair j z`, for the place `j` of a path. -/
def renameAt (j : Nat) (t : Term Symbol) : Term Symbol :=
  t.subst fun z => .var (Nat.pair j z)

/-- A variable that belongs to no place `j` is absent from every term renamed for `j`. -/
theorem absent_renameAt {j x : Nat} (hx : (Nat.unpair x).1 ≠ j) (t : Term Symbol) :
    Term.Absent x (renameAt j t) :=
  Term.absent_subst_var fun z _ hz => hx (by rw [← hz, Nat.unpair_pair])

/-- A variable of a term renamed for `j` belongs to the place `j`. -/
theorem place_of_present {j x : Nat} {t : Term Symbol} (hx : ¬ Term.Absent x (renameAt j t)) :
    (Nat.unpair x).1 = j :=
  Classical.byContradiction fun h => hx (absent_renameAt h t)

/-- Renaming back. -/
theorem renameAt_back (j : Nat) (t : Term Symbol) :
    (renameAt j t).subst (fun w => .var (Nat.unpair w).2) = t := by
  unfold renameAt
  rw [Term.subst_comp]
  calc t.subst _ = t.subst Term.var := Term.subst_congr_of_absent fun z _ => by simp
    _ = t := Term.subst_id t

/-- A flow is a renaming of its copy renamed for a place. -/
theorem variant_renameAt (j : Nat) (a b : Term Symbol) :
    Variant (.pair a b) (.pair (renameAt j a) (renameAt j b)) :=
  ⟨⟨fun w => .var (Nat.unpair w).2, by rw [Term.subst_pair, renameAt_back, renameAt_back]⟩,
    ⟨fun z => .var (Nat.pair j z), rfl⟩⟩

/-! ## Renaming a path apart -/

/-- The path `p` with its flows renamed apart: the flow at the place `j` (counting from `j₀` for
the first flow) is renamed for `j`. -/
def apartFrom : Nat → Path Symbol → Path Symbol
  | j, .one a b => .one (renameAt j a) (renameAt j b)
  | j, .cons a b p => .cons (renameAt j a) (renameAt j b) (apartFrom (j + 1) p)

/-- A variable of a place before `j` is absent from the path renamed apart from `j` on. -/
theorem allAbsent_apartFrom (p : Path Symbol) :
    ∀ (j x : Nat), (Nat.unpair x).1 < j → (apartFrom j p).allAbsent x := by
  induction p with
  | one a b =>
    intro j x hx
    exact ⟨absent_renameAt (by omega) a, absent_renameAt (by omega) b⟩
  | cons a b p ih =>
    intro j x hx
    exact ⟨absent_renameAt (by omega) a, absent_renameAt (by omega) b, ih (j + 1) x (by omega)⟩

/-- **A path renamed apart has fresh scopes.** -/
theorem freshScopes_apartFrom (p : Path Symbol) : ∀ j : Nat, (apartFrom j p).freshScopes := by
  induction p with
  | one a b => intro _; trivial
  | cons a b p ih =>
    intro j
    refine ⟨fun x hx => allAbsent_apartFrom p (j + 1) x ?_, ih (j + 1)⟩
    have hj : (Nat.unpair x).1 = j :=
      Classical.byContradiction fun h => hx ⟨absent_renameAt h a, absent_renameAt h b⟩
    omega

/-! ## Paths renamed flow by flow -/

/-- The paths `p` and `q` have the same number of flows, and each flow of `q` is a renaming of
the flow of `p` at its place. -/
def Renamed : Path Symbol → Path Symbol → Prop
  | .one a b, .one c d => Variant (.pair c d) (.pair a b)
  | .cons a b p, .cons c d q => Variant (.pair c d) (.pair a b) ∧ Renamed p q
  | .one _ _, .cons _ _ _ => False
  | .cons _ _ _, .one _ _ => False

/-- **The path renamed apart is renamed flow by flow.** -/
theorem renamed_apartFrom (p : Path Symbol) : ∀ j : Nat, Renamed p (apartFrom j p) := by
  induction p with
  | one a b => intro j; exact variant_symm (variant_renameAt j a b)
  | cons a b p ih => intro j; exact ⟨variant_symm (variant_renameAt j a b), ih (j + 1)⟩

/-- The pairs realized by a flow followed by a path. -/
theorem realizes_cons_iff (a b : Term Symbol) (p : Path Symbol) (x y : Term Symbol) :
    (Path.cons a b p).realizes x y ↔ ∃ z, Instance (.pair x z) (.pair a b) ∧ p.realizes z y := by
  rw [show Path.cons a b p = appendPath (.one a b) p from rfl, realizes_appendPath]
  simp only [realizes_one_iff]

/-- **Paths renamed flow by flow realize the same pairs.** -/
theorem realizes_of_renamed : ∀ {p q : Path Symbol}, Renamed p q →
    ∀ x y : Term Symbol, p.realizes x y ↔ q.realizes x y
  | .one a b, .one c d, h, x, y => by
    rw [realizes_one_iff, realizes_one_iff]
    exact (instance_iff_of_variant h).symm
  | .cons a b p, .cons c d q, h, x, y => by
    obtain ⟨hv, hr⟩ := h
    rw [realizes_cons_iff, realizes_cons_iff]
    constructor
    · rintro ⟨z, h₁, h₂⟩
      exact ⟨z, (instance_iff_of_variant hv).mpr h₁, (realizes_of_renamed hr z y).mp h₂⟩
    · rintro ⟨z, h₁, h₂⟩
      exact ⟨z, (instance_iff_of_variant hv).mp h₁, (realizes_of_renamed hr z y).mpr h₂⟩
  | .one _ _, .cons _ _ _, h, _, _ => False.elim h
  | .cons _ _ _, .one _ _, h, _, _ => False.elim h

/-- **Every path has a copy renamed apart**: a path with fresh scopes whose flows are renamings
of those of `p`, place by place, and which realizes the pairs that `p` realizes. -/
theorem exists_apart (p : Path Symbol) :
    ∃ q : Path Symbol, q.freshScopes ∧ Renamed p q ∧ ∀ x y, q.realizes x y ↔ p.realizes x y :=
  ⟨apartFrom 0 p, freshScopes_apartFrom p 0, renamed_apartFrom p 0,
    fun x y => (realizes_of_renamed (renamed_apartFrom p 0) x y).symm⟩

/-! ## Relations decide products -/

/-- A path with fresh scopes that realizes some pair has a principal unifier. -/
theorem principal_of_realizes {p : Path Symbol} (hs : p.freshScopes) {x y : Term Symbol}
    (h : p.realizes x y) : ∃ μ : Nat → Term Symbol, Principal p.equations μ := by
  obtain ⟨ρ, hρ, -, -⟩ := p.solves_of_realizes hs h
  exact principal_exists ⟨ρ, hρ⟩

/-- **Paths with fresh scopes that realize the same pairs have renamed principal products.** -/
theorem variant_of_realizes_iff {p q : Path Symbol} (hp : p.freshScopes) (hq : q.freshScopes)
    (h : ∀ x y, p.realizes x y ↔ q.realizes x y) {μ ν : Nat → Term Symbol}
    (hμ : Principal p.equations μ) (hν : Principal q.equations ν) :
    Variant (.pair (p.first.subst μ) (p.last.subst μ)) (.pair (q.first.subst ν) (q.last.subst ν)) :=
  variant_of_instances fun x y => by
    rw [← realizes_iff_instance p hp hμ, ← realizes_iff_instance q hq hν]
    exact h x y

/-- **Paths with fresh scopes that realize the same pairs are disjoint together.** -/
theorem disjoint_iff_of_realizes_iff {p q : Path Symbol} (hp : p.freshScopes)
    (hq : q.freshScopes) (h : ∀ x y, p.realizes x y ↔ q.realizes x y) {μ ν : Nat → Term Symbol}
    (hμ : Principal p.equations μ) (hν : Principal q.equations ν) :
    ResourceOverlay.Disjoint (p.first.subst μ) (p.last.subst μ) ↔
      ResourceOverlay.Disjoint (q.first.subst ν) (q.last.subst ν) := by
  rw [disjoint_iff_realizes p hp hμ, disjoint_iff_realizes q hq hν]
  exact ⟨Rectangle.congr h, Rectangle.congr fun x y => (h x y).symm⟩

end GradedFlows
end Contraction
