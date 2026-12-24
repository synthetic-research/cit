import TranscendentalSyntax.Width.Chains.Path

/-!
# Reversed paths

The reversed path of a path of flows `[a₁, b₁], …, [aₙ, bₙ]` takes the flows `[bₙ, aₙ], …,
[b₁, a₁]`. It has the same equations, each with its two sides swapped, so the same principal
unifiers, and its residual has the two arguments of the residual of the path, swapped. This is the
remark after Theorem "Largest residuals", being placed in Paper IV (Resources) Section 3.4 after
Theorem "Polynomial residuals" (RES-018), and the step "the reversed path has the two arguments of
the residual swapped" of its proof; it also holds the paths of Definition 2.4 (RES-005) in the
core's form, a list whose head is the first flow.

Uses, from the core: `ResourcePath.Path` with `first`, `last`, `equations`, `allAbsent`,
`freshScopes` and `allRules`; `Term.Absent`; `FiniteUnification.Solves` and `Principal`.
-/

namespace Contraction
namespace Residuals

open TranscendentalSyntax ResourcePath FiniteUnification

universe u
variable {Symbol : Type u}

/-- The path `p` followed by the flow `[c, e]`. -/
def addLast : Path Symbol → Term Symbol → Term Symbol → Path Symbol
  | .one a b, c, e => .cons a b (.one c e)
  | .cons a b p, c, e => .cons a b (addLast p c e)

/-- The reversed path: the flows `[b, a]` for the flows `[a, b]` of `p`, in the opposite
order. -/
def reversePath : Path Symbol → Path Symbol
  | .one a b => .one b a
  | .cons a b p => addLast (reversePath p) b a

theorem first_addLast (p : Path Symbol) (c e : Term Symbol) : (addLast p c e).first = p.first := by
  cases p <;> rfl

theorem last_addLast (p : Path Symbol) (c e : Term Symbol) : (addLast p c e).last = e := by
  induction p with
  | one _ _ => rfl
  | cons _ _ _ ih => exact ih

theorem equations_addLast (p : Path Symbol) (c e : Term Symbol) :
    (addLast p c e).equations = p.equations ++ [(p.last, c)] := by
  induction p with
  | one _ _ => rfl
  | cons a b p ih =>
    change (b, (addLast p c e).first) :: (addLast p c e).equations =
      (b, p.first) :: (p.equations ++ [(p.last, c)])
    rw [first_addLast, ih]

theorem allAbsent_addLast (p : Path Symbol) (c e : Term Symbol) (x : Nat) :
    (addLast p c e).allAbsent x ↔ p.allAbsent x ∧ Term.Absent x c ∧ Term.Absent x e := by
  induction p with
  | one _ _ => exact and_assoc.symm
  | cons _ _ _ ih =>
    change _ ∧ _ ∧ _ ↔ (_ ∧ _ ∧ _) ∧ _
    rw [ih]
    simp only [and_assoc]

theorem allRules_addLast (p : Path Symbol) (c e : Term Symbol)
    (P : Term Symbol → Term Symbol → Prop) :
    (addLast p c e).allRules P ↔ p.allRules P ∧ P c e := by
  induction p with
  | one _ _ => exact Iff.rfl
  | cons _ _ _ ih =>
    change _ ∧ _ ↔ (_ ∧ _) ∧ _
    rw [ih, and_assoc]

theorem freshScopes_addLast (p : Path Symbol) (c e : Term Symbol) (hp : p.freshScopes)
    (hd : ∀ x, ¬ Term.Absent x (.pair c e) → p.allAbsent x) : (addLast p c e).freshScopes := by
  induction p with
  | one a b =>
    refine ⟨fun x hx => ?_, trivial⟩
    apply Classical.byContradiction
    intro hce
    exact hx (hd x hce)
  | cons a b p ih =>
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨fun x hx => (allAbsent_addLast p c e x).mpr ⟨hp1 x hx, ?_⟩,
      ih hp2 fun x hx => (hd x hx).2.2⟩
    apply Classical.byContradiction
    intro hce
    exact hx ⟨(hd x hce).1, (hd x hce).2.1⟩

theorem first_reverse (p : Path Symbol) : (reversePath p).first = p.last := by
  induction p with
  | one _ _ => rfl
  | cons _ _ _ ih => exact (first_addLast _ _ _).trans ih

theorem last_reverse (p : Path Symbol) : (reversePath p).last = p.first := by
  cases p with
  | one _ _ => rfl
  | cons _ _ _ => exact last_addLast _ _ _

theorem equations_reverse (p : Path Symbol) :
    (reversePath p).equations = (p.equations.map Prod.swap).reverse := by
  induction p with
  | one _ _ => rfl
  | cons a b p ih =>
    change (addLast (reversePath p) b a).equations = _
    rw [equations_addLast, ih, last_reverse]
    simp [Path.equations]

theorem allAbsent_reverse (p : Path Symbol) (x : Nat) :
    (reversePath p).allAbsent x ↔ p.allAbsent x := by
  induction p with
  | one _ _ => exact and_comm
  | cons a b p ih =>
    change (addLast (reversePath p) b a).allAbsent x ↔ _ ∧ _ ∧ _
    rw [allAbsent_addLast, ih]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, h2, h1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, h2, h1⟩

/-- No two flows of the reversed path share a variable, when no two flows of the path do. -/
theorem freshScopes_reverse (p : Path Symbol) (hp : p.freshScopes) :
    (reversePath p).freshScopes := by
  induction p with
  | one _ _ => trivial
  | cons a b p ih =>
    obtain ⟨hd, hp'⟩ := hp
    refine freshScopes_addLast _ b a (ih hp') fun x hx => (allAbsent_reverse p x).mpr (hd x ?_)
    exact fun hab => hx ⟨hab.2, hab.1⟩

/-- Each flow `[b, a]` of the reversed path satisfies `P a b`. -/
theorem allRules_reverse (p : Path Symbol) {P : Term Symbol → Term Symbol → Prop}
    (hp : p.allRules P) : (reversePath p).allRules (fun a b => P b a) := by
  induction p with
  | one _ _ => exact hp
  | cons a b p ih => exact (allRules_addLast _ b a _).mpr ⟨ih hp.2, hp.1⟩

theorem solves_reverse_iff (p : Path Symbol) (ρ : Nat → Term Symbol) :
    Solves (reversePath p).equations ρ ↔ Solves p.equations ρ := by
  rw [equations_reverse]
  constructor
  · intro hs e he
    exact (hs e.swap (List.mem_reverse.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))).symm
  · intro hs e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
    exact (hs e' he').symm

/-- The reversed path has the principal unifiers of the path. -/
theorem principal_reverse_iff (p : Path Symbol) (μ : Nat → Term Symbol) :
    Principal (reversePath p).equations μ ↔ Principal p.equations μ := by
  unfold Principal
  simp only [solves_reverse_iff]

end Residuals
end Contraction
