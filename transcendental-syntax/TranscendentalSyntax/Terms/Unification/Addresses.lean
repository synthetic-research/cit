import TranscendentalSyntax.Terms.Size
import TranscendentalSyntax.Terms.Unification.PrincipalUnifier

/-!
# Addresses in terms

Definition 2.2(2), "Terms" (RES-003), of Paper IV (Resources) at main 34894def: the *address* of
an occurrence in a term `t` is the word over `{1, 2}` that reads its path from the root, `t|π` is
the subterm of `t` at the address `π`, and `va(t)` is the set of the addresses of the occurrences
of variables in `t`. Here an address is a list of booleans read from the root, as the paper reads
it, `false` for the letter `1` (the first component of a pair) and `true` for `2`. The subterm
`t.subtermAt? π` is `some (t|π)` when `π` is an address of `t`, and `none` otherwise, and
`VarAt t π` says that `π ∈ va(t)`. Two addresses are comparable when one is a prefix (`<+:`) of
the other.

* `subtermAt?_append`: the subterm at `π ++ ρ` is the subterm at `ρ` of the subterm at `π`.
* `subtermAt?_subst`: a substitution keeps every subterm of `t` at its address, substituted,
  `t[θ]|π = (t|π)[θ]`.
* `subtermAt?_subst_rename`, `varAt_subst_rename_iff` and `height_subst_rename`: a substitution
  that sends each variable of `t` to a variable adds no address to `t`, keeps the addresses of
  its variables, and keeps its height.
* `not_absent_of_subtermAt?`: the variable at an address of `t` occurs in `t`, and
  `not_varAt_symbol`: no variable sits at an address of a symbol.
* `VarAt.eq_of_prefix` and `VarAt.eq_of_prefixes`: variables sit at leaves, so no two distinct
  addresses of `va(t)` are comparable, and two addresses of `va(t)` that are prefixes of one
  address are equal.

Lemma 2.5, "Overlay" (RES-006), is proved with these facts in
`Width/Chains/OverlayAddresses.lean`.

Uses, from the core: `Term` with `var`, `symbol`, `pair` and `subst`; `Term.Absent`;
`ProtectedFork.height`.
-/

namespace TranscendentalSyntax
namespace Term

universe u

variable {Symbol : Type u}

/-- **The subterm at an address** (Definition 2.2(2)): `t.subtermAt? π` is `some (t|π)` when `π`
is an address of `t`, read from the root, `false` for the first component of a pair and `true`
for the second, and `none` otherwise. -/
def subtermAt? (t : Term Symbol) : List Bool → Option (Term Symbol)
  | [] => some t
  | b :: π =>
    match t with
    | .pair l r => subtermAt? (cond b r l) π
    | .var _ => none
    | .symbol _ => none

/-- **An address read in two parts**: the subterm at `π ++ ρ` is the subterm at `ρ` of the
subterm at `π`. -/
theorem subtermAt?_append (t : Term Symbol) (π ρ : List Bool) :
    t.subtermAt? (π ++ ρ) = (t.subtermAt? π).bind fun u => u.subtermAt? ρ := by
  induction π generalizing t with
  | nil => rfl
  | cons b π ih =>
    cases t with
    | var _ => rfl
    | symbol _ => rfl
    | pair l r => exact ih (cond b r l)

/-- **A substitution keeps every subterm at its address**, substituted: if `t|π = u`, then
`t[θ]|π = u[θ]`. -/
theorem subtermAt?_subst (θ : Nat → Term Symbol) {t u : Term Symbol} {π : List Bool}
    (h : t.subtermAt? π = some u) : (t.subst θ).subtermAt? π = some (u.subst θ) := by
  induction π generalizing t with
  | nil =>
    have e : t = u := Option.some.inj h
    subst e
    rfl
  | cons b π ih =>
    cases t with
    | var _ => cases h
    | symbol _ => cases h
    | pair l r =>
      cases b
      · exact ih (t := l) h
      · exact ih (t := r) h

/-- **A renaming adds no address.** If `θ` sends each variable of `t` to a variable, then `t[θ]`
has the addresses of `t`, with the subterms of `t` substituted. -/
theorem subtermAt?_subst_rename {θ : Nat → Term Symbol} {t : Term Symbol}
    (hθ : ∀ x, ¬ Absent x t → ∃ y, θ x = .var y) (π : List Bool) :
    (t.subst θ).subtermAt? π = (t.subtermAt? π).map (subst θ) := by
  induction t generalizing π with
  | var x =>
    cases π with
    | nil => rfl
    | cons b π =>
      obtain ⟨y, hy⟩ := hθ x (fun h => h rfl)
      show (θ x).subtermAt? (b :: π) = none
      rw [hy]
      rfl
  | symbol _ =>
    cases π with
    | nil => rfl
    | cons _ _ => rfl
  | pair l r ihl ihr =>
    cases π with
    | nil => rfl
    | cons b π =>
      cases b
      · exact ihl (fun x hx => hθ x (fun h => hx h.1)) π
      · exact ihr (fun x hx => hθ x (fun h => hx h.2)) π

/-- **A renaming keeps the height**: if `θ` sends each variable of `t` to a variable, then
`t[θ]` has the height of `t`. -/
theorem height_subst_rename {θ : Nat → Term Symbol} {t : Term Symbol}
    (hθ : ∀ x, ¬ Absent x t → ∃ y, θ x = .var y) :
    ProtectedFork.height (t.subst θ) = ProtectedFork.height t := by
  induction t with
  | var x =>
    obtain ⟨y, hy⟩ := hθ x (fun h => h rfl)
    show ProtectedFork.height (θ x) = 0
    rw [hy]
    rfl
  | symbol _ => rfl
  | pair l r ihl ihr =>
    show 1 + max (ProtectedFork.height (l.subst θ)) (ProtectedFork.height (r.subst θ)) =
      1 + max (ProtectedFork.height l) (ProtectedFork.height r)
    rw [ihl (fun x hx => hθ x (fun h => hx h.1)), ihr (fun x hx => hθ x (fun h => hx h.2))]

/-- `π ∈ va(t)`: the term `t` has a variable at the address `π`. -/
def VarAt (t : Term Symbol) (π : List Bool) : Prop :=
  ∃ y, t.subtermAt? π = some (.var y)

/-- The variable at an address of `t` occurs in `t`. -/
theorem not_absent_of_subtermAt? {t : Term Symbol} {π : List Bool} {y : Nat}
    (h : t.subtermAt? π = some (.var y)) : ¬ Absent y t := by
  induction π generalizing t with
  | nil =>
    have e : t = .var y := Option.some.inj h
    subst e
    exact fun hy => hy rfl
  | cons b π ih =>
    cases t with
    | var _ => cases h
    | symbol _ => cases h
    | pair l r =>
      cases b
      · exact fun hy => ih (t := l) h hy.1
      · exact fun hy => ih (t := r) h hy.2

/-- No variable sits at an address of a symbol. -/
theorem not_varAt_symbol (s : Symbol) (π : List Bool) : ¬ VarAt (.symbol s) π := by
  rintro ⟨y, hy⟩
  cases π with
  | nil => cases hy
  | cons _ _ => cases hy

/-- **A renaming keeps the addresses of the variables**: if `θ` sends each variable of `t` to a
variable, then `va(t[θ]) = va(t)`. -/
theorem varAt_subst_rename_iff {θ : Nat → Term Symbol} {t : Term Symbol}
    (hθ : ∀ x, ¬ Absent x t → ∃ y, θ x = .var y) (π : List Bool) :
    VarAt (t.subst θ) π ↔ VarAt t π := by
  unfold VarAt
  rw [subtermAt?_subst_rename hθ π]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨u, hu, hsu⟩ := Option.map_eq_some_iff.mp hy
    cases u with
    | var x => exact ⟨x, hu⟩
    | symbol _ => cases hsu
    | pair _ _ => cases hsu
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := hθ x (not_absent_of_subtermAt? hx)
    exact ⟨y, by rw [hx]; exact congrArg some hy⟩

/-- **No address below a variable**: an address of `va(t)` that is a prefix of another is equal to
it. -/
theorem VarAt.eq_of_prefix {t : Term Symbol} {π ρ : List Bool} (hπ : VarAt t π)
    (hρ : VarAt t ρ) (h : π <+: ρ) : π = ρ := by
  obtain ⟨δ, rfl⟩ := h
  obtain ⟨y, hy⟩ := hπ
  obtain ⟨z, hz⟩ := hρ
  rw [subtermAt?_append, hy] at hz
  cases δ with
  | nil => exact (List.append_nil π).symm
  | cons _ _ => cases hz

/-- **`va(t)` is an antichain**: two addresses of `va(t)` that are prefixes of one address are
equal. -/
theorem VarAt.eq_of_prefixes {t : Term Symbol} {π ρ α : List Bool} (hπ : VarAt t π)
    (hρ : VarAt t ρ) (h₁ : π <+: α) (h₂ : ρ <+: α) : π = ρ := by
  rcases List.prefix_or_prefix_of_prefix h₁ h₂ with h | h
  · exact hπ.eq_of_prefix hρ h
  · exact (hρ.eq_of_prefix hπ h).symm

end Term
end TranscendentalSyntax
