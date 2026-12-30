import TranscendentalSyntax.Terms.Unification.Addresses
import TranscendentalSyntax.Width.Chains.Closure

/-!
# The addresses of an overlay

Lemma 2.5, "Overlay" (RES-006), of Paper IV (Resources) at main 34894def, with addresses read
from the root, as the paper reads them (`Term.subtermAt?` of `Terms/Unification/Addresses.lean`).
Let `t` and `t'` be linear terms with no common variable, such that the equation `t ≐ t'` has a
unifier, let `θ` be a principal unifier of it, and `t̄ := t[θ] = t'[θ]` (`overlay_addresses`):

1. the addresses of `t̄` are those of `t` and those of `t'`, and `t̄` has a pair or a symbol at
   each address where `t` or `t'` has one: there, `t̄|π = (t|π)[θ]` or `t̄|π = (t'|π)[θ]`;
2. the addresses of the variables of `t̄` are the longer members of the comparable pairs
   `(π, π')` with `π ∈ va(t)` and `π' ∈ va(t')`, either member when the two are equal; distinct
   comparable pairs give distinct addresses, which hold distinct variables, and `t̄` is linear;
3. for every variable `y` of `t` or of `t'`, at the address `π`, `y[θ] = t̄|π`;
4. `hgt(t̄) = max(hgt(t), hgt(t'))`.

The proof follows the paper's first two steps: the structural overlay `c` of `t` and `t'`
(`Overlay`, with `overlay_exists`) and its addresses, by induction. The addresses of `c` are
those of `t` and `t'` (`Overlay.isSome_iff`), its variables sit at the longer members of the
comparable pairs (`Overlay.varAt_iff`), and its height is the larger height (`Overlay.height_eq`);
none of these needs linearity. The last two steps differ. The paper builds a unifier `θ₀` from
`c`, shows that it is principal, and writes `θ = θ₀σ` by Lemma "Principal unifiers" of Paper I.
Here a round trip shows instead that every principal unifier `θ` renames the variables of `c`
(`principal_overlay`): `Overlay.realize` gives a unifier `ν` with `t[ν] = c`, principality gives
`ν = θσ` for a substitution `σ`, and `Overlay.agrees` gives `c[θ] = t̄`; so `c[θ][σ] = c`, and `θ`
sends the variables of `c` to distinct variables. Hence `t̄` has the addresses and the variable
addresses of `c`, and part (4) comes from `Overlay.height_eq`, proved by induction on the
overlay, not from part (1). Part (3), and the kinds in part (1), hold for every unifier
(`Term.subtermAt?_subst`). The linearity of `t̄` is `principal_middle_linear`, and a linear term
has each variable at one address only (`linear_address_unique`).

Uses, from the core: `Term` with `var`, `symbol`, `pair`, `subst`, `subst_comp` and
`subst_congr_of_absent`, `Term.var.inj`; `Term.Absent`; `ProtectedFork.height`;
`Width/Chains/Overlay.lean` (`Overlay` with `left`, `right`, `symbol` and `pair`, `Linear`,
`Disjoint`, `overlay_exists`, `Overlay.realize`, `Overlay.agrees`); `Width/Chains/Closure.lean`
(`subst_eq_on_occ`, `principal_middle_linear`); `FiniteUnification.Principal`, `Solves` and
`solves_cons_iff`; `Terms/Unification/Addresses.lean` (`subtermAt?`, `VarAt`, `subtermAt?_subst`,
`subtermAt?_subst_rename`, `varAt_subst_rename_iff`, `height_subst_rename`,
`not_absent_of_subtermAt?`, `not_varAt_symbol`, `VarAt.eq_of_prefixes`).
-/

namespace TranscendentalSyntax
namespace ResourceOverlay

universe u

variable {Symbol : Type u}

/-- **The overlay under a principal unifier.** For linear terms `a` and `b` with no common
variable, a structural overlay `c` of `a` and `b`, and a principal unifier `θ` of `a ≐ b`, the
substitution `θ` renames the variables of `c`: it sends each of them to a variable, and distinct
ones to distinct variables; and `c[θ] = a[θ]`. -/
theorem principal_overlay {a b c : Term Symbol} {θ : Nat → Term Symbol} (hc : Overlay a b c)
    (ha : Linear a) (hb : Linear b) (hd : Disjoint a b)
    (hθ : FiniteUnification.Principal [(a, b)] θ) :
    (∀ x, ¬ Term.Absent x c → ∃ y, θ x = .var y) ∧
      (∀ x₁ x₂, ¬ Term.Absent x₁ c → ¬ Term.Absent x₂ c → θ x₁ = θ x₂ → x₁ = x₂) ∧
      c.subst θ = a.subst θ := by
  have he := ((FiniteUnification.solves_cons_iff a b [] θ).mp hθ.1).1
  obtain ⟨ν, hνa, hνb⟩ := hc.realize ha hb hd
  have hn : FiniteUnification.Solves [(a, b)] ν :=
    (FiniteUnification.solves_cons_iff a b [] ν).mpr
      ⟨hνa.trans hνb.symm, by simp [FiniteUnification.Solves]⟩
  obtain ⟨σ, hσ⟩ := hθ.2 ν hn
  have hca : c.subst θ = a.subst θ := hc.agrees θ he
  have hround : c.subst (fun z => (θ z).subst σ) = c := by
    rw [← Term.subst_comp, hca, Term.subst_comp, ← hνa]
    exact Term.subst_congr_of_absent fun x _ => (hσ x).symm
  have hback : ∀ x, ¬ Term.Absent x c → (θ x).subst σ = .var x := fun x hx =>
    ResourceClosure.subst_eq_on_occ hround x hx
  refine ⟨fun x hx => ?_, fun x₁ x₂ h₁ h₂ h₁₂ => ?_, hca⟩
  · have h := hback x hx
    cases hx' : θ x with
    | var y => exact ⟨y, rfl⟩
    | symbol _ =>
      rw [hx'] at h
      cases h
    | pair _ _ =>
      rw [hx'] at h
      cases h
  · have e : Term.var x₁ = (Term.var x₂ : Term Symbol) := by
      rw [← hback x₁ h₁, ← hback x₂ h₂, h₁₂]
    exact Term.var.inj e

/-- **The addresses of a structural overlay** are those of its two terms. -/
theorem Overlay.isSome_iff {a b c : Term Symbol} (h : Overlay a b c) (π : List Bool) :
    (c.subtermAt? π).isSome ↔ (a.subtermAt? π).isSome ∨ (b.subtermAt? π).isSome := by
  induction h generalizing π with
  | left x b =>
    refine ⟨Or.inr, fun h => h.elim (fun hx => ?_) id⟩
    cases π with
    | nil => rfl
    | cons _ _ => cases hx
  | right a y =>
    refine ⟨Or.inl, fun h => h.elim id (fun hy => ?_)⟩
    cases π with
    | nil => rfl
    | cons _ _ => cases hy
  | symbol _ => exact ⟨Or.inl, fun h => h.elim id id⟩
  | pair _ _ ih₁ ih₂ =>
    cases π with
    | nil => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | cons d π =>
      cases d
      · exact ih₁ π
      · exact ih₂ π

/-- **The variables of a structural overlay** sit at the longer members of the comparable pairs
of addresses of variables of its two terms, either member when the two are equal. -/
theorem Overlay.varAt_iff {a b c : Term Symbol} (h : Overlay a b c) (α : List Bool) :
    Term.VarAt c α ↔ ∃ π π', Term.VarAt a π ∧ Term.VarAt b π' ∧
      (π <+: π' ∧ α = π' ∨ π' <+: π ∧ α = π) := by
  induction h generalizing α with
  | left x b =>
    constructor
    · exact fun hα => ⟨[], α, ⟨x, rfl⟩, hα, Or.inl ⟨List.nil_prefix, rfl⟩⟩
    · rintro ⟨π, π', ⟨y, hy⟩, hπ', hp⟩
      cases π with
      | cons _ _ => cases hy
      | nil =>
        rcases hp with ⟨_, rfl⟩ | ⟨hp, rfl⟩
        · exact hπ'
        · rw [List.prefix_nil] at hp
          rw [hp] at hπ'
          exact hπ'
  | right a y =>
    constructor
    · exact fun hα => ⟨α, [], hα, ⟨y, rfl⟩, Or.inr ⟨List.nil_prefix, rfl⟩⟩
    · rintro ⟨π, π', hπ, ⟨z, hz⟩, hp⟩
      cases π' with
      | cons _ _ => cases hz
      | nil =>
        rcases hp with ⟨hp, rfl⟩ | ⟨_, rfl⟩
        · rw [List.prefix_nil] at hp
          rw [hp] at hπ
          exact hπ
        · exact hπ
  | symbol s =>
    exact ⟨fun hα => absurd hα (Term.not_varAt_symbol s α),
      fun ⟨π, _, hπ, _⟩ => absurd hπ (Term.not_varAt_symbol s π)⟩
  | @pair a₁ a₂ b₁ b₂ c₁ c₂ _ _ ih₁ ih₂ =>
    constructor
    · intro hα
      cases α with
      | nil => exact absurd hα (fun ⟨_, hy⟩ => by cases hy)
      | cons d α =>
        cases d
        · obtain ⟨π, π', hπ, hπ', hp⟩ := (ih₁ α).mp hα
          refine ⟨false :: π, false :: π', hπ, hπ', ?_⟩
          rcases hp with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
          · exact Or.inl ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, rfl⟩
          · exact Or.inr ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, rfl⟩
        · obtain ⟨π, π', hπ, hπ', hp⟩ := (ih₂ α).mp hα
          refine ⟨true :: π, true :: π', hπ, hπ', ?_⟩
          rcases hp with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
          · exact Or.inl ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, rfl⟩
          · exact Or.inr ⟨List.cons_prefix_cons.mpr ⟨rfl, hp⟩, rfl⟩
    · rintro ⟨π, π', hπ, hπ', hp⟩
      cases π with
      | nil => exact absurd hπ (fun ⟨_, hy⟩ => by cases hy)
      | cons d π =>
        cases π' with
        | nil => exact absurd hπ' (fun ⟨_, hy⟩ => by cases hy)
        | cons d' π' =>
          rcases hp with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
          · obtain ⟨hdd, hq⟩ := List.cons_prefix_cons.mp hp
            cases d <;> cases d' <;> try cases hdd
            · exact (ih₁ π').mpr ⟨π, π', hπ, hπ', Or.inl ⟨hq, rfl⟩⟩
            · exact (ih₂ π').mpr ⟨π, π', hπ, hπ', Or.inl ⟨hq, rfl⟩⟩
          · obtain ⟨hdd, hq⟩ := List.cons_prefix_cons.mp hp
            cases d <;> cases d' <;> try cases hdd
            · exact (ih₁ π).mpr ⟨π, π', hπ, hπ', Or.inr ⟨hq, rfl⟩⟩
            · exact (ih₂ π).mpr ⟨π, π', hπ, hπ', Or.inr ⟨hq, rfl⟩⟩

/-- **The height of a structural overlay** is the larger of the heights of its two terms. -/
theorem Overlay.height_eq {a b c : Term Symbol} (h : Overlay a b c) :
    ProtectedFork.height c = max (ProtectedFork.height a) (ProtectedFork.height b) := by
  induction h with
  | left _ b => exact (Nat.zero_max _).symm
  | right a _ => exact (Nat.max_zero _).symm
  | symbol _ => rfl
  | @pair a₁ a₂ b₁ b₂ c₁ c₂ _ _ ih₁ ih₂ =>
    show 1 + max (ProtectedFork.height c₁) (ProtectedFork.height c₂) =
      max (1 + max (ProtectedFork.height a₁) (ProtectedFork.height a₂))
        (1 + max (ProtectedFork.height b₁) (ProtectedFork.height b₂))
    rw [ih₁, ih₂]
    omega

/-- **A linear term has each variable at one address only.** -/
theorem linear_address_unique {t : Term Symbol} (ht : Linear t) {α β : List Bool} {y : Nat}
    (hα : t.subtermAt? α = some (.var y)) (hβ : t.subtermAt? β = some (.var y)) : α = β := by
  induction t generalizing α β with
  | var _ =>
    cases α with
    | cons _ _ => cases hα
    | nil =>
      cases β with
      | nil => rfl
      | cons _ _ => cases hβ
  | symbol _ =>
    cases α with
    | nil => cases hα
    | cons _ _ => cases hα
  | pair l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := ht
    cases α with
    | nil => cases hα
    | cons d α =>
      cases β with
      | nil => cases hβ
      | cons e β =>
        cases d <;> cases e
        · exact congrArg (List.cons false) (ihl hl (α := α) (β := β) hα hβ)
        · exact absurd (hd y (Term.not_absent_of_subtermAt? (t := l) (π := α) hα))
            (Term.not_absent_of_subtermAt? (t := r) (π := β) hβ)
        · exact absurd (hd y (Term.not_absent_of_subtermAt? (t := l) (π := β) hβ))
            (Term.not_absent_of_subtermAt? (t := r) (π := α) hα)
        · exact congrArg (List.cons true) (ihr hr (α := α) (β := β) hα hβ)

/-- **Lemma 2.5 of Paper IV** (*Overlay*, RES-006), with addresses read from the root. For linear
terms `a` and `b` with no common variable and a principal unifier `θ` of `a ≐ b`, the unified term
`a[θ]` (1) has exactly the addresses of `a` and of `b`, with `(a|π)[θ]` or `(b|π)[θ]` at each of
them, so a pair or a symbol where `a` or `b` has one, and (3) `y[θ]` at the address of each variable
`y` of `a` or `b`; (2) its variables sit at the longer members of the comparable pairs of addresses
of variables of `a` and of `b`, comparable pairs whose members are prefixes of one address are
equal, it has each variable at one address only, and it is linear; and (4) its height is the larger
of the heights of `a` and `b`. -/
theorem overlay_addresses {a b : Term Symbol} {θ : Nat → Term Symbol}
    (ha : Linear a) (hb : Linear b) (hd : Disjoint a b)
    (hθ : FiniteUnification.Principal [(a, b)] θ) :
    (∀ π, ((a.subst θ).subtermAt? π).isSome ↔
      (a.subtermAt? π).isSome ∨ (b.subtermAt? π).isSome) ∧
    (∀ π u, (a.subtermAt? π = some u ∨ b.subtermAt? π = some u) →
      (a.subst θ).subtermAt? π = some (u.subst θ)) ∧
    (∀ α, Term.VarAt (a.subst θ) α ↔ ∃ π π', Term.VarAt a π ∧ Term.VarAt b π' ∧
      (π <+: π' ∧ α = π' ∨ π' <+: π ∧ α = π)) ∧
    (∀ α π₁ π₂ π₁' π₂', Term.VarAt a π₁ → Term.VarAt a π₂ → Term.VarAt b π₁' →
      Term.VarAt b π₂' → π₁ <+: α → π₂ <+: α → π₁' <+: α → π₂' <+: α →
      π₁ = π₂ ∧ π₁' = π₂') ∧
    (∀ α β y, (a.subst θ).subtermAt? α = some (.var y) →
      (a.subst θ).subtermAt? β = some (.var y) → α = β) ∧
    Linear (a.subst θ) ∧
    ProtectedFork.height (a.subst θ) =
      max (ProtectedFork.height a) (ProtectedFork.height b) := by
  have he := ((FiniteUnification.solves_cons_iff a b [] θ).mp hθ.1).1
  obtain ⟨c, hc⟩ := overlay_exists he
  obtain ⟨hren, -, hca⟩ := principal_overlay hc ha hb hd hθ
  have hlin := ResourceClosure.principal_middle_linear ha hb hd hθ
  refine ⟨fun π => ?_, fun π u hu => ?_, fun α => ?_,
    fun α π₁ π₂ π₁' π₂' h₁ h₂ h₁' h₂' p₁ p₂ p₁' p₂' =>
      ⟨h₁.eq_of_prefixes h₂ p₁ p₂, h₁'.eq_of_prefixes h₂' p₁' p₂'⟩,
    fun α β y hα hβ => linear_address_unique hlin hα hβ, hlin, ?_⟩
  · rw [← hca, Term.subtermAt?_subst_rename hren, Option.isSome_map]
    exact hc.isSome_iff π
  · rcases hu with hu | hu
    · exact Term.subtermAt?_subst θ hu
    · rw [he]
      exact Term.subtermAt?_subst θ hu
  · rw [← hca, Term.varAt_subst_rename_iff hren]
    exact hc.varAt_iff α
  · rw [← hca, Term.height_subst_rename hren]
    exact hc.height_eq

end ResourceOverlay
end TranscendentalSyntax
