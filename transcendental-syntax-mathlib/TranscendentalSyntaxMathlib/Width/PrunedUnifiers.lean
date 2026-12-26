import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntaxMathlib.Width.Rounds

/-!
# Pruned unifiers

The step from depths to heights in the proof of rows 2 and 4 of Theorem 7.12, "Decidable
fragments" (RES-082), of Paper IV (Resources) at main 67ceca11 (Appendix A.6, "Linear arguments
and one-sided sharing"). The paper takes this step from Lemma A.29, "Forced labels"; this module
proves the part that the bound of row 4 uses, in another way.

* **Sites** (Appendix A.6, "Forced labels"): a site of a matching `Γ` is an occurrence `(γ, r)`
  with an address `ω`. It is *labelled* when the argument `t_r^γ` has at `ω` a subterm that is not
  a variable. The paper's *moves* join two sites. A link move joins `((γ, r), ω)` and
  `((γ', r'), ω)` when a link joins the two occurrences. A sharing move joins `((γ, r), ω₁ω)` and
  `((γ, r'), ω₂ω)` when `t_r|_{ω₁}` and `t_{r'}|_{ω₂}` are one variable (`VarPlaceOn`,
  `TermAt`).
* **Pruning** (`pruneOutside`, `prunedSubst`): given a unifier `θ` of `Γ` and a set `L` of sites,
  keep the nodes of each value `t_r^γ[θ]` at the sites in `L`, from the root down, and put the
  symbol `c`, the paper's `nil`, at the first site outside `L`.
* **Pruned unifiers** (`exists_ground_unifier_of_closed`): let `L` contain every labelled site of
  an argument on `R`, pass along both kinds of moves, and hold only at sites of depth less than
  `d`. Then pruning `θ` gives a ground unifier of `Γ` under which every argument on `R` of every
  instance, linked or not, has height at most `d`.

**The route.** Lemma A.29 shows, for a matching with no two different labels forced at one site
and with the forced sites of depth at most `n`, that a ground unifier within height `n + 1` exists.
It builds the unifier from the forced labels. Here a unifier `θ` is given, and `θ` supplies the
nodes: pruning it keeps one value for each variable (`prunedSubst_eq_pruneOutside`), and keeps
the two sides of each link equal, because `L` passes along the link (`pruneOutside_congr`). Any
set of sites with the three properties will do. The sites at which a label is forced form the
least one.

**Addresses** are read from the place up to the root, as in `Width/Rounds.lean`: the child `b` of
the node at `ω` is at `b :: ω`, and the address `ω₁ω` of the paper, `ω₁` first from the root, is
`ω ++ ω₁` here.

Uses, from the core: `Interaction` with `literal`, `argument`, `equations` and `Linked`,
`Interaction.argument_eq_some`, `Interaction.solves_equations_iff`, `slot`, `Term.Absent`,
`Term.rename`, `Term.subst`, `height`. From this package: `Width/Rounds.lean` (`Address`,
`subtermAt`, `child?`, `TermAt`) and `Width/Matchings.lean` (`IsMatching`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Pruning a term -/

section Prune

variable (c : Symbol)

open scoped Classical in
/-- **Pruning** the term `v`, which sits at the address `ω`, at the addresses outside `L`: the
node at an address in `L` is kept, and the subterm at the first address outside `L` becomes the
symbol `c`. A variable becomes `c` too, so a pruned term is ground (`absent_pruneOutside`). -/
noncomputable def pruneOutside (L : Address → Prop) : Address → Term Symbol → Term Symbol
  | ω, .pair l r =>
    if L ω then .pair (pruneOutside L (false :: ω) l) (pruneOutside L (true :: ω) r) else .symbol c
  | ω, .symbol a => if L ω then .symbol a else .symbol c
  | _, .var _ => .symbol c

variable {c}

/-- A pruned term has no variable. -/
theorem absent_pruneOutside (L : Address → Prop) (y : Nat) :
    ∀ (ω : Address) (v : Term Symbol), Term.Absent y (pruneOutside c L ω v)
  | ω, .pair l r => by
    by_cases h : L ω
    · simp only [pruneOutside, h, ↓reduceIte]
      exact show Term.Absent y _ ∧ Term.Absent y _ from
        ⟨absent_pruneOutside L y _ l, absent_pruneOutside L y _ r⟩
    · simp only [pruneOutside, h, ↓reduceIte]
      trivial
  | ω, .symbol _ => by
    by_cases h : L ω <;> simp only [pruneOutside, h, ↓reduceIte] <;> trivial
  | _, .var _ => by
    simp only [pruneOutside]
    trivial

/-- **Pruning reads only the addresses below the term**: two sets that agree at the addresses
below `ω` and below `ω'` prune a term in the same way, from `ω` and from `ω'`. -/
theorem pruneOutside_congr {L L' : Address → Prop} :
    ∀ {ω ω' : Address} (v : Term Symbol), (∀ ζ, L (ζ ++ ω) ↔ L' (ζ ++ ω')) →
      pruneOutside c L ω v = pruneOutside c L' ω' v
  | ω, ω', .pair l r, h => by
    have h₀ : L ω ↔ L' ω' := h []
    have hl : ∀ ζ, L (ζ ++ false :: ω) ↔ L' (ζ ++ false :: ω') := fun ζ => by
      simpa only [List.append_assoc, List.singleton_append] using h (ζ ++ [false])
    have hr : ∀ ζ, L (ζ ++ true :: ω) ↔ L' (ζ ++ true :: ω') := fun ζ => by
      simpa only [List.append_assoc, List.singleton_append] using h (ζ ++ [true])
    by_cases hL : L ω
    · simp only [pruneOutside, hL, h₀.mp hL, ↓reduceIte, pruneOutside_congr l hl,
        pruneOutside_congr r hr]
    · simp only [pruneOutside, hL, mt h₀.mpr hL, ↓reduceIte]
  | ω, ω', .symbol _, h => by
    have h₀ : L ω ↔ L' ω' := h []
    by_cases hL : L ω
    · simp only [pruneOutside, hL, h₀.mp hL, ↓reduceIte]
    · simp only [pruneOutside, hL, mt h₀.mpr hL, ↓reduceIte]
  | _, _, .var _, _ => rfl

/-- **The height of a pruned term**: when every address in `L` is shorter than `d`, the term
pruned from an address `ω` of length at most `d` has height at most `d - |ω|`. -/
theorem height_pruneOutside {L : Address → Prop} {d : Nat} (hL : ∀ ω, L ω → ω.length < d) :
    ∀ (ω : Address) (v : Term Symbol), ω.length ≤ d → height (pruneOutside c L ω v) + ω.length ≤ d
  | ω, .pair l r, hω => by
    by_cases h : L ω
    · have hd := hL ω h
      have h₁ := height_pruneOutside hL (false :: ω) l (by simp only [List.length_cons]; omega)
      have h₂ := height_pruneOutside hL (true :: ω) r (by simp only [List.length_cons]; omega)
      simp only [List.length_cons] at h₁ h₂
      simp only [pruneOutside, h, ↓reduceIte]
      have hm := max_le
        (show height (pruneOutside c L (false :: ω) l) ≤ d - (ω.length + 1) by omega)
        (show height (pruneOutside c L (true :: ω) r) ≤ d - (ω.length + 1) by omega)
      change 1 + max (height (pruneOutside c L (false :: ω) l))
        (height (pruneOutside c L (true :: ω) r)) + ω.length ≤ d
      omega
    · simp only [pruneOutside, h, ↓reduceIte]
      change 0 + ω.length ≤ d
      omega
  | ω, .symbol _, hω => by
    by_cases h : L ω
    · simp only [pruneOutside, h, ↓reduceIte]
      change 0 + ω.length ≤ d
      omega
    · simp only [pruneOutside, h, ↓reduceIte]
      change 0 + ω.length ≤ d
      omega
  | ω, .var _, hω => by
    simp only [pruneOutside]
    change 0 + ω.length ≤ d
    omega

end Prune

/-! ## Pruning a unifier of a matching -/

section Unifier

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {c : Symbol}

variable (P R Γ) in
/-- **A place of the variable `x` on `R`** in `Γ`: an occurrence of a literal on `R` whose
argument, renamed by its instance, has the variable `x` at the address. The term at the place,
`TermAt`, is `x`. -/
abbrev VarPlaceOn (x : Nat) (s : Occurrence × Address) : Prop :=
  TermAt P R Γ ⟨s.1, s.2⟩ (.var x)

variable (P R Γ c) in
open scoped Classical in
/-- **The pruned substitution**: the variable `x` takes its value under `θ`, pruned at the sites
outside `L` from a place of `x` on `R`, chosen once; it takes `c` when it has no such place. -/
noncomputable def prunedSubst (L : Occurrence → Address → Prop) (θ : Nat → Term Symbol) :
    Nat → Term Symbol := fun x =>
  if h : ∃ s, VarPlaceOn P R Γ x s then pruneOutside c (L h.choose.1) h.choose.2 (θ x)
  else .symbol c

/-- **One value for each variable**: when `L` passes between two places of one variable on `R`
(the paper's sharing moves), the pruned substitution gives `x` its value pruned from any place of
`x` on `R`. -/
theorem prunedSubst_eq_pruneOutside {L : Occurrence → Address → Prop} {θ : Nat → Term Symbol}
    (hshare : ∀ x s s' ζ, VarPlaceOn P R Γ x s → VarPlaceOn P R Γ x s' →
      L s.1 (ζ ++ s.2) → L s'.1 (ζ ++ s'.2))
    {x : Nat} {s : Occurrence × Address} (hs : VarPlaceOn P R Γ x s) :
    prunedSubst P R Γ c L θ x = pruneOutside c (L s.1) s.2 (θ x) := by
  have h : ∃ s, VarPlaceOn P R Γ x s := ⟨s, hs⟩
  rw [prunedSubst, dite_eq_left h]
  exact pruneOutside_congr _ fun ζ =>
    ⟨hshare x _ _ ζ h.choose_spec hs, hshare x _ _ ζ hs h.choose_spec⟩

/-- **Pruning commutes with the substitution on an argument on `R`**: at an address `ω` of the
argument of an occurrence `o` on `R`, the subterm under the pruned substitution is the subterm
under `θ`, pruned from `ω`. The nodes of the argument itself are at labelled sites, which `L`
contains; at a place of a variable, `prunedSubst_eq_pruneOutside` applies. -/
theorem pruneOutside_eq {L : Occurrence → Address → Prop} {θ : Nat → Term Symbol}
    (hshare : ∀ x s s' ζ, VarPlaceOn P R Γ x s → VarPlaceOn P R Γ x s' →
      L s.1 (ζ ++ s.2) → L s'.1 (ζ ++ s'.2))
    (hlab : ∀ o a ω u, Γ.literal P o = some a → R a.symbol →
      subtermAt (a.arg.rename (slot o.inst)) ω = some u → (∀ x, u ≠ .var x) → L o ω)
    {o : Occurrence} {a : Literal Symbol} (ho : Γ.literal P o = some a) (hR : R a.symbol) :
    ∀ {ω : Address} {u : Term Symbol}, subtermAt (a.arg.rename (slot o.inst)) ω = some u →
      u.subst (prunedSubst P R Γ c L θ) = pruneOutside c (L o) ω (u.subst θ)
  | ω, .var x, h => prunedSubst_eq_pruneOutside hshare (s := (o, ω)) ⟨a, ho, hR, h⟩
  | ω, .symbol _, h => by
    have hL := hlab o a ω _ ho hR h fun x hx => nomatch hx
    simp only [Term.subst_symbol, pruneOutside, hL, ↓reduceIte]
  | ω, .pair l r, h => by
    have hL := hlab o a ω _ ho hR h fun x hx => nomatch hx
    have hl : subtermAt (a.arg.rename (slot o.inst)) (false :: ω) = some l := by
      simp [subtermAt, h, child?]
    have hr : subtermAt (a.arg.rename (slot o.inst)) (true :: ω) = some r := by
      simp [subtermAt, h, child?]
    simp only [Term.subst_pair, pruneOutside, hL, ↓reduceIte, pruneOutside_eq hshare hlab ho hR hl,
      pruneOutside_eq hshare hlab ho hR hr]

/-- **Pruned unifiers** (the step from depths to heights in the proof of rows 2 and 4 of Theorem
7.12, RES-082, which the paper takes from Lemma A.29): let `Γ` be a matching of `P` on `R` with
a unifier `θ`, and `L` a set of sites of `Γ` that contains every labelled site of an argument on
`R`, passes along the links and between two places of one variable on `R`, and holds only at
sites of depth less than `d`. Then pruning `θ` at the sites outside `L` gives a ground unifier of
`Γ` under which every argument on `R` of every instance, linked or not, has height at most `d`.
The symbol `c` plays the paper's `nil`. -/
theorem exists_ground_unifier_of_closed (c : Symbol) (hΓ : IsMatching P R Γ)
    {θ : Nat → Term Symbol} (hθ : Solves (Γ.equations P) θ) {L : Occurrence → Address → Prop}
    (hlink : ∀ o o' ω, Γ.Linked o o' → L o ω → L o' ω)
    (hshare : ∀ x s s' ζ, VarPlaceOn P R Γ x s → VarPlaceOn P R Γ x s' →
      L s.1 (ζ ++ s.2) → L s'.1 (ζ ++ s'.2))
    (hlab : ∀ o a ω u, Γ.literal P o = some a → R a.symbol →
      subtermAt (a.arg.rename (slot o.inst)) ω = some u → (∀ x, u ≠ .var x) → L o ω)
    {d : Nat} (hdepth : ∀ o ω, L o ω → ω.length < d) :
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst σ) ≤ d := by
  refine ⟨prunedSubst P R Γ c L θ, ?_, fun x y => ?_, fun o a ho hR => ?_⟩
  · refine Interaction.solves_equations_iff.mpr fun l hl s t hs ht => ?_
    obtain ⟨a, b, ha, hb, hR, hc⟩ := hΓ.partners l hl
    obtain ⟨a', ha', rfl⟩ := Interaction.argument_eq_some.mp hs
    obtain ⟨b', hb', rfl⟩ := Interaction.argument_eq_some.mp ht
    rw [ha] at ha'
    rw [hb] at hb'
    cases ha'
    cases hb'
    have hRb : R b.symbol := hc.2.1 ▸ hR
    rw [pruneOutside_eq hshare hlab ha hR (ω := []) rfl,
      pruneOutside_eq hshare hlab hb hRb (ω := []) rfl,
      Interaction.solves_equations_iff.mp hθ l hl _ _ hs ht]
    exact pruneOutside_congr _ fun ζ => ⟨hlink _ _ _ (Or.inl hl), hlink _ _ _ (Or.inr hl)⟩
  · unfold prunedSubst
    split
    · exact absent_pruneOutside _ y _ _
    · trivial
  · rw [pruneOutside_eq hshare hlab ho hR (ω := []) rfl]
    simpa using height_pruneOutside (hdepth o) [] _ (Nat.zero_le d)

end Unifier

end Matchings
end Contraction
