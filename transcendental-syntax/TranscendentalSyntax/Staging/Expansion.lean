import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Interactions.Connectivity
import TranscendentalSyntax.Interactions.Slots
import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntax.Terms.Unification.StagedUnification

/-!
# Expansion preserves admissibility, solvability and resolvents

Let `ε` be an interaction over the staged programme `staged Ψ' Ψ rep`, admissible
on the symbols `C`, where each piece `rep k` is admissible on `A ⊆ C` and solvable.
Its expansion `expand Ψ rep ε` (`Staging/Staging.lean`) replaces each instance
of a piece by a copy of its interaction. This module proves the paper's Lemma 4.5
(`lem:expansion`), items 1 and 2, part of item F36 of its appendix on Lean
declarations, for any pieces `rep : K → Interaction ι`:

* `admissible_expand`: the expansion is admissible on `C`. Each link of `ε` at a
  piece joins, after expansion, the literal of the copy whose instance the piece's
  resolvent shows; complementarity descends from instances
  (`Literal.Complementary.of_subst`, the paper's Fact 2.3, `fact:F1`, item F31).
* `solvable_expand_iff`: the expansion is solvable exactly when `ε` is. A solution
  of `ε` gives one of the expansion that does on each copy what the piece's
  unifier does (`expandSubst`); a solution of the expansion factors on each copy
  through the piece's principal unifier, the paper's Fact 2.16, item 1 (`fact:F2`,
  item F33), and so gives a solution of `ε`.
* `variant_resolvent_expand`: when `ε` is solvable, the resolvent of its expansion
  is a variant of its resolvent. The unlinked occurrences of the expansion are the
  images of those of `ε` (`perm_unlinked_expand`), each showing the same item under
  corresponding substitutions (`itemWith_image`).
* `expand_spec` gathers the three: for a solvable `ε`, the expansion is admissible
  on `C` and solvable, and its resolvent is a variant of the resolvent of `ε`.
* `expandIso`, `Isomorphic.expand`: isomorphic interactions have isomorphic
  expansions (item 2); an isomorphism extends by the identity on each copy.

Item 3 of Lemma 4.5, on structural maximality, depends on the completion and is
proved with contraction (`Staging/Completeness`), not here.

The paper states Lemma 4.5 for its star bracketing, where the pieces are the classes
of the first stage's execution on all colours and the staged and direct executions
use the same colours. Here the first stage's pieces are arbitrary interactions
admissible on `A`, and the staged interaction is admissible on any `C ⊇ A`. Links
on symbols outside `A` may then join two instances of pieces, or two positions of
one; nothing here excludes them.
-/

namespace TranscendentalSyntax

universe u u' w v

namespace Staging

open FiniteUnification Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-! ### Items under substitution -/

theorem Item.rename_subst (f : Nat → Nat) (ρ : Nat → Term Symbol) (x : Item Symbol) :
    (x.rename f).subst ρ = x.subst fun y => ρ (f y) := by
  rw [Item.rename, Item.subst_comp]
  rfl

theorem Item.subst_congr {σ τ : Nat → Term Symbol} (h : ∀ y, σ y = τ y) (x : Item Symbol) :
    x.subst σ = x.subst τ := by
  rw [funext h]

/-- Renaming by an instance, applying a unifier, renaming by another instance and
applying a substitution is one substitution. -/
theorem Item.rename_subst_rename_subst (f g : Nat → Nat) (μ ν : Nat → Term Symbol)
    (x : Item Symbol) :
    (((x.rename f).subst μ).rename g).subst ν =
      x.subst fun y => ((μ (f y)).rename g).subst ν := by
  rw [Item.rename_subst, Item.rename_subst, Item.subst_comp]
  apply Item.subst_congr
  intro y
  rw [Term.subst_rename]

/-- A substitution of an item is a literal exactly when the item is. -/
theorem Item.subst_eq_literal {x : Item Symbol} {σ : Nat → Term Symbol} {a : Literal Symbol}
    (h : x.subst σ = .literal a) : ∃ a', x = .literal a' ∧ a = a'.subst σ := by
  cases x with
  | term t => cases h
  | literal b =>
      cases h
      exact ⟨b, rfl, rfl⟩

variable [DecidableEq Symbol]

/-! ### Pieces and their unifiers -/

/-- The substitution the resolvent of a piece uses: its principal unifier when it is
solvable. -/
def pieceUnifier (Ψ : ι → Clause Symbol) (rep : K → Interaction ι) (k : K) :
    Nat → Term Symbol :=
  ((rep k).unifier Ψ).getD .var

theorem resolvent_eq_pieceUnifier (Ψ : ι → Clause Symbol) (rep : K → Interaction ι) (k : K) :
    (rep k).resolvent Ψ = (rep k).resolventWith Ψ (pieceUnifier Ψ rep k) := rfl

theorem principal_pieceUnifier {Ψ : ι → Clause Symbol} {rep : K → Interaction ι} {k : K}
    (h : (rep k).Solvable Ψ) : Principal ((rep k).equations Ψ) (pieceUnifier Ψ rep k) := by
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.1 h
  unfold pieceUnifier
  rw [hμ]
  exact unifier_principal hμ

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}

/-! ### Where occurrences go -/

/-- An occurrence of a staged interaction at an instance of a piece names the item of
the piece's resolvent that an unlinked occurrence of the piece gives. -/
theorem exists_unlinked_of_item {ε : Interaction (ι' ⊕ K)} {n p : Nat} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) {x : Item Symbol}
    (hx : ε.item (staged Ψ' Ψ rep) ⟨n, p⟩ = some x) :
    ∃ u, ((rep k).unlinked Ψ)[p]? = some u ∧
      (rep k).itemWith Ψ (pieceUnifier Ψ rep k) u = some x := by
  rw [item_staged_inr hs, resolvent_eq_pieceUnifier, getElem?_resolventWith] at hx
  obtain ⟨u, hu, hx⟩ := Option.bind_eq_some_iff.1 hx
  exact ⟨u, hu, hx⟩

/-- An occurrence of a staged interaction goes to an occurrence in its own block. -/
theorem image_mem_block {ε : Interaction (ι' ⊕ K)} {o : Occurrence} {x : Item Symbol}
    (hx : ε.item (staged Ψ' Ψ rep) o = some x) :
    ∃ s, ε.instances[o.inst]? = some s ∧ ∃ m, m < width rep s ∧
      (image Ψ rep ε o).inst = offset rep ε o.inst + m := by
  obtain ⟨s, hs, -⟩ := item_eq_some.1 hx
  refine ⟨s, hs, ?_⟩
  obtain ⟨n, p⟩ := o
  cases s with
  | inl j => exact ⟨0, by simp, by simp [image_inl hs]⟩
  | inr k =>
      obtain ⟨u, hu, -⟩ := exists_unlinked_of_item hs hx
      have hmem : u ∈ (rep k).unlinked Ψ := List.mem_of_getElem? hu
      exact ⟨u.inst, by simpa using inst_lt_of_mem_unlinked hmem, by simp [image_inr hs hu]⟩

/-- Expansion is injective on the occurrences of a staged interaction. -/
theorem image_injective {ε : Interaction (ι' ⊕ K)} {o₁ o₂ : Occurrence} {x₁ x₂ : Item Symbol}
    (h₁ : ε.item (staged Ψ' Ψ rep) o₁ = some x₁) (h₂ : ε.item (staged Ψ' Ψ rep) o₂ = some x₂)
    (h : image Ψ rep ε o₁ = image Ψ rep ε o₂) : o₁ = o₂ := by
  obtain ⟨s₁, hs₁, m₁, hm₁, he₁⟩ := image_mem_block h₁
  obtain ⟨s₂, hs₂, m₂, hm₂, he₂⟩ := image_mem_block h₂
  have hinst : offset rep ε o₁.inst + m₁ = offset rep ε o₂.inst + m₂ := by
    rw [← he₁, ← he₂, h]
  obtain ⟨hn, -⟩ := offset_add_inj rep hs₁ hm₁ hs₂ hm₂ hinst
  obtain ⟨n, p₁⟩ := o₁
  obtain ⟨n₂, p₂⟩ := o₂
  simp only at hn
  subst hn
  rw [hs₁] at hs₂
  cases hs₂
  cases s₁ with
  | inl j =>
      rw [image_inl hs₁, image_inl hs₁] at h
      cases h
      rfl
  | inr k =>
      obtain ⟨u₁, hu₁, -⟩ := exists_unlinked_of_item hs₁ h₁
      obtain ⟨u₂, hu₂, -⟩ := exists_unlinked_of_item hs₁ h₂
      rw [image_inr hs₁ hu₁, image_inr hs₁ hu₂] at h
      have hu : u₁ = u₂ := by
        obtain ⟨i₁, q₁⟩ := u₁
        obtain ⟨i₂, q₂⟩ := u₂
        simp only [Occurrence.relabel, Occurrence.mk.injEq, Nat.add_left_cancel_iff] at h
        rw [h.1, h.2]
      subst hu
      have hp₁ : p₁ < ((rep k).unlinked Ψ).length := (List.getElem?_eq_some_iff.1 hu₁).1
      rw [← hu₂] at hu₁
      rw [(unlinked_nodup (P := Ψ) (δ := rep k)).getElem?_inj hp₁ |>.1 hu₁]

/-- The item that the expansion has where an occurrence goes is, up to a substitution,
the item of the staged interaction. -/
theorem item_image {ε : Interaction (ι' ⊕ K)} {o : Occurrence} {x : Item Symbol}
    (hx : ε.item (staged Ψ' Ψ rep) o = some x) :
    ∃ y σ, (expand Ψ rep ε).item (direct Ψ' Ψ) (image Ψ rep ε o) = some y ∧ x = y.subst σ := by
  obtain ⟨s, hs, -⟩ := item_eq_some.1 hx
  obtain ⟨n, p⟩ := o
  cases s with
  | inl j =>
      rw [item_staged_inl hs] at hx
      rw [image_inl hs, item_expand_inl hs]
      exact ⟨x, .var, hx, by simp⟩
  | inr k =>
      obtain ⟨u, hu, hux⟩ := exists_unlinked_of_item hs hx
      have hlt := inst_lt_of_mem_unlinked (List.mem_of_getElem? hu)
      rw [image_inr hs hu, item_expand_inr hs hlt]
      unfold itemWith at hux
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hux
      exact ⟨y, fun z => pieceUnifier Ψ rep k (slot u.inst z), hy, Item.rename_subst _ _ _⟩

/-- The literal that the expansion has where an occurrence goes is, up to a
substitution, the literal of the staged interaction. -/
theorem literal_image {ε : Interaction (ι' ⊕ K)} {o : Occurrence} {a : Literal Symbol}
    (ha : ε.literal (staged Ψ' Ψ rep) o = some a) :
    ∃ a' σ, (expand Ψ rep ε).literal (direct Ψ' Ψ) (image Ψ rep ε o) = some a' ∧
      a = a'.subst σ := by
  obtain ⟨y, σ, hy, hxy⟩ := item_image (literal_eq_some.1 ha)
  obtain ⟨a', rfl, rfl⟩ := Item.subst_eq_literal hxy.symm
  exact ⟨a', σ, literal_eq_some.2 hy, rfl⟩

/-! ### Compatible substitutions -/

/-- A substitution `ρ` of the expansion is compatible with a substitution `ν` of the
staged interaction when, on each block, it does what `ν` does on the block's
instance: on the block of an instance of the rest it is `ν` renamed, and on the copy
of a piece it is the piece's unifier followed by `ν`. -/
structure Compatible (Ψ : ι → Clause Symbol) (rep : K → Interaction ι)
    (ε : Interaction (ι' ⊕ K)) (ν ρ : Nat → Term Symbol) : Prop where
  inl : ∀ n j, ε.instances[n]? = some (.inl j) → ∀ y,
    ρ (slot (offset rep ε n) y) = ν (slot n y)
  inr : ∀ n k, ε.instances[n]? = some (.inr k) → ∀ m < (rep k).instances.length, ∀ y,
    ρ (slot (offset rep ε n + m) y) = ((pieceUnifier Ψ rep k (slot m y)).rename (slot n)).subst ν

/-- Under compatible substitutions, each occurrence of the staged interaction and the
occurrence it goes to show the same item. -/
theorem itemWith_image {ε : Interaction (ι' ⊕ K)} {ν ρ : Nat → Term Symbol}
    (hc : Compatible Ψ rep ε ν ρ) {o : Occurrence} {x : Item Symbol}
    (hx : ε.item (staged Ψ' Ψ rep) o = some x) :
    (expand Ψ rep ε).itemWith (direct Ψ' Ψ) ρ (image Ψ rep ε o) =
      ε.itemWith (staged Ψ' Ψ rep) ν o := by
  obtain ⟨s, hs, -⟩ := item_eq_some.1 hx
  obtain ⟨n, p⟩ := o
  cases s with
  | inl j =>
      unfold itemWith
      rw [image_inl hs, item_expand_inl hs, item_staged_inl hs]
      congr 1
      funext y
      rw [Item.rename_subst, Item.rename_subst]
      exact Item.subst_congr (hc.inl n j hs) y
  | inr k =>
      obtain ⟨u, hu, hux⟩ := exists_unlinked_of_item hs hx
      have hlt := inst_lt_of_mem_unlinked (List.mem_of_getElem? hu)
      unfold itemWith at hux ⊢
      rw [image_inr hs hu, item_expand_inr hs hlt, item_staged_inr hs,
        resolvent_eq_pieceUnifier, getElem?_resolventWith, hu, Option.bind_some]
      unfold itemWith
      rw [Option.map_map]
      congr 1
      funext y
      simp only [Function.comp, Occurrence.relabel_inst]
      rw [Item.rename_subst, Item.rename_subst_rename_subst]
      exact Item.subst_congr (hc.inr n k hs u.inst hlt) y

/-- The equation of a link of a copy, solved: the copy shows the items its piece shows
under the piece's unifier, followed by a substitution. -/
theorem itemWith_copy {ε : Interaction (ι' ⊕ K)} {ν ρ : Nat → Term Symbol}
    (hc : Compatible Ψ rep ε ν ρ) {n : Nat} {k : K} (hs : ε.instances[n]? = some (.inr k))
    {u : Occurrence} (hu : u.inst < (rep k).instances.length) :
    (expand Ψ rep ε).itemWith (direct Ψ' Ψ) ρ (u.relabel (offset rep ε n + ·)) =
      (rep k).itemWith Ψ (compose (pieceUnifier Ψ rep k) fun y => ν (slot n y)) u := by
  unfold itemWith
  rw [item_expand_inr hs hu]
  congr 1
  funext y
  simp only [Occurrence.relabel_inst]
  rw [Item.rename_subst, Item.rename_subst]
  apply Item.subst_congr
  intro z
  rw [hc.inr n k hs u.inst hu z, Term.subst_rename]
  rfl

/-- A substitution compatible with a solution of the staged interaction solves the
expansion, when each piece's unifier solves the piece. -/
theorem solves_expand {ε : Interaction (ι' ⊕ K)} {ν ρ : Nat → Term Symbol}
    (hc : Compatible Ψ rep ε ν ρ)
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hrep : ∀ k, Solves ((rep k).equations Ψ) (pieceUnifier Ψ rep k))
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length)
    (hν : Solves (ε.equations (staged Ψ' Ψ rep)) ν) :
    Solves ((expand Ψ rep ε).equations (direct Ψ' Ψ)) ρ := by
  refine solves_equations_iff.2 fun l hl => ?_
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨n, k, hk, l', hl', rfl⟩ := mem_copyLinks.1 hl
    have h1 := hrepv k l'.1 (mem_endpoints.2 ⟨l', hl', Or.inl rfl⟩)
    have h2 := hrepv k l'.2 (mem_endpoints.2 ⟨l', hl', Or.inr rfl⟩)
    have hsol := Solves.compose (hrep k) fun y => ν (slot n y)
    exact link_solved_of_link (solves_equations_iff.1 hsol l' hl')
      (itemWith_copy hc hk h1) (itemWith_copy hc hk h2)
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    obtain ⟨x₁, hx₁⟩ := hε l'.1 (mem_endpoints.2 ⟨l', hl', Or.inl rfl⟩)
    obtain ⟨x₂, hx₂⟩ := hε l'.2 (mem_endpoints.2 ⟨l', hl', Or.inr rfl⟩)
    exact link_solved_of_link (solves_equations_iff.1 hν l' hl')
      (itemWith_image hc hx₁) (itemWith_image hc hx₂)

/-- A substitution compatible with a solution of the expansion solves the staged
interaction. -/
theorem solves_of_expand {ε : Interaction (ι' ⊕ K)} {ν ρ : Nat → Term Symbol}
    (hc : Compatible Ψ rep ε ν ρ)
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hρ : Solves ((expand Ψ rep ε).equations (direct Ψ' Ψ)) ρ) :
    Solves (ε.equations (staged Ψ' Ψ rep)) ν := by
  refine solves_equations_iff.2 fun l hl => ?_
  obtain ⟨x₁, hx₁⟩ := hε l.1 (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
  obtain ⟨x₂, hx₂⟩ := hε l.2 (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
  have hl' : (image Ψ rep ε l.1, image Ψ rep ε l.2) ∈ (expand Ψ rep ε).links :=
    List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  exact link_solved_of_link (solves_equations_iff.1 hρ _ hl')
    (itemWith_image hc hx₁).symm (itemWith_image hc hx₂).symm

/-- The substitution of the expansion that does on each block what `ν` does on the
block's instance: on the copy of a piece, the piece's unifier followed by `ν`. -/
def expandSubst (Ψ : ι → Clause Symbol) (rep : K → Interaction ι)
    (ε : Interaction (ι' ⊕ K)) (ν : Nat → Term Symbol) (z : Nat) : Term Symbol :=
  match unslot z with
  | some (N, x) =>
      match ε.instances[(locate (widths rep ε) N).1]? with
      | some (.inl _) => ν (slot (locate (widths rep ε) N).1 x)
      | some (.inr k) =>
          ((pieceUnifier Ψ rep k (slot (locate (widths rep ε) N).2 x)).rename
            (slot (locate (widths rep ε) N).1)).subst ν
      | none => .var z
  | none => .var z

theorem compatible_expandSubst (ε : Interaction (ι' ⊕ K)) (ν : Nat → Term Symbol) :
    Compatible Ψ rep ε ν (expandSubst Ψ rep ε ν) where
  inl n j hs y := by
    have hloc := locate_offset rep hs (m := 0) (by simp)
    rw [Nat.add_zero] at hloc
    simp only [expandSubst, unslot_slot, hloc, hs]
  inr n k hs m hm y := by
    have hloc := locate_offset rep hs (m := m) (by simpa using hm)
    simp only [expandSubst, unslot_slot, hloc, hs]

omit [DecidableEq Symbol] in
/-- On the copy of a piece, the items of the expansion under `σ` are those of the piece
under `σ` shifted to the copy's variables. -/
theorem itemWith_copy_shift {ε : Interaction (ι' ⊕ K)} {σ : Nat → Term Symbol}
    {n : Nat} {k : K} (hs : ε.instances[n]? = some (.inr k)) {u : Occurrence}
    (hu : u.inst < (rep k).instances.length) :
    (rep k).itemWith Ψ (fun w => σ (2 ^ offset rep ε n * w)) u =
      (expand Ψ rep ε).itemWith (direct Ψ' Ψ) σ (u.relabel (offset rep ε n + ·)) := by
  unfold itemWith
  rw [item_expand_inr hs hu]
  congr 1
  funext y
  simp only [Occurrence.relabel_inst]
  rw [Item.rename_subst, Item.rename_subst]
  apply Item.subst_congr
  intro z
  rw [slot_add]

omit [DecidableEq Symbol] in
/-- A solution of the expansion solves, on each copy, the piece's equations shifted to
the copy's variables. -/
theorem solves_piece_of_expand {ε : Interaction (ι' ⊕ K)} {σ : Nat → Term Symbol}
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length)
    (hσ : Solves ((expand Ψ rep ε).equations (direct Ψ' Ψ)) σ) {n : Nat} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) :
    Solves ((rep k).equations Ψ) fun w => σ (2 ^ offset rep ε n * w) := by
  refine solves_equations_iff.2 fun l hl => ?_
  have h1 := hrepv k l.1 (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
  have h2 := hrepv k l.2 (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
  have hl' : shiftLink (offset rep ε n) l ∈ (expand Ψ rep ε).links :=
    List.mem_append_left _ (mem_copyLinks.2 ⟨n, k, hs, l, hl, rfl⟩)
  exact link_solved_of_link (solves_equations_iff.1 hσ _ hl')
    (itemWith_copy_shift (Ψ' := Ψ') hs h1) (itemWith_copy_shift (Ψ' := Ψ') hs h2)

/-- A solution of the expansion is compatible with some substitution of the staged
interaction: on each copy it factors through the piece's principal unifier (the
paper's Fact 2.16, item 1). -/
theorem exists_compatible {ε : Interaction (ι' ⊕ K)}
    (hrep : ∀ k, Principal ((rep k).equations Ψ) (pieceUnifier Ψ rep k))
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length)
    {σ : Nat → Term Symbol} (hσ : Solves ((expand Ψ rep ε).equations (direct Ψ' Ψ)) σ) :
    ∃ ν, Compatible Ψ rep ε ν σ := by
  have hθ : ∀ n : Nat, ∃ θ : Nat → Term Symbol, ∀ k, ε.instances[n]? = some (.inr k) →
      ∀ w, σ (2 ^ offset rep ε n * w) = (pieceUnifier Ψ rep k w).subst θ := by
    intro n
    cases hs : ε.instances[n]? with
    | none => exact ⟨.var, fun k hk => by cases hk⟩
    | some s =>
        cases s with
        | inl j => exact ⟨.var, fun k hk => by cases hk⟩
        | inr k =>
            obtain ⟨θ, hθ⟩ := (hrep k).2 _ (solves_piece_of_expand hrepv hσ hs)
            refine ⟨θ, fun k' hk' w => ?_⟩
            cases hk'
            exact hθ w
  obtain ⟨Θ, hΘ⟩ := Classical.axiomOfChoice hθ
  let ν : Nat → Term Symbol := fun z =>
    match unslot z with
    | some (n, y) =>
        match ε.instances[n]? with
        | some (.inl _) => σ (slot (offset rep ε n) y)
        | some (.inr _) => Θ n y
        | none => .var z
    | none => .var z
  refine ⟨ν, ⟨fun n j hs y => ?_, fun n k hs m hm y => ?_⟩⟩
  · simp only [ν, unslot_slot, hs]
  · have hν : (fun w => ν (slot n w)) = Θ n := by
      funext w
      simp only [ν, unslot_slot, hs]
    rw [Term.subst_rename, hν, slot_add]
    exact hΘ n k hs (slot m y)

/-! ### Solvability and resolvents -/

/-- Expansion preserves and reflects solvability. -/
theorem solvable_expand_iff {ε : Interaction (ι' ⊕ K)}
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hrep : ∀ k, (rep k).Solvable Ψ)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length) :
    (expand Ψ rep ε).Solvable (direct Ψ' Ψ) ↔ ε.Solvable (staged Ψ' Ψ rep) := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨ν, hc⟩ := exists_compatible (fun k => principal_pieceUnifier (hrep k)) hrepv hσ
    exact ⟨ν, solves_of_expand hc hε hσ⟩
  · rintro ⟨ν, hν⟩
    exact ⟨_, solves_expand (compatible_expandSubst ε ν) hε
      (fun k => (principal_pieceUnifier (hrep k)).1) hrepv hν⟩

/-- The unlinked occurrences of an expansion are, up to order, the images of the
unlinked occurrences of the staged interaction. -/
theorem mem_unlinked_expand {ε : Interaction (ι' ⊕ K)}
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length)
    {o' : Occurrence} :
    o' ∈ (expand Ψ rep ε).unlinked (direct Ψ' Ψ) ↔
      ∃ o ∈ ε.unlinked (staged Ψ' Ψ rep), o' = image Ψ rep ε o := by
  constructor
  · intro ho'
    obtain ⟨⟨y, hy⟩, hne⟩ := mem_unlinked_iff.1 ho'
    obtain ⟨n, s, hs, m, hm, hN⟩ := exists_block (inst_lt_of_item_eq_some hy)
    obtain ⟨N, q⟩ := o'
    simp only at hN
    subst hN
    cases s with
    | inl j =>
        have hm0 : m = 0 := by simpa using hm
        subst hm0
        have hitem : ε.item (staged Ψ' Ψ rep) ⟨n, q⟩ = some y := by
          rw [item_staged_inl hs, ← item_expand_inl (Ψ := Ψ) (rep := rep) hs]
          exact hy
        have himg : image Ψ rep ε ⟨n, q⟩ = ⟨offset rep ε n + 0, q⟩ := image_inl hs q
        refine ⟨⟨n, q⟩, mem_unlinked_iff.2 ⟨⟨y, hitem⟩, fun hmem => hne ?_⟩, himg.symm⟩
        rw [← himg]
        exact mem_endpoints_expand.2 (Or.inr ⟨_, hmem, rfl⟩)
    | inr k =>
        have hmk : m < (rep k).instances.length := by simpa using hm
        have hy' : (rep k).item Ψ ⟨m, q⟩ = some y := by
          rw [← item_expand_inr (Ψ' := Ψ') (ε := ε) hs (u := ⟨m, q⟩) hmk]
          exact hy
        have hu : (⟨m, q⟩ : Occurrence) ∈ (rep k).unlinked Ψ := by
          refine mem_unlinked_iff.2 ⟨⟨y, hy'⟩, fun hmem => hne ?_⟩
          exact mem_endpoints_expand.2 (Or.inl ⟨n, k, hs, _, hmem, rfl⟩)
        obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hu
        have himg : image Ψ rep ε ⟨n, p⟩ = ⟨offset rep ε n + m, q⟩ := image_inr hs hp
        have hitem : ∃ x, ε.item (staged Ψ' Ψ rep) ⟨n, p⟩ = some x := by
          rw [item_staged_inr hs, resolvent_eq_pieceUnifier, getElem?_resolventWith, hp,
            Option.bind_some]
          simp [itemWith, hy']
        refine ⟨⟨n, p⟩, mem_unlinked_iff.2 ⟨hitem, fun hmem => hne ?_⟩, himg.symm⟩
        rw [← himg]
        exact mem_endpoints_expand.2 (Or.inr ⟨_, hmem, rfl⟩)
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨⟨x, hx⟩, hne⟩ := mem_unlinked_iff.1 ho
    obtain ⟨y, σ, hy, -⟩ := item_image hx
    refine mem_unlinked_iff.2 ⟨⟨y, hy⟩, fun hmem => ?_⟩
    rcases mem_endpoints_expand.1 hmem with ⟨n', k', hk', u', hu', he⟩ | ⟨o'', ho'', he⟩
    · obtain ⟨s, hs, m, hm, hinst⟩ := image_mem_block hx
      have hu'lt := hrepv k' u' hu'
      have hblock : offset rep ε o.inst + m = offset rep ε n' + u'.inst := by
        rw [← hinst, he]
        rfl
      obtain ⟨hn, -⟩ := offset_add_inj rep hs hm hk' (by simpa using hu'lt) hblock
      obtain ⟨n, p⟩ := o
      simp only at hn
      subst hn
      rw [hs] at hk'
      cases hk'
      obtain ⟨u, hu, -⟩ := exists_unlinked_of_item hs hx
      rw [image_inr hs hu] at he
      have huu : u = u' := by
        obtain ⟨i₁, q₁⟩ := u
        obtain ⟨i₂, q₂⟩ := u'
        simp only [Occurrence.relabel, Occurrence.mk.injEq, Nat.add_left_cancel_iff] at he
        rw [he.1, he.2]
      subst huu
      exact (mem_unlinked_iff.1 (List.mem_of_getElem? hu)).2 hu'
    · obtain ⟨x'', hx''⟩ := hε o'' ho''
      exact hne (image_injective hx hx'' he ▸ ho'')

theorem perm_unlinked_expand {ε : Interaction (ι' ⊕ K)}
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length) :
    ((expand Ψ rep ε).unlinked (direct Ψ' Ψ)).Perm
      ((ε.unlinked (staged Ψ' Ψ rep)).map (image Ψ rep ε)) := by
  refine (List.perm_ext_iff_of_nodup unlinked_nodup ?_).2 fun o' => ?_
  · refine List.pairwise_map.2 (unlinked_nodup.imp_of_mem ?_)
    intro a b ha hb hab heq
    obtain ⟨xa, hxa⟩ := (mem_unlinked_iff.1 ha).1
    obtain ⟨xb, hxb⟩ := (mem_unlinked_iff.1 hb).1
    exact hab (image_injective hxa hxb heq)
  · rw [mem_unlinked_expand hε hrepv, List.mem_map]
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact ⟨o, ho, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨o, ho, rfl⟩

/-- Under compatible substitutions, the resolvent of the expansion is, up to the order
of its items, the resolvent of the staged interaction. -/
theorem perm_resolventWith_expand {ε : Interaction (ι' ⊕ K)} {ν ρ : Nat → Term Symbol}
    (hc : Compatible Ψ rep ε ν ρ)
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length) :
    ((expand Ψ rep ε).resolventWith (direct Ψ' Ψ) ρ).Perm
      (ε.resolventWith (staged Ψ' Ψ rep) ν) :=
  perm_resolventWith_of_unlinked (image Ψ rep ε) (perm_unlinked_expand hε hrepv)
    fun _ ho => itemWith_image hc (mem_unlinked_iff.1 ho).1.choose_spec

/-- The resolvent is the resolvent with any unifier the certified unifier returns. -/
theorem resolvent_of_unifier {ι₀ : Type u} {P : ι₀ → Clause Symbol} {δ : Interaction ι₀}
    {μ : Nat → Term Symbol} (h : δ.unifier P = some μ) :
    δ.resolvent P = δ.resolventWith P μ := by
  unfold resolvent
  rw [h]
  rfl

/-- **Lemma 4.5, item 1 (resolvents).** When the staged interaction is solvable, the
resolvent of its expansion is a variant of its resolvent. -/
theorem variant_resolvent_expand {ε : Interaction (ι' ⊕ K)}
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hrep : ∀ k, (rep k).Solvable Ψ)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length)
    (hsolv : ε.Solvable (staged Ψ' Ψ rep)) :
    Clause.Variant ((expand Ψ rep ε).resolvent (direct Ψ' Ψ))
      (ε.resolvent (staged Ψ' Ψ rep)) := by
  obtain ⟨ν₀, hν₀⟩ := solvable_iff_unifier.1 hsolv
  have hsolv' := (solvable_expand_iff hε hrep hrepv).2 hsolv
  obtain ⟨σ₀, hσ₀⟩ := solvable_iff_unifier.1 hsolv'
  have pν := unifier_principal hν₀
  have pσ := unifier_principal hσ₀
  rw [resolvent_of_unifier hν₀, resolvent_of_unifier hσ₀]
  constructor
  · have hρ := solves_expand (compatible_expandSubst ε ν₀) hε
      (fun k => (principal_pieceUnifier (hrep k)).1) hrepv pν.1
    obtain ⟨θ, hθ⟩ := pσ.2 _ hρ
    refine ⟨θ, ?_⟩
    rw [resolventWith_subst, ← funext hθ]
    exact perm_resolventWith_expand (compatible_expandSubst ε ν₀) hε hrepv
  · obtain ⟨ν, hc⟩ := exists_compatible (fun k => principal_pieceUnifier (hrep k)) hrepv pσ.1
    obtain ⟨θ, hθ⟩ := pν.2 _ (solves_of_expand hc hε pσ.1)
    refine ⟨θ, ?_⟩
    rw [resolventWith_subst, ← funext hθ]
    exact (perm_resolventWith_expand hc hε hrepv).symm

/-! ### Admissibility -/

omit [DecidableEq Symbol] in
theorem literal_expand_inr {ε : Interaction (ι' ⊕ K)} {n : Nat} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) {u : Occurrence}
    (hu : u.inst < (rep k).instances.length) :
    (expand Ψ rep ε).literal (direct Ψ' Ψ) (u.relabel (offset rep ε n + ·)) =
      (rep k).literal Ψ u := by
  unfold literal
  rw [item_expand_inr hs hu]

/-- The endpoints of the copies, shifted to their blocks. -/
def copyEndpoints (rep : K → Interaction ι) (ε : Interaction (ι' ⊕ K)) : List Occurrence :=
  (List.range ε.instances.length).flatMap fun (n : Nat) =>
    match ε.instances[n]? with
    | some (.inr k) => (rep k).endpoints.map (Occurrence.relabel (offset rep ε n + ·))
    | _ => []

omit [DecidableEq Symbol] in
theorem endpoints_expand (ε : Interaction (ι' ⊕ K)) :
    (expand Ψ rep ε).endpoints =
      copyEndpoints rep ε ++ ε.endpoints.map (image Ψ rep ε) := by
  unfold Interaction.endpoints
  rw [expand_links, List.flatMap_append]
  congr 1
  · unfold copyLinks copyEndpoints
    rw [List.flatMap_assoc]
    congr 1
    funext n
    rcases h : ε.instances[n]? with _ | s
    · rfl
    · cases s with
      | inl j => rfl
      | inr k => simp [shiftLink, List.flatMap_map, List.map_flatMap, Interaction.endpoints]
  · rw [List.flatMap_map, List.map_flatMap]
    rfl

theorem mem_copyEndpoints {ε : Interaction (ι' ⊕ K)} {o : Occurrence} :
    o ∈ copyEndpoints rep ε ↔ ∃ n k, ε.instances[n]? = some (.inr k) ∧
      ∃ u ∈ (rep k).endpoints, o = u.relabel (offset rep ε n + ·) := by
  unfold copyEndpoints
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨n, -, ho⟩
    split at ho
    · rename_i k hk
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ho
      exact ⟨n, k, hk, u, hu, rfl⟩
    · simp at ho
  · rintro ⟨n, k, hk, u, hu, rfl⟩
    refine ⟨n, (List.getElem?_eq_some_iff.1 hk).1, ?_⟩
    simp only [hk]
    exact List.mem_map.2 ⟨u, hu, rfl⟩

theorem nodup_endpoints_expand {ε : Interaction (ι' ⊕ K)}
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hεd : ε.endpoints.Nodup)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length)
    (hrepd : ∀ k, (rep k).endpoints.Nodup) :
    (expand Ψ rep ε).endpoints.Nodup := by
  rw [endpoints_expand, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · unfold copyEndpoints
    rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨fun n _ => ?_, ?_⟩
    · split
      · rename_i k _
        refine List.Pairwise.map _ (fun a b hab h => hab ?_) (hrepd k)
        obtain ⟨i₁, q₁⟩ := a
        obtain ⟨i₂, q₂⟩ := b
        simp only [Occurrence.relabel, Occurrence.mk.injEq, Nat.add_left_cancel_iff] at h
        rw [h.1, h.2]
      · exact List.Pairwise.nil
    · refine List.pairwise_lt_range.imp ?_
      intro a b hab x hx y hy hxy
      split at hx
      · rename_i k hk
        split at hy
        · rename_i k' hk'
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
          obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hy
          have hlt := offset_add_lt rep hk (m := u.inst) (by simpa using hrepv k u hu) hab
          have hinst := congrArg Occurrence.inst hxy
          simp only [Occurrence.relabel_inst] at hinst
          omega
        · simp at hy
      · simp at hx
  · refine List.pairwise_map.2 (hεd.imp_of_mem ?_)
    intro a b ha hb hab heq
    obtain ⟨xa, hxa⟩ := hε a ha
    obtain ⟨xb, hxb⟩ := hε b hb
    exact hab (image_injective hxa hxb heq)
  · intro a ha b hb hab
    subst hab
    obtain ⟨n', k', hk', u', hu', he⟩ := mem_copyEndpoints.1 ha
    obtain ⟨o, ho, he'⟩ := List.mem_map.1 hb
    obtain ⟨x, hx⟩ := hε o ho
    obtain ⟨s, hs, m, hm, hinst⟩ := image_mem_block hx
    have hu'lt := hrepv k' u' hu'
    have hblock : offset rep ε o.inst + m = offset rep ε n' + u'.inst := by
      rw [← hinst, he', he]
      rfl
    obtain ⟨hn, -⟩ := offset_add_inj rep hs hm hk' (by simpa using hu'lt) hblock
    obtain ⟨n, p⟩ := o
    simp only at hn
    subst hn
    rw [hs] at hk'
    cases hk'
    obtain ⟨u, hu, -⟩ := exists_unlinked_of_item hs hx
    rw [image_inr hs hu, he] at he'
    have huu : u = u' := by
      obtain ⟨i₁, q₁⟩ := u
      obtain ⟨i₂, q₂⟩ := u'
      simp only [Occurrence.relabel, Occurrence.mk.injEq, Nat.add_left_cancel_iff] at he'
      rw [he'.1, he'.2]
    subst huu
    exact (mem_unlinked_iff.1 (List.mem_of_getElem? hu)).2 hu'

omit [DecidableEq Symbol] in
/-- The block of an instance is connected in the expansion. -/
theorem reaches_block {A : Symbol → Prop} (hrep : ∀ k, (rep k).Admissible Ψ A)
    {ε : Interaction (ι' ⊕ K)} {n m : Nat} {s : ι' ⊕ K}
    (hs : ε.instances[n]? = some s) (hm : m < width rep s) :
    (expand Ψ rep ε).Reaches (offset rep ε n) (offset rep ε n + m) := by
  cases s with
  | inl j =>
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      exact .refl _
  | inr k =>
      have hmk : m < (rep k).instances.length := by simpa using hm
      have h := ((hrep k).connected m hmk).lift (δ' := expand Ψ rep ε) (offset rep ε n + ·)
        (fun a b hab => by
          obtain ⟨l, hl, hl'⟩ := hab
          refine Reaches.single ⟨shiftLink (offset rep ε n) l,
            List.mem_append_left _ (mem_copyLinks.2 ⟨n, k, hs, l, hl, rfl⟩), ?_⟩
          simp only [shiftLink, Occurrence.relabel_inst]
          omega)
      simpa using h

theorem connected_expand {A C : Symbol → Prop} {ε : Interaction (ι' ⊕ K)}
    (hε : ε.Admissible (staged Ψ' Ψ rep) C) (hrep : ∀ k, (rep k).Admissible Ψ A) :
    ∀ N < (expand Ψ rep ε).instances.length, (expand Ψ rep ε).Reaches 0 N := by
  have hadj : ∀ a b, ε.Adjacent a b →
      (expand Ψ rep ε).Reaches (offset rep ε a) (offset rep ε b) := by
    intro a b ⟨l, hl, hab⟩
    obtain ⟨x₁, hx₁⟩ := hε.exists_item (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
    obtain ⟨x₂, hx₂⟩ := hε.exists_item (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
    obtain ⟨s₁, hs₁, m₁, hm₁, he₁⟩ := image_mem_block hx₁
    obtain ⟨s₂, hs₂, m₂, hm₂, he₂⟩ := image_mem_block hx₂
    have hlink : (expand Ψ rep ε).Adjacent (offset rep ε l.1.inst + m₁)
        (offset rep ε l.2.inst + m₂) :=
      ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩), Or.inl ⟨he₁, he₂⟩⟩
    have hpath : (expand Ψ rep ε).Reaches (offset rep ε l.1.inst) (offset rep ε l.2.inst) :=
      ((reaches_block hrep hs₁ hm₁).trans (Reaches.single hlink)).trans
        (reaches_block hrep hs₂ hm₂).symm
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpath
    · exact hpath.symm
  intro N hN
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block hN
  have h0 := (hε.connected n (List.getElem?_eq_some_iff.1 hs).1).lift (offset rep ε) hadj
  rw [offset_zero] at h0
  exact h0.trans (reaches_block hrep hs hm)

/-- **Lemma 4.5, item 1 (admissibility).** The expansion of an interaction admissible
on `C`, over pieces admissible on `A ⊆ C`, is admissible on `C`. -/
theorem admissible_expand {A C : Symbol → Prop} (hAC : ∀ s, A s → C s)
    {ε : Interaction (ι' ⊕ K)} (hε : ε.Admissible (staged Ψ' Ψ rep) C)
    (hrep : ∀ k, (rep k).Admissible Ψ A) :
    (expand Ψ rep ε).Admissible (direct Ψ' Ψ) C := by
  have hεv : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x :=
    fun o ho => hε.exists_item ho
  have hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length :=
    fun k u hu => inst_lt_of_item_eq_some ((hrep k).exists_item hu).choose_spec
  refine ⟨?_, ?_, nodup_endpoints_expand hεv hε.disjoint hrepv fun k => (hrep k).disjoint,
    connected_expand hε hrep⟩
  · obtain ⟨s, rest, hrest⟩ := List.exists_cons_of_ne_nil hε.nonempty
    rw [expand_instances, hrest, List.flatMap_cons]
    intro h
    have hb := (List.append_eq_nil_iff.1 h).1
    cases s with
    | inl j => simp [block] at hb
    | inr k => exact (hrep k).nonempty (by simpa [block] using hb)
  · intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨n, k, hk, l', hl', rfl⟩ := mem_copyLinks.1 hl
      obtain ⟨a, b, ha, hb, hA, hab⟩ := (hrep k).complementary l' hl'
      have h1 := hrepv k l'.1 (mem_endpoints.2 ⟨l', hl', Or.inl rfl⟩)
      have h2 := hrepv k l'.2 (mem_endpoints.2 ⟨l', hl', Or.inr rfl⟩)
      exact ⟨a, b, (literal_expand_inr hk h1).trans ha, (literal_expand_inr hk h2).trans hb,
        hAC _ hA, hab⟩
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      obtain ⟨a, b, ha, hb, hC, hab⟩ := hε.complementary l' hl'
      obtain ⟨a', σ, ha', rfl⟩ := literal_image ha
      obtain ⟨b', τ, hb', rfl⟩ := literal_image hb
      exact ⟨a', b', ha', hb', hC, Literal.Complementary.of_subst hab⟩

/-- **Lemma 4.5, item 1.** A solvable interaction over the staged programme, admissible
on `C`, over pieces admissible on `A ⊆ C` and solvable, expands to a solvable
interaction admissible on `C` whose resolvent is a variant of its own. -/
theorem expand_spec {A C : Symbol → Prop} (hAC : ∀ s, A s → C s)
    {ε : Interaction (ι' ⊕ K)} (hε : ε.Admissible (staged Ψ' Ψ rep) C)
    (hrep : ∀ k, (rep k).Admissible Ψ A) (hrepS : ∀ k, (rep k).Solvable Ψ)
    (hsolv : ε.Solvable (staged Ψ' Ψ rep)) :
    (expand Ψ rep ε).Admissible (direct Ψ' Ψ) C ∧ (expand Ψ rep ε).Solvable (direct Ψ' Ψ) ∧
      Clause.Variant ((expand Ψ rep ε).resolvent (direct Ψ' Ψ))
        (ε.resolvent (staged Ψ' Ψ rep)) := by
  have hεv : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x :=
    fun o ho => hε.exists_item ho
  have hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length :=
    fun k u hu => inst_lt_of_item_eq_some ((hrep k).exists_item hu).choose_spec
  exact ⟨admissible_expand hAC hε hrep, (solvable_expand_iff hεv hrepS hrepv).2 hsolv,
    variant_resolvent_expand hεv hrepS hrepv hsolv⟩

/-! ### Isomorphic interactions have isomorphic expansions -/

section Isomorphism

variable {ε ε' : Interaction (ι' ⊕ K)}

/-- The map of instance numbers of expansions that an isomorphism induces: place `m` of
the block of instance `n` goes to place `m` of the block of instance `e n`. -/
def expandMap (rep : K → Interaction ι) (e : Iso ε ε') (N : Nat) : Nat :=
  offset rep ε' (e.toFun (locate (widths rep ε) N).1) + (locate (widths rep ε) N).2

omit [DecidableEq Symbol] in
theorem getElem?_toFun (e : Iso ε ε') {n : Nat} {s : ι' ⊕ K}
    (hs : ε.instances[n]? = some s) : ε'.instances[e.toFun n]? = some s := by
  rw [e.label n (List.getElem?_eq_some_iff.1 hs).1]
  exact hs

omit [DecidableEq Symbol] in
theorem expandMap_offset (e : Iso ε ε') {n m : Nat} {s : ι' ⊕ K}
    (hs : ε.instances[n]? = some s) (hm : m < width rep s) :
    expandMap rep e (offset rep ε n + m) = offset rep ε' (e.toFun n) + m := by
  simp [expandMap, locate_offset rep hs hm]

omit [DecidableEq Symbol] in
theorem expandMap_lt (e : Iso ε ε') {N : Nat} (hN : N < (expand Ψ rep ε).instances.length) :
    expandMap rep e N < (expand Ψ rep ε').instances.length := by
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block hN
  rw [expandMap_offset e hs hm]
  exact offset_add_lt_length (getElem?_toFun e hs) hm

omit [DecidableEq Symbol] in
theorem expandMap_symm (e : Iso ε ε') {N : Nat} (hN : N < (expand Ψ rep ε).instances.length) :
    expandMap rep e.symm (expandMap rep e N) = N := by
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block hN
  rw [expandMap_offset e hs hm, expandMap_offset e.symm (getElem?_toFun e hs) hm]
  change offset rep ε (e.invFun (e.toFun n)) + m = _
  rw [e.left_inv n (List.getElem?_eq_some_iff.1 hs).1]

omit [DecidableEq Symbol] in
theorem getElem?_expandMap (e : Iso ε ε') {N : Nat}
    (hN : N < (expand Ψ rep ε).instances.length) :
    (expand Ψ rep ε').instances[expandMap rep e N]? = (expand Ψ rep ε).instances[N]? := by
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block hN
  rw [expandMap_offset e hs hm, getElem?_expand (getElem?_toFun e hs) hm, getElem?_expand hs hm]

/-- An isomorphism carries where an occurrence goes in one expansion to where its image
goes in the other. -/
theorem relabel_image (e : Iso ε ε') {o : Occurrence} {x : Item Symbol}
    (hx : ε.item (staged Ψ' Ψ rep) o = some x) :
    (image Ψ rep ε o).relabel (expandMap rep e) = image Ψ rep ε' (o.relabel e.toFun) := by
  obtain ⟨s, hs, -⟩ := item_eq_some.1 hx
  obtain ⟨n, p⟩ := o
  have hs' := getElem?_toFun e hs
  cases s with
  | inl j =>
      have h := expandMap_offset (rep := rep) e hs (m := 0) (by simp)
      simp only [Nat.add_zero] at h
      simp only [image_inl hs, Occurrence.relabel, h]
      exact (image_inl hs' p).symm
  | inr k =>
      obtain ⟨u, hu, -⟩ := exists_unlinked_of_item hs hx
      have hlt := inst_lt_of_mem_unlinked (List.mem_of_getElem? hu)
      have h := expandMap_offset (rep := rep) e hs (m := u.inst) (by simpa using hlt)
      rw [image_inr hs hu]
      simp only [Occurrence.relabel] at h ⊢
      rw [h]
      exact (image_inr hs' hu).symm

/-- An isomorphism carries the links of one expansion to links of the other. -/
theorem expandMap_links (e : Iso ε ε')
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length) :
    ∀ l ∈ (expand Ψ rep ε).links, (expand Ψ rep ε').Linked
      (l.1.relabel (expandMap rep e)) (l.2.relabel (expandMap rep e)) := by
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨n, k, hk, l', hl', rfl⟩ := mem_copyLinks.1 hl
    have h1 := hrepv k l'.1 (mem_endpoints.2 ⟨l', hl', Or.inl rfl⟩)
    have h2 := hrepv k l'.2 (mem_endpoints.2 ⟨l', hl', Or.inr rfl⟩)
    have e1 := expandMap_offset (rep := rep) e hk (m := l'.1.inst) (by simpa using h1)
    have e2 := expandMap_offset (rep := rep) e hk (m := l'.2.inst) (by simpa using h2)
    refine Or.inl (List.mem_append_left _ (mem_copyLinks.2
      ⟨e.toFun n, k, getElem?_toFun e hk, l', hl', ?_⟩))
    simp only [shiftLink, Occurrence.relabel, e1, e2]
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    obtain ⟨x₁, hx₁⟩ := hε l'.1 (mem_endpoints.2 ⟨l', hl', Or.inl rfl⟩)
    obtain ⟨x₂, hx₂⟩ := hε l'.2 (mem_endpoints.2 ⟨l', hl', Or.inr rfl⟩)
    simp only
    rw [relabel_image e hx₁, relabel_image e hx₂]
    rcases e.links_fwd l' hl' with h | h
    · exact Or.inl (List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩))
    · exact Or.inr (List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩))

/-- **Lemma 4.5, item 2.** An isomorphism of staged interactions extends, by the
identity on each copy, to an isomorphism of their expansions. -/
def expandIso (e : Iso ε ε')
    (hε : ∀ o ∈ ε.endpoints, ∃ x, ε.item (staged Ψ' Ψ rep) o = some x)
    (hε' : ∀ o ∈ ε'.endpoints, ∃ x, ε'.item (staged Ψ' Ψ rep) o = some x)
    (hrepv : ∀ k, ∀ u ∈ (rep k).endpoints, u.inst < (rep k).instances.length) :
    Iso (expand Ψ rep ε) (expand Ψ rep ε') where
  toFun := expandMap rep e
  invFun := expandMap rep e.symm
  toFun_lt _ hN := expandMap_lt e hN
  invFun_lt _ hN := expandMap_lt e.symm hN
  left_inv _ hN := expandMap_symm e hN
  right_inv _ hN := expandMap_symm e.symm hN
  label _ hN := getElem?_expandMap e hN
  links_fwd := expandMap_links e hε hrepv
  links_bwd := expandMap_links e.symm hε' hrepv

/-- **Lemma 4.5, item 2.** Isomorphic interactions over the staged programme, admissible
on `C`, over pieces admissible on `A`, have isomorphic expansions. -/
theorem Isomorphic.expand {A C : Symbol → Prop} (hε : ε.Admissible (staged Ψ' Ψ rep) C)
    (hε' : ε'.Admissible (staged Ψ' Ψ rep) C) (hrep : ∀ k, (rep k).Admissible Ψ A)
    (h : Isomorphic ε ε') : Isomorphic (expand Ψ rep ε) (expand Ψ rep ε') :=
  h.elim fun e => ⟨expandIso e (fun _ ho => hε.exists_item ho) (fun _ ho => hε'.exists_item ho)
    fun k _ hu => Admissible.inst_lt_of_mem_endpoints (hrep k) hu⟩

end Isomorphism

end Staging

end TranscendentalSyntax
