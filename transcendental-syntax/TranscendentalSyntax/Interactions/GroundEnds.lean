import TranscendentalSyntax.Interactions.Invariance

/-!
# Links with a ground end

An interaction is solvable when every link joins a literal with a ground argument to a literal
whose argument one substitution for its instance sends to that ground argument
(`Interaction.solvable_of_groundEnds`). The common unifier applies the substitution `σ n` of
instance `n` to its variables, renamed `slot n x`, which `unslot` reads back
(`Interaction.slotSubst`).

This is the step "it is solvable when each clause satisfies the equations of its place" of the
converse in step (f) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in
Paper III (Logic) Section 5.6: there the main clauses and the auxiliary clauses have ground
arguments, and each clause at a slot satisfies the equations of its place with one substitution.
No source states it separately.

Declarations used: `Interaction.Solvable` (from `Interactions.Solvability`),
`Interaction.mem_equations`, `Interaction.argument_eq_some` (from `Interactions.Invariance`),
`unslot`, `unslot_slot` (from `Interactions.Slots`), `slot` (from `Interactions.Interaction`),
`Term.subst_rename` (from `Interactions.Literals`).
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

/-- The substitution that applies the substitution `σ n` of instance `n` to its variables: it
sends `slot n x` to `σ n x`. -/
def slotSubst (σ : Nat → Nat → Term Symbol) (v : Nat) : Term Symbol :=
  match unslot v with
  | some p => σ p.1 p.2
  | none => .var v

theorem slotSubst_slot (σ : Nat → Nat → Term Symbol) (n x : Nat) :
    slotSubst σ (slot n x) = σ n x := by
  simp only [slotSubst, unslot_slot]

/-- A term of instance `n`, renamed by its instance, goes where `σ n` sends the term. -/
theorem subst_slotSubst_rename (σ : Nat → Nat → Term Symbol) (n : Nat) (t : Term Symbol) :
    (t.rename (slot n)).subst (slotSubst σ) = t.subst (σ n) := by
  rw [Term.subst_rename]
  simp only [slotSubst_slot]

/-- A ground term stays put under renaming and substitution. -/
theorem subst_rename_of_ground {t : Term Symbol} (ht : ∀ θ : Nat → Term Symbol, t.subst θ = t)
    (f : Nat → Nat) (ρ : Nat → Term Symbol) : (t.rename f).subst ρ = t := by
  rw [Term.subst_rename, ht]

/-- **Links with a ground end give a solvable interaction.** Let each link join two literals, one
of which has a ground argument while the substitution `σ n` of the instance `n` of the other sends
its argument to that ground argument. Then the interaction is solvable. -/
theorem solvable_of_groundEnds {P : ι → Clause Symbol} {δ : Interaction ι}
    (σ : Nat → Nat → Term Symbol)
    (h : ∀ l ∈ δ.links, ∃ a b, δ.literal P l.1 = some a ∧ δ.literal P l.2 = some b ∧
      (((∀ θ : Nat → Term Symbol, b.arg.subst θ = b.arg) ∧ a.arg.subst (σ l.1.inst) = b.arg) ∨
        ((∀ θ : Nat → Term Symbol, a.arg.subst θ = a.arg) ∧
          b.arg.subst (σ l.2.inst) = a.arg))) :
    δ.Solvable P := by
  refine ⟨slotSubst σ, fun e he => ?_⟩
  obtain ⟨l, hl, h₁, h₂⟩ := mem_equations.1 he
  obtain ⟨a', ha', e₁⟩ := argument_eq_some.1 h₁
  obtain ⟨b', hb', e₂⟩ := argument_eq_some.1 h₂
  obtain ⟨a, b, ha, hb, hab⟩ := h l hl
  rw [ha, Option.some.injEq] at ha'
  rw [hb, Option.some.injEq] at hb'
  subst ha' hb'
  rw [← e₁, ← e₂]
  rcases hab with ⟨hg, hs⟩ | ⟨hg, hs⟩
  · rw [subst_slotSubst_rename, hs, subst_rename_of_ground hg]
  · rw [subst_slotSubst_rename, subst_slotSubst_rename, hs, hg]

end Interaction

end TranscendentalSyntax
