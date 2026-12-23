import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Interactions.Renaming

/-!
# The two ends of a link

In an admissible interaction, the two ends of a link hold literals at one symbol, with opposite
signs (`Interaction.literals_of_linked`). A solution of the equations of an interaction sends the
argument at one end of a link, renamed by its instance, to the argument at the other end when
every substitution fixes that argument (`Interaction.subst_rename_eq_of_linked`), as it fixes a
term without variables (`Term.subst_of_vars_eq_nil`); such a term is also fixed by renamings
(`Term.rename_subst_of_vars_eq_nil`).

The classification in step (f) of the proof of the theorem "Tight types at F_rec" (LOG-154),
being placed in Paper III (Logic) Section 5.6, uses these facts at the literals linked to the
main clauses and to the auxiliary clauses, whose arguments are ground: a solution sends the
argument at the other end to that ground argument. No source states them separately.

Declarations used: `Interaction.Admissible.complementary`, `Interaction.Linked`,
`Interaction.literal`, `Interaction.equations`, `Interaction.argument_eq_some`,
`Interaction.mem_equations_of_mem_links`, `FiniteUnification.Solves`, `Sign.ne_iff_eq_flip`,
`Term.vars`, `Term.subst_congr`, `Term.subst_id`, `Term.subst_rename`, `Term.rename`, `slot`.
-/

namespace TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

namespace Term

/-- **A term without variables is fixed by every substitution.** -/
theorem subst_of_vars_eq_nil {t : Term Symbol} (ht : t.vars = []) (ρ : Nat → Term Symbol) :
    t.subst ρ = t :=
  (subst_congr fun x hx => by simp [ht] at hx).trans (subst_id t)

/-- **A term without variables is fixed by every renaming and substitution.** -/
theorem rename_subst_of_vars_eq_nil {t : Term Symbol} (ht : t.vars = []) (f : Nat → Nat)
    (ρ : Nat → Term Symbol) : (t.rename f).subst ρ = t := by
  rw [subst_rename]
  exact subst_of_vars_eq_nil ht _

end Term

namespace Interaction

variable {P : ι → Clause Symbol} {δ : Interaction ι} {o o' : Occurrence}

/-- **The ends of a link hold literals at one symbol, with opposite signs**, in an admissible
interaction, and that symbol is one of those on which it is admissible. -/
theorem literals_of_linked {A : Symbol → Prop} (hδ : δ.Admissible P A) (h : δ.Linked o o') :
    ∃ x y, δ.literal P o = some x ∧ δ.literal P o' = some y ∧ A x.symbol ∧
      y.symbol = x.symbol ∧ y.sign = x.sign.flip := by
  rcases h with h | h
  · obtain ⟨x, y, hx, hy, hA, hs, hf, -⟩ := hδ.complementary _ h
    exact ⟨x, y, hx, hy, hA, hf.symm, Sign.ne_iff_eq_flip.1 hs⟩
  · obtain ⟨y, x, hy, hx, hA, hs, hf, -⟩ := hδ.complementary _ h
    exact ⟨x, y, hx, hy, hf ▸ hA, hf, Sign.ne_iff_eq_flip.1 (Ne.symm hs)⟩

/-- **A solution sends the argument at one end of a link to a ground argument at the other**:
the argument at `o`, renamed by its instance, goes to the argument at `o'` when every
substitution fixes that argument. -/
theorem subst_rename_eq_of_linked {σ : Nat → Term Symbol}
    (hσ : FiniteUnification.Solves (δ.equations P) σ) (hlk : δ.Linked o o') {x y : Literal Symbol}
    (hx : δ.literal P o = some x) (hy : δ.literal P o' = some y)
    (hg : ∀ θ : Nat → Term Symbol, y.arg.subst θ = y.arg) :
    (x.arg.rename (slot o.inst)).subst σ = y.arg := by
  have hargx : δ.argument P o = some (x.arg.rename (slot o.inst)) :=
    argument_eq_some.2 ⟨x, hx, rfl⟩
  have hargy : δ.argument P o' = some (y.arg.rename (slot o'.inst)) :=
    argument_eq_some.2 ⟨y, hy, rfl⟩
  have hground : (y.arg.rename (slot o'.inst)).subst σ = y.arg := by
    rw [Term.rename, hg, hg]
  rcases hlk with hl | hl
  · rw [hσ _ (mem_equations_of_mem_links hl hargx hargy)]
    exact hground
  · rw [← hσ _ (mem_equations_of_mem_links hl hargy hargx)]
    exact hground

end Interaction

end TranscendentalSyntax
