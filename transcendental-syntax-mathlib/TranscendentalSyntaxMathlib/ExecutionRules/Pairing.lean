import TranscendentalSyntaxMathlib.ExecutionRules.Monoidal

/-!
# Pairing in Prog

Paper III (Logic) at main c21fa109, Lemma 7.7 (1) (LOG-093), the steps of its proof that hold
over any family of series with the rules of `ExecutionRules`, for the category `Prog` of
`ExecutionRules/Category.lean` with the tensor product of `ExecutionRules/Monoidal.lean`: the
pairing `f + g` of `f : Q → R` and `g : Q → S`, and the wires of `R` and of `S` as projections.

* **The pairing** (`Prog.pair`): `f + g`, with `f` placed on the copy of `R` in `R ⊗ S`, `g` on
  the copy of `S`, and `Q` shared.
* **A tensor product after a pairing** (`Prog.pair_comp_tensorHom`, `Prog.pair_comp_whiskerLeft`,
  `Prog.pair_comp_whiskerRight`): `(f' ⊗ g') ∘ (f + g) = f' ∘ f + g' ∘ g`, by independent parts
  (X3), as for the interchange law.
* **The unit isomorphisms after a pairing with an empty series** (`Prog.pair_comp_rightUnitor`,
  `Prog.pair_comp_leftUnitor`): composing with wires relabels, so the pairing of `f` with a
  morphism into `I` whose series is empty, followed by `ρ`, is `f`.
* **The wires of `R` and of `S`** (`Prog.fstWires`, `Prog.sndWires`): the identity of `R`, its
  input placed on the copy of `R` in `R ⊗ S`. It is `R ◁ z` followed by `ρ`, for any `z : S → I`
  with an empty series (`Prog.whiskerLeft_comp_rightUnitor`), and likewise for `S`
  (`Prog.whiskerRight_comp_leftUnitor`).
* **Splitting a morphism into `R ⊗ S`** (`Prog.exists_pair_eq`): a morphism whose series is
  `σ + τ`, with `σ` and `τ` on its signs, `σ` without literals on `S` and `τ` without literals on
  `R`, is the pairing of `σ` restricted to `Q* ⊗ R` and `τ` restricted to `Q* ⊗ S`.

Package declarations used: `Logic.Prog`, the field `Logic.Prog.Hom.liesOn`, the field
`Logic.Prog.Hom.series`, `Logic.Prog.comp_def`, `Logic.Prog.comp_wires_series`,
`Logic.Prog.homSign`, the field `Logic.Prog.ports`, `Logic.Prog.relabel_comp` (from
`ExecutionRules/Category.lean`); `Logic.Prog.leftUnitor_hom_def`, `Logic.Prog.rightUnitor_hom_def`,
`Logic.Prog.tensorHom`, `Logic.Prog.tensorHom_def'`, `Logic.Prog.tensorHom_series`,
`Logic.Prog.tensorObj`, `Logic.Prog.whiskerLeft_def`, `Logic.Prog.whiskerRight_def` (from
`ExecutionRules/Monoidal.lean`); `Logic.ExecutionRules`, `Logic.ExecutionRules.HasLiteral`,
`Logic.ExecutionRules.LiesOn`, `Logic.ExecutionRules.LiesOn.add`,
`Logic.ExecutionRules.LiesOn.relabel`, `Logic.ExecutionRules.NoLiteralOn`,
`Logic.ExecutionRules.NoLiteralOn.add`, `Logic.ExecutionRules.execute`,
`Logic.ExecutionRules.execute_add_execute_of_noLiteralOn`,
`Logic.ExecutionRules.hasLiteral_relabel`, `Logic.ExecutionRules.noLiteralOn_relabel`,
`Logic.ExecutionRules.relabel`, `Logic.ExecutionRules.relabel_congr`,
`Logic.ExecutionRules.relabel_injective`, `Logic.ExecutionRules.relabel_refl`,
`Logic.ExecutionRules.relabel_relabel`, `Logic.ExecutionRules.relabel_restrict`,
`Logic.ExecutionRules.restrict`, `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`).

Core declarations used: `Sign`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.Logic

open TranscendentalSyntax (Sign)
open Function (Embedding)
open CategoryTheory ExecutionRules
open scoped MonoidalCategory

universe u v

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {Q R S R' S' : Prog Series}

/-- **The pairing** of `f : Q → R` and `g : Q → S` (Paper III, Lemma 7.7 (1), LOG-093): the
morphism `Q → R ⊗ S` whose series is `f + g`, with `f` placed on the copy of `R`, `g` on the
copy of `S`, and the ports of `Q` shared. -/
def pair (f : Q ⟶ R) (g : Q ⟶ S) : Q ⟶ R ⊗ S where
  series := relabel (Embedding.sumMap (Embedding.refl _) Embedding.inl) f.series +
    relabel (Embedding.sumMap (Embedding.refl _) Embedding.inr) g.series
  liesOn := (f.liesOn.relabel (by rintro (a | b) <;> rfl)).add
    (g.liesOn.relabel (by rintro (a | b) <;> rfl))

/-- The series of the pairing. -/
theorem pair_series (f : Q ⟶ R) (g : Q ⟶ S) :
    (pair f g).series = relabel (Embedding.sumMap (Embedding.refl _) Embedding.inl) f.series +
      relabel (Embedding.sumMap (Embedding.refl _) Embedding.inr) g.series :=
  rfl

/-- **A tensor product after a pairing** is the pairing of the composites:
`(f' ⊗ g') ∘ (f + g) = f' ∘ f + g' ∘ g`. Placed in `(Q ⊕ (R' ⊕ S')) ⊕ (R ⊕ S)`, the execution of
`R ⊕ S` splits into those of `R` and of `S` by independent parts (X3), as no literal of `f` or
`f'` is on `S` and none of `g` or `g'` on `R`. -/
theorem pair_comp_tensorHom (f : Q ⟶ R) (g : Q ⟶ S) (f' : R ⟶ R') (g' : S ⟶ S') :
    pair f g ≫ (f' ⊗ₘ g') = pair (f ≫ f') (g ≫ g') := by
  ext1
  let iQ : Q.ports ↪ (Q.ports ⊕ (R'.ports ⊕ S'.ports)) ⊕ (R.ports ⊕ S.ports) :=
    Embedding.inl.trans Embedding.inl
  let iY : (tensorObj R S).ports ↪ (Q.ports ⊕ (R'.ports ⊕ S'.ports)) ⊕ (R.ports ⊕ S.ports) :=
    Embedding.inr
  let iZ : (tensorObj R' S').ports ↪ (Q.ports ⊕ (R'.ports ⊕ S'.ports)) ⊕ (R.ports ⊕ S.ports) :=
    Embedding.inr.trans Embedding.inl
  have hQY : ∀ a b, iQ a ≠ iY b := fun _ _ h => by cases h
  have hQZ : ∀ a b, iQ a ≠ iZ b := fun _ _ h => by cases h
  have hYZ : ∀ a b, iY a ≠ iZ b := fun _ _ h => by cases h
  let y₁ := Embedding.inl.trans iY
  let y₂ := Embedding.inr.trans iY
  let z₁ := Embedding.inl.trans iZ
  let z₂ := Embedding.inr.trans iZ
  have h₁₁ : ∀ a b, iQ a ≠ y₁ b := fun _ _ h => by cases h
  have h₁₂ : ∀ a b, iQ a ≠ z₁ b := fun _ _ h => by cases h
  have h₁₃ : ∀ a b, y₁ a ≠ z₁ b := fun _ _ h => by cases h
  have h₂₁ : ∀ a b, iQ a ≠ y₂ b := fun _ _ h => by cases h
  have h₂₂ : ∀ a b, iQ a ≠ z₂ b := fun _ _ h => by cases h
  have h₂₃ : ∀ a b, y₂ a ≠ z₂ b := fun _ _ h => by cases h
  set F := relabel (sumElimEmbedding iQ y₁ h₁₁) f.series
  set G := relabel (sumElimEmbedding iQ y₂ h₂₁) g.series
  set F' := relabel (sumElimEmbedding y₁ z₁ h₁₃) f'.series
  set G' := relabel (sumElimEmbedding y₂ z₂ h₂₃) g'.series
  have hL : relabel (sumElimEmbedding iQ iZ hQZ) (pair f g ≫ tensorHom f' g').series =
      execute (Set.range iY) ((F + G) + (F' + G')) := by
    rw [comp_def, relabel_comp iQ iY iZ hQY hQZ hYZ, pair_series, tensorHom_series,
      map_add, map_add, relabel_relabel, relabel_relabel, relabel_relabel, relabel_relabel]
    congr 2 <;> congr 1 <;> exact relabel_congr (by rintro (a | b) <;> rfl) _
  have hR : relabel (sumElimEmbedding iQ iZ hQZ) (pair (f ≫ f') (g ≫ g')).series =
      execute (Set.range y₁) (F + F') + execute (Set.range y₂) (G + G') := by
    rw [pair_series, map_add, relabel_relabel, relabel_relabel, comp_def, comp_def,
      ← relabel_comp iQ y₁ z₁ h₁₁ h₁₂ h₁₃, ← relabel_comp iQ y₂ z₂ h₂₁ h₂₂ h₂₃]
    congr 1 <;> exact relabel_congr (by rintro (a | b) <;> rfl) _
  have hrange : Set.range iY = Set.range y₁ ∪ Set.range y₂ := by
    ext x
    constructor
    · rintro ⟨b | b, rfl⟩
      · exact .inl ⟨b, rfl⟩
      · exact .inr ⟨b, rfl⟩
    · rintro (⟨b, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨.inl b, rfl⟩
      · exact ⟨.inr b, rfl⟩
  have hA : NoLiteralOn (F + F') (Set.range y₂) := by
    refine NoLiteralOn.add (noLiteralOn_relabel ?_) (noLiteralOn_relabel ?_) <;>
      rintro (a | a) s - ⟨b, hb⟩ <;> cases hb
  have hB : NoLiteralOn (G + G') (Set.range y₁) := by
    refine NoLiteralOn.add (noLiteralOn_relabel ?_) (noLiteralOn_relabel ?_) <;>
      rintro (a | a) s - ⟨b, hb⟩ <;> cases hb
  apply relabel_injective (sumElimEmbedding iQ iZ hQZ)
  rw [tensorHom_def', hL, hR, hrange, add_add_add_comm,
    execute_add_execute_of_noLiteralOn _ _ _ _ hA hB]

/-- **The right unit after a pairing with an empty series** is the first morphism: the series of
`g : Q → I` is empty, and composing with the wires `ρ` relabels. -/
theorem pair_comp_rightUnitor (f : Q ⟶ R) (g : Q ⟶ 𝟙_ (Prog Series)) (hg : g.series = 0) :
    pair f g ≫ (ρ_ R).hom = f := by
  ext1
  rw [rightUnitor_hom_def, comp_wires_series, pair_series, hg, map_zero, add_zero,
    relabel_relabel]
  exact (relabel_congr (by rintro (a | b) <;> rfl) _).trans (relabel_refl _)

/-- **The left unit after a pairing with an empty series** is the second morphism. -/
theorem pair_comp_leftUnitor (f : Q ⟶ 𝟙_ (Prog Series)) (g : Q ⟶ S) (hf : f.series = 0) :
    pair f g ≫ (λ_ S).hom = g := by
  ext1
  rw [leftUnitor_hom_def, comp_wires_series, pair_series, hf, map_zero, zero_add,
    relabel_relabel]
  exact (relabel_congr (by rintro (a | b) <;> rfl) _).trans (relabel_refl _)

/-- **A morphism into `R ⊗ S` whose series splits by where its literals lie is a pairing**: if
its series is `σ + τ`, both on the signs of `Q* ⊗ (R ⊗ S)`, with no literal of `σ` on `S` and none
of `τ` on `R`, then it is the pairing of the morphisms `Q → R` and `Q → S` that `σ` and `τ`
relabel (`ExecutionRules.exists_relabel`). -/
theorem exists_pair_eq {m : Q ⟶ R ⊗ S} {σ τ : Series (Q.ports ⊕ (R.ports ⊕ S.ports))}
    (hm : m.series = σ + τ) (hσ : LiesOn σ (homSign Q (R ⊗ S)))
    (hτ : LiesOn τ (homSign Q (R ⊗ S)))
    (hσS : NoLiteralOn σ (Set.range fun b : S.ports => Sum.inr (Sum.inr b)))
    (hτR : NoLiteralOn τ (Set.range fun a : R.ports => Sum.inr (Sum.inl a))) :
    ∃ (f : Q ⟶ R) (g : Q ⟶ S), pair f g = m ∧
      relabel (Embedding.sumMap (Embedding.refl _) Embedding.inl) f.series = σ ∧
      relabel (Embedding.sumMap (Embedding.refl _) Embedding.inr) g.series = τ := by
  have hσr : ∀ b s, HasLiteral σ b s → b ∈ Set.range (Embedding.sumMap
      (Embedding.refl Q.ports) (Embedding.inl : R.ports ↪ R.ports ⊕ S.ports)) := by
    rintro (q | r | b) s h
    · exact ⟨.inl q, rfl⟩
    · exact ⟨.inr r, rfl⟩
    · exact (hσS _ ⟨b, rfl⟩ s h).elim
  have hτr : ∀ b s, HasLiteral τ b s → b ∈ Set.range (Embedding.sumMap
      (Embedding.refl Q.ports) (Embedding.inr : S.ports ↪ R.ports ⊕ S.ports)) := by
    rintro (q | r | b) s h
    · exact ⟨.inl q, rfl⟩
    · exact (hτR _ ⟨r, rfl⟩ s h).elim
    · exact ⟨.inr b, rfl⟩
  have hσ' := relabel_restrict _ hσr
  have hτ' := relabel_restrict _ hτr
  refine ⟨⟨restrict _ σ, fun x s hx => ?_⟩, ⟨restrict _ τ, fun x s hx => ?_⟩, ?_, hσ', hτ'⟩
  · have h := (hasLiteral_relabel (Embedding.sumMap (Embedding.refl Q.ports)
      (Embedding.inl : R.ports ↪ R.ports ⊕ S.ports))).2 ⟨x, rfl, hx⟩
    rw [hσ'] at h
    rw [hσ _ s h]
    rcases x with q | r <;> rfl
  · have h := (hasLiteral_relabel (Embedding.sumMap (Embedding.refl Q.ports)
      (Embedding.inr : S.ports ↪ R.ports ⊕ S.ports))).2 ⟨x, rfl, hx⟩
    rw [hτ'] at h
    rw [hτ _ s h]
    rcases x with q | b <;> rfl
  · ext1
    rw [pair_series]
    exact (congrArg₂ (· + ·) hσ' hτ').trans hm.symm

/-- A whiskering on the left after a pairing composes its second morphism. -/
theorem pair_comp_whiskerLeft (f : Q ⟶ R) (g : Q ⟶ S) (g' : S ⟶ S') :
    pair f g ≫ (R ◁ g') = pair f (g ≫ g') := by
  rw [← MonoidalCategory.id_tensorHom, pair_comp_tensorHom, Category.comp_id]

/-- A whiskering on the right after a pairing composes its first morphism. -/
theorem pair_comp_whiskerRight (f : Q ⟶ R) (g : Q ⟶ S) (f' : R ⟶ R') :
    pair f g ≫ (f' ▷ S) = pair (f ≫ f') g := by
  rw [← MonoidalCategory.tensorHom_id, pair_comp_tensorHom, Category.comp_id]

/-- **The wires of `R` in `R ⊗ S`**: the identity of `R`, its input placed on the copy of `R`
in `R ⊗ S`. -/
noncomputable def fstWires (R S : Prog Series) : R ⊗ S ⟶ R where
  series := relabel (Embedding.sumMap Embedding.inl (Embedding.refl _)) (𝟙 R : R ⟶ R).series
  liesOn := (𝟙 R : R ⟶ R).liesOn.relabel (by rintro (a | a) <;> rfl)

/-- **The wires of `S` in `R ⊗ S`**: the identity of `S`, its input placed on the copy of `S`
in `R ⊗ S`. -/
noncomputable def sndWires (R S : Prog Series) : R ⊗ S ⟶ S where
  series := relabel (Embedding.sumMap Embedding.inr (Embedding.refl _)) (𝟙 S : S ⟶ S).series
  liesOn := (𝟙 S : S ⟶ S).liesOn.relabel (by rintro (a | a) <;> rfl)

/-- **`R ◁ z` followed by `ρ` is the wires of `R`**, for `z : S → I` with an empty series: the
series of `R ◁ z` is the identity of `R` and that of `z`, and composing with the wires `ρ`
relabels. -/
theorem whiskerLeft_comp_rightUnitor (z : S ⟶ 𝟙_ (Prog Series)) (hz : z.series = 0) :
    R ◁ z ≫ (ρ_ R).hom = fstWires R S := by
  ext1
  rw [rightUnitor_hom_def, comp_wires_series, whiskerLeft_def, tensorHom_series, hz, map_zero,
    add_zero, relabel_relabel]
  exact relabel_congr (by rintro (a | a) <;> rfl) _

/-- **`z ▷ S` followed by `λ` is the wires of `S`**, for `z : R → I` with an empty series. -/
theorem whiskerRight_comp_leftUnitor (z : R ⟶ 𝟙_ (Prog Series)) (hz : z.series = 0) :
    z ▷ S ≫ (λ_ S).hom = sndWires R S := by
  ext1
  rw [leftUnitor_hom_def, comp_wires_series, whiskerRight_def, tensorHom_series, hz, map_zero,
    zero_add, relabel_relabel]
  exact relabel_congr (by rintro (a | a) <;> rfl) _

end Prog

end Contraction.Logic
