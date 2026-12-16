import TranscendentalSyntax.Staging.Labelled.Adequacy
import TranscendentalSyntax.Execution.Labelled.Union

/-!
# The algebra of hiding: congruence, and hiding twice

This module proves that the two context equivalences are congruences for union, and draws two
consequences of hiding adequacy on sets (`EnrichedObject.hiding_resolventsAgree`, the paper's
Theorem `thm:HA`, item 1), with every symbol selected in the final execution.

* **Congruence for union** (the paper's Theorem `thm:algebra`, item (ii), F47). If `X ≡E Y` for
  the private symbols `P`, and no symbol of `P` occurs in `Z`, then `X ⊎ Z ≡E Y ⊎ Z` for `P`
  (`EnrichedObject.ContextEquivE.union`), and likewise for `≡N`
  (`EnrichedObject.ContextEquivN.union`). Against a context `W`, the object `W ⊎ (X ⊎ Z)` is
  `(W ⊎ Z) ⊎ X` with its indices regrouped, which keeps the classes and their resolvents
  (`EnrichedObject.countsAgree_reindex`), and `W ⊎ Z` is a context with no symbol of `P`. This is
  where contexts must be enriched objects.
* **Congruence for hiding** (the paper's Theorem `thm:algebra`, item (ii), F47). If `X ≡E Y` for
  the private symbols `P`, then `Hide_A(X) ≡E Hide_A(Y)` for `P ∪ A`
  (`EnrichedObject.ContextEquivE.hide`). Against a context `W` with no symbol of `P ∪ A`, the
  execution of `W ⊎ Hide_A(X)` has the resolvents of `W ⊎ X` by hiding adequacy, which has
  those of `W ⊎ Y` by hypothesis, which has those of `W ⊎ Hide_A(Y)` by hiding adequacy. The
  paper states it for one symbol `c` (`EnrichedObject.ContextEquivE.hide_symbol`).
* **Hiding twice, on sets** (the paper's Remark `rem:adequacy-gives`, F49). Against every context
  with no symbol of `A ∪ D`, `Hide_D(Hide_A(X))` and `Hide_{A ∪ D}(X)` give executions with the
  same resolvents (`EnrichedObject.hide_hide_resolventsAgree`), by three applications of hiding
  adequacy; so the two hidings are `≡E` for `A ∪ D`
  (`EnrichedObject.hide_hide_contextEquivE`). Neither `A` and `D` disjoint nor any count is
  needed.
* `≡E` and `≡N` are symmetric and transitive (`EnrichedObject.ContextEquivE.symm`,
  `EnrichedObject.ContextEquivE.trans`, `EnrichedObject.ContextEquivN.symm`,
  `EnrichedObject.ContextEquivN.trans`), as are the agreements of classes they are built from
  (`EnrichedObject.CountsAgree.symm`, `EnrichedObject.CountsAgree.trans`).

Sources: the paper's Theorem `thm:algebra`, item (ii), the congruences of `≡E` and `≡N` for
union and of `≡E` for hiding (F47), and its Remark `rem:adequacy-gives` (F49). Contexts come
first in the unions, as in `EnrichedObject.ContextEquivE`. The paper hides one colour `c` with
both polarities; a selection here is a set of symbols, read with both signs. The congruence of
`≡N` for hiding under rigidity is in `Staging/Labelled/Fibres.lean`, and items (i), (iii),
(v) and (vi) are in `Execution/Labelled/Objects.lean` and `Staging/Labelled/Coherence.lean`.
Not proved: item (iv).
-/

namespace TranscendentalSyntax

universe u v

namespace EnrichedObject

variable {Symbol : Type v} [DecidableEq Symbol] {ι ι' ι'' κ ζ : Type u}

theorem ContextEquivE.symm {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} (h : ContextEquivE P X Y) : ContextEquivE P Y X :=
  fun κ W hW => (h κ W hW).symm

theorem ContextEquivE.trans {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} {Z : EnrichedObject ι'' Symbol} (h : ContextEquivE P X Y)
    (h' : ContextEquivE P Y Z) : ContextEquivE P X Z :=
  fun κ W hW => (h κ W hW).trans (h' κ W hW)

theorem CountsAgree.symm {X : EnrichedObject ι Symbol} {A : Symbol → Prop}
    {Y : EnrichedObject ι' Symbol} {B : Symbol → Prop} (h : CountsAgree X A Y B) :
    CountsAgree Y B X A := by
  intro η
  obtain ⟨f, hinj, hsurj⟩ := h η
  refine ⟨fun y => Classical.choose (hsurj y), fun y y' hyy => ?_, fun x => ⟨f x, ?_⟩⟩
  · have hyy' : Classical.choose (hsurj y) = Classical.choose (hsurj y') := hyy
    rw [← Classical.choose_spec (hsurj y), ← Classical.choose_spec (hsurj y'), hyy']
  · exact hinj (Classical.choose_spec (hsurj (f x)))

theorem CountsAgree.trans {X : EnrichedObject ι Symbol} {A : Symbol → Prop}
    {Y : EnrichedObject ι' Symbol} {B : Symbol → Prop} {Z : EnrichedObject ι'' Symbol}
    {C : Symbol → Prop} (h : CountsAgree X A Y B) (h' : CountsAgree Y B Z C) :
    CountsAgree X A Z C := by
  intro η
  obtain ⟨f, hinj, hsurj⟩ := h η
  obtain ⟨f', hinj', hsurj'⟩ := h' η
  refine ⟨fun x => f' (f x), fun x x' hxx => hinj (hinj' hxx), fun z => ?_⟩
  obtain ⟨y, rfl⟩ := hsurj' z
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, rfl⟩

theorem ContextEquivN.symm {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} (h : ContextEquivN P X Y) : ContextEquivN P Y X :=
  fun κ W hW => (h κ W hW).symm

theorem ContextEquivN.trans {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} {Z : EnrichedObject ι'' Symbol} (h : ContextEquivN P X Y)
    (h' : ContextEquivN P Y Z) : ContextEquivN P X Z :=
  fun κ W hW => (h κ W hW).trans (h' κ W hW)

/-! ## Union -/

/-- The indices of `W ⊎ (X ⊎ Z)`, read as indices of `(W ⊎ Z) ⊎ X`. -/
private def regroup : κ ⊕ (ι ⊕ ζ) → (κ ⊕ ζ) ⊕ ι
  | .inl k => .inl (.inl k)
  | .inr (.inl i) => .inr i
  | .inr (.inr z) => .inl (.inr z)

/-- The inverse of `regroup`. -/
private def ungroup : (κ ⊕ ζ) ⊕ ι → κ ⊕ (ι ⊕ ζ)
  | .inl (.inl k) => .inl k
  | .inl (.inr z) => .inr (.inr z)
  | .inr i => .inr (.inl i)

private theorem regroup_ungroup (s : (κ ⊕ ζ) ⊕ ι) : regroup (ungroup s) = s := by
  rcases s with (k | z) | i <;> rfl

private theorem ungroup_regroup (s : κ ⊕ (ι ⊕ ζ)) : ungroup (regroup s) = s := by
  rcases s with k | i | z <;> rfl

omit [DecidableEq Symbol] in
/-- `W ⊎ (X ⊎ Z)` reads the clauses of `(W ⊎ Z) ⊎ X` along `regroup`, with the same support. -/
private theorem union_union_eq (W : EnrichedObject κ Symbol) (X : EnrichedObject ι Symbol)
    (Z : EnrichedObject ζ Symbol) :
    W.union (X.union Z) = ((W.union Z).union X).reindex regroup := by
  apply ext
  · funext s
    rcases s with k | i | z <;> rfl
  · funext a
    apply propext
    show W.support a ∨ (X.support a ∨ Z.support a) ↔ (W.support a ∨ Z.support a) ∨ X.support a
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)

/-- Against every context, `W ⊎ (X ⊎ Z)` and `(W ⊎ Z) ⊎ X` have the same classes, with the same
resolvents. -/
private theorem countsAgree_regroup (W : EnrichedObject κ Symbol) (X : EnrichedObject ι Symbol)
    (Z : EnrichedObject ζ Symbol) (A : Symbol → Prop) :
    CountsAgree (W.union (X.union Z)) A ((W.union Z).union X) A := by
  rw [union_union_eq]
  exact countsAgree_reindex regroup_ungroup ungroup_regroup A

/-- **Congruence of `≡N` for union** (the paper's Theorem `thm:algebra`, item (ii), F47). If
`X ≡N Y` for the private symbols `P`, and no symbol of `P` occurs in `Z`, then
`X ⊎ Z ≡N Y ⊎ Z` for `P`: against a context `W`, the context `W ⊎ Z` has no symbol of `P`. -/
theorem ContextEquivN.union {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} (h : ContextEquivN P X Y) {Z : EnrichedObject ζ Symbol}
    (hZ : Z.Avoids P) : ContextEquivN P (X.union Z) (Y.union Z) := by
  intro κ W hW
  exact (countsAgree_regroup W X Z _).trans
    ((h (κ ⊕ ζ) (W.union Z) (hW.union hZ)).trans (countsAgree_regroup W Y Z _).symm)

/-- **Congruence of `≡E` for union** (the paper's Theorem `thm:algebra`, item (ii), F47). If
`X ≡E Y` for the private symbols `P`, and no symbol of `P` occurs in `Z`, then
`X ⊎ Z ≡E Y ⊎ Z` for `P`. -/
theorem ContextEquivE.union {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} (h : ContextEquivE P X Y) {Z : EnrichedObject ζ Symbol}
    (hZ : Z.Avoids P) : ContextEquivE P (X.union Z) (Y.union Z) := by
  intro κ W hW
  exact (ResolventsAgree.of_countsAgree (countsAgree_regroup W X Z _)).trans
    ((h (κ ⊕ ζ) (W.union Z) (hW.union hZ)).trans
      (ResolventsAgree.of_countsAgree (countsAgree_regroup W Y Z _)).symm)

/-! ## Hiding -/

/-- **Congruence of `≡E` for hiding** (the paper's Theorem `thm:algebra`, item (ii), F47). If
`X ≡E Y` for the private symbols `P`, then hiding any selection `A` gives
`Hide_A(X) ≡E Hide_A(Y)` for `P ∪ A`. -/
theorem ContextEquivE.hide {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} (h : ContextEquivE P X Y) (A : Symbol → Prop) :
    ContextEquivE (fun s => P s ∨ A s) (X.hide A) (Y.hide A) := by
  intro κ W hW
  have hWA : W.Avoids A := hW.mono fun _ hs => Or.inr hs
  have hWP : W.Avoids P := hW.mono fun _ hs => Or.inl hs
  exact (hiding_resolventsAgree (X := X) (B := fun _ => True) (fun _ _ => trivial) hWA).trans
    ((h κ W hWP).trans
      (hiding_resolventsAgree (X := Y) (B := fun _ => True) (fun _ _ => trivial) hWA).symm)

/-- The congruence for hiding one symbol `c`, as the paper states it: `Hide_c(X) ≡E Hide_c(Y)`
for `P ∪ {c}`. A selection is a set of symbols, read with both signs. -/
theorem ContextEquivE.hide_symbol {P : Symbol → Prop} {X : EnrichedObject ι Symbol}
    {Y : EnrichedObject ι' Symbol} (h : ContextEquivE P X Y) (c : Symbol) :
    ContextEquivE (fun s => P s ∨ s = c) (X.hide (· = c)) (Y.hide (· = c)) :=
  h.hide (· = c)

/-- **Hiding twice, on sets** (the paper's Remark `rem:adequacy-gives`, F49). Against a context
with no symbol of `A ∪ D`, with every symbol selected, `W ⊎ Hide_D(Hide_A(X))` and
`W ⊎ Hide_{A ∪ D}(X)` have executions with the same resolvents: both have those of `W ⊎ X`. -/
theorem hide_hide_resolventsAgree (X : EnrichedObject ι Symbol) (A D : Symbol → Prop)
    {W : EnrichedObject κ Symbol} (hW : W.Avoids fun s => A s ∨ D s) :
    ResolventsAgree (W.union ((X.hide A).hide D)) (fun _ => True)
      (W.union (X.hide fun s => A s ∨ D s)) (fun _ => True) := by
  have hWA : W.Avoids A := hW.mono fun _ hs => Or.inl hs
  have hWD : W.Avoids D := hW.mono fun _ hs => Or.inr hs
  exact (hiding_resolventsAgree (X := X.hide A) (A := D) (B := fun _ => True)
      (fun _ _ => trivial) hWD).trans
    ((hiding_resolventsAgree (X := X) (A := A) (B := fun _ => True) (fun _ _ => trivial)
      hWA).trans
    (hiding_resolventsAgree (X := X) (A := fun s => A s ∨ D s) (B := fun _ => True)
      (fun _ _ => trivial) hW).symm)

/-- **The two hidings are `≡E`** for `A ∪ D` (the paper's Remark `rem:adequacy-gives`, F49):
`Hide_D(Hide_A(X)) ≡E Hide_{A ∪ D}(X)`. -/
theorem hide_hide_contextEquivE (X : EnrichedObject ι Symbol) (A D : Symbol → Prop) :
    ContextEquivE (fun s => A s ∨ D s) ((X.hide A).hide D) (X.hide fun s => A s ∨ D s) :=
  fun _ _ hW => hide_hide_resolventsAgree X A D hW

end EnrichedObject

end TranscendentalSyntax
