import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Audit.Diagrams
import TranscendentalSyntax.Audit.Sharing
import TranscendentalSyntax.Audit.Statements
import TranscendentalSyntax.Sources.ES2022
import TranscendentalSyntax.Interactions.Renaming

/-!
# Theorem 3.18 fails for signed selections (F3)

ES2022's Theorem 3.18 (Confluence, p. 29): "For any constellation `Φ`, and `A, B ⊆ C` two disjoint
sets of colours such that `Φ ⋒_{A∪B} Φ′ = ∅`, we have `Ex_B(Ex_A(Φ)) = Ex_{A∪B}(Φ) = Ex_A(Ex_B(Φ))`."
Its sets of colours are any sets of colours: `A ⊆ C`. The paper's Choice 2 takes them closed under
`op`; this module shows that, as printed, the theorem fails already because of signed selections
(the paper's F3, Section `sec:rays`). Two rays can be dual for `A ∪ B` and for neither `A` nor `B`:
`+a(X)` is dual to `−a(Y)` for `{+a, −a}`, but `{+a}` does not contain `−a` and `{−a}` does not
contain `+a`.

The witness. `Φ = [+a(X)] + [−a(Y)]` (`Φ`, indexed by `Bool`), `A = {+a}` (`plusA`) and
`B = {−a}` (`minusA`), disjoint (`plusA_disjoint_minusA`) and not closed under `op`
(`not_opClosed_plusA`). The premise `Φ ⋒_{A∪B} ∅ = ∅` holds (`noSharedVariables_empty`).

* Neither selection contains a colour together with its opposite, so neither links any two rays
  (`noDual_of_noOpposite`): every star of `Ex_A(Φ)` has one ray, and so does every star of
  `Ex_B(Ex_A(Φ))` (`length_exAB`), since no two rays of `Ex_A(Φ)` are dual for `B` either
  (`NoDual.ex`). The same holds with `A` and `B` exchanged.
* For `A ∪ B` the two stars, linked, form a correct diagram whose every ray is linked
  (`pairDiagram`), hence saturated (`Diagram.saturated_of_closed`), with the empty star as
  actualisation; so `Ex_{A∪B}(Φ)` has a class with the entry `[]` (`length_pairClass`).

Hence neither equality of Theorem 3.18 holds on entries (`not_same_exAB`, `not_same_exBA`), so
neither holds on counts, and the theorem fails in both readings for all selections
(`not_theorem318`) and so does the thesis's Theorem 64.10 (`not_theorem6410`).

Not proved here: these selections are not closed under `op`, so the witness says nothing about
the theorem for selections closed under `op`; that the theorem fails there too is the paper's
colour-bracketing witnesses (F16, F17).
-/

namespace TranscendentalSyntax

namespace ES2022

namespace SignedSelections

/-- The symbols of the witness: the colour symbol `a` and the symbol `nil` that closes lists. -/
inductive Sym where
  | a
  | nil
  deriving DecidableEq, Repr

/-- The colour `+a`. -/
def plus : Colour Sym := ⟨.pos, .a⟩

/-- The colour `−a`. -/
def minus : Colour Sym := ⟨.neg, .a⟩

/-- The ray `+a(X)`: the colour `+a` applied to the list `[X]`. -/
def plusRay : Ray Sym := .coloured plus (.pair (.var 0) (.symbol .nil))

/-- The ray `−a(Y)`. -/
def minusRay : Ray Sym := .coloured minus (.pair (.var 1) (.symbol .nil))

theorem plusRay_eq_ranked : plusRay = Ray.ranked .nil plus [.var 0] := rfl

theorem minusRay_eq_ranked : minusRay = Ray.ranked .nil minus [.var 1] := rfl

/-- The constellation `Φ = [+a(X)] + [−a(Y)]`. -/
def Φ : Bool → Star Sym
  | true => [plusRay]
  | false => [minusRay]

/-- The selection `{+a}`. -/
def plusA (c : Colour Sym) : Prop := c = plus

/-- The selection `{−a}`. -/
def minusA (c : Colour Sym) : Prop := c = minus

theorem plusA_disjoint_minusA : Colour.Disjoint plusA minusA := by
  intro c hp hm
  rw [hp] at hm
  cases hm

theorem not_opClosed_plusA : ¬ OpClosed plusA := by
  intro h
  have := h plus rfl
  cases this

theorem not_opClosed_minusA : ¬ OpClosed minusA := by
  intro h
  have := h minus rfl
  cases this

end SignedSelections

/-- A selection that contains no colour together with its opposite links no two rays. -/
theorem noDual_of_noOpposite {Symbol : Type _} {ι : Type _} (Φ : ι → Star Symbol)
    {A : Colour Symbol → Prop} (hA : ∀ c, A c → ¬ A c.op) : NoDual Φ A := by
  rintro i j i' j' ⟨r, r', -, -, hd⟩
  cases r with
  | uncoloured _ => exact hd
  | coloured c t =>
      cases r' with
      | uncoloured _ => exact hd
      | coloured c' t' =>
          obtain ⟨hc, hc', hop, -⟩ := hd
          exact hA c' hc' (hop ▸ hc)

namespace SignedSelections

theorem noDual_plusA : NoDual Φ plusA :=
  noDual_of_noOpposite Φ fun c hc hop => by
    rw [hc] at hop
    cases hop

theorem noDual_minusA : NoDual Φ minusA :=
  noDual_of_noOpposite Φ fun c hc hop => by
    rw [hc] at hop
    cases hop

theorem length_Φ (b : Bool) : (Φ b).length = 1 := by
  cases b <;> rfl

/-- Every star of `Ex_B(Ex_A(Φ))` has one ray, for `A` and `B` the two selections in either
order. -/
theorem length_exAB {A B : Colour Sym → Prop} (hA : NoDual Φ A) (hB : NoDual Φ B)
    (k : Execution (ex Φ A) B) : (ex (ex Φ A) B k).length = 1 := by
  obtain ⟨κ, hκ⟩ := length_ex_of_noDual (hB.ex A) k
  obtain ⟨b, hb⟩ := length_ex_of_noDual hA κ
  rw [hκ, hb, length_Φ]

/-- `+a(X)` and `−a(Y)` are dual for `{+a} ∪ {−a}`. -/
theorem dual_plusRay_minusRay : Dual (Colour.union plusA minusA) plusRay minusRay :=
  ⟨Or.inl rfl, Or.inr rfl, rfl, alphaUnifiable_iff.mpr ⟨fun _ => .var 0, fun _ => .var 0, rfl⟩⟩

/-- The two stars, linked: the diagram `[+a(X)] — [−a(Y)]`. -/
def pairDiagram : Diagram Φ (Colour.union plusA minusA) where
  vertexCount := 2
  edgeCount := 1
  star v := decide (v.val = 0)
  ends _ := (⟨0, 0⟩, ⟨1, 0⟩)
  dependency _ := ⟨plusRay, minusRay, rfl, rfl, dual_plusRay_minusRay⟩
  nonempty := by decide
  connected v w := by
    match v, w with
    | ⟨0, _⟩, ⟨0, _⟩ => exact .refl _
    | ⟨1, _⟩, ⟨1, _⟩ => exact .refl _
    | ⟨0, _⟩, ⟨1, _⟩ => exact .step ⟨0, by decide⟩ (.refl _) (Or.inl ⟨rfl, rfl⟩)
    | ⟨1, _⟩, ⟨0, _⟩ => exact .step ⟨0, by decide⟩ (.refl _) (Or.inr ⟨rfl, rfl⟩)
  rayInjective e e' _ _ _ := Fin.ext (by omega)

theorem pairDiagram_correct : pairDiagram.Correct := by
  refine ⟨fun _ => .var 0, (Diagram.solves_problem_iff _ _).mpr ?_⟩
  intro e c t c' t' h₁ h₂
  have h₁' : plusRay = Ray.coloured c t := Option.some.inj h₁
  have h₂' : minusRay = Ray.coloured c' t' := Option.some.inj h₂
  injection h₁' with _ ht
  injection h₂' with _ ht'
  subst ht ht'
  rfl

/-- Every ray of the diagram is linked. -/
theorem pairDiagram_closed (p : Port pairDiagram.vertexCount) (hp : pairDiagram.ray p ≠ none) :
    ¬ pairDiagram.Free p := by
  obtain ⟨v, j⟩ := p
  have hj : j = 0 := by
    refine Classical.byContradiction fun hj => hp ?_
    unfold Diagram.ray
    rw [List.getElem?_eq_none_iff, length_Φ]
    exact Nat.one_le_iff_ne_zero.mpr hj
  subst hj
  intro hfree
  match v with
  | ⟨0, _⟩ => exact (hfree ⟨0, by decide⟩).1 rfl
  | ⟨1, _⟩ => exact (hfree ⟨0, by decide⟩).2 rfl

/-- The class of the linked pair in `Ex_{A∪B}(Φ)`. -/
noncomputable def pairClass : Execution Φ (Colour.union plusA minusA) :=
  Execution.mk Φ _ pairDiagram ⟨pairDiagram_correct, Diagram.saturated_of_closed pairDiagram_closed⟩

/-- The entry of the class of the linked pair is the empty star. -/
theorem length_pairClass : (ex Φ (Colour.union plusA minusA) pairClass).length = 0 := by
  have h := (Execution.actualisation_mk_variant pairDiagram
    ⟨pairDiagram_correct, Diagram.saturated_of_closed pairDiagram_closed⟩).length_eq
  rw [List.length_map, List.length_map, Diagram.actualisation_eq_nil_of_closed pairDiagram_closed]
    at h
  exact h

/-- A class with the empty entry has no variant among stars with one ray. -/
private theorem not_variant_of_length {ι : Type} {Ψ : ι → Star Sym} {k : ι} {s : Star Sym}
    (hk : (Ψ k).length = 0) (hs : s.length = 1) :
    ¬ Clause.Variant (programme Ψ k) (s.map Ray.toItem) := by
  intro h
  have := h.length_eq
  rw [programme_length, List.length_map, hk, hs] at this
  cases this

/-- `Ex_B(Ex_A(Φ)) ≠ Ex_{A∪B}(Φ)` on entries. -/
theorem not_same_exAB :
    ¬ Same .entries (ex (ex Φ plusA) minusA) (ex Φ (Colour.union plusA minusA)) := by
  intro h
  obtain ⟨k, hk⟩ := h.2 pairClass
  exact not_variant_of_length length_pairClass (length_exAB noDual_plusA noDual_minusA k) hk

/-- `Ex_{A∪B}(Φ) ≠ Ex_A(Ex_B(Φ))` on entries. -/
theorem not_same_exBA :
    ¬ Same .entries (ex Φ (Colour.union plusA minusA)) (ex (ex Φ minusA) plusA) := by
  intro h
  obtain ⟨k, hk⟩ := h.1 pairClass
  exact not_variant_of_length length_pairClass (length_exAB noDual_minusA noDual_plusA k) hk

/-- **ES2022's Theorem 3.18 fails as printed** (F3), in both readings: with the signed selections
`{+a}` and `{−a}`, neither equality holds. -/
theorem not_theorem318 (r : Reading) : ¬ Theorem318.{0, 0} Sym .all r := by
  intro h
  obtain ⟨h₁, -⟩ := h Bool Φ plusA minusA trivial trivial plusA_disjoint_minusA
    (noSharedVariables_empty Φ _)
  exact Same.not_of_not_entries not_same_exAB r h₁

/-- The second equality of Theorem 3.18 fails as well. -/
theorem not_theorem318_second (r : Reading) :
    ¬ Same r (ex Φ (Colour.union plusA minusA)) (ex (ex Φ minusA) plusA) :=
  Same.not_of_not_entries not_same_exBA r

/-- **The thesis's Theorem 64.10 fails as printed** (F3), in both readings. -/
theorem not_theorem6410 (r : Reading) : ¬ Theorem6410.{0, 0} Sym .all r :=
  fun h => not_theorem318 r (theorem6410_iff_theorem318.mp h)

end SignedSelections

end ES2022

end TranscendentalSyntax
