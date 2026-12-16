import TranscendentalSyntaxMathlib.Lists.Observation.Zeta
import TranscendentalSyntaxMathlib.Lists.Observation.Focus
import TranscendentalSyntaxMathlib.Lists.Observation.ScannerTransport

/-!
# Actual weighted scanner observation and operand correspondence

Transfer contextual scalar equality to the canonical resource bound,
and preserve indexed weights under the disjoint operand comparison.
-/
namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax GroundBasis GroundSemantics
open scoped BigOperators ENNReal NNReal
universe v w
variable {Symbol : Type v} {M : Type w}

/-! ## The scanner at F_fin, F_GoI and F_1 (Theorem 4.25, RES-043) -/
section ScannerCanonical
open ResourceInteraction ResourceScanner ResourceScanner.Split
variable {K : Type}

/-- The two actual public residual values can be replaced by the
canonical broad and fine patterns even if the chosen representative
lists the literal positions in the opposite order. -/
theorem scanner_public_canonical (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop) :
    weightedExecution (EnrichedObject.embed (Sum.elim (scannerPublicValues D) C))
      (Sum.elim (scannerPublicWeights D w α) c) A [] =
    contextualScalar .a .b (scannerResidualPairs D) (scannerPublicWeights D w α) C c A := by
  unfold contextualScalar
  apply scalar_weightedExecution_variants
  intro i
  cases i with
  | inl i => exact scannerPublicValues_variant D i
  | inr k => exact Clause.Variant.refl _

theorem scanner_hidden_canonical (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop) :
    weightedExecution
      (((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
        ((scannerObject D).hide ResourceScanner.Split.selected)).union
        (EnrichedObject.embed C))
      (Sum.elim (Sum.elim (fun _ => α)
        (hiddenWeight (scannerObject D) w ResourceScanner.Split.selected)) c) A [] =
    contextualScalar .a .b (scannerResidualPairs D) (scannerPublicWeights D w α) C c A :=
  (scanner_public_scalar_exact D w α C c A).trans (scanner_public_canonical D w α C c A)

theorem scanner_source_canonical (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop)
    (hA : ∀ s, ResourceScanner.Split.selected s → A s)
    (hW : ((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
      (EnrichedObject.embed C)).Avoids ResourceScanner.Split.selected) :
    weightedExecution
      (((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
        (EnrichedObject.embed C)).union (scannerObject D))
      (Sum.elim (Sum.elim (fun _ => α) c) w) A [] =
    contextualScalar .a .b (scannerResidualPairs D) (scannerPublicWeights D w α) C c A :=
  (scanner_source_scalar_exact D w α C c A hA hW).trans
    (scanner_public_canonical D w α C c A)

/-- Rank of the canonical residual family with the weights of the hidden
programme, for finite positive source and broad weights. The actual
observational lower bound is transferred separately below. -/
theorem scanner_hidden_rank_gap (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (ha : α ≠ 0) (hb : α < ∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞) :
    focusRank .finite leftHoles (scannerResidualPairs D) (scannerPublicWeights D w α) 0 = 2^D ∧
    focusRank .goi leftHoles (scannerResidualPairs D) (scannerPublicWeights D w α) 0 = 2^D ∧
    focusRank .unit leftHoles (scannerResidualPairs D) (scannerPublicWeights D w α) 0 = 2^D ∧
    focusRank .unit leftHoles (scannerResidualPairs D) (scannerPublicWeights D w α) 1 = 1 := by
  obtain ⟨hpos,hfin⟩ := scannerPublicWeights_positive_finite D w α ha hb hp hf
  exact scanner_residual_focus_ranks D _ hpos hfin


/-- Any finite flat presentation observationally equivalent to the
actual hidden weighted scanner (including its broad flow) needs at
least 2^D left holes. The observation hypothesis quantifies over
actual contexts, not just the two canonical residual pairs. A
competitor may also supply a nonnegative scalar offset. -/
theorem scanner_hidden_presentation_rank_lower_bound {J : Type} [Fintype J]
    (fresh : FreshSupply ResourceScanner.Sym) (focus : ScalarFocus)
    (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (ha : α ≠ 0) (hb : α < ∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞)
    (Q : J → GroundProbe.Pair ResourceScanner.Sym) (v : J → ℝ≥0∞) (q : ℝ≥0∞)
    (h : ∀ (L : Type) (C : L → Clause ResourceScanner.Sym)
        (c : L → ℝ≥0∞) (A : ResourceScanner.Sym → Prop),
      focus.observes (weightedExecution
        (((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
          ((scannerObject D).hide ResourceScanner.Split.selected)).union
          (EnrichedObject.embed C))
        (Sum.elim (Sum.elim (fun _ => α)
          (hiddenWeight (scannerObject D) w ResourceScanner.Split.selected)) c) A []) ↔
      focus.observes (contextualScalar .a .b Q v C c A + q)) :
    2 ^ D ≤ presentationRank leftHoles (fun j => pack (Q j)) := by
  have he : FocusEquivalent focus .a .b (scannerResidualPairs D) Q
      (scannerPublicWeights D w α) v 0 q := by
    intro L C c A
    rw [add_zero, ← scanner_hidden_canonical D w α C c A]
    exact h L C c A
  have hr := focusRank_minimal fresh (by decide : ResourceScanner.Sym.a ≠ .b)
    focus leftHoles leftHoles_variant (scannerResidualPairs D) Q
    (scannerPublicWeights D w α) v 0 q he
  obtain ⟨hfin, hgoi, hunit, _⟩ := scanner_hidden_rank_gap D w α ha hb hp hf
  cases focus with
  | finite => simpa only [hfin] using hr
  | goi => simpa only [hgoi] using hr
  | unit => simpa only [hunit] using hr

end ScannerCanonical


/-! ## The weighted operands `f_D` and `g_D` (Proposition 3.5, RES-015) give the point `u_D` of Theorem 4.25 (RES-043) -/
section ScannerOperands
open ResourceInteraction ResourceScanner ResourceScanner.Split

abbrev ScannerFIndex (D : Nat) := {f : Flow ResourceScanner.Sym // f ∈ F D}
abbrev ScannerGIndex (D : Nat) := {f : Flow ResourceScanner.Sym // f ∈ G D}

theorem scanner_F_output (D : Nat) (f : Flow ResourceScanner.Sym) (hf : f ∈ F D) :
    f.output = .p := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  have hp : g.output = .p := of_decide_eq_true (List.mem_filter.mp hg).2
  unfold splitFlow
  split <;> exact hp

theorem scanner_F_G_disjoint (D : Nat) (f : Flow ResourceScanner.Sym)
    (hf : f ∈ F D) (hg : f ∈ G D) : False := by
  have hp := scanner_F_output D f hf
  simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl <;> cases hp

def scannerOperandIndex (D : Nat) :
    ScannerFIndex D ⊕ ScannerGIndex D → SplitSource D
  | .inl f => ⟨f.val,List.mem_append_left _ f.property⟩
  | .inr g => ⟨g.val,List.mem_append_right _ g.property⟩

theorem scannerOperandIndex_injective (D : Nat) :
    Function.Injective (scannerOperandIndex D) := by
  intro i j h
  rcases i with f | g <;> rcases j with f' | g'
  · have he : f.val = f'.val := congrArg (fun x : SplitSource D => x.val) h
    have hh : f = f' := Subtype.ext he
    exact congrArg Sum.inl hh
  · have he : f.val = g'.val := congrArg (fun x : SplitSource D => x.val) h
    exact False.elim (scanner_F_G_disjoint D f.val f.property (by rw [he]; exact g'.property))
  · have he : g.val = f'.val := congrArg (fun x : SplitSource D => x.val) h
    exact False.elim (scanner_F_G_disjoint D g.val (by rw [he]; exact f'.property) g.property)
  · have he : g.val = g'.val := congrArg (fun x : SplitSource D => x.val) h
    have hh : g = g' := Subtype.ext he
    exact congrArg Sum.inr hh

theorem scannerOperandIndex_surjective (D : Nat) :
    Function.Surjective (scannerOperandIndex D) := by
  intro f
  rcases List.mem_append.mp f.property with hf | hg
  · exact ⟨Sum.inl ⟨f.val,hf⟩,Subtype.ext rfl⟩
  · exact ⟨Sum.inr ⟨f.val,hg⟩,Subtype.ext rfl⟩

noncomputable def scannerOperandEquiv (D : Nat) :
    ScannerFIndex D ⊕ ScannerGIndex D ≃ SplitSource D :=
  Equiv.ofBijective (scannerOperandIndex D)
    ⟨scannerOperandIndex_injective D,scannerOperandIndex_surjective D⟩

def scannerOperandProgramme (D : Nat) :
    ScannerFIndex D ⊕ ScannerGIndex D → Clause ResourceScanner.Sym :=
  Sum.elim (ResourceInteraction.programme Subtype.val)
    (ResourceInteraction.programme Subtype.val)

noncomputable def scannerOperandWeights (D : Nat)
    (wF : ScannerFIndex D → ℝ≥0∞) (wG : ScannerGIndex D → ℝ≥0∞) :
    SplitSource D → ℝ≥0∞ :=
  Sum.elim wF wG ∘ (scannerOperandEquiv D).symm

/-- No multiplicities are lost by passing from the disjoint operand
indices to the combined subtype. Unlike the ground-support proof,
this is exact for arbitrary nonnegative indexed weights. -/
theorem scanner_operands_scalar_exact {K : Type} (D : Nat)
    (wF : ScannerFIndex D → ℝ≥0∞) (wG : ScannerGIndex D → ℝ≥0∞)
    (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop) :
    weightedExecution (EnrichedObject.embed (Sum.elim C (scannerOperandProgramme D)))
      (Sum.elim c (Sum.elim wF wG)) A [] =
    weightedExecution (EnrichedObject.embed (Sum.elim C
      (ResourceInteraction.programme (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))))
      (Sum.elim c (scannerOperandWeights D wF wG)) A [] := by
  let e := Equiv.sumCongr (Equiv.refl K) (scannerOperandEquiv D)
  let P := Sum.elim C (scannerOperandProgramme D)
  let Q := Sum.elim C
    (ResourceInteraction.programme (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))
  let V := Sum.elim c (scannerOperandWeights D wF wG)
  have he : ∀ i, Q (e i) = P i := by
    rintro (k | (f | g)) <;> rfl
  have hw : V ∘ e = Sum.elim c (Sum.elim wF wG) := by
    funext i
    rcases i with k | j
    · rfl
    · change (Sum.elim wF wG) ((scannerOperandEquiv D).symm
        (scannerOperandEquiv D j)) = (Sum.elim wF wG) j
      rw [Equiv.symm_apply_apply]
  have h := scalar_weightedExecution_zero_extension e P Q A he e.injective V
    (fun j hj => False.elim (hj (e.surjective j)))
  rw [hw] at h
  exact h

/-- The original split operands, with independent indexed weights,
have precisely the canonical scalar output after adding the broad
flow and hiding the private interface in compatible contexts. -/
theorem scanner_operands_canonical {K : Type} (D : Nat)
    (wF : ScannerFIndex D → ℝ≥0∞) (wG : ScannerGIndex D → ℝ≥0∞)
    (α : ℝ≥0∞) (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop)
    (hA : ∀ s, ResourceScanner.Split.selected s → A s)
    (hW : ((EnrichedObject.embed (fun _ : Unit => scannerBroadClause D)).union
      (EnrichedObject.embed C)).Avoids ResourceScanner.Split.selected) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (Sum.elim (fun _ : Unit => scannerBroadClause D) C)
        (scannerOperandProgramme D)))
      (Sum.elim (Sum.elim (fun _ => α) c) (Sum.elim wF wG)) A [] =
    contextualScalar .a .b (scannerResidualPairs D)
      (scannerPublicWeights D (scannerOperandWeights D wF wG) α) C c A := by
  have he := scanner_operands_scalar_exact D wF wG
    (Sum.elim (fun _ : Unit => scannerBroadClause D) C) (Sum.elim (fun _ => α) c) A
  have hs := scanner_source_canonical D (scannerOperandWeights D wF wG) α C c A hA hW
  unfold scannerObject at hs
  rw [← EnrichedObject.embed_union,← EnrichedObject.embed_union] at hs
  exact he.trans hs

theorem scanner_operandWeights_positive_finite (D : Nat)
    (wF : ScannerFIndex D → ℝ≥0∞) (wG : ScannerGIndex D → ℝ≥0∞)
    (hpF : ∀ i, wF i ≠ 0) (hfF : ∀ i, wF i < ∞)
    (hpG : ∀ i, wG i ≠ 0) (hfG : ∀ i, wG i < ∞) :
    (∀ i, scannerOperandWeights D wF wG i ≠ 0) ∧
    (∀ i, scannerOperandWeights D wF wG i < ∞) := by
  constructor <;> intro i <;> simp only [scannerOperandWeights, Function.comp_apply]
  · cases (scannerOperandEquiv D).symm i with
    | inl f => exact hpF f
    | inr g => exact hpG g
  · cases (scannerOperandEquiv D).symm i with
    | inl f => exact hfF f
    | inr g => exact hfG g

end ScannerOperands

end QuantitativeZeta
end Contraction
