import TranscendentalSyntaxMathlib.Lists.Observation.Zeta
import TranscendentalSyntaxMathlib.Lists.Observation.NormalForms
import TranscendentalSyntax.Ground.PairBasis
import TranscendentalSyntaxMathlib.Lists.Cycles.ReverseProbes.ProbeSeries

/-!
# Scalar foci and intrinsic presentation rank

Classify contextual scalar tests, and minimise finite presentation rank
using the weighted normal form and support saturation.
-/
namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax GroundBasis GroundSemantics
open scoped BigOperators ENNReal NNReal
universe v w
variable {Symbol : Type v} {M : Type w}

/-! ## Scalar observations at F_fin, F_GoI, and F_1 below one

Paper IV (Resources) at e2082f50, Theorem 4.12, *Transport* (RES-030),
against clause contexts: at F_fin, at F_GoI, and at F_1 for offsets below
one. The complete classification at F_1 is the next section. The source
empty-clause contribution is additive, even for an arbitrary clause
context.
-/

section Focus
universe u
variable {I J K : Type u} [DecidableEq Symbol]

noncomputable def contextualScalar (a b : Symbol)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) : ℝ≥0∞ :=
  weightedExecution
    (Programme.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
    (Sum.elim w c) A []

/-- Source scalars do not interact with any context, and their
total contribution is exactly their extended nonnegative sum. -/
theorem contextualScalar_with_offset {L : Type u}
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop)
    (d : L → ℝ≥0∞) :
    weightedExecution
      (Programme.embed (Sum.elim
        (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C)
        (QuantitativeCycle.EmptyProgramme L Symbol)))
      (Sum.elim (Sum.elim w c) d) A [] =
      contextualScalar a b P w C c A + ∑' l, d l := by
  have h₁ : ∀ i l, Item.literal l ∈
      Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C i →
      ¬ False := fun _ _ _ => id
  have h₂ : ∀ j l, Item.literal l ∈ QuantitativeCycle.EmptyProgramme L Symbol j →
      ¬ A l.symbol := by
    intro j l h
    cases h
  have hA : (fun z => A z ∨ False) = A := by
    funext z
    exact or_false _
  rw [← hA,QuantitativeCycle.weightedExecution_embed_disjoint_union h₁ h₂,
    QuantitativeCycle.weightedExecution_empty]
  rw [hA]
  rfl

/-- An ordinary one-clause context realizes the reverse probe,
with no multiplicity change: its index sum is bijective to Option I. -/
theorem contextualScalar_reverse_probe
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (s t : Term Symbol) (q : ℝ≥0∞) :
    contextualScalar a b P w
      (fun _ : PUnit.{u+1} => GroundProbe.flowClause b a t s) (fun _ => q)
      (TranscendentalSyntax.QuantitativeCycle.probeSelection a b) =
    weightedExecution (Programme.embed (QuantitativeCycle.ProbeProgramme a b P s t))
      (fun i => i.elim q w)
      (TranscendentalSyntax.QuantitativeCycle.probeSelection a b) [] := by
  let e : I ⊕ PUnit.{u+1} → Option I := Sum.elim some (fun _ => none)
  have hi : Function.Injective e := by
    intro x y h
    rcases x with i | k <;> rcases y with j | l
    · have h' : some i = some j := h
      exact congrArg Sum.inl (Option.some.inj h')
    · change some i = none at h
      cases h
    · change none = some j at h
      cases h
    · cases k
      cases l
      rfl
  have hs : Function.Surjective e := by
    intro x
    cases x with
    | none => exact ⟨Sum.inr PUnit.unit,rfl⟩
    | some i => exact ⟨Sum.inl i,rfl⟩
  let F : I ⊕ PUnit.{u+1} → Clause Symbol :=
    Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2)
      (fun _ => GroundProbe.flowClause b a t s)
  let G := QuantitativeCycle.ProbeProgramme a b P s t
  let W : Option I → ℝ≥0∞ := fun i => i.elim q w
  have he : ∀ x, G (e x) = F x := by intro x; cases x <;> rfl
  have hw : W ∘ e = Sum.elim w (fun _ : PUnit.{u+1} => q) := by
    funext x
    cases x <;> rfl
  have hz : ∀ x ∉ Set.range e, W x = 0 :=
    fun x hx => False.elim (hx (hs x))
  have h := scalar_weightedExecution_zero_extension e F G
    (TranscendentalSyntax.QuantitativeCycle.probeSelection a b) he hi W hz
  rw [hw] at h
  exact h

/-- Finiteness of an actual reverse-probe test with finite scalar
offset depends only on the matching coefficient sum. -/
theorem offsetProbeFinite_contextual
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (c : K → ℝ≥0∞) (s t : Term Symbol) (q : ℚ) :
    OffsetProbeFinite a b P w c s t q ↔
      contextualScalar a b P w
        (fun _ : PUnit.{u+1} => GroundProbe.flowClause b a t s)
        (fun _ => ENNReal.ofReal (q : ℝ))
        (TranscendentalSyntax.QuantitativeCycle.probeSelection a b) + (∑' k, c k) < ∞ := by
  unfold OffsetProbeFinite
  have h₁ : ∀ i l, Item.literal l ∈ QuantitativeCycle.ProbeProgramme a b P s t i →
      ¬ False := fun _ _ _ => id
  have h₂ : ∀ j l, Item.literal l ∈ QuantitativeCycle.EmptyProgramme K Symbol j →
      ¬ TranscendentalSyntax.QuantitativeCycle.probeSelection a b l.symbol := by
    intro j l h
    cases h
  rw [QuantitativeCycle.weightedExecution_embed_disjoint_union h₁ h₂,
    QuantitativeCycle.weightedExecution_empty,contextualScalar_reverse_probe]

/-- First focus classification: for finite offsets, all arbitrary
contextual finiteness tests agree iff the canonical normal forms
agree. Tests may have infinite support and arbitrary clause arity.
The empty-clause offsets are the actual scalar contributions by
contextualScalar_with_offset. -/
theorem finite_focus_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (p q : ℝ≥0∞) (hp : p < ∞) (hq : q < ∞) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + p < ∞ ↔
       contextualScalar a b Q v C c A + q < ∞)) ↔
    (∀ s, indexedNormal (fun i => pack (P i)) w s =
      indexedNormal (fun j => pack (Q j)) v s) := by
  constructor
  · intro h
    let cp : PUnit.{u+1} → ℝ≥0∞ := fun _ => p
    let cq : PUnit.{u+1} → ℝ≥0∞ := fun _ => q
    have hcp : (∑' k, cp k) = p := by rw [tsum_fintype]; simp [cp]
    have hcq : (∑' k, cq k) = q := by rw [tsum_fintype]; simp [cq]
    apply (offset_probe_normal_iff fresh hne P Q w v cp cq
      (by rwa [hcp]) (by rwa [hcq])).mp
    intro s t _ _ r _
    rw [offsetProbeFinite_contextual,offsetProbeFinite_contextual,hcp,hcq]
    exact h PUnit
      (fun _ => GroundProbe.flowClause b a t s)
      (fun _ => ENNReal.ofReal (r : ℝ))
      (TranscendentalSyntax.QuantitativeCycle.probeSelection a b)
  · intro h K C c A
    have he := contextual_normal_adequacy a b P Q w v h C c A
    unfold contextualScalar
    rw [he,ENNReal.add_lt_top,ENNReal.add_lt_top]
    exact and_congr_right (fun _ => iff_of_true hp hq)


/-- The no-selection forward family has no scalar interaction:
its nonempty clauses have occurrences, but no link is selectable. -/
theorem forward_scalar_false (a b : Symbol) (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) :
    weightedExecution
      (Programme.embed (fun i => GroundProbe.flowClause a b (P i).1 (P i).2))
      w (fun _ => False) [] = 0 := by
  let F : I → Clause Symbol := fun i => GroundProbe.flowClause a b (P i).1 (P i).2
  change (∑' c : ScalarClass F (fun _ => False),
    groupoidWeight w (scalarRep F _ c)) = 0
  apply tsum_eq_zero_iff.2
  intro c
  let δ := scalarRep F (fun _ => False) c
  have ha := Programme.accepted_embed.mp
    (ProgrammeExecution.rep_accepted (Programme.embed F) (fun _ => False) c.val)
  have hr := Programme.residual_embed_values (P := F) δ
  rw [scalarRep_nil F (fun _ => False) c] at hr
  have hn : δ.resolvent F = [] := by simpa [LabelledClause.values] using hr.symm
  have hlinks : δ.links = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    obtain ⟨x,y,_,_,hf,_⟩ := ha.admissible.complementary l hl
    exact hf
  have hlen : 0 < δ.instances.length := List.length_pos_iff.mpr ha.admissible.nonempty
  let i := δ.instances[0]
  have hi : δ.instances[0]? = some i := List.getElem?_eq_getElem hlen
  have ho : (⟨0,0⟩ : Occurrence) ∈ δ.occurrences F := by
    apply Interaction.mem_occurrences_of_item_eq_some
    apply Interaction.item_eq_some.mpr
    exact ⟨i,hi,rfl⟩
  have hh := resolvent_nil_iff_all_linked.mp hn _ ho
  simp [Interaction.endpoints,hlinks] at hh

/-- An arbitrary scalar-only test is realized by a single empty
clause. This separates source scalar regimes. -/
theorem contextualScalar_scalar_test (a b : Symbol)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞) (d : ℝ≥0∞) :
    contextualScalar a b P w
      (QuantitativeCycle.EmptyProgramme PUnit.{u+1} Symbol) (fun _ => d)
      (fun _ => False) = d := by
  unfold contextualScalar
  have h₁ : ∀ i l, Item.literal l ∈ GroundProbe.flowClause a b (P i).1 (P i).2 →
      ¬ False := fun _ _ _ => id
  have h₂ : ∀ j l, Item.literal l ∈ QuantitativeCycle.EmptyProgramme PUnit.{u+1} Symbol j →
      ¬ False := fun _ _ _ => id
  have hA : (fun _ : Symbol => False ∨ False) = (fun _ => False) := by
    funext z
    exact or_false _
  rw [← hA,QuantitativeCycle.weightedExecution_embed_disjoint_union h₁ h₂,
    forward_scalar_false,QuantitativeCycle.weightedExecution_empty,zero_add,tsum_fintype]
  simp

/-- Append a scalar-only test to an arbitrary context, respecting
the actual sum-indexed source family and groupoid weights. -/
theorem contextualScalar_supplement
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) (d : ℝ≥0∞) :
    contextualScalar a b P w
      (Sum.elim C (QuantitativeCycle.EmptyProgramme PUnit.{u+1} Symbol))
      (Sum.elim c (fun _ => d)) A =
      contextualScalar a b P w C c A + d := by
  let D := QuantitativeCycle.EmptyProgramme PUnit.{u+1} Symbol
  let F : I → Clause Symbol := fun i => GroundProbe.flowClause a b (P i).1 (P i).2
  let e : (I ⊕ K) ⊕ PUnit.{u+1} ≃ I ⊕ (K ⊕ PUnit.{u+1}) := Equiv.sumAssoc _ _ _
  let V : I ⊕ (K ⊕ PUnit.{u+1}) → ℝ≥0∞ := Sum.elim w (Sum.elim c (fun _ => d))
  have he : ∀ x, Sum.elim F (Sum.elim C D) (e x) = Sum.elim (Sum.elim F C) D x := by
    rintro ((i | k) | l) <;> rfl
  have hv : V ∘ e = Sum.elim (Sum.elim w c) (fun _ => d) := by
    funext x
    rcases x with (i | k) | l <;> rfl
  have hz : ∀ x ∉ Set.range e, V x = 0 := fun x hx => False.elim (hx (e.surjective x))
  have h := scalar_weightedExecution_zero_extension e
    (Sum.elim (Sum.elim F C) D) (Sum.elim F (Sum.elim C D)) A he e.injective V hz
  rw [hv,contextualScalar_with_offset a b P w C c A] at h
  rw [tsum_fintype] at h
  simpa [contextualScalar,F,D,V] using h.symm

/-- Finiteness classification including the saturated infinite
source offset. -/
theorem finite_focus_all_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + p < ∞ ↔
       contextualScalar a b Q v C c A + q < ∞)) ↔
    (p = ∞ ∧ q = ∞) ∨ (p < ∞ ∧ q < ∞ ∧
      ∀ s, indexedNormal (fun i => pack (P i)) w s =
        indexedNormal (fun j => pack (Q j)) v s) := by
  constructor
  · intro h
    have hfin : p < ∞ ↔ q < ∞ := by
      have ht := h PUnit (QuantitativeCycle.EmptyProgramme PUnit Symbol)
        (fun _ => 0) (fun _ => False)
      rw [contextualScalar_scalar_test,contextualScalar_scalar_test,zero_add,zero_add] at ht
      exact ht
    by_cases hp : p = ∞
    · left
      refine ⟨hp,?_⟩
      by_contra hq
      exact (not_lt_of_ge (le_of_eq hp.symm)) (hfin.mpr (lt_top_iff_ne_top.mpr hq))
    · right
      have hp' := lt_top_iff_ne_top.mpr hp
      have hq' := hfin.mp hp'
      exact ⟨hp',hq',(finite_focus_iff fresh hne P Q w v p q hp' hq').mp h⟩
  · rintro (⟨rfl,rfl⟩ | ⟨hp,hq,h⟩)
    · intro K C c A
      simp
    · exact (finite_focus_iff fresh hne P Q w v p q hp hq).mpr h

/-- GoI tests are strictly positive finite scalar measurements.
A unit scalar supplement makes positivity automatic, reducing
necessity of the quantitative invariant to the finiteness focus. -/
theorem goi_focus_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      ((0 < contextualScalar a b P w C c A + p ∧ contextualScalar a b P w C c A + p < ∞) ↔
       (0 < contextualScalar a b Q v C c A + q ∧ contextualScalar a b Q v C c A + q < ∞))) ↔
    (p = ∞ ∧ q = ∞) ∨ (p < ∞ ∧ q < ∞ ∧ (p = 0 ↔ q = 0) ∧
      ∀ s, indexedNormal (fun i => pack (P i)) w s =
        indexedNormal (fun j => pack (Q j)) v s) := by
  constructor
  · intro h
    have hf : ∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
        (contextualScalar a b P w C c A + p < ∞ ↔
         contextualScalar a b Q v C c A + q < ∞) := by
      intro K C c A
      have ht := h (K ⊕ PUnit.{u+1})
        (Sum.elim C (QuantitativeCycle.EmptyProgramme PUnit Symbol))
        (Sum.elim c (fun _ => 1)) A
      rw [contextualScalar_supplement,contextualScalar_supplement] at ht
      have hpos (x y : ℝ≥0∞) : 0 < x + 1 + y :=
        pos_iff_ne_zero.mpr (by simp [add_eq_zero])
      simp only [hpos,true_and,ENNReal.add_lt_top,ENNReal.one_lt_top,and_true] at ht ⊢
      exact ht
    rcases (finite_focus_all_iff fresh hne P Q w v p q).mp hf with htop | ⟨hp,hq,hn⟩
    · exact Or.inl htop
    · right
      refine ⟨hp,hq,?_,hn⟩
      have ht := h PUnit (QuantitativeCycle.EmptyProgramme PUnit Symbol)
        (fun _ => 0) (fun _ => False)
      rw [contextualScalar_scalar_test,contextualScalar_scalar_test,zero_add,zero_add] at ht
      simp only [hp,hq,and_true] at ht
      simpa only [pos_iff_ne_zero,not_iff_not] using ht
  · rintro (⟨rfl,rfl⟩ | ⟨hp,hq,hz,hn⟩)
    · intro K C c A
      simp
    · intro K C c A
      have he := contextual_normal_adequacy a b P Q w v hn C c A
      unfold contextualScalar
      rw [he]
      have hzero (x y : ℝ≥0∞) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
        constructor
        · intro h
          exact ⟨le_antisymm (h ▸ le_self_add) zero_le,
            le_antisymm (h ▸ le_add_self) zero_le⟩
        · rintro ⟨rfl,rfl⟩
          simp
      simp only [ENNReal.add_lt_top,hp,hq,and_true,pos_iff_ne_zero]
      exact and_congr (not_congr ((hzero _ _).trans
        ((and_congr_right fun _ => hz).trans (hzero _ _).symm))) Iff.rfl


/-- Strict increase of the cycle measurement from any subcritical
argument, including comparison with an infinite argument. -/
theorem logSeries_strict_below_one {x y : ℝ≥0∞}
    (hx : x < 1) (hxy : x < y) :
    QuantitativeCycle.logSeries x < QuantitativeCycle.logSeries y := by
  have hf := (QuantitativeCycle.logSeries_finite_iff x).mpr hx
  unfold QuantitativeCycle.logSeries at hf ⊢
  apply ENNReal.tsum_lt_tsum (i := 0) hf.ne
    (fun n => ENNReal.div_le_div_right (pow_le_pow_left hxy.le _) _)
  simpa using hxy

/-- Every positive finite scalar budget has a positive subcritical
log-series argument attaining it. -/
theorem logSeries_attains {r : ℝ≥0∞} (hr : 0 < r) (hf : r < ∞) :
    ∃ z : ℝ≥0∞, 0 < z ∧ z < 1 ∧ QuantitativeCycle.logSeries z = r := by
  have hreal : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hf.ne
  let z := ENNReal.ofReal (1 - Real.exp (-r.toReal))
  have hexp : Real.exp (-r.toReal) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < 1 - Real.exp (-r.toReal) := sub_pos.mpr hexp
  have hz : z < 1 := ENNReal.ofReal_lt_one.mpr (by
    have h := Real.exp_pos (-r.toReal)
    linarith)
  refine ⟨z,ENNReal.ofReal_pos.mpr hpos,hz,?_⟩
  rw [QuantitativeCycle.logSeries_lt_one hz]
  change ENNReal.ofReal (-Real.log (1 - (ENNReal.ofReal
    (1 - Real.exp (-r.toReal))).toReal)) = r
  rw [ENNReal.toReal_ofReal hpos.le]
  have he : 1 - (1 - Real.exp (-r.toReal)) = Real.exp (-r.toReal) := by ring
  rw [he,Real.log_exp,neg_neg,ENNReal.ofReal_toReal hf.ne]

/-- Different matching coefficients are separated below saturation
by a finite positive probe weight and a nonnegative scalar
supplement. The supplement need not be rational. -/
theorem unit_probe_separates {p x y : ℝ≥0∞} (hp : p < 1) (hxy : x < y) :
    ∃ q d : ℝ≥0∞, 0 < q ∧ q < ∞ ∧
      QuantitativeCycle.logSeries (q*x) + d + p = 1 ∧
      QuantitativeCycle.logSeries (q*y) + d + p ≠ 1 := by
  have hx : x < ∞ := hxy.trans_le le_top
  have hr : 0 < 1 - p := tsub_pos_of_lt hp
  have hrf : 1 - p < ∞ := (tsub_le_self : 1 - p ≤ 1).trans_lt ENNReal.one_lt_top
  obtain ⟨z,hz,hz1,he⟩ := logSeries_attains hr hrf
  let q := z / (x+1)
  have hxn : x+1 ≠ 0 := by simp
  have hxf : x+1 ≠ ∞ := (ENNReal.add_lt_top.mpr ⟨hx,ENNReal.one_lt_top⟩).ne
  have hq : 0 < q := ENNReal.div_pos hz.ne' hxf
  have hqf : q < ∞ := ENNReal.div_lt_top (hz1.trans ENNReal.one_lt_top).ne hxn
  have hsmall : q*x < z := by
    calc q*x < q*(x+1) := ENNReal.mul_lt_mul_right hq.ne' hqf.ne
          (by simpa using ENNReal.add_lt_add_left hx.ne zero_lt_one)
      _ = z := ENNReal.div_mul_cancel hxn hxf
  have hlt := logSeries_strict_below_one (hsmall.trans hz1) hsmall
  rw [he] at hlt
  have hbudget : QuantitativeCycle.logSeries (q*x) + p < 1 :=
    calc
      _ < (1-p)+p := ENNReal.add_lt_add_right (ne_top_of_lt (hp.trans ENNReal.one_lt_top)) hlt
      _ = 1 := tsub_add_cancel_of_le hp.le
  let d := 1 - (QuantitativeCycle.logSeries (q*x) + p)
  have hd : d + (QuantitativeCycle.logSeries (q*x) + p) = 1 :=
    tsub_add_cancel_of_le hbudget.le
  have heq : QuantitativeCycle.logSeries (q*x) + d + p = 1 := by
    simpa only [add_assoc,add_left_comm,add_comm] using hd
  have hstrict := logSeries_strict_below_one (hsmall.trans hz1)
    (ENNReal.mul_lt_mul_right hq.ne' hqf.ne hxy)
  have hdf : d ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hpf : p ≠ ∞ := ne_top_of_lt (hp.trans ENNReal.one_lt_top)
  refine ⟨q,d,hq,hqf,heq,?_⟩
  have h := ENNReal.add_lt_add_right hpf (ENNReal.add_lt_add_right hdf hstrict)
  rw [heq] at h
  exact ne_of_gt h

/-- Scalar-only tests recover the exact source offset unless both
programmes are above unit saturation. -/
theorem unit_focus_offsets
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞)
    (h : ∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + p = 1 ↔
       contextualScalar a b Q v C c A + q = 1)) :
    (1 < p ∧ 1 < q) ∨ (p = q ∧ p ≤ 1) := by
  have ht (d : ℝ≥0∞) : d+p = 1 ↔ d+q = 1 := by
    have H := h PUnit (QuantitativeCycle.EmptyProgramme PUnit Symbol)
      (fun _ => d) (fun _ => False)
    rw [contextualScalar_scalar_test,contextualScalar_scalar_test] at H
    exact H
  by_cases hp : p ≤ 1
  · right
    have he : (1-p)+p = 1 := tsub_add_cancel_of_le hp
    have he' := (ht (1-p)).mp he
    have hf : 1-p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    exact ⟨(ENNReal.add_right_inj hf).mp (he.trans he'.symm),hp⟩
  · left
    refine ⟨lt_of_not_ge hp,?_⟩
    by_contra hn
    have hq : q ≤ 1 := le_of_not_gt hn
    have he : (1-q)+q = 1 := tsub_add_cancel_of_le hq
    have he' := (ht (1-q)).mpr he
    exact hp (he' ▸ le_add_self)

/-- At common offsets strictly below one, equality of all unit
tests recovers all matching coefficients and hence the existing
canonical normal form. -/
theorem unit_focus_below_one_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p : ℝ≥0∞) (hp : p < 1) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + p = 1 ↔
       contextualScalar a b Q v C c A + p = 1)) ↔
    (∀ s, indexedNormal (fun i => pack (P i)) w s =
      indexedNormal (fun j => pack (Q j)) v s) := by
  classical
  constructor
  · intro h
    apply (indexed_normal_iff fresh _ _ w v).mp
    intro z hz
    cases z with
    | var n =>
      rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
        indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
    | symbol z =>
      rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
        indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
    | pair s t =>
      have hg := (pack_ground s t).mp hz
      let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching P s t) :=
        Fintype.ofFinite _
      let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching Q s t) :=
        Fintype.ofFinite _
      rw [indexedZeta_pair,indexedZeta_pair]
      let x := ∑ i : TranscendentalSyntax.QuantitativeCycle.Matching P s t, w i.val
      let y := ∑ j : TranscendentalSyntax.QuantitativeCycle.Matching Q s t, v j.val
      have H (q d : ℝ≥0∞) :
          (QuantitativeCycle.logSeries (q*x) + d + p = 1 ↔
           QuantitativeCycle.logSeries (q*y) + d + p = 1) := by
        let C : PUnit.{u+1} → Clause Symbol := fun _ => GroundProbe.flowClause b a t s
        let A := TranscendentalSyntax.QuantitativeCycle.probeSelection a b
        have ht := h (PUnit.{u+1} ⊕ PUnit.{u+1})
          (Sum.elim C (QuantitativeCycle.EmptyProgramme PUnit Symbol))
          (Sum.elim (fun _ => q) (fun _ => d)) A
        rw [contextualScalar_supplement,contextualScalar_supplement] at ht
        unfold C A at ht
        rw [contextualScalar_reverse_probe,contextualScalar_reverse_probe,
          QuantitativeCycle.weightedExecution_probe_scalar,
          QuantitativeCycle.weightedExecution_probe_scalar,
          QuantitativeCycle.scalarSum_eq_series hne hg.1 hg.2,
          QuantitativeCycle.scalarSum_eq_series hne hg.1 hg.2] at ht
        exact ht
      rcases lt_trichotomy x y with hxy | he | hyx
      · obtain ⟨q,d,_,_,h₁,h₂⟩ := unit_probe_separates hp hxy
        exact False.elim (h₂ ((H q d).mp h₁))
      · exact he
      · obtain ⟨q,d,_,_,h₁,h₂⟩ := unit_probe_separates hp hyx
        exact False.elim (h₂ ((H q d).mpr h₁))
  · intro h K C c A
    unfold contextualScalar
    rw [contextual_normal_adequacy a b P Q w v h C c A]


/-! ## Unit saturation via support inflation

Replace every nonzero forward weight by infinity, leaving the
context unchanged. This preserves exactly the zero measurement
predicate. The inflated ground zeta transform records only support,
so the existing quantitative adequacy theorem can be reused.
-/

noncomputable def supportInflate (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = 0 then 0 else ∞

theorem supportInflate_zero_iff (x : ℝ≥0∞) :
    supportInflate x = 0 ↔ x = 0 := by
  by_cases h : x = 0 <;> simp [supportInflate,h]

/-- The zero observation only depends on which individual source
weights are zero. Infinite values cause no exception. -/
theorem scalar_zero_of_weight_support
    {H : Type u} (F : H → Clause Symbol) (w v : H → ℝ≥0∞)
    (h : ∀ i, w i = 0 ↔ v i = 0) (A : Symbol → Prop) :
    weightedExecution (Programme.embed F) w A [] = 0 ↔
      weightedExecution (Programme.embed F) v A [] = 0 := by
  change (∑' k : ScalarClass F A, groupoidWeight w (scalarRep F A k)) = 0 ↔
    (∑' k : ScalarClass F A, groupoidWeight v (scalarRep F A k)) = 0
  rw [tsum_eq_zero_iff,tsum_eq_zero_iff]
  apply forall_congr'
  intro k
  let δ := scalarRep F A k
  have hprod : interactionWeight w δ ≠ 0 ↔ interactionWeight v δ ≠ 0 := by
    unfold interactionWeight
    rw [list_weight_ne_zero,list_weight_ne_zero]
    exact forall_congr' fun i => forall_congr' fun _ => not_congr (h i)
  change groupoidWeight w δ = 0 ↔ groupoidWeight v δ = 0
  apply not_iff_not.mp
  change groupoidWeight w δ ≠ 0 ↔ groupoidWeight v δ ≠ 0
  unfold groupoidWeight
  exact ENNReal.div_ne_zero.trans
    ((and_congr hprod Iff.rfl).trans ENNReal.div_ne_zero.symm)

omit [DecidableEq Symbol] in
theorem indexedZeta_inflate [Fintype I] (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) :
    indexedZeta P (supportInflate ∘ w) s = supportInflate (indexedZeta P w s) := by
  classical
  unfold indexedZeta
  let F := Finset.univ.filter (fun i => Instance s (P i))
  change (∑ i ∈ F, supportInflate (w i)) = supportInflate (∑ i ∈ F,w i)
  by_cases h : (∑ i ∈ F,w i) = 0
  · rw [h]
    have hz : ∀ i ∈ F, w i = 0 := by
      intro i hi
      have hl : w i ≤ ∑ j ∈ F,w j := Finset.single_le_sum (fun j _ => zero_le) hi
      rw [h] at hl
      exact le_antisymm hl zero_le
    have H : (∑ i ∈ F,supportInflate (w i)) = 0 :=
      Finset.sum_eq_zero fun i hi => (supportInflate_zero_iff _).mpr (hz i hi)
    rw [H]
    simp [supportInflate]
  · have he : ∃ i ∈ F, w i ≠ 0 := by
      by_contra hn
      apply h
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hwi
      exact hn ⟨i,hi,hwi⟩
    obtain ⟨i,hi,hwi⟩ := he
    rw [show supportInflate (∑ i ∈ F,w i) = ∞ from by simp [supportInflate,h]]
    exact ENNReal.sum_eq_top.mpr ⟨i,hi,by simp [supportInflate,hwi]⟩

/-- Qualitative ground support determines whether the actual
contextual scalar is zero, even for arbitrary clause contexts. -/
theorem contextual_zero_of_ground_support [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol)
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, GroundTerm s →
      (indexedZeta (fun i => pack (P i)) w s = 0 ↔
       indexedZeta (fun j => pack (Q j)) v s = 0))
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) :
    contextualScalar a b P w C c A = 0 ↔ contextualScalar a b Q v C c A = 0 := by
  have hn : ∀ s, indexedNormal (fun i => pack (P i)) (supportInflate ∘ w) s =
      indexedNormal (fun j => pack (Q j)) (supportInflate ∘ v) s := by
    apply (indexed_normal_iff fresh _ _ _ _).mp
    intro s hs
    rw [indexedZeta_inflate,indexedZeta_inflate]
    by_cases hz : indexedZeta (fun i => pack (P i)) w s = 0
    · have hz' := (h s hs).mp hz
      simp [supportInflate,hz,hz']
    · have hz' : indexedZeta (fun j => pack (Q j)) v s ≠ 0 := fun he => hz ((h s hs).mpr he)
      simp [supportInflate,hz,hz']
  have he := contextual_normal_adequacy a b P Q (supportInflate ∘ w)
    (supportInflate ∘ v) hn C c A
  unfold contextualScalar
  have hP := scalar_zero_of_weight_support
    (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C)
    (Sum.elim w c) (Sum.elim (supportInflate ∘ w) c) (by
      intro i
      cases i with
      | inl i => exact (supportInflate_zero_iff (w i)).symm
      | inr k => rfl) A
  have hQ := scalar_zero_of_weight_support
    (Sum.elim (fun j => GroundProbe.flowClause a b (Q j).1 (Q j).2) C)
    (Sum.elim v c) (Sum.elim (supportInflate ∘ v) c) (by
      intro j
      cases j with
      | inl j => exact (supportInflate_zero_iff (v j)).symm
      | inr k => rfl) A
  rw [he] at hP
  exact hP.trans hQ.symm

theorem logSeries_zero_iff (x : ℝ≥0∞) :
    QuantitativeCycle.logSeries x = 0 ↔ x = 0 := by
  unfold QuantitativeCycle.logSeries
  constructor
  · intro h
    have H := (tsum_eq_zero_iff.mp h) 0
    simpa using H
  · rintro rfl
    apply tsum_eq_zero_iff.mpr
    intro n
    simp

theorem add_one_eq_one_iff (x : ℝ≥0∞) : x + 1 = 1 ↔ x = 0 := by
  simpa only [zero_add] using
    (ENNReal.add_left_inj (a := (1 : ℝ≥0∞)) (b := x) (c := 0) ENNReal.one_ne_top)

/-- At source offset exactly one, the complete observational
invariant is qualitative ground support, not the weighted normal
form. Necessity uses a unit-weight reverse probe. -/
theorem unit_focus_at_one_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + 1 = 1 ↔
       contextualScalar a b Q v C c A + 1 = 1)) ↔
    (∀ s, GroundTerm s →
      (indexedZeta (fun i => pack (P i)) w s = 0 ↔
       indexedZeta (fun j => pack (Q j)) v s = 0)) := by
  classical
  constructor
  · intro h z hz
    cases z with
    | var n =>
      rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
        indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
    | symbol z =>
      rw [indexedZeta_nonpair P w _ (by intro s t h; cases h),
        indexedZeta_nonpair Q v _ (by intro s t h; cases h)]
    | pair s t =>
      have hg := (pack_ground s t).mp hz
      let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching P s t) :=
        Fintype.ofFinite _
      let : Fintype (TranscendentalSyntax.QuantitativeCycle.Matching Q s t) :=
        Fintype.ofFinite _
      have ht := h PUnit (fun _ => GroundProbe.flowClause b a t s)
        (fun _ => 1) (TranscendentalSyntax.QuantitativeCycle.probeSelection a b)
      rw [contextualScalar_reverse_probe,contextualScalar_reverse_probe,
        QuantitativeCycle.weightedExecution_probe_scalar,
        QuantitativeCycle.weightedExecution_probe_scalar,
        QuantitativeCycle.scalarSum_eq_series hne hg.1 hg.2,
        QuantitativeCycle.scalarSum_eq_series hne hg.1 hg.2] at ht
      simp only [one_mul,add_one_eq_one_iff,logSeries_zero_iff] at ht
      rw [indexedZeta_pair,indexedZeta_pair]
      exact ht
  · intro h K C c A
    rw [add_one_eq_one_iff,add_one_eq_one_iff]
    exact contextual_zero_of_ground_support fresh a b P Q w v h C c A


/-- Complete exact-unit classification, including both saturation
and collapse. The support observation at one is the vanishing
predicate of the ground pair coefficients. -/
theorem unit_focus_all_iff [Fintype I] [Fintype J]
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞) :
    (∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
      (contextualScalar a b P w C c A + p = 1 ↔
       contextualScalar a b Q v C c A + q = 1)) ↔
    (1 < p ∧ 1 < q) ∨
    (p = q ∧ p < 1 ∧ ∀ s, indexedNormal (fun i => pack (P i)) w s =
      indexedNormal (fun j => pack (Q j)) v s) ∨
    (p = 1 ∧ q = 1 ∧ ∀ s, GroundTerm s →
      (indexedZeta (fun i => pack (P i)) w s = 0 ↔
       indexedZeta (fun j => pack (Q j)) v s = 0)) := by
  constructor
  · intro h
    rcases unit_focus_offsets a b P Q w v p q h with ht | ⟨he,hp⟩
    · exact Or.inl ht
    · subst q
      rcases lt_or_eq_of_le hp with hlt | he
      · exact Or.inr (Or.inl ⟨rfl,hlt,
          (unit_focus_below_one_iff fresh hne P Q w v p hlt).mp h⟩)
      · subst p
        exact Or.inr (Or.inr ⟨rfl,rfl,(unit_focus_at_one_iff fresh hne P Q w v).mp h⟩)
  · rintro (⟨hp,hq⟩ | ⟨rfl,hp,h⟩ | ⟨rfl,rfl,h⟩)
    · intro K C c A
      constructor
      · intro he
        exact False.elim ((not_le_of_gt hp) (he ▸ le_add_self))
      · intro he
        exact False.elim ((not_le_of_gt hq) (he ▸ le_add_self))
    · exact (unit_focus_below_one_iff fresh hne P Q w v p hp).mpr h
    · exact (unit_focus_at_one_iff fresh hne P Q w v).mpr h

end Focus


/-! ## Least rank of a finite flat point
(Theorem 4.53(1)–(2), RES-041; Theorem 4.8(1), (3) and (4), RES-026)

Rank uses the maximum of a variant-invariant resource measure.
The nonzero canonical representatives are necessary in every
equivalent finite presentation and suffice to present the same
ground coefficient function.
-/
section IntrinsicRank
universe u u'
variable {I : Type u} {J : Type u'} [Fintype I] [Fintype J]

noncomputable def normalSupport (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    Finset (Term Symbol) := by
  classical
  exact (representativeSupport P).filter (fun s => indexedNormal P w s ≠ 0)

theorem mem_normalSupport (P : I → Term Symbol) (w : I → ℝ≥0∞) (s : Term Symbol) :
    s ∈ normalSupport P w ↔ s ∈ representativeSupport P ∧ indexedNormal P w s ≠ 0 := by
  classical
  unfold normalSupport
  exact Finset.mem_filter

/-- Rank of a flat indexed presentation, including every listed
pattern. The normal support removes zero entries before measuring. -/
noncomputable def presentationRank (measure : Term Symbol → Nat) (P : I → Term Symbol) : Nat :=
  Finset.univ.sup (fun i => measure (P i))

noncomputable def normalRank (measure : Term Symbol → Nat) (P : I → Term Symbol)
    (w : I → ℝ≥0∞) : Nat :=
  (normalSupport P w).sup measure

/-- Every retained variant must occur in any presentation with
the same canonical coefficient function. -/
theorem normal_variant_required
    (P : I → Term Symbol) (Q : J → Term Symbol) (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, indexedNormal P w s = indexedNormal Q v s)
    {s : Term Symbol} (hs : s ∈ normalSupport P w) :
    ∃ j, Variant s (Q j) := by
  have hn := (mem_normalSupport P w s).mp hs
  have hmem : representative s ∈ representativeSupport Q := by
    by_contra hm
    exact hn.2 ((h s).trans (indexedNormal_absent Q v s hm))
  obtain ⟨j,hj⟩ := representativeSupport_witness Q _ hmem
  exact ⟨j,(representative_eq_iff _ _).mp hj.symm⟩

theorem normalRank_minimal
    (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (Q : J → Term Symbol) (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, indexedNormal P w s = indexedNormal Q v s) :
    normalRank measure P w ≤ presentationRank measure Q := by
  apply Finset.sup_le
  intro s hs
  obtain ⟨j,hj⟩ := normal_variant_required P Q w v h hs
  rw [hinv s (Q j) hj]
  exact Finset.le_sup (f := fun j => measure (Q j)) (Finset.mem_univ j)

/-- Select an original source pattern rather than renaming it.
This preserves any pointwise source-side restriction, including
balanced linearity, without an extra invariance assumption. -/
noncomputable def normalSource (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : ↥(normalSupport P w)) : I :=
  Classical.choose (representativeSupport_witness P s.val
    ((mem_normalSupport P w s.val).mp s.property).1)

theorem normalSource_rep (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : ↥(normalSupport P w)) :
    representative (P (normalSource P w s)) = s.val :=
  Classical.choose_spec (representativeSupport_witness P s.val
    ((mem_normalSupport P w s.val).mp s.property).1)

theorem normalSource_variant (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : ↥(normalSupport P w)) :
    Variant (P (normalSource P w s)) s.val := by
  apply (representative_eq_iff _ _).mp
  rw [normalSource_rep,representativeSupport_fixed P s.val
    ((mem_normalSupport P w s.val).mp s.property).1]

/-- The nonzero normal support itself presents the same zeta
function, not merely the same ground zero predicate. -/
theorem indexedZeta_normalSupport (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (x : Term Symbol) :
    indexedZeta (fun s : ↥(normalSupport P w) => P (normalSource P w s))
      (fun s => indexedNormal P w s.val) x = indexedZeta P w x := by
  classical
  let T := representativeSupport P
  let S := normalSupport P w
  let a := aggregate P w
  have hf (s : Term Symbol) (hs : s ∈ T) :
      indexedNormal P w s = normalWeight T a s := by
    unfold indexedNormal
    rw [representativeSupport_fixed P s hs]
  have hsub : S.filter (fun s => Instance x s) ⊆ T.filter (fun s => Instance x s) := by
    intro s hs
    obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨((mem_normalSupport P w s).mp hs).1,hi⟩
  calc
    _ = ∑ s ∈ S.filter (fun s => Instance x s), indexedNormal P w s := by
      unfold indexedZeta
      apply Finset.sum_bij (fun s _ => s.val)
      · intro s hs
        exact Finset.mem_filter.mpr ⟨s.property,
          (Finset.mem_filter.mp hs).2.trans (normalSource_variant P w s).1⟩
      · intro s _ t _ he
        exact Subtype.ext he
      · intro s hs
        obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hs
        let t : ↥S := ⟨s,hs⟩
        exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hi.trans (normalSource_variant P w t).2⟩,rfl⟩
      · intro s _
        rfl
    _ = ∑ s ∈ T.filter (fun s => Instance x s), indexedNormal P w s := by
      apply Finset.sum_subset hsub
      intro s hs hn
      have ht := Finset.mem_filter.mp hs
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨(mem_normalSupport P w s).mpr ⟨ht.1,hne⟩,ht.2⟩)
    _ = zeta T (normalWeight T a) x := by
      unfold zeta
      apply Finset.sum_congr rfl
      intro s hs
      exact hf s (Finset.mem_filter.mp hs).1
    _ = zeta T a x := normal_zeta T a x
    _ = _ := zeta_aggregate P w T (mem_representativeSupport P) x

/-- `normalWeight T b r` depends only on the values of `b` on `T` and at `r`. -/
theorem normalWeight_congr {T : Finset (Term Symbol)} {b c : Term Symbol → ℝ≥0∞}
    (hT : ∀ t ∈ T, b t = c t) {r : Term Symbol} (hr : b r = c r) :
    normalWeight T b r = normalWeight T c r := by
  classical
  have he : StrictMasked T b r ↔ StrictMasked T c r := by
    constructor
    · rintro ⟨t, ht, hrt, htr, hb⟩
      exact ⟨t, ht, hrt, htr, (hT t ht).symm.trans hb⟩
    · rintro ⟨t, ht, hrt, htr, hc⟩
      exact ⟨t, ht, hrt, htr, (hT t ht).trans hc⟩
  unfold normalWeight
  rw [he, hr]

/-- **Theorem 4.8 (RES-026)**, part (3), existence, with no supply of new symbols: the finite flat
point of `normalSupport`, with a flow of `u` for each class and the normal coefficient as its
weight, has the coefficients of `N(u)`. -/
theorem aggregate_normalSupport (P : I → Term Symbol) (a : I → ℝ≥0∞) (s : Term Symbol) :
    aggregate (fun t : normalSupport P a => P (normalSource P a t))
      (fun t => indexedNormal P a t.val) (representative s) = indexedNormal P a s := by
  classical
  unfold aggregate
  by_cases hs : representative s ∈ normalSupport P a
  · rw [Finset.sum_eq_single (⟨representative s, hs⟩ : normalSupport P a)]
    · exact indexedNormal_variant P a (representative_variant s)
    · intro t hmem hne
      exact (hne (Subtype.ext ((normalSource_rep P a t).symm.trans
        (Finset.mem_filter.mp hmem).2))).elim
    · intro hn
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, normalSource_rep P a _⟩)).elim
  · have h0 : indexedNormal P a s = 0 := by
      by_contra hne
      refine hs ((mem_normalSupport P a _).mpr ⟨?_, ?_⟩)
      · by_contra hm
        exact hne (indexedNormal_absent P a s hm)
      · rwa [indexedNormal_variant P a (representative_variant s)]
    rw [h0]
    refine Finset.sum_eq_zero fun t hmem => absurd ?_ hs
    rw [← (Finset.mem_filter.mp hmem).2, normalSource_rep]
    exact t.2

/-- **Theorem 4.8 (RES-026)**, part (3), existence, with no supply of new symbols: the normal form
of the finite flat point of `normalSupport` is itself. -/
theorem indexedNormal_normalSupport (P : I → Term Symbol) (a : I → ℝ≥0∞) (s : Term Symbol) :
    indexedNormal (fun t : normalSupport P a => P (normalSource P a t))
        (fun t => indexedNormal P a t.val) s =
      aggregate (fun t : normalSupport P a => P (normalSource P a t))
        (fun t => indexedNormal P a t.val) (representative s) := by
  classical
  have hsub : representativeSupport (fun t : normalSupport P a => P (normalSource P a t)) ⊆
      representativeSupport P := by
    intro r hr
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hr
    show representative (P (normalSource P a t)) ∈ representativeSupport P
    rw [normalSource_rep]
    exact ((mem_normalSupport P a t.val).mp t.2).1
  have hT : ∀ r ∈ representativeSupport P,
      aggregate (fun t : normalSupport P a => P (normalSource P a t))
        (fun t => indexedNormal P a t.val) r =
      normalWeight (representativeSupport P) (aggregate P a) r := by
    intro r hr
    rw [← representativeSupport_fixed P r hr]
    exact aggregate_normalSupport P a r
  rw [indexedNormal_on_extension (fun t : normalSupport P a => P (normalSource P a t))
      (fun t => indexedNormal P a t.val) (representativeSupport P) hsub,
    aggregate_normalSupport P a s,
    normalWeight_congr hT (r := representative s) (aggregate_normalSupport P a s),
    normalWeight_idem]
  rfl

/-- Attainment with original-source representatives and the
optimal maximum variant-invariant resource measure, with no supply
of new symbols. -/
theorem normalRank_attained
    (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    let Q := fun s : ↥(normalSupport P w) => P (normalSource P w s)
    let v := fun s : ↥(normalSupport P w) => indexedNormal P w s.val
    (∀ s, indexedNormal P w s = indexedNormal Q v s) ∧
      presentationRank measure Q = normalRank measure P w := by
  classical
  dsimp
  have h : ∀ s, indexedNormal P w s = indexedNormal
      (fun s : ↥(normalSupport P w) => P (normalSource P w s))
      (fun s => indexedNormal P w s.val) s := fun s =>
    ((indexedNormal_normalSupport P w s).trans (aggregate_normalSupport P w s)).symm
  refine ⟨h,le_antisymm ?_ (normalRank_minimal measure hinv _ _ _ _ h)⟩
  apply Finset.sup_le
  intro s _
  rw [hinv _ _ (normalSource_variant P w s)]
  exact Finset.le_sup (f := measure) s.property


/-- At unit saturation, measure the nonzero normal support of the
inflated family. This removes every strict positive subsumer's
instances, regardless of their original finite coefficients. -/
noncomputable def supportRank (measure : Term Symbol → Nat) (P : I → Term Symbol)
    (w : I → ℝ≥0∞) : Nat :=
  normalRank measure P (supportInflate ∘ w)

/-- Two finite flat points whose ground weights vanish at the same ground terms have the same
normal form once their nonzero weights are raised to `∞`. -/
theorem indexedNormal_inflate_of_support
    (fresh : FreshSupply Symbol)
    (P : I → Term Symbol) (Q : J → Term Symbol) (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, GroundTerm s → (indexedZeta P w s = 0 ↔ indexedZeta Q v s = 0)) :
    ∀ s, indexedNormal P (supportInflate ∘ w) s = indexedNormal Q (supportInflate ∘ v) s := by
  apply (indexed_normal_iff fresh _ _ _ _).mp
  intro s hs
  rw [indexedZeta_inflate,indexedZeta_inflate]
  by_cases hz : indexedZeta P w s = 0
  · have hz' := (h s hs).mp hz
    simp [supportInflate,hz,hz']
  · have hz' : indexedZeta Q v s ≠ 0 := fun he => hz ((h s hs).mpr he)
    simp [supportInflate,hz,hz']

/-- No finite flat point whose ground weights vanish exactly where those of `u` do has a
smaller rank than the saturated rank of `u`. -/
theorem supportRank_minimal
    (fresh : FreshSupply Symbol) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (Q : J → Term Symbol) (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, GroundTerm s → (indexedZeta P w s = 0 ↔ indexedZeta Q v s = 0)) :
    supportRank measure P w ≤ presentationRank measure Q := by
  unfold supportRank
  exact normalRank_minimal measure hinv P Q (supportInflate ∘ w) (supportInflate ∘ v)
    (indexedNormal_inflate_of_support fresh P Q w v h)

/-- The saturated rank is attained by a subfamily of original
patterns, with extended nonnegative coefficients, with no supply of
new symbols. -/
theorem supportRank_attained
    (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    let a := supportInflate ∘ w
    let Q := fun s : ↥(normalSupport P a) => P (normalSource P a s)
    let v := fun s : ↥(normalSupport P a) => indexedNormal P a s.val
    (∀ s, GroundTerm s → (indexedZeta P w s = 0 ↔ indexedZeta Q v s = 0)) ∧
      presentationRank measure Q = supportRank measure P w := by
  classical
  let a := supportInflate ∘ w
  let Q := fun s : ↥(normalSupport P a) => P (normalSource P a s)
  let v := fun s : ↥(normalSupport P a) => indexedNormal P a s.val
  obtain ⟨_,hr⟩ := normalRank_attained measure hinv P a
  change (∀ s, GroundTerm s → (indexedZeta P w s = 0 ↔ indexedZeta Q v s = 0)) ∧
    presentationRank measure Q = normalRank measure P a
  refine ⟨?_,hr⟩
  intro s _
  have he : indexedZeta Q v s = indexedZeta P a s := indexedZeta_normalSupport P a s
  rw [he,show indexedZeta P a s = supportInflate (indexedZeta P w s) from
    indexedZeta_inflate P w s,supportInflate_zero_iff]

end IntrinsicRank


/-! ## Rank at a focus in every regime (Definition 4.52, RES-040; Theorem 4.53, RES-041) -/

inductive ScalarFocus
  | finite
  | goi
  | unit

def ScalarFocus.observes : ScalarFocus → ℝ≥0∞ → Prop
  | .finite, x => x < ∞
  | .goi, x => 0 < x ∧ x < ∞
  | .unit, x => x = 1

section FocusRank
universe u u'
variable {I : Type u} {H : Type u'} [Fintype I] [Fintype H]

/-- Finite relabeling of source indices preserves the ground sum. -/
theorem indexedZeta_equiv (e : I ≃ H) (P : H → Term Symbol) (w : H → ℝ≥0∞)
    (s : Term Symbol) :
    indexedZeta (P ∘ e) (w ∘ e) s = indexedZeta P w s := by
  classical
  unfold indexedZeta
  apply Finset.sum_bij (fun i _ => e i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply j⟩
    change Instance s (P (e (e.symm j)))
    rw [e.apply_symm_apply]
    exact (Finset.mem_filter.mp hj).2
  · intro i _
    rfl

theorem presentationRank_equiv (e : I ≃ H) (measure : Term Symbol → Nat)
    (P : H → Term Symbol) :
    presentationRank measure (P ∘ e) = presentationRank measure P := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    exact Finset.le_sup (f := fun j => measure (P j)) (Finset.mem_univ (e i))
  · apply Finset.sup_le
    intro j _
    have h := Finset.le_sup (f := fun i => measure ((P ∘ e) i)) (Finset.mem_univ (e.symm j))
    simpa only [presentationRank,Function.comp_apply,e.apply_symm_apply] using h

/-- Realize the attaining support in the source index universe.
A finite enumeration avoids equating that universe with the symbol
universe. Every selected pair is literally an original source pair.
No supply of new symbols is needed. -/
theorem normalPair_attains
    (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞) :
    ∃ (n : Nat) (Q : ULift.{u} (Fin n) → GroundProbe.Pair Symbol)
      (v : ULift.{u} (Fin n) → ℝ≥0∞),
      (∀ s, indexedZeta (fun j => pack (Q j)) v s = indexedZeta (fun i => pack (P i)) w s) ∧
      presentationRank measure (fun j => pack (Q j)) = normalRank measure (fun i => pack (P i)) w ∧
      (∀ j, ∃ i, Q j = P i) := by
  classical
  let F := fun i => pack (P i)
  let S := normalSupport F w
  let e : ULift.{u} (Fin (Fintype.card ↥S)) ≃ ↥S :=
    Equiv.ulift.trans (Fintype.equivFin ↥S).symm
  let Q₀ : ↥S → GroundProbe.Pair Symbol := fun s => P (normalSource F w s)
  let v₀ : ↥S → ℝ≥0∞ := fun s => indexedNormal F w s.val
  obtain ⟨_,hr⟩ := normalRank_attained measure hinv F w
  refine ⟨_,Q₀ ∘ e,v₀ ∘ e,?_,?_,?_⟩
  · intro s
    exact (indexedZeta_equiv e (fun j => pack (Q₀ j)) v₀ s).trans
      (indexedZeta_normalSupport F w s)
  · exact (presentationRank_equiv e measure (fun j => pack (Q₀ j))).trans hr
  · intro j
    exact ⟨normalSource F w (e j),rfl⟩

variable [DecidableEq Symbol]
variable {J : Type u} [Fintype J]

def FocusEquivalent (focus : ScalarFocus) (a b : Symbol)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞) : Prop :=
  ∀ (K : Type u) (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop),
    focus.observes (contextualScalar a b P w C c A + p) ↔
    focus.observes (contextualScalar a b Q v C c A + q)

noncomputable def focusRank (focus : ScalarFocus) (measure : Term Symbol → Nat)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞) (p : ℝ≥0∞) : Nat :=
  match focus with
  | .finite | .goi =>
      if p < ∞ then normalRank measure (fun i => pack (P i)) w else 0
  | .unit =>
      if p < 1 then normalRank measure (fun i => pack (P i)) w
      else if p = 1 then supportRank measure (fun i => pack (P i)) w else 0

/-- No observationally equivalent finite flat programme can
use a smaller maximum resource measure. The zero rank in collapsed
regimes is included. -/
theorem focusRank_minimal
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (focus : ScalarFocus) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞) (p q : ℝ≥0∞)
    (h : FocusEquivalent focus a b P Q w v p q) :
    focusRank focus measure P w p ≤ presentationRank measure (fun j => pack (Q j)) := by
  cases focus with
  | finite =>
    rcases (finite_focus_all_iff fresh hne P Q w v p q).mp h with ⟨rfl,_⟩ | ⟨hp,_,hn⟩
    · simp [focusRank]
    · simpa only [focusRank,ite_eq_left hp] using
        normalRank_minimal measure hinv _ _ w v hn
  | goi =>
    rcases (goi_focus_iff fresh hne P Q w v p q).mp h with ⟨rfl,_⟩ | ⟨hp,_,_,hn⟩
    · simp [focusRank]
    · simpa only [focusRank,ite_eq_left hp] using
        normalRank_minimal measure hinv _ _ w v hn
  | unit =>
    rcases (unit_focus_all_iff fresh hne P Q w v p q).mp h with
      ⟨hp,_⟩ | ⟨_,hp,hn⟩ | ⟨rfl,_,hn⟩
    · simp [focusRank,not_lt_of_gt hp,ne_of_gt hp]
    · simpa only [focusRank,ite_eq_left hp] using
        normalRank_minimal measure hinv _ _ w v hn
    · simpa [focusRank] using supportRank_minimal fresh measure hinv _ _ w v hn

/-- One attaining finite flat programme for every regime. In the
collapsed regimes there are no forward clauses. The source scalar
is kept unchanged, even where the focus does not observe its value. -/
theorem focusRank_attained
    (fresh : FreshSupply Symbol) {a b : Symbol} (hne : a ≠ b)
    (focus : ScalarFocus) (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞) (p : ℝ≥0∞) :
    ∃ (n : Nat) (Q : ULift.{u} (Fin n) → GroundProbe.Pair Symbol)
      (v : ULift.{u} (Fin n) → ℝ≥0∞),
      FocusEquivalent focus a b P Q w v p p ∧
      presentationRank measure (fun j => pack (Q j)) = focusRank focus measure P w p ∧
      (∀ j, ∃ i, Q j = P i) := by
  classical
  have normal : ∃ (n : Nat) (Q : ULift.{u} (Fin n) → GroundProbe.Pair Symbol)
      (v : ULift.{u} (Fin n) → ℝ≥0∞),
      (∀ s, indexedNormal (fun i => pack (P i)) w s =
        indexedNormal (fun j => pack (Q j)) v s) ∧
      presentationRank measure (fun j => pack (Q j)) = normalRank measure (fun i => pack (P i)) w ∧
      (∀ j, ∃ i, Q j = P i) := by
    obtain ⟨n,Q,v,hz,hr,hs⟩ := normalPair_attains measure hinv P w
    exact ⟨n,Q,v,(indexed_normal_iff fresh _ _ w v).mp (fun s _ => (hz s).symm),hr,hs⟩
  let E : ULift.{u} (Fin 0) → GroundProbe.Pair Symbol := fun j => Fin.elim0 j.down
  let z : ULift.{u} (Fin 0) → ℝ≥0∞ := fun j => Fin.elim0 j.down
  have hrE : presentationRank measure (fun j => pack (E j)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro j _
    exact Fin.elim0 j.down
  have hsE : ∀ j, ∃ i, E j = P i := fun j => Fin.elim0 j.down
  cases focus with
  | finite =>
    by_cases hp : p < ∞
    · obtain ⟨n,Q,v,hn,hr,hs⟩ := normal
      exact ⟨n,Q,v,(finite_focus_all_iff fresh hne P Q w v p p).mpr
        (Or.inr ⟨hp,hp,hn⟩),by simpa [focusRank,hp] using hr,hs⟩
    · have ht : p = ∞ := top_unique (le_of_not_gt hp)
      exact ⟨0,E,z,(finite_focus_all_iff fresh hne P E w z p p).mpr
        (Or.inl ⟨ht,ht⟩),by simpa [focusRank,hp] using hrE,hsE⟩
  | goi =>
    by_cases hp : p < ∞
    · obtain ⟨n,Q,v,hn,hr,hs⟩ := normal
      exact ⟨n,Q,v,(goi_focus_iff fresh hne P Q w v p p).mpr
        (Or.inr ⟨hp,hp,Iff.rfl,hn⟩),by simpa [focusRank,hp] using hr,hs⟩
    · have ht : p = ∞ := top_unique (le_of_not_gt hp)
      exact ⟨0,E,z,(goi_focus_iff fresh hne P E w z p p).mpr
        (Or.inl ⟨ht,ht⟩),by simpa [focusRank,hp] using hrE,hsE⟩
  | unit =>
    rcases lt_trichotomy p 1 with hp | rfl | hp
    · obtain ⟨n,Q,v,hn,hr,hs⟩ := normal
      exact ⟨n,Q,v,(unit_focus_below_one_iff fresh hne P Q w v p hp).mpr hn,
        by simpa [focusRank,hp] using hr,hs⟩
    · obtain ⟨n,Q,v,hz,hr,hs⟩ := normalPair_attains measure hinv P (supportInflate ∘ w)
      have hn : ∀ s, GroundTerm s →
          (indexedZeta (fun i => pack (P i)) w s = 0 ↔
           indexedZeta (fun j => pack (Q j)) v s = 0) := by
        intro s _
        rw [hz,indexedZeta_inflate,supportInflate_zero_iff]
      exact ⟨n,Q,v,(unit_focus_at_one_iff fresh hne P Q w v).mpr hn,
        by simpa [focusRank,supportRank] using hr,hs⟩
    · exact ⟨0,E,z,(unit_focus_all_iff fresh hne P E w z p p).mpr
        (Or.inl ⟨hp,hp⟩),by simpa [focusRank,not_lt_of_gt hp,ne_of_gt hp] using hrE,hsE⟩

end FocusRank


/-! ## In the regimes with the Booleans, the rank is that of the maximal flows
(Theorem 4.53(2), RES-041; Proposition 4.5(3), RES-023) -/

section PositiveBasis
universe u
variable {I : Type u} [Fintype I]

/-- Original positive patterns, with duplicates removed. -/
noncomputable def positivePatterns (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    Finset (Term Symbol) := by
  classical
  exact (Finset.univ.filter (fun i => w i ≠ 0)).image P

theorem mem_positivePatterns (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) : s ∈ positivePatterns P w ↔ ∃ i, w i ≠ 0 ∧ P i = s := by
  classical
  unfold positivePatterns
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]

/-- One representative per variant class with a positive source
coefficient. Zero coefficients contribute no qualitative support. -/
noncomputable def positiveRepresentatives (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    Finset (Term Symbol) := by
  classical
  exact (Finset.univ.filter (fun i => w i ≠ 0)).image (fun i => representative (P i))

theorem mem_positiveRepresentatives (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) :
    s ∈ positiveRepresentatives P w ↔ ∃ i, w i ≠ 0 ∧ representative (P i) = s := by
  classical
  unfold positiveRepresentatives
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]

theorem positiveRepresentatives_subset (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    positiveRepresentatives P w ⊆ representativeSupport P := by
  intro s hs
  obtain ⟨i,_,rfl⟩ := (mem_positiveRepresentatives P w s).mp hs
  exact mem_representativeSupport P i

theorem aggregate_inflate_top (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) :
    aggregate P (supportInflate ∘ w) s = ∞ ↔ s ∈ positiveRepresentatives P w := by
  classical
  rw [mem_positiveRepresentatives]
  unfold aggregate
  rw [ENNReal.sum_eq_top]
  constructor
  · rintro ⟨i,hi,ht⟩
    refine ⟨i,?_,(Finset.mem_filter.mp hi).2⟩
    intro hz
    have hzero : supportInflate (w i) = 0 := (supportInflate_zero_iff _).mpr hz
    exact ENNReal.zero_ne_top (hzero.symm.trans ht)
  · rintro ⟨i,hi,he⟩
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,by
      simp [Function.comp_apply,supportInflate,hi]⟩

theorem aggregate_inflate_zero (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) (hs : s ∉ positiveRepresentatives P w) :
    aggregate P (supportInflate ∘ w) s = 0 := by
  classical
  unfold aggregate
  apply Finset.sum_eq_zero
  intro i hi
  apply (supportInflate_zero_iff _).mpr
  by_contra hn
  exact hs ((mem_positiveRepresentatives P w s).mpr ⟨i,hn,(Finset.mem_filter.mp hi).2⟩)

/-- Exact identification: the nonzero inflated normal support is the set
of maximal flows of the positive representative family, the canonical
basis of Proposition 4.5(3) (RES-023). -/
theorem inflated_normalSupport_maximal (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (s : Term Symbol) :
    s ∈ normalSupport P (supportInflate ∘ w) ↔
      Maximal (positiveRepresentatives P w).toList s := by
  classical
  let T := representativeSupport P
  let a := aggregate P (supportInflate ∘ w)
  let U := positiveRepresentatives P w
  have ha (t : Term Symbol) : a t = ∞ ↔ t ∈ U := aggregate_inflate_top P w t
  have hz (t : Term Symbol) (ht : t ∉ U) : a t = 0 := aggregate_inflate_zero P w t ht
  have hsub : U ⊆ T := positiveRepresentatives_subset P w
  have hm (t : Term Symbol) :
      StrictMasked T a t ↔ ∃ z ∈ U, Instance t z ∧ ¬ Instance z t := by
    constructor
    · rintro ⟨z,_,htz,hzt,hza⟩
      exact ⟨z,(ha z).mp hza,htz,hzt⟩
    · rintro ⟨z,hz,htz,hzt⟩
      exact ⟨z,hsub hz,htz,hzt,(ha z).mpr hz⟩
  rw [mem_normalSupport]
  constructor
  · rintro ⟨hs,hn⟩
    have hs' : representative s = s := representativeSupport_fixed P s hs
    change normalWeight T a (representative s) ≠ 0 at hn
    rw [hs'] at hn
    have hmask : ¬ StrictMasked T a s := by
      intro h
      exact hn (by simp [normalWeight,h])
    have hpos : s ∈ U := by
      by_contra h
      exact hn (by simp [normalWeight,hmask,hz s h])
    refine ⟨Finset.mem_toList.mpr hpos,?_⟩
    intro t ht hst
    by_contra hts
    exact hmask ((hm s).mpr ⟨t,Finset.mem_toList.mp ht,hst,hts⟩)
  · intro hs
    have hpos : s ∈ U := Finset.mem_toList.mp hs.1
    have ht : s ∈ T := hsub hpos
    refine ⟨ht,?_⟩
    change normalWeight T a (representative s) ≠ 0
    rw [representativeSupport_fixed P s ht]
    have hmask : ¬ StrictMasked T a s := by
      intro h
      obtain ⟨t,ht,hst,hts⟩ := (hm s).mp h
      exact hts (hs.2 t (Finset.mem_toList.mpr ht) hst)
    simp [normalWeight,hmask,(ha s).mpr hpos]

/-- Positive source patterns and their canonical representatives
cover each other by variants, with no fresh-alphabet hypothesis. -/
theorem positive_basis_equivalent (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    Equivalent (positivePatterns P w).toList (positiveRepresentatives P w).toList := by
  intro x
  constructor
  · rintro ⟨hg,s,hs,hxs⟩
    obtain ⟨i,hi,rfl⟩ := (mem_positivePatterns P w s).mp (Finset.mem_toList.mp hs)
    exact ⟨hg,representative (P i),Finset.mem_toList.mpr
      ((mem_positiveRepresentatives P w _).mpr ⟨i,hi,rfl⟩),
      hxs.trans (representative_variant (P i)).2⟩
  · rintro ⟨hg,s,hs,hxs⟩
    obtain ⟨i,hi,rfl⟩ := (mem_positiveRepresentatives P w s).mp (Finset.mem_toList.mp hs)
    exact ⟨hg,P i,Finset.mem_toList.mpr
      ((mem_positivePatterns P w _).mpr ⟨i,hi,rfl⟩),
      hxs.trans (representative_variant (P i)).1⟩

theorem supportRank_positive_representatives (measure : Term Symbol → Nat)
    (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    supportRank measure P w = rank measure (maxima (positiveRepresentatives P w).toList) := by
  unfold supportRank normalRank
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    exact measure_le_rank measure _ s
      ((mem_maxima _ s).mpr ((inflated_normalSupport_maximal P w s).mp hs))
  · apply GroundBasis.rank_le
    intro s hs
    exact Finset.le_sup (f := measure)
      ((inflated_normalSupport_maximal P w s).mpr ((mem_maxima _ s).mp hs))

/-- The saturated rank is precisely the least rank of Proposition 4.5(3)
(RES-023), the largest rank of a maximal flow of the original patterns,
for every variant-invariant measure. -/
theorem supportRank_positive_basis (fresh : FreshSupply Symbol)
    (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (w : I → ℝ≥0∞) :
    supportRank measure P w = rank measure (maxima (positivePatterns P w).toList) := by
  rw [supportRank_positive_representatives]
  exact (rank_invariant fresh measure hinv _ _ (positive_basis_equivalent P w)).symm


/-- Finite positive coefficients cannot mask any source variant.
The canonical quantitative rank is then exactly the listed rank. -/
theorem normalRank_of_finite_positive (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (w : I → ℝ≥0∞)
    (hpos : ∀ i, w i ≠ 0) (hfin : ∀ i, w i < ∞) :
    normalRank measure P w = presentationRank measure P := by
  classical
  have hagg (s : Term Symbol) : aggregate P w s ≠ ∞ := by
    unfold aggregate
    exact ENNReal.sum_ne_top.mpr (fun i _ => (hfin i).ne)
  apply le_antisymm
  · exact normalRank_minimal measure hinv P P w w (fun _ => rfl)
  · apply Finset.sup_le
    intro i _
    let s := representative (P i)
    have hs : s ∈ representativeSupport P := mem_representativeSupport P i
    have ha : aggregate P w s ≠ 0 := by
      intro hz
      have hl : w i ≤ aggregate P w s := by
        unfold aggregate
        exact Finset.single_le_sum (fun j _ => zero_le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
      rw [hz] at hl
      exact hpos i (le_antisymm hl zero_le)
    have hm : ¬ StrictMasked (representativeSupport P) (aggregate P w) s := by
      rintro ⟨t,_,_,_,ht⟩
      exact hagg t ht
    have hn : s ∈ normalSupport P w := by
      apply (mem_normalSupport P w s).mpr
      refine ⟨hs,?_⟩
      unfold indexedNormal
      rw [representativeSupport_fixed P s hs]
      simpa [normalWeight,hm] using ha
    have h := Finset.le_sup (f := measure) hn
    rw [hinv s (P i) (representative_variant (P i))] at h
    exact h

/-- If one positive pattern subsumes every positive source pattern,
the saturated rank is the measure of that broad pattern alone.
This is independent of the coefficient magnitudes. -/
theorem supportRank_of_dominant (measure : Term Symbol → Nat)
    (hinv : ∀ s t, Variant s t → measure s = measure t)
    (P : I → Term Symbol) (w : I → ℝ≥0∞) (i : I)
    (hi : w i ≠ 0)
    (hdom : ∀ j, w j ≠ 0 → Instance (P j) (P i)) :
    supportRank measure P w = measure (P i) := by
  classical
  let s := representative (P i)
  let U := positiveRepresentatives P w
  have hs : s ∈ U := (mem_positiveRepresentatives P w s).mpr ⟨i,hi,rfl⟩
  have hc (t : Term Symbol) (ht : t ∈ U) : Instance t s := by
    obtain ⟨j,hj,rfl⟩ := (mem_positiveRepresentatives P w t).mp ht
    exact (representative_variant (P j)).1.trans
      ((hdom j hj).trans (representative_variant (P i)).2)
  have hmax : Maximal U.toList s :=
    ⟨Finset.mem_toList.mpr hs,fun t ht _ => hc t (Finset.mem_toList.mp ht)⟩
  unfold supportRank normalRank
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    have hm := (inflated_normalSupport_maximal P w t).mp ht
    have hts := hc t (Finset.mem_toList.mp hm.1)
    have hst := hm.2 s (Finset.mem_toList.mpr hs) hts
    exact le_of_eq (hinv t (P i) ⟨hts.trans (representative_variant (P i)).1,
      (representative_variant (P i)).2.trans hst⟩)
  · have h := Finset.le_sup (f := measure)
      ((inflated_normalSupport_maximal P w s).mpr hmax)
    rw [hinv s (P i) (representative_variant (P i))] at h
    exact h

end PositiveBasis

end QuantitativeZeta
end Contraction
