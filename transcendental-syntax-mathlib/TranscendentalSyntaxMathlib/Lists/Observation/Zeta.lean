import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Colourings
import TranscendentalSyntaxMathlib.Lists.Observation.NormalForms
import TranscendentalSyntax.Ground.PairBasis
import TranscendentalSyntaxMathlib.Lists.Cycles.ReverseProbes.ProbeSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Quot

/-!
# Contextual scalar adequacy

Position-preserving replacement, masking, aggregation and common-support
normalisation for the actual scalar execution.
-/
namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax GroundBasis GroundSemantics
open scoped BigOperators ENNReal NNReal
universe v w
variable {Symbol : Type v} {M : Type w}

/-! ## Summation gate for contextual masking

To establish actual contextual adequacy it is enough to construct,
for every changed positive scalar contribution, an infinite
contribution of the retained programme. The following lemma isolates
the analytic step on the genuine execution fibre. It does not assert
that the required replacement of interactions has been constructed.
-/

theorem tsum_eq_of_masked_differences {K : Type*} (f g : K → ℝ≥0∞)
    (hle : ∀ k, g k ≤ f k)
    (hmask : ∀ k, f k ≠ g k → ∃ j, g j = ∞) :
    (∑' k, f k) = ∑' k, g k := by
  classical
  by_cases h : ∃ k, f k ≠ g k
  · obtain ⟨k,hk⟩ := h
    obtain ⟨j,hj⟩ := hmask k hk
    have hf : f j = ∞ := top_unique (hj ▸ hle j)
    rw [tsum_eq_top_of_eq_top ⟨j,hf⟩,
      tsum_eq_top_of_eq_top ⟨j,hj⟩]
  · apply tsum_congr
    intro k
    by_contra hk
    exact h ⟨k,hk⟩

/-- On a fixed enriched programme, weight deletion preserves an
actual measured coefficient if every changed contribution has an
infinite retained witness in that same labelled residual fibre. -/
theorem weightedExecution_eq_of_masked_differences {I : Type*}
    [DecidableEq Symbol] (X : EnrichedObject I Symbol)
    (w v : I → ℝ≥0∞) (B : Symbol → Prop) (R : LabelledClause Symbol)
    (hle : ∀ k : {k : EnrichedExecution X B //
      LabelledClause.Variant (EnrichedExecution.residual X B k) R},
      groupoidWeight v (EnrichedExecution.rep X B k.val) ≤
        groupoidWeight w (EnrichedExecution.rep X B k.val))
    (hmask : ∀ k : {k : EnrichedExecution X B //
      LabelledClause.Variant (EnrichedExecution.residual X B k) R},
      groupoidWeight w (EnrichedExecution.rep X B k.val) ≠
        groupoidWeight v (EnrichedExecution.rep X B k.val) →
      ∃ j : {j : EnrichedExecution X B //
        LabelledClause.Variant (EnrichedExecution.residual X B j) R},
        groupoidWeight v (EnrichedExecution.rep X B j.val) = ∞) :
    weightedExecution X w B R = weightedExecution X v B R := by
  unfold weightedExecution
  exact tsum_eq_of_masked_differences _ _ hle hmask


/-! ## Position-preserving replacement of scalar interactions -/

section ScalarReplacement
universe u u'
variable {I : Type u} {J : Type u'}
variable {P : I → Clause Symbol} {Q : J → Clause Symbol}
variable {δ : Interaction I} {γ : Interaction J}

/-- Substitution cannot remove an occurrence. In particular an empty
resolvent means every item is linked, independently of the unifier. -/
theorem resolvent_nil_iff_all_linked [DecidableEq Symbol] :
    δ.resolvent P = [] ↔ ∀ o ∈ δ.occurrences P, o ∈ δ.endpoints := by
  constructor
  · intro h o ho
    by_contra hn
    obtain ⟨x,hx⟩ := Interaction.mem_occurrences_iff.mp ho
    have hu := Interaction.mem_unlinked.mpr ⟨ho,hn⟩
    have hm : ∃ y, y ∈ δ.resolvent P := by
      unfold Interaction.resolvent Interaction.resolventWith
      refine ⟨(x.rename (slot o.inst)).subst ((δ.unifier P).getD Term.var),?_⟩
      exact List.mem_filterMap.mpr ⟨o,hu,by rw [hx]; rfl⟩
    rw [h] at hm
    simp at hm
  · intro h
    have hu : δ.unlinked P = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro o ho
      obtain ⟨ho,hn⟩ := Interaction.mem_unlinked.mp ho
      exact hn (h o ho)
    simp [Interaction.resolvent,Interaction.resolventWith,hu]

/-- The new and old occurrence data have a common local instance.
This is an ordered condition: it does not identify the two ports of
a flow or allow permutations of the positions of a test clause. -/
def LocalAgreement (δ : Interaction I) (P : I → Clause Symbol)
    (γ : Interaction J) (Q : J → Clause Symbol)
    (ρ τ : Nat → Term Symbol) : Prop :=
  ∀ o, (δ.item P o).map (Item.subst (fun x => ρ (slot o.inst x))) =
    (γ.item Q o).map (Item.subst (fun x => τ (slot o.inst x)))

theorem LocalAgreement.literal_transfer {ρ τ : Nat → Term Symbol}
    (h : LocalAgreement δ P γ Q ρ τ) {o : Occurrence} {a : Literal Symbol}
    (ha : δ.literal P o = some a) :
    ∃ b, γ.literal Q o = some b ∧
      a.subst (fun x => ρ (slot o.inst x)) = b.subst (fun x => τ (slot o.inst x)) := by
  have hi := Interaction.literal_eq_some.mp ha
  have he := h o
  rw [hi] at he
  cases hj : γ.item Q o with
  | none => simp [hj] at he
  | some y =>
    cases y with
    | term t => simp [hj,Item.subst] at he
    | literal b =>
      refine ⟨b,Interaction.literal_eq_some.mpr hj,?_⟩
      exact Item.literal.inj (Option.some.inj (by simpa only [hj,Option.map_some,Item.subst] using he))

theorem LocalAgreement.symm {ρ τ : Nat → Term Symbol}
    (h : LocalAgreement δ P γ Q ρ τ) : LocalAgreement γ Q δ P τ ρ :=
  fun o => (h o).symm

theorem LocalAgreement.occurrences_iff {ρ τ : Nat → Term Symbol}
    (h : LocalAgreement δ P γ Q ρ τ) (o : Occurrence) :
    o ∈ δ.occurrences P ↔ o ∈ γ.occurrences Q := by
  rw [Interaction.mem_occurrences_iff,Interaction.mem_occurrences_iff]
  have he := h o
  cases hd : δ.item P o <;> cases hg : γ.item Q o <;> simp_all

/-- If the old interaction is solvable, agreement of instantiated
items transfers the equation witness to the new interaction, with
the same links. This is independent of completion and weights. -/
theorem LocalAgreement.solves {ρ τ : Nat → Term Symbol}
    (h : LocalAgreement δ P γ Q ρ τ) (hl : γ.links = δ.links)
    (hs : FiniteUnification.Solves (δ.equations P) ρ) :
    FiniteUnification.Solves (γ.equations Q) τ := by
  intro e he
  obtain ⟨l,hl',h₁,h₂⟩ := Interaction.mem_equations.mp he
  obtain ⟨a,ha,ea⟩ := Interaction.argument_eq_some.mp h₁
  obtain ⟨b,hb,eb⟩ := Interaction.argument_eq_some.mp h₂
  obtain ⟨a',ha',hA⟩ := h.symm.literal_transfer ha
  obtain ⟨b',hb',hB⟩ := h.symm.literal_transfer hb
  have hd := hs _ (Interaction.mem_equations_of_mem_links (δ := δ)
    (hl ▸ hl') (Interaction.argument_eq_some.mpr ⟨a',ha',rfl⟩)
    (Interaction.argument_eq_some.mpr ⟨b',hb',rfl⟩))
  change (a'.arg.rename (slot l.1.inst)).subst ρ =
    (b'.arg.rename (slot l.2.inst)).subst ρ at hd
  change e.1.subst τ = e.2.subst τ
  rw [← ea,← eb,Term.subst_rename,Term.subst_rename]
  rw [Term.subst_rename,Term.subst_rename] at hd
  exact (congrArg Literal.arg hA).trans (hd.trans (congrArg Literal.arg hB).symm)

theorem reaches_of_same_links (hl : γ.links = δ.links) {n m : Nat}
    (h : δ.Reaches n m) : γ.Reaches n m := by
  induction h with
  | refl => exact .refl _
  | tail _ he ih =>
    apply Interaction.Reaches.tail ih
    obtain ⟨l,hm,he⟩ := he
    exact ⟨l,hl.symm ▸ hm,he⟩

/-- Transfer admissibility on the same graph. The old solution and
the common local instances certify the new complementarity. -/
theorem LocalAgreement.admissible {ρ τ : Nat → Term Symbol}
    (h : LocalAgreement δ P γ Q ρ τ) (hl : γ.links = δ.links)
    (hn : γ.instances.length = δ.instances.length)
    (hs : FiniteUnification.Solves (δ.equations P) ρ)
    {A : Symbol → Prop} (ha : δ.Admissible P A) : γ.Admissible Q A := by
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    have hz := congrArg List.length he
    rw [hn] at hz
    exact ha.nonempty (List.length_eq_zero_iff.mp hz)
  · intro l hm
    have hm' : l ∈ δ.links := hl ▸ hm
    obtain ⟨a,b,ha',hb',hA,hc⟩ := ha.complementary l hm'
    obtain ⟨a',h₁,e₁⟩ := h.literal_transfer ha'
    obtain ⟨b',h₂,e₂⟩ := h.literal_transfer hb'
    have eA : a.symbol = a'.symbol := by
      simpa only [Literal.subst_symbol] using congrArg Literal.symbol e₁
    have eB : b.symbol = b'.symbol := by
      simpa only [Literal.subst_symbol] using congrArg Literal.symbol e₂
    have eS : a.sign = a'.sign := by
      simpa only [Literal.subst_sign] using congrArg Literal.sign e₁
    have eT : b.sign = b'.sign := by
      simpa only [Literal.subst_sign] using congrArg Literal.sign e₂
    have hd := hs _ (Interaction.mem_equations_of_mem_links (δ := δ) hm'
      (Interaction.argument_eq_some.mpr ⟨a,ha',rfl⟩)
      (Interaction.argument_eq_some.mpr ⟨b,hb',rfl⟩))
    change (a.arg.rename (slot l.1.inst)).subst ρ =
      (b.arg.rename (slot l.2.inst)).subst ρ at hd
    rw [Term.subst_rename,Term.subst_rename] at hd
    exact ⟨a',b',h₁,h₂,eA ▸ hA,
      fun he => hc.1 (eS.trans (he.trans eT.symm)),
      eA.symm.trans (hc.2.1.trans eB),
      fun x => τ (slot l.1.inst x),fun x => τ (slot l.2.inst x),
      (congrArg Literal.arg e₁).symm.trans (hd.trans (congrArg Literal.arg e₂))⟩
  · simpa only [Interaction.endpoints,hl] using ha.disjoint
  · intro n hlt
    exact reaches_of_same_links hl (ha.connected n (hn ▸ hlt))

/-- Local replacement of an accepted empty-residual interaction
preserves actual maximal acceptance and its empty residual. The
new programme may have arbitrary arity and arbitrary source indices.
The hypothesis concerns only the particular finite interaction. -/
theorem LocalAgreement.accepted_scalar [DecidableEq Symbol]
    {ρ τ : Nat → Term Symbol} (h : LocalAgreement δ P γ Q ρ τ)
    (hl : γ.links = δ.links) (hn : γ.instances.length = δ.instances.length)
    (hs : FiniteUnification.Solves (δ.equations P) ρ)
    {A : Symbol → Prop} (ha : (EnrichedObject.embed P).Accepted A δ)
    (he : (EnrichedObject.embed P).residual δ = []) :
    (EnrichedObject.embed Q).Accepted A γ ∧ (EnrichedObject.embed Q).residual γ = [] := by
  have hP := EnrichedObject.accepted_embed.mp ha
  have hr := EnrichedObject.residual_embed_values (P := P) δ
  rw [he] at hr
  have hnil : δ.resolvent P = [] := by simpa [LabelledClause.values] using hr.symm
  have hall := resolvent_nil_iff_all_linked.mp hnil
  have hall' : ∀ o ∈ γ.occurrences Q, o ∈ γ.endpoints := by
    intro o ho
    simpa only [Interaction.endpoints,hl] using hall o ((h.occurrences_iff o).mpr ho)
  have hacc : γ.Accepted Q A .maximal := by
    refine ⟨h.admissible hl hn hs hP.admissible,⟨τ,h.solves hl hs⟩,?_⟩
    intro o a ho _
    exact hall' o (Interaction.mem_occurrences_of_item_eq_some (Interaction.literal_eq_some.mp ho))
  have hnil' : γ.resolvent Q = [] := resolvent_nil_iff_all_linked.mpr hall'
  have hv := EnrichedObject.residual_embed_values (P := Q) γ
  rw [hnil'] at hv
  refine ⟨EnrichedObject.accepted_embed.mpr hacc,?_⟩
  cases hR : (EnrichedObject.embed Q).residual γ with
  | nil => rfl
  | cons x xs => simp [hR,LabelledClause.values] at hv


/-- Assemble independently chosen local substitutions into a single
slot substitution. Ordered clause subsumption is sufficient for the
local agreement used in scalar replacement. -/
theorem localAgreement_of_ordered_instances
    (ρ : Nat → Term Symbol) (σ : Nat → Nat → Term Symbol)
    (hn : γ.instances.length = δ.instances.length)
    (hcover : ∀ n i j, δ.instances[n]? = some i →
      γ.instances[n]? = some j → (Q j).subst (σ n) = P i) :
    ∃ τ : Nat → Term Symbol, LocalAgreement δ P γ Q ρ τ := by
  let τ : Nat → Term Symbol := fun z =>
    match unslot z with
    | some (n,x) => (σ n x).subst (fun y => ρ (slot n y))
    | none => Term.var z
  have hτ (n x : Nat) : τ (slot n x) =
      (σ n x).subst (fun y => ρ (slot n y)) := by simp [τ]
  refine ⟨τ,?_⟩
  intro o
  unfold Interaction.item
  cases hi : δ.instances[o.inst]? with
  | none =>
    have hlt : δ.instances.length ≤ o.inst := List.getElem?_eq_none_iff.mp hi
    have hj : γ.instances[o.inst]? = none := List.getElem?_eq_none_iff.mpr (hn.symm ▸ hlt)
    rw [hj]
    rfl
  | some i =>
    have hlt : o.inst < γ.instances.length := hn.symm ▸ (List.getElem?_eq_some_iff.mp hi).1
    let j := γ.instances[o.inst]
    have hj : γ.instances[o.inst]? = some j := List.getElem?_eq_getElem hlt
    rw [hj]
    change ((P i)[o.pos]?).map (Item.subst (fun x => ρ (slot o.inst x))) =
      ((Q j)[o.pos]?).map (Item.subst (fun x => τ (slot o.inst x)))
    have he : (P i).subst (fun x => ρ (slot o.inst x)) =
        (Q j).subst (fun x => τ (slot o.inst x)) := by
      rw [← hcover o.inst i j hi hj,Clause.subst_subst]
      congr 1
      exact funext (fun x => (hτ o.inst x).symm)
    have hh := congrArg (fun C : Clause Symbol => C[o.pos]?) he
    simpa only [Clause.subst,List.getElem?_map] using hh

end ScalarReplacement


/-! ## Masked weight deletion in arbitrary scalar contexts -/

section MaskedDeletion
universe u
variable {I : Type u}

private theorem list_weight_mono (w v : I → ℝ≥0∞) (h : ∀ i, v i ≤ w i)
    (L : List I) : (L.map v).prod ≤ (L.map w).prod := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_le_mul' (h i) ih

/-- Shared nonzero-product criterion for finite indexed interaction weights. -/
theorem list_weight_ne_zero (w : I → ℝ≥0∞) (L : List I) :
    (L.map w).prod ≠ 0 ↔ ∀ i ∈ L, w i ≠ 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [← pos_iff_ne_zero,ENNReal.mul_pos_iff,pos_iff_ne_zero,pos_iff_ne_zero,ih]
    constructor
    · rintro ⟨hi,hL⟩ j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hL j hj
    · intro h
      exact ⟨h i (List.mem_cons_self ..),fun j hj => h j (List.mem_cons_of_mem i hj)⟩

private theorem list_weight_top (w : I → ℝ≥0∞) (L : List I)
    (hn : ∀ i ∈ L, w i ≠ 0) (ht : ∃ i ∈ L, w i = ∞) :
    (L.map w).prod = ∞ := by
  induction L with
  | nil => simp at ht
  | cons i L ih =>
    obtain ⟨j,hj,he⟩ := ht
    simp only [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp hj with hji | hj
    · subst j
      rw [he,ENNReal.top_mul ((list_weight_ne_zero w L).mpr
        (fun k hk => hn k (List.mem_cons_of_mem i hk)))]
    · rw [ih (fun k hk => hn k (List.mem_cons_of_mem i hk)) ⟨j,hj,he⟩,
        ENNReal.mul_top (hn i (by simp))]

private theorem list_weight_congr (w v : I → ℝ≥0∞) (L : List I)
    (h : ∀ i ∈ L, w i = v i) : (L.map w).prod = (L.map v).prod := by
  rw [List.map_congr_left h]

/-- A map of source indices with ordered subsumption witnesses
preserves every accepted scalar interaction. It need not be injective. -/
theorem reindex_ordered_scalar [DecidableEq Symbol]
    (P : I → Clause Symbol) (e : I → I)
    (σ : I → Nat → Term Symbol) (hcover : ∀ i, (P (e i)).subst (σ i) = P i)
    (A : Symbol → Prop) (δ : Interaction I)
    (ha : (EnrichedObject.embed P).Accepted A δ)
    (he : (EnrichedObject.embed P).residual δ = []) :
    (EnrichedObject.embed P).Accepted A (δ.reindex e) ∧
      (EnrichedObject.embed P).residual (δ.reindex e) = [] := by
  let γ := δ.reindex e
  obtain ⟨ρ,hρ⟩ := (EnrichedObject.accepted_embed.mp ha).solvable
  let σ' : Nat → Nat → Term Symbol := fun n => (δ.instances[n]?).elim Term.var σ
  have hn : γ.instances.length = δ.instances.length := by simp [γ]
  have hc : ∀ n i j, δ.instances[n]? = some i →
      γ.instances[n]? = some j → (P j).subst (σ' n) = P i := by
    intro n i j hi hj
    have hj' : γ.instances[n]? = some (e i) := by
      simp [γ,Interaction.reindex,List.getElem?_map,hi]
    have heq : j = e i := Option.some.inj (hj.symm.trans hj')
    rw [heq]
    simpa [σ',hi] using hcover i
  obtain ⟨τ,ht⟩ := localAgreement_of_ordered_instances ρ σ' hn hc
  exact ht.accepted_scalar rfl hn hρ ha he

/-- Contextual masking, on the actual empty coefficient, for a
fixed embedded programme. Every changed positive source coefficient
must admit an ordered infinite-weight replacement in the retained
weights. Test clauses can be arbitrary and unchanged; no bound on
the number of source indices or accepted classes is needed. -/
theorem scalar_weightedExecution_masked [DecidableEq Symbol]
    (P : I → Clause Symbol) (w v : I → ℝ≥0∞)
    (hle : ∀ i, v i ≤ w i)
    (hcover : ∀ i, w i ≠ 0 → w i ≠ v i →
      ∃ j, v j = ∞ ∧ ∃ σ : Nat → Term Symbol, (P j).subst σ = P i)
    (A : Symbol → Prop) :
    weightedExecution (EnrichedObject.embed P) w A [] =
      weightedExecution (EnrichedObject.embed P) v A [] := by
  classical
  apply weightedExecution_eq_of_masked_differences
  · intro k
    unfold groupoidWeight interactionWeight
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul' (list_weight_mono w v hle _) le_rfl
  · intro k hk
    let X := EnrichedObject.embed P
    let δ := EnrichedExecution.rep X A k.val
    have ha : X.Accepted A δ := EnrichedExecution.rep_accepted X A k.val
    have he : X.residual δ = [] := by
      obtain ⟨ρ,hρ⟩ := k.property.1
      have hl := hρ.length_eq
      simpa [X,δ,EnrichedExecution.residual,LabelledClause.instantiate] using hl
    have hneq : groupoidWeight w δ ≠ groupoidWeight v δ := hk
    have hpos : interactionWeight w δ ≠ 0 := by
      intro hz
      have hv : interactionWeight v δ = 0 := by
        apply le_antisymm
        · rw [← hz]
          exact list_weight_mono w v hle δ.instances
        · exact zero_le
      apply hneq
      simp [groupoidWeight,hz,hv]
    have hn : ∀ i ∈ δ.instances, w i ≠ 0 :=
      (list_weight_ne_zero w δ.instances).mp hpos
    have hchanged : ∃ i ∈ δ.instances, w i ≠ v i := by
      by_contra h
      apply hneq
      have heq : ∀ i ∈ δ.instances, w i = v i := by
        intro i hi
        by_contra hne
        exact h ⟨i,hi,hne⟩
      unfold groupoidWeight interactionWeight
      rw [list_weight_congr w v δ.instances heq]
    let H (i : I) : Prop := w i ≠ 0 ∧ w i ≠ v i
    let e (i : I) : I := if h : H i then Classical.choose (hcover i h.1 h.2) else i
    have eh (i : I) (h : H i) : v (e i) = ∞ ∧
        ∃ σ : Nat → Term Symbol, (P (e i)).subst σ = P i := by
      unfold e
      rw [dite_eq_left h]
      exact Classical.choose_spec (hcover i h.1 h.2)
    have ec (i : I) : ∃ σ : Nat → Term Symbol, (P (e i)).subst σ = P i := by
      by_cases h : H i
      · exact (eh i h).2
      · refine ⟨Term.var,?_⟩
        unfold e
        rw [dite_eq_right h,Clause.subst_var]
    let σ : I → Nat → Term Symbol := fun i => Classical.choose (ec i)
    let γ := δ.reindex e
    obtain ⟨hg,hgR⟩ := reindex_ordered_scalar P e σ
      (fun i => Classical.choose_spec (ec i)) A δ ha he
    have hvn : ∀ j ∈ γ.instances, v j ≠ 0 := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      by_cases h : H i
      · rw [(eh i h).1]
        exact ENNReal.top_ne_zero
      · have hsame : w i = v i := by
          by_contra hne
          exact h ⟨hn i hi,hne⟩
        unfold e
        rw [dite_eq_right h,← hsame]
        exact hn i hi
    have hvt : ∃ j ∈ γ.instances, v j = ∞ := by
      obtain ⟨i,hi,hne⟩ := hchanged
      exact ⟨e i,List.mem_map.mpr ⟨i,hi,rfl⟩,(eh i ⟨hn i hi,hne⟩).1⟩
    have hwγ : groupoidWeight v γ = ∞ := by
      unfold groupoidWeight interactionWeight
      rw [list_weight_top v γ.instances hvn hvt]
      exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)
    let j := EnrichedExecution.mk X A γ hg
    have hj : LabelledClause.Variant (EnrichedExecution.residual X A j) [] := by
      have hr := EnrichedExecution.residual_mk X A γ hg
      rw [hgR] at hr
      exact hr.symm
    refine ⟨⟨j,hj⟩,?_⟩
    exact (groupoidWeight_rep_mk X v A hg).trans hwγ

end MaskedDeletion


/-! ## Deleting masked flows while retaining arbitrary tests -/

section FlowDeletion
universe u u'
variable {I : Type u} {K : Type u'} [Fintype I]

def FlowMasked (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (i : I) : Prop :=
  ∃ j, Instance (pack (P i)) (pack (P j)) ∧
    ¬ Instance (pack (P j)) (pack (P i)) ∧ w j = ∞

noncomputable def retainedFlowWeight (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (i : I) : ℝ≥0∞ := by
  classical
  exact if FlowMasked P w i then 0 else w i

omit [Fintype I] in
theorem retainedFlowWeight_le (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (i : I) : retainedFlowWeight P w i ≤ w i := by
  classical
  unfold retainedFlowWeight
  split
  · exact zero_le
  · exact le_rfl

/-- Every strictly masked source index is covered by an infinite
source index that survives deletion. This works before aggregating
duplicate variants. -/
theorem retainedFlow_cover (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (i : I) (hm : FlowMasked P w i) :
    ∃ j, retainedFlowWeight P w j = ∞ ∧ Instance (pack (P i)) (pack (P j)) := by
  classical
  obtain ⟨j,hij,_,hj⟩ := hm
  let T := (Finset.univ.filter (fun k => w k = ∞)).image (fun k => pack (P k))
  have hjT : pack (P j) ∈ T.toList := Finset.mem_toList.mpr
    (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩)
  obtain ⟨t,ht,hjt⟩ := maximal_above T.toList (pack (P j)) hjT
  obtain ⟨k,hk,hkt⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ht.1)
  have hki := (Finset.mem_filter.mp hk).2
  have hnot : ¬ FlowMasked P w k := by
    rintro ⟨l,hkl,hlk,hl⟩
    have hlT : pack (P l) ∈ T.toList := Finset.mem_toList.mpr
      (Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩)
    apply hlk
    rw [hkt]
    exact ht.2 _ hlT (hkt ▸ hkl)
  refine ⟨k,?_,?_⟩
  · unfold retainedFlowWeight
    rw [ite_eq_right hnot,hki]
  · rw [hkt]
    exact hij.trans hjt

theorem flowClause_ordered_instance (a b : Symbol)
    (p q : GroundProbe.Pair Symbol) (h : Instance (pack p) (pack q)) :
    ∃ σ : Nat → Term Symbol,
      (GroundProbe.flowClause a b q.1 q.2).subst σ =
        GroundProbe.flowClause a b p.1 p.2 := by
  obtain ⟨σ,h₁,h₂⟩ := (pack_instance p q).mp h
  exact ⟨σ,by simp [GroundProbe.flowClause,Clause.subst,Item.subst,Literal.subst,h₁,h₂]⟩

/-- Masked forward flows can be given weight zero in any context.
The context can contain arbitrary clauses, including source scalars;
its weights and index type are unchanged. -/
theorem contextual_flow_deletion [DecidableEq Symbol]
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim (retainedFlowWeight P w) c) A [] := by
  classical
  apply scalar_weightedExecution_masked
  · intro i
    cases i with
    | inl i => exact retainedFlowWeight_le P w i
    | inr k => exact le_rfl
  · intro i _ hne
    cases i with
    | inr k => exact False.elim (hne rfl)
    | inl i =>
      have hm : FlowMasked P w i := by
        by_contra hn
        apply hne
        change w i = retainedFlowWeight P w i
        unfold retainedFlowWeight
        rw [ite_eq_right hn]
      obtain ⟨j,hj,hij⟩ := retainedFlow_cover P w i hm
      obtain ⟨σ,hσ⟩ := flowClause_ordered_instance a b (P i) (P j) hij
      exact ⟨Sum.inl j,hj,σ,hσ⟩

end FlowDeletion


/-! ## Scalar invariance under ordered mutual instantiation

No renaming algorithm is needed at this gate. The two ordered
substitution witnesses suffice to transfer solvability in both
directions on the same finite interaction. This does not assert
preservation of nonempty residuals.
-/
section OrderedVariants
universe u
variable {I : Type u} [DecidableEq Symbol]
variable (P Q : I → Clause Symbol) (A : Symbol → Prop)

abbrev ScalarClass (P : I → Clause Symbol) (A : Symbol → Prop) :=
  {c : EnrichedExecution (EnrichedObject.embed P) A //
    LabelledClause.Variant (EnrichedExecution.residual (EnrichedObject.embed P) A c) []}

/-- On the same instance list and links, ordered generalization
transfers scalar acceptance. -/
theorem ordered_scalar_transfer
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (δ : Interaction I) (ha : (EnrichedObject.embed P).Accepted A δ)
    (hr : (EnrichedObject.embed P).residual δ = []) :
    (EnrichedObject.embed Q).Accepted A δ ∧
      (EnrichedObject.embed Q).residual δ = [] := by
  classical
  obtain ⟨ρ,hρ⟩ := (EnrichedObject.accepted_embed.mp ha).solvable
  let σ : I → Nat → Term Symbol := fun i => Classical.choose (h i)
  let σ' : Nat → Nat → Term Symbol := fun n => (δ.instances[n]?).elim Term.var σ
  have hc : ∀ n i j, δ.instances[n]? = some i →
      δ.instances[n]? = some j → (Q j).subst (σ' n) = P i := by
    intro n i j hi hj
    have he : j = i := Option.some.inj (hj.symm.trans hi)
    subst j
    simpa only [σ',hi,Option.elim_some] using Classical.choose_spec (h i)
  obtain ⟨τ,ht⟩ := localAgreement_of_ordered_instances (P := P) (Q := Q)
    (δ := δ) (γ := δ) ρ σ' rfl hc
  exact ht.accepted_scalar rfl rfl hρ ha hr

noncomputable def scalarRep (c : ScalarClass P A) : Interaction I :=
  EnrichedExecution.rep (EnrichedObject.embed P) A c.val

theorem scalarRep_nil (c : ScalarClass P A) :
    (EnrichedObject.embed P).residual (scalarRep P A c) = [] :=
  (labelled_variant_empty_iff _).mp c.property

/-- Use an accepted scalar interaction as a member of its actual
scalar execution fibre. -/
noncomputable def scalarMk (δ : Interaction I)
    (ha : (EnrichedObject.embed P).Accepted A δ)
    (hr : (EnrichedObject.embed P).residual δ = []) : ScalarClass P A :=
  ⟨EnrichedExecution.mk _ A δ ha, by
    have h := EnrichedExecution.residual_mk (EnrichedObject.embed P) A δ ha
    rw [hr] at h
    exact h.symm⟩

theorem scalarMk_rep (c : ScalarClass P A) :
    scalarMk P A (scalarRep P A c)
      (EnrichedExecution.rep_accepted _ A c.val) (scalarRep_nil P A c) = c := by
  apply Subtype.ext
  exact EnrichedExecution.mk_rep _ A c.val

noncomputable def scalarTransfer
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (c : ScalarClass P A) : ScalarClass Q A :=
  scalarMk Q A (scalarRep P A c)
    (ordered_scalar_transfer P Q A h _ (EnrichedExecution.rep_accepted _ A c.val)
      (scalarRep_nil P A c)).1
    (ordered_scalar_transfer P Q A h _ (EnrichedExecution.rep_accepted _ A c.val)
      (scalarRep_nil P A c)).2

theorem scalarTransfer_iso
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (c : ScalarClass P A) :
    (scalarRep P A c).Isomorphic (scalarRep Q A (scalarTransfer P Q A h c)) :=
  EnrichedExecution.isomorphic_rep _ A _ _

/-- Mutual ordered instances yield inverse maps on the scalar
quotient. The representative choices do not affect the result. -/
theorem scalarTransfer_inverse
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (h' : ∀ i, ∃ σ : Nat → Term Symbol, (P i).subst σ = Q i)
    (c : ScalarClass P A) :
    scalarTransfer Q P A h' (scalarTransfer P Q A h c) = c := by
  apply Subtype.ext
  change EnrichedExecution.mk (EnrichedObject.embed P) A
    (scalarRep Q A (scalarTransfer P Q A h c)) _ = c.val
  rw [← EnrichedExecution.mk_rep (EnrichedObject.embed P) A c.val]
  apply (EnrichedExecution.mk_eq_mk _ A).mpr
  exact (scalarTransfer_iso P Q A h c).symm

noncomputable def scalarVariantEquiv
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (h' : ∀ i, ∃ σ : Nat → Term Symbol, (P i).subst σ = Q i) :
    ScalarClass P A ≃ ScalarClass Q A where
  toFun := scalarTransfer P Q A h
  invFun := scalarTransfer Q P A h'
  left_inv := scalarTransfer_inverse P Q A h h'
  right_inv := scalarTransfer_inverse Q P A h' h

/-- Ordered mutual instantiation preserves the exact scalar
measurement at every selection, with arbitrary source weights. -/
theorem scalar_weightedExecution_ordered_variants
    (h : ∀ i, ∃ σ : Nat → Term Symbol, (Q i).subst σ = P i)
    (h' : ∀ i, ∃ σ : Nat → Term Symbol, (P i).subst σ = Q i)
    (w : I → ℝ≥0∞) :
    weightedExecution (EnrichedObject.embed P) w A [] =
      weightedExecution (EnrichedObject.embed Q) w A [] := by
  let E := scalarVariantEquiv P Q A h h'
  change (∑' c : ScalarClass P A, groupoidWeight w (scalarRep P A c)) =
    ∑' c : ScalarClass Q A, groupoidWeight w (scalarRep Q A c)
  rw [← E.tsum_eq (fun c => groupoidWeight w (scalarRep Q A c))]
  apply tsum_congr
  intro c
  obtain ⟨g⟩ := scalarTransfer_iso P Q A h c
  exact (groupoidWeight_eq (InstanceIso.ofIso g)).symm

end OrderedVariants


/-! ## Canonical pair representatives inside arbitrary contexts -/

noncomputable def pairRepresentative (p : GroundProbe.Pair Symbol) :
    GroundProbe.Pair Symbol :=
  match representative (pack p) with
  | .pair s t => (s,t)
  | _ => p

theorem pack_pairRepresentative (p : GroundProbe.Pair Symbol) :
    pack (pairRepresentative p) = representative (pack p) := by
  obtain ⟨ρ,hρ⟩ := (representative_variant (pack p)).1
  have he : representative (pack p) = .pair (p.1.subst ρ) (p.2.subst ρ) := hρ.symm
  unfold pairRepresentative
  rw [he]
  rfl

theorem pairRepresentative_variant (p : GroundProbe.Pair Symbol) :
    Variant (pack (pairRepresentative p)) (pack p) := by
  rw [pack_pairRepresentative]
  exact representative_variant _

/-- Canonicalize each source pair independently before merging its
duplicate labels. The context is arbitrary and remains unchanged. -/
theorem contextual_pair_representatives [DecidableEq Symbol]
    {I K : Type*} (a b : Symbol) (P : I → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (C : K → Clause Symbol) (c : K → ℝ≥0∞)
    (A : Symbol → Prop) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b
        (pairRepresentative (P i)).1 (pairRepresentative (P i)).2) C))
      (Sum.elim w c) A [] := by
  apply scalar_weightedExecution_ordered_variants
  · intro i
    cases i with
    | inl i =>
      exact flowClause_ordered_instance a b (P i) (pairRepresentative (P i))
        (pairRepresentative_variant (P i)).2
    | inr k => exact ⟨Term.var,Clause.subst_var _⟩
  · intro i
    cases i with
    | inl i =>
      exact flowClause_ordered_instance a b (pairRepresentative (P i)) (P i)
        (pairRepresentative_variant (P i)).1
    | inr k => exact ⟨Term.var,Clause.subst_var _⟩


/-! ## Zero-support extension of scalar execution

Maximal acceptance of arbitrary open interactions can depend on
unused clauses. Empty residuals avoid that issue: all occurrences
are already linked. No surjectivity assumption is necessary here.
-/

section ZeroExtension
universe u u'
variable {I : Type u} {J : Type u'} [DecidableEq Symbol]
variable (e : I → J) (P : I → Clause Symbol) (Q : J → Clause Symbol)
variable (A : Symbol → Prop)

/-- Scalar acceptance and emptiness transfer in both directions for
exact reindexing, even when the index map is not surjective. -/
theorem scalar_reindex_iff (he : ∀ i, Q (e i) = P i) (δ : Interaction I) :
    ((EnrichedObject.embed P).Accepted A δ ∧ (EnrichedObject.embed P).residual δ = []) ↔
    ((EnrichedObject.embed Q).Accepted A (δ.reindex e) ∧
      (EnrichedObject.embed Q).residual (δ.reindex e) = []) := by
  have hR : (EnrichedObject.embed P).residual δ = [] ↔
      (EnrichedObject.embed Q).residual (δ.reindex e) = [] := by
    rw [← labelled_values_nil_iff,← labelled_values_nil_iff,
      EnrichedObject.residual_embed_values,EnrichedObject.residual_embed_values,
      Interaction.resolvent_reindex he]
  have hp : δ.resolvent P = [] ↔ (EnrichedObject.embed P).residual δ = [] := by
    rw [← labelled_values_nil_iff,EnrichedObject.residual_embed_values]
  have hq : (δ.reindex e).resolvent Q = [] ↔
      (EnrichedObject.embed Q).residual (δ.reindex e) = [] := by
    rw [← labelled_values_nil_iff,EnrichedObject.residual_embed_values]
  have ha := Interaction.admissible_reindex_iff he A δ
  have hs := Interaction.solvable_reindex_iff he δ
  constructor
  · rintro ⟨h,hr⟩
    have h' := EnrichedObject.accepted_embed.mp h
    have hr' := hR.mp hr
    refine ⟨EnrichedObject.accepted_embed.mpr ⟨ha.mpr h'.admissible,
      hs.mpr h'.solvable,?_⟩,hr'⟩
    intro o l ho _
    exact (resolvent_nil_iff_all_linked.mp (hq.mpr hr')) o
      (Interaction.mem_occurrences_of_item_eq_some (Interaction.literal_eq_some.mp ho))
  · rintro ⟨h,hr⟩
    have h' := EnrichedObject.accepted_embed.mp h
    have hr' := hR.mpr hr
    refine ⟨EnrichedObject.accepted_embed.mpr ⟨ha.mp h'.admissible,
      hs.mp h'.solvable,?_⟩,hr'⟩
    intro o l ho _
    exact (resolvent_nil_iff_all_linked.mp (hp.mpr hr')) o
      (Interaction.mem_occurrences_of_item_eq_some (Interaction.literal_eq_some.mp ho))

noncomputable def scalarEmbed (he : ∀ i, Q (e i) = P i) (c : ScalarClass P A) :
    ScalarClass Q A :=
  scalarMk Q A ((scalarRep P A c).reindex e)
    ((scalar_reindex_iff e P Q A he _).mp
      ⟨EnrichedExecution.rep_accepted _ A c.val,scalarRep_nil P A c⟩).1
    ((scalar_reindex_iff e P Q A he _).mp
      ⟨EnrichedExecution.rep_accepted _ A c.val,scalarRep_nil P A c⟩).2

theorem scalarEmbed_iso (he : ∀ i, Q (e i) = P i) (c : ScalarClass P A) :
    ((scalarRep P A c).reindex e).Isomorphic
      (scalarRep Q A (scalarEmbed e P Q A he c)) :=
  EnrichedExecution.isomorphic_rep _ A _ _

/-- Injective reindexing reflects core isomorphisms. -/
theorem reindex_reflect_iso (hinj : Function.Injective e) {δ γ : Interaction I}
    (h : (δ.reindex e).Isomorphic (γ.reindex e)) : δ.Isomorphic γ := by
  obtain ⟨g⟩ := h
  refine ⟨{
    toFun := g.toFun
    invFun := g.invFun
    toFun_lt := fun n hn => by simpa using g.toFun_lt n (by simpa using hn)
    invFun_lt := fun n hn => by simpa using g.invFun_lt n (by simpa using hn)
    left_inv := fun n hn => g.left_inv n (by simpa using hn)
    right_inv := fun n hn => g.right_inv n (by simpa using hn)
    label := ?_
    links_fwd := g.links_fwd
    links_bwd := g.links_bwd }⟩
  intro n hn
  have h := g.label n (by simpa using hn)
  simp only [Interaction.reindex_instances,List.getElem?_map] at h
  cases h₁ : γ.instances[g.toFun n]? <;> cases h₂ : δ.instances[n]? <;>
    simp [h₁,h₂] at h ⊢
  exact hinj h

theorem scalarEmbed_injective (he : ∀ i, Q (e i) = P i)
    (hinj : Function.Injective e) : Function.Injective (scalarEmbed e P Q A he) := by
  intro c d h
  have hi := (scalarEmbed_iso e P Q A he c).trans
    ((show (scalarRep Q A (scalarEmbed e P Q A he c)).Isomorphic
        (scalarRep Q A (scalarEmbed e P Q A he d)) by rw [h]; exact Interaction.Isomorphic.refl _).trans
      (scalarEmbed_iso e P Q A he d).symm)
  apply Subtype.ext
  rw [← EnrichedExecution.mk_rep _ A c.val,← EnrichedExecution.mk_rep _ A d.val]
  apply (EnrichedExecution.mk_eq_mk _ A).mpr
  exact reindex_reflect_iso e hinj hi

/-- Any interaction all of whose labels are in the image can be
lifted literally, with the same list order and links. -/
theorem exists_reindex_of_mem_range (δ : Interaction J)
    (h : ∀ j ∈ δ.instances, j ∈ Set.range e) :
    ∃ γ : Interaction I, γ.reindex e = δ := by
  classical
  let f : Fin δ.instances.length → I := fun n =>
    Classical.choose (h δ.instances[n] (List.getElem_mem _))
  let γ : Interaction I := ⟨List.ofFn f,δ.links⟩
  refine ⟨γ,?_⟩
  cases δ with
  | mk L E =>
    change Interaction.mk ((List.ofFn f).map e) E = Interaction.mk L E
    congr 1
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp only [List.getElem_ofFn]
      exact Classical.choose_spec (h L[n] (List.getElem_mem h₂))

/-- Scalar classes that use only labels in the image of an extension
are themselves in the image of the scalar quotient map. -/
theorem scalarEmbed_range (he : ∀ i, Q (e i) = P i) (d : ScalarClass Q A)
    (h : ∀ j ∈ (scalarRep Q A d).instances, j ∈ Set.range e) :
    d ∈ Set.range (scalarEmbed e P Q A he) := by
  obtain ⟨γ,hγ⟩ := exists_reindex_of_mem_range e (scalarRep Q A d) h
  have hg := (scalar_reindex_iff e P Q A he γ).mpr (by
    rw [hγ]
    exact ⟨EnrichedExecution.rep_accepted _ A d.val,scalarRep_nil Q A d⟩)
  let c := scalarMk P A γ hg.1 hg.2
  refine ⟨c,?_⟩
  have hi : γ.Isomorphic (scalarRep P A c) :=
    EnrichedExecution.isomorphic_rep _ A _ _
  have hi' := (hi.reindex e).trans (scalarEmbed_iso e P Q A he c)
  rw [hγ] at hi'
  apply Subtype.ext
  rw [← EnrichedExecution.mk_rep _ A (scalarEmbed e P Q A he c).val,
    ← EnrichedExecution.mk_rep _ A d.val]
  exact (EnrichedExecution.mk_eq_mk _ A).mpr hi'.symm

/-- Adjoining arbitrary zero-weight clauses does not affect any
scalar observation. Unlike general maximal acceptance, scalar
acceptance does not depend on the availability of unused partners. -/
theorem scalar_weightedExecution_zero_extension
    (he : ∀ i, Q (e i) = P i) (hinj : Function.Injective e)
    (w : J → ℝ≥0∞) (hz : ∀ j ∉ Set.range e, w j = 0) :
    weightedExecution (EnrichedObject.embed P) (w ∘ e) A [] =
      weightedExecution (EnrichedObject.embed Q) w A [] := by
  classical
  let F := scalarEmbed e P Q A he
  let g (d : ScalarClass Q A) := groupoidWeight w (scalarRep Q A d)
  have hF : Function.Injective F := scalarEmbed_injective e P Q A he hinj
  have hsupport : Function.support g ⊆ Set.range F := by
    intro d hd
    apply scalarEmbed_range e P Q A he d
    intro j hj
    by_contra hn
    have hw : interactionWeight w (scalarRep Q A d) = 0 := by
      by_contra hn'
      exact ((list_weight_ne_zero w _).mp hn' j hj) (hz j hn)
    apply hd
    simp [g,groupoidWeight,hw]
  change (∑' c : ScalarClass P A, groupoidWeight (w ∘ e) (scalarRep P A c)) =
    ∑' d : ScalarClass Q A, g d
  rw [← hF.tsum_eq hsupport]
  apply tsum_congr
  intro c
  obtain ⟨iso⟩ := scalarEmbed_iso e P Q A he c
  change groupoidWeight (w ∘ e) (scalarRep P A c) =
    groupoidWeight w (scalarRep Q A (F c))
  calc _ = groupoidWeight w ((scalarRep P A c).reindex e) :=
      (QuantitativeCycle.groupoidWeight_reindex_injective e hinj _ w).symm
    _ = _ := (groupoidWeight_eq (InstanceIso.ofIso iso)).symm

end ZeroExtension


/-! ## Aggregation in a fixed arbitrary context -/
section ContextAggregation
universe u u' u''
variable {I : Type u} {J : Type u'} {K : Type u''} [Fintype I]

/-- The context labels are untouched by the coarse map. -/
def contextIndexMap (e : I → J) : I ⊕ K → J ⊕ K :=
  Sum.map e id

def contextLeftFibre (e : I → J) (j : J) :
    {x : I ⊕ K // contextIndexMap e x = Sum.inl j} ≃ {i : I // e i = j} where
  toFun x := by
    rcases x with ⟨i | k,h⟩
    · exact ⟨i,Sum.inl.inj h⟩
    · cases h
  invFun x := ⟨Sum.inl x.val,congrArg Sum.inl x.property⟩
  left_inv x := by
    rcases x with ⟨i | k,h⟩
    · rfl
    · cases h
  right_inv _ := rfl

def contextRightFibre (e : I → J) (k : K) :
    {x : I ⊕ K // contextIndexMap e x = Sum.inr k} ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨Sum.inr k,rfl⟩
  left_inv x := by
    rcases x with ⟨i | l,h⟩
    · cases h
    · have he : l = k := Sum.inr.inj h
      subst l
      rfl
  right_inv x := by cases x; rfl

@[instance_reducible] noncomputable def contextFintype (e : I → J) (j : J ⊕ K) :
    Fintype {x : I ⊕ K // contextIndexMap e x = j} := by
  classical
  cases j with
  | inl j => exact Fintype.ofEquiv _ (contextLeftFibre e j).symm
  | inr k => exact Fintype.ofEquiv _ (contextRightFibre e k).symm

theorem contextual_aggregate [DecidableEq Symbol]
    (e : I → J) (hs : Function.Surjective e)
    (P : I → Clause Symbol) (Q : J → Clause Symbol)
    (he : ∀ i, Q (e i) = P i)
    (w : I → ℝ≥0∞) (C : K → Clause Symbol) (c : K → ℝ≥0∞)
    (A : Symbol → Prop) :
    let _ := Classical.decEq J
    weightedExecution (EnrichedObject.embed (Sum.elim P C)) (Sum.elim w c) A [] =
      weightedExecution (EnrichedObject.embed (Sum.elim Q C))
        (Sum.elim (fun j => ∑ i ∈ Finset.univ.filter (fun i => e i = j), w i) c) A [] := by
  classical
  let E : I ⊕ K → J ⊕ K := contextIndexMap e
  let _ : ∀ j : J ⊕ K, Fintype {x : I ⊕ K // E x = j} :=
    contextFintype e
  have hE : Function.Surjective E := by
    intro j
    cases j with
    | inl j => obtain ⟨i,hi⟩ := hs j; exact ⟨Sum.inl i,congrArg Sum.inl hi⟩
    | inr k => exact ⟨Sum.inr k,rfl⟩
  have hQ : ∀ x, Sum.elim Q C (E x) = Sum.elim P C x := by
    intro x
    cases x with
    | inl i => exact he i
    | inr k => rfl
  rw [scalar_weightedExecution_aggregate E _ _ hQ hE A (Sum.elim w c)]
  congr 1
  funext j
  cases j with
  | inl j =>
    unfold coarseWeight
    change (∑ x : {x : I ⊕ K // contextIndexMap e x = Sum.inl j}, Sum.elim w c x.val) = _
    calc
      _ = ∑ i : {i : I // e i = j}, w i.val :=
        Fintype.sum_equiv (contextLeftFibre (K := K) e j)
          (fun x => Sum.elim w c x.val) (fun i => w i.val) (fun x => by
            rcases x with ⟨i | k,h⟩
            · rfl
            · cases h)
      _ = ∑ i ∈ Finset.univ.filter (fun i => e i = j), w i :=
        (Finset.sum_subtype (Finset.univ.filter (fun i => e i = j))
          (fun i => by simp) w).symm
  | inr k =>
    unfold coarseWeight
    change (∑ x : {x : I ⊕ K // contextIndexMap e x = Sum.inr k}, Sum.elim w c x.val) = _
    calc
      _ = ∑ _ : PUnit.{1}, c k :=
        Fintype.sum_equiv (contextRightFibre e k)
          (fun x => Sum.elim w c x.val) (fun _ => c k) (fun x => by
            rcases x with ⟨i | l,h⟩
            · cases h
            · exact congrArg c (Sum.inr.inj h))
      _ = _ := by simp

end ContextAggregation


/-! ## Common finite support normalization -/

section CommonSupport
universe u
variable {I K : Type u} [Fintype I]

/-- The default branch is never read on a support of packed pairs. -/
def unpackPair (s : Term Symbol) : GroundProbe.Pair Symbol :=
  match s with
  | .pair x y => (x,y)
  | _ => (.var 0,.var 0)

theorem unpack_pack (p : GroundProbe.Pair Symbol) : unpackPair (pack p) = p := by
  cases p
  rfl

theorem representativeSupport_witness (P : I → Term Symbol)
    (s : Term Symbol) (hs : s ∈ representativeSupport P) :
    ∃ i, representative (P i) = s := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hs
  exact ⟨i,hi⟩

theorem support_packed (P : I → GroundProbe.Pair Symbol)
    (s : Term Symbol) (hs : s ∈ representativeSupport (fun i => pack (P i))) :
    pack (unpackPair s) = s := by
  classical
  obtain ⟨i,rfl⟩ := representativeSupport_witness _ s hs
  rw [← pack_pairRepresentative (P i),unpack_pack]

variable [DecidableEq Symbol]

/-- First aggregate the canonical representative family on exactly
its own support. This is still the actual contextual scalar sum. -/
theorem contextual_aggregate_support
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) :
    let S := representativeSupport (fun i => pack (P i))
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun s : ↥S => GroundProbe.flowClause a b
        (unpackPair s.val).1 (unpackPair s.val).2) C))
      (Sum.elim (fun s : ↥S => aggregate (fun i => pack (P i)) w s.val) c) A [] := by
  classical
  let S := representativeSupport (fun i => pack (P i))
  let e : I → ↥S := fun i => ⟨representative (pack (P i)),mem_representativeSupport _ i⟩
  have he : Function.Surjective e := by
    intro s
    obtain ⟨i,hi⟩ := representativeSupport_witness _ s.val s.property
    exact ⟨i,Subtype.ext hi⟩
  rw [contextual_pair_representatives a b P w C c A]
  let L : I → Clause Symbol := fun i => GroundProbe.flowClause a b
    (pairRepresentative (P i)).1 (pairRepresentative (P i)).2
  let R : ↥S → Clause Symbol := fun s => GroundProbe.flowClause a b
    (unpackPair s.val).1 (unpackPair s.val).2
  have hR (i : I) : R (e i) = L i := by
    change GroundProbe.flowClause a b (unpackPair (representative (pack (P i)))).1
      (unpackPair (representative (pack (P i)))).2 = L i
    rw [← pack_pairRepresentative (P i),unpack_pack]
  have h := contextual_aggregate (I := I) (J := ↥S) (K := K) e he L R hR w C c A
  change weightedExecution (EnrichedObject.embed (Sum.elim L C)) (Sum.elim w c) A [] =
    weightedExecution (EnrichedObject.embed (Sum.elim R C))
      (Sum.elim (fun s : ↥S => aggregate (fun i => pack (P i)) w s.val) c) A []
  rw [h]
  congr 1
  funext s
  cases s with
  | inr k => rfl
  | inl s =>
    simp only [Sum.elim_inl]
    unfold aggregate
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    · intro i _
      rfl

/-- Extend the aggregated family to any larger finite packed support,
with zero coefficients at the extra indices. -/
theorem contextual_common_support
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop)
    (T : Finset (Term Symbol))
    (hT : representativeSupport (fun i => pack (P i)) ⊆ T) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun s : ↥T => GroundProbe.flowClause a b
        (unpackPair s.val).1 (unpackPair s.val).2) C))
      (Sum.elim (fun s : ↥T => aggregate (fun i => pack (P i)) w s.val) c) A [] := by
  classical
  rw [contextual_aggregate_support a b P w C c A]
  let S := representativeSupport (fun i => pack (P i))
  let e : ↥S ⊕ K → ↥T ⊕ K := Sum.map (fun s => ⟨s.val,hT s.property⟩) id
  let L : ↥S ⊕ K → Clause Symbol := Sum.elim (fun s => GroundProbe.flowClause a b
    (unpackPair s.val).1 (unpackPair s.val).2) C
  let R : ↥T ⊕ K → Clause Symbol := Sum.elim (fun s => GroundProbe.flowClause a b
    (unpackPair s.val).1 (unpackPair s.val).2) C
  let v : ↥T ⊕ K → ℝ≥0∞ := Sum.elim (fun s => aggregate (fun i => pack (P i)) w s.val) c
  have he : ∀ i, R (e i) = L i := by intro i; cases i <;> rfl
  have hi : Function.Injective e := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · have h' : (⟨x.val,hT x.property⟩ : ↥T) = ⟨y.val,hT y.property⟩ :=
        Sum.inl.inj (show (Sum.inl (⟨x.val,hT x.property⟩ : ↥T) : ↥T ⊕ K) =
          Sum.inl ⟨y.val,hT y.property⟩ from h)
      have hxy : x = y := Subtype.ext (congrArg (fun z : ↥T => z.val) h')
      rw [hxy]
    · change (Sum.inl (⟨x.val,hT x.property⟩ : ↥T) : ↥T ⊕ K) = Sum.inr y at h
      cases h
    · change (Sum.inr x : ↥T ⊕ K) = Sum.inl ⟨y.val,hT y.property⟩ at h
      cases h
    · exact congrArg Sum.inr (Sum.inr.inj (show (Sum.inr x : ↥T ⊕ K) = Sum.inr y from h))
  have hz : ∀ j ∉ Set.range e, v j = 0 := by
    intro j hj
    cases j with
    | inr k => exact False.elim (hj ⟨Sum.inr k,rfl⟩)
    | inl s =>
      apply aggregate_eq_zero_of_absent (fun i => pack (P i)) w S
        (mem_representativeSupport _) s.val
      intro hs
      exact hj ⟨Sum.inl ⟨s.val,hs⟩,congrArg Sum.inl (Subtype.ext rfl)⟩
  have H := scalar_weightedExecution_zero_extension e L R A he hi v hz
  have hv : v ∘ e = Sum.elim (fun s : ↥S => aggregate (fun i => pack (P i)) w s.val) c := by
    funext i
    cases i <;> rfl
  rw [hv] at H
  exact H


/-- Delete strictly masked weights after aggregation on the common
support. The retained weight is exactly the previously certified
symbolic normal weight, not another independently chosen normal form. -/
theorem contextual_normal_support
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (w : I → ℝ≥0∞)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop)
    (T : Finset (Term Symbol))
    (hT : representativeSupport (fun i => pack (P i)) ⊆ T)
    (hpack : ∀ s ∈ T, pack (unpackPair s) = s)
    (hfix : ∀ s ∈ T, representative s = s) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun s : ↥T => GroundProbe.flowClause a b
        (unpackPair s.val).1 (unpackPair s.val).2) C))
      (Sum.elim (fun s : ↥T => indexedNormal (fun i => pack (P i)) w s.val) c) A [] := by
  classical
  rw [contextual_common_support a b P w C c A T hT]
  let R : ↥T → GroundProbe.Pair Symbol := fun s => unpackPair s.val
  let v : ↥T → ℝ≥0∞ := fun s => aggregate (fun i => pack (P i)) w s.val
  have he (s : ↥T) : FlowMasked R v s ↔
      StrictMasked T (aggregate (fun i => pack (P i)) w) s.val := by
    constructor
    · rintro ⟨t,hst,hts,hw⟩
      change Instance (pack (unpackPair s.val)) (pack (unpackPair t.val)) at hst
      change ¬ Instance (pack (unpackPair t.val)) (pack (unpackPair s.val)) at hts
      rw [hpack _ s.property,hpack _ t.property] at hst hts
      exact ⟨t.val,t.property,hst,hts,hw⟩
    · rintro ⟨t,ht,hst,hts,hw⟩
      refine ⟨⟨t,ht⟩,?_,?_,hw⟩
      · change Instance (pack (unpackPair s.val)) (pack (unpackPair t))
        rwa [hpack _ s.property,hpack _ ht]
      · change ¬ Instance (pack (unpackPair t)) (pack (unpackPair s.val))
        rwa [hpack _ ht,hpack _ s.property]
  have hv : retainedFlowWeight R v =
      fun s : ↥T => indexedNormal (fun i => pack (P i)) w s.val := by
    funext s
    rw [indexedNormal_on_extension _ _ T hT,hfix _ s.property]
    unfold retainedFlowWeight normalWeight
    rw [he s]
  have h := contextual_flow_deletion a b R v C c A
  rw [hv] at h
  exact h

/-- **Lemma 4.9** (Paper IV at e2082f50, RES-027), *Rerouting for tests*,
for finite families of flows: equal normal forms give equal coefficients
of `[ ]` in every unchanged clause context and on every selection. -/
theorem contextual_normal_adequacy
    {J : Type u} [Fintype J]
    (a b : Symbol) (P : I → GroundProbe.Pair Symbol) (Q : J → GroundProbe.Pair Symbol)
    (w : I → ℝ≥0∞) (v : J → ℝ≥0∞)
    (h : ∀ s, indexedNormal (fun i => pack (P i)) w s =
      indexedNormal (fun j => pack (Q j)) v s)
    (C : K → Clause Symbol) (c : K → ℝ≥0∞) (A : Symbol → Prop) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun i => GroundProbe.flowClause a b (P i).1 (P i).2) C))
      (Sum.elim w c) A [] =
    weightedExecution
      (EnrichedObject.embed (Sum.elim (fun j => GroundProbe.flowClause a b (Q j).1 (Q j).2) C))
      (Sum.elim v c) A [] := by
  classical
  let T := representativeSupport (fun i => pack (P i)) ∪
    representativeSupport (fun j => pack (Q j))
  have hP : representativeSupport (fun i => pack (P i)) ⊆ T := Finset.subset_union_left
  have hQ : representativeSupport (fun j => pack (Q j)) ⊆ T := Finset.subset_union_right
  have hpack (s : Term Symbol) (hs : s ∈ T) : pack (unpackPair s) = s := by
    rcases Finset.mem_union.mp hs with hs | hs
    · exact support_packed P s hs
    · exact support_packed Q s hs
  have hfix (s : Term Symbol) (hs : s ∈ T) : representative s = s := by
    rcases Finset.mem_union.mp hs with hs | hs
    · exact representativeSupport_fixed _ s hs
    · exact representativeSupport_fixed _ s hs
  rw [contextual_normal_support a b P w C c A T hP hpack hfix,
    contextual_normal_support a b Q v C c A T hQ hpack hfix]
  congr 1
  funext s
  cases s with
  | inl s => exact h s.val
  | inr _ => rfl

end CommonSupport

end QuantitativeZeta
end Contraction
