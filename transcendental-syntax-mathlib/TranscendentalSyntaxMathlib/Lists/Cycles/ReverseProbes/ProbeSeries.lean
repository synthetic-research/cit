import TranscendentalSyntaxMathlib.Lists.Cycles.ReverseProbes.LengthSum
import TranscendentalSyntaxMathlib.Analysis.Tomography
import TranscendentalSyntax.Execution.Labelled.Embedding
import TranscendentalSyntax.Execution.Labelled.Union

/-!
# The complete reverse-probe series

The length map partitions the actual execution quotient. Each fibre
is exactly the finite image of the matching-word map. The extended-real
sum therefore needs no interchange of conditionally convergent series.
-/
namespace Contraction
namespace QuantitativeCycle

open TranscendentalSyntax
open TranscendentalSyntax.QuantitativeCycle
open GroundSemantics
open scoped ENNReal BigOperators

universe u v u'
variable {ι : Type u} {Symbol : Type v}
variable {a b : Symbol} {P : ι → Term Symbol × Term Symbol} {s t : Term Symbol}

noncomputable def grade (c : ProbeClass a b P s t) : ℕ :=
  (Execution.rep _ _ _ c).instances.length / 2 - 1

noncomputable def scalarSum (a b : Symbol) (P : ι → Term Symbol × Term Symbol) (s t : Term Symbol)
    (w : ι → ℝ≥0∞) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' c : ProbeClass a b P s t, groupoidWeight (fun i => i.elim q w) (Execution.rep _ _ _ c)

theorem grade_iff_length (hne : a ≠ b) (hs : GroundTerm s) (ht : GroundTerm t)
    (c : ProbeClass a b P s t) (k : ℕ) :
    grade c = k ↔ (Execution.rep _ _ _ c).instances.length = 2*(k+1) := by
  obtain ⟨n,hn,he⟩ := class_even_length hne hs ht c
  unfold grade
  rw [he]
  omega

theorem grade_image [Fintype (Matching P s t)] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t) (k : ℕ) :
    letI := Classical.decEq (ProbeClass a b P s t)
    ∀ c : ProbeClass a b P s t, grade c = k ↔
      c ∈ Finset.univ.image (wordClass (P := P) a b hs ht (Nat.succ_pos k)) := by
  classical
  intro c
  rw [grade_iff_length hne hs ht c k,Finset.mem_image]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := wordClass_surjective_at_length hne hs ht (Nat.succ_pos k) c h
    exact ⟨f,Finset.mem_univ _,hf⟩
  · rintro ⟨f,_,rfl⟩
    exact wordClass_length a b hs ht (Nat.succ_pos k) f

theorem scalarSum_eq_series [Fintype (Matching P s t)] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t) (w : ι → ℝ≥0∞) (q : ℝ≥0∞) :
    scalarSum a b P s t w q = logSeries (q * ∑ i : Matching P s t,w i.val) := by
  classical
  let C := ProbeClass a b P s t
  let W : C → ℝ≥0∞ := fun c => groupoidWeight (fun i => i.elim q w) (Execution.rep _ _ _ c)
  change (∑' c : C, W c) = _
  rw [← (Equiv.sigmaFiberEquiv (grade : C → ℕ)).tsum_eq W,tsum_sigma']
  unfold logSeries
  apply tsum_congr
  intro k
  let L := Finset.univ.image (wordClass (P := P) a b hs ht (Nat.succ_pos k))
  let e : {c : C // grade c=k} ≃ {c : C // c ∈ L} :=
    Equiv.subtypeEquivRight (fun c => grade_image hne hs ht k c)
  calc (∑' c : {c : C // grade c=k}, W c.val) =
      ∑' c : {c : C // c ∈ L}, W c.val :=
        e.tsum_eq (fun c : {c : C // c ∈ L} => W c.val)
    _ = ∑ c ∈ L, W c := by rw [tsum_fintype]; exact Finset.sum_attach L W
    _ = _ := reverse_length_sum hs ht (k+1) (Nat.succ_pos k) w q

theorem scalarSum_finite_iff [Fintype (Matching P s t)] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t) (w : ι → ℝ≥0∞) (q : ℝ≥0∞) :
    scalarSum a b P s t w q < ∞ ↔ q * (∑ i : Matching P s t,w i.val) < 1 := by
  rw [scalarSum_eq_series hne hs ht,logSeries_finite_iff]

theorem scalarSum_log [Fintype (Matching P s t)] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t) (w : ι → ℝ≥0∞) (q : ℝ≥0∞)
    (h : q * (∑ i : Matching P s t,w i.val) < 1) :
    scalarSum a b P s t w q =
      ENNReal.ofReal (-Real.log (1-(q * ∑ i : Matching P s t,w i.val).toReal)) := by
  rw [scalarSum_eq_series hne hs ht,logSeries_lt_one h]


/-! ## Scalar coefficient of enriched weighted execution -/

abbrev ProbeProgramme (a b : Symbol) (P : ι → Term Symbol × Term Symbol)
    (s t : Term Symbol) :=
  ResourceInteraction.programme (reverseFamily a b P s t)

abbrev ProbeScalar [DecidableEq Symbol] (a b : Symbol) (P : ι → Term Symbol × Term Symbol)
    (s t : Term Symbol) :=
  {c : EnrichedExecution (EnrichedObject.embed (ProbeProgramme a b P s t)) (probeSelection a b) //
    LabelledClause.Variant
      (EnrichedExecution.residual (EnrichedObject.embed (ProbeProgramme a b P s t))
        (probeSelection a b) c) []}

private theorem labelled_variant_nil (R : LabelledClause Symbol)
    (h : LabelledClause.Variant R []) : R = [] := by
  obtain ⟨ρ,hρ⟩ := h.1
  have hl := hρ.length_eq
  simpa [LabelledClause.instantiate] using hl

private theorem probe_embed_of_closed {δ : Interaction (Option ι)}
    (h : δ.Accepted (ProbeProgramme a b P s t) (probeSelection a b) .closed) :
    (EnrichedObject.embed (ProbeProgramme a b P s t)).Accepted (probeSelection a b) δ := by
  apply EnrichedObject.accepted_embed.mpr
  refine ⟨h.admissible,h.solvable,?_⟩
  intro o l hl hr
  exact h.complete o l hl hr.1

private theorem probe_residual_nil [DecidableEq Symbol] {δ : Interaction (Option ι)}
    (h : δ.Accepted (ProbeProgramme a b P s t) (probeSelection a b) .closed) :
    (EnrichedObject.embed (ProbeProgramme a b P s t)).residual δ = [] := by
  have hv := EnrichedObject.residual_embed_values (P := ProbeProgramme a b P s t) δ
  rw [fully_selected_resolvent_empty h (reverse_selected a b P s t)] at hv
  simpa [LabelledClause.values] using hv

private theorem probe_closed_of_nil [DecidableEq Symbol] {δ : Interaction (Option ι)}
    (h : (EnrichedObject.embed (ProbeProgramme a b P s t)).Accepted (probeSelection a b) δ)
    (he : (EnrichedObject.embed (ProbeProgramme a b P s t)).residual δ = []) :
    δ.Accepted (ProbeProgramme a b P s t) (probeSelection a b) .closed := by
  have ha := EnrichedObject.accepted_embed.mp h
  refine ⟨ha.admissible,ha.solvable,?_⟩
  intro o l hl _
  by_contra hn
  have hi := Interaction.literal_eq_some.mp hl
  have hu := Interaction.mem_unlinked.mpr ⟨Interaction.mem_occurrences_of_item_eq_some hi,hn⟩
  have hr := EnrichedObject.residual_embed_values (P := ProbeProgramme a b P s t) δ
  rw [he] at hr
  have hm : ∃ x, x ∈ δ.resolvent (ProbeProgramme a b P s t) := by
    unfold Interaction.resolvent Interaction.resolventWith
    refine ⟨((Item.literal l).rename (slot o.inst)).subst
      ((δ.unifier (ProbeProgramme a b P s t)).getD Term.var), ?_⟩
    apply List.mem_filterMap.mpr
    exact ⟨o, hu, by rw [hi]; rfl⟩
  rw [← hr] at hm
  simp [LabelledClause.values] at hm

variable [DecidableEq Symbol]

noncomputable def toProbeScalar (c : ProbeClass a b P s t) : ProbeScalar a b P s t := by
  let δ := Execution.rep (ProbeProgramme a b P s t) (probeSelection a b) .closed c
  let h := Execution.rep_accepted (ProbeProgramme a b P s t) (probeSelection a b) .closed c
  let he := probe_embed_of_closed h
  refine ⟨EnrichedExecution.mk _ _ δ he,?_⟩
  have hv := EnrichedExecution.residual_mk _ _ δ he
  rw [probe_residual_nil h] at hv
  exact hv.symm

noncomputable def fromProbeScalar (c : ProbeScalar a b P s t) : ProbeClass a b P s t := by
  let δ := EnrichedExecution.rep (EnrichedObject.embed (ProbeProgramme a b P s t))
    (probeSelection a b) c.val
  let h := EnrichedExecution.rep_accepted (EnrichedObject.embed (ProbeProgramme a b P s t))
    (probeSelection a b) c.val
  have he : (EnrichedObject.embed (ProbeProgramme a b P s t)).residual δ = [] :=
    labelled_variant_nil _ c.property
  exact Execution.mk _ _ .closed δ (probe_closed_of_nil h he)

theorem from_to_probe (c : ProbeClass a b P s t) :
    fromProbeScalar (toProbeScalar c) = c := by
  let δ := Execution.rep (ProbeProgramme a b P s t) (probeSelection a b) .closed c
  let h := Execution.rep_accepted (ProbeProgramme a b P s t) (probeSelection a b) .closed c
  have hi := EnrichedExecution.isomorphic_rep _ _ δ (probe_embed_of_closed h)
  calc fromProbeScalar (toProbeScalar c) = Execution.mk _ _ .closed δ h := by
        apply Quotient.sound
        exact Interaction.Isomorphic.symm hi
    _ = c := Execution.mk_out _ _ _ c

theorem to_from_probe (c : ProbeScalar a b P s t) :
    toProbeScalar (fromProbeScalar c) = c := by
  let δ := EnrichedExecution.rep (EnrichedObject.embed (ProbeProgramme a b P s t))
    (probeSelection a b) c.val
  let h := EnrichedExecution.rep_accepted (EnrichedObject.embed (ProbeProgramme a b P s t))
    (probeSelection a b) c.val
  have he : (EnrichedObject.embed (ProbeProgramme a b P s t)).residual δ = [] :=
    labelled_variant_nil _ c.property
  have hi := Execution.isomorphic_rep _ _ .closed δ (probe_closed_of_nil h he)
  apply Subtype.ext
  calc (toProbeScalar (fromProbeScalar c)).val = EnrichedExecution.mk _ _ δ h := by
        apply Quotient.sound
        exact Interaction.Isomorphic.symm hi
    _ = c.val := EnrichedExecution.mk_rep _ _ c.val

noncomputable def probeScalarEquiv :
    ProbeClass a b P s t ≃ ProbeScalar a b P s t where
  toFun := toProbeScalar
  invFun := fromProbeScalar
  left_inv := from_to_probe
  right_inv := to_from_probe

/-- The closed quotient sum computes the actual empty-residual
coefficient of the embedded programme, with the original groupoid weights. -/
theorem weightedExecution_probe_scalar (w : ι → ℝ≥0∞) (q : ℝ≥0∞) :
    weightedExecution (EnrichedObject.embed (ProbeProgramme a b P s t))
      (fun i => i.elim q w) (probeSelection a b) [] = scalarSum a b P s t w q := by
  let e : ProbeClass a b P s t ≃ ProbeScalar a b P s t := probeScalarEquiv
  let W : ProbeScalar a b P s t → ℝ≥0∞ := fun c =>
    groupoidWeight (fun i => i.elim q w) (EnrichedExecution.rep _ _ c.val)
  change (∑' c, W c) = _
  rw [← e.tsum_eq W]
  unfold scalarSum
  apply tsum_congr
  intro c
  exact groupoidWeight_rep_mk _ _ _ (probe_embed_of_closed (Execution.rep_accepted _ _ _ c))

theorem weightedExecution_probe_finite_iff [Fintype (Matching P s t)] (hne : a ≠ b)
    (hs : GroundTerm s) (ht : GroundTerm t) (w : ι → ℝ≥0∞) (q : ℝ≥0∞) :
    weightedExecution (EnrichedObject.embed (ProbeProgramme a b P s t))
      (fun i => i.elim q w) (probeSelection a b) [] < ∞ ↔
        q * (∑ i : Matching P s t,w i.val) < 1 := by
  rw [weightedExecution_probe_scalar,scalarSum_finite_iff hne hs ht]


/-- Rational reverse probes determine the total pair weight directly
through the actual empty-residual coefficient of enriched execution.
The two source index types need not agree. -/
theorem weightedExecution_rational_tomography {κ : Type u}
    {Q : κ → Term Symbol × Term Symbol}
    [Fintype (Matching P s t)] [Fintype (Matching Q s t)]
    (hne : a ≠ b) (hs : GroundTerm s) (ht : GroundTerm t)
    (w : ι → ℝ≥0∞) (v : κ → ℝ≥0∞)
    (h : ∀ q : ℚ, 0 < q →
      (weightedExecution (EnrichedObject.embed (ProbeProgramme a b P s t))
        (fun i => i.elim (ENNReal.ofReal (q : ℝ)) w) (probeSelection a b) [] < ∞ ↔
       weightedExecution (EnrichedObject.embed (ProbeProgramme a b Q s t))
        (fun i => i.elim (ENNReal.ofReal (q : ℝ)) v) (probeSelection a b) [] < ∞)) :
    (∑ i : Matching P s t, w i.val) = ∑ j : Matching Q s t, v j.val := by
  apply rational_threshold_ext
  intro q hq
  exact (weightedExecution_probe_finite_iff hne hs ht w _).symm.trans
    ((h q hq).trans (weightedExecution_probe_finite_iff hne hs ht v _))


omit [DecidableEq Symbol] in
/-- An empty source clause has no link endpoints. If it occurs in a
connected admissible interaction, that interaction must consist of
that single instance, with no links. This applies even when the
source has repeated empty clauses at different indices. -/
theorem empty_instance_isolated {J : Type u} {F : J → Clause Symbol}
    {A : Symbol → Prop} {δ : Interaction J}
    (ha : δ.Admissible F A) {n : Nat} {i : J}
    (hi : δ.instances[n]? = some i) (he : F i = []) :
    n = 0 ∧ δ.instances.length = 1 ∧ δ.links = [] := by
  have bad (o : Occurrence) (ho : o.inst = n) (l : Literal Symbol)
      (hl : δ.literal F o = some l) : False := by
    obtain ⟨j,hj,hk⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp hl)
    rw [ho,hi] at hj
    have hji : j = i := Option.some.inj hj.symm
    subst j
    rw [he] at hk
    simp at hk
  have noAdjacent (x y : Nat) (h : δ.Adjacent x y) : x ≠ n ∧ y ≠ n := by
    obtain ⟨l,hl,hxy⟩ := h
    obtain ⟨p,q,hp,hq,_,_⟩ := ha.complementary l hl
    rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨fun e => bad l.1 (hx.trans e) p hp, fun e => bad l.2 (hy.trans e) q hq⟩
    · exact ⟨fun e => bad l.2 (hy.trans e) q hq, fun e => bad l.1 (hx.trans e) p hp⟩
  have reaches_iff {x y : Nat} (h : δ.Reaches x y) : x = n ↔ y = n := by
    induction h with
    | refl => rfl
    | tail _ hxy ih =>
      exact ⟨fun hx => False.elim ((noAdjacent _ _ hxy).1 (ih.mp hx)),
        fun hy => False.elim ((noAdjacent _ _ hxy).2 hy)⟩
  have hn : n < δ.instances.length := (List.getElem?_eq_some_iff.mp hi).1
  have hzero : 0 = n := (reaches_iff (ha.connected n hn)).mpr rfl
  have hlen : δ.instances.length = 1 := by
    by_contra hne
    have h1 : 1 < δ.instances.length := by omega
    have h' := (reaches_iff (ha.connected 1 h1)).mp hzero
    omega
  refine ⟨hzero.symm,hlen,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  intro l hl
  obtain ⟨p,_,hp,_,_,_⟩ := ha.complementary l hl
  have hlt := Interaction.inst_lt_of_literal_eq_some hp
  exact bad l.1 (by omega) p hp


/-! ## Scalar classes as a disjoint union

The existing module union theorem already provides the exhaustive
decomposition at structural maximality. Empty clauses contribute no
private literals; their own selection can be empty. -/

abbrev EmptyProgramme (J : Type u) (Symbol : Type v) : J → Clause Symbol :=
  fun _ => []

abbrev EmptyClass (J : Type u) (Symbol : Type v) :=
  Execution (EmptyProgramme J Symbol) (fun _ => False) .maximal

omit [DecidableEq Symbol] in
theorem empty_singleton_accepted (J : Type u) (i : J) :
    (⟨[i], []⟩ : Interaction J).Accepted (EmptyProgramme J Symbol)
      (fun _ => False) .maximal := by
  refine ⟨⟨by simp, ?_, by simp [Interaction.endpoints], ?_⟩, ⟨Term.var, ?_⟩, ?_⟩
  · intro l hl
    cases hl
  · intro n hn
    change n < 1 at hn
    have he : n = 0 := by omega
    rw [he]
    exact .refl 0
  · intro e he
    cases he
  · intro o l hl hr
    exact False.elim hr.1

def emptyClass {J : Type u} (i : J) : EmptyClass J Symbol :=
  Execution.mk _ _ _ ⟨[i], []⟩ (empty_singleton_accepted J i)

omit [DecidableEq Symbol] in
theorem emptyClass_injective (J : Type u) :
    Function.Injective (emptyClass (Symbol := Symbol) (J := J)) := by
  intro i j h
  obtain ⟨e⟩ := Quotient.exact h
  have hlt : e.toFun 0 < 1 := e.toFun_lt 0 (by change 0 < 1; omega)
  have he : e.toFun 0 = 0 := by omega
  have hl := e.label 0 (by change 0 < 1; omega)
  rw [he] at hl
  exact (Option.some.inj hl).symm

omit [DecidableEq Symbol] in
theorem emptyClass_surjective (J : Type u) :
    Function.Surjective (emptyClass (Symbol := Symbol) (J := J)) := by
  intro c
  let δ := Execution.rep (EmptyProgramme J Symbol) (fun _ => False) .maximal c
  have ha := Execution.rep_accepted (EmptyProgramme J Symbol) (fun _ => False) .maximal c
  have hh : ∃ i, δ.instances[0]? = some i := by
    cases h : δ.instances with
    | nil => exact False.elim (ha.admissible.nonempty h)
    | cons i is => exact ⟨i, rfl⟩
  obtain ⟨i, hi⟩ := hh
  obtain ⟨_, hl, he⟩ := empty_instance_isolated ha.admissible hi rfl
  change δ.instances.length = 1 at hl
  change δ.links = [] at he
  have hinst : δ.instances = [i] := by
    cases h : δ.instances with
    | nil => simp [h] at hi
    | cons j js =>
        have hj : j = i := by simpa [h] using hi
        have hjs : js = [] := by simpa [h] using hl
        rw [hj, hjs]
  have hd : δ = ⟨[i], []⟩ := by
    cases hδ : δ with
    | mk I L =>
      rw [hδ] at hinst he
      change I = [i] at hinst
      change L = [] at he
      subst I
      subst L
      rfl
  refine ⟨i, ?_⟩
  have hm : Execution.mk (EmptyProgramme J Symbol) (fun _ => False) .maximal δ ha = c :=
    Execution.mk_out _ _ _ c
  unfold emptyClass
  rw [← hm]
  apply Quotient.sound
  change Interaction.Isomorphic (⟨[i], []⟩ : Interaction J) δ
  rw [hd]
  exact Interaction.Isomorphic.refl _

noncomputable def emptyClassEquiv (J : Type u) : J ≃ EmptyClass J Symbol :=
  Equiv.ofBijective emptyClass ⟨emptyClass_injective J, emptyClass_surjective J⟩

/-- All scalar indices survive as distinct classes; the other summand
contains the original maximal probe execution (including any nonempty
residuals, which will subsequently be removed by the scalar fibre). -/
noncomputable def probeUnionEquiv (J : Type u) :
    (Execution (ProbeProgramme a b P s t) (probeSelection a b) .maximal ⊕ J) ≃
    Execution (Sum.elim (ProbeProgramme a b P s t) (EmptyProgramme J Symbol))
      (fun z => probeSelection a b z ∨ False) .maximal := by
  let h₁ : ∀ (i : Option ι) (l : Literal Symbol),
      Item.literal l ∈ ProbeProgramme a b P s t i → ¬ False := fun _ _ _ => id
  let h₂ : ∀ (j : J) (l : Literal Symbol),
      Item.literal l ∈ EmptyProgramme J Symbol j → ¬ probeSelection a b l.symbol := by
    intro j l h
    cases h
  exact (Equiv.sumCongr (Equiv.refl _) (emptyClassEquiv (Symbol := Symbol) J)).trans
    (Equiv.ofBijective (EnrichedObject.unionClass h₁ h₂)
      ⟨EnrichedObject.unionClass_injective h₁ h₂, EnrichedObject.unionClass_surjective h₁ h₂⟩)


/-- Injectively relabelling source indices preserves automorphisms,
not just the existence of an isomorphism. -/
noncomputable def reindexAutEquiv {J : Type u} {K : Type u'} (f : J → K)
    (hf : Function.Injective f) (δ : Interaction J) :
    InstanceIso δ δ ≃ InstanceIso (δ.reindex f) (δ.reindex f) := by
  let e : Fin δ.instances.length ≃ Fin (δ.reindex f).instances.length :=
    finCongr (by simp)
  have he (n : Fin δ.instances.length) : (e n).val = n.val := rfl
  have hs (n : Fin (δ.reindex f).instances.length) : (e.symm n).val = n.val := rfl
  let F (g : InstanceIso δ δ) : InstanceIso (δ.reindex f) (δ.reindex f) := {
    toEquiv := e.symm.trans (g.toEquiv.trans e)
    index_eq := by
      intro n
      change (δ.instances.map f)[(e (g.toEquiv (e.symm n))).val] =
        (δ.instances.map f)[n.val]
      rw [List.getElem_map, List.getElem_map]
      exact congrArg f (g.index_eq (e.symm n))
    linked_iff := by
      intro n m p q
      simpa only [Equiv.trans_apply, Interaction.Linked, Interaction.reindex_links, he, hs] using
        g.linked_iff (e.symm n) (e.symm m) p q }
  let G (g : InstanceIso (δ.reindex f) (δ.reindex f)) : InstanceIso δ δ := {
    toEquiv := e.trans (g.toEquiv.trans e.symm)
    index_eq := by
      intro n
      apply hf
      have h := g.index_eq (e n)
      change (δ.instances.map f)[(g.toEquiv (e n)).val] =
        (δ.instances.map f)[(e n).val] at h
      rw [List.getElem_map, List.getElem_map] at h
      exact h
    linked_iff := by
      intro n m p q
      simpa only [Equiv.trans_apply, Interaction.Linked, Interaction.reindex_links, he, hs] using
        g.linked_iff (e n) (e m) p q }
  refine ⟨F, G, ?_, ?_⟩
  · intro g
    apply InstanceIso.ext
    apply Equiv.ext
    intro n
    change e.symm (e (g.toEquiv (e.symm (e n)))) = g.toEquiv n
    rw [e.symm_apply_apply, e.symm_apply_apply]
  · intro g
    apply InstanceIso.ext
    apply Equiv.ext
    intro n
    change e (e.symm (g.toEquiv (e (e.symm n)))) = g.toEquiv n
    rw [e.apply_symm_apply, e.apply_symm_apply]

theorem groupoidWeight_reindex_injective {J : Type u} {K : Type u'} (f : J → K)
    (hf : Function.Injective f) (δ : Interaction J) (w : K → ℝ≥0∞) :
    groupoidWeight w (δ.reindex f) = groupoidWeight (w ∘ f) δ := by
  have ha : InstanceIso.autCard (δ.reindex f) = InstanceIso.autCard δ :=
    (Nat.card_congr (reindexAutEquiv f hf δ)).symm
  rw [groupoidWeight,groupoidWeight,ha]
  simp [interactionWeight,List.map_map,Function.comp_def]

theorem groupoidWeight_empty_singleton {J : Type u} (w : J → ℝ≥0∞) (i : J) :
    groupoidWeight w (⟨[i], []⟩ : Interaction J) = w i := by
  have ha : InstanceIso.autCard (⟨[i], []⟩ : Interaction J) = 1 := by
    apply InstanceIso.autCard_eq_one_iff.mpr
    intro f n
    apply Fin.ext
    have h₁ := n.isLt
    have h₂ := (f.toEquiv n).isLt
    change n.val < 1 at h₁
    change (f.toEquiv n).val < 1 at h₂
    omega
  simp [groupoidWeight,interactionWeight,ha]


/-! ## Weighted module union, read at a labelled coefficient -/

noncomputable def moduleTerm {J : Type u} (F : J → Clause Symbol)
    (A : Symbol → Prop) (w : J → ℝ≥0∞) (R : LabelledClause Symbol)
    (c : Execution F A .maximal) : ℝ≥0∞ := by
  classical
  exact if LabelledClause.Variant ((EnrichedObject.ofModule F A).clauses c) R
    then groupoidWeight w (Execution.rep F A .maximal c) else 0

private theorem weightedExecution_embed_moduleTerm {J : Type u}
    (F : J → Clause Symbol) (A : Symbol → Prop) (w : J → ℝ≥0∞)
    (R : LabelledClause Symbol) :
    weightedExecution (EnrichedObject.embed F) w A R =
      ∑' c : Execution F A .maximal, moduleTerm F A w R c := by
  classical
  let X := EnrichedObject.embed F
  let e : EnrichedExecution X A ≃ Execution F A .maximal :=
    ⟨EnrichedObject.embedClass rfl A, EnrichedObject.embedClassInv rfl A,
     EnrichedObject.embedClassInv_embedClass rfl, EnrichedObject.embedClass_embedClassInv rfl⟩
  rw [weightedExecution_eq_tsum]
  rw [← e.symm.tsum_eq (fun c : EnrichedExecution X A =>
    {c | LabelledClause.Variant (EnrichedExecution.residual X A c) R}.indicator
      (fun c => groupoidWeight w (EnrichedExecution.rep X A c)) c)]
  apply tsum_congr
  intro c
  let δ := Execution.rep F A .maximal c
  let h := Execution.rep_accepted F A .maximal c
  let h' := EnrichedObject.accepted_embed.mpr h
  have hc : Execution.mk F A .maximal δ h = c := Execution.mk_out _ _ _ c
  have hm : e.symm c = EnrichedExecution.mk X A δ h' := by
    rw [← hc]
    rfl
  have hv := EnrichedExecution.residual_mk X A δ h'
  have hv' : LabelledClause.Variant (EnrichedExecution.residual X A (e.symm c)) R ↔
      LabelledClause.Variant ((EnrichedObject.ofModule F A).clauses c) R := by
    rw [hm]
    exact ⟨fun hR => hv.trans hR, fun hR => hv.symm.trans hR⟩
  have hw : groupoidWeight w (EnrichedExecution.rep X A (e.symm c)) =
      groupoidWeight w δ := by
    rw [hm]
    exact groupoidWeight_rep_mk X w A h'
  unfold moduleTerm
  rw [Set.indicator_apply, hw]
  simp only [Set.mem_ofPred_eq]
  by_cases hp : LabelledClause.Variant ((EnrichedObject.ofModule F A).clauses c) R
  · rw [ite_eq_left hp, ite_eq_left (hv'.mpr hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hR => hp (hv'.mp hR))]

private theorem moduleTerm_union_inl {J K : Type u} {F : J → Clause Symbol}
    {G : K → Clause Symbol} {A B : Symbol → Prop}
    (h₁ : ∀ i l, Item.literal l ∈ F i → ¬ B l.symbol)
    (h₂ : ∀ j l, Item.literal l ∈ G j → ¬ A l.symbol)
    (w : J → ℝ≥0∞) (v : K → ℝ≥0∞) (R : LabelledClause Symbol)
    (c : Execution F A .maximal) :
    moduleTerm (Sum.elim F G) (fun z => A z ∨ B z) (Sum.elim w v) R
        (EnrichedObject.unionClass h₁ h₂ (.inl c)) = moduleTerm F A w R c := by
  classical
  let δ := Execution.rep F A .maximal c
  let h := Execution.rep_accepted F A .maximal c
  have hc : Execution.mk F A .maximal δ h = c := Execution.mk_out _ _ _ c
  have ha := (EnrichedObject.accepted_union_inl h₁ h₂).mpr h
  have hi := Execution.isomorphic_rep _ _ .maximal (δ.reindex Sum.inl) ha
  have hw : groupoidWeight (Sum.elim w v) (Execution.rep _ _ .maximal
      (EnrichedObject.unionClass h₁ h₂ (.inl c))) = groupoidWeight w δ := by
    rw [← hc, EnrichedObject.unionClass_inl]
    rw [groupoidWeight_eq_of_isomorphic (linksAtInstances_of_admissible ha.admissible)
      (linksAtInstances_of_admissible (Execution.rep_accepted _ _ _ _).admissible) hi]
    exact groupoidWeight_reindex_injective Sum.inl Sum.inl_injective δ (Sum.elim w v)
  have hv := EnrichedObject.ofModule_union_clauses h₁ h₂ (.inl c)
  change LabelledClause.Variant ((EnrichedObject.ofModule F A).clauses c)
    ((EnrichedObject.ofModule (Sum.elim F G) (fun z => A z ∨ B z)).clauses
      (EnrichedObject.unionClass h₁ h₂ (.inl c))) at hv
  unfold moduleTerm
  rw [hw]
  by_cases hp : LabelledClause.Variant ((EnrichedObject.ofModule F A).clauses c) R
  · rw [ite_eq_left hp, ite_eq_left (hv.symm.trans hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hR => hp (hv.trans hR))]

private theorem moduleTerm_union_inr {J K : Type u} {F : J → Clause Symbol}
    {G : K → Clause Symbol} {A B : Symbol → Prop}
    (h₁ : ∀ i l, Item.literal l ∈ F i → ¬ B l.symbol)
    (h₂ : ∀ j l, Item.literal l ∈ G j → ¬ A l.symbol)
    (w : J → ℝ≥0∞) (v : K → ℝ≥0∞) (R : LabelledClause Symbol)
    (c : Execution G B .maximal) :
    moduleTerm (Sum.elim F G) (fun z => A z ∨ B z) (Sum.elim w v) R
        (EnrichedObject.unionClass h₁ h₂ (.inr c)) = moduleTerm G B v R c := by
  classical
  let δ := Execution.rep G B .maximal c
  let h := Execution.rep_accepted G B .maximal c
  have hc : Execution.mk G B .maximal δ h = c := Execution.mk_out _ _ _ c
  have ha := (EnrichedObject.accepted_union_inr h₁ h₂).mpr h
  have hi := Execution.isomorphic_rep _ _ .maximal (δ.reindex Sum.inr) ha
  have hw : groupoidWeight (Sum.elim w v) (Execution.rep _ _ .maximal
      (EnrichedObject.unionClass h₁ h₂ (.inr c))) = groupoidWeight v δ := by
    rw [← hc, EnrichedObject.unionClass_inr]
    rw [groupoidWeight_eq_of_isomorphic (linksAtInstances_of_admissible ha.admissible)
      (linksAtInstances_of_admissible (Execution.rep_accepted _ _ _ _).admissible) hi]
    exact groupoidWeight_reindex_injective Sum.inr Sum.inr_injective δ (Sum.elim w v)
  have hv := EnrichedObject.ofModule_union_clauses h₁ h₂ (.inr c)
  change LabelledClause.Variant ((EnrichedObject.ofModule G B).clauses c)
    ((EnrichedObject.ofModule (Sum.elim F G) (fun z => A z ∨ B z)).clauses
      (EnrichedObject.unionClass h₁ h₂ (.inr c))) at hv
  unfold moduleTerm
  rw [hw]
  by_cases hp : LabelledClause.Variant ((EnrichedObject.ofModule G B).clauses c) R
  · rw [ite_eq_left hp, ite_eq_left (hv.symm.trans hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hR => hp (hv.trans hR))]

/-- Weighted execution of disjoint private modules is additive at
every labelled residual coefficient, not only at the empty clause. -/
theorem weightedExecution_embed_disjoint_union {J K : Type u}
    {F : J → Clause Symbol} {G : K → Clause Symbol} {A B : Symbol → Prop}
    (h₁ : ∀ i l, Item.literal l ∈ F i → ¬ B l.symbol)
    (h₂ : ∀ j l, Item.literal l ∈ G j → ¬ A l.symbol)
    (w : J → ℝ≥0∞) (v : K → ℝ≥0∞) (R : LabelledClause Symbol) :
    weightedExecution (EnrichedObject.embed (Sum.elim F G)) (Sum.elim w v)
      (fun z => A z ∨ B z) R =
      weightedExecution (EnrichedObject.embed F) w A R +
      weightedExecution (EnrichedObject.embed G) v B R := by
  rw [weightedExecution_embed_moduleTerm, weightedExecution_embed_moduleTerm,
    weightedExecution_embed_moduleTerm]
  let e := Equiv.ofBijective (EnrichedObject.unionClass h₁ h₂)
    ⟨EnrichedObject.unionClass_injective h₁ h₂, EnrichedObject.unionClass_surjective h₁ h₂⟩
  let W := moduleTerm (Sum.elim F G) (fun z => A z ∨ B z) (Sum.elim w v) R
  change (∑' c, W c) = _
  rw [← e.tsum_eq W, CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  congr 1
  · apply tsum_congr
    exact moduleTerm_union_inl h₁ h₂ w v R
  · apply tsum_congr
    exact moduleTerm_union_inr h₁ h₂ w v R


/-- An empty-clause family contributes precisely its indexed weight sum. -/
theorem weightedExecution_empty {J : Type u} (v : J → ℝ≥0∞) :
    weightedExecution (EnrichedObject.embed (EmptyProgramme J Symbol)) v
      (fun _ => False) [] = ∑' j, v j := by
  classical
  rw [weightedExecution_embed_moduleTerm]
  let e := emptyClassEquiv (Symbol := Symbol) J
  let W := moduleTerm (EmptyProgramme J Symbol) (fun _ => False) v []
  change (∑' c, W c) = _
  rw [← e.tsum_eq W]
  apply tsum_congr
  intro j
  let δ : Interaction J := ⟨[j], []⟩
  let h := empty_singleton_accepted (Symbol := Symbol) J j
  change moduleTerm (EmptyProgramme J Symbol) (fun _ => False) v []
    (Execution.mk _ _ _ δ h) = v j
  have hr : (EnrichedObject.embed (EmptyProgramme J Symbol)).residual δ = [] := by
    have hv := EnrichedObject.residual_embed_values (P := EmptyProgramme J Symbol) δ
    have hn : δ.resolvent (EmptyProgramme J Symbol) = [] := by
      simp [δ, Interaction.resolvent, Interaction.resolventWith, Interaction.unlinked,
        Interaction.occurrences, Interaction.endpoints, EmptyProgramme]
    rw [hn] at hv
    simpa [LabelledClause.values] using hv
  have hp := EnrichedObject.ofModule_clauses_mk h
  rw [hr] at hp
  have hi := Execution.isomorphic_rep _ _ .maximal δ h
  unfold moduleTerm
  rw [ite_eq_left hp.symm]
  rw [groupoidWeight_eq_of_isomorphic (linksAtInstances_of_admissible h.admissible)
    (linksAtInstances_of_admissible (Execution.rep_accepted _ _ _ _).admissible) hi]
  exact groupoidWeight_empty_singleton v j

/-- Actual weighted coefficient with an arbitrary indexed family of
source scalars; its total may be finite or infinite. -/
theorem weightedExecution_probe_offset {J : Type u} [Fintype (Matching P s t)]
    (hne : a ≠ b) (hs : GroundTerm s) (ht : GroundTerm t)
    (w : ι → ℝ≥0∞) (q : ℝ≥0∞) (v : J → ℝ≥0∞) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (ProbeProgramme a b P s t) (EmptyProgramme J Symbol)))
      (Sum.elim (fun i => i.elim q w) v) (fun z => probeSelection a b z ∨ False) [] =
      logSeries (q * ∑ i : Matching P s t, w i.val) + ∑' j, v j := by
  have h₁ : ∀ (i : Option ι) (l : Literal Symbol),
      Item.literal l ∈ ProbeProgramme a b P s t i → ¬ False := fun _ _ _ => id
  have h₂ : ∀ (j : J) (l : Literal Symbol),
      Item.literal l ∈ EmptyProgramme J Symbol j → ¬ probeSelection a b l.symbol := by
    intro j l h
    cases h
  rw [weightedExecution_embed_disjoint_union h₁ h₂, weightedExecution_empty,
    weightedExecution_probe_scalar, scalarSum_eq_series hne hs ht]

/-- A finite scalar offset does not alter the rational probe threshold. -/
theorem weightedExecution_probe_offset_finite_iff {J : Type u}
    [Fintype (Matching P s t)] (hne : a ≠ b) (hs : GroundTerm s) (ht : GroundTerm t)
    (w : ι → ℝ≥0∞) (q : ℝ≥0∞) (v : J → ℝ≥0∞) (hv : (∑' j, v j) < ∞) :
    weightedExecution
      (EnrichedObject.embed (Sum.elim (ProbeProgramme a b P s t) (EmptyProgramme J Symbol)))
      (Sum.elim (fun i => i.elim q w) v) (fun z => probeSelection a b z ∨ False) [] < ∞ ↔
      q * (∑ i : Matching P s t, w i.val) < 1 := by
  rw [weightedExecution_probe_offset hne hs ht, add_comm]
  exact finite_offset_threshold hv _


/-- Finiteness tomography remains valid with independent finite
source scalar offsets, even for infinite families of scalar indices. -/
theorem weightedExecution_offset_tomography {K J L : Type u}
    {Q : K → Term Symbol × Term Symbol}
    [Fintype (Matching P s t)] [Fintype (Matching Q s t)]
    (hne : a ≠ b) (hs : GroundTerm s) (ht : GroundTerm t)
    (w : ι → ℝ≥0∞) (v : K → ℝ≥0∞)
    (c : J → ℝ≥0∞) (d : L → ℝ≥0∞)
    (hc : (∑' j, c j) < ∞) (hd : (∑' l, d l) < ∞)
    (h : ∀ q : ℚ, 0 < q →
      (weightedExecution
        (EnrichedObject.embed (Sum.elim (ProbeProgramme a b P s t) (EmptyProgramme J Symbol)))
        (Sum.elim (fun i => i.elim (ENNReal.ofReal (q : ℝ)) w) c)
        (fun z => probeSelection a b z ∨ False) [] < ∞ ↔
       weightedExecution
        (EnrichedObject.embed (Sum.elim (ProbeProgramme a b Q s t) (EmptyProgramme L Symbol)))
        (Sum.elim (fun i => i.elim (ENNReal.ofReal (q : ℝ)) v) d)
        (fun z => probeSelection a b z ∨ False) [] < ∞)) :
    (∑ i : Matching P s t, w i.val) = ∑ j : Matching Q s t, v j.val := by
  apply rational_threshold_ext
  intro q hq
  exact (weightedExecution_probe_offset_finite_iff hne hs ht w _ c hc).symm.trans
    ((h q hq).trans (weightedExecution_probe_offset_finite_iff hne hs ht v _ d hd))

end QuantitativeCycle
end Contraction
