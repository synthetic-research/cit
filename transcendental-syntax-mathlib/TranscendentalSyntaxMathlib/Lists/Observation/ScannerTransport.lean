import TranscendentalSyntaxMathlib.Lists.Observation.Zeta
import TranscendentalSyntaxMathlib.Lists.Observation.Focus
import TranscendentalSyntax.Ground.PairBasis
import TranscendentalSyntax.Width.Scanner.Cycles
import TranscendentalSyntax.Width.SplitScanner.Scalar
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Adequacy

/-!
# Weighted scanner transport

Compute the canonical residual rank, actual hidden scanner weight,
scalar-only erasure and invariance under clause renaming.
-/
namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax GroundBasis GroundSemantics
open scoped BigOperators ENNReal NNReal
universe v w
variable {Symbol : Type v} {M : Type w}

/-! ## Ranks of `w E_broad + w' E_fine` (Theorem 4.25, RES-043)

This is a statement about the two public patterns as a finite
weighted presentation. The coefficients that weighted execution of the
scanner gives them are computed below.
-/
section ScannerResidual
open ResourceScanner ResourceOverlay ResourceClosure

def scannerBroadPair (D : Nat) : GroundProbe.Pair Sym :=
  (record D 0 .enter (.var 0) (.symbol .stop),
   record D 0 .done (.var 0) (.symbol .stop))

def scannerFinePair (D : Nat) : GroundProbe.Pair Sym :=
  (template D .enter,template D .done)

def scannerResidualPairs (D : Nat) : Bool → GroundProbe.Pair Sym
  | false => scannerBroadPair D
  | true => scannerFinePair D

private theorem scanner_pad_subst (n : Nat) (t : T) (ρ : Nat → T) :
    (padN n t).subst ρ = padN n (t.subst ρ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [padN,Term.subst_pair,Term.subst_symbol,ih]

private theorem scanner_ballast_subst (D i : Nat) (ρ : Nat → T) :
    (ballast D i).subst ρ = ballast D i := by
  unfold ballast
  rw [scanner_pad_subst,Term.subst_symbol]

private theorem scanner_record_subst (D i : Nat) (q : Phase) (F C : T) (ρ : Nat → T) :
    (record D i q F C).subst ρ = record D i q (F.subst ρ) (C.subst ρ) := by
  simp only [record,Term.subst_pair,Term.subst_symbol,scanner_ballast_subst,scanner_pad_subst]

theorem scanner_fine_instance_broad (D : Nat) :
    Instance (pack (scannerFinePair D)) (pack (scannerBroadPair D)) := by
  apply (pack_instance _ _).mpr
  refine ⟨fun _ => fullTree D 0,?_,?_⟩ <;>
    simp only [scannerFinePair,scannerBroadPair,template,scanner_record_subst,
      Term.subst_var,Term.subst_symbol]

theorem scanner_broad_measure (D : Nat) :
    leftHoles (pack (scannerBroadPair D)) = 1 := by
  change holes (record D 0 .enter (.var 0) (.symbol .stop)) = 1
  rw [← measure_ones 0]
  simp only [measure_record,ResourceClosure.measure,Nat.add_zero]

theorem scanner_fine_measure (D : Nat) :
    leftHoles (pack (scannerFinePair D)) = 2^D :=
  template_holes D .enter

theorem scanner_residual_presentationRank (D : Nat) :
    presentationRank leftHoles (fun i => pack (scannerResidualPairs D i)) = 2^D := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    cases i with
    | false =>
      change leftHoles (pack (scannerBroadPair D)) ≤ 2^D
      rw [scanner_broad_measure]
      have h : 0 < (2 : Nat)^D := Nat.pow_pos (by decide)
      omega
    | true =>
      change leftHoles (pack (scannerFinePair D)) ≤ 2^D
      rw [scanner_fine_measure]
  · have h := Finset.le_sup
      (f := fun i => leftHoles (pack (scannerResidualPairs D i))) (Finset.mem_univ true)
    change leftHoles (pack (scannerFinePair D)) ≤ _ at h
    rw [scanner_fine_measure] at h
    exact h

/-- The two public scanner patterns have exponential quantitative
rank but qualitative rank one, for every finite positive choice of
their coefficients. No equality of the two coefficients is needed. -/
theorem scanner_residual_rank_gap (D : Nat) (w : Bool → ℝ≥0∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞) :
    normalRank leftHoles (fun i => pack (scannerResidualPairs D i)) w = 2^D ∧
    supportRank leftHoles (fun i => pack (scannerResidualPairs D i)) w = 1 := by
  constructor
  · rw [normalRank_of_finite_positive leftHoles leftHoles_variant _ w hp hf,
      scanner_residual_presentationRank]
  · rw [supportRank_of_dominant leftHoles leftHoles_variant _ w false (hp false) (by
      intro j _
      cases j with
      | false => exact Instance.refl _
      | true => exact scanner_fine_instance_broad D)]
    exact scanner_broad_measure D

/-- All three nonsaturated observational ranks exhibit the gap
against unit saturation on this same public pattern family. -/
theorem scanner_residual_focus_ranks (D : Nat) (w : Bool → ℝ≥0∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞) :
    focusRank .finite leftHoles (scannerResidualPairs D) w 0 = 2^D ∧
    focusRank .goi leftHoles (scannerResidualPairs D) w 0 = 2^D ∧
    focusRank .unit leftHoles (scannerResidualPairs D) w 0 = 2^D ∧
    focusRank .unit leftHoles (scannerResidualPairs D) w 1 = 1 := by
  obtain ⟨hn,hg⟩ := scanner_residual_rank_gap D w hp hf
  simp [focusRank,hn,hg]

end ScannerResidual


/-! ## Accepted interactions of the split scanner: one automorphism each, all isomorphic (Proposition 3.5, RES-015) -/

section ScannerAutomorphisms
open ResourceInteraction ResourceScanner
universe u
variable {H : Type u}

/-- An exhaustive open directed order has no nontrivial instance
automorphism. Fix the unique predecessor-free vertex, then follow
the unique outgoing edge. This proof uses the actual linked relation. -/
theorem ordered_open_autCard_one {F : H → Flow Symbol} {A : Symbol → Prop}
    {δ : Interaction H} {d : Nat} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Admissible (programme F) A)
    (hc : ¬ Edge δ (x d) (x 0)) :
    InstanceIso.autCard δ = 1 := by
  apply InstanceIso.autCard_eq_one_iff.mpr
  intro f n
  let X : (i : Nat) → i ≤ d → Fin δ.instances.length :=
    fun i hi => ⟨x i,ho.1.1 i hi⟩
  have hno (v : Nat) : ¬ Edge δ v (x 0) := by
    intro he
    have hv := start_incoming ho ha he
    exact hc (hv ▸ he)
  have hstart : f.toEquiv (X 0 (Nat.zero_le _)) = X 0 (Nat.zero_le _) := by
    obtain ⟨k,hk,he⟩ := ho.2.1 _ (f.toEquiv (X 0 (Nat.zero_le _))).isLt
    have hk0 : k = 0 := by
      by_contra hne
      have hpred : k-1 < d := by omega
      have hE := ho.1.2.2 (k-1) hpred
      rw [show k-1+1 = k by omega,he] at hE
      let p := f.toEquiv.symm (X (k-1) (by omega))
      have H : Edge δ p.val (x 0) := by
        apply (f.linked_iff p (X 0 (Nat.zero_le _)) 1 0).mpr
        have hp : f.toEquiv p = X (k-1) (by omega) := f.toEquiv.apply_symm_apply _
        rw [hp]
        exact hE
      exact hno _ H
    subst k
    exact Fin.ext he.symm
  have hfix : ∀ i (hi : i ≤ d), f.toEquiv (X i hi) = X i hi := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact hstart
    | succ i ih =>
      intro hi
      have hi' : i ≤ d := by omega
      have he : Edge δ (x i) (x (i+1)) := ho.1.2.2 i (by omega)
      have hE := (f.linked_iff (X i hi') (X (i+1) hi) 1 0).mp he
      rw [ih hi'] at hE
      exact Fin.ext (edge_out ha.disjoint hE he)
  obtain ⟨i,hi,he⟩ := ho.2.1 n.val n.isLt
  have hn : X i hi = n := Fin.ext he
  rw [← hn]
  exact hfix i hi

/-- In particular all accepted interactions of the split scanner
have unit automorphism cardinality, without any positivity or
weight restriction. -/
theorem split_scanner_autCard_one (D : Nat) (δ : Interaction (ResourceScanner.Split.SplitSource D))
    (ha : δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .closed) :
    InstanceIso.autCard δ = 1 := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  exact ordered_open_autCard_one ho ha.admissible (ResourceScanner.Split.no_closed_cycle ho ha)

theorem split_scanner_groupoidWeight (D : Nat) (δ : Interaction (ResourceScanner.Split.SplitSource D))
    (ha : δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .closed)
    (w : ResourceScanner.Split.SplitSource D → ℝ≥0∞) :
    groupoidWeight w δ = interactionWeight w δ := by
  simp [groupoidWeight,split_scanner_autCard_one D δ ha]

/-- The same holds for the scanner `σ_D` of Paper IV, Theorem 3.3: every
accepted interaction of its execution on the hidden symbol, under
completeness, has a single automorphism, since it has no hidden cycle
(`ResourceScanner.no_hidden_cycle`). -/
theorem scanner_autCard_one (D : Nat) (δ : Interaction (ResourceScanner.Source D))
    (ha : δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.selected .closed) :
    InstanceIso.autCard δ = 1 := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  exact ordered_open_autCard_one ho ha.admissible
    (ResourceScanner.no_hidden_cycle ho ha.admissible ha.solvable)

/-- **The weight `1`** (Paper IV, Theorem 3.3(2), RES-013): with each flow of
the scanner at the weight `1`, every accepted interaction of its execution on
the hidden symbol, under completeness, has the weight
`w(Γ) / |Aut Γ| = 1`. With `ResourceScanner.scanner_one_class` (exactly one
class) and `ResourceScanner.class_resolvent_variant` (its residual is
`E_fine`), the execution is `E_fine` with the weight `1`. -/
theorem scanner_groupoidWeight_one (D : Nat) (δ : Interaction (ResourceScanner.Source D))
    (ha : δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.selected .closed) :
    groupoidWeight (fun _ => 1) δ = 1 := by
  simp [groupoidWeight,interactionWeight,scanner_autCard_one D δ ha]


/-- An exhaustive order enumerates all instances bijectively. -/
noncomputable def orderEquiv {δ : Interaction H} {d : Nat} {x : Nat → Nat}
    (ho : Order δ d x) : Fin (d+1) ≃ Fin δ.instances.length :=
  Equiv.ofBijective (fun i => ⟨x i,ho.1.1 i (by omega)⟩) (by
    constructor
    · intro i j h
      exact Fin.ext (ho.1.2.1 i (by omega) j (by omega) (congrArg Fin.val h))
    · intro n
      obtain ⟨i,hi,he⟩ := ho.2.1 n.val n.isLt
      exact ⟨⟨i,by omega⟩,Fin.ext he⟩)

theorem orderEquiv_val {δ : Interaction H} {d : Nat} {x : Nat → Nat}
    (ho : Order δ d x) (i : Fin (d+1)) :
    (orderEquiv ho i).val = x i := rfl

theorem ordered_open_edge_iff {δ : Interaction H} {d : Nat} {x : Nat → Nat}
    (ho : Order δ d x) (hc : ¬ Edge δ (x d) (x 0))
    (i j : Fin (d+1)) :
    Edge δ (x i) (x j) ↔ i.val < d ∧ j.val = i.val+1 := by
  constructor
  · intro h
    rcases ho.2.2 i (by omega) j (by omega) h with he | ⟨hi,hj⟩
    · exact he
    · exact False.elim (hc (by simpa only [hi,hj] using h))
  · rintro ⟨hi,hj⟩
    rw [hj]
    exact ho.1.2.2 i hi

/-- Every link of a two-literal programme is a directed edge or its
reverse, with the corresponding literal positions. -/
theorem ordered_link_shape_iff {F : H → Flow Symbol} {A : Symbol → Prop}
    {δ : Interaction H} (ha : δ.Admissible (programme F) A)
    (n m p q : Nat) :
    δ.Linked ⟨n,p⟩ ⟨m,q⟩ ↔
      (p = 1 ∧ q = 0 ∧ Edge δ n m) ∨ (p = 0 ∧ q = 1 ∧ Edge δ m n) := by
  constructor
  · intro h
    have hs : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by
      rcases h with h | h
      · rcases link_shape ha h with h' | h'
        · exact Or.inl ⟨congrArg Occurrence.pos h'.1,congrArg Occurrence.pos h'.2⟩
        · exact Or.inr ⟨congrArg Occurrence.pos h'.1,congrArg Occurrence.pos h'.2⟩
      · rcases link_shape ha h with h' | h'
        · exact Or.inr ⟨congrArg Occurrence.pos h'.2,congrArg Occurrence.pos h'.1⟩
        · exact Or.inl ⟨congrArg Occurrence.pos h'.2,congrArg Occurrence.pos h'.1⟩
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl,h⟩
    · exact Or.inr ⟨rfl,rfl,Interaction.Linked.symm h⟩
  · rintro (⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩)
    · exact h
    · exact Interaction.Linked.symm h

/-- Equal ordered source labels determine an actual instance
isomorphism of exhaustive open two-literal interactions. -/
noncomputable def ordered_open_iso {F : H → Flow Symbol} {A : Symbol → Prop}
    {δ γ : Interaction H} {d : Nat} {x y : Nat → Nat}
    (ho : Order δ d x) (hg : Order γ d y)
    (ha : δ.Admissible (programme F) A) (hb : γ.Admissible (programme F) A)
    (hc : ¬ Edge δ (x d) (x 0)) (hd : ¬ Edge γ (y d) (y 0))
    (hl : ∀ i : Fin (d+1), γ.instances[orderEquiv hg i] = δ.instances[orderEquiv ho i]) :
    InstanceIso δ γ where
  toEquiv := (orderEquiv ho).symm.trans (orderEquiv hg)
  index_eq n := by
    let i := (orderEquiv ho).symm n
    have he := hl i
    have hi : orderEquiv ho i = n := (orderEquiv ho).apply_symm_apply n
    exact he.trans (congrArg (fun k : Fin δ.instances.length => δ.instances[k]) hi)
  linked_iff n m p q := by
    let i := (orderEquiv ho).symm n
    let j := (orderEquiv ho).symm m
    have hi : orderEquiv ho i = n := (orderEquiv ho).apply_symm_apply n
    have hj : orderEquiv ho j = m := (orderEquiv ho).apply_symm_apply m
    change δ.Linked ⟨n,p⟩ ⟨m,q⟩ ↔
      γ.Linked ⟨orderEquiv hg i,p⟩ ⟨orderEquiv hg j,q⟩
    rw [← hi,← hj,ordered_link_shape_iff ha,ordered_link_shape_iff hb]
    simp only [orderEquiv_val,ordered_open_edge_iff ho hc,ordered_open_edge_iff hg hd]

/-- The length and indexed lookup of a read word determine its
depth and all labels. -/
theorem wordFrom_length_exact (f : Nat → Flow ResourceScanner.Sym) (s d : Nat) :
    (wordFrom f s d).length = d+1 := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp only [wordFrom,List.length_cons,ih]

theorem wordFrom_lookup_exact (f : Nat → Flow ResourceScanner.Sym) (s d i : Nat)
    (hi : i ≤ d) : (wordFrom f s d)[i]? = some (f (s+i)) := by
  induction d generalizing s i with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simp [wordFrom]
  | succ d ih =>
    cases i with
    | zero => simp [wordFrom]
    | succ i =>
      simp only [wordFrom,List.getElem?_cons_succ]
      rw [ih (s+1) i (by omega),show s+1+i = s+(i+1) by omega]

/-- Two accepted split scanner interactions have isomorphic
instance carriers: exact word uniqueness fixes both length and
every source label, while open order fixes every link. -/
theorem split_scanner_unique_iso (D : Nat)
    (δ γ : Interaction (ResourceScanner.Split.SplitSource D))
    (ha : δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .closed)
    (hb : γ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .closed) :
    Nonempty (InstanceIso δ γ) := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  obtain ⟨e,y,hg⟩ := order_exists hb.admissible
  have hc := ResourceScanner.Split.no_closed_cycle ho ha
  have hd := ResourceScanner.Split.no_closed_cycle hg hb
  obtain ⟨ρ,hρ⟩ := ha.solvable
  obtain ⟨τ,hτ⟩ := hb.solvable
  have hw := ResourceScanner.Split.split_open_word_exact ho ha hc ρ hρ
  have hv := ResourceScanner.Split.split_open_word_exact hg hb hd τ hτ
  have he := hw.trans hv.symm
  have hlen := congrArg List.length he
  rw [wordFrom_length_exact,wordFrom_length_exact] at hlen
  have hde : d = e := by omega
  subst e
  refine ⟨ordered_open_iso ho hg ha.admissible hb.admissible hc hd ?_⟩
  intro i
  have hi : i.val ≤ d := by omega
  have hlookup := congrArg (fun L : List (Flow ResourceScanner.Sym) => L[i.val]?) he
  rw [wordFrom_lookup_exact _ _ _ _ hi,wordFrom_lookup_exact _ _ _ _ hi] at hlookup
  simp only [Nat.zero_add] at hlookup
  have hf := Option.some.inj hlookup
  rw [ResourceScanner.Split.flowAt_eq _ (ho.1.1 _ hi),
    ResourceScanner.Split.flowAt_eq _ (hg.1.1 _ hi)] at hf
  exact Subtype.ext hf.symm


/-- The exact word determines a single closed execution class. -/
theorem split_scanner_closed_subsingleton (D : Nat) :
    Subsingleton (Execution (ResourceInteraction.programme
      (Subtype.val : ResourceScanner.Split.SplitSource D → Flow ResourceScanner.Sym))
      ResourceScanner.Split.selected .closed) := by
  constructor
  intro c c'
  let P := ResourceInteraction.programme
    (Subtype.val : ResourceScanner.Split.SplitSource D → Flow ResourceScanner.Sym)
  let A := ResourceScanner.Split.selected
  let δ := Execution.rep P A .closed c
  let γ := Execution.rep P A .closed c'
  have ha := Execution.rep_accepted P A .closed c
  have hb := Execution.rep_accepted P A .closed c'
  have h := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible ha.admissible)
    (linksAtInstances_of_admissible hb.admissible)).mpr
      (split_scanner_unique_iso D δ γ ha hb)
  exact (Execution.mk_out P A .closed c).symm.trans
    ((Quotient.sound h).trans (Execution.mk_out P A .closed c'))

/-- Every selected literal must have a partner before closed and
structurally maximal completion may be identified. This is a
source-side obligation, independent of solvability of whole paths. -/
theorem maximal_closed_of_partners {F : H → Clause Symbol} {A : Symbol → Prop}
    (hp : ∀ i (k : Nat) a, (F i)[k]? = some (Item.literal a) →
      A a.symbol → HasPartner F a)
    (δ : Interaction H) :
    δ.Accepted F A .maximal ↔ δ.Accepted F A .closed := by
  constructor
  · intro h
    refine ⟨h.admissible,h.solvable,?_⟩
    intro o a ho hs
    obtain ⟨i,_,hi⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp ho)
    exact h.complete o a ho ⟨hs,hp i o.pos a hi hs⟩
  · intro h
    exact ⟨h.admissible,h.solvable,fun o a ho hs => h.complete o a ho hs.1⟩

/-- Conditional weighted-hiding quotient uniqueness. The explicit
partner hypothesis is not discharged by a closed execution theorem. -/
theorem split_scanner_programme_subsingleton (D : Nat)
    (hp : ∀ (i : ResourceScanner.Split.SplitSource D) (k : Nat) a,
      (ResourceInteraction.programme Subtype.val i)[k]? = some (Item.literal a) →
      ResourceScanner.Split.selected a.symbol →
        HasPartner (ResourceInteraction.programme Subtype.val :
          ResourceScanner.Split.SplitSource D → Clause ResourceScanner.Sym) a) :
    Subsingleton (ProgrammeExecution
      (Programme.embed (ResourceInteraction.programme
        (Subtype.val : ResourceScanner.Split.SplitSource D → Flow ResourceScanner.Sym)))
      ResourceScanner.Split.selected) := by
  constructor
  intro c c'
  let P := ResourceInteraction.programme
    (Subtype.val : ResourceScanner.Split.SplitSource D → Flow ResourceScanner.Sym)
  let X := Programme.embed P
  let A := ResourceScanner.Split.selected
  let δ := ProgrammeExecution.rep X A c
  let γ := ProgrammeExecution.rep X A c'
  have ha := ProgrammeExecution.rep_accepted X A c
  have hb := ProgrammeExecution.rep_accepted X A c'
  have hδ : δ.Accepted P A .closed :=
    (maximal_closed_of_partners hp δ).mp (Programme.accepted_embed.mp ha)
  have hγ : γ.Accepted P A .closed :=
    (maximal_closed_of_partners hp γ).mp (Programme.accepted_embed.mp hb)
  have hi := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible hδ.admissible)
    (linksAtInstances_of_admissible hγ.admissible)).mpr
      (split_scanner_unique_iso D δ γ hδ hγ)
  exact (ProgrammeExecution.mk_rep X A c).symm.trans
    ((ProgrammeExecution.mk_eq_mk X A).mpr hi |>.trans (ProgrammeExecution.mk_rep X A c'))


/-! ## Exactly one class under completeness, and its weight (Proposition 3.5, RES-015) -/

open ResourceScanner.Split in
private theorem split_partner_var (s : ResourceScanner.Sym) (t : ResourceScanner.T)
    (sg sg' : Sign) (hne : sg ≠ sg') :
    Literal.Complementary ⟨sg,s,t⟩ ⟨sg',s,.var 0⟩ := by
  refine ⟨hne,rfl,Term.var,fun _ => t,?_⟩
  exact Term.subst_id t

open ResourceScanner.Split in
private theorem split_partner_of_output (D : Nat)
    (f : Flow ResourceScanner.Sym) (hf : f ∈ combined D)
    (a : Literal ResourceScanner.Sym)
    (hc : a.Complementary ⟨.pos,f.output,f.right⟩) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)) a :=
  ⟨⟨f,hf⟩,1,_,rfl,hc⟩

open ResourceScanner.Split in
private theorem split_partner_of_input (D : Nat)
    (f : Flow ResourceScanner.Sym) (hf : f ∈ combined D)
    (a : Literal ResourceScanner.Sym)
    (hc : a.Complementary ⟨.neg,f.input,f.left⟩) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)) a :=
  ⟨⟨f,hf⟩,0,_,rfl,hc⟩

open ResourceScanner.Split in
private theorem split_exit_partner (D : Nat) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))
      ⟨.neg,.p,(exit D).left⟩ := by
  cases D with
  | zero =>
    have hm : leaf 0 ∈ source 0 := by simp [source]
    apply split_partner_of_output 0 (splitFlow (leaf 0)) (split_mem 0 _ hm)
    refine ⟨by decide,rfl,Term.var,
      fun n => if n = 0 then .var 0 else .symbol .stop,?_⟩
    change (record 0 0 .done (.var 0) (.symbol .stop)).subst Term.var =
      (record 0 0 .done (.var 0) (.var 1)).subst _
    rw [Term.subst_id,scanner_record_subst]
    rfl
  | succ D =>
    have hm : upR (D+1) 0 ∈ source (D+1) := by
      unfold source
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),by simp⟩
    apply split_partner_of_output (D+1) (splitFlow (upR (D+1) 0))
      (split_mem (D+1) _ hm)
    refine ⟨by change Sign.neg ≠ Sign.pos; decide,rfl,
      fun _ => .pair (.var 0) (.var 1),
      fun n => if n = 2 then .symbol .stop else .var n,?_⟩
    change (record (D+1) 0 .done (.var 0) (.symbol .stop)).subst _ =
      (record (D+1) 0 .done (.pair (.var 0) (.var 1)) (.var 2)).subst _
    rw [scanner_record_subst,scanner_record_subst]
    rfl

open ResourceScanner.Split in
private theorem split_negative_partner (D : Nat) (f : Flow ResourceScanner.Sym)
    (hf : f ∈ combined D) (hs : ResourceScanner.Split.selected f.input) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))
      ⟨.neg,f.input,f.left⟩ := by
  rw [combined,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have hg' := (List.mem_filter.mp hg).1
    have ho : g.output = .p := of_decide_eq_true (List.mem_filter.mp hg).2
    rcases source_input_cases D g hg' with ha | hp
    · have he := source_input_a D g hg' ha
      subst g
      change ResourceScanner.Split.selected .a at hs
      simp [ResourceScanner.Split.selected,q] at hs
    · have hin := (split_hidden g hp ho).1
      apply split_partner_of_output D wire (wire_mem D)
      rw [hin]
      exact split_partner_var q _ .neg .pos (by decide)
  · simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have hm : entry D ∈ source D := by simp [source]
      apply split_partner_of_output D (splitFlow (entry D)) (split_mem D _ hm)
      exact (split_partner_var .p _ .pos .neg (by decide)).symm
    · exact split_exit_partner D

open ResourceScanner.Split in
private theorem split_positive_partner (D : Nat) (f : Flow ResourceScanner.Sym)
    (hf : f ∈ combined D) (hs : ResourceScanner.Split.selected f.output) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))
      ⟨.pos,f.output,f.right⟩ := by
  rw [combined,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have hg' := (List.mem_filter.mp hg).1
    have ho : g.output = .p := of_decide_eq_true (List.mem_filter.mp hg).2
    rcases source_input_cases D g hg' with ha | hp
    · have he := source_input_a D g hg' ha
      subst g
      apply split_partner_of_input D wire (wire_mem D)
      exact split_partner_var .p _ .pos .neg (by decide)
    · have hout := (split_hidden g hp ho).2
      apply split_partner_of_input D wire (wire_mem D)
      rw [hout]
      exact split_partner_var .p _ .pos .neg (by decide)
  · simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have hm : leaf D ∈ source D := by simp [source]
      apply split_partner_of_input D (splitFlow (leaf D)) (split_mem D _ hm)
      exact (split_partner_var q _ .neg .pos (by decide)).symm
    · simp [exit,ResourceScanner.Split.selected,q] at hs

open ResourceScanner.Split in
/-- Every ResourceScanner.Split.selected source literal of the split scanner has an
actual complementary source partner. The boundary exit uses the
leaf at depth zero and the final return rule at positive depth. -/
theorem split_scanner_partners (D : Nat) (i : SplitSource D) (k : Nat)
    (a : Literal ResourceScanner.Sym)
    (hi : (ResourceInteraction.programme Subtype.val i)[k]? = some (Item.literal a))
    (hs : ResourceScanner.Split.selected a.symbol) :
    HasPartner (ResourceInteraction.programme
      (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)) a := by
  rcases k with _ | _ | k
  · have he : (⟨.neg,i.val.input,i.val.left⟩ : Literal ResourceScanner.Sym) = a :=
      Item.literal.inj (Option.some.inj hi)
    subst a
    exact split_negative_partner D i.val i.property hs
  · have he : (⟨.pos,i.val.output,i.val.right⟩ : Literal ResourceScanner.Sym) = a :=
      Item.literal.inj (Option.some.inj hi)
    subst a
    exact split_positive_partner D i.val i.property hs
  · simp [ResourceInteraction.programme,Flow.clause] at hi

open ResourceScanner.Split in
theorem split_scanner_maximal_iff_closed (D : Nat) (δ : Interaction (SplitSource D)) :
    δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .maximal ↔
      δ.Accepted (ResourceInteraction.programme Subtype.val) ResourceScanner.Split.selected .closed :=
  maximal_closed_of_partners (split_scanner_partners D) δ

open ResourceScanner.Split in
theorem split_scanner_weighted_subsingleton (D : Nat) :
    Subsingleton (ProgrammeExecution
      (Programme.embed (ResourceInteraction.programme
        (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))) ResourceScanner.Split.selected) :=
  split_scanner_programme_subsingleton D (split_scanner_partners D)


open ResourceScanner.Split in
/-- A public symbolic run supplies an actual accepted class.
Combined with uniqueness, this gives exactly one class of the embedded programme's execution. -/
theorem split_scanner_weighted_unique (D : Nat) :
    ∃ c : ProgrammeExecution
      (Programme.embed (ResourceInteraction.programme
        (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))) ResourceScanner.Split.selected,
      ∀ c', c' = c := by
  obtain ⟨δ,d,x,ρ,ho,ha,hc,hs,hl,hr⟩ :=
    split_word_witness D _ _ (public_symbolic D)
  let P := ResourceInteraction.programme
    (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)
  let X := Programme.embed P
  have hm : X.Accepted ResourceScanner.Split.selected δ :=
    Programme.accepted_embed.mpr ((split_scanner_maximal_iff_closed D δ).mpr ha)
  exact ⟨ProgrammeExecution.mk X ResourceScanner.Split.selected δ hm,
    fun c' => (split_scanner_weighted_subsingleton D).allEq c' _⟩

open ResourceScanner.Split in
/-- The unique hidden class carries exactly the product of its
representative's source weights, with no symmetry denominator. -/
theorem split_scanner_hiddenWeight_product (D : Nat)
    (w : SplitSource D → ℝ≥0∞)
    (c : ProgrammeExecution
      (Programme.embed (ResourceInteraction.programme
        (Subtype.val : SplitSource D → Flow ResourceScanner.Sym))) ResourceScanner.Split.selected) :
    hiddenWeight _ w ResourceScanner.Split.selected c =
      interactionWeight w (ProgrammeExecution.rep _ ResourceScanner.Split.selected c) := by
  let P := ResourceInteraction.programme
    (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)
  let X := Programme.embed P
  let δ := ProgrammeExecution.rep X ResourceScanner.Split.selected c
  have ha : δ.Accepted P ResourceScanner.Split.selected .closed :=
    (split_scanner_maximal_iff_closed D δ).mp
      (Programme.accepted_embed.mp (ProgrammeExecution.rep_accepted X ResourceScanner.Split.selected c))
  exact split_scanner_groupoidWeight D δ ha w


/-! ## The residual of that class is `E_fine` (Proposition 3.5, RES-015) -/

open ResourceScanner.Split in
/-- The public symbolic witness and principal factorization identify
the actual ordinary resolvent up to mutual substitution. Labels
of the labelled residual are not identified with its values. -/
theorem split_scanner_principal_values (D : Nat)
    (δ : Interaction (SplitSource D))
    (ha : δ.Accepted (ResourceInteraction.programme Subtype.val)
      ResourceScanner.Split.selected .closed) :
    Clause.Variant (δ.resolvent (ResourceInteraction.programme Subtype.val))
      (GroundProbe.flowClause .a .b (template D .enter) (template D .done)) := by
  let P := ResourceInteraction.programme
    (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  have hc := no_closed_cycle ho ha
  obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
  have hm := Interaction.unifier_principal hμ
  have hr := split_open_run ho ha hc μ hm.1
  obtain ⟨F,hF,hx,hy⟩ := (public_exact D _ _).mp hr
  obtain ⟨σ,hσ⟩ := fullTree_instance D 0 F hF
  have hp := split_resolventWith_pair ho ha hc μ
  have hforward : Clause.InstanceOf
      (GroundProbe.flowClause .a .b (template D .enter) (template D .done))
      (δ.resolvent P) := by
    refine ⟨σ,?_⟩
    change δ.unifier P = some μ at hμ
    rw [Interaction.resolvent,hμ,Option.getD_some]
    have hleft : (template D .enter).subst σ =
        (leftArg Subtype.val δ (x 0)).subst μ := by
      rw [template,scanner_record_subst,hσ,Term.subst_symbol]
      exact hx.symm
    have hright : (template D .done).subst σ =
        (rightArg Subtype.val δ (x d)).subst μ := by
      rw [template,scanner_record_subst,hσ,Term.subst_symbol]
      exact hy.symm
    simpa only [GroundProbe.flowClause,Clause.subst,List.map_cons,List.map_nil,
      Item.subst,Literal.subst,hleft,hright] using hp.symm
  obtain ⟨γ,e,y,ν,hg,hb,hd,hn,hleft,hright⟩ :=
    split_word_witness D _ _ (public_symbolic D)
  obtain ⟨τ,hτ⟩ := Interaction.solvable_iff_unifier.mp hb.solvable
  have ht := Interaction.unifier_principal hτ
  have hfactor := Interaction.resolventWith_instanceOf ht hn
  have hpair := split_resolventWith_pair hg hb hd ν
  rw [hleft,hright] at hpair
  have hγ : Clause.InstanceOf (γ.resolvent P)
      (GroundProbe.flowClause .a .b (template D .enter) (template D .done)) := by
    change γ.unifier P = some τ at hτ
    rw [Interaction.resolvent,hτ,Option.getD_some]
    exact hfactor.trans (Clause.InstanceOf.of_perm hpair)
  obtain ⟨iso⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible ha.admissible)
    (linksAtInstances_of_admissible hb.admissible)).mpr
      (split_scanner_unique_iso D δ γ ha hb)
  exact ⟨(iso.resolvent_variant P).1.trans hγ,hforward⟩

open ResourceScanner.Split in
/-- The values of the labelled residual are the specialized scanner
pattern, up to clause variants. This is a value projection only. -/
theorem split_scanner_programme_principal_values (D : Nat)
    (c : ProgrammeExecution
      (Programme.embed (ResourceInteraction.programme
        (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)))
      ResourceScanner.Split.selected) :
    Clause.Variant (ProgrammeExecution.residual
      (Programme.embed (ResourceInteraction.programme
        (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)))
      ResourceScanner.Split.selected c).values
      (GroundProbe.flowClause .a .b (template D .enter) (template D .done)) := by
  let P := ResourceInteraction.programme
    (Subtype.val : SplitSource D → Flow ResourceScanner.Sym)
  let X := Programme.embed P
  let A := ResourceScanner.Split.selected
  let δ := ProgrammeExecution.rep X A c
  have ha : δ.Accepted P A .closed :=
    (split_scanner_maximal_iff_closed D δ).mp
      (Programme.accepted_embed.mp (ProgrammeExecution.rep_accepted X A c))
  change Clause.Variant ((X.residual δ).values) _
  rw [Programme.residual_embed_values]
  exact split_scanner_principal_values D δ ha

end ScannerAutomorphisms


/-! ## Labels and the requirement do not change the coefficient of `[ ]`

Library infrastructure, used for Theorem 4.25 (RES-043). It is not
Lemma 4.1, *Erasure*, of Paper IV, which erases plain terms.

This deliberately does not assert equivalence of nonempty labelled
residuals. An empty residual forces every occurrence to be linked,
so completeness becomes independent of the labels and the requirement.
-/
section ScalarErasure
universe u
variable {H : Type u} [DecidableEq Symbol]
variable (X Y : Programme H Symbol) (A : Symbol → Prop)

theorem programme_scalar_iff (δ : Interaction H) :
    (X.Accepted A δ ∧ X.residual δ = []) ↔
      (δ.Admissible X.values A ∧ δ.Solvable X.values ∧
        δ.resolvent X.values = []) := by
  constructor
  · rintro ⟨ha,hr⟩
    exact ⟨ha.admissible,ha.solvable,by
      rw [← Programme.residual_values,hr]; rfl⟩
  · rintro ⟨ha,hs,hr⟩
    refine ⟨⟨ha,hs,?_⟩,?_⟩
    · intro o a ho _
      obtain ⟨σ,hσ⟩ := X.literal_values_of_labels ho
      exact (resolvent_nil_iff_all_linked.mp hr) o
        (Interaction.mem_occurrences_iff.mpr
          ⟨_,Interaction.literal_eq_some.mp hσ⟩)
    · apply (labelled_values_nil_iff _).mp
      rw [Programme.residual_values,hr]

theorem programme_scalar_transfer (he : X.values = Y.values) (δ : Interaction H) :
    (X.Accepted A δ ∧ X.residual δ = []) ↔
      (Y.Accepted A δ ∧ Y.residual δ = []) := by
  rw [programme_scalar_iff X A δ,programme_scalar_iff Y A δ,he]

abbrev ProgrammeScalarClass :=
  {c : ProgrammeExecution X A //
    LabelledClause.Variant (ProgrammeExecution.residual X A c) []}

noncomputable def programmeScalarRep (c : ProgrammeScalarClass X A) : Interaction H :=
  ProgrammeExecution.rep X A c.val

theorem programmeScalarRep_nil (c : ProgrammeScalarClass X A) :
    X.residual (programmeScalarRep X A c) = [] :=
  (labelled_variant_empty_iff _).mp c.property

noncomputable def programmeScalarMk (δ : Interaction H)
    (ha : X.Accepted A δ) (hr : X.residual δ = []) :
    ProgrammeScalarClass X A :=
  ⟨ProgrammeExecution.mk X A δ ha,by
    have h := ProgrammeExecution.residual_mk X A δ ha
    rw [hr] at h
    exact h.symm⟩

noncomputable def programmeScalarTransfer (he : X.values = Y.values)
    (c : ProgrammeScalarClass X A) : ProgrammeScalarClass Y A :=
  programmeScalarMk Y A (programmeScalarRep X A c)
    ((programme_scalar_transfer X Y A he _).mp
      ⟨ProgrammeExecution.rep_accepted X A c.val,programmeScalarRep_nil X A c⟩).1
    ((programme_scalar_transfer X Y A he _).mp
      ⟨ProgrammeExecution.rep_accepted X A c.val,programmeScalarRep_nil X A c⟩).2

theorem programmeScalarTransfer_iso (he : X.values = Y.values)
    (c : ProgrammeScalarClass X A) :
    (programmeScalarRep X A c).Isomorphic
      (programmeScalarRep Y A (programmeScalarTransfer X Y A he c)) :=
  ProgrammeExecution.isomorphic_rep Y A _ _

theorem programmeScalarTransfer_inverse (he : X.values = Y.values)
    (c : ProgrammeScalarClass X A) :
    programmeScalarTransfer Y X A he.symm (programmeScalarTransfer X Y A he c) = c := by
  apply Subtype.ext
  change ProgrammeExecution.mk X A
    (programmeScalarRep Y A (programmeScalarTransfer X Y A he c)) _ = c.val
  rw [← ProgrammeExecution.mk_rep X A c.val]
  apply (ProgrammeExecution.mk_eq_mk X A).mpr
  exact (programmeScalarTransfer_iso X Y A he c).symm

noncomputable def programmeScalarEquiv (he : X.values = Y.values) :
    ProgrammeScalarClass X A ≃ ProgrammeScalarClass Y A where
  toFun := programmeScalarTransfer X Y A he
  invFun := programmeScalarTransfer Y X A he.symm
  left_inv := programmeScalarTransfer_inverse X Y A he
  right_inv := programmeScalarTransfer_inverse Y X A he.symm

/-- Exact equality of scalar measurements for arbitrary weights,
contexts and selections when the indexed values agree. -/
theorem scalar_weightedExecution_values (he : X.values = Y.values)
    (w : H → ℝ≥0∞) :
    weightedExecution X w A [] = weightedExecution Y w A [] := by
  let E := programmeScalarEquiv X Y A he
  change (∑' c : ProgrammeScalarClass X A, groupoidWeight w (programmeScalarRep X A c)) =
    ∑' c : ProgrammeScalarClass Y A, groupoidWeight w (programmeScalarRep Y A c)
  rw [← E.tsum_eq (fun c => groupoidWeight w (programmeScalarRep Y A c))]
  apply tsum_congr
  intro c
  obtain ⟨g⟩ := programmeScalarTransfer_iso X Y A he c
  exact (groupoidWeight_eq (InstanceIso.ofIso g)).symm

theorem scalar_weightedExecution_erase (w : H → ℝ≥0∞) :
    weightedExecution X w A [] =
      weightedExecution (Programme.embed X.values) w A [] :=
  scalar_weightedExecution_values X _ A (Programme.embed_values _).symm w

end ScalarErasure


/-! ## Weighted execution of the scanner gives `w E_broad + w' E_fine` (Theorem 4.25, RES-043; Proposition 3.5, RES-015) -/

section ScannerPublic
open ResourceInteraction ResourceScanner ResourceScanner.Split
universe u
variable {K : Type}

def scannerObject (D : Nat) : Programme (SplitSource D) ResourceScanner.Sym :=
  Programme.embed (ResourceInteraction.programme Subtype.val)

abbrev ScannerClass (D : Nat) :=
  ProgrammeExecution (scannerObject D) ResourceScanner.Split.selected

noncomputable def scannerClass (D : Nat) : ScannerClass D :=
  Classical.choose (split_scanner_weighted_unique D)

theorem scannerClass_eq (D : Nat) (c : ScannerClass D) : c = scannerClass D :=
  Classical.choose_spec (split_scanner_weighted_unique D) c

noncomputable def scannerWeight (D : Nat) (w : SplitSource D → ℝ≥0∞) : ℝ≥0∞ :=
  hiddenWeight (scannerObject D) w ResourceScanner.Split.selected (scannerClass D)

private theorem scanner_list_weight_finite {I : Type u} (w : I → ℝ≥0∞)
    (hf : ∀ i, w i < ∞) (L : List I) : (L.map w).prod < ∞ := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact ENNReal.mul_lt_top (hf i) ih

theorem scannerWeight_positive_finite (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞) :
    scannerWeight D w ≠ 0 ∧ scannerWeight D w < ∞ := by
  have he : scannerWeight D w =
      interactionWeight w (ProgrammeExecution.rep (scannerObject D)
        ResourceScanner.Split.selected (scannerClass D)) :=
    split_scanner_hiddenWeight_product D w (scannerClass D)
  rw [he]
  unfold interactionWeight
  exact ⟨(list_weight_ne_zero _ _).mpr (fun i _ => hp i),
    scanner_list_weight_finite w hf _⟩

def scannerBroadClause (D : Nat) : Clause ResourceScanner.Sym :=
  GroundProbe.flowClause .a .b (scannerBroadPair D).1 (scannerBroadPair D).2

noncomputable def scannerPublicValues (D : Nat) : Bool → Clause ResourceScanner.Sym
  | false => scannerBroadClause D
  | true => ((scannerObject D).hide ResourceScanner.Split.selected).values (scannerClass D)

noncomputable def scannerPublicWeights (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) : Bool → ℝ≥0∞
  | false => α
  | true => scannerWeight D w

theorem scannerPublicValues_variant (D : Nat) (i : Bool) :
    Clause.Variant (scannerPublicValues D i)
      (GroundProbe.flowClause .a .b (scannerResidualPairs D i).1
        (scannerResidualPairs D i).2) := by
  cases i with
  | false => exact Clause.Variant.refl _
  | true => exact split_scanner_programme_principal_values D (scannerClass D)

theorem scannerPublicWeights_positive_finite (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (ha : α ≠ 0) (hb : α < ∞)
    (hp : ∀ i, w i ≠ 0) (hf : ∀ i, w i < ∞) :
    (∀ i, scannerPublicWeights D w α i ≠ 0) ∧
    (∀ i, scannerPublicWeights D w α i < ∞) := by
  obtain ⟨hpos,hfin⟩ := scannerWeight_positive_finite D w hp hf
  exact ⟨fun i => Bool.rec ha hpos i,fun i => Bool.rec hb hfin i⟩

/-- Actual weighted hiding with a direct broad public flow, tested
against any indexed clause context and any selection, is exactly
a two-entry ordinary presentation. Here the fine entry retains the
actual representative's item order; the variant transport to the
canonical pair is a separate step. -/
theorem scanner_public_scalar_exact (D : Nat) (w : SplitSource D → ℝ≥0∞)
    (α : ℝ≥0∞) (C : K → Clause ResourceScanner.Sym) (c : K → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop) :
    weightedExecution
      (((Programme.embed (fun _ : Unit => scannerBroadClause D)).union
        ((scannerObject D).hide ResourceScanner.Split.selected)).union
        (Programme.embed C))
      (Sum.elim (Sum.elim (fun _ => α)
        (hiddenWeight (scannerObject D) w ResourceScanner.Split.selected)) c) A [] =
    weightedExecution (Programme.embed (Sum.elim (scannerPublicValues D) C))
      (Sum.elim (scannerPublicWeights D w α) c) A [] := by
  let X := ((Programme.embed (fun _ : Unit => scannerBroadClause D)).union
    ((scannerObject D).hide ResourceScanner.Split.selected)).union
    (Programme.embed C)
  let V : (Unit ⊕ ScannerClass D) ⊕ K → ℝ≥0∞ :=
    Sum.elim (Sum.elim (fun _ => α)
      (hiddenWeight (scannerObject D) w ResourceScanner.Split.selected)) c
  let e : Bool ⊕ K → (Unit ⊕ ScannerClass D) ⊕ K :=
    Sum.elim (fun i => if i then Sum.inl (Sum.inr (scannerClass D))
      else Sum.inl (Sum.inl ())) Sum.inr
  have hi : Function.Injective e := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · cases i <;> cases j <;> simp [e] at h ⊢
    · cases i <;> simp [e] at h
    · cases j <;> simp [e] at h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  have hs : Function.Surjective e := by
    rintro ((i | j) | k)
    · cases i
      exact ⟨Sum.inl false,rfl⟩
    · exact ⟨Sum.inl true,congrArg (fun z => Sum.inl (Sum.inr z)) (scannerClass_eq D j).symm⟩
    · exact ⟨Sum.inr k,rfl⟩
  have he : ∀ i, X.values (e i) = Sum.elim (scannerPublicValues D) C i := by
    intro i
    rcases i with i | k
    · cases i <;> simp [X,e,Programme.union_values,Programme.embed_values,scannerPublicValues]
    · simp [X,e,Programme.union_values,Programme.embed_values]
  have hw : V ∘ e = Sum.elim (scannerPublicWeights D w α) c := by
    funext i
    rcases i with i | k
    · cases i <;> rfl
    · rfl
  have h := scalar_weightedExecution_zero_extension e
    (Sum.elim (scannerPublicValues D) C) X.values A he hi V
    (fun j hj => False.elim (hj (hs j)))
  rw [hw] at h
  exact (scalar_weightedExecution_erase X A V).trans h.symm


/-- Staging of the actual scanner source in a public context.
The context must avoid the hidden interface, and the final selection
must include it, as required by weighted hiding adequacy. The
context index universe here is Type, the scanner source universe. -/
theorem scanner_source_scalar_exact {L : Type} (D : Nat)
    (w : SplitSource D → ℝ≥0∞) (α : ℝ≥0∞)
    (C : L → Clause ResourceScanner.Sym) (c : L → ℝ≥0∞)
    (A : ResourceScanner.Sym → Prop)
    (hA : ∀ s, ResourceScanner.Split.selected s → A s)
    (hW : ((Programme.embed (fun _ : Unit => scannerBroadClause D)).union
      (Programme.embed C)).Avoids ResourceScanner.Split.selected) :
    weightedExecution
      (((Programme.embed (fun _ : Unit => scannerBroadClause D)).union
        (Programme.embed C)).union (scannerObject D))
      (Sum.elim (Sum.elim (fun _ => α) c) w) A [] =
    weightedExecution (Programme.embed (Sum.elim (scannerPublicValues D) C))
      (Sum.elim (scannerPublicWeights D w α) c) A [] := by
  let W := (Programme.embed (fun _ : Unit => scannerBroadClause D)).union
    (Programme.embed C)
  let X := W.union ((scannerObject D).hide ResourceScanner.Split.selected)
  let V : (Unit ⊕ L) ⊕ ScannerClass D → ℝ≥0∞ :=
    Sum.elim (Sum.elim (fun _ => α) c)
      (hiddenWeight (scannerObject D) w ResourceScanner.Split.selected)
  have hstage := weightedExecution_union_hide (X := scannerObject D) (W := W)
    hA hW w (Sum.elim (fun _ => α) c) []
  let e : Bool ⊕ L → (Unit ⊕ L) ⊕ ScannerClass D :=
    Sum.elim (fun i => if i then Sum.inr (scannerClass D)
      else Sum.inl (Sum.inl ())) (fun k => Sum.inl (Sum.inr k))
  have hi : Function.Injective e := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · cases i <;> cases j <;> simp [e] at h ⊢
    · cases i <;> simp [e] at h
    · cases j <;> simp [e] at h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj h))
  have hs : Function.Surjective e := by
    rintro ((i | k) | j)
    · cases i
      exact ⟨Sum.inl false,rfl⟩
    · exact ⟨Sum.inr k,rfl⟩
    · exact ⟨Sum.inl true,congrArg Sum.inr (scannerClass_eq D j).symm⟩
  have he : ∀ i, X.values (e i) = Sum.elim (scannerPublicValues D) C i := by
    intro i
    rcases i with i | k
    · cases i <;> simp [X,W,e,Programme.union_values,Programme.embed_values,
        scannerPublicValues]
    · simp [X,W,e,Programme.union_values,Programme.embed_values]
  have hw : V ∘ e = Sum.elim (scannerPublicWeights D w α) c := by
    funext i
    rcases i with i | k
    · cases i <;> rfl
    · rfl
  have h := scalar_weightedExecution_zero_extension e
    (Sum.elim (scannerPublicValues D) C) X.values A he hi V
    (fun j hj => False.elim (hj (hs j)))
  rw [hw] at h
  exact hstage.symm.trans ((scalar_weightedExecution_erase X A V).trans h.symm)

end ScannerPublic


/-! ## Weighted execution along variants of clauses

Used for Theorem 4.25 (RES-043).

Use the core's certified clause-renaming correspondence, which
moves literal positions and variables together. The additional
quantitative obligation is preservation of automorphism cardinality.
-/
section WeightedVariants
universe u
variable {H : Type u}
variable {P Q : H → Clause Symbol} (R : ∀ i, Clause.Renaming (P i) (Q i))
variable {A : Symbol → Prop}

theorem movePositions_autCard_le {δ : Interaction H}
    (ha : δ.Admissible P A) :
    InstanceIso.autCard δ ≤
      InstanceIso.autCard (δ.movePositions (Interaction.Renamings.pos R)) := by
  let γ := δ.movePositions (Interaction.Renamings.pos R)
  let hδ := linksAtInstances_of_admissible ha
  let F : InstanceIso δ δ → InstanceIso γ γ := fun f =>
    InstanceIso.ofIso ((f.toIso hδ hδ).movePositions _
      (fun _ => ha.inst_lt_of_mem_endpoints) (fun _ => ha.inst_lt_of_mem_endpoints))
  apply Nat.card_le_card_of_injective F
  intro f g h
  apply InstanceIso.ext
  apply Equiv.ext
  intro n
  apply Fin.ext
  have he := congrArg (fun z : InstanceIso γ γ =>
    (z.toEquiv ⟨n.val,n.isLt⟩).val) h
  change ((f.toIso hδ hδ).toFun n.val) = ((g.toIso hδ hδ).toFun n.val) at he
  rw [InstanceIso.toIso_toFun_of_lt f hδ hδ n.isLt,
    InstanceIso.toIso_toFun_of_lt g hδ hδ n.isLt] at he
  exact he

theorem movePositions_autCard_eq {δ : Interaction H}
    (ha : δ.Admissible P A) :
    InstanceIso.autCard (δ.movePositions (Interaction.Renamings.pos R)) =
      InstanceIso.autCard δ := by
  apply le_antisymm
  · have h := movePositions_autCard_le (fun i => (R i).symm)
      (Interaction.admissible_movePositions R ha)
    rw [Interaction.movePositions_symm_movePositions R δ] at h
    exact h
  · exact movePositions_autCard_le R ha

theorem movePositions_groupoidWeight (w : H → ℝ≥0∞) {δ : Interaction H}
    (ha : δ.Admissible P A) :
    groupoidWeight w (δ.movePositions (Interaction.Renamings.pos R)) =
      groupoidWeight w δ := by
  simp only [groupoidWeight,movePositions_autCard_eq R ha,interactionWeight,
    Interaction.movePositions_instances]

variable [DecidableEq Symbol]

/-- The scalar subfibre transports through the existing core
correspondence, including arbitrary permutations of clause items. -/
noncomputable def scalarRename (c : ScalarClass P A) : ScalarClass Q A := by
  let δ := scalarRep P A c
  let F := Execution.Correspondence.ofRenaming R A .maximal
  have ha := Programme.accepted_embed.mp (ProgrammeExecution.rep_accepted _ A c.val)
  have hb := F.accepted_toFun δ ha
  have hn : δ.resolvent P = [] := by
    rw [← Programme.residual_embed_values,scalarRep_nil P A c]
    rfl
  have hv := F.resolvent_toFun δ ha
  rw [hn] at hv
  have hr : (F.toFun δ).resolvent Q = [] := by
    obtain ⟨σ,hσ⟩ := hv.1
    have hl := hσ.length_eq
    simpa [Clause.subst] using hl
  exact scalarMk Q A (F.toFun δ) (Programme.accepted_embed.mpr hb)
    ((labelled_values_nil_iff _).mp (by rw [Programme.residual_embed_values,hr]))

theorem scalarRename_iso (c : ScalarClass P A) :
    ((scalarRep P A c).movePositions (Interaction.Renamings.pos R)).Isomorphic
      (scalarRep Q A (scalarRename R c)) :=
  ProgrammeExecution.isomorphic_rep _ A _ _

theorem scalarRename_inverse (c : ScalarClass P A) :
    scalarRename (fun i => (R i).symm) (scalarRename R c) = c := by
  let F := Execution.Correspondence.ofRenaming R A .maximal
  let δ := scalarRep P A c
  let γ := scalarRep Q A (scalarRename R c)
  have ha := Programme.accepted_embed.mp (ProgrammeExecution.rep_accepted _ A c.val)
  have hb := Programme.accepted_embed.mp
    (ProgrammeExecution.rep_accepted _ A (scalarRename R c).val)
  have hi : (F.toFun δ).Isomorphic γ := scalarRename_iso R c
  have h := F.isomorphic_invFun _ _ (F.accepted_toFun δ ha) hb hi
  have he : (F.invFun γ).Isomorphic δ := h.symm.trans (F.invFun_toFun δ ha)
  apply Subtype.ext
  change ProgrammeExecution.mk (Programme.embed P) A (F.invFun γ) _ = c.val
  rw [← ProgrammeExecution.mk_rep (Programme.embed P) A c.val]
  exact (ProgrammeExecution.mk_eq_mk _ A).mpr he

include R in
/-- A clause variant, including literal permutations, preserves
the complete scalar sum, not only the existence of scalar classes. -/
theorem scalar_weightedExecution_renamings (w : H → ℝ≥0∞) :
    weightedExecution (Programme.embed P) w A [] =
      weightedExecution (Programme.embed Q) w A [] := by
  let E : ScalarClass P A ≃ ScalarClass Q A :=
    { toFun := scalarRename R
      invFun := scalarRename (fun i => (R i).symm)
      left_inv := scalarRename_inverse R
      right_inv := by
        intro c
        -- Applying the inverse correspondence twice restores the
        -- original position map and variable renaming.
        have h := scalarRename_inverse (fun i => (R i).symm) c
        exact h }
  change (∑' c : ScalarClass P A, groupoidWeight w (scalarRep P A c)) =
    ∑' c : ScalarClass Q A, groupoidWeight w (scalarRep Q A c)
  rw [← E.tsum_eq (fun c => groupoidWeight w (scalarRep Q A c))]
  apply tsum_congr
  intro c
  obtain ⟨g⟩ := scalarRename_iso R c
  have ha := Programme.accepted_embed.mp (ProgrammeExecution.rep_accepted _ A c.val)
  exact ((groupoidWeight_eq (InstanceIso.ofIso g)).trans
    (movePositions_groupoidWeight R w ha.admissible)).symm

theorem scalar_weightedExecution_variants (hv : ∀ i, Clause.Variant (P i) (Q i))
    (w : H → ℝ≥0∞) :
    weightedExecution (Programme.embed P) w A [] =
      weightedExecution (Programme.embed Q) w A [] :=
  scalar_weightedExecution_renamings (fun i => Classical.choice (hv i).renaming) w

end WeightedVariants

end QuantitativeZeta
end Contraction
