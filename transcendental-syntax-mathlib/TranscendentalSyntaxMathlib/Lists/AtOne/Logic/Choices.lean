import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.LeafPartition

/-!
# Choices of clauses: step (c)

Step (c) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6, reads: "Let `ω_J` be the total weight of the clauses of `u` whose set of
leaves is `J`, for each `J` in the partition. Then `∏_J ω_J = 1`; with single leaf parts, in every
interpretation, any choice of one clause for each `J`, with the main clauses, is an accepted
interaction". Its proof begins: "By (a) and (b), with single leaf parts, an accepted interaction
with a main clause is such a choice, with its links determined, and its only automorphism is the
identity". This module proves that sentence for any series, with steps (a) and (b) as hypotheses,
and the counting that follows it.

* **Products of sums** (`tsum_pi_prod`): a finite product of sums in `[0, ∞]` is the sum, over the
  choices of one term in each factor, of the products of the chosen terms.
* **Parts and choices** (`IsPart`, `Parts`, `PartClause`, `Choice`, `partWeight`,
  `choiceWeight`): the parts of a series are the sets of leaves of its clauses with literals, and
  `partWeight ρ J` is `ω_J`; a choice picks, for each part, a clause with that part as its leaves.
  The choices weigh `∏_J ω_J` in all (`tsum_choiceWeight`), each a positive weight
  (`choiceWeight_ne_zero`).
* **Interactions made of a choice** (`choiceIndex`, `IsChoiceOf`, `AcceptedChoice`): their
  instances have different indices, and they are the main clauses and the chosen clauses. The
  choice of an interaction is unique (`IsChoiceOf.unique`), and isomorphic interactions have the
  same choice (`IsChoiceOf.of_isomorphic`).
* **Steps (a) and (b) as hypotheses** (`ChoiceHypotheses`): those of `LeafPartitionHypotheses`
  without fresh arguments, with the conclusions of step (b): at most one literal at each symbol,
  and sets of leaves equal or disjoint.
* **An accepted interaction with a main clause is made of a choice** (`exists_isChoiceOf`): each
  clause of `ρ` in it has a literal (`exists_literal_of_label_none`), and two instances of clauses
  of `ρ` with a common leaf are one, the instance of the point end of the link at that leaf
  (`inst_eq_of_mem_leafSet`). Its links join exactly the pairs of different occurrences of
  literals at one leaf (`linked_iff`, with `LeafLink.eq_main`), so accepted interactions made of
  one choice are isomorphic (`isomorphic_of_isChoiceOf`): "with its links determined".
* **Automorphisms and weights** (`autCard_eq_one_of_nodup`, `groupoidWeight_eq_choiceWeight`): an
  interaction whose instances have different indices has only the identity as automorphism. The
  paper cites Lemma 2.3 (LOG-003) in Paper III (Logic) at main 1bc4e5e9, free action, which gives
  this from one index that occurs once in a connected interaction; here every index occurs once,
  and connectedness is not used. The groupoid weight of an interaction made of a choice is the
  weight of the choice, as the main clauses weigh `1`.
* **Classes and choices** (`tsum_classWeight_eq`, `acceptedChoice_of_tsum`): the classes of
  accepted interactions with a main clause correspond to the accepted choices, with their
  weights; so when the classes weigh `1` in all and `∏_J ω_J ≤ 1`, every choice is accepted.

Package declarations used: `Series.LiesOn`, `Series.single`, `Series.single_apply_ne_zero_iff`,
`Series.single_apply_self`, `signedOn`, `flipSigns`, `Configuration.leafSet`,
`Configuration.head_mem_heads`, `exists_getElem?_of_countAt_pos`, `countAt_pos_of_getElem?`,
`eq_of_countAt_le_one`, `CountIndex`, `countProgramme`, `countLabel`, `labelCount`,
`exists_index_of_labelCount_pos`, `eq_of_labelCount_le_one`, `labelCount_pos_of_getElem?`,
`LeafLink`, `exists_leafLink`, `LeafLink.eq_point`, `literal_of_label_none`,
`literal_of_label_some`, `link_literals` (from `LeafLinks` and `RecordsCount`);
`Configuration.literalCount_eq_countAt_out`, `countAt` (from `AtOne.Series`);
`Programme.classWeight`, `groupoidWeight`, `interactionWeight`,
`InstanceIso`, `InstanceIso.autCard`, `InstanceIso.autCard_eq_one_iff`,
`isomorphic_iff_nonempty_instanceIso`, `linksAtInstances_of_admissible` (from `Weights` and
`Automorphisms`). Core declarations used: `Interaction.Accepted`, `Interaction.Iso`,
`Interaction.Isomorphic`, `Interaction.Linked`, `Interaction.literal`, `Interaction.item`,
`Interaction.literal_eq_some`, `Interaction.item_eq_some`, `Interaction.endpoints_nodup_iff`,
`Interaction.Reaches.exists_crossing`, `Occurrence.eq_mk`, `Execution`, `Execution.mk`,
`Execution.rep`, `Execution.rep_accepted`, `Execution.mk_out`, `Execution.isomorphic_rep`.
-/

namespace Contraction

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-! ## Products of sums -/

/-- **A finite product of sums in `[0, ∞]` is the sum, over the choices of one term in each
factor, of the products of the chosen terms.** -/
theorem tsum_pi_prod {P : Type u} [Fintype P] {S : P → Type v} (f : (J : P) → S J → ℝ≥0∞) :
    ∑' c : (J : P) → S J, ∏ J, f J (c J) = ∏ J, ∑' x : S J, f J x := by
  have hequiv : ∀ {α β : Type u}, α ≃ β → (∀ [Fintype α] (S : α → Type v) (f : (J : α) → S J → ℝ≥0∞),
      ∑' c : (J : α) → S J, ∏ J, f J (c J) = ∏ J, ∑' x : S J, f J x) →
      ∀ [Fintype β] (S : β → Type v) (f : (J : β) → S J → ℝ≥0∞),
        ∑' c : (J : β) → S J, ∏ J, f J (c J) = ∏ J, ∑' x : S J, f J x := by
    intro α β e h _ S f
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have h' := h (fun a => S (e a)) fun a x => f (e a) x
    rw [← (Equiv.piCongrLeft S e).tsum_eq]
    calc ∑' c : (a : α) → S (e a), ∏ b, f b (Equiv.piCongrLeft S e c b)
        = ∑' c : (a : α) → S (e a), ∏ a, f (e a) (c a) := by
          refine tsum_congr fun c => ?_
          refine (Fintype.prod_equiv e _ _ fun a => ?_).symm
          rw [Equiv.piCongrLeft_apply_apply]
      _ = ∏ a, ∑' x : S (e a), f (e a) x := h'
      _ = ∏ b, ∑' x : S b, f b x := Fintype.prod_equiv e _ _ fun _ => rfl
  have hempty : ∀ [Fintype PEmpty.{u + 1}] (S : PEmpty.{u + 1} → Type v)
      (f : (J : PEmpty.{u + 1}) → S J → ℝ≥0∞),
      ∑' c : (J : PEmpty.{u + 1}) → S J, ∏ J, f J (c J) = ∏ J, ∑' x : S J, f J x := by
    intro _ S f
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    simp only [Finset.prod_empty]
    rw [tsum_eq_single (fun J : PEmpty => J.elim) fun c hc =>
      absurd (funext fun J : PEmpty => J.elim) hc]
  have hoption : ∀ {α : Type u} [Fintype α], (∀ [Fintype α] (S : α → Type v)
      (f : (J : α) → S J → ℝ≥0∞), ∑' c : (J : α) → S J, ∏ J, f J (c J) = ∏ J, ∑' x : S J, f J x) →
      ∀ [Fintype (Option α)] (S : Option α → Type v) (f : (J : Option α) → S J → ℝ≥0∞),
        ∑' c : (J : Option α) → S J, ∏ J, f J (c J) = ∏ J, ∑' x : S J, f J x := by
    intro α _ h inst S f
    obtain rfl : inst = instFintypeOption := Subsingleton.elim _ _
    rw [Fintype.prod_option, ← h (fun a => S (some a)) fun a x => f (some a) x,
      ← Equiv.piOptionEquivProd.symm.tsum_eq]
    have hsplit : ∀ c : S none × ((a : α) → S (some a)),
        ∏ J, f J (Equiv.piOptionEquivProd.symm c J) = f none c.1 * ∏ a, f (some a) (c.2 a) :=
      fun c => by rw [Fintype.prod_option]; rfl
    rw [tsum_congr hsplit, tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    dsimp only
    exact ENNReal.tsum_mul_left
  exact Finite.induction_empty_option (P := fun α => ∀ [Fintype α] (S : α → Type v)
      (f : (J : α) → S J → ℝ≥0∞), ∑' c : (J : α) → S J, ∏ J, f J (c J) = ∏ J, ∑' x : S J, f J x)
    hequiv hempty hoption P S f

namespace AtOne

variable {Sym : Type u} [DecidableEq Sym]

/-! ## Parts and choices of a series -/

/-- **A part of a series**: the set of leaves of one of its clauses with literals. -/
def IsPart (ρ : Series Sym) (J : Set Sym) : Prop :=
  ∃ E, ρ E ≠ 0 ∧ E.leafSet = J ∧ J.Nonempty

/-- The parts of a series. -/
abbrev Parts (ρ : Series Sym) : Type u := {J : Set Sym // IsPart ρ J}

/-- The clauses of `ρ` whose set of leaves is `J`. -/
abbrev PartClause (ρ : Series Sym) (J : Set Sym) : Type u :=
  {E : Configuration Sym // ρ E ≠ 0 ∧ E.leafSet = J}

/-- **A choice**: a clause of `ρ` for each part, with that part as its set of leaves. -/
abbrev Choice (ρ : Series Sym) : Type u := (J : Parts ρ) → PartClause ρ J.1

/-- **The weight `ω_J` of a set of leaves**: the total weight of the clauses of `ρ` whose set of
leaves is `J`. -/
noncomputable def partWeight (ρ : Series Sym) (J : Set Sym) : ℝ≥0∞ :=
  ∑' E : {E : Configuration Sym // E.leafSet = J}, ρ E

/-- The weight of a choice: the product of the weights of the chosen clauses. -/
noncomputable def choiceWeight (ρ : Series Sym) [Fintype (Parts ρ)] (c : Choice ρ) : ℝ≥0∞ :=
  ∏ J, ρ (c J).1

theorem tsum_partClause (ρ : Series Sym) (J : Set Sym) :
    ∑' E : PartClause ρ J, ρ E.1 = partWeight ρ J := by
  have h1 : ∑' E : PartClause ρ J, ρ E.1 =
      ∑' E, {E : Configuration Sym | ρ E ≠ 0 ∧ E.leafSet = J}.indicator ρ E :=
    tsum_subtype {E : Configuration Sym | ρ E ≠ 0 ∧ E.leafSet = J} ρ
  have h2 : partWeight ρ J = ∑' E, {E : Configuration Sym | E.leafSet = J}.indicator ρ E :=
    tsum_subtype {E : Configuration Sym | E.leafSet = J} ρ
  rw [h1, h2]
  refine tsum_congr fun E => ?_
  by_cases hE : E.leafSet = J
  · by_cases h0 : ρ E = 0
    · simp [Set.indicator, h0]
    · simp [Set.indicator, h0, hE]
  · simp [Set.indicator, hE]

/-- **The choices have the total weight `∏_J ω_J`.** -/
theorem tsum_choiceWeight (ρ : Series Sym) [Fintype (Parts ρ)] :
    ∑' c : Choice ρ, choiceWeight ρ c = ∏ J : Parts ρ, partWeight ρ J.1 := by
  rw [← Finset.prod_congr rfl fun J _ => tsum_partClause ρ J.1]
  exact tsum_pi_prod fun (J : Parts ρ) (E : PartClause ρ J.1) => ρ E.1

/-- Every choice has a positive weight. -/
theorem choiceWeight_ne_zero (ρ : Series Sym) [Fintype (Parts ρ)] (c : Choice ρ) :
    choiceWeight ρ c ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun J _ => (c J).2.1

/-- With the leaves of the clauses in a finite set, there are finitely many parts. -/
theorem finite_parts {ρ : Series Sym} {R : Set Sym} (hR : R.Finite)
    (h : ∀ E, ρ E ≠ 0 → E.leafSet ⊆ R) : Finite (Parts ρ) := by
  have hfin : {J : Set Sym | IsPart ρ J}.Finite := hR.finite_subsets.subset fun J hJ => by
    obtain ⟨E, hE, rfl, -⟩ := hJ
    exact h E hE
  exact hfin.to_subtype

/-- A clause with literals is chosen in some choice. -/
theorem exists_choice_eq {ρ : Series Sym} {E : Configuration Sym} (hE : ρ E ≠ 0)
    (hne : E.leafSet.Nonempty) : ∃ c : Choice ρ, (c ⟨E.leafSet, E, hE, rfl, hne⟩).1 = E := by
  classical
  refine ⟨fun J => if h : J.1 = E.leafSet then ⟨E, hE, h.symm⟩ else
    ⟨J.2.choose, J.2.choose_spec.1, J.2.choose_spec.2.1⟩, ?_⟩
  simp

/-! ## Lists without repetition -/

omit [DecidableEq Sym] in
/-- Two positions of one element in a list without repetition are the same. -/
theorem eq_of_getElem?_of_nodup {α : Type*} {l : List α} (h : l.Nodup) {n n' : ℕ} {x : α}
    (hn : l[n]? = some x) (hn' : l[n']? = some x) : n = n' := by
  obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.1 hn
  obtain ⟨hlt', hx'⟩ := List.getElem?_eq_some_iff.1 hn'
  exact (h.getElem_inj_iff (hi := hlt) (hj := hlt')).1 (hx.trans hx'.symm)

omit [DecidableEq Sym] in
/-- A list in which each element has one position has no repetition. -/
theorem nodup_of_getElem? {α : Type*} {l : List α}
    (h : ∀ (n n' : ℕ) (x : α), l[n]? = some x → l[n']? = some x → n = n') : l.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro n n' e
  exact Fin.ext (h n n' _ (List.getElem?_eq_getElem n.2)
    (by rw [List.getElem?_eq_getElem n'.2]; exact congrArg some e.symm))

/-! ## Interactions made of a choice -/

section Choices

variable {J : Type u} {ρ : Series Sym} {τ : J → Series Sym}

/-- The leaves of the clause chosen for a part are that part. -/
theorem leafSet_choice (c : Choice ρ) (K : Parts ρ) : (c K).1.leafSet = K.1 :=
  (c K).2.2

/-- The index of the clause chosen for the part `K`. -/
def choiceIndex (c : Choice ρ) (K : Parts ρ) : CountIndex ρ τ :=
  Sum.inl ⟨(c K).1, (c K).2.1⟩

/-- Different parts have different chosen clauses. -/
theorem choiceIndex_injective (c : Choice ρ) :
    Function.Injective (choiceIndex (τ := τ) c) := by
  intro K K' h
  simp only [choiceIndex, Sum.inl.injEq, Subtype.mk.injEq] at h
  exact Subtype.ext ((leafSet_choice c K).symm.trans
    ((congrArg Configuration.leafSet h).trans (leafSet_choice c K')))

@[simp] theorem isLeft_choiceIndex (c : Choice ρ) (K : Parts ρ) :
    (choiceIndex (τ := τ) c K).isLeft = true :=
  rfl

/-- **An interaction made of the choice `c`** with the main clauses: its instances have
different indices, and they are all the clauses of the `τ_j` and the chosen clauses. -/
def IsChoiceOf (δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)) (c : Choice ρ) : Prop :=
  δ.instances.Nodup ∧ ∀ i, i ∈ δ.instances ↔ i.isRight = true ∨ ∃ K, i = choiceIndex c K

/-- **An accepted choice**: some accepted interaction on `R` is made of it. -/
def AcceptedChoice (τ : J → Series Sym) (R : Set Sym) (c : Choice ρ) : Prop :=
  ∃ δ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
    δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed ∧ IsChoiceOf δ c

/-- **The choice of an interaction is unique.** -/
theorem IsChoiceOf.unique {δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
    {c c' : Choice ρ} (h : IsChoiceOf δ c) (h' : IsChoiceOf δ c') : c = c' := by
  funext K
  rcases (h'.2 _).1 ((h.2 _).2 (Or.inr ⟨K, rfl⟩)) with hK | ⟨K', hK'⟩
  · simp [choiceIndex] at hK
  · have hE : (c K).1 = (c' K').1 := by
      simp only [choiceIndex, Sum.inl.injEq, Subtype.mk.injEq] at hK'
      exact hK'
    have hKK : K = K' := Subtype.ext ((leafSet_choice c K).symm.trans
      ((congrArg Configuration.leafSet hE).trans (leafSet_choice c' K')))
    subst hKK
    exact Subtype.ext hE

omit [DecidableEq Sym] in
/-- Isomorphic interactions have the same indices. -/
theorem mem_instances_of_iso {ι : Type*} {δ δ' : TranscendentalSyntax.Interaction ι}
    (e : TranscendentalSyntax.Interaction.Iso δ δ') {i : ι} (hi : i ∈ δ.instances) :
    i ∈ δ'.instances := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hi
  have hlt := (List.getElem?_eq_some_iff.1 hn).1
  exact List.mem_iff_getElem?.2 ⟨e.toFun n, by rw [e.label n hlt, hn]⟩

omit [DecidableEq Sym] in
/-- Isomorphic interactions keep instances with different indices. -/
theorem nodup_of_iso {ι : Type*} {δ δ' : TranscendentalSyntax.Interaction ι}
    (e : TranscendentalSyntax.Interaction.Iso δ δ') (h : δ.instances.Nodup) :
    δ'.instances.Nodup := by
  refine nodup_of_getElem? fun m m' x hm hm' => ?_
  have hlt := (List.getElem?_eq_some_iff.1 hm).1
  have hlt' := (List.getElem?_eq_some_iff.1 hm').1
  have h₁ : δ.instances[e.invFun m]? = some x := by
    rw [← e.label _ (e.invFun_lt m hlt), e.right_inv m hlt, hm]
  have h₂ : δ.instances[e.invFun m']? = some x := by
    rw [← e.label _ (e.invFun_lt m' hlt'), e.right_inv m' hlt', hm']
  have := eq_of_getElem?_of_nodup h h₁ h₂
  rw [← e.right_inv m hlt, ← e.right_inv m' hlt', this]

/-- **Isomorphic interactions are made of the same choice.** -/
theorem IsChoiceOf.of_isomorphic {δ δ' : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
    (hiso : δ.Isomorphic δ') {c : Choice ρ} (h : IsChoiceOf δ c) : IsChoiceOf δ' c := by
  obtain ⟨e⟩ := hiso
  refine ⟨nodup_of_iso e h.1, fun i => ?_⟩
  rw [← h.2 i]
  exact ⟨mem_instances_of_iso e.symm, mem_instances_of_iso e⟩

/-! ## The hypotheses of step (c) -/

variable [DecidableEq J] {R : Set Sym} {s : Sym → Sign} {C : J → Configuration Sym}

/-- **The hypotheses of step (c)**: `ρ` lies on the leaves `R` with the signs `s`; each `τ_j` is
one configuration `C_j` of the weight `1`, on `R` with the opposite signs; exactly one `C_j` has a
literal at each leaf, and only one; step (a): every accepted interaction with an instance of some
`τ_j` has exactly one instance of each; and step (b): a clause of `ρ` has at most one literal at
each symbol, and the sets of leaves of two clauses of `ρ` are equal or disjoint. -/
structure ChoiceHypotheses (ρ : Series Sym) (τ : J → Series Sym) (R : Set Sym) (s : Sym → Sign)
    (C : J → Configuration Sym) : Prop where
  liesOn : ρ.LiesOn (signedOn s R)
  single : ∀ j, τ j = Series.single (C j) 1
  heads : ∀ j, (C j).heads ⊆ signedOn (flipSigns s) R
  one : ∀ a ∈ R, ∃ j, (C j).literalCount a = 1 ∧ ∀ j', j' ≠ j → (C j').literalCount a = 0
  stepA : ∀ δ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
    δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed →
    (∃ j, labelCount (countLabel ρ τ) j δ ≠ 0) → ∀ j, labelCount (countLabel ρ τ) j δ = 1
  atMostOne : ∀ E, ρ E ≠ 0 → ∀ a, E.literalCount a ≤ 1
  partition : ∀ E E', ρ E ≠ 0 → ρ E' ≠ 0 →
    E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet

variable {δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}

/-- The leaves of a clause of `ρ` are in `R`. -/
theorem ChoiceHypotheses.leafSet_subset (hD : ChoiceHypotheses ρ τ R s C) {E : Configuration Sym}
    (hE : ρ E ≠ 0) : E.leafSet ⊆ R := by
  intro a ha
  have ha' : 0 < countAt a (Configuration.out E) := by
    rw [← Configuration.literalCount_eq_countAt_out]
    exact ha
  obtain ⟨q, x, hq, rfl⟩ := exists_getElem?_of_countAt_pos ha'
  exact (hD.liesOn E hE (Configuration.head_mem_heads (List.mem_of_getElem? hq))).1

/-- The clause of an index with the label `j` is `C_j`. -/
theorem ChoiceHypotheses.eq_inr (hD : ChoiceHypotheses ρ τ R s C) {i : CountIndex ρ τ} {j : J}
    (h : countLabel ρ τ i = some j) :
    ∃ hj : τ j (C j) ≠ 0, i = Sum.inr ⟨j, C j, hj⟩ := by
  rcases i with E | ⟨j', E, hE⟩
  · simp [countLabel] at h
  · simp only [countLabel, Sum.elim_inr, Option.some.injEq] at h
    subst h
    have hEC : E = C j' := by
      have hE' := hE
      rw [hD.single] at hE'
      exact (Series.single_apply_ne_zero_iff one_ne_zero).1 hE'
    subst hEC
    exact ⟨hE, rfl⟩

/-- The weight of a clause of a `τ_j` is `1`. -/
theorem ChoiceHypotheses.weight_inr (hD : ChoiceHypotheses ρ τ R s C)
    (p : Σ j, {E : Configuration Sym // τ j E ≠ 0}) :
    (countProgramme ρ τ).weight (Sum.inr p) = 1 := by
  obtain ⟨j, E, hE⟩ := p
  have hE' := hE
  rw [hD.single] at hE'
  have hEC : E = C j := (Series.single_apply_ne_zero_iff one_ne_zero).1 hE'
  show τ j E = 1
  rw [hD.single, hEC]
  exact Series.single_apply_self _ _

omit [DecidableEq J] in
/-- A literal of an instance of a clause `E` of `ρ` is at a leaf of `E`. -/
theorem mem_leafSet_of_literal {o : Occurrence} {x : Literal Sym}
    (hx : δ.literal (countProgramme ρ τ).clause o = some x) {E : Configuration Sym} {hE : ρ E ≠ 0}
    (hi : δ.instances[o.inst]? = some (Sum.inl ⟨E, hE⟩)) :
    x.symbol ∈ (E.leafSet : Set Sym) := by
  obtain ⟨i, hi', hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
  rw [hi, Option.some.injEq] at hi'
  subst hi'
  show 0 < E.literalCount x.symbol
  rw [Configuration.literalCount_eq_countAt_out]
  exact countAt_pos_of_getElem? hq rfl

omit [DecidableEq J] in
/-- An instance of a clause `E` of `ρ` has a literal at each leaf of `E`. -/
theorem exists_literal_of_mem_leafSet {n : ℕ} {E : Configuration Sym} {hE : ρ E ≠ 0}
    (hn : δ.instances[n]? = some (Sum.inl ⟨E, hE⟩)) {a : Sym} (ha : a ∈ E.leafSet) :
    ∃ q x, δ.literal (countProgramme ρ τ).clause ⟨n, q⟩ = some x ∧ x.symbol = a := by
  have ha' : 0 < countAt a (Configuration.out E) := by
    rw [← Configuration.literalCount_eq_countAt_out]
    exact ha
  obtain ⟨q, x, hq, hxa⟩ := exists_getElem?_of_countAt_pos ha'
  exact ⟨q, x, Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨_, hn, hq⟩), hxa⟩

omit [DecidableEq Sym] in
/-- **Every clause of `ρ` in an accepted interaction with a main clause has a literal**: a path
from an instance of a main clause to it enters it by a link. -/
theorem exists_literal_of_label_none
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (hmain : ∃ j, labelCount (countLabel ρ τ) j δ ≠ 0) {n : ℕ} {i : CountIndex ρ τ}
    (hi : δ.instances[n]? = some i) (hl : countLabel ρ τ i = none) :
    ∃ q x, δ.literal (countProgramme ρ τ).clause ⟨n, q⟩ = some x := by
  obtain ⟨j, hj⟩ := hmain
  obtain ⟨n₀, i₀, hn₀, hi₀⟩ := exists_index_of_labelCount_pos (lab := countLabel ρ τ) (j := j)
    (δ := δ) (Nat.pos_of_ne_zero hj)
  have hlt := (List.getElem?_eq_some_iff.1 hi).1
  have hlt₀ := (List.getElem?_eq_some_iff.1 hn₀).1
  have hr : δ.Reaches n n₀ :=
    (hδ.admissible.connected n hlt).symm.trans (hδ.admissible.connected n₀ hlt₀)
  have hne : ¬ n₀ = n := by
    rintro rfl
    rw [hi, Option.some.injEq] at hn₀
    subst hn₀
    rw [hl] at hi₀
    simp at hi₀
  obtain ⟨l, hlk, hcross⟩ := hr.exists_crossing (S := (· = n)) rfl hne
  obtain ⟨x, y, hx, hy, -⟩ := hδ.admissible.complementary l hlk
  rcases hcross with ⟨h₁, -⟩ | ⟨h₂, -⟩
  · exact ⟨l.1.pos, x, by rw [← h₁]; exact hx⟩
  · exact ⟨l.2.pos, y, by rw [← h₂]; exact hy⟩

/-- **A literal at `a` of a main clause is the main end of the link at `a`**: only one main
clause has a literal at `a`, it has one, and the interaction has one instance of it. -/
theorem LeafLink.eq_main (hD : ChoiceHypotheses ρ τ R s C)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j δ = 1) {a : Sym} {l : Link}
    {main point : Occurrence} (h : LeafLink ρ τ s δ a l main point) {o : Occurrence}
    {x : Literal Sym} (hx : δ.literal (countProgramme ρ τ).clause o = some x) (hxa : x.symbol = a)
    {i : CountIndex ρ τ} {j : J} (hi : δ.instances[o.inst]? = some i)
    (hl : countLabel ρ τ i = some j) : o = main := by
  obtain ⟨haR, -, hpos, hq⟩ := literal_of_label_some hD.single hD.heads hx hi hl
  rw [hxa] at haR hpos
  obtain ⟨i₀, j₀, hi₀, hl₀⟩ := h.main_label
  obtain ⟨y, hy, hya, -⟩ := h.main_literal
  obtain ⟨-, -, hpos₀, hq₀⟩ := literal_of_label_some hD.single hD.heads hy hi₀ hl₀
  rw [hya] at hpos₀
  obtain ⟨j₁, hj₁, hj₁'⟩ := hD.one a haR
  have hj : j = j₁ := by
    by_contra hne
    rw [hj₁' j hne] at hpos
    exact Nat.lt_irrefl _ hpos
  have hj₀ : j₀ = j₁ := by
    by_contra hne
    rw [hj₁' j₀ hne] at hpos₀
    exact Nat.lt_irrefl _ hpos₀
  have hjj : j₀ = j := hj₀.trans hj.symm
  rw [hjj] at hl₀ hq₀
  have hn : o.inst = main.inst := eq_of_labelCount_le_one (h1 j).le hi hl hi₀ hl₀
  have hq' : o.pos = main.pos := eq_of_countAt_le_one
    (by rw [← Configuration.literalCount_eq_countAt_out, hj, hj₁]) hq hxa hq₀ hya
  exact Occurrence.eq_mk hn hq'

/-- **The links of an accepted interaction with one instance of each main clause join exactly the
pairs of different occurrences of literals at one leaf.** -/
theorem linked_iff (hD : ChoiceHypotheses ρ τ R s C)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j δ = 1) (o o' : Occurrence) :
    δ.Linked o o' ↔ o ≠ o' ∧ ∃ x y, δ.literal (countProgramme ρ τ).clause o = some x ∧
      δ.literal (countProgramme ρ τ).clause o' = some y ∧ x.symbol = y.symbol := by
  constructor
  · intro hl
    have hends : ∀ l ∈ δ.links, l.1 ≠ l.2 :=
      (Interaction.endpoints_nodup_iff.1 hδ.admissible.disjoint).1
    rcases hl with hl | hl
    · obtain ⟨x, y, hx, hy, -, hsym, -⟩ := link_literals hδ.admissible hl
      exact ⟨hends _ hl, x, y, hx, hy, hsym.symm⟩
    · obtain ⟨x, y, hx, hy, -, hsym, -⟩ := link_literals hδ.admissible hl
      exact ⟨fun e => hends _ hl e.symm, y, x, hy, hx, hsym⟩
  · rintro ⟨hne, x, y, hx, hy, hxy⟩
    obtain ⟨i, hi, -⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
    have haR : x.symbol ∈ R := by
      cases hl : countLabel ρ τ i with
      | none => exact (literal_of_label_none hD.liesOn hx hi hl).1
      | some j => exact (literal_of_label_some hD.single hD.heads hx hi hl).1
    obtain ⟨l, main, point, h⟩ :=
      exists_leafLink hD.liesOn hD.single hD.heads hD.one hδ h1 haR
    -- each of the two occurrences is the main end or the point end of the link at the leaf
    have hend : ∀ (o : Occurrence) (z : Literal Sym),
        δ.literal (countProgramme ρ τ).clause o = some z → z.symbol = x.symbol →
          o = main ∨ o = point := by
      intro o z hz hzs
      obtain ⟨i, hi, -⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hz)
      cases hl : countLabel ρ τ i with
      | none => exact Or.inr (h.eq_point hD.liesOn hδ hz hzs hi hl)
      | some j => exact Or.inl (h.eq_main hD h1 hz hzs hi hl)
    have hlk : δ.Linked main point := by
      rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl h.mem
      · exact Or.inr h.mem
    rcases hend o x hx rfl with rfl | rfl <;> rcases hend o' y hy hxy.symm with rfl | rfl
    · exact absurd rfl hne
    · exact hlk
    · exact hlk.symm
    · exact absurd rfl hne

/-! ## The choice of an accepted interaction -/

/-- **Two instances of clauses of `ρ` with a common leaf are one instance**: both hold the point
end of the link at it. -/
theorem inst_eq_of_mem_leafSet (hD : ChoiceHypotheses ρ τ R s C)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j δ = 1) {n n' : ℕ} {E E' : Configuration Sym}
    {hE : ρ E ≠ 0} {hE' : ρ E' ≠ 0} (hn : δ.instances[n]? = some (Sum.inl ⟨E, hE⟩))
    (hn' : δ.instances[n']? = some (Sum.inl ⟨E', hE'⟩)) {a : Sym} (ha : a ∈ E.leafSet)
    (ha' : a ∈ E'.leafSet) : n = n' := by
  classical
  obtain ⟨l, main, point, h⟩ :=
    exists_leafLink hD.liesOn hD.single hD.heads hD.one hδ h1 (hD.leafSet_subset hE ha)
  obtain ⟨q, x, hx, hxa⟩ := exists_literal_of_mem_leafSet hn ha
  obtain ⟨q', x', hx', hxa'⟩ := exists_literal_of_mem_leafSet hn' ha'
  have e := h.eq_point hD.liesOn hδ hx hxa hn rfl
  have e' := h.eq_point hD.liesOn hδ hx' hxa' hn' rfl
  have := congrArg Occurrence.inst (e.trans e'.symm)
  exact this

/-- **An accepted interaction with a main clause is made of a choice** (step (c): "an accepted
interaction with a main clause is such a choice"): for each part `K`, the instance of the point
end of the link at a leaf of `K` holds a clause with the leaves `K`; the instances of clauses of
`ρ` are these, one for each part, and the main clauses are there once each. -/
theorem exists_isChoiceOf (hD : ChoiceHypotheses ρ τ R s C)
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (hmain : ∃ j, labelCount (countLabel ρ τ) j δ ≠ 0) : ∃ c : Choice ρ, IsChoiceOf δ c := by
  classical
  have h1 := hD.stepA δ hδ hmain
  -- a clause for each part
  have hpart : ∀ K : Parts ρ, ∃ E : PartClause ρ K.1,
      (Sum.inl ⟨E.1, E.2.1⟩ : CountIndex ρ τ) ∈ δ.instances := by
    intro K
    obtain ⟨E₀, hE₀, hK, a, ha⟩ := K.2
    rw [← hK] at ha
    obtain ⟨l, main, point, h⟩ :=
      exists_leafLink hD.liesOn hD.single hD.heads hD.one hδ h1 (hD.leafSet_subset hE₀ ha)
    obtain ⟨i, hi, hl⟩ := h.point_label
    obtain ⟨x, hx, hxa, -⟩ := h.point_literal
    rcases i with ⟨E, hE⟩ | p
    · have haE : a ∈ E.leafSet := by rw [← hxa]; exact mem_leafSet_of_literal hx hi
      have hEK : E.leafSet = K.1 := by
        rcases hD.partition E E₀ hE hE₀ with h' | h'
        · rw [h', hK]
        · exact absurd ha (Set.disjoint_left.1 h' haE)
      exact ⟨⟨E, hE, hEK⟩, List.mem_of_getElem? hi⟩
    · simp [countLabel] at hl
  choose c hc using hpart
  -- the instance of a clause of `ρ` is the chosen one for its part
  have hinl : ∀ (n : ℕ) (E : Configuration Sym) (hE : ρ E ≠ 0),
      δ.instances[n]? = some (Sum.inl ⟨E, hE⟩) →
        ∃ K, (Sum.inl ⟨E, hE⟩ : CountIndex ρ τ) = choiceIndex c K := by
    intro n E hE hn
    obtain ⟨q, x, hx⟩ := exists_literal_of_label_none hδ hmain hn rfl
    have ha : x.symbol ∈ E.leafSet := mem_leafSet_of_literal hx hn
    let K : Parts ρ := ⟨E.leafSet, E, hE, rfl, x.symbol, ha⟩
    obtain ⟨n', hn'⟩ := List.mem_iff_getElem?.1 (hc K)
    have ha' : x.symbol ∈ (c K).1.leafSet := by rw [leafSet_choice]; exact ha
    have hnn := inst_eq_of_mem_leafSet hD hδ h1 hn hn' ha ha'
    subst hnn
    rw [hn, Option.some.injEq] at hn'
    exact ⟨K, hn'⟩
  refine ⟨c, nodup_of_getElem? fun n n' i hn hn' => ?_, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · -- different instances have different indices
    cases hl : countLabel ρ τ i with
    | some j => exact eq_of_labelCount_le_one (h1 j).le hn hl hn' hl
    | none =>
      rcases i with ⟨E, hE⟩ | p
      · obtain ⟨q, x, hx⟩ := exists_literal_of_label_none hδ hmain hn hl
        have ha : x.symbol ∈ E.leafSet := mem_leafSet_of_literal hx hn
        exact inst_eq_of_mem_leafSet hD hδ h1 hn hn' ha ha
      · simp [countLabel] at hl
  · rcases i with ⟨E, hE⟩ | p
    · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hi
      exact Or.inr (hinl n E hE hn)
    · exact Or.inl rfl
  · rcases hi with hi | ⟨K, rfl⟩
    · rcases i with E | ⟨j, E, hE⟩
      · simp at hi
      · obtain ⟨n, i', hn, hi'⟩ := exists_index_of_labelCount_pos (lab := countLabel ρ τ) (j := j)
          (δ := δ) (by rw [h1 j]; exact Nat.one_pos)
        obtain ⟨hj', rfl⟩ := hD.eq_inr hi'
        obtain ⟨hj'', he⟩ := hD.eq_inr (i := Sum.inr ⟨j, E, hE⟩) (j := j) rfl
        rw [he]
        exact List.mem_of_getElem? hn
    · exact hc K

/-- An interaction made of a choice has a main clause, when there is one. -/
theorem IsChoiceOf.exists_main [Nonempty J] (hD : ChoiceHypotheses ρ τ R s C) {c : Choice ρ}
    (h : IsChoiceOf δ c) : ∃ j, labelCount (countLabel ρ τ) j δ ≠ 0 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hj : τ j (C j) ≠ 0 := by
    rw [hD.single, Series.single_apply_self]
    exact one_ne_zero
  have hmem := (h.2 (Sum.inr ⟨j, C j, hj⟩)).2 (Or.inl rfl)
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hmem
  exact ⟨j, Nat.pos_iff_ne_zero.1 (labelCount_pos_of_getElem? hn rfl)⟩

/-! ## Interactions made of one choice are isomorphic -/

omit [DecidableEq Sym] [DecidableEq J] in
/-- The literal at an occurrence depends only on the index of its instance. -/
theorem literal_congr {ι : Type*} {P : ι → Clause Sym} {γ γ' : TranscendentalSyntax.Interaction ι}
    {n n' : ℕ} (h : γ'.instances[n']? = γ.instances[n]?) (p : ℕ) :
    γ'.literal P ⟨n', p⟩ = γ.literal P ⟨n, p⟩ := by
  simp only [Interaction.literal, Interaction.item, h]

/-- **Two accepted interactions made of one choice are isomorphic** (step (c): "with its links
determined"): matching the instances with the same index keeps the links, which join the
occurrences of literals at each leaf. -/
theorem isomorphic_of_isChoiceOf [Nonempty J] (hD : ChoiceHypotheses ρ τ R s C)
    {δ δ' : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (hδ' : δ'.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed) {c : Choice ρ}
    (h : IsChoiceOf δ c) (h' : IsChoiceOf δ' c) : δ.Isomorphic δ' := by
  classical
  have h1 := hD.stepA δ hδ (h.exists_main hD)
  have h1' := hD.stepA δ' hδ' (h'.exists_main hD)
  have hmem : ∀ i, i ∈ δ.instances ↔ i ∈ δ'.instances := fun i => (h.2 i).trans (h'.2 i).symm
  let e : Fin δ.instances.length ≃ Fin δ'.instances.length :=
    (List.Nodup.getEquiv δ.instances h.1).trans
      ((Equiv.subtypeEquivRight hmem).trans (List.Nodup.getEquiv δ'.instances h'.1).symm)
  have he : ∀ n : Fin δ.instances.length, δ'.instances[e n] = δ.instances[n] := by
    intro n
    simp [e]
  have he' : ∀ n : Fin δ.instances.length,
      δ'.instances[((e n : Fin δ'.instances.length) : ℕ)]? = δ.instances[(n : ℕ)]? := by
    intro n
    rw [List.getElem?_eq_getElem (e n).2, List.getElem?_eq_getElem n.2]
    exact congrArg some (by simpa using he n)
  refine (isomorphic_iff_nonempty_instanceIso (linksAtInstances_of_admissible hδ.admissible)
    (linksAtInstances_of_admissible hδ'.admissible)).2 ⟨⟨e, he, fun n m p q => ?_⟩⟩
  rw [linked_iff hD hδ h1, linked_iff hD hδ' h1', literal_congr (he' n), literal_congr (he' m)]
  have hne : ((⟨n, p⟩ : Occurrence) ≠ ⟨m, q⟩) ↔
      ((⟨e n, p⟩ : Occurrence) ≠ ⟨e m, q⟩) := by
    simp only [ne_eq, Occurrence.mk.injEq, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
  rw [hne]

/-! ## The weight of a class is the weight of its choice -/

omit [DecidableEq Sym] [DecidableEq J] in
/-- **An interaction whose instances have different indices has only the identity as
automorphism**: an automorphism keeps the index of each instance. -/
theorem autCard_eq_one_of_nodup {ι : Type*} {γ : TranscendentalSyntax.Interaction ι}
    (h : γ.instances.Nodup) : InstanceIso.autCard γ = 1 :=
  InstanceIso.autCard_eq_one_iff.2 fun f n => by
    have := f.index_eq n
    simp only [Fin.getElem_fin] at this
    exact Fin.ext ((h.getElem_inj_iff).1 this)

/-- **The groupoid weight of an interaction made of a choice is the weight of the choice**
(step (c): its only automorphism is the identity, and the main clauses have the weight `1`). -/
theorem groupoidWeight_eq_choiceWeight [Fintype (Parts ρ)] (hD : ChoiceHypotheses ρ τ R s C)
    {c : Choice ρ} (h : IsChoiceOf δ c) :
    groupoidWeight (countProgramme ρ τ).weight δ = choiceWeight ρ c := by
  classical
  rw [groupoidWeight, autCard_eq_one_of_nodup h.1, Nat.cast_one, div_one, interactionWeight,
    ← List.prod_toFinset _ h.1,
    ← Finset.prod_filter_mul_prod_filter_not δ.instances.toFinset (fun i => i.isLeft = true)]
  have hright : ∏ i ∈ δ.instances.toFinset.filter (fun i => ¬ i.isLeft = true),
      (countProgramme ρ τ).weight i = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    rcases i with E | p
    · simp at hi
    · exact hD.weight_inr p
  have hleft : δ.instances.toFinset.filter (fun i => i.isLeft = true) =
      Finset.univ.image (choiceIndex c) := by
    ext i
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rw [h.2 i]
    constructor
    · rintro ⟨hi | ⟨K, rfl⟩, hl⟩
      · rcases i with E | p <;> simp_all
      · exact ⟨K, rfl⟩
    · rintro ⟨K, rfl⟩
      exact ⟨Or.inr ⟨K, rfl⟩, rfl⟩
  rw [hright, mul_one, hleft, Finset.prod_image fun K _ K' _ e => choiceIndex_injective c e]
  rfl

/-- **The classes of accepted interactions with a main clause are the accepted choices, with their
weights** (step (c)): each class has a choice; isomorphic interactions have the same choice, and
interactions with the same choice are isomorphic. -/
theorem tsum_classWeight_eq [Fintype (Parts ρ)] [Nonempty J] (hD : ChoiceHypotheses ρ τ R s C) :
    ∑' κ : {κ : Execution (countProgramme ρ τ).clause (· ∈ R) .closed //
        ∃ j, labelCount (countLabel ρ τ) j
          (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ) ≠ 0},
      (countProgramme ρ τ).classWeight R κ =
    ∑' c : {c : Choice ρ // AcceptedChoice τ R c}, choiceWeight ρ c.1 := by
  classical
  have hex : ∀ κ : {κ : Execution (countProgramme ρ τ).clause (· ∈ R) .closed //
      ∃ j, labelCount (countLabel ρ τ) j
        (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ) ≠ 0},
      ∃ c : Choice ρ, IsChoiceOf (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ.1) c :=
    fun κ => exists_isChoiceOf hD (Execution.rep_accepted _ _ _ κ.1) κ.2
  choose φ hφ using hex
  let Φ : {κ : Execution (countProgramme ρ τ).clause (· ∈ R) .closed //
      ∃ j, labelCount (countLabel ρ τ) j
        (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed κ) ≠ 0} →
      {c : Choice ρ // AcceptedChoice τ R c} := fun κ =>
    ⟨φ κ, _, Execution.rep_accepted _ _ _ κ.1, hφ κ⟩
  have hinj : Function.Injective Φ := by
    intro κ κ' e
    have he : φ κ = φ κ' := congrArg Subtype.val e
    have hκ' := hφ κ'
    rw [← he] at hκ'
    have hiso := isomorphic_of_isChoiceOf hD (Execution.rep_accepted _ _ _ κ.1)
      (Execution.rep_accepted _ _ _ κ'.1) (hφ κ) hκ'
    apply Subtype.ext
    rw [← Execution.mk_out _ _ _ κ.1, ← Execution.mk_out _ _ _ κ'.1]
    exact Quotient.sound hiso
  have hsurj : Function.Surjective Φ := by
    rintro ⟨c, δ, hδ, hc⟩
    have hc' : IsChoiceOf (Execution.rep (countProgramme ρ τ).clause (· ∈ R) .closed
        (Execution.mk _ _ _ δ hδ)) c :=
      hc.of_isomorphic (Execution.isomorphic_rep _ _ _ δ hδ)
    refine ⟨⟨Execution.mk _ _ _ δ hδ, hc'.exists_main hD⟩, Subtype.ext ?_⟩
    exact (hφ _).unique hc'
  calc _ = ∑' κ, choiceWeight ρ (Φ κ).1 :=
        tsum_congr fun κ => groupoidWeight_eq_choiceWeight hD (hφ κ)
    _ = _ := (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).tsum_eq (fun c => choiceWeight ρ c.1)

omit [DecidableEq J] in
/-- **When the accepted choices have the total weight `1` and all the choices at most `1`, every
choice is accepted** (step (c): "the accepted choices and all the choices have the same total
weight 1, and all choices are accepted"), as every choice has a positive weight. -/
theorem acceptedChoice_of_tsum [Fintype (Parts ρ)]
    (hsum : ∑' c : {c : Choice ρ // AcceptedChoice τ R c}, choiceWeight ρ c.1 = 1)
    (hprod : ∏ K : Parts ρ, partWeight ρ K.1 ≤ 1) (c : Choice ρ) : AcceptedChoice τ R c := by
  by_contra hc
  have hsplit := Summable.tsum_add_tsum_compl (s := {c : Choice ρ | AcceptedChoice τ R c})
    (f := choiceWeight ρ) CompleteLattice.summable CompleteLattice.summable
  rw [tsum_choiceWeight] at hsplit
  have h1 : ∑' x : {c : Choice ρ | AcceptedChoice τ R c}, choiceWeight ρ x = 1 := hsum
  rw [h1] at hsplit
  have h0 : ∑' x : ↥({c : Choice ρ | AcceptedChoice τ R c}ᶜ), choiceWeight ρ x = 0 := by
    have hle : 1 + ∑' x : ↥({c : Choice ρ | AcceptedChoice τ R c}ᶜ), choiceWeight ρ x ≤ 1 + 0 := by
      rw [hsplit, add_zero]
      exact hprod
    exact le_antisymm (ENNReal.le_of_add_le_add_left ENNReal.one_ne_top hle) zero_le
  exact choiceWeight_ne_zero ρ c (tsum_eq_zero_iff.1 h0 ⟨c, hc⟩)

end Choices

end AtOne

end Contraction
