import TranscendentalSyntax.Interactions.FreshLiterals
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.LeafLinks

/-!
# The leaves of the clauses of a uniform point: step (b)

Step (b) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6: "In the free interpretation, the sets of leaves of the clauses of `u` with
literals form a partition of the leaves of `F`, and such a clause has one literal at each of its
leaves." The placed proof reads: "This is step (b) of that proof, with (a) in place of its step
(a), for the clauses with literals: the interaction that links copies of the parts `Γ_i` to the
literals of a clause is accepted, as each new equation binds a variable of a block test that
occurs once, so it has one instance of each block test, by (a)." "That proof" is the proof of
Theorem 5.7(3) (LOG-052) in Paper III (Logic) at main 1bc4e5e9, whose step (b) cuts an accepted
tree `Γ` at the link of each leaf `i`, keeps the part `Γ_i` with the block test, links a copy of
`Γ_i` to each literal of a clause `E` of `u`, and reads the partition off the result.

* **Fresh arguments** (`FreshArguments`, `Configuration.FreshArguments`): every literal has a
  variable as its argument, and literals at different positions have different ones. Variants and
  products keep it (`FreshArguments.of_variant`, `Configuration.FreshArguments.mul`,
  `Configuration.FreshArguments.prod`). It makes each new equation of the gluing bind a variable
  that occurs at no other literal of its clause (`FreshArguments.absent`). It is the core's
  condition of fresh literal arguments (`Clause.FreshLiterals`), which the core's
  `Interaction.solvable_of_freshEnds` and `Interaction.capped_accepted` ask for
  (`FreshArguments.freshLiterals`, `freshArguments_iff_freshLiterals`).
* **The glued interaction of a clause** (`leafGlue`, `leafGlue_accepted`): the core's gluing
  (`Interaction.glue`), cutting the link at the leaf of each literal of `E` (`LeafLink`). It is
  accepted, so by step (a) it has one instance of each main clause (`labelCount_leafGlue`).
* **The argument** (`literalSymbol_injective`, `exists_side`, `not_reaches_point`,
  `point_of_inst`, `point_inst_eq`, `literalCount_pos_iff`): the literals of `E` are at different
  leaves; the ends at a clause of `ρ` of the links at the leaves of `E` all lie in one instance
  `γ`, which lies on the side of no leaf of `E`; and `E` has the leaves of `γ`. Where the paper
  follows a path out of `γ`, the proof here shows that `γ` and the sides of the leaves whose link
  ends at `γ` are closed under the links (`PointSide`), so they hold every instance.
* **Step (b) for any series** (`leafPartition`, `leafSets_partition`): for `ρ` on the leaves `R`
  with the signs `s`, main clauses with fresh arguments and one literal at each leaf among them,
  and step (a) as a hypothesis (`LeafPartitionHypotheses`), each clause of `ρ` has at most one
  literal at each symbol, two clauses with a common leaf have the same leaves, and every leaf is a
  leaf of a clause.
* **At the record focus** (`leafPartition_blockTests`): for a point `u` of `F` in the types of the
  generated and polar leaves, when each leaf part is one literal whose argument is a variable
  (`LeafKind.IsVariable`).
* **In the free interpretation** (`leafPartition_freePoint`, `leafPartition_free`,
  `leafPartition_tight`): for a point of `F` in the interpretation by `A_y` at every atom, as step
  (e) of the proof uses it, and so for a uniform point of `F` for any class of interpretations that
  contains that interpretation, among them the tight interpretations.

Package declarations used: `LeafLink`, `exists_leafLink`, `LeafLink.eq_point`, `LeafLink.symbol_eq`,
`literal_of_label_none`, `literal_of_label_some`, `link_literals`, `countProgramme_clause`,
`indexConfiguration`, `indexConfiguration_of_none`, `indexConfiguration_of_some`,
`exists_index_of_labelCount_pos`, `eq_of_labelCount_le_one`, `Configuration.head_mem_heads`,
`exists_getElem?_of_countAt_pos`, `countAt_pos_of_getElem?`, `LeafKind.IsSingle`,
`pointAndAux_of_isSingle`, `mainClause_hypotheses` (from `LeafLinks`);
`Configuration.literalCount_eq_countAt_out`, `literalAt_eq_true` (from `AtOne.Series`);
`Switching.leftmost` (from `Switchings`); `recordsCount_blockTests`, `exists_accepted_mainClause`,
`points_shapeInterpretation`, `shapeInterpretation`, `shapeInterpretation_mem` (from
`UniformRecords`); `uniformPoints`, `tightInterpretations` (from `Interpretations`); `kindMain`,
`LeafKind.valid_single_var` (from `RecordedBlockTests`); `exists_two_of_two_le_countP` (from
`InstanceCounts`); `Formula.liesOn_of_mem_points` (from `BlockTests`); `Variant`, `Apart`,
`apart_renameApart`, `Configuration.mk_mul_mk`, `Configuration.mk_eq_mk`,
`Configuration.mk_out`. Core declarations used: `Interaction.glue`, `Interaction.glue_accepted`,
`Interaction.GlueAt`, `Interaction.glue_mem_cases`, `Interaction.countP_glue_pos`,
`Interaction.two_le_countP_glue`, `Interaction.reaches_removeLink_iff`,
`Interaction.IsBridge.not_reaches_removeLink`, `Interaction.mem_of_closed`,
`Interaction.endpoints_nodup_iff`, `Interaction.item_eq_some`, `Interaction.literal_eq_some`,
`Term.Absent`, `Clause.FreshLiterals`, `Clause.FreshLiterals.var`, `Clause.FreshLiterals.arg_ne`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u}

/-! ## Fresh arguments -/

/-- Two items, if both are literals, have different arguments. -/
def DifferentArguments (x x' : Item Sym) : Prop :=
  ∀ y y' : Literal Sym, x = .literal y → x' = .literal y' → y.arg ≠ y'.arg

theorem DifferentArguments.symm {x x' : Item Sym} (h : DifferentArguments x x') :
    DifferentArguments x' x :=
  fun y y' hy hy' e => h y' y hy' hy e.symm

/-- **Fresh arguments**: every literal of the list has a variable as its argument, and literals at
different positions have different arguments, so the variable of a literal occurs at no other
literal. -/
def FreshArguments (L : Clause Sym) : Prop :=
  (∀ x ∈ L, ∀ y : Literal Sym, x = .literal y → ∃ w, y.arg = .var w) ∧
    L.Pairwise DifferentArguments

theorem freshArguments_nil : FreshArguments ([] : Clause Sym) :=
  ⟨by simp, List.Pairwise.nil⟩

theorem freshArguments_singleton (σ : Sign) (a : Sym) (w : ℕ) :
    FreshArguments [Item.literal ⟨σ, a, .var w⟩] := by
  refine ⟨fun x hx y hy => ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at hx
  subst hx
  have := Item.literal.inj hy
  subst this
  exact ⟨w, rfl⟩

/-- An item renamed into a literal was a literal. -/
theorem eq_literal_of_rename {f : ℕ → ℕ} {x : Item Sym} {y : Literal Sym}
    (h : x.rename f = .literal y) : ∃ z : Literal Sym, x = .literal z ∧ y = z.rename f := by
  cases x with
  | term t => cases h
  | literal z => exact ⟨z, rfl, (Item.literal.inj h).symm⟩

theorem FreshArguments.map_rename {L : Clause Sym} (h : FreshArguments L) {f : ℕ → ℕ}
    (hf : Function.Injective f) : FreshArguments (L.map (Item.rename f)) := by
  obtain ⟨hv, hp⟩ := h
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, rfl, rfl⟩ := eq_literal_of_rename hy
    obtain ⟨w, hw⟩ := hv _ hx' z rfl
    exact ⟨f w, (congrArg (Term.rename f) hw).trans rfl⟩
  · rw [List.pairwise_map]
    refine hp.imp_of_mem fun {x x'} hx hx' hd => ?_
    intro y y' hy hy' e
    obtain ⟨z, rfl, rfl⟩ := eq_literal_of_rename hy
    obtain ⟨z', rfl, rfl⟩ := eq_literal_of_rename hy'
    obtain ⟨w, hw⟩ := hv _ hx z rfl
    obtain ⟨w', hw'⟩ := hv _ hx' z' rfl
    refine hd z z' rfl rfl ?_
    have e' : z.arg.rename f = z'.arg.rename f := e
    rw [hw, hw'] at e' ⊢
    have e'' : Term.var (f w) = (Term.var (f w') : Term Sym) := e'
    rw [hf (Term.var.inj e'')]

theorem FreshArguments.perm {L L' : Clause Sym} (h : FreshArguments L) (hp : L.Perm L') :
    FreshArguments L' :=
  ⟨fun x hx => h.1 x (hp.symm.subset hx),
    (List.Perm.pairwise_iff (R := DifferentArguments) DifferentArguments.symm hp).1 h.2⟩

/-- **Variants keep fresh arguments.** -/
theorem FreshArguments.of_variant {L L' : Clause Sym} (h : FreshArguments L) (hv : Variant L L') :
    FreshArguments L' := by
  obtain ⟨σ, hσ⟩ := hv
  exact (h.map_rename σ.injective).perm hσ

/-- **Lists apart from each other with fresh arguments concatenate to one.** -/
theorem FreshArguments.append {L L' : Clause Sym} (h : FreshArguments L) (h' : FreshArguments L')
    (hap : Apart L L') : FreshArguments (L ++ L') := by
  refine ⟨fun x hx => ?_, List.pairwise_append.2 ⟨h.2, h'.2, fun x hx x' hx' => ?_⟩⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.1 x hx
    · exact h'.1 x hx
  · intro y y' hy hy' e
    subst hy
    subst hy'
    obtain ⟨w, hw⟩ := h.1 _ hx y rfl
    obtain ⟨w', hw'⟩ := h'.1 _ hx' y' rfl
    rw [hw, hw'] at e
    have hww : w = w' := Term.var.inj e
    subst hww
    exact hap w ⟨_, hx, by simp [Item.vars, hw, Term.vars]⟩
      ⟨_, hx', by simp [Item.vars, hw', Term.vars]⟩

/-- The argument of a literal of a list with fresh arguments is a variable. -/
theorem FreshArguments.var {L : Clause Sym} (h : FreshArguments L) {q : ℕ} {y : Literal Sym}
    (hq : L[q]? = some (.literal y)) : ∃ w, y.arg = .var w :=
  h.1 _ (List.mem_of_getElem? hq) y rfl

theorem FreshArguments.ne {L : Clause Sym} (h : FreshArguments L) {q q' : ℕ} {y y' : Literal Sym}
    (hq : L[q]? = some (.literal y)) (hq' : L[q']? = some (.literal y')) (hne : q ≠ q') :
    y.arg ≠ y'.arg := by
  obtain ⟨hql, hqe⟩ := List.getElem?_eq_some_iff.1 hq
  obtain ⟨hql', hqe'⟩ := List.getElem?_eq_some_iff.1 hq'
  have hpw := List.pairwise_iff_getElem.1 h.2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hpw q q' hql hql' hlt y y' hqe hqe'
  · exact (hpw q' q hql' hql hlt y' y hqe' hqe).symm

/-- **The variable of a literal occurs at no other literal.** -/
theorem FreshArguments.absent {L : Clause Sym} (h : FreshArguments L) {q q' : ℕ}
    {y y' : Literal Sym} (hq : L[q]? = some (.literal y)) (hq' : L[q']? = some (.literal y'))
    (hne : q' ≠ q) : ∃ w, y.arg = .var w ∧ Term.Absent w y'.arg := by
  obtain ⟨w, hw⟩ := h.var hq
  obtain ⟨w', hw'⟩ := h.var hq'
  refine ⟨w, hw, ?_⟩
  rw [hw']
  show w' ≠ w
  intro e
  exact h.ne hq hq' (Ne.symm hne) (by rw [hw, hw', e])

/-- **Fresh arguments are the core's fresh literal arguments** (`Clause.FreshLiterals`, the
condition of `Interaction.solvable_of_freshEnds` and `Interaction.capped_accepted`): the argument
of every literal is a variable that occurs in the argument of no other literal. -/
theorem FreshArguments.freshLiterals {L : Clause Sym} (h : FreshArguments L) : L.FreshLiterals :=
  fun _ _ hq => (h.var hq).imp fun _ hw => ⟨hw, fun _ _ hq' hne => by
    obtain ⟨_, hw', hab⟩ := h.absent hq hq' hne
    rw [hw] at hw'
    cases hw'
    exact hab⟩

/-- **The two conditions agree**: a list has fresh arguments exactly when it has the core's fresh
literal arguments. -/
theorem freshArguments_iff_freshLiterals {L : Clause Sym} :
    FreshArguments L ↔ L.FreshLiterals := by
  refine ⟨FreshArguments.freshLiterals, fun h => ⟨fun x hx y hy => ?_, ?_⟩⟩
  · subst hy
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hx
    exact h.var hq
  · refine List.pairwise_iff_getElem.2 fun i j hi hj hij y y' hy hy' => ?_
    exact (h.arg_ne (by rw [List.getElem?_eq_getElem hj, hy'])
      (by rw [List.getElem?_eq_getElem hi, hy]) (Nat.ne_of_lt hij)).symm

namespace Configuration

/-- **A configuration has fresh arguments** when its lists do. -/
def FreshArguments (C : Configuration Sym) : Prop :=
  Contraction.FreshArguments (out C)

theorem freshArguments_mk {L : Clause Sym} :
    (mk L).FreshArguments ↔ Contraction.FreshArguments L :=
  ⟨fun h => Contraction.FreshArguments.of_variant h (mk_eq_mk.1 (mk_out (mk L))),
    fun h => h.of_variant (mk_eq_mk.1 (mk_out (mk L))).symm⟩

theorem freshArguments_one : (1 : Configuration Sym).FreshArguments :=
  freshArguments_mk.2 freshArguments_nil

/-- **A product of configurations with fresh arguments has fresh arguments.** -/
theorem FreshArguments.mul {C D : Configuration Sym} (hC : C.FreshArguments)
    (hD : D.FreshArguments) : (C * D).FreshArguments := by
  rw [← mk_out C, ← mk_out D, mk_mul_mk, freshArguments_mk, mulRep]
  exact Contraction.FreshArguments.append hC
    (Contraction.FreshArguments.map_rename hD (renameApart _ _).injective)
    (apart_renameApart _ _)

theorem FreshArguments.prod {ι : Type*} (b : Finset ι) (f : ι → Configuration Sym)
    (h : ∀ i ∈ b, (f i).FreshArguments) : (∏ i ∈ b, f i).FreshArguments := by
  classical
  induction b using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact freshArguments_one
  | insert j b hj ih =>
    rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [DecidableEq Sym]

/-- **The leaves of a configuration**: the symbols of its literals. -/
def leafSet (E : Configuration Sym) : Set Sym :=
  {a | 0 < E.literalCount a}

end Configuration

namespace AtOne

/-! ## Positions of literals -/

/-- The symbol of the literal at position `p` of a list, if it holds one. -/
def literalSymbol (L : Clause Sym) (p : ℕ) : Option Sym :=
  (L[p]?.bind Item.literal?).map Literal.symbol

theorem literalSymbol_eq_some {L : Clause Sym} {p : ℕ} {a : Sym} :
    literalSymbol L p = some a ↔ ∃ x : Literal Sym, L[p]? = some (.literal x) ∧ x.symbol = a := by
  unfold literalSymbol
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨it, hit, hitx⟩ := Option.bind_eq_some_iff.1 hx
    cases it with
    | term t => simp at hitx
    | literal z =>
      simp only [Item.literal?_literal, Option.some.injEq] at hitx
      subst hitx
      exact ⟨z, hit, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hx]
    rfl

theorem lt_of_literalSymbol {L : Clause Sym} {p : ℕ} {a : Sym}
    (h : literalSymbol L p = some a) : p < L.length := by
  obtain ⟨x, hx, -⟩ := literalSymbol_eq_some.1 h
  exact (List.getElem?_eq_some_iff.1 hx).1

/-- The link cut for position `p` of `L`: the link at the leaf of its literal. -/
def leafCut (L : Clause Sym) (lk : Sym → Link) (p : ℕ) : Link :=
  ((literalSymbol L p).map lk).getD (⟨0, 0⟩, ⟨0, 0⟩)

/-- The target for position `p` of `L`: the main end of the link at the leaf of its literal. -/
def leafTarget (L : Clause Sym) (mn : Sym → Occurrence) (p : ℕ) : Option Occurrence :=
  (literalSymbol L p).map mn

theorem leafCut_of {L : Clause Sym} {lk : Sym → Link} {p : ℕ} {a : Sym}
    (h : literalSymbol L p = some a) : leafCut L lk p = lk a := by
  simp [leafCut, h]

theorem leafTarget_of {L : Clause Sym} {mn : Sym → Occurrence} {p : ℕ} {a : Sym}
    (h : literalSymbol L p = some a) : leafTarget L mn p = some (mn a) := by
  simp [leafTarget, h]

theorem leafTarget_eq_some {L : Clause Sym} {mn : Sym → Occurrence} {p : ℕ} {o : Occurrence} :
    leafTarget L mn p = some o ↔ ∃ a, literalSymbol L p = some a ∧ mn a = o := by
  simp [leafTarget, Option.map_eq_some_iff]

/-! ## The glued interaction of a clause -/

section Partition

variable {J : Type u} {ρ : Series Sym} {τ : J → Series Sym}

theorem countProgramme_clause_inl (E : Configuration Sym) (hE : ρ E ≠ 0) :
    (countProgramme ρ τ).clause (Sum.inl ⟨E, hE⟩) = Configuration.out E :=
  countProgramme_clause _

/-- **The glued interaction of a clause `E` of `ρ`**: at each position `p` of a literal of `E`,
at the leaf `a`, a copy of the side of the main end of the link `lk a`, cut at that link, linked
to the literal at `p`. -/
noncomputable def leafGlue (Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ))
    (lk : Sym → Link) (mn : Sym → Occurrence) (E : Configuration Sym) (hE : ρ E ≠ 0) :
    TranscendentalSyntax.Interaction (CountIndex ρ τ) :=
  Γ.glue (Sum.inl ⟨E, hE⟩) (Configuration.out E).length (leafCut (Configuration.out E) lk)
    (leafTarget (Configuration.out E) mn)

/-- The instance `g`, with the sides of the links at the leaves of `E` whose point end is at `g`:
the set that the proof of `point_inst_eq` shows to be closed under the links. -/
def PointSide (Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ)) (lk : Sym → Link)
    (mn pt : Sym → Occurrence) (E : Configuration Sym) (g n : ℕ) : Prop :=
  n = g ∨ ∃ p a, literalSymbol (Configuration.out E) p = some a ∧ (pt a).inst = g ∧
    (Γ.removeLink (lk a)).Reaches (mn a).inst n

variable {R : Set Sym} {s : Sym → Sign} {Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
  {lk : Sym → Link} {mn pt : Sym → Occurrence}

/-- The other end of a link `l ≠ l'` lies on the same side of `l'`. -/
theorem reaches_of_ends {l l' : Link} (hl : l ∈ Γ.links) (hne : l ≠ l') {x y : Occurrence}
    (hxy : (x = l.1 ∧ y = l.2) ∨ (x = l.2 ∧ y = l.1)) {n : ℕ}
    (h : (Γ.removeLink l').Reaches n x.inst) : (Γ.removeLink l').Reaches n y.inst := by
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (Interaction.reaches_removeLink_iff hl hne).1 h
  · exact (Interaction.reaches_removeLink_iff hl hne).2 h

theorem LeafLink.ends_swap {a : Sym} {l : Link} {main point : Occurrence}
    (h : LeafLink ρ τ s Γ a l main point) :
    (point = l.1 ∧ main = l.2) ∨ (point = l.2 ∧ main = l.1) :=
  h.ends.symm.imp And.symm And.symm

/-- An end of the link at `a` is its main end or its point end. -/
theorem LeafLink.eq_main_or_eq_point {a : Sym} {l : Link} {main point : Occurrence}
    (h : LeafLink ρ τ s Γ a l main point) {x : Occurrence} (hx : x = l.1 ∨ x = l.2) :
    x = main ∨ x = point := by
  rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with rfl | rfl <;> simp

/-- **The two ends of the link at a leaf lie on different sides of it**, as the accepted tree is
connected and the link is a bridge. -/
theorem LeafLink.not_reaches {a : Sym} {l : Link} {main point : Occurrence}
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed) (htree : Γ.IsTree)
    (h : LeafLink ρ τ s Γ a l main point) : ¬ (Γ.removeLink l).Reaches main.inst point.inst := by
  intro hr
  have hnot := (htree l h.mem).not_reaches_removeLink hΓ.admissible.connected
  rcases h.ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hnot hr
  · exact hnot hr.symm

/-! ## The hypotheses of step (b) -/

variable [DecidableEq Sym] [DecidableEq J] {C : J → Configuration Sym}

/-- **The hypotheses of step (b)**: `ρ` lies on the leaves `R` with the signs `s`; each `τ_j` is
one configuration `C_j` of the weight `1`, on `R` with the opposite signs, with fresh arguments;
exactly one `C_j` has a literal at each leaf, and only one; and step (a): every accepted
interaction with an instance of some `τ_j` has exactly one instance of each. -/
structure LeafPartitionHypotheses (ρ : Series Sym) (τ : J → Series Sym) (R : Set Sym)
    (s : Sym → Sign) (C : J → Configuration Sym) : Prop where
  liesOn : ρ.LiesOn (signedOn s R)
  single : ∀ j, τ j = Series.single (C j) 1
  heads : ∀ j, (C j).heads ⊆ signedOn (flipSigns s) R
  one : ∀ a ∈ R, ∃ j, (C j).literalCount a = 1 ∧ ∀ j', j' ≠ j → (C j').literalCount a = 0
  fresh : ∀ j, (C j).FreshArguments
  stepA : ∀ δ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
    δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed →
    (∃ j, labelCount (countLabel ρ τ) j δ ≠ 0) → ∀ j, labelCount (countLabel ρ τ) j δ = 1

/-- The literals of a clause of `ρ` are at leaves. -/
theorem LeafPartitionHypotheses.mem (hD : LeafPartitionHypotheses ρ τ R s C)
    {E : Configuration Sym} (hE : ρ E ≠ 0) {p : ℕ} {a : Sym}
    (hp : literalSymbol (Configuration.out E) p = some a) : a ∈ R := by
  obtain ⟨x, hx, rfl⟩ := literalSymbol_eq_some.1 hp
  exact (hD.liesOn E hE (Configuration.head_mem_heads (List.mem_of_getElem? hx))).1

/-! ## Step (b) -/

/-- **The glued interaction is accepted**: each new equation binds the variable of the literal of
a main clause, which occurs at no other literal of it, by fresh arguments. -/
theorem leafGlue_accepted (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed) (htree : Γ.IsTree)
    (hL : ∀ a ∈ R, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {E : Configuration Sym}
    (hE : ρ E ≠ 0) :
    (leafGlue Γ lk mn E hE).Accepted (countProgramme ρ τ).clause (· ∈ R) .closed := by
  unfold leafGlue
  refine Interaction.glue_accepted hΓ (fun p _ o ho => ?_) (fun p x hx _ => ?_)
  · obtain ⟨a, hpa, rfl⟩ := leafTarget_eq_some.1 ho
    rw [leafCut_of hpa]
    obtain ⟨x, hx, rfl⟩ := literalSymbol_eq_some.1 hpa
    have hmem := hD.liesOn E hE (Configuration.head_mem_heads (List.mem_of_getElem? hx))
    have hR : x.symbol ∈ R := hmem.1
    have hxs : x.sign = s x.symbol := hmem.2
    have h := hL _ hR
    obtain ⟨i, j, hi, hj⟩ := h.main_label
    obtain ⟨b, hb, hbs, hbsg⟩ := h.main_literal
    obtain ⟨-, -, -, hbq⟩ := literal_of_label_some hD.single hD.heads hb hi hj
    obtain ⟨y, hy⟩ := Contraction.FreshArguments.var (hD.fresh j) hbq
    refine
      { mem := h.mem
        bridge := htree _ h.mem
        end_eq := h.ends.imp (fun e => e.1) (fun e => e.1)
        literal := ⟨x, b, y, ?_, hb, hR, ?_, hbs.symm, hy, fun q hq b' hb' => ?_⟩ }
    · rw [countProgramme_clause_inl]
      exact hx
    · rw [hxs, hbsg]
      exact (Sign.flip_ne _).symm
    · obtain ⟨i', hi', hq'⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hb')
      have hi'' : Γ.instances[(mn x.symbol).inst]? = some i' := hi'
      rw [hi, Option.some.injEq] at hi''
      subst hi''
      rw [countProgramme_clause, indexConfiguration_of_some hD.single hj] at hq'
      obtain ⟨w, hw, hab⟩ := Contraction.FreshArguments.absent (hD.fresh j) hbq hq' hq
      rw [hy] at hw
      cases hw
      exact hab
  · rw [countProgramme_clause_inl] at hx
    refine ⟨(List.getElem?_eq_some_iff.1 hx).1, ?_⟩
    rw [leafTarget_of (literalSymbol_eq_some.2 ⟨x, hx, rfl⟩)]
    exact Option.some_ne_none _

/-- **Step (a) applies to the glued interaction**: it has one instance of each main clause, as
the side of each target holds the main clause of the target. -/
theorem labelCount_leafGlue (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed) (htree : Γ.IsTree)
    (hL : ∀ a ∈ R, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {E : Configuration Sym}
    (hE : ρ E ≠ 0) {p : ℕ} {a : Sym} (hp : literalSymbol (Configuration.out E) p = some a)
    (j : J) : labelCount (countLabel ρ τ) j (leafGlue Γ lk mn E hE) = 1 := by
  refine hD.stepA _ (leafGlue_accepted hD hΓ htree hL hE) ?_ j
  obtain ⟨i, j₀, hi, hj⟩ := (hL a (hD.mem hE hp)).main_label
  refine ⟨j₀, Nat.pos_iff_ne_zero.1 ?_⟩
  exact Interaction.countP_glue_pos (f := fun i => decide (countLabel ρ τ i = some j₀))
    (e := Sum.inl ⟨E, hE⟩) (cut := leafCut (Configuration.out E) lk)
    (lt_of_literalSymbol hp) (List.getElem?_eq_some_iff.1 hi).1 (leafTarget_of hp) (.refl _) hi
    (decide_eq_true hj)

/-- **No main clause lies on the sides of two literals of `E`**: by step (a), the glued
interaction has one instance of it. -/
theorem not_two_sides (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed) (htree : Γ.IsTree)
    (hL : ∀ a ∈ R, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {E : Configuration Sym}
    (hE : ρ E ≠ 0) {p p' : ℕ} {a a' : Sym} (hp : literalSymbol (Configuration.out E) p = some a)
    (hp' : literalSymbol (Configuration.out E) p' = some a') (hne : p ≠ p') {m : ℕ}
    {i : CountIndex ρ τ} (hm : Γ.instances[m]? = some i) {j : J}
    (hj : countLabel ρ τ i = some j) (hr : (Γ.removeLink (lk a)).Reaches (mn a).inst m)
    (hr' : (Γ.removeLink (lk a')).Reaches (mn a').inst m) : False := by
  have h2 := Interaction.two_le_countP_glue (f := fun i => decide (countLabel ρ τ i = some j))
    (e := Sum.inl ⟨E, hE⟩) (cut := leafCut (Configuration.out E) lk)
    (target := leafTarget (Configuration.out E) mn) (lt_of_literalSymbol hp)
    (lt_of_literalSymbol hp') hne (List.getElem?_eq_some_iff.1 hm).1 (leafTarget_of hp)
    (leafTarget_of hp') (by rw [leafCut_of hp]; exact hr) (by rw [leafCut_of hp']; exact hr') hm
    (decide_eq_true hj)
  have h2' : 2 ≤ labelCount (countLabel ρ τ) j (leafGlue Γ lk mn E hE) := h2
  have := labelCount_leafGlue hD hΓ htree hL hE hp j
  omega

/-- **The literals of a clause are at different leaves** (step (b): "these literals are at
different leaves"): two of them at one leaf would put the main clause of the leaf on two sides. -/
theorem literalSymbol_injective (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed) (htree : Γ.IsTree)
    (hL : ∀ a ∈ R, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {E : Configuration Sym}
    (hE : ρ E ≠ 0) {p p' : ℕ} {a : Sym} (hp : literalSymbol (Configuration.out E) p = some a)
    (hp' : literalSymbol (Configuration.out E) p' = some a) : p = p' := by
  by_contra hne
  obtain ⟨i, j, hi, hj⟩ := (hL a (hD.mem hE hp)).main_label
  exact not_two_sides hD hΓ htree hL hE hp hp' hne hi hj (.refl _) (.refl _)

/-- **Every main clause lies on the side of some literal of `E`** (step (b): "the parts `Γ_i`,
for the literals of `E`, contain each block test once in all"). -/
theorem exists_side (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed) (htree : Γ.IsTree)
    (hL : ∀ a ∈ R, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {E : Configuration Sym}
    (hE : ρ E ≠ 0) {p₀ : ℕ} {a₀ : Sym} (hp₀ : literalSymbol (Configuration.out E) p₀ = some a₀)
    (j : J) :
    ∃ p a, literalSymbol (Configuration.out E) p = some a ∧ ∃ m i, Γ.instances[m]? = some i ∧
      countLabel ρ τ i = some j ∧ (Γ.removeLink (lk a)).Reaches (mn a).inst m := by
  have h := labelCount_leafGlue hD hΓ htree hL hE hp₀ j
  obtain ⟨n, i, hn, hi⟩ := exists_index_of_labelCount_pos (lab := countLabel ρ τ) (j := j)
    (δ := leafGlue Γ lk mn E hE) (by rw [h]; exact Nat.one_pos)
  rcases Interaction.glue_mem_cases (List.mem_of_getElem? hn) with
    rfl | ⟨p, -, o, ho, m, -, hr, hm⟩
  · simp [countLabel] at hi
  · obtain ⟨a, hpa, rfl⟩ := leafTarget_eq_some.1 ho
    rw [leafCut_of hpa] at hr
    exact ⟨p, a, hpa, m, i, hm, hi, hr⟩

/-- **The point end of the link at a leaf of `E` lies on the side of no literal of `E`** (step
(b): "It lies in none of the parts"). -/
theorem not_reaches_point (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed) (htree : Γ.IsTree)
    (hL : ∀ a ∈ R, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {E : Configuration Sym}
    (hE : ρ E ≠ 0) {p p' : ℕ} {a a' : Sym} (hp : literalSymbol (Configuration.out E) p = some a)
    (hp' : literalSymbol (Configuration.out E) p' = some a') :
    ¬ (Γ.removeLink (lk a')).Reaches (mn a').inst (pt a).inst := by
  intro hr
  have h := hL a (hD.mem hE hp)
  by_cases haa : a = a'
  · subst haa
    exact h.not_reaches hΓ htree hr
  · have hne : p ≠ p' := by
      rintro rfl
      rw [hp, Option.some.injEq] at hp'
      exact haa hp'
    have hlk : lk a ≠ lk a' := fun e => haa (h.symbol_eq (hL a' (hD.mem hE hp')) e)
    obtain ⟨i, j, hi, hj⟩ := h.main_label
    exact not_two_sides hD hΓ htree hL hE hp hp' hne hi hj (.refl _)
      (reaches_of_ends h.mem hlk h.ends_swap hr)

/-- **The literals of the instance of the point end are at leaves of `E`** (step (b): "the links
at `γ`, which lead to block tests in these parts, are links at leaves of `E`"), and each is the
point end of the link at its leaf. -/
theorem point_of_inst (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j Γ = 1) (htree : Γ.IsTree)
    (hL : ∀ a ∈ R, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {E : Configuration Sym}
    (hE : ρ E ≠ 0) {p : ℕ} {a : Sym} (hp : literalSymbol (Configuration.out E) p = some a)
    {o : Occurrence} {x : Literal Sym} (ho : o.inst = (pt a).inst)
    (hx : Γ.literal (countProgramme ρ τ).clause o = some x) :
    o = pt x.symbol ∧ ∃ p', literalSymbol (Configuration.out E) p' = some x.symbol := by
  obtain ⟨i, hi, hl⟩ := (hL a (hD.mem hE hp)).point_label
  rw [← ho] at hi
  obtain ⟨hR'', -⟩ := literal_of_label_none hD.liesOn hx hi hl
  have h'' := hL _ hR''
  have hop : o = pt x.symbol := h''.eq_point hD.liesOn hΓ hx rfl hi hl
  refine ⟨hop, ?_⟩
  obtain ⟨i'', j'', hi'', hj''⟩ := h''.main_label
  obtain ⟨p', a', hp', m, i', hm, hj', hr⟩ := exists_side hD hΓ htree hL hE hp j''
  have hmeq : m = (mn x.symbol).inst := eq_of_labelCount_le_one (h1 j'').le hm hj' hi'' hj''
  subst hmeq
  by_cases hlk : lk x.symbol = lk a'
  · rw [← h''.symbol_eq (hL a' (hD.mem hE hp')) hlk] at hp'
    exact ⟨p', hp'⟩
  · exfalso
    have hr2 := reaches_of_ends h''.mem hlk h''.ends hr
    rw [← hop, ho] at hr2
    exact not_reaches_point hD hΓ htree hL hE hp hp' hr2

/-- **The point ends of the links at the leaves of `E` lie in one instance** (step (b): "the link
at each leaf `j` of `E` ends at `γ`"): the instance `γ`, with the sides of the leaves whose point
end is at `γ`, is closed under the links (`PointSide`), so it holds every instance, and no point
end lies on a side. -/
theorem point_inst_eq (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j Γ = 1) (htree : Γ.IsTree)
    (hL : ∀ a ∈ R, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {E : Configuration Sym}
    (hE : ρ E ≠ 0) {p p' : ℕ} {a a' : Sym} (hp : literalSymbol (Configuration.out E) p = some a)
    (hp' : literalSymbol (Configuration.out E) p' = some a') : (pt a').inst = (pt a).inst := by
  have hstep : ∀ l ∈ Γ.links, ∀ x y : Occurrence, ((x = l.1 ∧ y = l.2) ∨ (x = l.2 ∧ y = l.1)) →
      PointSide Γ lk mn pt E (pt a).inst x.inst → PointSide Γ lk mn pt E (pt a).inst y.inst := by
    intro l hl x y hxy hx
    rcases hx with hx | ⟨p'', a'', hp'', hg'', hr''⟩
    · -- `x` is at `γ`: `l` is the link at a leaf of `E`, and `y` is its main end
      obtain ⟨y₁, y₂, h₁, h₂, -, hsym, -⟩ := link_literals hΓ.admissible hl
      obtain ⟨z, hz⟩ : ∃ z, Γ.literal (countProgramme ρ τ).clause x = some z := by
        rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact ⟨y₁, h₁⟩
        · exact ⟨y₂, h₂⟩
      obtain ⟨hxz, p₃, hp₃⟩ := point_of_inst hD hΓ h1 htree hL hE hp hx hz
      have h₃ := hL _ (hD.mem hE hp₃)
      have hl₃ : l = lk z.symbol := by
        rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact h₃.unique _ hl z hz rfl
        · rw [hz, Option.some.injEq] at h₂
          subst h₂
          exact h₃.unique _ hl y₁ h₁ hsym.symm
      subst hl₃
      have hl12 := (Interaction.endpoints_nodup_iff.1 hΓ.admissible.disjoint).1 _ hl
      have hy : y = mn z.symbol := by
        rcases h₃.eq_main_or_eq_point (hxy.imp (fun e => e.2) (fun e => e.2)).symm with h | h
        · exact h
        · exfalso
          rw [← hxz] at h
          rcases hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact hl12 (e1.symm.trans (h.symm.trans e2))
          · exact hl12 (e2.symm.trans (h.trans e1))
      subst hy
      exact Or.inr ⟨p₃, z.symbol, hp₃, by rw [← hxz]; exact hx, .refl _⟩
    · -- `x` is on the side of the leaf `a''`
      by_cases hne : l = lk a''
      · subst hne
        rcases (hL a'' (hD.mem hE hp'')).eq_main_or_eq_point
          (hxy.imp (fun e => e.2) (fun e => e.2)).symm with h | h
        · subst h
          exact Or.inr ⟨p'', a'', hp'', hg'', .refl _⟩
        · subst h
          exact Or.inl hg''
      · exact Or.inr ⟨p'', a'', hp'', hg'', reaches_of_ends hl hne hxy hr''⟩
  have hS : ∀ l ∈ Γ.links, PointSide Γ lk mn pt E (pt a).inst l.1.inst ↔
      PointSide Γ lk mn pt E (pt a).inst l.2.inst := fun l hl =>
    ⟨hstep l hl l.1 l.2 (Or.inl ⟨rfl, rfl⟩), hstep l hl l.2 l.1 (Or.inr ⟨rfl, rfl⟩)⟩
  obtain ⟨i, hi, -⟩ := (hL a (hD.mem hE hp)).point_label
  obtain ⟨i', hi', -⟩ := (hL a' (hD.mem hE hp')).point_label
  rcases Interaction.mem_of_closed hΓ.admissible.connected hS
      (List.getElem?_eq_some_iff.1 hi).1 (Or.inl rfl) (List.getElem?_eq_some_iff.1 hi').1 with
    h | ⟨p'', a'', hp'', -, hr''⟩
  · exact h
  · exact absurd hr'' (not_reaches_point hD hΓ htree hL hE hp' hp'')

/-- **`E` has the leaves of `γ`**: a symbol is a leaf of `E` exactly when it is a leaf and the
point end of its link is in the instance `γ` of the point ends of the leaves of `E`. -/
theorem literalCount_pos_iff (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j Γ = 1) (htree : Γ.IsTree)
    (hL : ∀ a ∈ R, LeafLink ρ τ s Γ a (lk a) (mn a) (pt a)) {E : Configuration Sym}
    (hE : ρ E ≠ 0) {p : ℕ} {a : Sym} (hp : literalSymbol (Configuration.out E) p = some a)
    (b : Sym) : 0 < E.literalCount b ↔ b ∈ R ∧ (pt b).inst = (pt a).inst := by
  rw [Configuration.literalCount_eq_countAt_out]
  constructor
  · intro hb
    obtain ⟨q, x, hq, rfl⟩ := exists_getElem?_of_countAt_pos hb
    have hq' : literalSymbol (Configuration.out E) q = some x.symbol :=
      literalSymbol_eq_some.2 ⟨x, hq, rfl⟩
    exact ⟨hD.mem hE hq', point_inst_eq hD hΓ h1 htree hL hE hp hq'⟩
  · rintro ⟨hbR, hg⟩
    obtain ⟨x, hx, hxb, -⟩ := (hL b hbR).point_literal
    obtain ⟨-, p', hp'⟩ := point_of_inst hD hΓ h1 htree hL hE hp hg hx
    rw [hxb] at hp'
    obtain ⟨y, hy, hyb⟩ := literalSymbol_eq_some.1 hp'
    exact countAt_pos_of_getElem? hy hyb

/-- **Step (b) for any series** (the theorem "Tight types at F_rec" (LOG-154), being placed in
Paper III (Logic) Section 5.6, step (b) of its proof, after step (b) of the proof of Theorem
5.7(3) (LOG-052) in Paper III at main 1bc4e5e9): under the hypotheses of step (b), with an
accepted tree that has one instance of each main clause, (1) a clause of `ρ` has at most one
literal at each symbol; (2) two clauses of `ρ` with a common leaf have the same number of literals
at every symbol; (3) every leaf is a leaf of a clause of `ρ`. -/
theorem leafPartition (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : ∃ Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
      Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed ∧
        (∀ j, labelCount (countLabel ρ τ) j Γ = 1) ∧ Γ.IsTree) :
    (∀ E, ρ E ≠ 0 → ∀ a, E.literalCount a ≤ 1) ∧
    (∀ E E', ρ E ≠ 0 → ρ E' ≠ 0 → ∀ a, 0 < E.literalCount a → 0 < E'.literalCount a →
      ∀ b, E.literalCount b = E'.literalCount b) ∧
    (∀ a ∈ R, ∃ E, ρ E ≠ 0 ∧ E.literalCount a = 1) := by
  classical
  obtain ⟨Γ, hΓ, h1, htree⟩ := hΓ
  have hll : ∀ a, ∃ (l : Link) (main point : Occurrence), a ∈ R →
      LeafLink ρ τ s Γ a l main point := by
    intro a
    by_cases ha : a ∈ R
    · obtain ⟨l, main, point, h⟩ := exists_leafLink hD.liesOn hD.single hD.heads hD.one hΓ h1 ha
      exact ⟨l, main, point, fun _ => h⟩
    · exact ⟨(⟨0, 0⟩, ⟨0, 0⟩), ⟨0, 0⟩, ⟨0, 0⟩, fun h => absurd h ha⟩
  choose lk mn pt hL using hll
  -- (1) at most one literal at each symbol
  have hle : ∀ E, ρ E ≠ 0 → ∀ a, E.literalCount a ≤ 1 := by
    intro E hE a
    rw [Configuration.literalCount_eq_countAt_out]
    by_contra hlt
    have h2 : 2 ≤ (Configuration.out E).countP (literalAt a) := by
      unfold countAt at hlt
      omega
    obtain ⟨q, q', hq, hq', hne, hy, hy'⟩ := exists_two_of_two_le_countP h2
    obtain ⟨x, hx, hxa⟩ := literalAt_eq_true.1 hy
    obtain ⟨x', hx', hxa'⟩ := literalAt_eq_true.1 hy'
    exact hne (literalSymbol_injective hD hΓ htree hL hE
      (literalSymbol_eq_some.2 ⟨x, by rw [List.getElem?_eq_getElem hq, hx], hxa⟩)
      (literalSymbol_eq_some.2 ⟨x', by rw [List.getElem?_eq_getElem hq', hx'], hxa'⟩))
  refine ⟨hle, fun E E' hE hE' a ha ha' b => ?_, fun a ha => ?_⟩
  · -- (2) a common leaf gives the same leaves
    rw [Configuration.literalCount_eq_countAt_out] at ha ha'
    obtain ⟨q, x, hq, hxa⟩ := exists_getElem?_of_countAt_pos ha
    obtain ⟨q', x', hq', hxa'⟩ := exists_getElem?_of_countAt_pos ha'
    have hiff := literalCount_pos_iff hD hΓ h1 htree hL hE
      (literalSymbol_eq_some.2 ⟨x, hq, hxa⟩) b
    have hiff' := literalCount_pos_iff hD hΓ h1 htree hL hE'
      (literalSymbol_eq_some.2 ⟨x', hq', hxa'⟩) b
    have hb := hle E hE b
    have hb' := hle E' hE' b
    by_cases hpos : 0 < E.literalCount b
    · have : 0 < E'.literalCount b := hiff'.2 (hiff.1 hpos)
      omega
    · have : ¬ 0 < E'.literalCount b := fun h => hpos (hiff.2 (hiff'.1 h))
      omega
  · -- (3) every leaf is a leaf of a clause: the clause at the point end of its link
    obtain ⟨i, hi, hl⟩ := (hL a ha).point_label
    obtain ⟨x, hx, hxa, -⟩ := (hL a ha).point_literal
    refine ⟨indexConfiguration i, indexConfiguration_of_none hl, ?_⟩
    have hpos : 0 < (indexConfiguration i).literalCount a := by
      obtain ⟨i', hi', hq⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hx)
      rw [hi, Option.some.injEq] at hi'
      subst hi'
      rw [countProgramme_clause] at hq
      rw [Configuration.literalCount_eq_countAt_out]
      exact countAt_pos_of_getElem? hq hxa
    have := hle _ (indexConfiguration_of_none hl) a
    omega

/-- **The leaves of the clauses of `ρ` with literals form a partition of `R`**: each set of
leaves lies in `R`, two of them are equal or disjoint, and every leaf lies in one. -/
theorem leafSets_partition (hD : LeafPartitionHypotheses ρ τ R s C)
    (hΓ : ∃ Γ : TranscendentalSyntax.Interaction (CountIndex ρ τ),
      Γ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed ∧
        (∀ j, labelCount (countLabel ρ τ) j Γ = 1) ∧ Γ.IsTree) :
    (∀ E, ρ E ≠ 0 → E.leafSet ⊆ R) ∧
    (∀ E E', ρ E ≠ 0 → ρ E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet) ∧
    (∀ a ∈ R, ∃ E, ρ E ≠ 0 ∧ a ∈ E.leafSet) := by
  obtain ⟨-, h2, h3⟩ := leafPartition hD hΓ
  refine ⟨fun E hE a ha => ?_, fun E E' hE hE' => ?_, fun a ha => ?_⟩
  · have ha' : 0 < countAt a (Configuration.out E) := by
      rw [← Configuration.literalCount_eq_countAt_out]
      exact ha
    obtain ⟨q, x, hq, rfl⟩ := exists_getElem?_of_countAt_pos ha'
    exact (hD.liesOn E hE (Configuration.head_mem_heads (List.mem_of_getElem? hq))).1
  · by_cases h : ∃ a, a ∈ E.leafSet ∧ a ∈ E'.leafSet
    · obtain ⟨a, ha, ha'⟩ := h
      left
      ext b
      exact ⟨fun hb => by
          show 0 < E'.literalCount b
          rw [← h2 E E' hE hE' a ha ha' b]
          exact hb,
        fun hb => by
          show 0 < E.literalCount b
          rw [h2 E E' hE hE' a ha ha' b]
          exact hb⟩
    · right
      exact Set.disjoint_left.2 fun a ha ha' => h ⟨a, ha, ha'⟩
  · obtain ⟨E, hE, h1⟩ := h3 a ha
    exact ⟨E, hE, show 0 < E.literalCount a by omega⟩

end Partition

/-! ## At the record focus and in the free interpretation -/

section RecordFocus

/-- A leaf part with one literal whose argument is a variable: the kinds `single` with a
variable `t'` and `polarSingle` with a variable shape. -/
def LeafKind.IsVariable : LeafKind Sym → Prop
  | .single _ t' => ∃ w, t' = .var w
  | .count _ _ => False
  | .polarSingle t => ∃ w, t = .var w
  | .polarCount _ _ _ => False

theorem LeafKind.IsVariable.isSingle {k : LeafKind Sym} (h : k.IsVariable) : k.IsSingle := by
  cases k with
  | single t t' => trivial
  | count c₀ c₁ => exact False.elim h
  | polarSingle t => trivial
  | polarCount c₀ c₁ k => exact False.elim h

variable {m : Sym} {s : Sym → Sign} {κ : Sym → LeafKind Sym}

/-- A leaf part with one literal whose argument is a variable has fresh arguments. -/
theorem freshArguments_kindMain {a : Sym} (h : (κ a).IsVariable) :
    (kindMain s κ a).FreshArguments := by
  have hv : ∃ w, kindMain s κ a = Configuration.mk [.literal ⟨(s a).flip, a, .var w⟩] := by
    unfold kindMain
    cases hκ : κ a with
    | single t t' =>
      rw [hκ] at h
      obtain ⟨w, rfl⟩ := h
      exact ⟨w, rfl⟩
    | count c₀ c₁ => rw [hκ] at h; exact False.elim h
    | polarSingle t =>
      rw [hκ] at h
      obtain ⟨w, rfl⟩ := h
      exact ⟨w, rfl⟩
    | polarCount c₀ c₁ k => rw [hκ] at h; exact False.elim h
  obtain ⟨w, hw⟩ := hv
  rw [hw]
  exact Configuration.freshArguments_mk.2 (freshArguments_singleton _ _ _)

/-- The kinds of the leaves in the free interpretation, in which every atom stands for `A_y`: a
leaf with the sign `+` is generated, with the leaf part `[a(y)]`; a leaf with the sign `-` is
polar, with the shape `[a(y)]` as its leaf part. -/
def freeKind (s : Sym → Sign) (y : ℕ) (a : Sym) : LeafKind Sym :=
  if s a = .pos then .single (.var y) (.var y) else .polarSingle (.var y)

variable [DecidableEq Sym] {F : Formula Sym} {n : Sym}

/-- **Step (b) at the record focus** (the theorem "Tight types at F_rec" (LOG-154), being placed
in Paper III (Logic) Section 5.6, step (b) of its proof): for a point `u` of `F` in the types of
the generated and polar leaves, when each leaf part is one literal whose argument is a variable,
(1) a clause of `u` has at most one literal at each symbol, (2) two clauses of `u` with a common
leaf have the same number of literals at every symbol, and (3) every leaf of `F` is a leaf of a
clause of `u`. -/
theorem leafPartition_blockTests (hn : n ≠ m) (s : Sym → Sign) (w : Switching F)
    (hF : F.DistinctLeaves) (hκ : ∀ a ∈ F.leaves, (κ a).Valid)
    (hvar : ∀ a ∈ F.leaves, (κ a).IsVariable) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (kindGenerators m s κ)) :
    (∀ E, u E ≠ 0 → ∀ a, E.literalCount a ≤ 1) ∧
    (∀ E E', u E ≠ 0 → u E' ≠ 0 → ∀ a, 0 < E.literalCount a → 0 < E'.literalCount a →
      ∀ b, E.literalCount b = E'.literalCount b) ∧
    (∀ a ∈ F.leaves, ∃ E, u E ≠ 0 ∧ E.literalCount a = 1) := by
  have hsingle : ∀ a ∈ F.leaves, (κ a).IsSingle := fun a ha => (hvar a ha).isSingle
  have hρu := pointAndAux_of_isSingle (s := s) w hF hsingle u
  obtain ⟨K₀, -, -, hA, -⟩ := recordsCount_blockTests hn s w hF hκ hu
  obtain ⟨K₁, -, -, Γ, hΓ, -, hΓ1, hΓt⟩ := exists_accepted_mainClause hn s w hF hκ hu
  obtain ⟨hC, hone⟩ := mainClause_hypotheses (s := s) w hF hsingle
  have hwf := w.wellFormed hF
  have hD : LeafPartitionHypotheses (pointAndAux u (kindAux s κ) w.blocks)
      (fun j : w.blocks => mainClause (kindMain s κ) j.1) (↑F.leaves : Set Sym) s
      (fun j : w.blocks => ∏ i ∈ j.1, kindMain s κ i) :=
    { liesOn := by
        rw [hρu]
        exact Formula.liesOn_of_mem_points hu
      single := fun _ => rfl
      heads := hC
      one := hone
      fresh := fun j => Configuration.FreshArguments.prod _ _ fun i hi =>
        freshArguments_kindMain (hvar i (hwf.subset _ j.2 hi))
      stepA := fun δ hδ hmain => (hA δ hδ hmain).2.1 }
  obtain ⟨h1, h2, h3⟩ := leafPartition hD ⟨Γ, hΓ, hΓ1, hΓt⟩
  rw [hρu] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Step (b) in the free interpretation** (the theorem "Tight types at F_rec" (LOG-154), being
placed in Paper III (Logic) Section 5.6, step (b) of its proof): let `u` be a point of the type of
`F` at `F_rec` in the free interpretation, in which every atom stands for `A_y`
(`shapeInterpretation` with the sign `+` and the shapes `{[y]}` at every atom). Then a clause of
`u` has one literal at each of its leaves, the sets of leaves of the clauses of `u` lie in the
leaves of `F`, two of them are equal or disjoint, and every leaf of `F` lies in one: the sets of
leaves of the clauses of `u` with literals form a partition of the leaves of `F`. Step (e) of the
proof applies this to a point that need not be uniform. -/
theorem leafPartition_freePoint {Atom : Type v} {atom : Sym → Atom} {o : Sym} (y : ℕ)
    (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]})))) :
    (∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1) ∧
    (∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves) ∧
    (∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet) ∧
    (∀ a ∈ F.leaves, ∃ E, u E ≠ 0 ∧ a ∈ E.leafSet) := by
  have hshape : ∀ a ∈ F.leaves, (freeKind s y a).shapes =
      (fun _ : Atom => ({[.var y]} : Set (List (Term Sym)))) (atom a) := by
    intro a _
    unfold freeKind
    split_ifs <;> rfl
  have hgen : ∀ a ∈ F.leaves,
      ((freeKind s y a).IsGenerated ↔ s a = (fun _ : Atom => Sign.pos) (atom a)) := by
    intro a _
    unfold freeKind
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => trivial⟩
    · exact ⟨fun h' => False.elim h', fun h' => absurd h' h⟩
  have hκ : ∀ a ∈ F.leaves, (freeKind s y a).Valid := by
    intro a _
    unfold freeKind
    split_ifs
    · exact LeafKind.valid_single_var _ y
    · trivial
  have hvar : ∀ a ∈ F.leaves, (freeKind s y a).IsVariable := by
    intro a _
    unfold freeKind
    split_ifs
    · exact ⟨y, rfl⟩
    · exact ⟨y, rfl⟩
  have hpts : u ∈ F.points (RecAccepts m) s (kindGenerators m s (freeKind s y)) := by
    rw [← points_shapeInterpretation (m := m) (o := o) (atom := atom) (s := s)
      (σ := fun _ : Atom => Sign.pos) (𝒬 := fun _ : Atom => ({[.var y]} : Set (List (Term Sym))))
      (κ := freeKind s y) (F := F) hshape hgen]
    exact hu
  obtain ⟨h1, h2, h3⟩ := leafPartition_blockTests hn s (Switching.leftmost F) hF hκ hvar hpts
  refine ⟨fun E hE a ha => ?_, fun E hE a ha => ?_, fun E E' hE hE' => ?_, fun a ha => ?_⟩
  · have := h1 E hE a
    have ha' : 0 < E.literalCount a := ha
    omega
  · have ha' : 0 < countAt a (Configuration.out E) := by
      rw [← Configuration.literalCount_eq_countAt_out]
      exact ha
    obtain ⟨q, x, hq, rfl⟩ := exists_getElem?_of_countAt_pos ha'
    exact (Formula.liesOn_of_mem_points hpts E hE
      (Configuration.head_mem_heads (List.mem_of_getElem? hq))).1
  · by_cases h : ∃ a, a ∈ E.leafSet ∧ a ∈ E'.leafSet
    · obtain ⟨a, ha, ha'⟩ := h
      left
      ext b
      exact ⟨fun hb => by
          show 0 < E'.literalCount b
          rw [← h2 E E' hE hE' a ha ha' b]
          exact hb,
        fun hb => by
          show 0 < E.literalCount b
          rw [h2 E E' hE hE' a ha ha' b]
          exact hb⟩
    · right
      exact Set.disjoint_left.2 fun a ha ha' => h ⟨a, ha, ha'⟩
  · obtain ⟨E, hE, h1⟩ := h3 a ha
    exact ⟨E, hE, show 0 < E.literalCount a by omega⟩

/-- **Step (b) for uniform points** (the theorem "Tight types at F_rec" (LOG-154), being placed in
Paper III (Logic) Section 5.6, step (b) of its proof): for a uniform point `u` of `F` for a class
of interpretations that contains the free interpretation, the sets of leaves of the clauses of `u`
with literals form a partition of the leaves of `F`, and such a clause has one literal at each of
its leaves. -/
theorem leafPartition_free {Atom : Type v} {atom : Sym → Atom} {o : Sym}
    {Cl : Set (Interpretation Atom Sym)} (y : ℕ)
    (hCl : shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}) ∈ Cl) (hn : n ≠ m)
    (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s Cl F) :
    (∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1) ∧
    (∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves) ∧
    (∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet) ∧
    (∀ a ∈ F.leaves, ∃ E, u E ≠ 0 ∧ a ∈ E.leafSet) :=
  leafPartition_freePoint y hn s hF (hu.2 _ hCl)

/-- **Step (b) for the uniform points of the theorem "Tight types at F_rec"** (LOG-154), being
placed in Paper III (Logic) Section 5.6: for a uniform point `u` of `F` at `F_rec` with the tight
interpretations, a clause of `u` has one literal at each of its leaves, and the sets of leaves of
the clauses of `u` with literals form a partition of the leaves of `F`. -/
theorem leafPartition_tight {Atom : Type v} {atom : Sym → Atom} {o : Sym} (hn : n ≠ m)
    (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F) :
    (∀ E, u E ≠ 0 → ∀ a ∈ E.leafSet, E.literalCount a = 1) ∧
    (∀ E, u E ≠ 0 → E.leafSet ⊆ ↑F.leaves) ∧
    (∀ E E', u E ≠ 0 → u E' ≠ 0 → E.leafSet = E'.leafSet ∨ Disjoint E.leafSet E'.leafSet) ∧
    (∀ a ∈ F.leaves, ∃ E, u E ≠ 0 ∧ a ∈ E.leafSet) :=
  leafPartition_free 0 (shapeInterpretation_mem m o _ _) hn s hF hu

end RecordFocus

end AtOne

end Contraction
