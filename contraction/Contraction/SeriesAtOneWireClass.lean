import Contraction.SeriesAtOneWireIso
import Contraction.SeriesAtOneWireResidual

/-!
# Wire execution classes and coefficient sums

A source index is kept distinct even if its clause equals another
source clause. The equivalence is formed before taking any sums.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v w
variable {I : Type u} {J : Type w} {Symbol : Type v}

section Classes

variable (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (k : ℕ)
    (hex : ∀ i : I, ∃ L : List (ℕ × J),
      (expandStar i L k).Accepted (Sum.elim P Q) A .closed)

/-- A chosen accepted numbered expansion of each source index. -/
noncomputable def chosenStar (i : I) : TranscendentalSyntax.Interaction (I ⊕ J) :=
  expandStar i (Classical.choose (hex i)) k

theorem chosenStar_accepted (i : I) :
    (chosenStar P Q A k hex i).Accepted (Sum.elim P Q) A .closed :=
  Classical.choose_spec (hex i)

theorem chosenStar_centre (i : I) :
    (chosenStar P Q A k hex i).instances[0]? = some (.inl i) := rfl

/-- An expansion has exactly one ordinary source label. -/
theorem chosenStar_source (i j : I) (c : ℕ)
    (hc : (chosenStar P Q A k hex i).instances[c]? = some (.inl j)) :
    i = j := by
  cases c with
  | zero =>
    rw [chosenStar_centre] at hc
    exact Sum.inl.inj (Option.some.inj hc)
  | succ c =>
    change (expandStar i (Classical.choose (hex i)) k).instances[c+1]? = some (.inl j) at hc
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    rw [expandStar_length] at hlt
    let n : Fin (Classical.choose (hex i)).length := ⟨c, by omega⟩
    change (expandStar i (Classical.choose (hex i)) k).instances[n.val+1]? = _ at hc
    rw [expandStar_leaf i (Classical.choose (hex i)) k n] at hc
    cases hc

noncomputable def wireClass (i : I) : Execution (Sum.elim P Q) A .closed :=
  Execution.mk _ A .closed (chosenStar P Q A k hex i)
    (chosenStar_accepted P Q A k hex i)

/-- Different ordinary source indices produce different classes;
all accepted classes occur if each has a centre and same-centre
stars are isomorphic. -/
theorem wireClass_bijective
    (hcentre : ∀ δ : TranscendentalSyntax.Interaction (I ⊕ J),
      δ.Accepted (Sum.elim P Q) A .closed →
      ∃ (c : ℕ) (i : I), δ.instances[c]? = some (.inl i))
    (hiso : ∀ δ δ' : TranscendentalSyntax.Interaction (I ⊕ J),
      δ.Accepted (Sum.elim P Q) A .closed →
      δ'.Accepted (Sum.elim P Q) A .closed →
      ∀ (c c' : ℕ) (i : I), δ.instances[c]? = some (.inl i) →
        δ'.instances[c']? = some (.inl i) →
        TranscendentalSyntax.Interaction.Isomorphic δ δ') :
    Function.Bijective (wireClass P Q A k hex) := by
  constructor
  · intro i j he
    obtain ⟨e⟩ := (show TranscendentalSyntax.Interaction.Isomorphic
      (chosenStar P Q A k hex i) (chosenStar P Q A k hex j) from Quotient.exact he)
    have hc := (chosenStar_centre P Q A k hex i)
    have hl := e.label 0 (List.getElem?_eq_some_iff.1 hc).1
    rw [hc] at hl
    exact (chosenStar_source P Q A k hex j i (e.toFun 0) hl).symm
  · intro z
    let δ := Execution.rep (Sum.elim P Q) A .closed z
    have hδ := Execution.rep_accepted (Sum.elim P Q) A .closed z
    obtain ⟨c, i, hi⟩ := hcentre δ hδ
    have he := hiso δ (chosenStar P Q A k hex i) hδ
      (chosenStar_accepted P Q A k hex i) c 0 i hi
      (chosenStar_centre P Q A k hex i)
    exact ⟨i, (Execution.eq_mk_of_isomorphic
      (chosenStar_accepted P Q A k hex i) he).symm⟩

end Classes

/-- Reindex an execution by ordinary source indices. This is an
exact equality of extended coefficients, not a finite-support
or positive-weight approximation. -/
theorem executeIndexed_of_class_bijection [DecidableEq Symbol]
    (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (w : I → ℝ≥0∞) (D : I → Clause Symbol)
    (f : I → Execution (Sum.elim P Q) A .closed)
    (hf : Function.Bijective f)
    (hres : ∀ i, Configuration.mk (Execution.resolvent (Sum.elim P Q) A .closed (f i)) =
      Configuration.mk (D i))
    (hw : ∀ i, groupoidWeight (Sum.elim w (fun _ => 1))
      (Execution.rep (Sum.elim P Q) A .closed (f i)) = w i) :
    executeIndexed (Sum.elim P Q) (Sum.elim w (fun _ => 1)) A = present D w := by
  funext C
  let e : {i : I // Configuration.mk (D i) = C} ≃
      {z : Execution (Sum.elim P Q) A .closed //
        Configuration.mk (Execution.resolvent (Sum.elim P Q) A .closed z) = C} :=
    Equiv.ofBijective (fun i => ⟨f i.1, (hres i.1).trans i.2⟩) (by
      constructor
      · intro i j h
        exact Subtype.ext (hf.1 (congrArg Subtype.val h))
      · intro z
        obtain ⟨i, hi⟩ := hf.2 z.1
        refine ⟨⟨i, ?_⟩, Subtype.ext hi⟩
        exact (hres i).symm.trans ((congrArg (fun d => Configuration.mk
          (Execution.resolvent (Sum.elim P Q) A .closed d)) hi).trans z.2))
  unfold executeIndexed present
  calc
    _ = ∑' i : {i : I // Configuration.mk (D i) = C},
        groupoidWeight (Sum.elim w (fun _ => 1))
          (Execution.rep (Sum.elim P Q) A .closed (e i).1) :=
      (e.tsum_eq (fun z : {z : Execution (Sum.elim P Q) A .closed //
        Configuration.mk (Execution.resolvent (Sum.elim P Q) A .closed z) = C} =>
        groupoidWeight (Sum.elim w (fun _ => 1))
          (Execution.rep (Sum.elim P Q) A .closed z.1))).symm
    _ = _ := tsum_congr fun i => hw i.1


/-- A chosen expansion has the forward residual and centre weight.
Combining existence, uniqueness and these laws gives weighted
execution on the transported source presentation. -/
theorem executeIndexed_leafCut [DecidableEq Symbol]
    (P : I → Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (k : ℕ) (w : I → ℝ≥0∞) (D : I → Clause Symbol)
    (hex : ∀ i : I, ∃ L : List (ℕ × J),
      (expandStar i L k).Accepted (Sum.elim P Q) A .closed)
    (hstar : ∀ δ : TranscendentalSyntax.Interaction (I ⊕ J),
      δ.Accepted (Sum.elim P Q) A .closed →
      ∃ c, c < δ.instances.length ∧ IsCentre δ c ∧
        ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n))
    (hiso : ∀ δ δ' : TranscendentalSyntax.Interaction (I ⊕ J),
      δ.Accepted (Sum.elim P Q) A .closed →
      δ'.Accepted (Sum.elim P Q) A .closed →
      ∀ (c c' : ℕ) (i : I), δ.instances[c]? = some (.inl i) →
        δ'.instances[c']? = some (.inl i) →
        TranscendentalSyntax.Interaction.Isomorphic δ δ')
    (hres : ∀ δ : TranscendentalSyntax.Interaction (I ⊕ J),
      δ.Accepted (Sum.elim P Q) A .closed →
      ∃ (c : ℕ) (i : I), δ.instances[c]? = some (.inl i) ∧
        Configuration.mk (δ.resolvent (Sum.elim P Q)) = Configuration.mk (D i))
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k) :
    executeIndexed (Sum.elim P Q) (Sum.elim w (fun _ => 1)) A = present D w := by
  apply executeIndexed_of_class_bijection P Q A w D (wireClass P Q A k hex)
  · apply wireClass_bijective P Q A k hex _ hiso
    intro δ h
    obtain ⟨c, _, ⟨i, hi⟩, _⟩ := hstar δ h
    exact ⟨c, i, hi⟩
  · intro i
    let δ := chosenStar P Q A k hex i
    have h := chosenStar_accepted P Q A k hex i
    obtain ⟨c, j, hj, hr⟩ := hres δ h
    have he := chosenStar_source P Q A k hex i j c hj
    exact (residualConfiguration_mk (Sum.elim P Q) A δ h).trans
      (hr.trans (congrArg (fun x => Configuration.mk (D x)) he.symm))
  · intro i
    let δ := chosenStar P Q A k hex i
    have h := chosenStar_accepted P Q A k hex i
    have hi := chosenStar_centre P Q A k hex i
    have ht := (List.getElem?_eq_some_iff.1 hi).1
    have hc : IsCentre δ 0 := ⟨i, hi⟩
    have hs := star_at_centre 0 ht hc (hstar δ h)
    exact (native_groupoidWeight_rep_mk (Sum.elim P Q) A
      (Sum.elim w (fun _ => 1)) δ h).trans
      (leafCut_groupoidWeight P Q A k 0 h hc hs hpos w ht i hi)

namespace Tagged

variable {Base : Type v}

/-- Right wire execution is exactly literal-head transport of the
indexed ordinary presentation, with its original coefficients. -/
theorem executeIndexed_wire_input [DecidableEq Base] (X Y : SignedInterface Base)
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (P : I → Clause (ℕ × Base)) (w : I → ℝ≥0∞)
    (hP : ∀ x a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged i) (Y.tagged j) a.symbol a.sign) :
    executeIndexed (Sum.elim P (wireClause Y j k)) (Sum.elim w (fun _ => 1))
      (fun s => s ∈ (Y.tagged j).ports) =
    present (fun x => portClause (tagPerm (Equiv.swap j k)) (P x)) w := by
  apply executeIndexed_leafCut P (wireClause Y j k) _ 0 w
  · intro x
    exact exists_wire_input_star X Y hij hjk P x (hP x)
  · intro δ h
    exact wire_input_star X Y hij hjk P hP h
  · intro δ δ' h h'
    exact wire_input_isomorphic X Y hij hjk P hP h h'
  · intro δ h
    exact wire_input_residual X Y hij hjk hik P hP h
  · intro b p a hp hs
    exact wire_selected_input_position Y hjk b hp hs

/-- Left wire execution has the symmetric transported presentation. -/
theorem executeIndexed_wire_output [DecidableEq Base] (X Y : SignedInterface Base)
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (P : I → Clause (ℕ × Base)) (w : I → ℝ≥0∞)
    (hP : ∀ x a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged j) (Y.tagged k) a.symbol a.sign) :
    executeIndexed (Sum.elim P (wireClause X i j)) (Sum.elim w (fun _ => 1))
      (fun s => s ∈ (X.tagged j).ports) =
    present (fun x => portClause (tagPerm (Equiv.swap i j)) (P x)) w := by
  apply executeIndexed_leafCut P (wireClause X i j) _ 1 w
  · intro x
    exact exists_wire_output_star X Y hij hjk P x (hP x)
  · intro δ h
    exact wire_output_star X Y hij hjk P hP h
  · intro δ δ' h h'
    exact wire_output_isomorphic X Y hij hjk P hP h h'
  · intro δ h
    exact wire_output_residual X Y hij hjk hik P hP h
  · intro b p a hp hs
    exact wire_selected_output_position X hij b hp hs


/-- Replace zero-weight representatives by empty clauses, so every
source in the presentation satisfies the actual interface bound. -/
noncomputable def typedPresentation (S : SeriesAtOne (ℕ × Base)) :
    Configuration (ℕ × Base) → Clause (ℕ × Base) := by
  classical
  exact fun C => if S C = 0 then [] else representative C

theorem typedPresentation_present (S : SeriesAtOne (ℕ × Base)) :
    present (typedPresentation S) S = S := by
  classical
  calc
    _ = present representative S := by
      apply present_congr_of_ne_zero
      intro C h
      simp [typedPresentation, h]
    _ = _ := present_representative S

theorem typedPresentation_bound (S : SeriesAtOne (ℕ × Base))
    (B : (ℕ × Base) → Sign → Prop) (hS : SignedSupport S B) :
    ∀ C a, Item.literal a ∈ typedPresentation S C → B a.symbol a.sign := by
  classical
  intro C a ha
  by_cases h : S C = 0
  · simp [typedPresentation, h] at ha
  · exact hS C h a (by simpa [typedPresentation, h] using ha)

theorem execute_wire_input [DecidableEq Base] (X Y : SignedInterface Base)
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (F : SignedInterface.Program (X.tagged i) (Y.tagged j)) :
    execute (F.1 + wireSeries Y j k) (fun s => s ∈ (Y.tagged j).ports) =
      portSeries (tagPerm (Equiv.swap j k)) F.1 := by
  let P := typedPresentation F.1
  have h := executeIndexed_wire_input X Y hij hjk hik P F.1
    (typedPresentation_bound F.1 _ F.2)
  change executeIndexed (Sum.elim P (wireClause Y j k)) (Sum.elim F.1 (fun _ => 1)) _ =
    present (portClause (tagPerm (Equiv.swap j k)) ∘ P) F.1 at h
  rw [executeIndexed_present, present_sum, present_port] at h
  rw [show present P F.1 = F.1 from typedPresentation_present F.1] at h
  exact h

theorem execute_wire_output [DecidableEq Base] (X Y : SignedInterface Base)
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (F : SignedInterface.Program (X.tagged j) (Y.tagged k)) :
    execute (F.1 + wireSeries X i j) (fun s => s ∈ (X.tagged j).ports) =
      portSeries (tagPerm (Equiv.swap i j)) F.1 := by
  let P := typedPresentation F.1
  have h := executeIndexed_wire_output X Y hij hjk hik P F.1
    (typedPresentation_bound F.1 _ F.2)
  change executeIndexed (Sum.elim P (wireClause X i j)) (Sum.elim F.1 (fun _ => 1)) _ =
    present (portClause (tagPerm (Equiv.swap i j)) ∘ P) F.1 at h
  rw [executeIndexed_present, present_sum, present_port] at h
  rw [show present P F.1 = F.1 from typedPresentation_present F.1] at h
  exact h



/-- Right categorical unit in the fixed-copy hom types. -/
theorem compose_identity [DecidableEq Base] {X Y : SignedInterface Base}
    (F : Arrow X Y) : compose F (identity Y) = F := by
  apply Subtype.ext
  change portSeries (tagPerm returnPerm)
    (execute (F.1 + (shiftRight (identity Y)).1)
      (fun s => s ∈ (Y.tagged 1).ports)) = F.1
  have hW : (shiftRight (identity Y)).1 = wireSeries Y 1 2 := by
    change portSeries (tagPerm stepPerm) (wireSeries Y 0 1) = _
    rw [wireSeries_transport, stepPerm_zero, stepPerm_one]
  rw [hW, execute_wire_input X Y (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) F, tagSeries_comp]
  exact (transport_congr F ((Equiv.swap 1 2).trans returnPerm) (Equiv.refl ℕ)
    (by decide) (by decide)).trans (tagSeries_refl F.1)

/-- Left categorical unit in the fixed-copy hom types. -/
theorem identity_compose [DecidableEq Base] {X Y : SignedInterface Base}
    (F : Arrow X Y) : compose (identity X) F = F := by
  apply Subtype.ext
  change portSeries (tagPerm returnPerm)
    (execute (wireSeries X 0 1 + (shiftRight F).1)
      (fun s => s ∈ (X.tagged 1).ports)) = F.1
  rw [add_comm, execute_wire_output X Y (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) (shiftRight F)]
  change portSeries (tagPerm returnPerm)
    (portSeries (tagPerm (Equiv.swap 0 1)) (portSeries (tagPerm stepPerm) F.1)) = F.1
  rw [tagSeries_comp (Equiv.swap 0 1) returnPerm, tagSeries_comp]
  exact (transport_congr F (stepPerm.trans ((Equiv.swap 0 1).trans returnPerm))
    (Equiv.refl ℕ) (by decide) (by decide)).trans (tagSeries_refl F.1)


end Tagged

end SeriesAtOne
end Contraction
