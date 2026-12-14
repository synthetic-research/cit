import Contraction.SeriesAtOneSnakeFamilies

/-!
# Opposite snake: mirrored port layout

Use the first path theorem with the two embedding ranges exchanged.
The actual intermediate interface is (X* ⊗ X) ⊗ X*. The base
signs of the open path are those of X*, not X.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne
namespace TensorPorts

universe v
variable {B : Type v} (T : TensorPorts B)

/-- Exchange the two disjoint embedding ranges. This does not
identify tensor objects definitionally. -/
def mirrorEncoding : TensorPorts B where
  left := T.right
  right := T.left
  separate a b h := T.separate b a h.symm

def snakeReverseLayout : (Fin 5 × B) ↪ (ℕ × B) :=
  T.mirrorEncoding.snakeLayout

variable [DecidableEq B]

theorem snakeReverseLayout_cut (X : SignedInterface B) :
    (fun s => s ∈ ((T.tensorObj (T.tensorObj X.dual X) X.dual).tagged 1).ports) =
      (fun s => ((∃ b : X.dual.Port, T.snakeReverseLayout (1,b.1) = s) ∨
        (∃ b : X.dual.Port, T.snakeReverseLayout (2,b.1) = s)) ∨
        (∃ b : X.dual.Port, T.snakeReverseLayout (3,b.1) = s)) := by
  funext s
  apply propext
  constructor
  · intro h
    obtain ⟨ht,hs⟩ := (SignedInterface.mem_tagged_ports
      (T.tensorObj (T.tensorObj X.dual X) X.dual) 1 s).1 h
    rcases (T.tensor_ports_mem (T.tensorObj X.dual X) X.dual s.2).1 hs with
      ⟨c,hc⟩ | ⟨b,hb⟩
    · rcases (T.tensor_ports_mem X.dual X c.1).1 c.2 with ⟨b,hb⟩ | ⟨b,hb⟩
      · exact Or.inl (Or.inl ⟨b,Prod.ext ht.symm ((congrArg T.left hb).trans hc)⟩)
      · exact Or.inl (Or.inr ⟨⟨b.1,b.2⟩,Prod.ext ht.symm
          ((congrArg T.left hb).trans hc)⟩)
    · exact Or.inr ⟨b,Prod.ext ht.symm hb⟩
  · intro h
    rcases h with (⟨b,h⟩ | ⟨b,h⟩) | ⟨b,h⟩
    · rw [← h]
      apply (SignedInterface.mem_tagged_ports _ 1 _).2
      refine ⟨rfl,(T.tensor_ports_mem (T.tensorObj X.dual X) X.dual _).2 (Or.inl ⟨
        ⟨T.left b.1,(T.tensor_ports_mem X.dual X _).2 (Or.inl ⟨b,rfl⟩)⟩,rfl⟩)⟩
    · rw [← h]
      apply (SignedInterface.mem_tagged_ports _ 1 _).2
      refine ⟨rfl,(T.tensor_ports_mem (T.tensorObj X.dual X) X.dual _).2 (Or.inl ⟨
        ⟨T.right b.1,(T.tensor_ports_mem X.dual X _).2 (Or.inr ⟨⟨b.1,b.2⟩,rfl⟩)⟩,rfl⟩)⟩
    · rw [← h]
      exact (SignedInterface.mem_tagged_ports _ 1 _).2
        ⟨rfl,(T.tensor_ports_mem (T.tensorObj X.dual X) X.dual _).2 (Or.inr ⟨b,rfl⟩)⟩

theorem execute_snakeReverseLayout (X : SignedInterface B) :
    execute (((Tagged.layoutSeries X.dual T.snakeReverseLayout 0 1 +
      Tagged.layoutSeries X.dual T.snakeReverseLayout 1 2) +
      Tagged.layoutSeries X.dual T.snakeReverseLayout 2 3) +
      Tagged.layoutSeries X.dual T.snakeReverseLayout 3 4)
      (fun s => s ∈ ((T.tensorObj (T.tensorObj X.dual X) X.dual).tagged 1).ports) =
      Tagged.layoutSeries X.dual T.snakeReverseLayout 0 4 := by
  rw [T.snakeReverseLayout_cut]
  exact Tagged.execute_layout_path_four X.dual T.snakeReverseLayout

/-- The first stage is id⊗cup followed by inverse reassociation.
The cup occurs in path orientation for the dual interface. -/
theorem snakeReverse_first_series (X : SignedInterface B) :
    (Tagged.compose (T.tensorArrow (Tagged.identity X.dual) (T.coevaluation X))
      (T.associatorPorts X.dual X X.dual).symm.arrow).1 =
      Tagged.layoutSeries X.dual T.snakeReverseLayout 0 1 +
      Tagged.layoutSeries X.dual T.snakeReverseLayout 2 3 := by
  obtain ⟨p,hout,hfix,h⟩ := PortIso.compose_right_transport
    (T.tensorArrow (Tagged.identity X.dual) (T.coevaluation X))
    (T.associatorPorts X.dual X X.dual).symm
  change _ = portSeries p
    (embeddedSeries (liftPortEmbedding T.left) (Tagged.wireSeries X.dual 0 1) +
      embeddedSeries (liftPortEmbedding T.right) (T.bentSeries X 1)) at h
  rw [h,portSeries_add]
  have hw : embeddedSeries (liftPortEmbedding T.left) (Tagged.wireSeries X.dual 0 1) =
      present (portClause (liftPortEmbedding T.left) ∘ Tagged.wireClause X.dual 0 1)
        (fun _ => 1) :=
    embedded_typed_family _ _ X.dual X.dual 0 1 (Tagged.wireClause_bound X.dual 0 1)
  have hc : embeddedSeries (liftPortEmbedding T.right) (T.bentSeries X 1) =
      present (portClause (liftPortEmbedding T.right) ∘ T.bentClause X 1)
        (fun _ => 1) :=
    embedded_typed_family _ _ SignedInterface.empty (T.tensorObj X X.dual) 0 1
      (T.coevaluation_clause_bound X 0 1)
  rw [hw,hc,← present_port,← present_port]
  have hA (b : X.dual.Port) : p (1,T.left b.1) = (1,T.left (T.left b.1)) := by
    have hh := hout (T.tensorPortEquiv X.dual (T.tensorObj X X.dual) (.inl b))
    rw [T.associatorPorts_symm_inl] at hh
    exact hh
  have hB (b : X.Port) : p (1,T.right (T.left b.1)) = (1,T.left (T.right b.1)) := by
    have hh := hout (T.tensorPortEquiv X.dual (T.tensorObj X X.dual)
      (.inr (T.tensorPortEquiv X X.dual (.inl b))))
    rw [T.associatorPorts_symm_inrl] at hh
    exact hh
  have hC (b : X.Port) : p (1,T.right (T.right b.1)) = (1,T.right b.1) := by
    let d : X.dual.Port := ⟨b.1,b.2⟩
    have hh := hout (T.tensorPortEquiv X.dual (T.tensorObj X X.dual)
      (.inr (T.tensorPortEquiv X X.dual (.inr d))))
    rw [T.associatorPorts_symm_inrr] at hh
    exact hh
  congr 1
  · unfold Tagged.layoutSeries
    apply present_congr_of_ne_zero
    intro b _
    change Configuration.mk
      [Item.literal ⟨(X.dual.sign b).flip,p (0,T.left b.1),.var 0⟩,
       Item.literal ⟨X.dual.sign b,p (1,T.left b.1),.var 0⟩] = _
    rw [hfix,hA b]
    rfl
  · unfold Tagged.layoutSeries
    apply present_congr_of_ne_zero
    intro b _
    change Configuration.mk
      [Item.literal ⟨X.sign b,p (1,T.right (T.left b.1)),.var 0⟩,
       Item.literal ⟨(X.sign b).flip,p (1,T.right (T.right b.1)),.var 0⟩] =
      Configuration.mk
      [Item.literal ⟨(X.sign b).flip.flip,(1,T.left (T.right b.1)),.var 0⟩,
       Item.literal ⟨(X.sign b).flip,(1,T.right b.1),.var 0⟩]
    rw [hB b,hC b]
    cases X.sign b <;> rfl

theorem snakeReverse_second_series (X : SignedInterface B) :
    (Tagged.shiftRight (T.tensorArrow (T.evaluation X) (Tagged.identity X.dual))).1 =
      Tagged.layoutSeries X.dual T.snakeReverseLayout 1 2 +
      Tagged.layoutSeries X.dual T.snakeReverseLayout 3 4 := by
  change portSeries (Tagged.tagPerm Tagged.stepPerm)
    (embeddedSeries (liftPortEmbedding T.left) (T.bentSeries X 0) +
      embeddedSeries (liftPortEmbedding T.right) (Tagged.wireSeries X.dual 0 1)) = _
  have hc : embeddedSeries (liftPortEmbedding T.left) (T.bentSeries X 0) =
      present (portClause (liftPortEmbedding T.left) ∘ T.bentClause X 0)
        (fun _ => 1) :=
    embedded_typed_family _ _ (T.tensorObj X.dual X) SignedInterface.empty 0 1
      (T.evaluation_clause_bound X 0 1)
  have hw : embeddedSeries (liftPortEmbedding T.right) (Tagged.wireSeries X.dual 0 1) =
      present (portClause (liftPortEmbedding T.right) ∘ Tagged.wireClause X.dual 0 1)
        (fun _ => 1) :=
    embedded_typed_family _ _ X.dual X.dual 0 1 (Tagged.wireClause_bound X.dual 0 1)
  rw [hc,hw,portSeries_add,← present_port,← present_port]
  congr 1
  · unfold Tagged.layoutSeries
    apply present_congr_of_ne_zero
    intro b _
    change Configuration.mk
      [Item.literal ⟨X.sign b,(Tagged.stepPerm 0,T.left (T.left b.1)),.var 0⟩,
       Item.literal ⟨(X.sign b).flip,(Tagged.stepPerm 0,T.left (T.right b.1)),.var 0⟩] =
      Configuration.mk
      [Item.literal ⟨(X.sign b).flip.flip,(1,T.left (T.left b.1)),.var 0⟩,
       Item.literal ⟨(X.sign b).flip,(1,T.left (T.right b.1)),.var 0⟩]
    rw [Tagged.stepPerm_zero]
    cases X.sign b <;> rfl
  · unfold Tagged.layoutSeries
    apply present_congr_of_ne_zero
    intro b _
    change Configuration.mk
      [Item.literal ⟨(X.dual.sign b).flip,(Tagged.stepPerm 0,T.right b.1),.var 0⟩,
       Item.literal ⟨X.dual.sign b,(Tagged.stepPerm 1,T.right b.1),.var 0⟩] = _
    rw [Tagged.stepPerm_zero,Tagged.stepPerm_one]
    rfl

theorem snakeReverse_middle_series (X : SignedInterface B) :
    (Tagged.compose
      (Tagged.compose (T.tensorArrow (Tagged.identity X.dual) (T.coevaluation X))
        (T.associatorPorts X.dual X X.dual).symm.arrow)
      (T.tensorArrow (T.evaluation X) (Tagged.identity X.dual))).1 =
      portSeries (Tagged.tagPerm Tagged.returnPerm)
        (Tagged.layoutSeries X.dual T.snakeReverseLayout 0 4) := by
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute ((Tagged.compose (T.tensorArrow (Tagged.identity X.dual) (T.coevaluation X))
        (T.associatorPorts X.dual X X.dual).symm.arrow).1 +
        (Tagged.shiftRight (T.tensorArrow (T.evaluation X) (Tagged.identity X.dual))).1)
      (fun s => s ∈ ((T.tensorObj (T.tensorObj X.dual X) X.dual).tagged 1).ports)) = _
  rw [T.snakeReverse_first_series,T.snakeReverse_second_series]
  have hsum :
      (Tagged.layoutSeries X.dual T.snakeReverseLayout 0 1 +
        Tagged.layoutSeries X.dual T.snakeReverseLayout 2 3) +
      (Tagged.layoutSeries X.dual T.snakeReverseLayout 1 2 +
        Tagged.layoutSeries X.dual T.snakeReverseLayout 3 4) =
      ((Tagged.layoutSeries X.dual T.snakeReverseLayout 0 1 +
        Tagged.layoutSeries X.dual T.snakeReverseLayout 1 2) +
        Tagged.layoutSeries X.dual T.snakeReverseLayout 2 3) +
        Tagged.layoutSeries X.dual T.snakeReverseLayout 3 4 := by
    ac_rfl
  rw [hsum,T.execute_snakeReverseLayout]


/-- Unique original port in X*⊗I. -/
noncomputable def snakeReverseInputEquiv (X : SignedInterface B) :
    X.Port ≃ (T.tensorObj X SignedInterface.empty).Port :=
  Equiv.ofBijective (fun b => T.tensorPortEquiv X SignedInterface.empty (.inl b))
    ⟨fun a b h => Sum.inl.inj ((T.tensorPortEquiv X SignedInterface.empty).injective h),
      fun c => by
        obtain ⟨b,rfl⟩ := (T.tensorPortEquiv X SignedInterface.empty).surjective c
        cases b with
        | inl b => exact ⟨b,rfl⟩
        | inr b => exact False.elim (Finset.notMem_empty _ b.2)⟩

theorem snakeReverse_middle_arrow (X : SignedInterface B) :
    Tagged.compose
      (Tagged.compose (T.tensorArrow (Tagged.identity X.dual) (T.coevaluation X))
        (T.associatorPorts X.dual X X.dual).symm.arrow)
      (T.tensorArrow (T.evaluation X) (Tagged.identity X.dual)) =
      ((T.rightUnitorPorts X.dual).trans (T.leftUnitorPorts X.dual).symm).arrow := by
  apply Subtype.ext
  rw [T.snakeReverse_middle_series]
  let e := (T.rightUnitorPorts X.dual).trans (T.leftUnitorPorts X.dual).symm
  let d := T.snakeReverseInputEquiv X.dual
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (Tagged.layoutSeries X.dual T.snakeReverseLayout 0 4) = e.series 0 1
  unfold Tagged.layoutSeries
  rw [← present_port]
  have he (b : X.dual.Port) : e.equiv (d b) =
      T.tensorPortEquiv SignedInterface.empty X.dual (.inr b) := by
    change (T.leftUnitorPorts X.dual).equiv.symm
      ((T.rightUnitorPorts X.dual).equiv
        (T.tensorPortEquiv X.dual SignedInterface.empty (.inl b))) = _
    rw [T.rightUnitorPorts_inl]
    apply (T.leftUnitorPorts X.dual).equiv.injective
    rw [Equiv.apply_symm_apply,T.leftUnitorPorts_inr]
  let P := portClause (Tagged.tagPerm Tagged.returnPerm) ∘
    Tagged.layoutClause X.dual T.snakeReverseLayout 0 4
  have hcl (b : X.dual.Port) : P b = e.clause 0 1 (d b) := by
    have hs : (T.tensorObj X.dual SignedInterface.empty).sign (d b) = X.dual.sign b :=
      T.tensorPort_sign X.dual SignedInterface.empty (.inl b)
    change
      [Item.literal ⟨(X.dual.sign b).flip,(Tagged.returnPerm 0,T.left b.1),.var 0⟩,
       Item.literal ⟨X.dual.sign b,(Tagged.returnPerm 2,T.right b.1),.var 0⟩] =
        e.clause 0 1 (d b)
    rw [Tagged.returnPerm_zero,Tagged.returnPerm_two]
    unfold PortIso.clause
    rw [he,hs]
    rfl
  funext C
  let E : {b : X.dual.Port // Configuration.mk (P b) = C} ≃
      {b : (T.tensorObj X.dual SignedInterface.empty).Port //
        Configuration.mk (e.clause 0 1 b) = C} :=
    d.subtypeEquiv (fun b => by rw [hcl b])
  exact E.tsum_eq (fun _ => (1 : ENNReal))

/-- Opposite snake by native execution and structural inverses. -/
theorem snake_second (X : SignedInterface B) :
    Tagged.compose
      (Tagged.compose (T.rightUnitorPorts X.dual).symm.arrow
        (Tagged.compose
          (Tagged.compose (T.tensorArrow (Tagged.identity X.dual) (T.coevaluation X))
            (T.associatorPorts X.dual X X.dual).symm.arrow)
          (T.tensorArrow (T.evaluation X) (Tagged.identity X.dual))))
      (T.leftUnitorPorts X.dual).arrow = Tagged.identity X.dual := by
  rw [T.snakeReverse_middle_arrow, ← PortIso.arrow_trans]
  rw [← Tagged.compose_assoc (T.rightUnitorPorts X.dual).symm.arrow
      (T.rightUnitorPorts X.dual).arrow (T.leftUnitorPorts X.dual).symm.arrow,
    PortIso.arrow_symm_trans, Tagged.identity_compose, PortIso.arrow_symm_trans]


end TensorPorts
end SeriesAtOne
end Contraction
