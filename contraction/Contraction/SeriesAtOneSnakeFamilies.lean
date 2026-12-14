import Contraction.SeriesAtOneSnakeLayout
import Contraction.SeriesAtOneStructuralNaturality

/-!
# Native families of the first snake

Identify the actual tensor and reassociation operations with the
five-position layout. The reversed cup/cap presentations differ
only by a permutation of their two literal occurrences.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v
variable {B : Type v}

/-- Embedding a bounded unit-weight family preserves its original
indexing and transports just the literal heads. -/
theorem embedded_present_unit {I : Type u} (e : B ↪ B) (P : I → Clause B)
    (U : Finset B) (hP : ∀ i a, Item.literal a ∈ P i → a.symbol ∈ U) :
    embeddedSeries e (present P (fun _ => 1)) =
      present (portClause e ∘ P) (fun _ => 1) := by
  obtain ⟨p,hp,he⟩ := embeddedSeries_eq_portSeries e (present P (fun _ => 1)) U
    (present_unit_signedSupport P (fun s _ => s ∈ U) hP)
  rw [he, ← present_port]
  apply present_congr_of_ne_zero
  intro i _
  exact congrArg Configuration.mk (portClause_congr p e _ (fun a ha => hp _ (hP i a ha)))

theorem embedded_typed_family {I : Type u} (e : (ℕ × B) ↪ (ℕ × B))
    (P : I → Clause (ℕ × B)) (X Y : SignedInterface B) (i j : ℕ)
    (hP : ∀ x a, Item.literal a ∈ P x →
      SignedInterface.HomBound (X.tagged i) (Y.tagged j) a.symbol a.sign) :
    embeddedSeries e (present P (fun _ => 1)) =
      present (portClause e ∘ P) (fun _ => 1) := by
  classical
  apply embedded_present_unit e P ((X.tagged i).ports ∪ (Y.tagged j).ports)
  intro x a ha
  rcases hP x a ha with hx | hy
  · exact Finset.mem_union.2 (Or.inl (SignedInterface.dual_allows_mem hx))
  · exact Finset.mem_union.2 (Or.inr (SignedInterface.allows_mem hy))

namespace TensorPorts

variable [DecidableEq B] (T : TensorPorts B)

/-- The first two families in the diagram's execution order,
after reassociation: the cup (path edge 2→3) and the identity
(path edge 0→1). -/
theorem snake_first_series (X : SignedInterface B) :
    (Tagged.compose (T.tensorArrow (T.coevaluation X) (Tagged.identity X))
      (T.associatorPorts X X.dual X).arrow).1 =
      Tagged.layoutSeries X T.snakeLayout 2 3 +
      Tagged.layoutSeries X T.snakeLayout 0 1 := by
  obtain ⟨p,hout,hfix,h⟩ := PortIso.compose_right_transport
    (T.tensorArrow (T.coevaluation X) (Tagged.identity X))
    (T.associatorPorts X X.dual X)
  change _ = portSeries p
    (embeddedSeries (liftPortEmbedding T.left) (T.bentSeries X 1) +
      embeddedSeries (liftPortEmbedding T.right) (Tagged.wireSeries X 0 1)) at h
  rw [h,portSeries_add]
  have hc : embeddedSeries (liftPortEmbedding T.left) (T.bentSeries X 1) =
      present (portClause (liftPortEmbedding T.left) ∘ T.bentClause X 1)
        (fun _ => 1) :=
    embedded_typed_family _ _ SignedInterface.empty (T.tensorObj X X.dual) 0 1
      (T.coevaluation_clause_bound X 0 1)
  have hw : embeddedSeries (liftPortEmbedding T.right) (Tagged.wireSeries X 0 1) =
      present (portClause (liftPortEmbedding T.right) ∘ Tagged.wireClause X 0 1)
        (fun _ => 1) :=
    embedded_typed_family _ _ X X 0 1 (Tagged.wireClause_bound X 0 1)
  rw [hc,hw,← present_port,← present_port]
  have hA (b : X.Port) : p (1,T.left (T.left b.1)) = (1,T.left b.1) := by
    have hh := hout (T.tensorPortEquiv (T.tensorObj X X.dual) X
      (.inl (T.tensorPortEquiv X X.dual (.inl b))))
    rw [T.associatorPorts_inll] at hh
    exact hh
  have hB (b : X.Port) : p (1,T.left (T.right b.1)) = (1,T.right (T.left b.1)) := by
    let d : X.dual.Port := ⟨b.1,b.2⟩
    have hh := hout (T.tensorPortEquiv (T.tensorObj X X.dual) X
      (.inl (T.tensorPortEquiv X X.dual (.inr d))))
    rw [T.associatorPorts_inlr] at hh
    exact hh
  have hC (b : X.Port) : p (1,T.right b.1) = (1,T.right (T.right b.1)) := by
    have hh := hout (T.tensorPortEquiv (T.tensorObj X X.dual) X (.inr b))
    rw [T.associatorPorts_inr] at hh
    exact hh
  congr 1
  · unfold Tagged.layoutSeries
    apply present_congr_of_ne_zero
    intro b _
    change Configuration.mk
      [Item.literal ⟨X.sign b,p (1,T.left (T.left b.1)),.var 0⟩,
       Item.literal ⟨(X.sign b).flip,p (1,T.left (T.right b.1)),.var 0⟩] = _
    rw [hA b,hB b]
    apply Configuration.mk_perm
    exact List.Perm.swap _ _ []
  · unfold Tagged.layoutSeries
    apply present_congr_of_ne_zero
    intro b _
    change Configuration.mk
      [Item.literal ⟨(X.sign b).flip,p (0,T.right b.1),.var 0⟩,
       Item.literal ⟨X.sign b,p (1,T.right b.1),.var 0⟩] = _
    rw [hfix,hC b]
    rfl

/-- The shifted second tensor contributes the identity edge 3→4
and the evaluation edge 1→2. -/
theorem snake_second_series (X : SignedInterface B) :
    (Tagged.shiftRight (T.tensorArrow (Tagged.identity X) (T.evaluation X))).1 =
      Tagged.layoutSeries X T.snakeLayout 3 4 +
      Tagged.layoutSeries X T.snakeLayout 1 2 := by
  change portSeries (Tagged.tagPerm Tagged.stepPerm)
    (embeddedSeries (liftPortEmbedding T.left) (Tagged.wireSeries X 0 1) +
      embeddedSeries (liftPortEmbedding T.right) (T.bentSeries X 0)) = _
  have hw : embeddedSeries (liftPortEmbedding T.left) (Tagged.wireSeries X 0 1) =
      present (portClause (liftPortEmbedding T.left) ∘ Tagged.wireClause X 0 1)
        (fun _ => 1) :=
    embedded_typed_family _ _ X X 0 1 (Tagged.wireClause_bound X 0 1)
  have hc : embeddedSeries (liftPortEmbedding T.right) (T.bentSeries X 0) =
      present (portClause (liftPortEmbedding T.right) ∘ T.bentClause X 0)
        (fun _ => 1) :=
    embedded_typed_family _ _ (T.tensorObj X.dual X) SignedInterface.empty 0 1
      (T.evaluation_clause_bound X 0 1)
  rw [hw,hc,portSeries_add,← present_port,← present_port]
  congr 1
  · unfold Tagged.layoutSeries
    apply present_congr_of_ne_zero
    intro b _
    change Configuration.mk
      [Item.literal ⟨(X.sign b).flip,(Tagged.stepPerm 0,T.left b.1),.var 0⟩,
       Item.literal ⟨X.sign b,(Tagged.stepPerm 1,T.left b.1),.var 0⟩] = _
    rw [Tagged.stepPerm_zero,Tagged.stepPerm_one]
    rfl
  · unfold Tagged.layoutSeries
    apply present_congr_of_ne_zero
    intro b _
    change Configuration.mk
      [Item.literal ⟨X.sign b,(Tagged.stepPerm 0,T.right (T.left b.1)),.var 0⟩,
       Item.literal ⟨(X.sign b).flip,(Tagged.stepPerm 0,T.right (T.right b.1)),.var 0⟩] = _
    rw [Tagged.stepPerm_zero]
    apply Configuration.mk_perm
    exact List.Perm.swap _ _ []

/-- Exact execution of the central three arrows of the first snake.
The outer unitors have not yet been cancelled. -/
theorem snake_middle_series (X : SignedInterface B) :
    (Tagged.compose
      (Tagged.compose (T.tensorArrow (T.coevaluation X) (Tagged.identity X))
        (T.associatorPorts X X.dual X).arrow)
      (T.tensorArrow (Tagged.identity X) (T.evaluation X))).1 =
      portSeries (Tagged.tagPerm Tagged.returnPerm)
        (Tagged.layoutSeries X T.snakeLayout 0 4) := by
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute ((Tagged.compose (T.tensorArrow (T.coevaluation X) (Tagged.identity X))
        (T.associatorPorts X X.dual X).arrow).1 +
        (Tagged.shiftRight (T.tensorArrow (Tagged.identity X) (T.evaluation X))).1)
      (fun s => s ∈ ((T.tensorObj X (T.tensorObj X.dual X)).tagged 1).ports)) = _
  rw [T.snake_first_series,T.snake_second_series]
  have hsum :
      (Tagged.layoutSeries X T.snakeLayout 2 3 + Tagged.layoutSeries X T.snakeLayout 0 1) +
      (Tagged.layoutSeries X T.snakeLayout 3 4 + Tagged.layoutSeries X T.snakeLayout 1 2) =
      ((Tagged.layoutSeries X T.snakeLayout 0 1 + Tagged.layoutSeries X T.snakeLayout 1 2) +
        Tagged.layoutSeries X T.snakeLayout 2 3) + Tagged.layoutSeries X T.snakeLayout 3 4 := by
    ac_rfl
  rw [hsum,T.execute_snakeLayout]


/-- The surviving input port of I⊗X has a unique original port
of X. The empty component contributes no additional index. -/
noncomputable def snakeInputEquiv (X : SignedInterface B) :
    X.Port ≃ (T.tensorObj SignedInterface.empty X).Port :=
  Equiv.ofBijective (fun b => T.tensorPortEquiv SignedInterface.empty X (.inr b))
    ⟨fun a b h => Sum.inr.inj ((T.tensorPortEquiv SignedInterface.empty X).injective h),
      fun c => by
        obtain ⟨b,rfl⟩ := (T.tensorPortEquiv SignedInterface.empty X).surjective c
        cases b with
        | inl b => exact False.elim (Finset.notMem_empty _ b.2)
        | inr b => exact ⟨b,rfl⟩⟩

/-- The central residual is precisely the structural port map
I⊗X → X⊗I induced by the two unitors. -/
theorem snake_middle_arrow (X : SignedInterface B) :
    Tagged.compose
      (Tagged.compose (T.tensorArrow (T.coevaluation X) (Tagged.identity X))
        (T.associatorPorts X X.dual X).arrow)
      (T.tensorArrow (Tagged.identity X) (T.evaluation X)) =
      ((T.leftUnitorPorts X).trans (T.rightUnitorPorts X).symm).arrow := by
  apply Subtype.ext
  rw [T.snake_middle_series]
  let e := (T.leftUnitorPorts X).trans (T.rightUnitorPorts X).symm
  let d := T.snakeInputEquiv X
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (Tagged.layoutSeries X T.snakeLayout 0 4) = e.series 0 1
  unfold Tagged.layoutSeries
  rw [← present_port]
  have he (b : X.Port) : e.equiv (d b) =
      T.tensorPortEquiv X SignedInterface.empty (.inl b) := by
    change (T.rightUnitorPorts X).equiv.symm
      ((T.leftUnitorPorts X).equiv
        (T.tensorPortEquiv SignedInterface.empty X (.inr b))) = _
    rw [T.leftUnitorPorts_inr]
    apply (T.rightUnitorPorts X).equiv.injective
    rw [Equiv.apply_symm_apply,T.rightUnitorPorts_inl]
  let P := portClause (Tagged.tagPerm Tagged.returnPerm) ∘
    Tagged.layoutClause X T.snakeLayout 0 4
  have hcl (b : X.Port) : P b = e.clause 0 1 (d b) := by
    have hs : (T.tensorObj SignedInterface.empty X).sign (d b) = X.sign b :=
      T.tensorPort_sign SignedInterface.empty X (.inr b)
    change
      [Item.literal ⟨(X.sign b).flip,(Tagged.returnPerm 0,T.right b.1),.var 0⟩,
       Item.literal ⟨X.sign b,(Tagged.returnPerm 2,T.left b.1),.var 0⟩] =
        e.clause 0 1 (d b)
    rw [Tagged.returnPerm_zero,Tagged.returnPerm_two]
    unfold PortIso.clause
    rw [he,hs]
    rfl
  funext C
  let E : {b : X.Port // Configuration.mk (P b) = C} ≃
      {b : (T.tensorObj SignedInterface.empty X).Port //
        Configuration.mk (e.clause 0 1 b) = C} :=
    d.subtypeEquiv (fun b => by rw [hcl b])
  exact E.tsum_eq (fun _ => (1 : ENNReal))

/-- First snake, with explicit bracketing around the central
three arrows. Only the native path contraction and structural
wire inverses are used. -/
theorem snake_first (X : SignedInterface B) :
    Tagged.compose
      (Tagged.compose (T.leftUnitorPorts X).symm.arrow
        (Tagged.compose
          (Tagged.compose (T.tensorArrow (T.coevaluation X) (Tagged.identity X))
            (T.associatorPorts X X.dual X).arrow)
          (T.tensorArrow (Tagged.identity X) (T.evaluation X))))
      (T.rightUnitorPorts X).arrow = Tagged.identity X := by
  rw [T.snake_middle_arrow, ← PortIso.arrow_trans]
  rw [← Tagged.compose_assoc (T.leftUnitorPorts X).symm.arrow
      (T.leftUnitorPorts X).arrow (T.rightUnitorPorts X).symm.arrow,
    PortIso.arrow_symm_trans, Tagged.identity_compose, PortIso.arrow_symm_trans]


end TensorPorts
end SeriesAtOne
end Contraction
