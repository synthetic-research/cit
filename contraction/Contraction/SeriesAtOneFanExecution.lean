import Contraction.SeriesAtOneProbeExecution

/-!
# Finite ordinary fan execution

Use one theorem for the counits and both coassociativity paths.
Each selected leaf has one negative variable input and zero,
one or two positive outputs of that same variable. The output
addresses are arbitrary: only the selected input heads need
to be disjoint.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne
namespace ConstantProbes

universe v
variable {B : Type v}

inductive FanTail (B : Type v) where
  | drop
  | wire (out : B)
  | copy (left right : B)

def FanTail.items (i : ℕ) (t : Term (ℕ × B)) : FanTail B → Clause (ℕ × B)
  | .drop => []
  | .wire a => [.literal ⟨.pos,(i,a),t⟩]
  | .copy a b => [.literal ⟨.pos,(i,a),t⟩,.literal ⟨.pos,(i,b),t⟩]

theorem FanTail.items_tag (F : FanTail B) (i : ℕ) (t : Term (ℕ × B))
    (a : Literal (ℕ × B)) (h : Item.literal a ∈ F.items i t) :
    a.symbol.1 = i := by
  cases F with
  | drop => exact False.elim (List.not_mem_nil _ h)
  | wire b =>
    change Item.literal a ∈ [Item.literal ⟨.pos,(i,b),t⟩] at h
    rw [List.mem_singleton] at h
    cases h
    rfl
  | copy b c =>
    change Item.literal a ∈ [Item.literal ⟨.pos,(i,b),t⟩,Item.literal ⟨.pos,(i,c),t⟩] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Item.literal.injEq] at h
    rcases h with rfl | rfl <;> rfl

def fanLeaves (T : TensorPorts B) (y : B) (l r : FanTail B) (b : Bool) :
    Clause (ℕ × B) :=
  Item.literal ⟨.neg,(1,if b then T.right y else T.left y),.var 0⟩ ::
    (if b then r else l).items 2 (.var 0)

def fanResidual (y : B) (l r : FanTail B) : Clause (ℕ × B) :=
  [Item.literal ⟨.neg,(0,y),.var 0⟩] ++ l.items 2 (.var 0) ++ r.items 2 (.var 0)

/-- Both selected leaves acquire the centre variable and only
their unselected tails survive. The entire coefficient is one. -/
theorem execute_copy_fans [DecidableEq B] (T : TensorPorts B) (y : B) (l r : FanTail B) :
    execute (oneClause (copyClause T y 0 1) +
      present (fanLeaves T y l r) (fun _ => 1))
      (fun s => s = (1,T.left y) ∨ s = (1,T.right y)) =
      oneClause (fanResidual y l r) := by
  let P : PUnit.{v+1} → Clause (ℕ × B) := fun _ => copyClause T y 0 1
  let Q := fanLeaves T y l r
  let A : (ℕ × B) → Prop := fun s => s = (1,T.left y) ∨ s = (1,T.right y)
  let L : List (ℕ × Bool) := [(1,false),(2,true)]
  let δ := expandStar PUnit.unit L 0
  have hpos (j : Bool) (p : ℕ) (a : Literal (ℕ × B))
      (ha : (Q j)[p]? = some (Item.literal a)) (hs : A a.symbol) : p = 0 := by
    cases p with
    | zero => rfl
    | succ p =>
      change ((if j then r else l).items 2 (.var 0))[p]? = some (Item.literal a) at ha
      have ht := FanTail.items_tag _ _ _ _ (List.mem_of_getElem? ha)
      rcases hs with hh | hh <;> exact False.elim
        ((by decide : (2 : ℕ) ≠ 1) (ht.symm.trans (congrArg Prod.fst hh)))
  have hcover (p : ℕ) (a : Literal (ℕ × B))
      (ha : (P PUnit.unit)[p]? = some (Item.literal a)) (hs : A a.symbol) :
      ∃ n : Fin L.length, (L[n.val]).1 = p := by
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    change p < 3 at hlt
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases hp with rfl | rfl | rfl
    · change some (Item.literal ⟨.neg,(0,y),.var 0⟩) = some (Item.literal a) at ha
      cases ha
      rcases hs with hh | hh <;> exact False.elim
        ((by decide : (0 : ℕ) ≠ 1) (congrArg Prod.fst hh))
    · exact ⟨⟨0,by decide⟩,rfl⟩
    · exact ⟨⟨1,by decide⟩,rfl⟩
  let a : Fin L.length → Literal (ℕ × B) :=
    fun n => ⟨.pos,(1,if n.val = 0 then T.left y else T.right y),.var 0⟩
  let b : Fin L.length → Literal (ℕ × B) :=
    fun n => ⟨.neg,(1,if n.val = 0 then T.left y else T.right y),.var 0⟩
  have hidx (n : Fin L.length) : n = ⟨0,by decide⟩ ∨ n = ⟨1,by decide⟩ := by
    have hn := n.isLt
    change n.val < 2 at hn
    have h : n.val = 0 ∨ n.val = 1 := by omega
    exact h.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
  have hδ : δ.Accepted (Sum.elim P Q) A .closed := by
    apply expandStar_accepted P Q A PUnit.unit L 0 a b
    · intro n m h
      rcases hidx n with rfl | rfl <;> rcases hidx m with rfl | rfl <;> first | rfl | cases h
    · intro n
      rcases hidx n with rfl | rfl <;> rfl
    · intro n
      rcases hidx n with rfl | rfl <;> rfl
    · intro n
      rcases hidx n with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro n
      exact ⟨(by change Sign.pos ≠ Sign.neg; decide),rfl,Term.var,Term.var,rfl⟩
    · intro n
      rfl
    · exact hcover
    · exact hpos
  let number : Bool → ℕ := fun b => if b then 2 else 1
  let t : Bool → Term (ℕ × B) := fun _ => .var 0
  have hinj : Function.Injective number := by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h
  have haway : ∀ b, number b ≠ 0 := by
    intro b
    cases b <;> decide
  let μ := leafSubst (slotLeafRhs number 0 t)
  have heq : δ.equations (Sum.elim P Q) =
    [(Term.var (slot 0 0),Term.var (slot 1 0)),
     (Term.var (slot 0 0),Term.var (slot 2 0))] := rfl
  have hμ : FiniteUnification.Principal (δ.equations (Sum.elim P Q)) μ := by
    apply slotLeafSubst_principal number 0 t hinj haway
    · intro e he
      rw [heq] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact ⟨false,Or.inr rfl⟩
      · exact ⟨true,Or.inr rfl⟩
    · intro b
      rw [heq]
      cases b
      · exact Or.inr (List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have h0 : μ (slot 0 0) = .var (slot 0 0) := by
    simp [μ,leafSubst,slotLeafRhs_none_centre number 0 t haway]
  have h1 : μ (slot 1 0) = .var (slot 0 0) := by
    change leafSubst (slotLeafRhs number 0 t) (slot (number false) 0) = _
    rw [leafSubst,slotLeafRhs_at number 0 t hinj false]
    rfl
  have h2 : μ (slot 2 0) = .var (slot 0 0) := by
    change leafSubst (slotLeafRhs number 0 t) (slot (number true) 0) = _
    rw [leafSubst,slotLeafRhs_at number 0 t hinj true]
    rfl
  have hr : Configuration.mk (δ.resolvent (Sum.elim P Q)) =
      Configuration.mk (fanResidual y l r) := by
    rw [residual_configuration_principal _ δ μ hμ]
    have hres : δ.resolventWith (Sum.elim P Q) μ =
        [Item.literal ⟨.neg,(0,y),μ (slot 0 0)⟩] ++
          l.items 2 (μ (slot 1 0)) ++ r.items 2 (μ (slot 2 0)) := by
      cases l <;> cases r <;> rfl
    rw [hres,h0,h1,h2]
    have he : [Item.literal ⟨.neg,(0,y),Term.var (slot 0 0)⟩] ++
          l.items 2 (.var (slot 0 0)) ++ r.items 2 (.var (slot 0 0)) =
        (fanResidual y l r).map (Item.rename (slot 0)) := by
      cases l <;> cases r <;> rfl
    rw [he,slot_configuration]
  apply execute_oneClause_star (copyClause T y 0 1) Q A 0 (δ := δ)
  · intro a b ha hb _
    exact Tagged.tagged_bound_not_complementary (Y y) (T.tensorObj (Y y) (Y y))
      (by decide : (0 : ℕ) ≠ 1) a b
      (copy_bound T y 0 1 a ha) (copy_bound T y 0 1 b hb)
  · intro i j a b ha hb hs hc
    have hsign (i : Bool) (a : Literal (ℕ × B)) (ha : Item.literal a ∈ Q i)
        (hs : A a.symbol) : a.sign = .neg := by
      change Item.literal a ∈ Item.literal ⟨.neg,(1,if i then T.right y else T.left y),.var 0⟩ ::
        (if i then r else l).items 2 (.var 0) at ha
      rcases List.mem_cons.1 ha with he | he
      · cases he
        rfl
      · have ht := FanTail.items_tag _ _ _ _ he
        rcases hs with hh | hh <;> exact False.elim
          ((by decide : (2 : ℕ) ≠ 1) (ht.symm.trans (congrArg Prod.fst hh)))
    have hb' : A b.symbol := hc.2.1 ▸ hs
    exact hc.1 ((hsign i a ha hs).trans (hsign j b hb hb').symm)
  · exact hpos
  · intro j
    cases j
    · exact ⟨0,⟨.neg,(1,T.left y),.var 0⟩,rfl,Or.inl rfl⟩
    · exact ⟨0,⟨.neg,(1,T.right y),.var 0⟩,rfl,Or.inr rfl⟩
  · intro j j' a b ha hb he
    cases j <;> cases j'
    · rfl
    · change some (Item.literal ⟨.neg,(1,T.left y),.var 0⟩) = some (Item.literal a) at ha
      change some (Item.literal ⟨.neg,(1,T.right y),.var 0⟩) = some (Item.literal b) at hb
      cases ha
      cases hb
      exact False.elim (T.separate y y (congrArg Prod.snd he))
    · change some (Item.literal ⟨.neg,(1,T.right y),.var 0⟩) = some (Item.literal a) at ha
      change some (Item.literal ⟨.neg,(1,T.left y),.var 0⟩) = some (Item.literal b) at hb
      cases ha
      cases hb
      exact False.elim (T.separate y y (congrArg Prod.snd he).symm)
    · rfl
  · exact hδ
  · exact hr





/-- The one-port wire family is a one-clause series. -/
theorem singleton_identity [DecidableEq B] (y : B) :
    (Tagged.identity (Y y)).1 = oneClause
      [Item.literal ⟨.neg,(0,y),.var 0⟩,Item.literal ⟨.pos,(1,y),.var 0⟩] := by
  let e : PUnit.{v+1} ≃ (Y y).Port :=
    { toFun := fun _ => ⟨y,Finset.mem_singleton_self y⟩
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun b => Subtype.ext (Finset.mem_singleton.1 b.2).symm }
  change present (Tagged.wireClause (Y y) 0 1) (fun _ => 1) = _
  symm
  exact present_equiv e (Tagged.wireClause (Y y) 0 1) (fun _ => 1)

/-- The tensor and shift of any two typed one-clause arrows
is the sum of the corresponding two shifted, embedded clauses. -/
theorem shifted_tensor_oneClauses [DecidableEq B] (T : TensorPorts B)
    {X Y U V : SignedInterface B} (F : Tagged.Arrow X Y) (G : Tagged.Arrow U V)
    (P Q : Clause (ℕ × B)) (hF : F.1 = oneClause P) (hG : G.1 = oneClause Q)
    (hp : ∀ a, Item.literal a ∈ P →
      SignedInterface.HomBound (X.tagged 0) (Y.tagged 1) a.symbol a.sign)
    (hq : ∀ a, Item.literal a ∈ Q →
      SignedInterface.HomBound (U.tagged 0) (V.tagged 1) a.symbol a.sign) :
    (Tagged.shiftRight (T.tensorArrow F G)).1 =
      oneClause (portClause (Tagged.tagPerm Tagged.stepPerm)
        (portClause (liftPortEmbedding T.left) P)) +
      oneClause (portClause (Tagged.tagPerm Tagged.stepPerm)
        (portClause (liftPortEmbedding T.right) Q)) := by
  change portSeries (Tagged.tagPerm Tagged.stepPerm)
    (embeddedSeries (liftPortEmbedding T.left) F.1 +
      embeddedSeries (liftPortEmbedding T.right) G.1) = _
  rw [hF,hG]
  have heP : embeddedSeries (liftPortEmbedding T.left) (oneClause P) =
      oneClause (portClause (liftPortEmbedding T.left) P) :=
    embedded_typed_family _ _ X Y 0 1 (fun (_ : PUnit.{v+1}) => hp)
  have heQ : embeddedSeries (liftPortEmbedding T.right) (oneClause Q) =
      oneClause (portClause (liftPortEmbedding T.right) Q) :=
    embedded_typed_family _ _ U V 0 1 (fun (_ : PUnit.{v+1}) => hq)
  rw [heP,heQ,portSeries_add,oneClause_transport,oneClause_transport]

/-- Apply the common fan calculation to an actual categorical
composition. Its only premise beyond typing is the exact
two-clause presentation of the shifted tensor. -/
theorem delta_fan_series [DecidableEq B] (T : TensorPorts B) (y : B)
    {Z : SignedInterface B}
    (F : Tagged.Arrow (T.tensorObj (Y y) (Y y)) Z)
    (l r : FanTail B)
    (h : (Tagged.shiftRight F).1 = present (fanLeaves T y l r) (fun _ => 1)) :
    (Tagged.compose (delta T y) F).1 =
      oneClause (portClause (Tagged.tagPerm Tagged.returnPerm) (fanResidual y l r)) := by
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute (oneClause (copyClause T y 0 1) + (Tagged.shiftRight F).1)
      (fun s => s ∈ ((T.tensorObj (Y y) (Y y)).tagged 1).ports)) = _
  rw [h]
  have hcut : (fun s => s ∈ ((T.tensorObj (Y y) (Y y)).tagged 1).ports) =
      (fun s : ℕ × B => s = (1,T.left y) ∨ s = (1,T.right y)) :=
    funext fun s => propext (copy_cut_iff T y s)
  rw [hcut,execute_copy_fans,oneClause_transport]


end ConstantProbes
end SeriesAtOne
end Contraction
