import Contraction.SeriesAtOneDuality
import Contraction.SeriesAtOneCentre

/-!
# Constant-wire probes

The obstruction uses one positive port, one ground symbol, and
four individual clauses of weight one. These definitions are raw
typed programmes, with no comonoid structure assumed.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe v
variable {B : Type v}

/-- A single unit-weight clause as an indexed presentation. -/
noncomputable def oneClause (L : Clause B) : SeriesAtOne B :=
  present (fun _ : PUnit.{v+1} => L) (fun _ => 1)

theorem oneClause_bound (L : Clause B) (D : B → Sign → Prop)
    (h : ∀ a : Literal B, Item.literal a ∈ L → D a.symbol a.sign) :
    SignedSupport (oneClause L) D :=
  present_unit_signedSupport _ _ (fun _ => h)

/-- The unique configuration with nonzero coefficient is the
configuration of the original clause. -/
theorem oneClause_support (L : Clause B) (C : Configuration B)
    (h : oneClause L C ≠ 0) : C = Configuration.mk L := by
  by_contra hn
  apply h
  unfold oneClause present
  exact ENNReal.tsum_eq_zero.2 (fun i => (hn i.2.symm).elim)

theorem oneClause_self (L : Clause B) :
    oneClause L (Configuration.mk L) = 1 := by
  let e : {i : PUnit.{v+1} // Configuration.mk L = Configuration.mk L} ≃ PUnit.{v+1} :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i,rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold oneClause present
  rw [← e.symm.tsum_eq (fun _ => (1 : ENNReal))]
  simp

theorem oneClause_transport (p : Equiv.Perm B) (L : Clause B) :
    portSeries p (oneClause L) = oneClause (portClause p L) := by
  unfold oneClause
  rw [← present_port]
  rfl

namespace ConstantProbes

/-- The interface of the ordinary copying comonoid. -/
def Y (y : B) : SignedInterface B :=
  ⟨{y}, fun _ => .pos⟩

theorem allows_pos (y : B) : (Y y).Allows y .pos :=
  ⟨Finset.mem_singleton_self y, rfl⟩

theorem allows_neg_dual (y : B) : (Y y).dual.Allows y .neg :=
  ⟨Finset.mem_singleton_self y, rfl⟩

/-- A chosen ground term. Literal-head transport never renames
this symbol, even when its name happens to be a port name. -/
def ground (y : B) : Term (ℕ × B) := .symbol (0,y)

def dropClause (y : B) (i : ℕ) (t : Term (ℕ × B)) : Clause (ℕ × B) :=
  [.literal ⟨.neg,(i,y),t⟩]

def constantClause (y : B) (i j : ℕ) : Clause (ℕ × B) :=
  [.literal ⟨.neg,(i,y),.var 0⟩, .literal ⟨.pos,(j,y),ground y⟩]

def copyClause (T : TensorPorts B) (y : B) (i j : ℕ) : Clause (ℕ × B) :=
  [.literal ⟨.neg,(i,y),.var 0⟩,
   .literal ⟨.pos,(j,T.left y),.var 0⟩,
   .literal ⟨.pos,(j,T.right y),.var 0⟩]

theorem drop_bound (y : B) (i j : ℕ) (t : Term (ℕ × B)) :
    ∀ a, Item.literal a ∈ dropClause y i t →
      SignedInterface.HomBound ((Y y).tagged i) (SignedInterface.empty.tagged j)
        a.symbol a.sign := by
  intro a ha
  simp only [dropClause, List.mem_singleton, Item.literal.injEq] at ha
  subst a
  exact (SignedInterface.tagged_homBound_iff _ _ _ _ _ _).2
    (Or.inl ⟨rfl,allows_neg_dual y⟩)

theorem constant_bound (y : B) (i j : ℕ) :
    ∀ a, Item.literal a ∈ constantClause y i j →
      SignedInterface.HomBound ((Y y).tagged i) ((Y y).tagged j) a.symbol a.sign := by
  intro a ha
  simp only [constantClause,List.mem_cons,List.not_mem_nil,or_false,Item.literal.injEq] at ha
  rcases ha with rfl | rfl
  · exact (SignedInterface.tagged_homBound_iff _ _ _ _ _ _).2
      (Or.inl ⟨rfl,allows_neg_dual y⟩)
  · exact (SignedInterface.tagged_homBound_iff _ _ _ _ _ _).2
      (Or.inr ⟨rfl,allows_pos y⟩)

theorem copy_bound [DecidableEq B] (T : TensorPorts B) (y : B) (i j : ℕ) :
    ∀ a, Item.literal a ∈ copyClause T y i j →
      SignedInterface.HomBound ((Y y).tagged i)
        ((T.tensorObj (Y y) (Y y)).tagged j) a.symbol a.sign := by
  intro a ha
  simp only [copyClause,List.mem_cons,List.not_mem_nil,or_false,Item.literal.injEq] at ha
  rcases ha with rfl | rfl | rfl
  · exact (SignedInterface.tagged_homBound_iff _ _ _ _ _ _).2
      (Or.inl ⟨rfl,allows_neg_dual y⟩)
  · exact (SignedInterface.tagged_homBound_iff _ _ _ _ _ _).2
      (Or.inr ⟨rfl,(T.tensorObj_allows (Y y) (Y y) _ _).2
        (Or.inl ⟨y,rfl,allows_pos y⟩)⟩)
  · exact (SignedInterface.tagged_homBound_iff _ _ _ _ _ _).2
      (Or.inr ⟨rfl,(T.tensorObj_allows (Y y) (Y y) _ _).2
        (Or.inr ⟨y,rfl,allows_pos y⟩)⟩)

/-- Generic and specialized drop arrows. -/
noncomputable def drop (y : B) (t : Term (ℕ × B)) :
    Tagged.Arrow (Y y) SignedInterface.empty :=
  ⟨oneClause (dropClause y 0 t),oneClause_bound _ _ (drop_bound y 0 1 t)⟩

noncomputable def d (y : B) : Tagged.Arrow (Y y) SignedInterface.empty :=
  drop y (.var 0)

noncomputable def db (y : B) : Tagged.Arrow (Y y) SignedInterface.empty :=
  drop y (ground y)

noncomputable def k (y : B) : Tagged.Arrow (Y y) (Y y) :=
  ⟨oneClause (constantClause y 0 1),oneClause_bound _ _ (constant_bound y 0 1)⟩

noncomputable def delta [DecidableEq B] (T : TensorPorts B) (y : B) :
    Tagged.Arrow (Y y) (T.tensorObj (Y y) (Y y)) :=
  ⟨oneClause (copyClause T y 0 1),oneClause_bound _ _ (copy_bound T y 0 1)⟩

/-- A selected constant-wire output is forced and has positive
sign. This supplies the native centre reflection hypotheses. -/
theorem constant_selected (y : B) :
    ∃ a : Literal (ℕ × B), Item.literal a ∈ constantClause y 0 1 ∧
      a.symbol ∈ ((Y y).tagged 1).ports :=
  ⟨⟨.pos,(1,y),ground y⟩,by simp [constantClause],
    (SignedInterface.mem_tagged_ports _ _ _).2 ⟨rfl,Finset.mem_singleton_self y⟩⟩

theorem constant_selected_sign (y : B) (a : Literal (ℕ × B))
    (ha : Item.literal a ∈ constantClause y 0 1)
    (hs : a.symbol ∈ ((Y y).tagged 1).ports) : a.sign = .pos := by
  simp only [constantClause,List.mem_cons,List.not_mem_nil,or_false,Item.literal.injEq] at ha
  rcases ha with rfl | rfl
  · have hh := ((SignedInterface.mem_tagged_ports _ _ _).1 hs).1
    exact False.elim ((by decide : (0 : ℕ) ≠ 1) hh)
  · rfl


/-- The generic drop configuration in a specified input copy. -/
def dropConfig (y : B) (i : ℕ) : Configuration (ℕ × B) :=
  Configuration.mk (dropClause y i (.var 0))

theorem dropConfig_transport (y : B) (i : ℕ) (p : Equiv.Perm ℕ) :
    portConfigurationEquiv (Tagged.tagPerm p) (dropConfig y i) =
      dropConfig y (p i) := rfl

theorem dropConfig_avoids (y : B) (Q : SignedInterface B) {i j : ℕ}
    (hij : i ≠ j) :
    ∀ a : Literal (ℕ × B), Item.literal a ∈ representative (dropConfig y i) →
      a.symbol ∉ (Q.tagged j).ports := by
  intro a ha hs
  have hv := configuration_eq_iff_clauseVariant.1 (mk_representative (dropConfig y i))
  obtain ⟨b,hb,he,_⟩ := instanceOf_signed_symbol hv.1 ha
  change Item.literal b ∈ dropClause y i (.var 0) at hb
  simp only [dropClause,List.mem_singleton,Item.literal.injEq] at hb
  subst b
  have ht := ((SignedInterface.mem_tagged_ports Q j _).1 hs).1
  exact hij ((congrArg Prod.fst he).trans ht)

/-- A positive generic-drop coefficient after composing with the
constant probe reflects a positive coefficient in the original
arrow, whenever its counit is the generic drop. This is now stated
in the fixed-copy categorical hom types, not a common-layout model. -/
theorem constant_reflect_drop [DecidableEq B] (y : B) {Q : SignedInterface B}
    (h : Tagged.Arrow (Y y) Q) (omega : Tagged.Arrow Q SignedInterface.empty)
    (hc : Tagged.compose h omega = d y)
    (hk : (Tagged.compose (k y) h).1 (dropConfig y 0) ≠ 0) :
    h.1 (dropConfig y 0) ≠ 0 := by
  let S := (Tagged.shiftRight h).1
  let W := fun s : ℕ × B => s ∈ (Q.tagged 2).ports
  let A := fun s : ℕ × B => s ∈ ((Y y).tagged 1).ports
  let T := portSeries (Tagged.tagPerm (Tagged.stepPerm.trans Tagged.stepPerm)) omega.1
  let D := oneClause (dropClause y 1 (.var 0))
  have he : execute (oneClause (constantClause y 0 1) + S) A (dropConfig y 0) ≠ 0 := by
    change portSeries (Tagged.tagPerm Tagged.returnPerm)
      (execute (oneClause (constantClause y 0 1) + S) A) (dropConfig y 0) ≠ 0 at hk
    have hf : portConfigurationEquiv (Tagged.tagPerm (Base := B) Tagged.returnPerm)
        (dropConfig y 0) = dropConfig y 0 := by
      rw [dropConfig_transport,Tagged.returnPerm_zero]
    rwa [← hf, portSeries_apply] at hk
  have hw : execute (S + T) W = D := by
    have hh := Tagged.compose_transport h omega Tagged.stepPerm (Equiv.swap 0 1)
      (by decide) (by decide)
    rw [hc] at hh
    change portSeries (Tagged.tagPerm (Equiv.swap 0 1))
      (oneClause (dropClause y 0 (.var 0))) =
        execute (S + T) (fun s => s ∈ (Q.tagged (Tagged.stepPerm 1)).ports) at hh
    rw [oneClause_transport,Tagged.stepPerm_one] at hh
    exact hh.symm
  have hn : S (dropConfig y 1) ≠ 0 := by
    apply execute_add_centre_reflect_drop
      (fun _ : PUnit.{v+1} => constantClause y 0 1) (fun _ => 1)
      S T D A W (dropClause y 0 (.var 0)) (dropConfig y 1) .pos
      (fun _ => constant_selected y)
      (fun _ => constant_selected_sign y)
    · intro b hb ha
      exact (by decide : (2 : ℕ) ≠ 1)
        (((SignedInterface.mem_tagged_ports Q 2 b).1 hb).1.symm.trans
          ((SignedInterface.mem_tagged_ports (Y y) 1 b).1 ha).1)
    · intro b hb hW
      simp only [dropClause,List.mem_singleton,Item.literal.injEq] at hb
      subst b
      exact (by decide : (0 : ℕ) ≠ 2)
        ((SignedInterface.mem_tagged_ports Q 2 _).1 hW).1
    · exact he
    · exact hw
    · exact fun C hC => oneClause_support _ C hC
  change portSeries (Tagged.tagPerm Tagged.stepPerm) h.1 (dropConfig y 1) ≠ 0 at hn
  have ht : portConfigurationEquiv (Tagged.tagPerm (Base := B) Tagged.stepPerm)
      (dropConfig y 0) = dropConfig y 1 := by
    rw [dropConfig_transport,Tagged.stepPerm_zero]
  rwa [← ht,portSeries_apply] at hn

/-- The generic drop survives any subsequent categorical arrow. -/
theorem drop_survives_compose [DecidableEq B] (y : B) {Q Z : SignedInterface B}
    (h : Tagged.Arrow (Y y) Q) (c : Tagged.Arrow Q Z)
    (hh : h.1 (dropConfig y 0) ≠ 0) :
    (Tagged.compose h c).1 (dropConfig y 0) ≠ 0 := by
  have hs := reflected_drop_survives h.1 (Tagged.shiftRight c).1
    (fun s => s ∈ (Q.tagged 1).ports) (dropConfig y 0) hh
    (dropConfig_avoids y Q (by decide))
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute (h.1 + (Tagged.shiftRight c).1) (fun s => s ∈ (Q.tagged 1).ports))
      (dropConfig y 0) ≠ 0
  have hf : portConfigurationEquiv (Tagged.tagPerm (Base := B) Tagged.returnPerm)
      (dropConfig y 0) = dropConfig y 0 := by
    rw [dropConfig_transport,Tagged.returnPerm_zero]
  rwa [← hf,portSeries_apply]


end ConstantProbes
end SeriesAtOne
end Contraction
