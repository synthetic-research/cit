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
    exact (by decide : (0 : ℕ) ≠ 1) hh |>.elim
  · rfl

end ConstantProbes
end SeriesAtOne
end Contraction
