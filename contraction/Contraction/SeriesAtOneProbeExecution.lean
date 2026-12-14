import Contraction.SeriesAtOneConstantProbes
import Contraction.SeriesAtOneWireClass
import Contraction.SeriesAtOneSnakeFamilies
import Contraction.SeriesAtOneSnakeLayout

/-!
# Exact execution of deterministic finite stars

For a single centre source and a deterministic leaf family,
one explicitly accepted interaction suffices. The general
star shape, isomorphism and automorphism lemmas account for
all other interactions. No decidability of the infinite set
of numbered interactions is presumed.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe u v
variable {Symbol : Type v} {J : Type u}


/-- Reindex a presentation along any equivalence, including a
universe lift. This leaves every configuration coefficient exact. -/
theorem present_equiv {I : Type u} {K : Type v} {S : Type*}
    (e : I ≃ K) (P : K → Clause S) (w : K → ENNReal) :
    present (P ∘ e) (w ∘ e) = present P w := by
  funext C
  let d : {i : I // Configuration.mk ((P ∘ e) i) = C} ≃
      {j : K // Configuration.mk (P j) = C} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  exact d.tsum_eq (fun j => w j.1)

/-- Presentation additivity for differently sized index universes.
Use the already certified same-universe theorem on lifted indices. -/
theorem present_sum_mixed {I : Type u} {K : Type v} {S : Type*}
    (P : I → Clause S) (Q : K → Clause S)
    (w : I → ENNReal) (z : K → ENNReal) :
    present (Sum.elim P Q) (Sum.elim w z) = present P w + present Q z := by
  let e : ULift.{v} I ≃ I := Equiv.ulift
  let f : ULift.{u} K ≃ K := Equiv.ulift
  let g := Equiv.sumCongr e f
  have hP : Sum.elim (P ∘ e) (Q ∘ f) = Sum.elim P Q ∘ g := by
    funext x
    cases x <;> rfl
  have hw : Sum.elim (w ∘ e) (z ∘ f) = Sum.elim w z ∘ g := by
    funext x
    cases x <;> rfl
  calc
    _ = present (Sum.elim P Q ∘ g) (Sum.elim w z ∘ g) :=
      (present_equiv g _ _).symm
    _ = present (Sum.elim (P ∘ e) (Q ∘ f)) (Sum.elim (w ∘ e) (z ∘ f)) := by
      rw [hP,hw]
    _ = present (P ∘ e) (w ∘ e) + present (Q ∘ f) (z ∘ f) := present_sum _ _ _ _
    _ = _ := by rw [present_equiv e,present_equiv f]

/-- With one possible centre label, the deterministic star
classification proves that the entire execution coefficient
series is the singleton residual, with coefficient one. -/
theorem execute_oneClause_star [DecidableEq Symbol]
    (L : Clause Symbol) (Q : J → Clause Symbol) (A : Symbol → Prop)
    (k : ℕ)
    (hP : ∀ a b, Item.literal a ∈ L → Item.literal b ∈ L →
      A a.symbol → ¬ a.Complementary b)
    (hQ : ∀ i j a b, Item.literal a ∈ Q i → Item.literal b ∈ Q j →
      A a.symbol → ¬ a.Complementary b)
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k)
    (hrequired : ∀ j, ∃ (p : ℕ) (a : Literal Symbol), (Q j)[p]? = some (Item.literal a) ∧ A a.symbol)
    (hdet : ∀ j j' a b, (Q j)[k]? = some (Item.literal a) →
      (Q j')[k]? = some (Item.literal b) → a.symbol = b.symbol → j = j')
    (δ : Interaction (PUnit.{v+1} ⊕ J))
    (hδ : δ.Accepted (Sum.elim (fun _ : PUnit.{v+1} => L) Q) A .closed)
    (R : Clause Symbol)
    (hr : Configuration.mk (δ.resolvent (Sum.elim (fun _ : PUnit.{v+1} => L) Q)) =
      Configuration.mk R) :
    execute (oneClause L + present Q (fun _ => 1)) A = oneClause R := by
  let P : PUnit.{v+1} → Clause Symbol := fun _ => L
  let w : PUnit.{v+1} → ENNReal := fun _ => 1
  have hp : ∀ i j a b, Item.literal a ∈ P i → Item.literal b ∈ P j →
      A a.symbol → ¬ a.Complementary b := fun _ _ => hP
  let f : PUnit.{v+1} → Execution (Sum.elim P Q) A .closed :=
    fun _ => Execution.mk _ A .closed δ hδ
  have hstar (ζ : Interaction (PUnit.{v+1} ⊕ J))
      (h : ζ.Accepted (Sum.elim P Q) A .closed) :=
    leafCut_star P Q A k h hp hQ hpos hrequired
  obtain ⟨c,hc,⟨i,hi⟩,hs⟩ := hstar δ hδ
  have hcross := leafCut_crossing P Q A hδ.admissible hp hQ
  have hf : Function.Bijective f := by
    constructor
    · intro a b _
      exact Subsingleton.elim a b
    · intro z
      let ζ := Execution.rep (Sum.elim P Q) A .closed z
      have hz := Execution.rep_accepted (Sum.elim P Q) A .closed z
      obtain ⟨c',_,⟨i',hi'⟩,hs'⟩ := hstar ζ hz
      have he : i' = i := Subsingleton.elim _ _
      rw [he] at hi'
      have hiso := leafCut_isomorphic P Q A k c' c i hi' hi hz hδ hs' hs
        (leafCut_crossing P Q A hz.admissible hp hQ) hcross hpos hdet
      exact ⟨PUnit.unit,(Execution.eq_mk_of_isomorphic hδ hiso).symm⟩
  have hres : ∀ i, Configuration.mk (Execution.resolvent (Sum.elim P Q) A .closed (f i)) =
      Configuration.mk R := fun _ => (residualConfiguration_mk _ A δ hδ).trans hr
  have hw : ∀ i, groupoidWeight (Sum.elim w (fun _ => 1))
      (Execution.rep (Sum.elim P Q) A .closed (f i)) = w i := by
    intro j
    exact (native_groupoidWeight_rep_mk _ A _ δ hδ).trans
      (leafCut_groupoidWeight P Q A k c hδ ⟨i,hi⟩ hs hpos w hc i hi)
  have he := executeIndexed_of_class_bijection P Q A w (fun _ => R) f hf hres hw
  rw [executeIndexed_present,present_sum_mixed] at he
  exact he

namespace ConstantProbes

variable {B : Type v}

/-- Generic and ground-specialized drops really are distinct
configurations, even modulo variable renaming and occurrence
permutation. The ground clause has no proper variant. -/
theorem generic_ne_specialized (y : B) :
    dropConfig y 0 ≠ Configuration.mk (dropClause y 0 (ground y)) := by
  intro h
  have hv := configuration_eq_iff_clauseVariant.1 h
  have hg : Clause.Ground (dropClause y 0 (ground y)) := by
    intro t ht ρ
    simp only [dropClause,List.mem_singleton] at ht
    subst t
    rfl
  have he := Clause.eq_of_variant_singleton hg hv
  cases he

theorem specialized_zero_generic (y : B) :
    (db y).1 (dropConfig y 0) = 0 := by
  by_contra h
  exact generic_ne_specialized y (oneClause_support _ _ h)

theorem generic_coefficient_one (y : B) :
    (d y).1 (dropConfig y 0) = 1 :=
  oneClause_self _


/-- The actual selected interface of the singleton probe. -/
theorem probe_cut_iff (y : B) (i : ℕ) (s : ℕ × B) :
    s ∈ ((Y y).tagged i).ports ↔ s = (i,y) := by
  refine (SignedInterface.mem_tagged_ports (Y y) i s).trans ?_
  change s.1 = i ∧ s.2 ∈ ({y} : Finset B) ↔ _
  rw [Finset.mem_singleton]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

/-- The two source clauses have exactly one matched pair.
Use the ordinary centre/leaf star machinery for class uniqueness. -/
theorem execute_constant_drop [DecidableEq B] (y : B) (t : Term (ℕ × B))
    (ht : t = .var 0 ∨ t = ground y) :
    execute (oneClause (constantClause y 0 1) + oneClause (dropClause y 1 t))
      (fun s => s ∈ ((Y y).tagged 1).ports) =
      oneClause (dropClause y 0 (.var 0)) := by
  let P : PUnit.{v+1} → Clause (ℕ × B) := fun _ => constantClause y 0 1
  let Q : PUnit.{v+1} → Clause (ℕ × B) := fun _ => dropClause y 1 t
  let A : (ℕ × B) → Prop := fun s => s ∈ ((Y y).tagged 1).ports
  let L : List (ℕ × PUnit.{v+1}) := [(1,PUnit.unit)]
  let δ := expandStar PUnit.unit L 0
  have hpos (j : PUnit.{v+1}) (p : ℕ) (a : Literal (ℕ × B))
      (ha : (Q j)[p]? = some (Item.literal a)) (_ : A a.symbol) : p = 0 := by
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    change p < 1 at hlt
    omega
  have hcover (p : ℕ) (a : Literal (ℕ × B))
      (ha : (P PUnit.unit)[p]? = some (Item.literal a)) (hs : A a.symbol) :
      ∃ n : Fin L.length, (L[n.val]).1 = p := by
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    change p < 2 at hlt
    have hp : p = 0 ∨ p = 1 := by omega
    rcases hp with rfl | rfl
    · change some (Item.literal ⟨.neg,(0,y),.var 0⟩) = some (Item.literal a) at ha
      cases ha
      have hh := (probe_cut_iff y 1 _).1 hs
      exact False.elim ((by decide : (0 : ℕ) ≠ 1) (congrArg Prod.fst hh))
    · exact ⟨⟨0,by decide⟩,rfl⟩
  let a : Fin L.length → Literal (ℕ × B) := fun _ => ⟨.pos,(1,y),ground y⟩
  let b : Fin L.length → Literal (ℕ × B) := fun _ => ⟨.neg,(1,y),t⟩
  have had : δ.Admissible (Sum.elim P Q) A := by
    apply expandStar_admissible P Q A PUnit.unit L 0 a b
    · intro n m _
      apply Fin.ext
      have hn := n.isLt
      have hm := m.isLt
      change n.val < 1 at hn
      change m.val < 1 at hm
      omega
    · intro n
      have hn : n = ⟨0,by decide⟩ := Fin.ext (by
        have h := n.isLt
        change n.val < 1 at h
        change n.val = 0
        omega)
      subst n
      rfl
    · rintro n
      rfl
    · intro n
      exact (probe_cut_iff y 1 _).2 rfl
    · intro n
      refine ⟨(by change Sign.pos ≠ Sign.neg; decide),rfl,Term.var,fun _ => ground y,?_⟩
      rcases ht with rfl | rfl <;> rfl
  have hcomplete := expandStar_complete P Q A PUnit.unit L 0 hcover hpos
  let μ : Nat → Term (ℕ × B) := fun n =>
    if n = slot 1 0 ∧ t = .var 0 then ground y else .var n
  have heq : δ.equations (Sum.elim P Q) =
      [(ground y,t.rename (slot 1))] := rfl
  have hμ : FiniteUnification.Principal (δ.equations (Sum.elim P Q)) μ := by
    rw [heq]
    rcases ht with rfl | rfl
    · let rhs : Nat → Option (Term (ℕ × B)) := fun n =>
        if n = slot 1 0 then some (ground y) else none
      have hm : μ = leafSubst rhs := by
        funext n
        by_cases hn : n = slot 1 0 <;> simp [μ,rhs,leafSubst,hn]
      rw [hm]
      apply leafSubst_principal _ rhs
      · intro e he
        simp only [List.mem_singleton] at he
        subst e
        exact ⟨slot 1 0,ground y,by simp [rhs],Or.inr rfl⟩
      · intro n g hg
        by_cases hn : n = slot 1 0
        · subst n
          simp [rhs] at hg
          subst g
          exact Or.inr (by simp [Term.rename])
        · simp [rhs,hn] at hg
      · intro n g hg m hm
        by_cases hn : n = slot 1 0
        · subst n
          simp [rhs] at hg
          subst g
          simp [ground,Term.vars] at hm
        · simp [rhs,hn] at hg
    · have hm : μ = Term.var := by
        funext n
        simp [μ,ground]
      rw [hm]
      exact FiniteUnification.principal_reflexive _ [] _ FiniteUnification.principal_empty
  have hδ : δ.Accepted (Sum.elim P Q) A .closed := ⟨had,⟨μ,hμ.1⟩,hcomplete⟩
  have hr : Configuration.mk (δ.resolvent (Sum.elim P Q)) =
      Configuration.mk (dropClause y 0 (.var 0)) := by
    rw [residual_configuration_principal _ δ μ hμ]
    have hn : slot 0 0 ≠ slot 1 0 := fun h => (by decide : (0 : ℕ) ≠ 1) (slot_injective h).1
    have hres : δ.resolventWith (Sum.elim P Q) μ =
        (dropClause y 0 (.var 0)).map (Item.rename (slot 0)) := by
      change [Item.literal ⟨.neg,(0,y),μ (slot 0 0)⟩] = _
      simp [μ,hn,dropClause,Item.rename,Literal.subst,Item.subst]
    rw [hres,slot_configuration]
  apply execute_oneClause_star (constantClause y 0 1) Q A 0 (δ := δ)
  · intro a b ha hb _
    exact Tagged.tagged_bound_not_complementary (Y y) (Y y) (by decide : (0 : ℕ) ≠ 1)
      a b (constant_bound y 0 1 a ha) (constant_bound y 0 1 b hb)
  · intro i j a b ha hb _
    exact Tagged.tagged_bound_not_complementary (Y y) SignedInterface.empty
      (by decide : (1 : ℕ) ≠ 2) a b (drop_bound y 1 2 t a ha) (drop_bound y 1 2 t b hb)
  · exact hpos
  · intro j
    exact ⟨0,⟨.neg,(1,y),t⟩,rfl,(probe_cut_iff y 1 _).2 rfl⟩
  · intro j j' a b _ _ _
    exact Subsingleton.elim j j'
  · exact hδ
  · exact hr

/-- Both generic and specialized drops forget the constant
output of k, leaving its unconstrained input variable. -/
theorem constant_then_drop [DecidableEq B] (y : B) (t : Term (ℕ × B))
    (ht : t = .var 0 ∨ t = ground y) :
    Tagged.compose (k y) (drop y t) = d y := by
  apply Subtype.ext
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute (oneClause (constantClause y 0 1) +
      portSeries (Tagged.tagPerm Tagged.stepPerm) (oneClause (dropClause y 0 t)))
      (fun s => s ∈ ((Y y).tagged 1).ports)) = _
  rw [oneClause_transport]
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute (oneClause (constantClause y 0 1) + oneClause (dropClause y 1 t))
      (fun s => s ∈ ((Y y).tagged 1).ports)) = _
  rw [execute_constant_drop y t ht,oneClause_transport]
  rfl

theorem k_then_d [DecidableEq B] (y : B) :
    Tagged.compose (k y) (d y) = d y :=
  constant_then_drop y (.var 0) (Or.inl rfl)

theorem k_then_db [DecidableEq B] (y : B) :
    Tagged.compose (k y) (db y) = d y :=
  constant_then_drop y (ground y) (Or.inr rfl)



/-- A single-link constant assignment is principal: only the
selected variable is constrained. This can be reused with any
number of surviving occurrences of that variable. -/
theorem principal_ground_assignment (y : B) (n : ℕ) :
    FiniteUnification.Principal [(ground y,Term.var n)]
      (fun m => if m = n then ground y else .var m) := by
  constructor
  · intro e he
    simp only [List.mem_singleton] at he
    subst e
    change ground y = (if n = n then ground y else .var n)
    rw [ite_eq_left rfl]
  · intro ρ hρ
    refine ⟨ρ,?_⟩
    intro m
    change ρ m = (if m = n then ground y else .var m).subst ρ
    by_cases hm : m = n
    · subst m
      rw [ite_eq_left rfl]
      exact (hρ _ (List.mem_singleton_self _)).symm
    · rw [ite_eq_right hm]
      rfl

/-- The residual expected on both sides of the constant-copy
equation. The input variable is independent of both outputs. -/
def constantCopyClause (T : TensorPorts B) (y : B) (i j : ℕ) :
    Clause (ℕ × B) :=
  [.literal ⟨.neg,(i,y),.var 0⟩,
   .literal ⟨.pos,(j,T.left y),ground y⟩,
   .literal ⟨.pos,(j,T.right y),ground y⟩]

/-- The left side of the comonoid morphism equation: one
constant wire followed by an ordinary copy. -/
theorem execute_constant_copy [DecidableEq B] (T : TensorPorts B) (y : B) :
    execute (oneClause (constantClause y 0 1) + oneClause (copyClause T y 1 2))
      (fun s => s ∈ ((Y y).tagged 1).ports) =
      oneClause (constantCopyClause T y 0 2) := by
  let P : PUnit.{v+1} → Clause (ℕ × B) := fun _ => constantClause y 0 1
  let Q : PUnit.{v+1} → Clause (ℕ × B) := fun _ => copyClause T y 1 2
  let A : (ℕ × B) → Prop := fun s => s ∈ ((Y y).tagged 1).ports
  let L : List (ℕ × PUnit.{v+1}) := [(1,PUnit.unit)]
  let δ := expandStar PUnit.unit L 0
  have hpos (j : PUnit.{v+1}) (p : ℕ) (a : Literal (ℕ × B))
      (ha : (Q j)[p]? = some (Item.literal a)) (hs : A a.symbol) : p = 0 := by
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    change p < 3 at hlt
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases hp with rfl | rfl | rfl
    · rfl
    · change some (Item.literal ⟨.pos,(2,T.left y),.var 0⟩) = some (Item.literal a) at ha
      cases ha
      exact False.elim ((by decide : (2 : ℕ) ≠ 1) (congrArg Prod.fst ((probe_cut_iff y 1 _).1 hs)))
    · change some (Item.literal ⟨.pos,(2,T.right y),.var 0⟩) = some (Item.literal a) at ha
      cases ha
      exact False.elim ((by decide : (2 : ℕ) ≠ 1) (congrArg Prod.fst ((probe_cut_iff y 1 _).1 hs)))
  have hcover (p : ℕ) (a : Literal (ℕ × B))
      (ha : (P PUnit.unit)[p]? = some (Item.literal a)) (hs : A a.symbol) :
      ∃ n : Fin L.length, (L[n.val]).1 = p := by
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    change p < 2 at hlt
    have hp : p = 0 ∨ p = 1 := by omega
    rcases hp with rfl | rfl
    · change some (Item.literal ⟨.neg,(0,y),.var 0⟩) = some (Item.literal a) at ha
      cases ha
      exact False.elim ((by decide : (0 : ℕ) ≠ 1) (congrArg Prod.fst ((probe_cut_iff y 1 _).1 hs)))
    · exact ⟨⟨0,by decide⟩,rfl⟩
  let a : Fin L.length → Literal (ℕ × B) := fun _ => ⟨.pos,(1,y),ground y⟩
  let b : Fin L.length → Literal (ℕ × B) := fun _ => ⟨.neg,(1,y),.var 0⟩
  have hδ : δ.Accepted (Sum.elim P Q) A .closed := by
    apply expandStar_accepted P Q A PUnit.unit L 0 a b
    · intro n m _
      apply Fin.ext
      have hn := n.isLt
      have hm := m.isLt
      change n.val < 1 at hn
      change m.val < 1 at hm
      omega
    · intro n
      have hn : n = ⟨0,by decide⟩ := Fin.ext (by
        have h := n.isLt
        change n.val < 1 at h
        change n.val = 0
        omega)
      subst n
      rfl
    · intro n
      rfl
    · intro n
      exact (probe_cut_iff y 1 _).2 rfl
    · intro n
      exact ⟨(by change Sign.pos ≠ Sign.neg; decide),rfl,Term.var,fun _ => ground y,rfl⟩
    · intro n
      rfl
    · exact hcover
    · exact hpos
  let μ : Nat → Term (ℕ × B) := fun n =>
    if n = slot 1 0 then ground y else .var n
  have hμ : FiniteUnification.Principal (δ.equations (Sum.elim P Q)) μ :=
    principal_ground_assignment y (slot 1 0)
  have hr : Configuration.mk (δ.resolvent (Sum.elim P Q)) =
      Configuration.mk (constantCopyClause T y 0 2) := by
    rw [residual_configuration_principal _ δ μ hμ]
    have hn : slot 0 0 ≠ slot 1 0 := fun h => (by decide : (0 : ℕ) ≠ 1) (slot_injective h).1
    have hres : δ.resolventWith (Sum.elim P Q) μ =
        (constantCopyClause T y 0 2).map (Item.rename (slot 0)) := by
      change [Item.literal ⟨.neg,(0,y),μ (slot 0 0)⟩,
        Item.literal ⟨.pos,(2,T.left y),μ (slot 1 0)⟩,
        Item.literal ⟨.pos,(2,T.right y),μ (slot 1 0)⟩] = _
      rw [show μ (slot 0 0) = .var (slot 0 0) from ite_eq_right hn,
        show μ (slot 1 0) = ground y from ite_eq_left rfl]
      rfl
    rw [hres,slot_configuration]
  apply execute_oneClause_star (constantClause y 0 1) Q A 0 (δ := δ)
  · intro a b ha hb _
    exact Tagged.tagged_bound_not_complementary (Y y) (Y y) (by decide : (0 : ℕ) ≠ 1)
      a b (constant_bound y 0 1 a ha) (constant_bound y 0 1 b hb)
  · intro i j a b ha hb _
    exact Tagged.tagged_bound_not_complementary (Y y) (T.tensorObj (Y y) (Y y))
      (by decide : (1 : ℕ) ≠ 2) a b (copy_bound T y 1 2 a ha) (copy_bound T y 1 2 b hb)
  · exact hpos
  · intro j
    exact ⟨0,⟨.neg,(1,y),.var 0⟩,rfl,(probe_cut_iff y 1 _).2 rfl⟩
  · intro j j' a b _ _ _
    exact Subsingleton.elim j j'
  · exact hδ
  · exact hr

theorem k_then_delta [DecidableEq B] (T : TensorPorts B) (y : B) :
    (Tagged.compose (k y) (delta T y)).1 = oneClause (constantCopyClause T y 0 1) := by
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute (oneClause (constantClause y 0 1) +
      portSeries (Tagged.tagPerm Tagged.stepPerm) (oneClause (copyClause T y 0 1)))
      (fun s => s ∈ ((Y y).tagged 1).ports)) = _
  rw [oneClause_transport]
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute (oneClause (constantClause y 0 1) + oneClause (copyClause T y 1 2))
      (fun s => s ∈ ((Y y).tagged 1).ports)) = _
  rw [execute_constant_copy,oneClause_transport]
  rfl



/-- Two separate constant leaves for the copy-then-constants
direction. The ground term is unchanged by embedding. -/
def constantLeaves (T : TensorPorts B) (y : B) (j k : ℕ) (b : Bool) :
    Clause (ℕ × B) :=
  let z := if b then T.right y else T.left y
  [.literal ⟨.neg,(j,z),.var 0⟩, .literal ⟨.pos,(k,z),ground y⟩]

/-- The right side, in a local layout with the two selected
heads made explicit. Both leaf variables acquire the centre
variable; both surviving leaf outputs are independent of it. -/
theorem execute_copy_constants [DecidableEq B] (T : TensorPorts B) (y : B) :
    execute (oneClause (copyClause T y 0 1) +
      present (constantLeaves T y 1 2) (fun _ => 1))
      (fun s => s = (1,T.left y) ∨ s = (1,T.right y)) =
      oneClause (constantCopyClause T y 0 2) := by
  let P : PUnit.{v+1} → Clause (ℕ × B) := fun _ => copyClause T y 0 1
  let Q := constantLeaves T y 1 2
  let A : (ℕ × B) → Prop := fun s => s = (1,T.left y) ∨ s = (1,T.right y)
  let L : List (ℕ × Bool) := [(1,false),(2,true)]
  let δ := expandStar PUnit.unit L 0
  have hpos (j : Bool) (p : ℕ) (a : Literal (ℕ × B))
      (ha : (Q j)[p]? = some (Item.literal a)) (hs : A a.symbol) : p = 0 := by
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    change p < 2 at hlt
    have hp : p = 0 ∨ p = 1 := by omega
    rcases hp with rfl | rfl
    · rfl
    · change some (Item.literal ⟨.pos,(2,if j then T.right y else T.left y),ground y⟩) =
        some (Item.literal a) at ha
      cases ha
      rcases hs with hh | hh <;> exact False.elim
        ((by decide : (2 : ℕ) ≠ 1) (congrArg Prod.fst hh))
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
  have hr : Configuration.mk (δ.resolvent (Sum.elim P Q)) =
      Configuration.mk (constantCopyClause T y 0 2) := by
    rw [residual_configuration_principal _ δ μ hμ]
    have hres : δ.resolventWith (Sum.elim P Q) μ =
        (constantCopyClause T y 0 2).map (Item.rename (slot 0)) := by
      change [Item.literal ⟨.neg,(0,y),μ (slot 0 0)⟩,
        Item.literal ⟨.pos,(2,T.left y),ground y⟩,
        Item.literal ⟨.pos,(2,T.right y),ground y⟩] = _
      rw [show μ (slot 0 0) = .var (slot 0 0) from by
        simp [μ,leafSubst,slotLeafRhs_none_centre number 0 t haway]]
      rfl
    rw [hres,slot_configuration]
  apply execute_oneClause_star (copyClause T y 0 1) Q A 0 (δ := δ)
  · intro a b ha hb _
    exact Tagged.tagged_bound_not_complementary (Y y) (T.tensorObj (Y y) (Y y))
      (by decide : (0 : ℕ) ≠ 1) a b
      (copy_bound T y 0 1 a ha) (copy_bound T y 0 1 b hb)
  · intro i j a b ha hb hs hc
    have hsign (i : Bool) (a : Literal (ℕ × B)) (ha : Item.literal a ∈ Q i)
        (hs : A a.symbol) : a.sign = .neg := by
      change Item.literal a ∈ constantLeaves T y 1 2 i at ha
      simp only [constantLeaves,List.mem_cons,List.not_mem_nil,or_false,Item.literal.injEq] at ha
      rcases ha with rfl | rfl
      · rfl
      · rcases hs with hh | hh <;> exact False.elim
          ((by decide : (2 : ℕ) ≠ 1) (congrArg Prod.fst hh))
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



/-- A Bool-indexed unit-weight family is the sum of its two
individual clauses, even when the clause alphabet has a larger
universe than Bool. -/
theorem present_bool_unit (F : Bool → Clause (ℕ × B)) :
    present F (fun _ => 1) = oneClause (F false) + oneClause (F true) := by
  let e : Bool ≃ (PUnit.{v+1} ⊕ PUnit.{v+1}) :=
    { toFun := fun b => if b then .inr PUnit.unit else .inl PUnit.unit
      invFun := fun b => match b with | .inl _ => false | .inr _ => true
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun b => by cases b with
        | inl b => cases b; rfl
        | inr b => cases b; rfl }
  let P : PUnit.{v+1} → Clause (ℕ × B) := fun _ => F false
  let Q : PUnit.{v+1} → Clause (ℕ × B) := fun _ => F true
  let w : PUnit.{v+1} → ENNReal := fun _ => 1
  have h : Sum.elim P Q ∘ e = F := by
    funext b
    cases b <;> rfl
  have hw : Sum.elim w w ∘ e = (fun _ : Bool => (1 : ENNReal)) := by
    funext b
    cases b <;> rfl
  calc
    _ = present (Sum.elim P Q ∘ e) (Sum.elim w w ∘ e) := by rw [h,hw]
    _ = present (Sum.elim P Q) (Sum.elim w w) := present_equiv e _ _
    _ = _ := present_sum P Q w w

theorem present_constantLeaves (T : TensorPorts B) (y : B) (j k : ℕ) :
    present (constantLeaves T y j k) (fun _ => 1) =
      oneClause (constantLeaves T y j k false) +
      oneClause (constantLeaves T y j k true) :=
  present_bool_unit _

/-- The shifted tensor of two constant wires has precisely the
two leaf indices, not a single clause containing their union. -/
theorem shifted_tensor_constants [DecidableEq B] (T : TensorPorts B) (y : B) :
    (Tagged.shiftRight (T.tensorArrow (k y) (k y))).1 =
      present (constantLeaves T y 1 2) (fun _ => 1) := by
  change portSeries (Tagged.tagPerm Tagged.stepPerm)
    (embeddedSeries (liftPortEmbedding T.left) (oneClause (constantClause y 0 1)) +
      embeddedSeries (liftPortEmbedding T.right) (oneClause (constantClause y 0 1))) = _
  have he (e : B ↪ B) : embeddedSeries (liftPortEmbedding e)
      (oneClause (constantClause y 0 1)) =
      oneClause (portClause (liftPortEmbedding e) (constantClause y 0 1)) :=
    embedded_typed_family _ _ (Y y) (Y y) 0 1
      (fun (_ : PUnit.{v+1}) => constant_bound y 0 1)
  rw [he,he,portSeries_add,oneClause_transport,oneClause_transport,present_constantLeaves]
  rfl

theorem copy_cut_iff [DecidableEq B] (T : TensorPorts B) (y : B) (s : ℕ × B) :
    s ∈ ((T.tensorObj (Y y) (Y y)).tagged 1).ports ↔
      s = (1,T.left y) ∨ s = (1,T.right y) := by
  constructor
  · intro h
    obtain ⟨ht,hs⟩ := (SignedInterface.mem_tagged_ports _ _ _).1 h
    rcases (T.tensor_ports_mem (Y y) (Y y) s.2).1 hs with ⟨b,hb⟩ | ⟨b,hb⟩
    · have hy : b.1 = y := Finset.mem_singleton.1 b.2
      exact Or.inl (Prod.ext ht (hb.symm.trans (congrArg T.left hy)))
    · have hy : b.1 = y := Finset.mem_singleton.1 b.2
      exact Or.inr (Prod.ext ht (hb.symm.trans (congrArg T.right hy)))
  · intro h
    let b : (Y y).Port := ⟨y,Finset.mem_singleton_self y⟩
    rcases h with rfl | rfl
    · exact (SignedInterface.mem_tagged_ports _ _ _).2
        ⟨rfl,(T.tensor_ports_mem (Y y) (Y y) _).2 (Or.inl ⟨b,rfl⟩)⟩
    · exact (SignedInterface.mem_tagged_ports _ _ _).2
        ⟨rfl,(T.tensor_ports_mem (Y y) (Y y) _).2 (Or.inr ⟨b,rfl⟩)⟩

theorem delta_then_k_tensor_k [DecidableEq B] (T : TensorPorts B) (y : B) :
    (Tagged.compose (delta T y) (T.tensorArrow (k y) (k y))).1 =
      oneClause (constantCopyClause T y 0 1) := by
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute (oneClause (copyClause T y 0 1) +
      (Tagged.shiftRight (T.tensorArrow (k y) (k y))).1)
      (fun s => s ∈ ((T.tensorObj (Y y) (Y y)).tagged 1).ports)) = _
  rw [shifted_tensor_constants]
  have hcut : (fun s => s ∈ ((T.tensorObj (Y y) (Y y)).tagged 1).ports) =
      (fun s : ℕ × B => s = (1,T.left y) ∨ s = (1,T.right y)) :=
    funext fun s => propext (copy_cut_iff T y s)
  rw [hcut,execute_copy_constants,oneClause_transport]
  rfl

/-- The constant endomorphism preserves ordinary copying, as
an equality of exact extended weighted series. -/
theorem constant_copy_equation [DecidableEq B] (T : TensorPorts B) (y : B) :
    Tagged.compose (k y) (delta T y) =
      Tagged.compose (delta T y) (T.tensorArrow (k y) (k y)) := by
  apply Subtype.ext
  rw [k_then_delta,delta_then_k_tensor_k]


end ConstantProbes
end SeriesAtOne
end Contraction
