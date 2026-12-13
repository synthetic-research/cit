import TranscendentalSyntax.Execution.ResourceResidual
import TranscendentalSyntax.Terms.ResourcePathClosure
import TranscendentalSyntax.Interactions.Invariance

/-!
# Reading an ordered interaction as its scoped term path

The source arguments are read from the actual interaction's argument
function. The path equations use the directed order, whereas the
original links may be listed in either orientation and any order.
The two systems have exactly the same solutions.
-/

namespace TranscendentalSyntax
namespace ResourceInteraction

open ResourcePath ResourceOverlay ResourceClosure ProtectedFork FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}
variable {F : ι → Flow Symbol} {δ : Interaction ι} {A : Symbol → Prop}

def leftArg (F : ι → Flow Symbol) (δ : Interaction ι) (n : Nat) : Term Symbol :=
  (δ.argument (programme F) (neg n)).getD (.var 0)

def rightArg (F : ι → Flow Symbol) (δ : Interaction ι) (n : Nat) : Term Symbol :=
  (δ.argument (programme F) (pos n)).getD (.var 0)

theorem left_argument {n : Nat} {i : ι} (h : δ.instances[n]? = some i) :
    δ.argument (programme F) (neg n) = some ((F i).left.rename (slot n)) := by
  have hl := Interaction.literal_eq_some.mpr (neg_item (F := F) h)
  rw [Interaction.argument,hl]
  rfl

theorem right_argument {n : Nat} {i : ι} (h : δ.instances[n]? = some i) :
    δ.argument (programme F) (pos n) = some ((F i).right.rename (slot n)) := by
  have hl := Interaction.literal_eq_some.mpr (pos_item (F := F) h)
  rw [Interaction.argument,hl]
  rfl

theorem leftArg_eq {n : Nat} {i : ι} (h : δ.instances[n]? = some i) :
    leftArg F δ n = (F i).left.rename (slot n) := by
  simp [leftArg,left_argument (F := F) h]

theorem rightArg_eq {n : Nat} {i : ι} (h : δ.instances[n]? = some i) :
    rightArg F δ n = (F i).right.rename (slot n) := by
  simp [rightArg,right_argument (F := F) h]

theorem argument_leftArg {n : Nat} (h : n < δ.instances.length) :
    δ.argument (programme F) (neg n) = some (leftArg F δ n) := by
  rw [leftArg_eq (List.getElem?_eq_getElem h)]
  exact left_argument (List.getElem?_eq_getElem h)

theorem argument_rightArg {n : Nat} (h : n < δ.instances.length) :
    δ.argument (programme F) (pos n) = some (rightArg F δ n) := by
  rw [rightArg_eq (List.getElem?_eq_getElem h)]
  exact right_argument (List.getElem?_eq_getElem h)

/-- A path of d+1 source copies beginning at order index s. -/
def readPath (l r : Nat → Term Symbol) (x : Nat → Nat) (s : Nat) : Nat → Path Symbol
  | 0 => .one (l (x s)) (r (x s))
  | d+1 => .cons (l (x s)) (r (x s)) (readPath l r x (s+1) d)

@[simp] theorem read_first (l r : Nat → Term Symbol) (x : Nat → Nat) (s d : Nat) :
    (readPath l r x s d).first = l (x s) := by
  cases d <;> rfl

@[simp] theorem read_last (l r : Nat → Term Symbol) (x : Nat → Nat) (s d : Nat) :
    (readPath l r x s d).last = r (x (s+d)) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    change (readPath l r x (s+1) d).last = _
    rw [ih,show s+1+d = s+(d+1) by omega]

theorem read_equations (l r : Nat → Term Symbol) (x : Nat → Nat) (s d : Nat)
    (q : Equation Symbol) :
    q ∈ (readPath l r x s d).equations ↔
      ∃ i, s ≤ i ∧ i < s+d ∧ q = (r (x i), l (x (i+1))) := by
  induction d generalizing s with
  | zero =>
    change q ∈ [] ↔ _
    simp
    omega
  | succ d ih =>
    change q ∈ (r (x s),(readPath l r x (s+1) d).first)::(readPath l r x (s+1) d).equations ↔ _
    rw [read_first,List.mem_cons,ih]
    constructor
    · rintro (he | ⟨i,hi,hid,he⟩)
      · exact ⟨s,Nat.le_refl _,by omega,he⟩
      · exact ⟨i,by omega,by omega,he⟩
    · rintro ⟨i,hi,hid,he⟩
      by_cases hh : i = s
      · subst i
        exact Or.inl he
      · exact Or.inr ⟨i,by omega,by omega,he⟩

theorem read_allAbsent (l r : Nat → Term Symbol) (x : Nat → Nat) (s d z : Nat) :
    (readPath l r x s d).allAbsent z ↔
      ∀ i, s ≤ i → i ≤ s+d → Term.Absent z (l (x i)) ∧ Term.Absent z (r (x i)) := by
  induction d generalizing s with
  | zero =>
    constructor
    · intro h i hi hj
      have he : i = s := by omega
      subst i
      exact h
    · intro h
      exact h s (by omega) (by omega)
  | succ d ih =>
    change (Term.Absent z (l (x s)) ∧ Term.Absent z (r (x s)) ∧
      (readPath l r x (s+1) d).allAbsent z) ↔ _
    rw [ih]
    constructor
    · rintro ⟨ha,hb,h⟩ i hi hj
      by_cases he : i = s
      · subst i
        exact ⟨ha,hb⟩
      · exact h i (by omega) (by omega)
    · intro h
      have hh := h s (by omega) (by omega)
      exact ⟨hh.1,hh.2,fun i hi hj => h i (by omega) (by omega)⟩

theorem read_allRules (l r : Nat → Term Symbol) (x : Nat → Nat) (s d : Nat)
    (P : Term Symbol → Term Symbol → Prop)
    (h : ∀ i, s ≤ i → i ≤ s+d → P (l (x i)) (r (x i))) :
    (readPath l r x s d).allRules P := by
  induction d generalizing s with
  | zero => exact h s (by omega) (by omega)
  | succ d ih =>
    exact ⟨h s (by omega) (by omega),ih (s+1) (fun i hi hj => h i (by omega) (by omega))⟩

theorem read_fresh (l r : Nat → Term Symbol) (x : Nat → Nat) (s d : Nat)
    (h : ∀ i j, s ≤ i → i < j → j ≤ s+d →
      ∀ z, ¬ Term.Absent z (.pair (l (x i)) (r (x i))) →
        Term.Absent z (l (x j)) ∧ Term.Absent z (r (x j))) :
    (readPath l r x s d).freshScopes := by
  induction d generalizing s with
  | zero => trivial
  | succ d ih =>
    refine ⟨?_,?_⟩
    · intro z hz
      apply (read_allAbsent l r x (s+1) d z).mpr
      exact fun i hi hj => h s i (by omega) (by omega) (by omega) z hz
    · exact ih (s+1) (fun i j hi hij hj => h i j (by omega) hij (by omega))

private theorem absent_slot_other (a b z : Nat) (h : a ≠ b)
    (t : Term Symbol) (hz : ∃ y, z = slot a y) :
    Term.Absent z (t.rename (slot b)) := by
  obtain ⟨y,rfl⟩ := hz
  exact Term.absent_subst_var (fun k _ hk => h (slot_injective hk).1.symm)

/-- Every variable of a scoped term is an instance slot. -/
private theorem occurs_slot (n z : Nat) (t : Term Symbol)
    (h : ¬ Term.Absent z (t.rename (slot n))) : ∃ y, z = slot n y := by
  exact Classical.byContradiction fun hn =>
    h (Term.absent_subst_var (fun k _ he => hn ⟨k,he.symm⟩))

theorem read_interaction_fresh {d : Nat} {x : Nat → Nat} (h : Order δ d x) :
    (readPath (leftArg F δ) (rightArg F δ) x 0 d).freshScopes := by
  apply read_fresh
  intro i j hi hij hj z hz
  have hid : i ≤ d := by omega
  have hjd : j ≤ d := by omega
  have hi' := h.1.1 i hid
  have hj' := h.1.1 j hjd
  have hne : x i ≠ x j := fun he => by have := h.1.2.1 i hid j hjd he; omega
  rw [leftArg_eq (List.getElem?_eq_getElem hi'),rightArg_eq (List.getElem?_eq_getElem hi')] at hz
  rw [leftArg_eq (List.getElem?_eq_getElem hj'),rightArg_eq (List.getElem?_eq_getElem hj')]
  have hslot : ∃ y, z = slot (x i) y := by
    by_cases ha : Term.Absent z ((F δ.instances[x i]).left.rename (slot (x i)))
    · exact occurs_slot _ _ _ (fun hb => hz ⟨ha,hb⟩)
    · exact occurs_slot _ _ _ ha
  exact ⟨absent_slot_other _ _ _ hne _ hslot,absent_slot_other _ _ _ hne _ hslot⟩

/-- The original equations impose precisely the consecutive directed
links of the open path. Equation orientation has no semantic effect. -/
theorem read_solves_iff {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : ¬ Edge δ (x d) (x 0))
    (ρ : Nat → Term Symbol) :
    Solves (δ.equations (programme F)) ρ ↔
      Solves (readPath (leftArg F δ) (rightArg F δ) x 0 d).equations ρ := by
  constructor
  · intro hs q hq
    obtain ⟨i,_,hi,rfl⟩ := (read_equations _ _ x 0 d q).mp hq
    have he := h.1.2.2 i (by omega)
    have h₁ := argument_rightArg (F := F) (h.1.1 i (by omega))
    have h₂ := argument_leftArg (F := F) (h.1.1 (i+1) (by omega))
    rcases he with he | he
    · exact hs _ (Interaction.mem_equations_of_mem_links he h₁ h₂)
    · exact (hs _ (Interaction.mem_equations_of_mem_links he h₂ h₁)).symm
  · intro hs q hq
    obtain ⟨l,hl,h₁,h₂⟩ := Interaction.mem_equations.mp hq
    have hb := ha.inst_lt_of_mem_links hl
    obtain ⟨i,hi,hei⟩ := h.2.1 l.1.inst hb.1
    obtain ⟨j,hj,hej⟩ := h.2.1 l.2.inst hb.2
    rcases link_shape ha hl with hl' | hl'
    · have he : Edge δ (x i) (x j) := Or.inl (by rwa [hei,hej,← hl'.1,← hl'.2])
      rcases h.2.2 i hi j hj he with ⟨hdi,rfl⟩ | ⟨rfl,rfl⟩
      · have ha₁ := argument_rightArg (F := F) (h.1.1 i hi)
        have ha₂ := argument_leftArg (F := F) (h.1.1 (i+1) hj)
        rw [hei,← hl'.1] at ha₁
        rw [hej,← hl'.2] at ha₂
        rw [h₁] at ha₁
        rw [h₂] at ha₂
        have heq : q = (rightArg F δ (x i),leftArg F δ (x (i+1))) :=
          Prod.ext (by rw [hei]; exact Option.some.inj ha₁) (by rw [hej]; exact Option.some.inj ha₂)
        exact hs q ((read_equations _ _ x 0 d q).mpr ⟨i,by omega,by omega,heq⟩)
      · exact False.elim (hc he)
    · have he : Edge δ (x j) (x i) := Or.inr (by rwa [hei,hej,← hl'.1,← hl'.2])
      rcases h.2.2 j hj i hi he with ⟨hdj,rfl⟩ | ⟨rfl,rfl⟩
      · have ha₁ := argument_leftArg (F := F) (h.1.1 (j+1) hi)
        have ha₂ := argument_rightArg (F := F) (h.1.1 j hj)
        rw [hei,← hl'.1] at ha₁
        rw [hej,← hl'.2] at ha₂
        rw [h₁] at ha₁
        rw [h₂] at ha₂
        have heq := hs (rightArg F δ (x j),leftArg F δ (x (j+1)))
          ((read_equations _ _ x 0 d _).mpr ⟨j,by omega,by omega,rfl⟩)
        change (rightArg F δ (x j)).subst ρ = (leftArg F δ (x (j+1))).subst ρ at heq
        rw [hei,hej,← Option.some.inj ha₁,← Option.some.inj ha₂] at heq
        exact heq.symm
      · exact False.elim (hc he)

theorem read_principal {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) (hc : ¬ Edge δ (x d) (x 0))
    {μ : Nat → Term Symbol} (hm : Principal (δ.equations (programme F)) μ) :
    Principal (readPath (leftArg F δ) (rightArg F δ) x 0 d).equations μ :=
  ⟨(read_solves_iff h ha hc μ).mp hm.1,
    fun ρ hρ => hm.2 ρ ((read_solves_iff h ha hc ρ).mpr hρ)⟩

end ResourceInteraction
end TranscendentalSyntax
