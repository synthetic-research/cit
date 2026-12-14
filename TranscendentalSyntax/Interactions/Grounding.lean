import TranscendentalSyntax.Interactions.Variants
import TranscendentalSyntax.Interactions.Slots

/-!
# Ground instances of arbitrary clauses

Groundness is invariance under every substitution, including the
constant substitution. Grounding a programme retains source indices
and allows an independent ground substitution for each occurrence.
-/
namespace TranscendentalSyntax
namespace GroundSemantics

universe u v
variable {Symbol : Type v} {ι : Type u}

def GroundTerm (t : Term Symbol) : Prop :=
  ∀ θ : Nat → Term Symbol, t.subst θ = t

def GroundSub (ρ : Nat → Term Symbol) : Prop :=
  ∀ z, GroundTerm (ρ z)

def GroundItem (x : Item Symbol) : Prop :=
  ∀ θ : Nat → Term Symbol, x.subst θ = x

def GroundClause (C : Clause Symbol) : Prop :=
  ∀ θ : Nat → Term Symbol, C.subst θ = C

theorem ground_term_subst (ρ : Nat → Term Symbol) (h : GroundSub ρ)
    (t : Term Symbol) : GroundTerm (t.subst ρ) := by
  intro θ
  induction t with
  | var z => exact h z θ
  | symbol _ => rfl
  | pair a b ih₁ ih₂ => simp only [Term.subst_pair,ih₁,ih₂]

theorem ground_item_subst (ρ : Nat → Term Symbol) (h : GroundSub ρ)
    (x : Item Symbol) : GroundItem (x.subst ρ) := by
  intro θ
  cases x with
  | term t =>
    exact congrArg Item.term (ground_term_subst ρ h t θ)
  | literal a =>
    cases a
    simp only [Item.subst,Literal.subst,Item.literal.injEq,Literal.mk.injEq]
    exact ⟨trivial,trivial,ground_term_subst ρ h _ θ⟩

theorem ground_clause_subst (ρ : Nat → Term Symbol) (h : GroundSub ρ)
    (C : Clause Symbol) : GroundClause (C.subst ρ) := by
  intro θ
  induction C with
  | nil => rfl
  | cons x xs ih =>
    change (x.subst ρ).subst θ :: Clause.subst θ (Clause.subst ρ xs) = x.subst ρ :: Clause.subst ρ xs
    rw [ground_item_subst ρ h x θ,ih]

def constantSub (c : Symbol) : Nat → Term Symbol := fun _ => .symbol c

theorem constant_ground (c : Symbol) : GroundSub (constantSub c) :=
  fun _ _ => rfl

/-- Only the resulting clause must be ground. One can always make
the witnessing substitution ground also, including unused variables. -/
def GroundInstance (C D : Clause Symbol) : Prop :=
  GroundClause D ∧ Clause.InstanceOf C D

theorem ground_instance_iff (c : Symbol) (C D : Clause Symbol) :
    GroundInstance C D ↔
      ∃ ρ : Nat → Term Symbol, GroundSub ρ ∧ (C.subst ρ).Perm D := by
  constructor
  · rintro ⟨hD,ρ,hρ⟩
    let σ := fun z => (ρ z).subst (constantSub c)
    refine ⟨σ,fun z => ground_term_subst _ (constant_ground c) (ρ z),?_⟩
    have h := hρ.map (Item.subst (constantSub c))
    change ((C.subst ρ).subst (constantSub c)).Perm (D.subst (constantSub c)) at h
    rw [Clause.subst_subst,hD] at h
    exact h
  · rintro ⟨ρ,hρ,hp⟩
    refine ⟨?_,ρ,hp⟩
    intro θ
    have hfixed : ∀ x ∈ D, x.subst θ = x := by
      intro x hx
      have hx' := hp.mem_iff.mpr hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx'
      exact ground_item_subst ρ hρ y θ
    have hm : ∀ (L : Clause Symbol), (∀ x ∈ L, x.subst θ = x) → L.map (Item.subst θ) = L := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons]
        rw [hL x (by simp),ih (fun z hz => hL z (List.mem_cons.mpr (Or.inr hz)))]
    exact hm D hfixed

structure GroundIndex (ι : Type u) (Symbol : Type v) where
  index : ι
  assignment : Nat → Term Symbol
  ground : GroundSub assignment

def programme (P : ι → Clause Symbol) (i : GroundIndex ι Symbol) : Clause Symbol :=
  (P i.index).subst i.assignment

def erase (δ : Interaction (GroundIndex ι Symbol)) : Interaction ι :=
  ⟨δ.instances.map GroundIndex.index,δ.links⟩

def localSub (c : Symbol) (δ : Interaction (GroundIndex ι Symbol)) (n : Nat) :
    Nat → Term Symbol :=
  (δ.instances[n]?.map GroundIndex.assignment).getD (constantSub c)

def merged (c : Symbol) (δ : Interaction (GroundIndex ι Symbol)) (z : Nat) : Term Symbol :=
  match unslot z with
  | some (n,x) => localSub c δ n x
  | none => .symbol c

@[simp] theorem merged_slot (c : Symbol) (δ : Interaction (GroundIndex ι Symbol)) (n x : Nat) :
    merged c δ (slot n x) = localSub c δ n x := by
  simp [merged]

theorem local_ground (c : Symbol) (δ : Interaction (GroundIndex ι Symbol)) (n : Nat) :
    GroundSub (localSub c δ n) := by
  unfold localSub
  cases δ.instances[n]? with
  | none => exact constant_ground c
  | some i => exact i.ground

theorem merged_ground (c : Symbol) (δ : Interaction (GroundIndex ι Symbol)) :
    GroundSub (merged c δ) := by
  intro z
  unfold merged
  cases unslot z with
  | none => intro θ; rfl
  | some nx => exact local_ground c δ nx.1 nx.2

def decorateFrom (ρ : Nat → Term Symbol) (h : GroundSub ρ) (n : Nat) :
    List ι → List (GroundIndex ι Symbol)
  | [] => []
  | i::is => ⟨i,fun z => ρ (slot n z),fun z => h (slot n z)⟩ :: decorateFrom ρ h (n+1) is

theorem decorate_erase (ρ : Nat → Term Symbol) (h : GroundSub ρ) (n : Nat) (is : List ι) :
    (decorateFrom ρ h n is).map GroundIndex.index = is := by
  induction is generalizing n with
  | nil => rfl
  | cons i is ih => simp only [decorateFrom,List.map_cons,ih]

def decorate (δ : Interaction ι) (ρ : Nat → Term Symbol) (h : GroundSub ρ) :
    Interaction (GroundIndex ι Symbol) :=
  ⟨decorateFrom ρ h 0 δ.instances,δ.links⟩

@[simp] theorem erase_decorate (δ : Interaction ι) (ρ : Nat → Term Symbol) (h : GroundSub ρ) :
    erase (decorate δ ρ h) = δ := by
  cases δ
  simp [erase,decorate,decorate_erase]

theorem decorate_lookup (ρ : Nat → Term Symbol) (h : GroundSub ρ) (n j : Nat)
    (is : List ι) (hj : j < is.length) :
    ∃ i, (decorateFrom ρ h n is)[j]? = some i ∧ i.assignment = fun z => ρ (slot (n+j) z) := by
  induction is generalizing n j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => exact ⟨_,rfl,rfl⟩
    | succ j =>
      obtain ⟨i,hi,he⟩ := ih (n+1) j (by simp at hj; omega)
      exact ⟨i,hi,by rw [he,show n+1+j = n+(j+1) by omega]⟩

theorem local_decorate (c : Symbol) (δ : Interaction ι) (ρ : Nat → Term Symbol)
    (h : GroundSub ρ) (n : Nat) (hn : n < δ.instances.length) :
    localSub c (decorate δ ρ h) n = fun z => ρ (slot n z) := by
  obtain ⟨i,hi,he⟩ := decorate_lookup ρ h 0 n δ.instances hn
  simp [localSub,decorate,hi,he]

end GroundSemantics
end TranscendentalSyntax
