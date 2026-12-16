import TranscendentalSyntax.Terms.ResourceOverlay
import TranscendentalSyntax.Interactions.Grounding

/-!
# Fresh constants recover symbolic subsumption

Use an explicit infinite supply: every finite forbidden list has an
injective sequence of fresh constants. The theorem only needs this
property, not a decision procedure for choosing fresh symbols.
-/
namespace TranscendentalSyntax
namespace GroundBasis

open GroundSemantics ResourceOverlay
universe v
variable {Symbol : Type v}

def symbols : Term Symbol → List Symbol
  | .var _ => []
  | .symbol a => [a]
  | .pair a b => symbols a ++ symbols b

def FreshSupply (Symbol : Type v) : Prop :=
  ∀ L : List Symbol, ∃ e : Nat → Symbol,
    (∀ x y, e x = e y → x = y) ∧ ∀ x, e x ∉ L

def encode (e : Nat → Symbol) (t : Term Symbol) : Term Symbol :=
  t.subst (fun x => .symbol (e x))

noncomputable def decodeSymbol (e : Nat → Symbol) (a : Symbol) : Term Symbol :=
  by
    classical
    exact if h : ∃ x, e x = a then .var (Classical.choose h) else .symbol a

noncomputable def decode (e : Nat → Symbol) : Term Symbol → Term Symbol
  | .var x => .var x
  | .symbol a => decodeSymbol e a
  | .pair a b => .pair (decode e a) (decode e b)

theorem decode_fresh (e : Nat → Symbol) (a : Symbol) (h : ∀ x, e x ≠ a) :
    decode e (.symbol a) = .symbol a := by
  unfold decode decodeSymbol
  rw [dite_eq_right (fun ⟨x,hx⟩ => h x hx)]

theorem decode_code (e : Nat → Symbol) (he : ∀ x y, e x = e y → x = y) (x : Nat) :
    decode e (.symbol (e x)) = .var x := by
  unfold decode decodeSymbol
  rw [dite_eq_left (show ∃ z, e z = e x from ⟨x,rfl⟩)]
  congr 1
  exact he _ _ (Classical.choose_spec (show ∃ z, e z = e x from ⟨x,rfl⟩))

theorem decode_subst (e : Nat → Symbol) (t : Term Symbol) (ρ : Nat → Term Symbol)
    (hf : ∀ x, e x ∉ symbols t) :
    decode e (t.subst ρ) = t.subst (fun x => decode e (ρ x)) := by
  induction t with
  | var x => rfl
  | symbol a =>
    exact decode_fresh e a (fun x hx => hf x (by simp [symbols,hx]))
  | pair a b ih₁ ih₂ =>
    simp only [Term.subst_pair,decode]
    rw [ih₁ (fun x hx => hf x (List.mem_append_left _ hx)),
      ih₂ (fun x hx => hf x (List.mem_append_right _ hx))]

theorem decode_encode (e : Nat → Symbol) (he : ∀ x y, e x = e y → x = y)
    (t : Term Symbol) (hf : ∀ x, e x ∉ symbols t) : decode e (encode e t) = t := by
  unfold encode
  rw [decode_subst e t _ hf]
  have h : (fun x => decode e (.symbol (e x))) = Term.var := funext (decode_code e he)
  rw [h,Term.subst_id]

def Instance (s t : Term Symbol) : Prop := ∃ ρ : Nat → Term Symbol, t.subst ρ = s

theorem Instance.refl (t : Term Symbol) : Instance t t := ⟨Term.var,Term.subst_id t⟩

theorem Instance.trans {s t u : Term Symbol} (h : Instance s t) (h' : Instance t u) :
    Instance s u := by
  obtain ⟨ρ,hρ⟩ := h
  obtain ⟨σ,hσ⟩ := h'
  exact ⟨fun x => (σ x).subst ρ,by rw [← Term.subst_comp,hσ,hρ]⟩

def Variant (s t : Term Symbol) : Prop := Instance s t ∧ Instance t s

theorem Variant.holes_eq {s t : Term Symbol} (h : Variant s t) : holes s = holes t := by
  obtain ⟨⟨ρ,hρ⟩,⟨σ,hσ⟩⟩ := h
  exact holes_eq_of_instances σ ρ hσ hρ

def Language (L : List (Term Symbol)) (x : Term Symbol) : Prop :=
  GroundTerm x ∧ ∃ t ∈ L, Instance x t

def Includes (L K : List (Term Symbol)) : Prop := ∀ x, Language L x → Language K x

def Equivalent (L K : List (Term Symbol)) : Prop := ∀ x, Language L x ↔ Language K x

/-- A finite ground cover of one pattern contains a symbolic subsumer.
This does not require linearity or distinct variables in the pattern. -/
theorem singleton_cover (fresh : FreshSupply Symbol) (s : Term Symbol)
    (L : List (Term Symbol)) (h : Includes [s] L) :
    ∃ t ∈ L, Instance s t := by
  obtain ⟨e,he,hfresh⟩ := fresh (symbols s ++ L.flatMap symbols)
  have hs : ∀ x, e x ∉ symbols s := fun x hx => hfresh x (List.mem_append_left _ hx)
  have hground : GroundTerm (encode e s) :=
    ground_term_subst _ (fun _ _ => rfl) s
  obtain ⟨_,t,ht,ρ,hρ⟩ := h (encode e s) ⟨hground,s,by simp,_,rfl⟩
  have ht' : ∀ x, e x ∉ symbols t := by
    intro x hx
    exact hfresh x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,hx⟩))
  refine ⟨t,ht,fun x => decode e (ρ x),?_⟩
  have hd := congrArg (decode e) hρ
  rw [decode_subst e t ρ ht',decode_encode e he s hs] at hd
  exact hd

theorem cover_iff (fresh : FreshSupply Symbol) (L K : List (Term Symbol)) :
    Includes L K ↔ ∀ s ∈ L, ∃ t ∈ K, Instance s t := by
  constructor
  · intro h s hs
    apply singleton_cover fresh s K
    intro x hx
    obtain ⟨hg,t,ht,hi⟩ := hx
    have he := List.mem_singleton.mp ht
    subst t
    exact h x ⟨hg,s,hs,hi⟩
  · intro h x hx
    obtain ⟨hg,s,hs,hxs⟩ := hx
    obtain ⟨t,ht,hst⟩ := h s hs
    exact ⟨hg,t,ht,hxs.trans hst⟩

end GroundBasis
end TranscendentalSyntax
