import TranscendentalSyntax.Execution.GroundCongruence
import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntax.Execution.ResourceInteraction

/-!
# Characteristic probes for a fixed signed two-port interface

A source index denotes either an empty scalar or a negative/positive
pair of arguments. The added probe is the sole source of plain terms.
The two port symbols must be distinct.
-/
namespace TranscendentalSyntax
namespace GroundProbe

open GroundSemantics FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}
abbrev Pair (Symbol : Type v) := Term Symbol × Term Symbol

def flowClause (a b : Symbol) (u v : Term Symbol) : Clause Symbol :=
  [.literal ⟨.neg,a,u⟩,.literal ⟨.pos,b,v⟩]

def family (a b : Symbol) (P : ι → Option (Pair Symbol)) (i : ι) : Clause Symbol :=
  match P i with
  | none => []
  | some (u,v) => flowClause a b u v

def probe (a b : Symbol) (s t m : Term Symbol) : Clause Symbol :=
  [.literal ⟨.pos,a,s⟩,.literal ⟨.neg,b,t⟩,.term m]

def tested (a b : Symbol) (P : ι → Option (Pair Symbol)) (s t m : Term Symbol) :
    Option ι → Clause Symbol
  | none => probe a b s t m
  | some i => family a b P i

def selected (a b : Symbol) (z : Symbol) : Prop := z = a ∨ z = b

def PairSupport (P : ι → Option (Pair Symbol)) (s t : Term Symbol) : Prop :=
  GroundTerm s ∧ GroundTerm t ∧
    ∃ i u v, P i = some (u,v) ∧ ∃ ρ : Nat → Term Symbol, u.subst ρ = s ∧ v.subst ρ = t

def ScalarSupport (P : ι → Option (Pair Symbol)) : Prop := ∃ i, P i = none

variable {a b : Symbol} {P : ι → Option (Pair Symbol)} {s t m : Term Symbol}
variable {δ : Interaction (Option ι)}

theorem literal_cases {o : Occurrence} {l : Literal Symbol}
    (h : δ.literal (tested a b P s t m) o = some l) :
    (δ.instances[o.inst]? = some none ∧ o.pos = 0 ∧ l = ⟨.pos,a,s⟩) ∨
    (δ.instances[o.inst]? = some none ∧ o.pos = 1 ∧ l = ⟨.neg,b,t⟩) ∨
    (∃ i u v, δ.instances[o.inst]? = some (some i) ∧ P i = some (u,v) ∧
      o.pos = 0 ∧ l = ⟨.neg,a,u⟩) ∨
    (∃ i u v, δ.instances[o.inst]? = some (some i) ∧ P i = some (u,v) ∧
      o.pos = 1 ∧ l = ⟨.pos,b,v⟩) := by
  obtain ⟨i,hi,hk⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp h)
  cases i with
  | none =>
    rcases o with ⟨n,k⟩
    rcases k with _ | _ | _ | k
    · simp [tested,probe] at hk
      exact Or.inl ⟨hi,rfl,hk.symm⟩
    · simp [tested,probe] at hk
      exact Or.inr (Or.inl ⟨hi,rfl,hk.symm⟩)
    · simp [tested,probe] at hk
    · simp [tested,probe] at hk
  | some i =>
    cases hp : P i with
    | none => simp [tested,family,hp] at hk
    | some uv =>
      obtain ⟨u,v⟩ := uv
      rcases o with ⟨n,k⟩
      rcases k with _ | _ | k
      · simp [tested,family,hp,flowClause] at hk
        exact Or.inr (Or.inr (Or.inl ⟨i,u,v,hi,hp,rfl,hk.symm⟩))
      · simp [tested,family,hp,flowClause] at hk
        exact Or.inr (Or.inr (Or.inr ⟨i,u,v,hi,hp,rfl,hk.symm⟩))
      · simp [tested,family,hp,flowClause] at hk

theorem literal_selected {o : Occurrence} {l : Literal Symbol}
    (h : δ.literal (tested a b P s t m) o = some l) : selected a b l.symbol := by
  rcases literal_cases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩
  all_goals first | exact Or.inl rfl | exact Or.inr rfl

theorem plain_cases {o : Occurrence} {w : Term Symbol}
    (h : δ.item (tested a b P s t m) o = some (.term w)) :
    δ.instances[o.inst]? = some none ∧ o.pos = 2 ∧ w = m := by
  obtain ⟨i,hi,hk⟩ := Interaction.item_eq_some.mp h
  cases i with
  | none =>
    rcases o with ⟨n,k⟩
    rcases k with _ | _ | _ | k
    · simp [tested,probe] at hk
    · simp [tested,probe] at hk
    · simp [tested,probe] at hk
      exact ⟨hi,rfl,hk.symm⟩
    · simp [tested,probe] at hk
  | some i =>
    cases hp : P i with
    | none => simp [tested,family,hp] at hk
    | some uv =>
      obtain ⟨u,v⟩ := uv
      rcases o with ⟨n,k⟩
      rcases k with _ | _ | k <;> simp [tested,family,hp,flowClause] at hk

theorem probe_marker (h : δ.Admissible (tested a b P s t m) (selected a b))
    {n : Nat} (hn : δ.instances[n]? = some none) :
    (⟨n,2⟩ : Occurrence) ∈ δ.unlinked (tested a b P s t m) := by
  have hi : δ.item (tested a b P s t m) ⟨n,2⟩ = some (.term m) :=
    Interaction.item_eq_some.mpr ⟨none,hn,rfl⟩
  apply Interaction.mem_unlinked_iff.mpr
  refine ⟨⟨_,hi⟩,?_⟩
  intro he
  obtain ⟨l,hl⟩ := h.exists_literal he
  have hh := (Interaction.literal_eq_some.mp hl).symm.trans hi
  cases hh

theorem unlinked_probe (h : δ.Accepted (tested a b P s t m) (selected a b) .closed)
    {o : Occurrence} (ho : o ∈ δ.unlinked (tested a b P s t m)) :
    δ.instances[o.inst]? = some none ∧ o.pos = 2 := by
  obtain ⟨⟨x,hx⟩,hn⟩ := Interaction.mem_unlinked_iff.mp ho
  cases x with
  | term w =>
    obtain ⟨hi,hp,_⟩ := plain_cases hx
    exact ⟨hi,hp⟩
  | literal l =>
    have hl := Interaction.literal_eq_some.mpr hx
    exact False.elim (hn (h.complete o l hl (literal_selected hl)))

/-- Every linked literal has a complementary partner, and the
actual joint solution equates its scoped argument with the partner's. -/
theorem partner (h : δ.Admissible (tested a b P s t m) (selected a b))
    (ρ : Nat → Term Symbol) (hs : Solves (δ.equations (tested a b P s t m)) ρ)
    {o : Occurrence} {l : Literal Symbol}
    (hl : δ.literal (tested a b P s t m) o = some l) (he : o ∈ δ.endpoints) :
    ∃ q k, δ.Linked o q ∧ δ.literal (tested a b P s t m) q = some k ∧
      l.Complementary k ∧
      l.arg.subst (fun z => ρ (slot o.inst z)) =
        k.arg.subst (fun z => ρ (slot q.inst z)) := by
  obtain ⟨link,hm,ho | ho⟩ := Interaction.mem_endpoints.mp he
  · subst o
    obtain ⟨l',k,hl',hk,_,hc⟩ := h.complementary link hm
    have hEq := Option.some.inj (hl'.symm.trans hl)
    subst l'
    have h₁ := Interaction.argument_eq_some.mpr ⟨l,hl,rfl⟩
    have h₂ := Interaction.argument_eq_some.mpr ⟨k,hk,rfl⟩
    have hh := hs _ (Interaction.mem_equations_of_mem_links hm h₁ h₂)
    change (l.arg.rename (slot link.1.inst)).subst ρ =
      (k.arg.rename (slot link.2.inst)).subst ρ at hh
    rw [Term.subst_rename,Term.subst_rename] at hh
    exact ⟨link.2,k,Or.inl hm,hk,hc,hh⟩
  · subst o
    obtain ⟨k,l',hk,hl',_,hc⟩ := h.complementary link hm
    have hEq := Option.some.inj (hl'.symm.trans hl)
    subst l'
    have h₁ := Interaction.argument_eq_some.mpr ⟨k,hk,rfl⟩
    have h₂ := Interaction.argument_eq_some.mpr ⟨l,hl,rfl⟩
    have hh := hs _ (Interaction.mem_equations_of_mem_links hm h₁ h₂)
    change (k.arg.rename (slot link.1.inst)).subst ρ =
      (l.arg.rename (slot link.2.inst)).subst ρ at hh
    rw [Term.subst_rename,Term.subst_rename] at hh
    exact ⟨link.1,k,Or.inr hm,hk,hc.symm,hh.symm⟩

/-- The negative a-port of a flow can only link to the positive
a-port of a probe. The distinctness of a and b is essential. -/
theorem partner_of_input (hne : a ≠ b) {q : Occurrence} {k : Literal Symbol}
    {u : Term Symbol} (hk : δ.literal (tested a b P s t m) q = some k)
    (hc : (⟨.neg,a,u⟩ : Literal Symbol).Complementary k) :
    δ.instances[q.inst]? = some none ∧ q.pos = 0 ∧ k = ⟨.pos,a,s⟩ := by
  rcases literal_cases hk with h | ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩
  · exact h
  · exact False.elim (hc.1 rfl)
  · exact False.elim (hc.1 rfl)
  · exact False.elim (hne hc.2.1)

theorem partner_of_output (hne : a ≠ b) {q : Occurrence} {k : Literal Symbol}
    {v : Term Symbol} (hk : δ.literal (tested a b P s t m) q = some k)
    (hc : (⟨.pos,b,v⟩ : Literal Symbol).Complementary k) :
    δ.instances[q.inst]? = some none ∧ q.pos = 1 ∧ k = ⟨.neg,b,t⟩ := by
  rcases literal_cases hk with ⟨_,_,rfl⟩ | h | ⟨_,_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,_,rfl⟩
  · exact False.elim (hc.1 rfl)
  · exact h
  · exact False.elim (hne hc.2.1.symm)
  · exact False.elim (hc.1 rfl)

theorem partner_of_probe (hne : a ≠ b) {q : Occurrence} {k : Literal Symbol}
    (hk : δ.literal (tested a b P s t m) q = some k)
    (hc : (⟨.pos,a,s⟩ : Literal Symbol).Complementary k) :
    ∃ i u v, δ.instances[q.inst]? = some (some i) ∧ P i = some (u,v) ∧
      q.pos = 0 ∧ k = ⟨.neg,a,u⟩ := by
  rcases literal_cases hk with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | h | ⟨_,_,_,_,_,_,rfl⟩
  · exact False.elim (hc.1 rfl)
  · exact False.elim (hne hc.2.1)
  · exact h
  · exact False.elim (hc.1 rfl)

end GroundProbe
end TranscendentalSyntax
