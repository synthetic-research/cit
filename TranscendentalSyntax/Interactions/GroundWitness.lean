import TranscendentalSyntax.Interactions.Grounding
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Execution.Completion

/-!
# Grounded interaction witnesses

Erasure retains the entire graph and every item position. A ground
decoration is interpreted by the single merged substitution on slots.
These lemmas apply to arbitrary arities, plain terms, and shared
variables inside clauses.
-/
namespace TranscendentalSyntax
namespace GroundSemantics

open FiniteUnification

universe u v
variable {Symbol : Type v} {ι : Type u}
variable (P : ι → Clause Symbol) (c : Symbol)
variable (δ : Interaction (GroundIndex ι Symbol))

@[simp] theorem erase_links : (erase δ).links = δ.links := rfl
@[simp] theorem erase_length : (erase δ).instances.length = δ.instances.length := by
  simp [erase]
@[simp] theorem erase_endpoints : (erase δ).endpoints = δ.endpoints := rfl

theorem item_ground (o : Occurrence) :
    δ.item (programme P) o =
      ((erase δ).item P o).map (Item.subst (localSub c δ o.inst)) := by
  unfold Interaction.item erase localSub programme
  rw [List.getElem?_map]
  cases δ.instances[o.inst]? with
  | none => rfl
  | some i => simp [Clause.subst,List.getElem?_map]

theorem literal_ground (o : Occurrence) :
    δ.literal (programme P) o =
      ((erase δ).literal P o).map (Literal.subst (localSub c δ o.inst)) := by
  unfold Interaction.literal
  rw [item_ground P c δ]
  cases (erase δ).item P o with
  | none => rfl
  | some x => cases x <;> rfl

theorem occurrences_ground :
    δ.occurrences (programme P) = (erase δ).occurrences P := by
  unfold Interaction.occurrences
  rw [erase_length]
  apply congrArg (List.flatMap · (List.range δ.instances.length))
  funext n
  simp only [erase,List.getElem?_map]
  cases δ.instances[n]? with
  | none => rfl
  | some i => simp [programme,Clause.subst]

theorem unlinked_ground :
    δ.unlinked (programme P) = (erase δ).unlinked P := by
  simp only [Interaction.unlinked,occurrences_ground P δ,erase_endpoints]

include c in
theorem item_is_ground {o : Occurrence} {x : Item Symbol}
    (hx : δ.item (programme P) o = some x) : GroundItem x := by
  rw [item_ground P c δ] at hx
  cases h : (erase δ).item P o with
  | none => simp [h] at hx
  | some y =>
    have he : y.subst (localSub c δ o.inst) = x := Option.some.inj (by simpa only [h,Option.map_some] using hx)
    rw [← he]
    exact ground_item_subst _ (local_ground c δ _) y

include c in
theorem literal_is_ground {o : Occurrence} {a : Literal Symbol}
    (ha : δ.literal (programme P) o = some a) : GroundTerm a.arg := by
  have h := item_is_ground P c δ (Interaction.literal_eq_some.mp ha)
  intro θ
  have he := h θ
  exact congrArg Literal.arg (Item.literal.inj he)

theorem argument_ground (o : Occurrence) :
    δ.argument (programme P) o =
      ((erase δ).argument P o).map (Term.subst (merged c δ)) := by
  unfold Interaction.argument
  rw [literal_ground P c δ]
  cases h : (erase δ).literal P o with
  | none => rfl
  | some a =>
    change some ((a.arg.subst (localSub c δ o.inst)).rename (slot o.inst)) =
      some ((a.arg.rename (slot o.inst)).subst (merged c δ))
    congr 1
    rw [show (a.arg.subst (localSub c δ o.inst)).rename (slot o.inst) =
      a.arg.subst (localSub c δ o.inst) from
      ground_term_subst _ (local_ground c δ _) a.arg _]
    rw [Term.subst_rename]
    simp only [merged_slot]

/-- Grounded literal arguments are unchanged by every substitution. -/
include c in
theorem argument_is_ground {o : Occurrence} {t : Term Symbol}
    (ht : δ.argument (programme P) o = some t) : GroundTerm t := by
  rw [argument_ground P c δ] at ht
  cases h : (erase δ).argument P o with
  | none => simp [h] at ht
  | some a =>
    have he : a.subst (merged c δ) = t := Option.some.inj (by simpa only [h,Option.map_some] using ht)
    rw [← he]
    exact ground_term_subst _ (merged_ground c δ) a

theorem solves_ground_iff :
    Solves (δ.equations (programme P)) Term.var ↔
      Solves ((erase δ).equations P) (merged c δ) := by
  constructor
  · intro h q hq
    obtain ⟨l,hl,ha,hb⟩ := Interaction.mem_equations.mp hq
    have h₁ : δ.argument (programme P) l.1 = some (q.1.subst (merged c δ)) := by
      rw [argument_ground P c δ,ha]; rfl
    have h₂ : δ.argument (programme P) l.2 = some (q.2.subst (merged c δ)) := by
      rw [argument_ground P c δ,hb]; rfl
    have he := h _ (Interaction.mem_equations_of_mem_links (δ := δ) hl h₁ h₂)
    simpa only [Term.subst_id] using he
  · intro h q hq
    obtain ⟨l,hl,ha,hb⟩ := Interaction.mem_equations.mp hq
    rw [argument_ground P c δ] at ha hb
    cases h₁ : (erase δ).argument P l.1 with
    | none => simp [h₁] at ha
    | some s =>
      cases h₂ : (erase δ).argument P l.2 with
      | none => simp [h₂] at hb
      | some t =>
        have he := h _ (Interaction.mem_equations_of_mem_links (δ := erase δ) hl h₁ h₂)
        have hs : s.subst (merged c δ) = q.1 := Option.some.inj (by simpa only [h₁,Option.map_some] using ha)
        have ht : t.subst (merged c δ) = q.2 := Option.some.inj (by simpa only [h₂,Option.map_some] using hb)
        change s.subst (merged c δ) = t.subst (merged c δ) at he
        rw [hs,ht] at he
        simpa only [Term.subst_id] using he

theorem ground_solvable_iff :
    δ.Solvable (programme P) ↔ Solves ((erase δ).equations P) (merged c δ) := by
  rw [← solves_ground_iff P c δ]
  constructor
  · rintro ⟨ρ,hρ⟩ q hq
    obtain ⟨l,_,ha,hb⟩ := Interaction.mem_equations.mp hq
    have he := hρ q hq
    change q.1.subst ρ = q.2.subst ρ at he
    rw [argument_is_ground P c δ ha ρ,argument_is_ground P c δ hb ρ] at he
    simpa only [Term.subst_id] using he
  · intro h
    exact ⟨Term.var,h⟩

theorem reaches_erase (a b : Nat) :
    δ.Reaches a b ↔ (erase δ).Reaches a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ he ih => exact .tail ih he
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ he ih => exact .tail ih he

include c in
theorem admissible_erase {A : Symbol → Prop}
    (h : δ.Admissible (programme P) A) : (erase δ).Admissible P A := by
  refine ⟨?_,?_,h.disjoint,?_⟩
  · intro he
    have hh := congrArg List.length he
    rw [erase_length] at hh
    exact h.nonempty (List.length_eq_zero_iff.mp hh)
  · intro l hl
    obtain ⟨a,b,ha,hb,hA,hc⟩ := h.complementary l hl
    rw [literal_ground P c δ] at ha hb
    cases h₁ : (erase δ).literal P l.1 with
    | none => simp [h₁] at ha
    | some a' =>
      cases h₂ : (erase δ).literal P l.2 with
      | none => simp [h₂] at hb
      | some b' =>
        have hea : a'.subst (localSub c δ l.1.inst) = a := Option.some.inj (by simpa only [h₁,Option.map_some] using ha)
        have heb : b'.subst (localSub c δ l.2.inst) = b := Option.some.inj (by simpa only [h₂,Option.map_some] using hb)
        rw [← hea,← heb] at hc
        rw [← hea,Literal.subst_symbol] at hA
        exact ⟨a',b',rfl,rfl,hA,hc.of_subst⟩
  · intro n hn
    exact (reaches_erase δ 0 n).mp (h.connected n (by simpa using hn))

theorem admissible_lift {A : Symbol → Prop}
    (h : (erase δ).Admissible P A)
    (hs : Solves ((erase δ).equations P) (merged c δ)) :
    δ.Admissible (programme P) A := by
  refine ⟨?_,?_,h.disjoint,?_⟩
  · intro he
    apply h.nonempty
    simp [erase,he]
  · intro l hl
    obtain ⟨a,b,ha,hb,hA,hc⟩ := h.complementary l hl
    have he₁ : (erase δ).argument P l.1 = some (a.arg.rename (slot l.1.inst)) :=
      Interaction.argument_eq_some.mpr ⟨a,ha,rfl⟩
    have he₂ : (erase δ).argument P l.2 = some (b.arg.rename (slot l.2.inst)) :=
      Interaction.argument_eq_some.mpr ⟨b,hb,rfl⟩
    have he := hs _ (Interaction.mem_equations_of_mem_links (δ := erase δ) hl he₁ he₂)
    change (a.arg.rename (slot l.1.inst)).subst (merged c δ) =
      (b.arg.rename (slot l.2.inst)).subst (merged c δ) at he
    rw [Term.subst_rename,Term.subst_rename] at he
    simp only [merged_slot] at he
    refine ⟨a.subst (localSub c δ l.1.inst),b.subst (localSub c δ l.2.inst),?_,?_,hA,
      hc.1,hc.2.1,Term.var,Term.var,?_⟩
    · rw [literal_ground P c δ,ha]; rfl
    · rw [literal_ground P c δ,hb]; rfl
    · simpa only [Literal.subst_arg,Term.subst_id] using he
  · intro n hn
    exact (reaches_erase δ 0 n).mpr (h.connected n (by simpa using hn))

include c in
theorem complete_closed_iff {A : Symbol → Prop} :
    δ.Complete (programme P) A .closed ↔ (erase δ).Complete P A .closed := by
  constructor
  · intro h o a ha hA
    have he : δ.literal (programme P) o = some (a.subst (localSub c δ o.inst)) := by
      rw [literal_ground P c δ,ha]; rfl
    exact h o _ he hA
  · intro h o a ha hA
    rw [literal_ground P c δ] at ha
    cases he : (erase δ).literal P o with
    | none => simp [he] at ha
    | some b =>
      have hb : b.subst (localSub c δ o.inst) = a := Option.some.inj (by simpa only [he,Option.map_some] using ha)
      rw [← hb] at hA
      exact h o b he hA

theorem accepted_closed_iff {A : Symbol → Prop} :
    δ.Accepted (programme P) A .closed ↔
    (erase δ).Admissible P A ∧ Solves ((erase δ).equations P) (merged c δ) ∧
      (erase δ).Complete P A .closed := by
  constructor
  · intro h
    exact ⟨admissible_erase P c δ h.admissible,
      (ground_solvable_iff P c δ).mp h.solvable,(complete_closed_iff P c δ).mp h.complete⟩
  · rintro ⟨ha,hs,hc⟩
    exact ⟨admissible_lift P c δ ha hs,(ground_solvable_iff P c δ).mpr hs,
      (complete_closed_iff P c δ).mpr hc⟩

theorem resolvent_ground (μ : Nat → Term Symbol) :
    δ.resolventWith (programme P) μ = (erase δ).resolventWith P (merged c δ) := by
  unfold Interaction.resolventWith
  rw [unlinked_ground P δ]
  congr 1
  funext o
  rw [item_ground P c δ]
  cases h : (erase δ).item P o with
  | none => rfl
  | some x =>
    change some (((x.subst (localSub c δ o.inst)).rename (slot o.inst)).subst μ) =
      some ((x.rename (slot o.inst)).subst (merged c δ))
    congr 1
    have hg := ground_item_subst (localSub c δ o.inst) (local_ground c δ o.inst) x
    rw [show (x.subst (localSub c δ o.inst)).rename (slot o.inst) =
      x.subst (localSub c δ o.inst) from hg _,hg μ]
    rw [Item.rename,Item.subst_comp]
    simp only [Term.subst_var,merged_slot]

end GroundSemantics
end TranscendentalSyntax
