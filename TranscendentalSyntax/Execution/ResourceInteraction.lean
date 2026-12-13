import TranscendentalSyntax.Execution.DirectedChain
import TranscendentalSyntax.Execution.Degree

/-!
# Directed paths and cycles in the actual interaction carrier

Use a canonical negative/positive two-literal presentation. The
matching itself is the existing Interaction.Linked, not a replacement
graph or a new execution operation.
-/

namespace TranscendentalSyntax
namespace ResourceInteraction

universe u v
variable {ι : Type u} {Symbol : Type v}

structure Flow (Symbol : Type v) where
  input : Symbol
  output : Symbol
  left : Term Symbol
  right : Term Symbol

def Flow.clause (f : Flow Symbol) : Clause Symbol :=
  [.literal ⟨.neg,f.input,f.left⟩, .literal ⟨.pos,f.output,f.right⟩]

def programme (F : ι → Flow Symbol) : ι → Clause Symbol :=
  fun i => (F i).clause

def neg (n : Nat) : Occurrence := ⟨n,0⟩
def pos (n : Nat) : Occurrence := ⟨n,1⟩

def Edge (δ : Interaction ι) (a b : Nat) : Prop :=
  δ.Linked (pos a) (neg b)

variable {F : ι → Flow Symbol} {δ : Interaction ι} {A : Symbol → Prop}

theorem literal_shape {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal (programme F) o = some a) :
    (o.pos = 0 ∧ a.sign = .neg) ∨ (o.pos = 1 ∧ a.sign = .pos) := by
  obtain ⟨i,_,hk⟩ := Interaction.item_eq_some.mp (Interaction.literal_eq_some.mp h)
  rcases o with ⟨n,k⟩
  rcases k with _ | _ | k
  · simp [programme,Flow.clause] at hk
    exact Or.inl ⟨rfl,by rw [← hk]⟩
  · simp [programme,Flow.clause] at hk
    exact Or.inr ⟨rfl,by rw [← hk]⟩
  · simp [programme,Flow.clause] at hk

/-- Each existing link has one positive and one negative end. -/
private theorem eq_neg {o : Occurrence} (h : o.pos = 0) : o = neg o.inst := by
  cases o
  simp_all [neg]

private theorem eq_pos {o : Occurrence} (h : o.pos = 1) : o = pos o.inst := by
  cases o
  simp_all [pos]

theorem link_shape (h : δ.Admissible (programme F) A) {l : Link} (hl : l ∈ δ.links) :
    (l.1 = pos l.1.inst ∧ l.2 = neg l.2.inst) ∨
      (l.1 = neg l.1.inst ∧ l.2 = pos l.2.inst) := by
  obtain ⟨a,b,ha,hb,_,hc⟩ := h.complementary l hl
  rcases literal_shape ha with ⟨ha₁,ha₂⟩ | ⟨ha₁,ha₂⟩ <;>
    rcases literal_shape hb with ⟨hb₁,hb₂⟩ | ⟨hb₁,hb₂⟩
  · exact False.elim (hc.1 (ha₂.trans hb₂.symm))
  · right
    exact ⟨eq_neg ha₁,eq_pos hb₁⟩
  · left
    exact ⟨eq_pos ha₁,eq_neg hb₁⟩
  · exact False.elim (hc.1 (ha₂.trans hb₂.symm))

theorem linked_unique (h : δ.endpoints.Nodup) {o p q : Occurrence}
    (hp : δ.Linked o p) (hq : δ.Linked o q) : p = q := by
  have hne := (Interaction.endpoints_nodup_iff.mp h).1
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have he := Interaction.link_eq_of_mem h hp hq (o := o) (Or.inl rfl) (Or.inl rfl)
    exact congrArg Prod.snd he
  · have he := Interaction.link_eq_of_mem h hp hq (o := o) (Or.inl rfl) (Or.inr rfl)
    exact False.elim (hne _ hp ((congrArg Prod.snd he).symm))
  · have he := Interaction.link_eq_of_mem h hp hq (o := o) (Or.inr rfl) (Or.inl rfl)
    exact False.elim (hne _ hp (congrArg Prod.fst he))
  · have he := Interaction.link_eq_of_mem h hp hq (o := o) (Or.inr rfl) (Or.inr rfl)
    exact congrArg Prod.fst he

theorem edge_out (h : δ.endpoints.Nodup) {a b c : Nat}
    (hb : Edge δ a b) (hc : Edge δ a c) : b = c :=
  congrArg Occurrence.inst (linked_unique h hb hc)

theorem edge_in (h : δ.endpoints.Nodup) {a b c : Nat}
    (ha : Edge δ a c) (hb : Edge δ b c) : a = b :=
  congrArg Occurrence.inst (linked_unique h (Interaction.Linked.symm ha) (Interaction.Linked.symm hb))

theorem edge_bound (h : δ.Admissible (programme F) A) {a b : Nat}
    (he : Edge δ a b) : a < δ.instances.length ∧ b < δ.instances.length :=
  ⟨h.inst_lt_of_mem_endpoints (Interaction.Linked.left_mem_endpoints he),
    h.inst_lt_of_mem_endpoints (Interaction.Linked.right_mem_endpoints he)⟩

theorem adjacent_edges (h : δ.Admissible (programme F) A) {a b : Nat}
    (he : δ.Adjacent a b) : Edge δ a b ∨ Edge δ b a := by
  obtain ⟨l,hl,he⟩ := he
  obtain hs | hs := link_shape h hl
  · have hlink : Edge δ l.1.inst l.2.inst := Or.inl (by rwa [← hs.1,← hs.2])
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl (by simpa only [h₁,h₂] using hlink)
    · exact Or.inr (by simpa only [h₁,h₂] using hlink)
  · have hlink : Edge δ l.2.inst l.1.inst := Or.inr (by rwa [← hs.1,← hs.2])
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inr (by simpa only [h₁,h₂] using hlink)
    · exact Or.inl (by simpa only [h₁,h₂] using hlink)

/-- A chain ordering covering exactly the existing instances. All
directed edges are consecutive or the optional closing edge. -/
def Order (δ : Interaction ι) (d : Nat) (x : Nat → Nat) : Prop :=
  DirectedChain.Simple (Edge δ) δ.instances.length d x ∧
  (∀ v < δ.instances.length, DirectedChain.Inside d x v) ∧
  (∀ i ≤ d, ∀ j ≤ d, Edge δ (x i) (x j) →
    (i < d ∧ j = i+1) ∨ (i = d ∧ j = 0))

theorem order_exists (h : δ.Admissible (programme F) A) :
    ∃ d x, Order δ d x := by
  obtain ⟨d,x,hx,ho,hi,he⟩ := DirectedChain.maximal_chain (Edge δ)
    δ.instances.length h.length_pos (fun _ _ => edge_bound h)
    (fun _ _ _ => edge_out h.disjoint) (fun _ _ _ => edge_in h.disjoint)
  refine ⟨d,x,hx,?_,he⟩
  intro v hv
  have hstart : DirectedChain.Inside d x (x 0) := ⟨0,Nat.zero_le _,rfl⟩
  have hr : δ.Reaches (x 0) v :=
    (h.connected _ (hx.1 0 (Nat.zero_le _))).symm.trans (h.connected v hv)
  induction hr with
  | refl => exact hstart
  | tail _ hadj ih =>
    rcases adjacent_edges h hadj with he | he
    · exact ho _ _ he (ih (edge_bound h he).1)
    · exact hi _ _ he (ih (edge_bound h he).2)

/-- No incoming edge except possibly the closing edge at the start. -/
theorem start_incoming {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) {v : Nat} (he : Edge δ v (x 0)) :
    v = x d := by
  obtain ⟨i,hi,hv⟩ := h.2.1 v (edge_bound ha he).1
  rw [← hv] at he
  rcases h.2.2 i hi 0 (Nat.zero_le _) he with he' | he'
  · omega
  · rw [← hv,he'.1]

/-- No outgoing edge except possibly the closing edge at the end. -/
theorem end_outgoing {d : Nat} {x : Nat → Nat} (h : Order δ d x)
    (ha : δ.Admissible (programme F) A) {v : Nat} (he : Edge δ (x d) v) :
    v = x 0 := by
  obtain ⟨i,hi,hv⟩ := h.2.1 v (edge_bound ha he).2
  rw [← hv] at he
  rcases h.2.2 d (Nat.le_refl _) i hi he with he' | he'
  · omega
  · rw [← hv,he'.2]

end ResourceInteraction
end TranscendentalSyntax
