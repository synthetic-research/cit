import Contraction.SeriesAtOneTagged
import TranscendentalSyntax.Execution.Degree

/-!
# Identity wire families

The two occurrences of a wire share one variable. Only the literal
heads have tags; the variable and every term symbol are unchanged.
The identity law requires a further accepted-class bijection, not
just the fact that the wire programme is typed.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne
namespace Tagged

universe v
variable {Base : Type v}

/-- The input end has reversed sign, the output end original sign. -/
def wireClause (X : SignedInterface Base) (i j : ℕ) (b : {b // b ∈ X.ports}) :
    Clause (ℕ × Base) :=
  [.literal ⟨(X.sign b).flip, (i, b.1), .var 0⟩,
   .literal ⟨X.sign b, (j, b.1), .var 0⟩]

noncomputable def wireSeries (X : SignedInterface Base) (i j : ℕ) :
    SeriesAtOne (ℕ × Base) :=
  present (wireClause X i j) (fun _ => 1)

/-- Each wire is a well-typed source. -/
theorem wireClause_bound (X : SignedInterface Base) (i j : ℕ)
    (b : {b // b ∈ X.ports}) (a : Literal (ℕ × Base))
    (ha : Item.literal a ∈ wireClause X i j b) :
    SignedInterface.HomBound (X.tagged i) (X.tagged j) a.symbol a.sign := by
  apply (SignedInterface.tagged_homBound_iff X X i j a.symbol a.sign).2
  simp only [wireClause, List.mem_cons, List.not_mem_nil, or_false, Item.literal.injEq] at ha
  rcases ha with rfl | rfl
  · exact Or.inl ⟨rfl, b.2, rfl⟩
  · exact Or.inr ⟨rfl, b.2, rfl⟩

theorem wireSeries_bound (X : SignedInterface Base) (i j : ℕ) :
    SignedSupport (wireSeries X i j) (SignedInterface.HomBound (X.tagged i) (X.tagged j)) := by
  classical
  intro C hC a ha
  have hb : ∃ b : {b // b ∈ X.ports}, Configuration.mk (wireClause X i j b) = C := by
    by_contra hn
    apply hC
    unfold wireSeries present
    exact ENNReal.tsum_eq_zero.2 fun b => False.elim (hn ⟨b.1, b.2⟩)
  obtain ⟨b, hb⟩ := hb
  have hv := configuration_eq_iff_clauseVariant.1 ((mk_representative C).trans hb.symm)
  obtain ⟨d, hd, hs, ht⟩ := instanceOf_signed_symbol hv.1 ha
  have h := wireClause_bound X i j b d hd
  rw [hs, ht] at h
  exact h

noncomputable def wireProgram (X : SignedInterface Base) (i j : ℕ) :
    SignedInterface.Program (X.tagged i) (X.tagged j) :=
  ⟨wireSeries X i j, wireSeries_bound X i j⟩

/-- Candidate categorical identity. The identity equations are not
asserted by this definition. -/
noncomputable def identity (X : SignedInterface Base) : Arrow X X :=
  wireProgram X 0 1

/-- Each wire family transports exactly along a permutation of tags. -/
theorem portClause_wire (X : SignedInterface Base) (i j : ℕ)
    (p : Equiv.Perm ℕ) (b : {b // b ∈ X.ports}) :
    portClause (tagPerm p) (wireClause X i j b) =
      wireClause X (p i) (p j) b := rfl

theorem wireSeries_transport (X : SignedInterface Base) (i j : ℕ)
    (p : Equiv.Perm ℕ) :
    portSeries (tagPerm p) (wireSeries X i j) =
      wireSeries X (p i) (p j) := by
  unfold wireSeries
  rw [← present_port]
  have he : portClause (tagPerm p) ∘ wireClause X i j =
      wireClause X (p i) (p j) := funext (portClause_wire X i j p)
  rw [he]


/-- A wire selected at its input copy has exactly one eligible
position. The output copy is disjoint, irrespective of base names. -/
theorem wire_selected_input_position (X : SignedInterface Base) {i j : ℕ}
    (hij : i ≠ j) (b : {b // b ∈ X.ports}) {k : ℕ}
    {a : Literal (ℕ × Base)}
    (ha : (wireClause X i j b)[k]? = some (Item.literal a))
    (hs : a.symbol ∈ (X.tagged i).ports) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      change some (Item.literal ⟨X.sign b, (j, b.1), .var 0⟩) =
        some (Item.literal a) at ha
      have he := Item.literal.inj (Option.some.inj ha)
      rw [← he] at hs
      exact False.elim (hij (((SignedInterface.mem_tagged_ports X i (j, b.1)).1 hs).1.symm))
    | succ k =>
      change none = some (Item.literal a) at ha
      cases ha

/-- Symmetrically a wire selected at its output copy has only
position 1 eligible. -/
theorem wire_selected_output_position (X : SignedInterface Base) {i j : ℕ}
    (hij : i ≠ j) (b : {b // b ∈ X.ports}) {k : ℕ}
    {a : Literal (ℕ × Base)}
    (ha : (wireClause X i j b)[k]? = some (Item.literal a))
    (hs : a.symbol ∈ (X.tagged j).ports) : k = 1 := by
  cases k with
  | zero =>
    change some (Item.literal ⟨(X.sign b).flip, (i, b.1), .var 0⟩) =
      some (Item.literal a) at ha
    have he := Item.literal.inj (Option.some.inj ha)
    rw [← he] at hs
    exact False.elim (hij ((SignedInterface.mem_tagged_ports X j (i, b.1)).1 hs).1)
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      change none = some (Item.literal a) at ha
      cases ha

end Tagged

section StarShape

universe u
variable {ι : Type u} {κ : Type u} {Symbol : Type v}

/-- A centre instance comes from the ordinary source family. -/
def IsCentre (δ : TranscendentalSyntax.Interaction (ι ⊕ κ)) (n : ℕ) : Prop :=
  ∃ i : ι, δ.instances[n]? = some (.inl i)

/-- A leaf source cannot link to another leaf, and a centre cannot
link to another centre. The assumptions refer to literal
complementarity only; no term-level rigidity is required. -/
theorem leafCut_crossing (P : ι → Clause Symbol) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) {δ : TranscendentalSyntax.Interaction (ι ⊕ κ)}
    (h : δ.Admissible (Sum.elim P Q) A)
    (hP : ∀ i j a b, Item.literal a ∈ P i → Item.literal b ∈ P j →
      A a.symbol → ¬ a.Complementary b)
    (hQ : ∀ i j a b, Item.literal a ∈ Q i → Item.literal b ∈ Q j →
      A a.symbol → ¬ a.Complementary b) :
    ∀ l ∈ δ.links, (IsCentre δ l.1.inst ∧ ¬ IsCentre δ l.2.inst) ∨
      (IsCentre δ l.2.inst ∧ ¬ IsCentre δ l.1.inst) := by
  intro l hl
  obtain ⟨a, b, ha, hb, hs, hab⟩ := h.complementary l hl
  obtain ⟨i, hi, hai⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
  obtain ⟨j, hj, hbj⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hb)
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact False.elim (hP i j a b (List.mem_of_getElem? hai)
        (List.mem_of_getElem? hbj) hs hab)
    | inr j =>
      exact Or.inl ⟨⟨i, hi⟩, by
        rintro ⟨k, hk⟩
        rw [hj] at hk
        cases hk⟩
  | inr i =>
    cases j with
    | inl j =>
      exact Or.inr ⟨⟨j, hj⟩, by
        rintro ⟨k, hk⟩
        rw [hi] at hk
        cases hk⟩
    | inr j =>
      exact False.elim (hQ i j a b (List.mem_of_getElem? hai)
        (List.mem_of_getElem? hbj) hs hab)

/-- All link ends of a leaf lie at its single selected position. -/
theorem leafCut_degree (P : ι → Clause Symbol) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (k : ℕ) {δ : TranscendentalSyntax.Interaction (ι ⊕ κ)}
    (h : δ.Admissible (Sum.elim P Q) A)
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k) :
    ∀ n, ¬ IsCentre δ n → δ.degree n ≤ 1 := by
  intro n hn
  apply Interaction.degree_le_one_of_eq h.disjoint (o₀ := ⟨n, k⟩)
  intro o ho hon
  obtain ⟨a, ha, hs, _⟩ := h.hasPartner_of_mem_endpoints ho
  obtain ⟨j, hj, hp⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
  cases j with
  | inl j => exact False.elim (hn ⟨j, hon ▸ hj⟩)
  | inr j =>
    have he := hpos j o.pos a hp hs
    cases o
    simp_all

/-- Full closure forces every leaf instance to have an incident
link. If all edges cross the two families, there must be a centre. -/
theorem leafCut_has_centre (P : ι → Clause Symbol) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) {δ : TranscendentalSyntax.Interaction (ι ⊕ κ)}
    (h : δ.Accepted (Sum.elim P Q) A .closed)
    (hcross : ∀ l ∈ δ.links, (IsCentre δ l.1.inst ∧ ¬ IsCentre δ l.2.inst) ∨
      (IsCentre δ l.2.inst ∧ ¬ IsCentre δ l.1.inst))
    (hrequired : ∀ j, ∃ p a, (Q j)[p]? = some (Item.literal a) ∧ A a.symbol) :
    ∃ n, n < δ.instances.length ∧ IsCentre δ n := by
  have hlen := List.length_pos_iff.2 h.admissible.nonempty
  let i := δ.instances[0]'hlen
  have hi : δ.instances[0]? = some i := List.getElem?_eq_some_iff.2 ⟨hlen, rfl⟩
  cases he : i with
  | inl j => exact ⟨0, hlen, j, hi.trans (congrArg some he)⟩
  | inr j =>
    obtain ⟨p, a, hp, hs⟩ := hrequired j
    have ho : δ.literal (Sum.elim P Q) ⟨0, p⟩ = some a :=
      Interaction.literal_eq_some.2 (Interaction.item_eq_some.2
        ⟨.inr j, hi.trans (congrArg some he), hp⟩)
    obtain ⟨l, hl, _⟩ := Interaction.mem_endpoints.1 (h.complete _ _ ho hs)
    rcases hcross l hl with ⟨hc, _⟩ | ⟨hc, _⟩
    · exact ⟨l.1.inst, h.admissible.inst_lt_of_mem_endpoints
        (Interaction.mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩), hc⟩
    · exact ⟨l.2.inst, h.admissible.inst_lt_of_mem_endpoints
        (Interaction.mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩), hc⟩

/-- Every accepted interaction under the leaf-cut hypotheses
has exactly one ordinary source instance, and all other instances
are adjacent leaves. This is the core degree theorem applied to
actual native closed executions. -/
theorem leafCut_star (P : ι → Clause Symbol) (Q : κ → Clause Symbol)
    (A : Symbol → Prop) (k : ℕ) {δ : TranscendentalSyntax.Interaction (ι ⊕ κ)}
    (h : δ.Accepted (Sum.elim P Q) A .closed)
    (hP : ∀ i j a b, Item.literal a ∈ P i → Item.literal b ∈ P j →
      A a.symbol → ¬ a.Complementary b)
    (hQ : ∀ i j a b, Item.literal a ∈ Q i → Item.literal b ∈ Q j →
      A a.symbol → ¬ a.Complementary b)
    (hpos : ∀ j p a, (Q j)[p]? = some (Item.literal a) → A a.symbol → p = k)
    (hrequired : ∀ j, ∃ p a, (Q j)[p]? = some (Item.literal a) ∧ A a.symbol) :
    ∃ c, c < δ.instances.length ∧ IsCentre δ c ∧
      ∀ n < δ.instances.length, n = c ∨ (¬ IsCentre δ n ∧ δ.Adjacent c n) := by
  have hcross := leafCut_crossing P Q A h.admissible hP hQ
  have hdeg := leafCut_degree P Q A k h.admissible hpos
  obtain ⟨c, hc, hcentre⟩ := leafCut_has_centre P Q A h hcross hrequired
  exact ⟨c, hc, hcentre, fun n hn =>
    Interaction.reaches_of_centre hcross hdeg hcentre
      ((h.admissible.connected c hc).symm.trans (h.admissible.connected n hn))⟩

end StarShape

end SeriesAtOne
end Contraction
