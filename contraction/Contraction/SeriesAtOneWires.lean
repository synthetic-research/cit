import Contraction.SeriesAtOneTagged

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
  simp only [wireClause, List.mem_cons, List.mem_singleton, Item.literal.injEq] at ha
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
variable {ι : Type u} {δ : TranscendentalSyntax.Interaction ι}

/-- Abstract connected-star classification. If every edge goes
between a centre and a leaf, and a leaf has at most one neighbour,
a path out of a chosen centre never reaches another centre.
No assumptions about unification or weights are used. -/
theorem reaches_centre_or_leaf (centre : ℕ → Prop)
    (hcross : ∀ n m, δ.Adjacent n m → (centre n ∧ ¬ centre m) ∨
      (¬ centre n ∧ centre m))
    (hdegree : ∀ n m k, ¬ centre n → δ.Adjacent n m →
      δ.Adjacent n k → m = k)
    {c n : ℕ} (hc : centre c) (hr : δ.Reaches c n) :
    n = c ∨ (¬ centre n ∧ δ.Adjacent c n) := by
  induction hr with
  | refl => exact Or.inl rfl
  | @tail m k _ hm ih =>
    rcases ih with he | ⟨hn, hcn⟩
    · rw [he] at hm
      exact Or.inr ⟨(hcross c k hm).elim And.right
        (fun h => False.elim (h.1 hc)), hm⟩
    · exact Or.inl (hdegree m k c hn hm hcn.symm)

/-- A connected bipartite leaf graph has at most one centre. -/
theorem connected_unique_centre (centre : ℕ → Prop)
    (hcross : ∀ n m, δ.Adjacent n m → (centre n ∧ ¬ centre m) ∨
      (¬ centre n ∧ centre m))
    (hdegree : ∀ n m k, ¬ centre n → δ.Adjacent n m →
      δ.Adjacent n k → m = k)
    (hconn : ∀ n < δ.instances.length, δ.Reaches 0 n)
    {c n : ℕ} (hc : centre c) (hn : centre n)
    (hc' : c < δ.instances.length) (hn' : n < δ.instances.length) :
    n = c := by
  rcases reaches_centre_or_leaf centre hcross hdegree hc
    ((hconn c hc').symm.trans (hconn n hn')) with he | h
  · exact he
  · exact False.elim (h.1 hn)

end StarShape

end SeriesAtOne
end Contraction
