import TranscendentalSyntax.Terms.UnaryCounter

/-!
# Indexed local equations for unary counters

The local equation in the final theorem is deliberately stated in the
form used by CyclicWord.LocalSolves (#669), without importing that
unmerged development. No classification of interactions is repeated here.
-/

namespace TranscendentalSyntax
namespace UnaryCounter

universe u v
variable {Symbol : Type u} {ι : Type v}

/-- A term path can be read as indexed consecutive instances of the
actual input and output patterns. The states at positions zero and
length are retained separately. -/
theorem follows_iff_indexed (c : Symbol) (r : ι → Rule)
    (w : List ι) (x y : Term Symbol) :
    Follows c (w.map r) x y ↔
      ∃ q : Nat → Term Symbol, q 0 = x ∧ q w.length = y ∧
        ∀ j i, w[j]? = some i →
          ∃ σ : Nat → Term Symbol,
            (patterns c (r i)).1.subst σ = q j ∧
            (patterns c (r i)).2.subst σ = q (j + 1) := by
  induction w generalizing x y with
  | nil =>
    constructor
    · intro h
      change x = y at h
      subst y
      exact ⟨fun _ => x, rfl, rfl, by simp⟩
    · rintro ⟨q, h₀, hn, _⟩
      exact h₀.symm.trans hn
  | cons i w ih =>
    constructor
    · intro h
      change ∃ t : Term Symbol, x = wrap c (r i).pop t ∧
        Follows c (w.map r) (wrap c (r i).push t) y at h
      obtain ⟨t, hx, ht⟩ := h
      obtain ⟨q, h₀, hn, hs⟩ := (ih _ _).mp ht
      let q' : Nat → Term Symbol
        | 0 => x
        | j + 1 => q j
      refine ⟨q', rfl, ?_, ?_⟩
      · exact hn
      · intro j k hj
        cases j with
        | zero =>
          have he : i = k := by simpa using hj
          subst k
          exact (instantiated_iff c (r i) _ _).mpr ⟨t, hx, h₀⟩
        | succ j =>
          exact hs j k (by simpa using hj)
    · rintro ⟨q, h₀, hn, hs⟩
      obtain ⟨t, ht₀, ht₁⟩ :=
        (instantiated_iff c (r i) _ _).mp (hs 0 i rfl)
      change ∃ t : Term Symbol, x = wrap c (r i).pop t ∧
        Follows c (w.map r) (wrap c (r i).push t) y
      refine ⟨t, h₀.symm.trans ht₀, (ih _ _).mpr ?_⟩
      refine ⟨fun j => q (j + 1), ht₁, ?_, ?_⟩
      · exact hn
      · intro j k hj
        exact hs (j + 1) k (by simpa using hj)

/-- The exact local cyclic equations of an indexed nonempty unary-counter
word are solvable precisely when its signed charge vanishes. The
substitutions are per occurrence, not per source index. -/
theorem indexed_local_iff_charge_zero (c base : Symbol) (r : ι → Rule)
    (w : List ι) (hw : w ≠ []) :
    (∃ σ : Nat → Nat → Term Symbol,
      ∀ j < w.length, ∀ i k : ι,
        w[j]? = some i → w[(j + 1) % w.length]? = some k →
        (patterns c (r i)).2.subst (σ j) =
          (patterns c (r k)).1.subst (σ ((j + 1) % w.length))) ↔
      charge (w.map r) = 0 := by
  have hn : 0 < w.length := List.length_pos_iff.mpr hw
  constructor
  · rintro ⟨σ, hs⟩
    let inputAt (j : Nat) : Term Symbol :=
      match w[j]? with
      | none => .symbol base
      | some i => (patterns c (r i)).1.subst (σ j)
    let q (j : Nat) : Term Symbol := inputAt (j % w.length)
    have hclose : q w.length = q 0 := by
      simp [q]
    apply (closed_iff_charge_zero c base (w.map r)).mp
    refine ⟨q 0, (follows_iff_indexed c r w _ _).mpr
      ⟨q, rfl, hclose, ?_⟩⟩
    intro j i hi
    have hj : j < w.length := (List.getElem?_eq_some_iff.mp hi).1
    have hk' : (j + 1) % w.length < w.length := Nat.mod_lt _ hn
    let k := w[(j + 1) % w.length]
    have hk : w[(j + 1) % w.length]? = some k :=
      List.getElem?_eq_getElem hk'
    refine ⟨σ j, ?_, ?_⟩
    · simp [q, inputAt, Nat.mod_eq_of_lt hj, hi]
    · simpa only [q, inputAt, hk] using hs j hj i k hi hk
  · intro h
    classical
    obtain ⟨x, hx⟩ := (closed_iff_charge_zero c base (w.map r)).mpr h
    obtain ⟨q, h₀, hlast, hs⟩ := (follows_iff_indexed c r w x x).mp hx
    have hex : ∀ j : Nat, ∃ τ : Nat → Term Symbol, ∀ i : ι,
        w[j]? = some i →
          (patterns c (r i)).1.subst τ = q j ∧
          (patterns c (r i)).2.subst τ = q (j + 1) := by
      intro j
      cases hj : w[j]? with
      | none =>
        refine ⟨Term.var, ?_⟩
        intro i hi
        rw [hj] at hi
        cases hi
      | some i =>
        obtain ⟨τ, ha, hb⟩ := hs j i hj
        refine ⟨τ, ?_⟩
        intro k hk
        have he : k = i := Option.some.inj (hk.symm.trans hj)
        subst k
        exact ⟨ha, hb⟩
    let σ := fun j => Classical.choose (hex j)
    refine ⟨σ, ?_⟩
    intro j hj i k hi hk
    have hq : q (j + 1) = q ((j + 1) % w.length) := by
      by_cases ht : j + 1 < w.length
      · rw [Nat.mod_eq_of_lt ht]
      · have he : j + 1 = w.length := by omega
        rw [he, Nat.mod_self, hlast, h₀]
    exact ((Classical.choose_spec (hex j)) i hi).2.trans
      (hq.trans ((Classical.choose_spec (hex ((j + 1) % w.length))) k hk).1.symm)

end UnaryCounter
end TranscendentalSyntax
