import Mathlib.Data.List.Perm.Subperm
import TranscendentalSyntax.Terms.Size
import TranscendentalSyntax.Terms.Unification.FiniteUnification

/-!
# The height of a principal unifier

Being placed in Paper IV (Resources) Section 7.9 ("Two positions per index"), in the proofs of
Proposition "Route flows"(1) (RES-130) and of Theorem "Shift-graded clauses" (RES-139): "a
unification of two terms of sizes at most `m` has a value of height less than `2m`". The size of
a term is its number of nodes and its height counts pairs (Definition 2.2, RES-003, of Paper IV
at main 1bc4e5e9): the core's `nodes` and `ProtectedFork.height`. The placed proof reads the
bound off the cells of Lemma 7.1 "Clashes and cycles" (RES-071): at most `2m` nodes, so at most
`2m` cells and no cycle among them. This module proves it from principality alone, for any
finite system of equations, with a bound in pairs:

* **The pairs of a value are values of pairs** (`pair_value_of_node`, `pair_subterm_value`).
  Under a principal unifier `μ` of a system, every pair that is a subterm of the value `w[μ]` of
  a node `w` (a subterm of a side, `Node`) is the value of a node that is a pair. Otherwise,
  cutting that pair out of the values of `μ` (`cut`) gives another unifier
  (`subst_cut`), which is not an instance of `μ`.
* **Height** (`height_le_systemPairs`): the pairs along a longest branch of `w[μ]` (`spine`)
  are different values of pairs of the system, so `w[μ]` has height at most the number of
  pairs of the system, counted at each of their places (`systemPairs`).
* **One equation** (`height_closing_le`, `height_closing_lt`): under a principal unifier of
  `u ≐ u'`, the common value has height at most the number of pairs of `u` and `u'`. A term of
  `n` nodes has `(n - 1) / 2` pairs (`nodes_eq_pairs`), so when `u` and `u'` have at most `m`
  nodes each, the height is less than `m`, half the placed bound `2m`
  (`height_closing_lt_two_mul`).
* **Heights under renamings and ground values** (`height_le_pairs`, `length_pairNodes_subst_var`,
  `height_subst_symbol`, `absent_subst_symbol`): a term has height at most its number of pairs,
  which a renaming keeps; sending every variable to one symbol keeps the height and leaves no
  variable. The proof of "Route flows"(1) uses them to make a principal unifier ground.
* **Nodes and pairs below a height** (`nodes_add_one_le_pow`, `length_pairNodes_lt_pow`): a term
  of height `H` has at most `2^(H+1) - 1` nodes, the first half of the appendix Lemma "Room below
  a height" of Theorem "Largest residuals", and fewer than `2^H` pairs.

Uses, from the core: `Term` with `subst`, `subst_var`, `subst_pair`, `pair.inj`, `Absent`;
`FiniteUnification.Equation`, `Solves`, `Principal`; `ResourceOverlay.nodes`;
`ProtectedFork.height`. From Lean's library and Mathlib: `List.Nodup.subperm`,
`List.Subperm.length_le`, `Nat.pow_le_pow_right`, `Nat.pow_succ`.
-/

namespace Contraction
namespace Unifiers

open TranscendentalSyntax FiniteUnification ProtectedFork ResourceOverlay

universe u
variable {Symbol : Type u}

/-! ## Subterms and pairs -/

/-- `s` is a **subterm** of `t`: `t` itself, or a subterm of one of its children. -/
def Subterm (s : Term Symbol) : Term Symbol → Prop
  | .var x => s = .var x
  | .symbol c => s = .symbol c
  | .pair a b => s = .pair a b ∨ Subterm s a ∨ Subterm s b

theorem Subterm.refl : ∀ t : Term Symbol, Subterm t t
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair _ _ => Or.inl rfl

theorem Subterm.trans {r s : Term Symbol} (hrs : Subterm r s) :
    ∀ {t : Term Symbol}, Subterm s t → Subterm r t
  | .var _, h => by subst h; exact hrs
  | .symbol _, h => by subst h; exact hrs
  | .pair _ _, h => by
    rcases h with rfl | h | h
    · exact hrs
    · exact Or.inr (Or.inl (Subterm.trans hrs h))
    · exact Or.inr (Or.inr (Subterm.trans hrs h))

theorem subterm_left (a b : Term Symbol) : Subterm a (.pair a b) :=
  Or.inr (Or.inl (Subterm.refl a))

theorem subterm_right (a b : Term Symbol) : Subterm b (.pair a b) :=
  Or.inr (Or.inr (Subterm.refl b))

/-- A subterm has at most the nodes of the term. -/
theorem nodes_le_of_subterm {s : Term Symbol} : ∀ {t : Term Symbol}, Subterm s t → nodes s ≤ nodes t
  | .var _, h => by subst h; exact Nat.le_refl _
  | .symbol _, h => by subst h; exact Nat.le_refl _
  | .pair a b, h => by
    rcases h with rfl | h | h
    · exact Nat.le_refl _
    · have := nodes_le_of_subterm h
      simp only [nodes]
      omega
    · have := nodes_le_of_subterm h
      simp only [nodes]
      omega

/-- A term **is a pair**. -/
def IsPair : Term Symbol → Prop
  | .pair _ _ => True
  | _ => False

/-- **The pairs of a term**, one for each place: its subterms that are pairs. -/
def pairNodes : Term Symbol → List (Term Symbol)
  | .pair a b => .pair a b :: (pairNodes a ++ pairNodes b)
  | _ => []

theorem mem_pairNodes {s : Term Symbol} (hs : IsPair s) :
    ∀ {t : Term Symbol}, Subterm s t → s ∈ pairNodes t
  | .var _, h => by subst h; exact hs.elim
  | .symbol _, h => by subst h; exact hs.elim
  | .pair _ _, h => by
    rcases h with rfl | h | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_pairNodes hs h))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_pairNodes hs h))

/-- **A term has one more leaf than pairs**: `n` nodes are `(n - 1) / 2` pairs. -/
theorem nodes_eq_pairs : ∀ t : Term Symbol, nodes t = 2 * (pairNodes t).length + 1
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair a b => by
    simp only [nodes, pairNodes, List.length_cons, List.length_append, nodes_eq_pairs a,
      nodes_eq_pairs b]
    omega

/-! ## The spine of a term -/

/-- **The spine** of a term: the pairs along a longest branch from its root. -/
def spine : Term Symbol → List (Term Symbol)
  | .pair a b => .pair a b :: (if height b ≤ height a then spine a else spine b)
  | _ => []

theorem height_pair (a b : Term Symbol) :
    height (.pair a b) = 1 + max (height a) (height b) :=
  rfl

theorem length_spine : ∀ t : Term Symbol, (spine t).length = height t
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair a b => by
    simp only [spine, List.length_cons, height_pair]
    split
    · rw [length_spine a, Nat.max_eq_left (by assumption)]
      omega
    · rw [length_spine b, Nat.max_eq_right (by omega)]
      omega

theorem subterm_of_mem_spine : ∀ {t s : Term Symbol}, s ∈ spine t → Subterm s t ∧ IsPair s
  | .var _, _, h => by simp [spine] at h
  | .symbol _, _, h => by simp [spine] at h
  | .pair a b, s, h => by
    simp only [spine] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Subterm.refl _, trivial⟩
    · split at h
      · obtain ⟨h₁, h₂⟩ := subterm_of_mem_spine h
        exact ⟨h₁.trans (subterm_left a b), h₂⟩
      · obtain ⟨h₁, h₂⟩ := subterm_of_mem_spine h
        exact ⟨h₁.trans (subterm_right a b), h₂⟩

/-- The pairs of the spine are different: each is a proper subterm of the one before. -/
theorem nodup_spine : ∀ t : Term Symbol, (spine t).Nodup
  | .var _ => List.nodup_nil
  | .symbol _ => List.nodup_nil
  | .pair a b => by
    simp only [spine]
    refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
    · split at h
      · have := nodes_le_of_subterm (subterm_of_mem_spine h).1
        simp only [nodes] at this
        omega
      · have := nodes_le_of_subterm (subterm_of_mem_spine h).1
        simp only [nodes] at this
        omega
    · split
      · exact nodup_spine a
      · exact nodup_spine b

/-! ## The pairs of the values of a principal unifier -/

/-- A **node** of a system of equations: a subterm of one of its sides. -/
def Node (eqs : List (Equation Symbol)) (w : Term Symbol) : Prop :=
  ∃ e ∈ eqs, Subterm w e.1 ∨ Subterm w e.2

theorem Node.of_subterm {eqs : List (Equation Symbol)} {w w' : Term Symbol} (hw : Node eqs w)
    (h : Subterm w' w) : Node eqs w' := by
  obtain ⟨e, he, h₁ | h₂⟩ := hw
  · exact ⟨e, he, Or.inl (h.trans h₁)⟩
  · exact ⟨e, he, Or.inr (h.trans h₂)⟩

open scoped Classical in
/-- **Cutting the pair `T` out of a term**: each occurrence of `T` that lies in no larger one
becomes the variable `0`. -/
noncomputable def cut (T : Term Symbol) : Term Symbol → Term Symbol
  | .var x => .var x
  | .symbol c => .symbol c
  | .pair a b => if Term.pair a b = T then .var 0 else .pair (cut T a) (cut T b)

theorem cut_self (a b : Term Symbol) : cut (.pair a b) (.pair a b) = .var 0 := by
  simp [cut]

theorem cut_pair_of_ne {T a b : Term Symbol} (h : Term.pair a b ≠ T) :
    cut T (.pair a b) = .pair (cut T a) (cut T b) := by
  simp [cut, h]

/-- Cutting `T` out of the values of `μ` commutes with substituting into a term none of whose
pairs takes the value `T`. -/
theorem subst_cut {μ : Nat → Term Symbol} {T : Term Symbol} :
    ∀ t : Term Symbol, (∀ s, Subterm s t → IsPair s → s.subst μ ≠ T) →
      t.subst (fun x => cut T (μ x)) = cut T (t.subst μ)
  | .var _, _ => rfl
  | .symbol _, _ => rfl
  | .pair a b, h => by
    have ha := subst_cut a fun s hs hp => h s (hs.trans (subterm_left a b)) hp
    have hb := subst_cut b fun s hs hp => h s (hs.trans (subterm_right a b)) hp
    have hne : Term.pair (a.subst μ) (b.subst μ) ≠ T := h _ (Subterm.refl _) trivial
    rw [Term.subst_pair, Term.subst_pair, cut_pair_of_ne hne, ha, hb]

/-- **A value that is a pair is the value of a pair.** Under a principal unifier `μ` of a system
of equations, if the value of a node is a pair, it is the value of a node that is a pair:
otherwise cutting it out of the values of `μ` gives a unifier that is not an instance of `μ`. -/
theorem pair_value_of_node {eqs : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (hμ : Principal eqs μ) {w : Term Symbol} (hw : Node eqs w) {a b : Term Symbol}
    (h : w.subst μ = .pair a b) :
    ∃ w', Node eqs w' ∧ IsPair w' ∧ w'.subst μ = .pair a b := by
  by_contra hn'
  have hn : ∀ w', Node eqs w' → IsPair w' → w'.subst μ ≠ .pair a b :=
    fun w' h₁ h₂ h₃ => hn' ⟨w', h₁, h₂, h₃⟩
  have hν : Solves eqs fun x => cut (.pair a b) (μ x) := by
    intro e he
    rw [subst_cut e.1 fun s hs hp => hn s ⟨e, he, Or.inl hs⟩ hp,
      subst_cut e.2 fun s hs hp => hn s ⟨e, he, Or.inr hs⟩ hp, hμ.1 e he]
  obtain ⟨θ, hθ⟩ := hμ.2 _ hν
  rcases w with x | c | ⟨w₁, w₂⟩
  · have h' := hθ x
    rw [Term.subst_var] at h
    dsimp only at h'
    rw [h, cut_self, Term.subst_pair] at h'
    cases h'
  · rw [Term.subst_symbol] at h
    cases h
  · exact hn _ hw trivial h

/-- **The pairs of the values are values of pairs.** Under a principal unifier `μ`, every pair
that is a subterm of the value of a node is the value of a node that is a pair. -/
theorem pair_subterm_value {eqs : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (hμ : Principal eqs μ) :
    ∀ s : Term Symbol, (∃ w, Node eqs w ∧ w.subst μ = s) →
      ∀ τ, Subterm τ s → IsPair τ → ∃ w', Node eqs w' ∧ IsPair w' ∧ w'.subst μ = τ
  | .var _, _, _, h, hp => by subst h; exact hp.elim
  | .symbol _, _, _, h, hp => by subst h; exact hp.elim
  | .pair a b, ⟨w, hw, hws⟩, τ, h, hp => by
    obtain ⟨w', hw', hp', hw's⟩ := pair_value_of_node hμ hw hws
    rcases h with rfl | h | h
    · exact ⟨w', hw', hp', hw's⟩
    · rcases w' with _ | _ | ⟨w₁, w₂⟩
      · exact hp'.elim
      · exact hp'.elim
      · rw [Term.subst_pair] at hw's
        exact pair_subterm_value hμ a
          ⟨w₁, hw'.of_subterm (subterm_left w₁ w₂), (Term.pair.inj hw's).1⟩ τ h hp
    · rcases w' with _ | _ | ⟨w₁, w₂⟩
      · exact hp'.elim
      · exact hp'.elim
      · rw [Term.subst_pair] at hw's
        exact pair_subterm_value hμ b
          ⟨w₂, hw'.of_subterm (subterm_right w₁ w₂), (Term.pair.inj hw's).2⟩ τ h hp

/-! ## The height of a principal unifier -/

/-- **The pairs of a system of equations**, one for each place of each side. -/
def systemPairs (eqs : List (Equation Symbol)) : List (Term Symbol) :=
  eqs.flatMap fun e => pairNodes e.1 ++ pairNodes e.2

theorem mem_systemPairs {eqs : List (Equation Symbol)} {w : Term Symbol} (hw : Node eqs w)
    (hp : IsPair w) : w ∈ systemPairs eqs := by
  obtain ⟨e, he, h | h⟩ := hw
  · exact List.mem_flatMap.mpr ⟨e, he, List.mem_append_left _ (mem_pairNodes hp h)⟩
  · exact List.mem_flatMap.mpr ⟨e, he, List.mem_append_right _ (mem_pairNodes hp h)⟩

/-- **The height of a principal unifier.** Under a principal unifier of a system of equations,
the value of every node has height at most the number of pairs of the system: the pairs along a
longest branch of the value are different values of pairs of the system. -/
theorem height_le_systemPairs {eqs : List (Equation Symbol)} {μ : Nat → Term Symbol}
    (hμ : Principal eqs μ) {w : Term Symbol} (hw : Node eqs w) :
    height (w.subst μ) ≤ (systemPairs eqs).length := by
  have hsub : spine (w.subst μ) ⊆ (systemPairs eqs).map (·.subst μ) := by
    intro τ hτ
    obtain ⟨hs, hp⟩ := subterm_of_mem_spine hτ
    obtain ⟨w', hw', hp', rfl⟩ := pair_subterm_value hμ _ ⟨w, hw, rfl⟩ τ hs hp
    exact List.mem_map_of_mem (mem_systemPairs hw' hp')
  have h := ((nodup_spine _).subperm hsub).length_le
  rw [length_spine, List.length_map] at h
  exact h

/-- **The common value of one equation** (being placed in Paper IV Section 7.9, proof of
Proposition "Route flows"(1), RES-130). Under a principal unifier of `u ≐ u'`, the common value
has height at most the number of pairs of `u` and `u'`. -/
theorem height_closing_le {u u' : Term Symbol} {μ : Nat → Term Symbol}
    (hμ : Principal [(u, u')] μ) :
    height (u.subst μ) ≤ (pairNodes u).length + (pairNodes u').length := by
  have h := height_le_systemPairs hμ ⟨(u, u'), List.mem_singleton_self _, Or.inl (Subterm.refl u)⟩
  simpa [systemPairs] using h

/-- **A unification of two terms of sizes at most `m` has a value of height less than `m`**
(being placed in Paper IV Section 7.9, proof of Proposition "Route flows"(1), RES-130, with the
bound `2m`): the size of a term is its number of nodes. -/
theorem height_closing_lt {u u' : Term Symbol} {μ : Nat → Term Symbol}
    (hμ : Principal [(u, u')] μ) {m : Nat} (hu : nodes u ≤ m) (hu' : nodes u' ≤ m) :
    height (u.subst μ) < m := by
  have h := height_closing_le hμ
  rw [nodes_eq_pairs] at hu hu'
  omega

/-- **A unification of two terms of sizes at most `m` has a value of height less than `2m`**, as
placed (Paper IV Section 7.9, proof of Proposition "Route flows"(1), RES-130). -/
theorem height_closing_lt_two_mul {u u' : Term Symbol} {μ : Nat → Term Symbol}
    (hμ : Principal [(u, u')] μ) {m : Nat} (hu : nodes u ≤ m) (hu' : nodes u' ≤ m) :
    height (u.subst μ) < 2 * m := by
  have := height_closing_lt hμ hu hu'
  omega

/-! ## Heights under renamings and ground values -/

/-- **A term is no higher than its number of pairs.** -/
theorem height_le_pairs : ∀ t : Term Symbol, height t ≤ (pairNodes t).length
  | .var _ => Nat.le_refl _
  | .symbol _ => Nat.le_refl _
  | .pair a b => by
    have ha := height_le_pairs a
    have hb := height_le_pairs b
    have hm : max (height a) (height b) ≤ (pairNodes a).length + (pairNodes b).length :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    simp only [height_pair, pairNodes, List.length_cons, List.length_append]
    omega

/-- Renaming the variables of a term keeps the number of its pairs. -/
theorem length_pairNodes_subst_var (f : Nat → Nat) :
    ∀ t : Term Symbol, (pairNodes (t.subst fun x => .var (f x))).length = (pairNodes t).length
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair a b => by
    simp only [Term.subst_pair, pairNodes, List.length_cons, List.length_append,
      length_pairNodes_subst_var f a, length_pairNodes_subst_var f b]

/-- Sending every variable to a symbol keeps the height. -/
theorem height_subst_symbol (c : Symbol) :
    ∀ t : Term Symbol, height (t.subst fun _ => .symbol c) = height t
  | .var _ => rfl
  | .symbol _ => rfl
  | .pair a b => by
    simp only [Term.subst_pair, height_pair, height_subst_symbol c a, height_subst_symbol c b]

/-- Sending every variable to a symbol leaves no variable: the value is ground. -/
theorem absent_subst_symbol (c : Symbol) (y : Nat) :
    ∀ t : Term Symbol, Term.Absent y (t.subst fun _ => .symbol c)
  | .var _ => trivial
  | .symbol _ => trivial
  | .pair a b => by
    rw [Term.subst_pair]
    exact ⟨absent_subst_symbol c y a, absent_subst_symbol c y b⟩

/-- The first half of the appendix Lemma "Room below a height": a term of height at most `H` has
at most `2^(H+1) - 1` nodes. -/
theorem nodes_add_one_le_pow (t : Term Symbol) : nodes t + 1 ≤ 2 ^ (height t + 1) := by
  induction t with
  | var _ => simp [nodes, height]
  | symbol _ => simp [nodes, height]
  | pair a b iha ihb =>
    have hmax : height (Term.pair a b) + 1 = (max (height a) (height b) + 1) + 1 := by
      simp only [height]
      omega
    rw [hmax, Nat.pow_succ]
    have ha := Nat.pow_le_pow_right (show 0 < 2 by omega)
      (show height a + 1 ≤ max (height a) (height b) + 1 by omega)
    have hb := Nat.pow_le_pow_right (show 0 < 2 by omega)
      (show height b + 1 ≤ max (height a) (height b) + 1 by omega)
    simp only [nodes]
    omega

/-- A term of height `H` has fewer than `2^H` pairs. -/
theorem length_pairNodes_lt_pow (t : Term Symbol) :
    (pairNodes t).length + 1 ≤ 2 ^ height t := by
  have h₁ := nodes_add_one_le_pow t
  rw [nodes_eq_pairs, Nat.pow_succ] at h₁
  omega

end Unifiers
end Contraction
