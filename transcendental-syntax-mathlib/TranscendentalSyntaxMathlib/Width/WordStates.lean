import Mathlib.Data.List.Sublists
import TranscendentalSyntax.Width.Patterns.FinitePatterns
import TranscendentalSyntaxMathlib.Unification.UnifierHeight
import TranscendentalSyntaxMathlib.Width.BalancedProducts
import TranscendentalSyntaxMathlib.Width.DisjointFlows
import TranscendentalSyntaxMathlib.Width.RouteRelations

/-!
# The states of words

The paragraph "States" of the proof of Theorem "Shift-graded clauses" (RES-139, being placed in
Paper IV (Resources) Section 7.9, "Two positions per index"): the state of a word is the right
argument `R_w` of its flow, the set `Y_w` of the variables of `R_w` that the left argument
shares, and its last index, up to renaming; one more index takes a state to a state. Here the
state is read on the relation of the word, with no unification:

* **Right pairs** (`rightPairs`, `rightPairs_relComp`, `rightPairs_relComp_congr`): the pairs of
  right values of a relation with a common left value. Those of a composite are read off those
  of its first part, so one more index takes the right pairs of a word to those of the longer
  word.
* **Disjoint flows** (`rectangle_iff_full`, `disjoint_iff_of_flowOf`): the relation of a flow is
  a rectangle, that is, the flow is disjoint (`disjoint_iff_rectangle`, Proposition "Disjoint
  flows", RES-142), exactly when its right pairs are *full* (`Full`).
* **States** (`rightPairs_eq_sharedPairs`, `sharedPairs_eq`): the right pairs of a flow `[a, b]`
  are the pairs of instances of `b` whose substitutions agree on the variables that `b` shares
  with `a` (`sharedPairs`), so they depend only on the state, and renamed states
  (`StateRenaming`) give the same pairs.
* **Symbols** (`over_of_flowOf_rules`): a flow of a path whose flows are over a list of symbols
  `S` is over `S`, for any `S`, the empty list included; a symbol that the flows avoid can be
  replaced by a variable in every pair the path realizes (`realizes_replaceSymbol`).
* **The state triples and their covers** (`IsStateTriple`, `StateCover`,
  `exists_stateCover`): the triples `(u, Y, j)` of the theorem, a term `u` of height at most `h`
  over `S`, a set `Y` of its variables and an index `j` with a position; a list covers them when
  every triple is, up to renaming, one of its entries, and a finite list does when the indices
  with a position are finitely many: the explicit, computable `stateList`
  (`stateCover_stateList`). The least length of a cover is the number `ν` of the theorem.

Uses, from the core: `ResourcePath.Path`, `realizes`, `allRules`, `Path.allRules_mono`;
`GroundBasis.Instance`, `symbols`; `ResourceAlphabet.Over`, `enumerate`, `enumerate_complete`,
`code`, `code_bound`, `code_lookup`, `rename_inverse_on`, `symbols_rename`,
`occurrences_length`, `holes_le_nodes`; `ResourceOverlay.Disjoint`, `occurrences`, `holes`;
`ResourceInteraction.height_rename`; `ProtectedFork.height`; `Term.rename`, `Term.subst_rename`,
`Term.subst_id`, `Term.subst_pair`, `Term.subst_congr_of_absent`, `Term.absent_subst_var`.
From this package: `Width/DisjointFlows.lean` (`Rectangle`, `Rectangle.congr`,
`disjoint_iff_rectangle`), `Width/SharedValues.lean` (`FlowOf`, `realizes_of_flowOf`,
`agree_of_subst`), `Width/RouteRelations.lean` (`relComp`), `Width/BalancedProducts.lean`
(`mem_occurrences_iff`) and `Unification/UnifierHeight.lean` (`nodes_add_one_le_pow`). From
Mathlib: `List.sublists`, `List.mem_sublists`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath GroundBasis ProtectedFork ResourceAlphabet

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## Right pairs -/

/-- The pairs of right values of a relation that share a left value. -/
def rightPairs (Q : Term Symbol → Term Symbol → Prop) (y y' : Term Symbol) : Prop :=
  ∃ x, Q x y ∧ Q x y'

/-- **The right pairs of a composite** are read off the right pairs of its first part. -/
theorem rightPairs_relComp (Q Q' : Term Symbol → Term Symbol → Prop) (y y' : Term Symbol) :
    rightPairs (relComp Q Q') y y' ↔ ∃ z z', rightPairs Q z z' ∧ Q' z y ∧ Q' z' y' := by
  constructor
  · rintro ⟨x, ⟨z, h₁, h₂⟩, ⟨z', h₃, h₄⟩⟩
    exact ⟨z, z', ⟨x, h₁, h₃⟩, h₂, h₄⟩
  · rintro ⟨z, z', ⟨x, h₁, h₃⟩, h₂, h₄⟩
    exact ⟨x, ⟨z, h₁, h₂⟩, ⟨z', h₃, h₄⟩⟩

/-- Two relations with the same right pairs, followed by one relation, have the same right
pairs. -/
theorem rightPairs_relComp_congr {Q₁ Q₂ : Term Symbol → Term Symbol → Prop}
    (h : rightPairs Q₁ = rightPairs Q₂) (Q' : Term Symbol → Term Symbol → Prop) :
    rightPairs (relComp Q₁ Q') = rightPairs (relComp Q₂ Q') := by
  funext y y'
  apply propext
  rw [rightPairs_relComp, rightPairs_relComp, h]

/-- A relation on right values is *full* when it relates any two values that it relates to
themselves. -/
def Full (K : Term Symbol → Term Symbol → Prop) : Prop :=
  ∀ y y', K y y → K y' y' → K y y'

/-- The right pairs of a rectangle are full. -/
theorem Rectangle.full {Q : Term Symbol → Term Symbol → Prop} (h : Rectangle Q) :
    Full (rightPairs Q) := by
  rintro y y' ⟨x, hx, -⟩ ⟨x', hx', -⟩
  exact ⟨x, hx, h x y x' y' hx hx'⟩

/-- **A flow whose right pairs are full is disjoint.** -/
theorem disjoint_of_full {a b : Term Symbol}
    (h : Full (rightPairs fun x y => Instance (.pair x y) (.pair a b))) :
    ResourceOverlay.Disjoint a b := by
  intro x hxa
  apply Classical.byContradiction
  intro hxb
  let θ : Nat → Term Symbol := fun z => .var (z + x + 1)
  have h₀ : Instance (.pair a b) (.pair a b) := Instance.refl _
  have h₁ : Instance (.pair (a.subst θ) (b.subst θ)) (.pair a b) := ⟨θ, rfl⟩
  obtain ⟨x₀, ⟨σ₁, hσ₁⟩, ⟨σ₂, hσ₂⟩⟩ := h b (b.subst θ) ⟨a, h₀, h₀⟩ ⟨_, h₁, h₁⟩
  rw [Term.subst_pair] at hσ₁ hσ₂
  obtain ⟨e₁, e₂⟩ := Term.pair.inj hσ₁
  obtain ⟨e₃, e₄⟩ := Term.pair.inj hσ₂
  have k₁ : σ₁ x = .var x := agree_of_subst (σ' := Term.var) b (by rw [e₂, Term.subst_id]) x hxb
  have k₂ : σ₁ x = σ₂ x := agree_of_subst a (e₁.trans e₃.symm) x hxa
  have k₃ : σ₂ x = θ x := agree_of_subst b e₄ x hxb
  have k := k₁.symm.trans (k₂.trans k₃)
  have := Term.var.inj k
  omega

/-- **For the relation of a flow, being a rectangle is having full right pairs.** -/
theorem rectangle_iff_full {p : Path Symbol} {a b : Term Symbol} (hf : FlowOf p a b) :
    Rectangle p.realizes ↔ Full (rightPairs p.realizes) := by
  refine ⟨Rectangle.full, fun h => ?_⟩
  have hQ : p.realizes = fun x y => Instance (.pair x y) (.pair a b) := by
    funext x y
    exact propext (hf x y).symm
  rw [hQ] at h ⊢
  exact (disjoint_iff_rectangle a b).mp (disjoint_of_full h)

/-- The relation of a flow is a rectangle exactly when the flow is disjoint. -/
theorem disjoint_iff_of_flowOf {p : Path Symbol} {a b : Term Symbol} (hf : FlowOf p a b) :
    ResourceOverlay.Disjoint a b ↔ Rectangle p.realizes := by
  rw [disjoint_iff_rectangle]
  exact ⟨Rectangle.congr hf, Rectangle.congr fun x y => (hf x y).symm⟩

/-! ## The symbols of flows -/

section Symbols

variable [DecidableEq Symbol]

/-- The term with every occurrence of the symbol `s` replaced by the term `t`. -/
def replaceSymbol (s : Symbol) (t : Term Symbol) : Term Symbol → Term Symbol
  | .var x => .var x
  | .symbol a => if a = s then t else .symbol a
  | .pair a b => .pair (replaceSymbol s t a) (replaceSymbol s t b)

/-- Replacing a symbol that a term avoids commutes with substituting into the term. -/
theorem replaceSymbol_subst (s : Symbol) (t : Term Symbol) (ρ : Nat → Term Symbol) :
    ∀ r : Term Symbol, s ∉ symbols r →
      replaceSymbol s t (r.subst ρ) = r.subst fun x => replaceSymbol s t (ρ x)
  | .var _, _ => rfl
  | .symbol a, h => by
    have ha : a ≠ s := fun e => h (by simp [symbols, e])
    simp [replaceSymbol, ha]
  | .pair a b, h => by
    simp only [symbols, List.mem_append, not_or] at h
    simp only [Term.subst_pair, replaceSymbol]
    rw [replaceSymbol_subst s t ρ a h.1, replaceSymbol_subst s t ρ b h.2]

theorem not_mem_symbols_replaceSymbol (s : Symbol) (x : Nat) :
    ∀ r : Term Symbol, s ∉ symbols (replaceSymbol s (.var x) r)
  | .var _ => by simp [replaceSymbol, symbols]
  | .symbol a => by
    by_cases h : a = s
    · simp [replaceSymbol, h, symbols]
    · simp only [replaceSymbol, h, ite_false, symbols, List.mem_singleton]
      exact fun e => h e.symm
  | .pair a b => by
    simp only [replaceSymbol, symbols, List.mem_append, not_or]
    exact ⟨not_mem_symbols_replaceSymbol s x a, not_mem_symbols_replaceSymbol s x b⟩

/-- A path whose flows avoid the symbol `s` realizes, with every pair, the pair with `s`
replaced by any term. -/
theorem realizes_replaceSymbol (s : Symbol) (t : Term Symbol) :
    ∀ (p : Path Symbol), p.allRules (fun a b => s ∉ symbols a ∧ s ∉ symbols b) →
      ∀ x y, p.realizes x y → p.realizes (replaceSymbol s t x) (replaceSymbol s t y)
  | .one a b, hp, x, y, ⟨ρ, ha, hb⟩ =>
    ⟨fun z => replaceSymbol s t (ρ z), by rw [← replaceSymbol_subst s t ρ a hp.1, ha],
      by rw [← replaceSymbol_subst s t ρ b hp.2, hb]⟩
  | .cons a b p, hp, x, y, ⟨ρ, ha, hr⟩ => by
    refine ⟨fun z => replaceSymbol s t (ρ z), by rw [← replaceSymbol_subst s t ρ a hp.1.1, ha],
      ?_⟩
    rw [← replaceSymbol_subst s t ρ b hp.1.2]
    exact realizes_replaceSymbol s t p hp.2 _ _ hr

end Symbols

theorem mem_symbols_subst (ρ : Nat → Term Symbol) {s : Symbol} :
    ∀ {r : Term Symbol}, s ∈ symbols r → s ∈ symbols (r.subst ρ)
  | .var _, h => by simp [symbols] at h
  | .symbol _, h => h
  | .pair a b, h => by
    simp only [Term.subst_pair, symbols, List.mem_append] at h ⊢
    exact h.imp (mem_symbols_subst ρ) (mem_symbols_subst ρ)

/-- **The flows of a path are over the symbols of its flows**: if the flows of a path are over
a list of symbols `S`, so is every flow of the path. Unlike `over_of_flowOf`, the list may be
empty. -/
theorem over_of_flowOf_rules {S : List Symbol} {p : Path Symbol}
    (hp : p.allRules fun a b => Over S a ∧ Over S b) {a b : Term Symbol} (hf : FlowOf p a b) :
    Over S a ∧ Over S b := by
  classical
  have key : ∀ s, s ∉ S → s ∉ symbols a ∧ s ∉ symbols b := by
    intro s hs
    have hp' : p.allRules fun a b => s ∉ symbols a ∧ s ∉ symbols b :=
      Path.allRules_mono p (fun a b hab => ⟨fun h => hs (hab.1 s h), fun h => hs (hab.2 s h)⟩) hp
    have hr := realizes_replaceSymbol s (.var 0) p hp' a b (realizes_of_flowOf hf)
    obtain ⟨θ, hθ⟩ := (hf _ _).mpr hr
    rw [Term.subst_pair] at hθ
    obtain ⟨e₁, e₂⟩ := Term.pair.inj hθ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := mem_symbols_subst θ h
      rw [e₁] at this
      exact not_mem_symbols_replaceSymbol s 0 a this
    · have := mem_symbols_subst θ h
      rw [e₂] at this
      exact not_mem_symbols_replaceSymbol s 0 b this
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · exact Classical.byContradiction fun h => (key s h).1 hs
  · exact Classical.byContradiction fun h => (key s h).2 hs

/-! ## The states of words -/

/-- The pairs `(u[θ], u[θ'])` of instances of `u` whose substitutions agree on the variables of
`u` in `Y`. -/
def sharedPairs (u : Term Symbol) (Y : Nat → Prop) (y y' : Term Symbol) : Prop :=
  ∃ θ θ' : Nat → Term Symbol, (∀ x, ¬ Term.Absent x u → Y x → θ x = θ' x) ∧
    u.subst θ = y ∧ u.subst θ' = y'

/-- **The right pairs of a flow `[a, b]`** are the pairs of instances of `b` that agree on the
variables that `b` shares with `a`: they depend only on `b` and on that set. -/
theorem rightPairs_eq_sharedPairs {p : Path Symbol} {a b : Term Symbol} (hf : FlowOf p a b) :
    rightPairs p.realizes =
      sharedPairs b fun x => ¬ Term.Absent x a ∧ ¬ Term.Absent x b := by
  classical
  funext y y'
  apply propext
  constructor
  · rintro ⟨x, h₁, h₂⟩
    obtain ⟨θ, hθ⟩ := (hf x y).mpr h₁
    obtain ⟨θ', hθ'⟩ := (hf x y').mpr h₂
    rw [Term.subst_pair] at hθ hθ'
    obtain ⟨e₁, e₂⟩ := Term.pair.inj hθ
    obtain ⟨e₃, e₄⟩ := Term.pair.inj hθ'
    exact ⟨θ, θ', fun z _ hz => agree_of_subst a (e₁.trans e₃.symm) z hz.1, e₂, e₄⟩
  · rintro ⟨θ, θ', hagree, rfl, rfl⟩
    let θ'' : Nat → Term Symbol := fun z => if Term.Absent z a then θ' z else θ z
    have ha : a.subst θ'' = a.subst θ :=
      Term.subst_congr_of_absent fun z hz => by simp [θ'', hz]
    have hb : b.subst θ'' = b.subst θ' :=
      Term.subst_congr_of_absent fun z hz => by
        by_cases hza : Term.Absent z a
        · simp [θ'', hza]
        · simp only [θ'', hza, ite_false]
          exact hagree z hz ⟨hza, hz⟩
    refine ⟨a.subst θ, (hf _ _).mp ⟨θ, by rw [Term.subst_pair]⟩, (hf _ _).mp ⟨θ'', ?_⟩⟩
    rw [Term.subst_pair, ha, hb]

/-- `(u, Y)` is `(u₀, Y₀)` with the variables renamed: `u = u₀[f]`, with `f` one to one on the
variables of `u₀`, and `Y` holds of `f x` exactly when `x ∈ Y₀`, for the variables `x` of
`u₀`. -/
def StateRenaming (u : Term Symbol) (Y : Nat → Prop) (u₀ : Term Symbol) (Y₀ : List Nat) :
    Prop :=
  ∃ f g : Nat → Nat, u = u₀.rename f ∧ (∀ x, ¬ Term.Absent x u₀ → g (f x) = x) ∧
    ∀ x, ¬ Term.Absent x u₀ → (Y (f x) ↔ x ∈ Y₀)

theorem not_absent_rename (f : Nat → Nat) {x : Nat} :
    ∀ {t : Term Symbol}, ¬ Term.Absent x t → ¬ Term.Absent (f x) (t.rename f)
  | .var y, h => by
    have hy : y = x := Classical.byContradiction h
    subst hy
    intro h'
    exact h' rfl
  | .symbol _, h => absurd trivial h
  | .pair a b, h => by
    intro h'
    apply h
    by_cases ha : Term.Absent x a
    · by_cases hb : Term.Absent x b
      · exact ⟨ha, hb⟩
      · exact absurd h'.2 (not_absent_rename f hb)
    · exact absurd h'.1 (not_absent_rename f ha)

theorem exists_of_not_absent_rename (f : Nat → Nat) {z : Nat} {t : Term Symbol}
    (h : ¬ Term.Absent z (t.rename f)) : ∃ x, ¬ Term.Absent x t ∧ f x = z := by
  apply Classical.byContradiction
  intro hn
  exact h (Term.absent_subst_var fun x hx hfx => hn ⟨x, hx, hfx⟩)

/-- **Renamed states have the same shared pairs.** -/
theorem sharedPairs_eq {u u₀ : Term Symbol} {Y : Nat → Prop} {Y₀ : List Nat}
    (h : StateRenaming u Y u₀ Y₀) : sharedPairs u Y = sharedPairs u₀ (· ∈ Y₀) := by
  obtain ⟨f, g, rfl, hgf, hY⟩ := h
  funext y y'
  apply propext
  constructor
  · rintro ⟨θ, θ', hagree, rfl, rfl⟩
    exact ⟨fun x => θ (f x), fun x => θ' (f x),
      fun x hx hY₀ => hagree (f x) (not_absent_rename f hx) ((hY x hx).mpr hY₀),
      (Term.subst_rename f θ u₀).symm, (Term.subst_rename f θ' u₀).symm⟩
  · rintro ⟨φ, φ', hagree, rfl, rfl⟩
    refine ⟨fun x => φ (g x), fun x => φ' (g x), ?_, ?_, ?_⟩
    · intro z hz hYz
      obtain ⟨x, hx, rfl⟩ := exists_of_not_absent_rename f hz
      change φ (g (f x)) = φ' (g (f x))
      rw [hgf x hx]
      exact hagree x hx ((hY x hx).mp hYz)
    · rw [Term.subst_rename]
      exact Term.subst_congr_of_absent fun x hx => by simp only [hgf x hx]
    · rw [Term.subst_rename]
      exact Term.subst_congr_of_absent fun x hx => by simp only [hgf x hx]

/-! ## State triples and their covers -/

/-- A **state triple**: a term `u` of height at most `h` over the symbols `S`, a set `Y` of its
variables, and an index `j` with a position. -/
def IsStateTriple (h : Nat) (S : List Symbol) (Pos : ι → Prop) (u : Term Symbol)
    (Y : Nat → Prop) (j : ι) : Prop :=
  height u ≤ h ∧ Over S u ∧ (∀ x, Y x → ¬ Term.Absent x u) ∧ Pos j

/-- A list `L` **covers the states** when every state triple is, up to renaming, an entry of
`L`. The least length of such a list is the number `ν` of the state triples, counted up to
renaming. -/
def StateCover (h : Nat) (S : List Symbol) (Pos : ι → Prop)
    (L : List (Term Symbol × List Nat × ι)) : Prop :=
  ∀ u Y j, IsStateTriple h S Pos u Y j → ∃ T ∈ L, T.2.2 = j ∧ StateRenaming u Y T.1 T.2.1

/-- **The explicit cover of the states**: the terms over `S` of height at most `h` whose
variables are less than `2^(h+1)`, with the lists of such variables, and the indices of `idx`.
It is computable, and so is its length, which bounds the number `ν` of the theorem, the least
length of a cover. -/
def stateList (h : Nat) (S : List Symbol) (idx : List ι) : List (Term Symbol × List Nat × ι) :=
  (enumerate S (2 ^ (h + 1)) h).flatMap fun u₀ =>
    (List.range (2 ^ (h + 1))).sublists.flatMap fun Y₀ => idx.map fun j => (u₀, Y₀, j)

/-- **The explicit list covers the states** when the indices with a position are in `idx`: every
state triple is, up to renaming, an entry of `stateList`. -/
theorem stateCover_stateList (h : Nat) (S : List Symbol) (Pos : ι → Prop) (idx : List ι)
    (hidx : ∀ j, Pos j → j ∈ idx) : StateCover h S Pos (stateList h S idx) := by
  classical
  rintro u Y j ⟨hh, hS, -, hj⟩
  let L := ResourceOverlay.occurrences u
  let u₀ := u.rename (code L)
  let f : Nat → Nat := fun n => (L[n]?).getD 0
  have hvar : ∀ x, ¬ Term.Absent x u₀ → ∃ y ∈ L, code L y = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := exists_of_not_absent_rename (code L) hx
    exact ⟨y, (mem_occurrences_iff y u).mpr hy, rfl⟩
  have hlen : L.length < 2 ^ (h + 1) := by
    have h₁ : L.length = ResourceOverlay.holes u := occurrences_length u
    have h₂ := holes_le_nodes u
    have h₃ := Unifiers.nodes_add_one_le_pow u
    have h₄ : 2 ^ (height u + 1) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlt : ∀ x, ¬ Term.Absent x u₀ → x < 2 ^ (h + 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hvar x hx
    exact Nat.lt_trans (code_bound L y hy) hlen
  have hfg : ∀ x, ¬ Term.Absent x u₀ → code L (f x) = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hvar x hx
    change code L ((L[code L y]?).getD 0) = code L y
    rw [code_lookup L y hy]
    rfl
  let Y₀ := (List.range (2 ^ (h + 1))).filter fun x => decide (¬ Term.Absent x u₀ ∧ Y (f x))
  have hu₀ : u₀ ∈ enumerate S (2 ^ (h + 1)) h := by
    apply enumerate_complete
    · intro a ha
      rw [symbols_rename] at ha
      exact hS a ha
    · intro x hx
      exact hlt x ((mem_occurrences_iff x u₀).mp hx)
    · change height (u.rename (code L)) ≤ h
      rw [ResourceInteraction.height_rename]
      exact hh
  refine ⟨(u₀, Y₀, j), ?_, rfl, f, code L, (rename_inverse_on L u fun _ hx => hx).symm, hfg, ?_⟩
  · refine List.mem_flatMap.mpr ⟨u₀, hu₀, List.mem_flatMap.mpr ⟨Y₀, ?_, ?_⟩⟩
    · exact List.mem_sublists.mpr List.filter_sublist
    · exact List.mem_map.mpr ⟨j, hidx j hj, rfl⟩
  · intro x hx
    simp only [Y₀, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun hY => ⟨hlt x hx, hx, hY⟩, fun h' => h'.2.2⟩

/-- **The states have a finite cover** when the indices with a position are in a finite list:
the renamings of the terms over `S` of height at most `h` whose variables are less than
`2^(h+1)`, with the lists of such variables, and the indices (`stateList`). -/
theorem exists_stateCover (h : Nat) (S : List Symbol) (Pos : ι → Prop) (idx : List ι)
    (hidx : ∀ j, Pos j → j ∈ idx) : ∃ L, StateCover h S Pos L :=
  ⟨stateList h S idx, stateCover_stateList h S Pos idx hidx⟩

end GradedFlows
end Contraction
