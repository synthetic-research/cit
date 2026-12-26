import TranscendentalSyntaxMathlib.Width.OneVariableWords
import TranscendentalSyntaxMathlib.Width.WalkMatchings

/-!
# Pumping along the free links of row 6

Paper IV (Resources), Appendix A.6, "Row 6: one variable", the parts *Pumping* and *Shortening*,
for the programmes of row 6 of Table 5 of Theorem 7.12 (RES-082).

* **Free links** (`FreeLinkAt`, `FreeLink`): a link of a matching between two occurrences on `R`
  whose arguments have variables, one argument read in `y` being the other with a term in `y` in
  place of `y`. Its two ends are partners, with complementary literals (`FreeLinkAt.complementary`),
  so the chosen factors of its term are letters. Under a solution, one value is then that term
  applied to the other (`FreeLinkAt.value`); between high values, the words differ by the chosen
  factors of the term, pushed or popped, and the bases agree (`FreeLinkAt.words`). Two free links at
  one variable meet in one instance (`FreeLinkAt.junction`), at different positions unless the path
  turns back (`FreeLinkAt.pos_ne`).
* **A rising closed walk is impossible under (H)** (`not_satisfiesH_of_rising_cycle`): a closed
  walk of steps whose links are free, with the words pushed and popped along it going from the
  empty word to a word that is not empty, has a matching (`walkMatching`) with no solution, as
  its values would follow the pushes and pops and come back to the first value
  (`false_of_stack`).
* **The rise along free links** (`rise_le`, `rise_le_rev`): under (H), along a path of free links
  that does not turn back and whose values are all high, the word of the last value has at most
  `|S| h` more letters than that of the first, where `S` lists the positions on `R`. Otherwise
  stack pumping (`exists_pump`), labelled by the index and the exit position of each link, gives
  two times with one label between which the word rises, and the links between them close into a
  rising walk. The base is kept along the path (`base_eq_of_path`).
* **Next to a value that is not high** (`FreeLinkAt.word_of_low`, `word_le_of_path_low`): a high
  value linked freely to one that is not high is a term applied to it, with at most `h` letters
  in its word and a base that is not high; so is, with at most `h + |S| h` letters, a high value
  on a path of free links to a value that is not high.

**Differences from the paper.** The paper reads the words through a letter automaton with `n_6`
states, one letter per transition, and pumps it by the argument of Lemma 7.7(3); the closed walk
is the paper's cycle matching with `g = φ_1 … φ_n[g]`. Here the words of the values are pumped
directly, with the positions on `R` as labels and at most `h` letters per link, so a rise is at
most `|S| h` letters, where the paper's is at most `n_6`.

Uses, from the core: `Clause`, `FiniteUnification.Solves`, `Literal.Complementary`,
`Literal.symbol`, `slot`, `slot_inj`, `Term`; `Interaction` with `equations`, `instances`, `Linked`,
`Linked.eq_of_linked`, `Linked.symm` and `links`; `Occurrence` with `inst` and `pos`. From this
package: `Width/Matchings.lean` (`HeightsAtMost`, `IsMatching`, `IsMatching.disjoint` and
`SatisfiesH`), `Width/OneVariableLinks.lean` (`argY`, `IsLetter`, `IsLetter.irreducible`,
`link_subst_eq`, `OneVariable`, `OneVarTerm.factorsOf`, `OneVarTerm.irreducible_of_mem_factorsOf`,
`OneVarTerm.length_factorsOf_le`, `OneVarTerm.prod_factorsOf`, `OneVarTerm.subst_eq_iff_of_mul_eq`,
`PositionOn.height_argY_le`, `varAt`; `IsFree` with `hasVar` and `height_le`),
`Width/OneVariableTerms.lean` (`OneVarTerm` with `HasVar`, `Irreducible.hasVar`,
`Irreducible.ne_var`, `le_height_subst`, `subst` and `var`), `Width/OneVariableWords.lean` (`base`,
`exists_pump`, `false_of_stack`, `High`, `isLetter_of_mem_word`, `StackStep`, `word`, `word_of_high`
and `word_of_low`), `Width/RouteFlows.lean` (`literal_eq_literalAt`, `literalAt` and `PositionOn`)
and `Width/WalkMatchings.lean` (`cycle_chain_iff`, `entryAt_eq`, `exitAt_eq`,
`getElem?_walkMatching_instances`, `IsClosedWalk`, `IsMatching.partners_of_linked`,
`isMatching_walkMatching`, `IsStep`, `mem_walkMatching_links`, `Step`, `walkLink` and
`walkMatching`). From Mathlib: `Nat.find`, `Nat.find_min` and `Nat.find_spec`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification OneVarTerm

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Free links -/

section FreeLinks

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (Γ : TranscendentalSyntax.Interaction ι)

/-- **A free link at two occurrences** (Paper IV, Appendix A.6, row 6, *Links*): a link of `Γ`
between the occurrence `o` of an instance of `j`, whose argument has the variable `v`, and the
occurrence `o'` of an instance of `j'`, whose argument has the variable `w`, both on `R` and with
variables, one argument read in `y` being the other with a term in `y` in place of `y`. -/
structure FreeLinkAt (v w : Nat) (o o' : Occurrence) (j j' : ι) : Prop where
  /-- A link joins the two occurrences. -/
  linked : Γ.Linked o o'
  /-- The instance of `o` is an instance of `j`. -/
  inst : Γ.instances[o.inst]? = some j
  /-- The instance of `o'` is an instance of `j'`. -/
  inst' : Γ.instances[o'.inst]? = some j'
  /-- The position of `o` is on `R`. -/
  pos : PositionOn P R j o.pos
  /-- The position of `o'` is on `R`. -/
  pos' : PositionOn P R j' o'.pos
  /-- The argument at `o` has a variable. -/
  hasVar : (argY P j o.pos).HasVar
  /-- The argument at `o'` has a variable. -/
  hasVar' : (argY P j' o'.pos).HasVar
  /-- One argument is the other with a term in `y` in place of `y`. -/
  free : (∃ ψ, IsFree P j o.pos j' o'.pos ψ) ∨ ∃ ψ, IsFree P j' o'.pos j o.pos ψ
  /-- `v` is the variable of the argument at `o`, in the instance of `o`. -/
  var : v = slot o.inst (varAt P j o.pos)
  /-- `w` is the variable of the argument at `o'`, in the instance of `o'`. -/
  var' : w = slot o'.inst (varAt P j' o'.pos)

/-- **A free link between two variables** of `Γ` (row 6, *Links*): a free link at some two
occurrences. -/
def FreeLink (v w : Nat) : Prop :=
  ∃ o o' j j', FreeLinkAt P R Γ v w o o' j j'

end FreeLinks

section Values

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {σ : Nat → Term Symbol} {h : Nat} {v w : Nat} {o o' : Occurrence} {j j' : ι}

/-- A free link, read from its other end. -/
theorem FreeLinkAt.symm (hl : FreeLinkAt P R Γ v w o o' j j') :
    FreeLinkAt P R Γ w v o' o j' j :=
  ⟨hl.linked.symm, hl.inst', hl.inst, hl.pos', hl.pos, hl.hasVar', hl.hasVar, hl.free.symm,
    hl.var', hl.var⟩

/-- A free link between two variables, read from its other end. -/
theorem FreeLink.symm (hl : FreeLink P R Γ v w) : FreeLink P R Γ w v := by
  obtain ⟨o, o', j, j', hl⟩ := hl
  exact ⟨o', o, j', j, hl.symm⟩

/-- **The two ends of a free link are partners**: their literals are complementary, as those of
every link of a matching. -/
theorem FreeLinkAt.complementary (hΓ : IsMatching P R Γ) (hl : FreeLinkAt P R Γ v w o o' j j') :
    ∃ a b, literalAt P j o.pos = some a ∧ literalAt P j' o'.pos = some b ∧ a.Complementary b := by
  obtain ⟨a, b, ha, hb, -, hc⟩ := hΓ.partners_of_linked hl.linked
  rw [literal_eq_literalAt hl.inst] at ha
  rw [literal_eq_literalAt hl.inst'] at hb
  exact ⟨a, b, ha, hb, hc⟩

/-- **The values at a free link** (row 6, *Links*): under a solution `σ` of a matching, one value
at a free link is the other with a term in `y` in place of `y`, the term by which one argument
extends the other. -/
theorem FreeLinkAt.value (hP : OneVariable P R) (hΓ : IsMatching P R Γ)
    (hσ : Solves (Γ.equations P) σ) (hl : FreeLinkAt P R Γ v w o o' j j') :
    (∃ ψ, ψ.HasVar ∧ IsFree P j' o'.pos j o.pos ψ ∧ σ w = ψ.subst (σ v)) ∨
      ∃ ψ, ψ.HasVar ∧ IsFree P j o.pos j' o'.pos ψ ∧ σ v = ψ.subst (σ w) := by
  have he : (argY P j o.pos).subst (σ v) = (argY P j' o'.pos).subst (σ w) := by
    rw [hl.var, hl.var']
    rcases hl.linked with hm | hm
    · exact link_subst_eq hP hΓ hσ hm hl.inst hl.inst'
    · exact (link_subst_eq hP hΓ hσ hm hl.inst' hl.inst).symm
  rcases hl.free with ⟨ψ, hf⟩ | ⟨ψ, hf⟩
  · exact Or.inr ⟨ψ, hf.hasVar hl.hasVar', hf, (subst_eq_iff_of_mul_eq hl.hasVar hf _ _).mp he⟩
  · exact Or.inl ⟨ψ, hf.hasVar hl.hasVar, hf,
      (subst_eq_iff_of_mul_eq hl.hasVar' hf _ _).mp he.symm⟩

/-- **The words at a free link between high values** (row 6, *Pumping*): the word of one value is
that of the other with the chosen factors of the link's term pushed on it, at most `h` of them,
and the two bases agree. -/
theorem FreeLinkAt.words (hP : OneVariable P R) (hH : HeightsAtMost P R h)
    (hΓ : IsMatching P R Γ) (hσ : Solves (Γ.equations P) σ)
    (hl : FreeLinkAt P R Γ v w o o' j j') (hv : High h (σ v)) (hw : High h (σ w)) :
    ((∃ ψ, ψ.HasVar ∧ (factorsOf ψ).length ≤ h ∧ IsFree P j' o'.pos j o.pos ψ ∧
        word P R h (σ w) = factorsOf ψ ++ word P R h (σ v)) ∨
      ∃ ψ, ψ.HasVar ∧ (factorsOf ψ).length ≤ h ∧ IsFree P j o.pos j' o'.pos ψ ∧
        word P R h (σ v) = factorsOf ψ ++ word P R h (σ w)) ∧
      base P R h (σ v) = base P R h (σ w) := by
  rcases hl.value hP hΓ hσ with ⟨ψ, hψ, hf, he⟩ | ⟨ψ, hψ, hf, he⟩
  · have hF : ∀ φ ∈ factorsOf ψ, IsLetter P R φ := fun φ hφ =>
      ⟨j', o'.pos, j, o.pos, ψ, hl.pos', hl.pos, hl.symm.complementary hΓ, hl.hasVar', hl.hasVar,
        hf, hφ⟩
    obtain ⟨h₁, h₂⟩ := word_of_high hH hψ hF hv he
    exact ⟨Or.inl ⟨ψ, hψ, Nat.le_trans (length_factorsOf_le ψ)
      (Nat.le_trans (hf.height_le hl.hasVar') (hl.pos.height_argY_le hH)), hf, h₁⟩, h₂.symm⟩
  · have hF : ∀ φ ∈ factorsOf ψ, IsLetter P R φ := fun φ hφ =>
      ⟨j, o.pos, j', o'.pos, ψ, hl.pos, hl.pos', hl.complementary hΓ, hl.hasVar, hl.hasVar', hf,
        hφ⟩
    obtain ⟨h₁, h₂⟩ := word_of_high hH hψ hF hw he
    exact ⟨Or.inr ⟨ψ, hψ, Nat.le_trans (length_factorsOf_le ψ)
      (Nat.le_trans (hf.height_le hl.hasVar) (hl.pos'.height_argY_le hH)), hf, h₁⟩, h₂⟩

/-- **A high value linked freely to one that is not high** (row 6, *Shortening*): it is a term
applied to the other value, as the other way round the other value would be high; so its word
has at most `h` letters and its base is not high. -/
theorem FreeLinkAt.word_of_low (hP : OneVariable P R) (hH : HeightsAtMost P R h)
    (hΓ : IsMatching P R Γ) (hσ : Solves (Γ.equations P) σ)
    (hl : FreeLinkAt P R Γ v w o o' j j') (hv : High h (σ v)) (hw : ¬ High h (σ w)) :
    (word P R h (σ v)).length ≤ h ∧ ¬ High h (base P R h (σ v)) := by
  rcases hl.value hP hΓ hσ with ⟨ψ, hψ, -, he⟩ | ⟨ψ, hψ, hf, he⟩
  · refine absurd (Nat.lt_of_lt_of_le hv ?_) hw
    rw [he]
    exact le_height_subst (σ v) hψ
  · have hF : ∀ φ ∈ factorsOf ψ, IsLetter P R φ := fun φ hφ =>
      ⟨j, o.pos, j', o'.pos, ψ, hl.pos, hl.pos', hl.complementary hΓ, hl.hasVar, hl.hasVar', hf,
        hφ⟩
    obtain ⟨h₁, h₂⟩ := Matchings.word_of_low hH hψ hF hw he
    exact ⟨Nat.le_trans h₁ (Nat.le_trans (length_factorsOf_le ψ)
      (Nat.le_trans (hf.height_le hl.hasVar) (hl.pos'.height_argY_le hH))), h₂⟩

/-- **Two free links at one variable** (row 6, *Pumping*): a free link into the variable `w` and
one out of it meet in one instance, of one index, where the two arguments have the same
variable. -/
theorem FreeLinkAt.junction {x : Nat} {o₁ o₁' o₂ o₂' : Occurrence} {j₁ j₁' j₂ j₂' : ι}
    (h₁ : FreeLinkAt P R Γ v w o₁ o₁' j₁ j₁') (h₂ : FreeLinkAt P R Γ w x o₂ o₂' j₂ j₂') :
    o₁'.inst = o₂.inst ∧ j₁' = j₂ ∧ varAt P j₂ o₁'.pos = varAt P j₂ o₂.pos := by
  obtain ⟨hn, hv⟩ := slot_inj.mp (h₁.var'.symm.trans h₂.var)
  have hj : j₁' = j₂ := by
    have hi := h₁.inst'
    rw [hn, h₂.inst] at hi
    exact (Option.some.inj hi).symm
  subst hj
  exact ⟨hn, rfl, hv⟩

/-- **A path of free links turns at each variable** (row 6, *Pumping*): when the free links into
and out of `w` come from and go to different variables, they meet the instance of `w` at different
positions, as each occurrence lies on at most one link of a matching. -/
theorem FreeLinkAt.pos_ne (hΓ : IsMatching P R Γ) {x : Nat} {o₁ o₁' o₂ o₂' : Occurrence}
    {j₁ j₁' j₂ j₂' : ι} (h₁ : FreeLinkAt P R Γ v w o₁ o₁' j₁ j₁')
    (h₂ : FreeLinkAt P R Γ w x o₂ o₂' j₂ j₂') (hvx : v ≠ x) : o₁'.pos ≠ o₂.pos := by
  intro hp
  obtain ⟨hn, -, -⟩ := h₁.junction h₂
  have ho : o₁' = o₂ := by
    rcases o₁' with ⟨n₁, p₁⟩
    rcases o₂ with ⟨n₂, p₂⟩
    dsimp only at hn hp
    subst hn
    subst hp
    rfl
  rw [ho] at h₁
  have h₃ := Interaction.Linked.eq_of_linked hΓ.disjoint h₁.linked.symm h₂.linked
  subst h₃
  have hj : j₁ = j₂' := Option.some.inj (h₁.inst.symm.trans h₂.inst')
  subst hj
  exact hvx (h₁.var.trans h₂.var'.symm)

end Values

/-! ## Rising closed walks -/

section Walks

/-- The list of the steps `⟨J k, E k, X k⟩` for `k < L`. -/
def cycleSteps (J : Nat → ι) (E X : Nat → Nat) (L : Nat) : List (Step ι) :=
  (List.range L).map fun k => ⟨J k, E k, X k⟩

variable {J : Nat → ι} {E X : Nat → Nat} {L : Nat}

/-- The list `cycleSteps J E X L` has `L` steps. -/
@[simp] theorem length_cycleSteps : (cycleSteps J E X L).length = L := by
  simp [cycleSteps]

/-- The step at `k < L` of `cycleSteps J E X L`. -/
theorem getElem?_cycleSteps {k : Nat} (hk : k < L) :
    (cycleSteps J E X L)[k]? = some ⟨J k, E k, X k⟩ := by
  simp [cycleSteps, hk]

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {s : Nat → List (OneVarTerm Symbol)}

/-- **A rising closed walk contradicts (H)** (Paper IV, Appendix A.6, row 6, *Pumping*): steps
`⟨J k, E k, X k⟩` for `k < L` closing into a walk, at each of which the two arguments have the
same variable, with a free link from each to the next whose term is pushed on the words `s` or
popped from them, `s` going from the empty word to a word of letters that is not empty. Then
the matching of the walk has no solution: its values would follow the pushes and pops and come
back to the first value (`false_of_stack`). -/
theorem not_satisfiesH_of_rising_cycle (hP : OneVariable P R) (hL : 0 < L)
    (hstep : ∀ k < L, IsStep P R ⟨J k, E k, X k⟩)
    (hvar : ∀ k < L, varAt P (J k) (E k) = varAt P (J k) (X k))
    (hedge : ∀ k < L, ∃ α β, literalAt P (J k) (X k) = some α ∧
      literalAt P (J ((k + 1) % L)) (E ((k + 1) % L)) = some β ∧ R α.symbol ∧
        α.Complementary β)
    (hfree : ∀ k < L, ∃ ψ : OneVarTerm Symbol, ψ.HasVar ∧
      ((IsFree P (J ((k + 1) % L)) (E ((k + 1) % L)) (J k) (X k) ψ ∧
          (argY P (J ((k + 1) % L)) (E ((k + 1) % L))).HasVar ∧
            s (k + 1) = factorsOf ψ ++ s k) ∨
        (IsFree P (J k) (X k) (J ((k + 1) % L)) (E ((k + 1) % L)) ψ ∧
          (argY P (J k) (X k)).HasVar ∧ s k = factorsOf ψ ++ s (k + 1))))
    (h0 : s 0 = []) (hsL : s L ≠ []) (hlet : ∀ φ ∈ s L, φ.HasVar ∧ φ ≠ .var) :
    ¬ SatisfiesH P R := by
  intro hS
  have hmod : ∀ k, (k + 1) % L < L := fun k => Nat.mod_lt _ hL
  have hne : cycleSteps J E X L ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_cycleSteps]; exact hL)
  have hW : IsClosedWalk P R (cycleSteps J E X L) := by
    refine ⟨hne, (cycle_chain_iff hne).mpr ?_⟩
    intro i hi x y hx hy
    rw [length_cycleSteps] at hi hy
    rw [getElem?_cycleSteps hi] at hx
    rw [getElem?_cycleSteps (hmod i)] at hy
    cases hx
    cases hy
    obtain ⟨α, β, hα, hβ, hR, hc⟩ := hedge i hi
    exact ⟨hstep i hi, hstep _ (hmod i), α, β, hα, hβ, hR, hc⟩
  obtain ⟨θ, hθ⟩ := hS _ (isMatching_walkMatching hW)
  obtain ⟨V, hV⟩ : ∃ V : Nat → Term Symbol, ∀ k, V k = θ (slot k (varAt P (J k) (X k))) :=
    ⟨_, fun _ => rfl⟩
  have hlink : ∀ k < L, (argY P (J k) (X k)).subst (V k) =
      (argY P (J ((k + 1) % L)) (E ((k + 1) % L))).subst (V ((k + 1) % L)) := by
    intro k hk
    have hlW : ((⟨k, X k⟩ : Occurrence), (⟨(k + 1) % L, E ((k + 1) % L)⟩ : Occurrence)) ∈
        (walkMatching (cycleSteps J E X L)).links := by
      refine mem_walkMatching_links.mpr ⟨k, by rw [length_cycleSteps]; exact hk, ?_⟩
      rw [walkLink, length_cycleSteps, exitAt_eq (getElem?_cycleSteps hk),
        entryAt_eq (getElem?_cycleSteps (hmod k))]
    have h₁ : (walkMatching (cycleSteps J E X L)).instances[k]? = some (J k) := by
      rw [getElem?_walkMatching_instances, getElem?_cycleSteps hk]
      rfl
    have h₂ : (walkMatching (cycleSteps J E X L)).instances[(k + 1) % L]? =
        some (J ((k + 1) % L)) := by
      rw [getElem?_walkMatching_instances, getElem?_cycleSteps (hmod k)]
      rfl
    have he := link_subst_eq hP (isMatching_walkMatching hW) hθ hlW h₁ h₂
    dsimp only at he
    rw [hvar _ (hmod k), ← hV, ← hV] at he
    exact he
  obtain ⟨Y, hY⟩ : ∃ Y : Nat → Term Symbol, ∀ m, Y m = V (m % L) := ⟨_, fun _ => rfl⟩
  refine false_of_stack (L := L) (s := s) (Y := Y) hlet ?_ h0 hsL ?_
  · intro k hk
    obtain ⟨ψ, hψ, hc⟩ := hfree k hk
    refine ⟨factorsOf ψ, fun φ hφ => (irreducible_of_mem_factorsOf hφ).1.hasVar, ?_⟩
    have he := hlink k hk
    rw [hY, hY, Nat.mod_eq_of_lt hk, prod_factorsOf hψ]
    rcases hc with ⟨hf, hv, hs⟩ | ⟨hf, hv, hs⟩
    · exact Or.inl ⟨hs, (subst_eq_iff_of_mul_eq hv hf _ _).mp he.symm⟩
    · exact Or.inr ⟨hs, (subst_eq_iff_of_mul_eq hv hf _ _).mp he⟩
  · rw [hY, hY, Nat.mod_self, Nat.zero_mod]

end Walks

/-! ## Paths of free links -/

section Paths

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {σ : Nat → Term Symbol} {h : Nat}

/-- **The base along free links between high values** (row 6, *Pumping*): along a path of free
links whose values are all high, the base of the values is kept. -/
theorem base_eq_of_path (hP : OneVariable P R) (hH : HeightsAtMost P R h)
    (hΓ : IsMatching P R Γ) (hσ : Solves (Γ.equations P) σ) {u : Nat → Nat} {T : Nat}
    (hadj : ∀ t < T, FreeLink P R Γ (u t) (u (t + 1))) (hhigh : ∀ t ≤ T, High h (σ (u t))) :
    ∀ t ≤ T, base P R h (σ (u t)) = base P R h (σ (u 0)) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨o, o', j, j', hl⟩ := hadj t (by omega)
    rw [← ih (by omega)]
    exact ((hl.words hP hH hΓ hσ (hhigh t (by omega)) (hhigh (t + 1) ht)).2).symm

/-- **The rise along free links** (Paper IV, Appendix A.6, row 6, *Pumping*): under (H), along a
path of free links that does not turn back and whose values are all high, the word of the last
value has at most `|S| h` more letters than that of the first, where `S` lists the positions on
`R` with their indices. Otherwise stack pumping, labelled by the index and the exit position of
each link, gives two times with one label between which the word rises; the steps between them
close into a rising walk (`not_satisfiesH_of_rising_cycle`). -/
theorem rise_le (hP : OneVariable P R) (hH : HeightsAtMost P R h) (hS : SatisfiesH P R)
    {S : List (ι × Nat)} (hSp : ∀ j p, PositionOn P R j p → (j, p) ∈ S)
    (hΓ : IsMatching P R Γ) (hσ : Solves (Γ.equations P) σ) {u : Nat → Nat} {T : Nat}
    (hadj : ∀ t < T, FreeLink P R Γ (u t) (u (t + 1)))
    (hturn : ∀ t, t + 2 ≤ T → u t ≠ u (t + 2)) (hhigh : ∀ t ≤ T, High h (σ (u t))) :
    (word P R h (σ (u T))).length ≤ (word P R h (σ (u 0))).length + S.length * h := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have hT : 0 < T := Nat.pos_of_ne_zero fun hT => by
    subst hT
    exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))
  obtain ⟨o₀, o₀', j₀, j₀', -⟩ := hadj 0 hT
  have hx : ∀ t, ∃ (o o' : Occurrence) (j j' : ι), t < T →
      FreeLinkAt P R Γ (u t) (u (t + 1)) o o' j j' := by
    intro t
    by_cases ht : t < T
    · obtain ⟨o, o', j, j', hl⟩ := hadj t ht
      exact ⟨o, o', j, j', fun _ => hl⟩
    · exact ⟨o₀, o₀', j₀, j₀', fun h' => absurd h' ht⟩
  choose o o' j j' hl using hx
  have htime : ∀ t, t + 1 < T →
      IsStep P R ⟨j (t + 1), (o' t).pos, (o (t + 1)).pos⟩ ∧
        varAt P (j (t + 1)) (o' t).pos = varAt P (j (t + 1)) (o (t + 1)).pos ∧
          j' t = j (t + 1) := by
    intro t ht
    have h₁ := hl t (by omega)
    have h₂ := hl (t + 1) ht
    obtain ⟨-, hj, hv⟩ := h₁.junction h₂
    have hne := h₁.pos_ne hΓ h₂ (hturn t (by omega))
    exact ⟨⟨hj ▸ h₁.pos', h₂.pos, hne⟩, hv, hj⟩
  have hstack : ∀ t < T,
      StackStep h (word P R h (σ (u t))) (word P R h (σ (u (t + 1)))) := by
    intro t ht
    rcases ((hl t ht).words hP hH hΓ hσ (hhigh t (by omega)) (hhigh (t + 1) ht)).1 with
      ⟨ψ, -, hψ, -, he⟩ | ⟨ψ, -, hψ, -, he⟩
    · exact Or.inl ⟨_, hψ, he⟩
    · exact Or.inr ⟨_, hψ, he⟩
  obtain ⟨a, b, hab, hbT, hcab, hsuf, hlen⟩ :=
    exists_pump (w := fun t => word P R h (σ (u t))) (c := fun t => (j t, (o t).pos))
      hstack (fun t ht => hSp _ _ (hl t ht).pos) hlt
  have hsuf' : ∀ t, a ≤ t → t ≤ b → word P R h (σ (u a)) <:+ word P R h (σ (u t)) := hsuf
  have hlen' : (word P R h (σ (u a))).length < (word P R h (σ (u b))).length := hlen
  have hcab' : (j a, (o a).pos) = (j b, (o b).pos) := hcab
  obtain ⟨hja, hfa⟩ := Prod.mk.inj hcab'
  obtain ⟨L', rfl⟩ : ∃ L', b = a + (L' + 1) := ⟨b - a - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s : Nat → List (OneVarTerm Symbol), ∀ k ≤ L' + 1,
      s k ++ word P R h (σ (u a)) = word P R h (σ (u (a + k))) :=
    ⟨fun k => (word P R h (σ (u (a + k)))).take
        ((word P R h (σ (u (a + k)))).length - (word P R h (σ (u a))).length),
      fun k hk => List.suffix_iff_eq_append.mp
        (hsuf' (a + k) (Nat.le_add_right _ _) (by omega))⟩
  obtain ⟨J, hJ⟩ : ∃ J : Nat → ι, ∀ k, J k = j (a + k) := ⟨_, fun _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Nat → Nat, ∀ k, X k = (o (a + k)).pos := ⟨_, fun _ => rfl⟩
  obtain ⟨E, hE0, hE⟩ : ∃ E : Nat → Nat, E 0 = (o' (a + L')).pos ∧
      ∀ k, E (k + 1) = (o' (a + k)).pos :=
    ⟨fun k => Nat.rec (motive := fun _ => Nat) (o' (a + L')).pos (fun k _ => (o' (a + k)).pos) k,
      rfl, fun _ => rfl⟩
  have hstepk : ∀ k < L' + 1, IsStep P R ⟨J k, E k, X k⟩ ∧
      varAt P (J k) (E k) = varAt P (J k) (X k) := by
    intro k hk
    rcases k with _ | k
    · rw [hJ, hX, hE0, Nat.add_zero, hja, hfa]
      exact ⟨(htime (a + L') (by omega)).1, (htime (a + L') (by omega)).2.1⟩
    · rw [hJ, hX, hE]
      exact ⟨(htime (a + k) (by omega)).1, (htime (a + k) (by omega)).2.1⟩
  have hnext : ∀ k < L' + 1, J ((k + 1) % (L' + 1)) = j (a + k + 1) ∧
      E ((k + 1) % (L' + 1)) = (o' (a + k)).pos := by
    intro k hk
    by_cases hk' : k + 1 < L' + 1
    · rw [Nat.mod_eq_of_lt hk', hJ, hE]
      exact ⟨rfl, rfl⟩
    · obtain rfl : k = L' := by omega
      rw [Nat.mod_self, hJ, hE0, Nat.add_zero]
      exact ⟨hja, rfl⟩
  refine not_satisfiesH_of_rising_cycle (L := L' + 1) (J := J) (E := E) (X := X) (s := s) hP
    (Nat.succ_pos _) (fun k hk => (hstepk k hk).1) (fun k hk => (hstepk k hk).2) ?_ ?_ ?_ ?_ ?_
    hS
  · intro k hk
    obtain ⟨hJ', hE'⟩ := hnext k hk
    rw [hJ', hE', hJ, hX]
    have hlk := hl (a + k) (by omega)
    obtain ⟨α, β, hα, hβ, hR, hc⟩ := hΓ.partners_of_linked hlk.linked
    rw [literal_eq_literalAt hlk.inst] at hα
    rw [literal_eq_literalAt hlk.inst', (htime (a + k) (by omega)).2.2] at hβ
    exact ⟨α, β, hα, hβ, hR, hc⟩
  · intro k hk
    obtain ⟨hJ', hE'⟩ := hnext k hk
    rw [hJ', hE', hJ, hX]
    have hlk := hl (a + k) (by omega)
    have hj' := (htime (a + k) (by omega)).2.2
    have h₁ := hs k (by omega)
    have h₂ := hs (k + 1) hk
    rcases (hlk.words hP hH hΓ hσ (hhigh _ (by omega)) (hhigh _ (by omega))).1 with
      ⟨ψ, hψ, -, hf, he⟩ | ⟨ψ, hψ, -, hf, he⟩
    · refine ⟨ψ, hψ, Or.inl ⟨hj' ▸ hf, hj' ▸ hlk.hasVar', ?_⟩⟩
      apply List.append_cancel_right (bs := word P R h (σ (u a)))
      rw [h₂, List.append_assoc, h₁]
      exact he
    · refine ⟨ψ, hψ, Or.inr ⟨hj' ▸ hf, hlk.hasVar, ?_⟩⟩
      apply List.append_cancel_right (bs := word P R h (σ (u a)))
      rw [h₁, List.append_assoc, h₂]
      exact he
  · have h₀ := congrArg List.length (hs 0 (Nat.zero_le _))
    rw [List.length_append, Nat.add_zero] at h₀
    exact List.eq_nil_of_length_eq_zero (by omega)
  · intro hn
    have h₁ := hs (L' + 1) (Nat.le_refl _)
    rw [hn, List.nil_append] at h₁
    rw [h₁] at hlen'
    exact Nat.lt_irrefl _ hlen'
  · intro φ hφ
    have h₁ := hs (L' + 1) (Nat.le_refl _)
    have hφ' : φ ∈ word P R h (σ (u (a + (L' + 1)))) := by
      rw [← h₁]
      exact List.mem_append_left _ hφ
    have hi := (isLetter_of_mem_word hφ').irreducible
    exact ⟨hi.hasVar, hi.ne_var⟩

/-- **The rise along free links, backwards** (row 6, *Pumping*): under (H), along a path of free
links that does not turn back and whose values are all high, the word of the first value has at
most `|S| h` more letters than that of the last (`rise_le` on the reversed path). -/
theorem rise_le_rev (hP : OneVariable P R) (hH : HeightsAtMost P R h) (hS : SatisfiesH P R)
    {S : List (ι × Nat)} (hSp : ∀ j p, PositionOn P R j p → (j, p) ∈ S)
    (hΓ : IsMatching P R Γ) (hσ : Solves (Γ.equations P) σ) {u : Nat → Nat} {T : Nat}
    (hadj : ∀ t < T, FreeLink P R Γ (u t) (u (t + 1)))
    (hturn : ∀ t, t + 2 ≤ T → u t ≠ u (t + 2)) (hhigh : ∀ t ≤ T, High h (σ (u t))) :
    (word P R h (σ (u 0))).length ≤ (word P R h (σ (u T))).length + S.length * h := by
  have hr := rise_le hP hH hS hSp hΓ hσ (u := fun t => u (T - t)) (T := T)
    (fun t ht => by
      have h₁ := (hadj (T - (t + 1)) (by omega)).symm
      rwa [show T - (t + 1) + 1 = T - t by omega] at h₁)
    (fun t ht he => hturn (T - (t + 2)) (by omega)
      (by rw [show T - (t + 2) + 2 = T - t by omega]; exact he.symm))
    (fun t _ => hhigh _ (Nat.sub_le _ _))
  simpa only [Nat.sub_self, Nat.sub_zero] using hr

/-- **A high value on a path to a value that is not high** (row 6, *Shortening*): under (H),
along a path of free links that does not turn back, from a high value to one that is not high,
the word of the first value has at most `h + |S| h` letters and its base is not high. The path is
followed up to its first value that is not high (`FreeLinkAt.word_of_low`), and back
(`rise_le_rev`, `base_eq_of_path`). -/
theorem word_le_of_path_low (hP : OneVariable P R) (hH : HeightsAtMost P R h)
    (hS : SatisfiesH P R) {S : List (ι × Nat)} (hSp : ∀ j p, PositionOn P R j p → (j, p) ∈ S)
    (hΓ : IsMatching P R Γ) (hσ : Solves (Γ.equations P) σ) {u : Nat → Nat} {T : Nat}
    (hadj : ∀ t < T, FreeLink P R Γ (u t) (u (t + 1)))
    (hturn : ∀ t, t + 2 ≤ T → u t ≠ u (t + 2)) (h0 : High h (σ (u 0)))
    (hT : ¬ High h (σ (u T))) :
    (word P R h (σ (u 0))).length ≤ h + S.length * h ∧ ¬ High h (base P R h (σ (u 0))) := by
  have hex : ∃ t, ¬ High h (σ (u t)) ∧ t ≤ T := ⟨T, hT, Nat.le_refl _⟩
  obtain ⟨n, hn, hnT, hlt⟩ : ∃ n, ¬ High h (σ (u n)) ∧ n ≤ T ∧ ∀ t < n, High h (σ (u t)) := by
    classical
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun t ht => ?_⟩
    by_contra hc
    exact Nat.find_min hex ht ⟨hc, Nat.le_trans (Nat.le_of_lt ht) (Nat.find_spec hex).2⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero => exact absurd h0 hn
    | succ m => exact ⟨m, rfl⟩
  obtain ⟨o, o', j, j', hl⟩ := hadj m (by omega)
  obtain ⟨hw, hb⟩ := hl.word_of_low hP hH hΓ hσ (hlt m (Nat.lt_succ_self m)) hn
  have hpath : ∀ t ≤ m, High h (σ (u t)) := fun t ht => hlt t (Nat.lt_succ_of_le ht)
  have hr := rise_le_rev hP hH hS hSp hΓ hσ (T := m) (fun t ht => hadj t (by omega))
    (fun t ht => hturn t (by omega)) hpath
  have hbase := base_eq_of_path hP hH hΓ hσ (T := m) (fun t ht => hadj t (by omega)) hpath m
    (Nat.le_refl _)
  refine ⟨by omega, ?_⟩
  rw [← hbase]
  exact hb

end Paths

end Matchings
end Contraction
