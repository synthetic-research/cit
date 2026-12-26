import Mathlib.Data.Finset.Prod
import TranscendentalSyntaxMathlib.Width.OneVariableLinks

/-!
# The words of the values of row 6, and stack pumping

Paper IV (Resources), Appendix A.6, "Row 6: one variable", the parts *Levels* and *Pumping*, for
the programmes of row 6 of Table 5 of Theorem 7.12 (RES-082).

* **Stack pumping** (`StackStep`, `exists_pump`): along words `w 0, …, w T`, each of which pushes
  at most `K` letters on the one before or pops at most `K` letters from it, with labels `c t`
  from a list `S`, a rise of more than `|S| K` letters gives two times `a < b < T` with one label
  at which `w b` is `w a` with letters pushed on it, while `w a` stays at the bottom of every word
  in between. The times are the last ones at which the word has at most `ℓ` letters, for more
  levels `ℓ` than there are pairs of a label and an offset below `K`.
* **High values and their words** (`High`, `LetterBefore`, `Peels`, `word`, `base`): a value is
  high when its height is more than `3h`. A high value is `φ[g'/y]` for at most one letter `φ`
  and one `g'` (`LetterBefore.unique`), as two different letters have common values of height at
  most `3h`, and a letter is injective. Peeling that letter while the value is high writes each
  value as its word of letters applied to its base (`Peels.eq`, `word_subst_base`), in one way
  (`Peels.unique`).
* **Words along free links** (`word_of_high`, `word_of_low`): when `g = ψ[g'/y]` for a term `ψ`
  with `y` whose chosen factors are letters, the word of `g` is that of `g'` with the factors of
  `ψ` pushed on it, with the same base, if `g'` is high; it has at most as many letters as `ψ`
  has factors, with a base that is not high, if `g'` is not high.
* **A closed stack is impossible** (`false_of_stack`): values that follow the pushes and pops of
  words of terms in `y` other than `y`, from the empty word to a word that is not empty, cannot
  come back to their first value, as such a word raises every value.

**Differences from the paper.** The paper calls a value high when its size is more than `m_6`;
here its height is more than `3h`, the bound of `Width/OneVariableLinks.lean` for the common
values of two letters and for the values of the links that are not free. The paper pumps a letter
automaton with `n_6` states, one letter per transition, by the argument of Lemma 7.7(3); here
the stack argument is applied to the words of the values along a path of free links, each link
pushing or popping at most `h` letters, with the positions on `R` as labels; a rise is then at
most `|pos| h` letters, where the paper's is at most `n_6`.

Uses, from the core: `Clause`, `ProtectedFork.height`, `Term` and `Term.Absent`. From this package:
`Width/Matchings.lean` (`HeightsAtMost`), `Width/OneVariableLinks.lean` (`OneVarTerm.factorsOf`,
`OneVarTerm.prod_factorsOf`; `IsLetter` with `height_le`, `height_subst_le` and `irreducible`) and
`Width/OneVariableTerms.lean` (`OneVarTerm` with `HasVar`, `hasVar_prod`, `height_subst_prod_le`,
`Irreducible.hasVar`, `Irreducible.ne_var`, `le_height_subst`, `length_le_height_prod`,
`lt_height_subst`, `pair`, `prod`, `prod_append`, `prod_cons`, `prod_nil`, `subst`,
`subst_injective`, `subst_mul`, `subst_var`, `symbol` and `var`). From Mathlib: `Finset.card`,
`Finset.card_product`, `Finset.card_range`, `Finset.exists_ne_map_eq_of_card_lt_of_maps_to`,
`Finset.mem_product`, `Finset.mem_range`, `Finset.range`, `List.mem_toFinset`, `List.toFinset`,
`List.toFinset_card_le`, `Nat.findGreatest`, `Nat.findGreatest_is_greatest`, `Nat.findGreatest_le`,
`Nat.findGreatest_spec` and `Nat.le_findGreatest`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax OneVarTerm

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Stack pumping -/

section Pumping

variable {α : Type*} {β : Type*}

/-- **A stack step** of at most `K` letters: `w'` is `w` with at most `K` letters pushed on its
front, or `w` is `w'` with at most `K` letters pushed on its front. -/
def StackStep (K : Nat) (w w' : List α) : Prop :=
  (∃ F : List α, F.length ≤ K ∧ w' = F ++ w) ∨ (∃ F : List α, F.length ≤ K ∧ w = F ++ w')

/-- **The last times at most a length**: for words `w 0, …, w T`, a time `tl ℓ ≤ T` for each
level `ℓ` from `|w 0|` on, the last one at which the word has at most `ℓ` letters. -/
theorem exists_lastTimes (w : Nat → List α) (T : Nat) :
    ∃ tl : Nat → Nat, (∀ ℓ, tl ℓ ≤ T) ∧ (∀ ℓ, (w 0).length ≤ ℓ → (w (tl ℓ)).length ≤ ℓ) ∧
      (∀ ℓ s, tl ℓ < s → s ≤ T → ℓ < (w s).length) ∧
        ∀ ℓ ℓ', ℓ ≤ ℓ' → (w 0).length ≤ ℓ → tl ℓ ≤ tl ℓ' := by
  classical
  refine ⟨fun ℓ => Nat.findGreatest (fun t => (w t).length ≤ ℓ) T, fun ℓ => Nat.findGreatest_le T,
    fun ℓ hℓ => Nat.findGreatest_spec (P := fun t => (w t).length ≤ ℓ) (Nat.zero_le T) hℓ,
    fun ℓ s h₁ h₂ => Nat.lt_of_not_le
      (Nat.findGreatest_is_greatest (P := fun t => (w t).length ≤ ℓ) h₁ h₂),
    fun ℓ ℓ' hle hℓ => Nat.le_findGreatest (Nat.findGreatest_le T) ?_⟩
  exact Nat.le_trans (Nat.findGreatest_spec (P := fun t => (w t).length ≤ ℓ) (Nat.zero_le T) hℓ)
    hle

/-- **Stack pumping** (Paper IV, Appendix A.6, row 6, *Pumping*, by the argument of Lemma
7.7(3)): along words that push or pop at most `K` letters at each step, labelled from `S`, a rise
of more than `|S| K` letters gives times `a < b < T` with one label, such that `w a` is at the
bottom of every word from `a` to `b` and `w b` is longer than `w a`. -/
theorem exists_pump {w : Nat → List α} {c : Nat → β} {S : List β} {K T : Nat}
    (hstep : ∀ t < T, StackStep K (w t) (w (t + 1))) (hc : ∀ t < T, c t ∈ S)
    (hrise : (w 0).length + S.length * K < (w T).length) :
    ∃ a b, a < b ∧ b < T ∧ c a = c b ∧ (∀ t, a ≤ t → t ≤ b → w a <:+ w t) ∧
      (w a).length < (w b).length := by
  classical
  obtain ⟨tl, hle, hspec, hafter, hmono⟩ := exists_lastTimes w T
  have hlt : ∀ ℓ, (w 0).length ≤ ℓ → ℓ < (w T).length → tl ℓ < T := by
    intro ℓ h₀ hT
    rcases Nat.lt_or_ge (tl ℓ) T with h | h
    · exact h
    · have h' := hspec ℓ h₀
      rw [Nat.le_antisymm (hle ℓ) h] at h'
      omega
  have hoff : ∀ ℓ, (w 0).length ≤ ℓ → ℓ < (w T).length → ℓ < (w (tl ℓ)).length + K := by
    intro ℓ h₀ hT
    have ht := hlt ℓ h₀ hT
    have h₁ := hafter ℓ (tl ℓ + 1) (Nat.lt_succ_self _) ht
    have h₂ := hspec ℓ h₀
    rcases hstep (tl ℓ) ht with ⟨F, hF, he⟩ | ⟨F, hF, he⟩
    · rw [he, List.length_append] at h₁
      omega
    · have h₃ := congrArg List.length he
      rw [List.length_append] at h₃
      omega
  have hsuf : ∀ ℓ, (w 0).length ≤ ℓ → ∀ k, tl ℓ + k ≤ T → w (tl ℓ) <:+ w (tl ℓ + k) := by
    intro ℓ h₀ k
    induction k with
    | zero => intro _; exact List.suffix_refl _
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      rcases hstep (tl ℓ + k) (by omega) with ⟨F, -, he⟩ | ⟨F, -, he⟩
      · rw [← Nat.add_assoc, he]
        exact ih.trans (List.suffix_append F _)
      · have h₁ : w (tl ℓ + (k + 1)) <:+ w (tl ℓ + k) := by
          rw [he, ← Nat.add_assoc]
          exact List.suffix_append F _
        have h₂ := hafter ℓ (tl ℓ + (k + 1)) (by omega) hk
        exact List.suffix_of_suffix_length_le ih h₁ (by have := hspec ℓ h₀; omega)
  have hmaps : ∀ i ∈ Finset.range ((w T).length - (w 0).length),
      (fun i => (c (tl ((w 0).length + i)),
        (w 0).length + i - (w (tl ((w 0).length + i))).length)) i ∈
          S.toFinset ×ˢ Finset.range K := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h₀ : (w 0).length ≤ (w 0).length + i := Nat.le_add_right _ _
    have hT : (w 0).length + i < (w T).length := by omega
    refine Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (hc _ (hlt _ h₀ hT)), ?_⟩
    have h₁ := hoff _ h₀ hT
    have h₂ := hspec _ h₀
    exact Finset.mem_range.mpr (by dsimp only; omega)
  have hcard : (S.toFinset ×ˢ Finset.range K).card <
      (Finset.range ((w T).length - (w 0).length)).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have h₁ := Nat.mul_le_mul_right K (List.toFinset_card_le S)
    omega
  have hkey : ∀ ℓ₁ ℓ₂, (w 0).length ≤ ℓ₁ → ℓ₂ < (w T).length → ℓ₁ < ℓ₂ →
      c (tl ℓ₁) = c (tl ℓ₂) → ℓ₁ - (w (tl ℓ₁)).length = ℓ₂ - (w (tl ℓ₂)).length →
      ∃ a b, a < b ∧ b < T ∧ c a = c b ∧ (∀ t, a ≤ t → t ≤ b → w a <:+ w t) ∧
        (w a).length < (w b).length := by
    intro ℓ₁ ℓ₂ h₀ hT h₁₂ hc₁₂ ho
    have hs₁ := hspec ℓ₁ h₀
    have hs₂ := hspec ℓ₂ (by omega)
    have hab := hmono ℓ₁ ℓ₂ (Nat.le_of_lt h₁₂) h₀
    have hlen : (w (tl ℓ₁)).length < (w (tl ℓ₂)).length := by omega
    have hne : tl ℓ₁ ≠ tl ℓ₂ := fun e => by rw [e] at hlen; exact Nat.lt_irrefl _ hlen
    refine ⟨tl ℓ₁, tl ℓ₂, Nat.lt_of_le_of_ne hab hne, hlt ℓ₂ (by omega) hT, hc₁₂,
      fun t ht₁ ht₂ => ?_, hlen⟩
    have := hsuf ℓ₁ h₀ (t - tl ℓ₁) (by have := hle ℓ₂; omega)
    rwa [Nat.add_sub_cancel' ht₁] at this
  obtain ⟨i, hi, i', hi', hne, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hi₁ := Finset.mem_range.mp hi
  have hi₂ := Finset.mem_range.mp hi'
  obtain ⟨hc', ho⟩ := Prod.mk.inj hf
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hkey _ _ (Nat.le_add_right _ _) (by omega) (by omega) hc' ho
  · exact hkey _ _ (Nat.le_add_right _ _) (by omega) (by omega) hc'.symm ho.symm

end Pumping

/-! ## High values and their words -/

section Words

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (h : Nat)

/-- **A high value** (Paper IV, Appendix A.6, row 6, *Levels*): a term (in use, a ground value)
of height more than `3h`. -/
def High (g : Term Symbol) : Prop :=
  3 * h < ProtectedFork.height g

/-- **The letter before a high value** (row 6, *Levels*): `g = φ[g'/y]` for a letter `φ`, with
`g` high; `g'` is the paper's predecessor of `g`. -/
def LetterBefore (g : Term Symbol) (φ : OneVarTerm Symbol) (g' : Term Symbol) : Prop :=
  High h g ∧ IsLetter P R φ ∧ g = φ.subst g'

/-- **Peeling a value** (row 6, *Levels*): `Peels g w b` when removing the letter before the value,
as long as it is high and has one, removes the letters of `w` in order and ends at `b`. -/
inductive Peels : Term Symbol → List (OneVarTerm Symbol) → Term Symbol → Prop
  /-- A value without a letter before it is its own base, with the empty word. -/
  | stop {g : Term Symbol} : (∀ φ g', ¬ LetterBefore P R h g φ g') → Peels g [] g
  /-- The letter before a value, then the word of its predecessor. -/
  | step {g g' b : Term Symbol} {φ : OneVarTerm Symbol} {w : List (OneVarTerm Symbol)} :
      LetterBefore P R h g φ g' → Peels g' w b → Peels g (φ :: w) b

variable {P R h}

/-- **A high value has at most one letter before it** (row 6, *Levels*): two different letters
have common values of height at most `3h`, and a letter is injective. -/
theorem LetterBefore.unique (hH : HeightsAtMost P R h) {g g₁ g₂ : Term Symbol}
    {φ₁ φ₂ : OneVarTerm Symbol} (h₁ : LetterBefore P R h g φ₁ g₁)
    (h₂ : LetterBefore P R h g φ₂ g₂) : φ₁ = φ₂ ∧ g₁ = g₂ := by
  obtain ⟨hg, hl₁, he₁⟩ := h₁
  obtain ⟨-, hl₂, he₂⟩ := h₂
  by_cases hne : φ₁ = φ₂
  · subst hne
    exact ⟨rfl, subst_injective hl₁.irreducible.hasVar (he₁.symm.trans he₂)⟩
  · have h₃ := hl₁.height_subst_le hH hl₂ hne (he₁.symm.trans he₂)
    rw [← he₁] at h₃
    exact absurd hg (Nat.not_lt.mpr h₃)

/-- A peeled value is its word applied to its base. -/
theorem Peels.eq {g b : Term Symbol} {w : List (OneVarTerm Symbol)} (hp : Peels P R h g w b) :
    g = (prod w).subst b := by
  induction hp with
  | stop _ => rw [prod_nil, subst_var]
  | step hl _ ih =>
    rw [prod_cons, subst_mul, ← ih]
    exact hl.2.2

/-- The word of a peeled value is made of letters. -/
theorem Peels.letters {g b : Term Symbol} {w : List (OneVarTerm Symbol)}
    (hp : Peels P R h g w b) : ∀ φ ∈ w, IsLetter P R φ := by
  induction hp with
  | stop _ => exact fun _ hφ => nomatch hφ
  | step hl _ ih =>
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact hl.2.1
    · exact ih φ hφ

/-- **Peeling is unique** (row 6, *Levels*): a value has one word and one base. -/
theorem Peels.unique (hH : HeightsAtMost P R h) {g b b' : Term Symbol}
    {w w' : List (OneVarTerm Symbol)} (hp : Peels P R h g w b) (hp' : Peels P R h g w' b') :
    w = w' ∧ b = b' := by
  induction hp generalizing w' b' with
  | stop hn =>
    cases hp' with
    | stop _ => exact ⟨rfl, rfl⟩
    | step hl _ => exact absurd hl (hn _ _)
  | step hl _ ih =>
    cases hp' with
    | stop hn => exact absurd hl (hn _ _)
    | step hl' hp'' =>
      obtain ⟨rfl, rfl⟩ := hl.unique hH hl'
      obtain ⟨rfl, rfl⟩ := ih hp''
      exact ⟨rfl, rfl⟩

/-- **Every value peels** (row 6, *Levels*): the predecessor of a value is lower, as a letter has
`y` and is not `y`, so peeling ends. -/
theorem exists_peels (g : Term Symbol) : ∃ w b, Peels P R h g w b := by
  induction hn : ProtectedFork.height g using Nat.strongRecOn generalizing g with
  | _ n ih =>
    by_cases hl : ∃ φ g', LetterBefore P R h g φ g'
    · obtain ⟨φ, g', hl⟩ := hl
      have hlt : ProtectedFork.height g' < n := by
        rw [← hn, hl.2.2]
        exact lt_height_subst g' hl.2.1.irreducible.hasVar hl.2.1.irreducible.ne_var
      obtain ⟨w, b, hp⟩ := ih _ hlt g' rfl
      exact ⟨φ :: w, b, .step hl hp⟩
    · exact ⟨[], g, .stop fun φ g' h' => hl ⟨φ, g', h'⟩⟩

variable (P R h) in
/-- **The word of a value** (row 6, *Levels*): the letters peeled from it, outermost first. -/
noncomputable def word (g : Term Symbol) : List (OneVarTerm Symbol) :=
  Classical.choose (exists_peels (P := P) (R := R) (h := h) g)

variable (P R h) in
/-- **The base of a value** (row 6, *Levels*): what remains of it after peeling. -/
noncomputable def base (g : Term Symbol) : Term Symbol :=
  Classical.choose (Classical.choose_spec (exists_peels (P := P) (R := R) (h := h) g))

/-- A value peels into its word and its base. -/
theorem peels_word (g : Term Symbol) : Peels P R h g (word P R h g) (base P R h g) :=
  Classical.choose_spec (Classical.choose_spec (exists_peels (P := P) (R := R) (h := h) g))

/-- Any peeling of a value gives its word and its base. -/
theorem Peels.word_eq (hH : HeightsAtMost P R h) {g b : Term Symbol}
    {w : List (OneVarTerm Symbol)} (hp : Peels P R h g w b) :
    word P R h g = w ∧ base P R h g = b :=
  (peels_word g).unique hH hp

/-- A value is its word applied to its base. -/
theorem word_subst_base (g : Term Symbol) : (prod (word P R h g)).subst (base P R h g) = g :=
  (peels_word g).eq.symm

/-- The word of a value is made of letters. -/
theorem isLetter_of_mem_word {g : Term Symbol} {φ : OneVarTerm Symbol}
    (hφ : φ ∈ word P R h g) : IsLetter P R φ :=
  (peels_word g).letters φ hφ

/-- A value has height at most `h` times the length of its word, plus the height of its base. -/
theorem height_le_word (hH : HeightsAtMost P R h) (g : Term Symbol) :
    ProtectedFork.height g ≤ (word P R h g).length * h + ProtectedFork.height (base P R h g) := by
  have h₁ := height_subst_prod_le (k := h) (base P R h g) (l := word P R h g)
    fun φ hφ => (isLetter_of_mem_word hφ).height_le hH
  rwa [word_subst_base] at h₁

/-- **Letters pushed on a high value** (row 6, *Pumping*): `(prod F)[g'/y]` peels into `F` before
the word of `g'`, with the base of `g'`. -/
theorem peels_push {g' b : Term Symbol} {w : List (OneVarTerm Symbol)} (hg : High h g')
    (hp : Peels P R h g' w b) : ∀ {F : List (OneVarTerm Symbol)}, (∀ φ ∈ F, IsLetter P R φ) →
      Peels P R h ((prod F).subst g') (F ++ w) b
  | [], _ => hp
  | φ :: F, hF => by
    have hr := peels_push hg hp (F := F) fun ψ hψ => hF ψ (List.mem_cons_of_mem _ hψ)
    have hφ := hF φ List.mem_cons_self
    have h₁ := le_height_subst g'
      (hasVar_prod fun ψ hψ => (hF ψ (List.mem_cons_of_mem _ hψ)).irreducible.hasVar)
    have h₂ := le_height_subst ((prod F).subst g') hφ.irreducible.hasVar
    refine .step ⟨?_, hφ, by rw [prod_cons, subst_mul]⟩ hr
    show 3 * h < ProtectedFork.height ((prod (φ :: F)).subst g')
    rw [prod_cons, subst_mul]
    exact Nat.lt_of_lt_of_le hg (Nat.le_trans h₁ h₂)

/-- **Letters pushed on a value that is not high** (row 6, *Shortening*): `(prod F)[g'/y]` peels
into at most `|F|` letters and a base that is not high. -/
theorem exists_peels_low {g' : Term Symbol} (hg : ¬ High h g') :
    ∀ {F : List (OneVarTerm Symbol)}, (∀ φ ∈ F, IsLetter P R φ) →
      ∃ w b, Peels P R h ((prod F).subst g') w b ∧ w.length ≤ F.length ∧ ¬ High h b
  | [], _ => ⟨[], g', .stop fun _ _ hl => hg hl.1, Nat.le_refl _, hg⟩
  | φ :: F, hF => by
    obtain ⟨w, b, hp, hw, hb⟩ :=
      exists_peels_low hg (F := F) fun ψ hψ => hF ψ (List.mem_cons_of_mem _ hψ)
    by_cases hhi : High h ((prod (φ :: F)).subst g')
    · refine ⟨φ :: w, b, .step ⟨hhi, hF φ List.mem_cons_self, by rw [prod_cons, subst_mul]⟩ hp,
        ?_, hb⟩
      simp only [List.length_cons]
      omega
    · exact ⟨[], _, .stop fun _ _ hl => hhi hl.1, Nat.zero_le _, hhi⟩

/-- **The word along a free link from a high value** (row 6, *Pumping*): if `g = ψ[g'/y]` for `ψ`
with `y` whose chosen factors are letters, and `g'` is high, the word of `g` is the factors of
`ψ` before the word of `g'`, and the two bases agree. -/
theorem word_of_high (hH : HeightsAtMost P R h) {ψ : OneVarTerm Symbol} (hψ : ψ.HasVar)
    (hF : ∀ φ ∈ factorsOf ψ, IsLetter P R φ) {g g' : Term Symbol} (hg : High h g')
    (he : g = ψ.subst g') :
    word P R h g = factorsOf ψ ++ word P R h g' ∧ base P R h g = base P R h g' := by
  have hp := peels_push hg (peels_word g') hF
  rw [prod_factorsOf hψ, ← he] at hp
  exact hp.word_eq hH

/-- **The word along a free link from a low value** (row 6, *Shortening*): if `g = ψ[g'/y]` for
`ψ` with `y` whose chosen factors are letters, and `g'` is not high, the word of `g` has at most
as many letters as `ψ` has chosen factors, and its base is not high. -/
theorem word_of_low (hH : HeightsAtMost P R h) {ψ : OneVarTerm Symbol} (hψ : ψ.HasVar)
    (hF : ∀ φ ∈ factorsOf ψ, IsLetter P R φ) {g g' : Term Symbol} (hg : ¬ High h g')
    (he : g = ψ.subst g') :
    (word P R h g).length ≤ (factorsOf ψ).length ∧ ¬ High h (base P R h g) := by
  obtain ⟨w, b, hp, hw, hb⟩ := exists_peels_low hg hF
  rw [prod_factorsOf hψ, ← he] at hp
  obtain ⟨rfl, rfl⟩ := hp.word_eq hH
  exact ⟨hw, hb⟩

end Words

/-! ## Closed stacks, and ground values -/

/-- **A closed stack of values is impossible** (Paper IV, Appendix A.6, row 6, *Pumping*): values
`Y 0, …, Y L` that follow words `s 0 = [], …, s L` of terms with `y` other than `y`, at each step
a word `F` of terms with `y` being pushed on the word and its product applied to the value before,
or popped from the word with the value before being its product applied to the next value, are
`s k` applied to `Y 0` (by injectivity on pops), so they cannot come back to `Y 0` with a word
`s L` that is not empty. -/
theorem false_of_stack {L : Nat} {s : Nat → List (OneVarTerm Symbol)} {Y : Nat → Term Symbol}
    (hl : ∀ φ ∈ s L, φ.HasVar ∧ φ ≠ .var)
    (hstep : ∀ k < L, ∃ F : List (OneVarTerm Symbol), (∀ φ ∈ F, φ.HasVar) ∧
      ((s (k + 1) = F ++ s k ∧ Y (k + 1) = (prod F).subst (Y k)) ∨
        (s k = F ++ s (k + 1) ∧ Y k = (prod F).subst (Y (k + 1)))))
    (h0 : s 0 = []) (hL : s L ≠ []) (hY : Y L = Y 0) : False := by
  have key : ∀ k ≤ L, Y k = (prod (s k)).subst (Y 0) := by
    intro k hk
    induction k with
    | zero => rw [h0, prod_nil, subst_var]
    | succ k ih =>
      have ih := ih (Nat.le_of_succ_le hk)
      obtain ⟨F, hF, hst⟩ := hstep k (Nat.lt_of_succ_le hk)
      rcases hst with ⟨hs, hy⟩ | ⟨hs, hy⟩
      · rw [hy, ih, hs, prod_append, subst_mul]
      · rw [hs, prod_append, subst_mul, hy] at ih
        exact subst_injective (hasVar_prod hF) ih
  have hne : prod (s L) ≠ .var := by
    intro he
    have h₁ := length_le_height_prod hl
    rw [he] at h₁
    have h₂ : (s L).length ≤ 0 := h₁
    exact hL (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₂))
  have h₁ := lt_height_subst (Y 0) (hasVar_prod fun φ hφ => (hl φ hφ).1) hne
  rw [← key L (Nat.le_refl L), hY] at h₁
  exact Nat.lt_irrefl _ h₁

namespace OneVarTerm

/-- A term in `y` with a ground term in place of `y` is ground. -/
theorem absent_subst {x : Nat} {g : Term Symbol} (hg : Term.Absent x g) :
    ∀ t : OneVarTerm Symbol, Term.Absent x (t.subst g)
  | .var => hg
  | .symbol _ => trivial
  | .pair a b => ⟨absent_subst hg a, absent_subst hg b⟩

end OneVarTerm

end Matchings
end Contraction
