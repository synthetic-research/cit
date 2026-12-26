import TranscendentalSyntax.Terms.Size
import TranscendentalSyntax.Terms.Unification.PrincipalUnifier

/-!
# Pure terms and their factors

Paper IV (Resources), Appendix A.6, "Row 5: pure terms": a term is *pure* when its leaves are all
one variable `y`. For pure terms `t` and `t'`, the product `t t' := t[t'/y]` is associative, with
unit `y`, and heights add. A pure term other than `y` is *irreducible* when it is not the product
of two pure terms other than `y`, and a ground term `g` is a *tail* when `g = t[g'/y]`, for a pure
`t` and a ground `g'`, only with `t = y`.

* **Pure terms** (`PureTerm`): a pure term is its shape, a binary tree, whose leaves the variable
  fills; `t[g/y]` is `PureTerm.subst t g`, for any term `g`, and the product is `PureTerm.mul`
  (`subst_mul`, `mul_assoc`, `var_mul`, `mul_var`). Heights add (`height_subst`, `height_mul`).
* **Lemma "Right factors"** (`PureTerm.right_factor_of_nodes_le`, and
  `PureTerm.right_factor_of_height_le` with the heights compared instead of the sizes): if
  `t[g/y] = t'[g'/y]` for pure `t` and `t'` and `|g| ≤ |g'|`, then `g' = φ[g/y]` and `t = t' φ` for
  a pure `φ`; and `φ ↦ φ[g/y]` is injective (`PureTerm.subst_injective`). The terms `g` and `g'` may
  be any terms, so this is the first case of the lemma, ground `g` and `g'`, and its second case
  when `t` and `t'` are pure. The product of pure terms has its right factors too
  (`PureTerm.right_factor_mul`).
* **Unique factorisation** (`PureTerm.exists_factors`, `PureTerm.factors_unique`): every pure term
  is the product of a list of irreducible ones (`PureTerm.prod`), and of only one; `PureTerm.word`
  chooses it, and the word of a product is the concatenation of the words (`PureTerm.word_mul`).
  Each factor has a height at least `1` and at most that of the term (`PureTerm.length_word_le`,
  `PureTerm.height_le_of_mem_word`).
* **Tails** (`PureTerm.IsTail`, `PureTerm.exists_tail`, `PureTerm.tail_unique`): every ground term
  is `t[g₀/y]` for a pure `t` and a tail `g₀`, and both are unique; `PureTerm.tailOf` chooses them,
  and `PureTerm.tailOf_subst` gives them for `s[g/y]` from those of `g`.

The paper's polynomial-time search for the factors is not formalised: the factors and the tail are
chosen, as the proof of row 5 (`Width/PureArguments.lean`) needs only their existence and
uniqueness.

Uses, from the core: `Term`, `Term.subst`, `Term.Absent`, `ResourceOverlay.nodes` and
`ProtectedFork.height`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourceOverlay ProtectedFork

universe v

/-- **A pure term** (Paper IV, Appendix A.6, "Row 5: pure terms"): a term whose leaves are all one
variable `y`, given by its shape: `y` itself, or a pair of pure terms. -/
inductive PureTerm where
  /-- The variable `y`. -/
  | var : PureTerm
  /-- A pair of pure terms. -/
  | pair : PureTerm → PureTerm → PureTerm
  deriving DecidableEq, Repr

namespace PureTerm

variable {Symbol : Type v}

/-! ## Substitution, product and height -/

/-- **`t[g/y]`**: the term `t` with `g` at each of its leaves. -/
def subst : PureTerm → Term Symbol → Term Symbol
  | .var, g => g
  | .pair a b, g => .pair (a.subst g) (b.subst g)

/-- **The product** `t t' := t[t'/y]` of two pure terms. -/
def mul : PureTerm → PureTerm → PureTerm
  | .var, t' => t'
  | .pair a b, t' => .pair (a.mul t') (b.mul t')

/-- **The height** of a pure term: `0` for `y`, and one more than the larger of the two heights
for a pair. -/
def height : PureTerm → Nat
  | .var => 0
  | .pair a b => 1 + max a.height b.height

/-- `y[g/y] = g`. -/
@[simp] theorem subst_var (g : Term Symbol) : PureTerm.var.subst g = g := rfl

/-- `(a, b)[g/y] = (a[g/y], b[g/y])`. -/
@[simp] theorem subst_pair (a b : PureTerm) (g : Term Symbol) :
    (PureTerm.pair a b).subst g = .pair (a.subst g) (b.subst g) := rfl

/-- `y` is a left unit of the product. -/
@[simp] theorem var_mul (t : PureTerm) : PureTerm.var.mul t = t := rfl

/-- The product of a pair is the pair of the products. -/
@[simp] theorem pair_mul (a b t : PureTerm) :
    (PureTerm.pair a b).mul t = .pair (a.mul t) (b.mul t) := rfl

/-- `y` is a right unit of the product. -/
@[simp] theorem mul_var : ∀ t : PureTerm, t.mul .var = t
  | .var => rfl
  | .pair a b => by rw [pair_mul, mul_var a, mul_var b]

/-- **The product is the substitution**: `(t t')[g/y] = t[t'[g/y]/y]`. -/
theorem subst_mul (t' : PureTerm) (g : Term Symbol) : ∀ t : PureTerm,
    (t.mul t').subst g = t.subst (t'.subst g)
  | .var => rfl
  | .pair a b => by rw [pair_mul, subst_pair, subst_pair, subst_mul t' g a, subst_mul t' g b]

/-- **The product is associative.** -/
theorem mul_assoc (b c : PureTerm) : ∀ a : PureTerm, (a.mul b).mul c = a.mul (b.mul c)
  | .var => rfl
  | .pair a₁ a₂ => by rw [pair_mul, pair_mul, pair_mul, mul_assoc b c a₁, mul_assoc b c a₂]

/-- **Substitution commutes** with a substitution of the variables of the term put in. -/
theorem subst_subst (ρ : Nat → Term Symbol) (g : Term Symbol) : ∀ t : PureTerm,
    Term.subst ρ (t.subst g) = t.subst (Term.subst ρ g)
  | .var => rfl
  | .pair a b => by
    rw [subst_pair, subst_pair, Term.subst_pair, subst_subst ρ g a, subst_subst ρ g b]

/-- **Heights add**: `hgt(t[g/y]) = hgt(t) + hgt(g)`, as every leaf of `t` is `y`. -/
theorem height_subst (g : Term Symbol) : ∀ t : PureTerm,
    ProtectedFork.height (t.subst g) = t.height + ProtectedFork.height g
  | .var => (Nat.zero_add _).symm
  | .pair a b => by
    rw [subst_pair]
    change 1 + max (ProtectedFork.height (a.subst g)) (ProtectedFork.height (b.subst g)) = _
    rw [height_subst g a, height_subst g b, Nat.add_max_add_right, height]
    omega

/-- **Heights add** in a product: `hgt(t t') = hgt(t) + hgt(t')`. -/
theorem height_mul (t' : PureTerm) : ∀ t : PureTerm, (t.mul t').height = t.height + t'.height
  | .var => (Nat.zero_add _).symm
  | .pair a b => by
    rw [pair_mul, height, height, height_mul t' a, height_mul t' b, Nat.add_max_add_right]
    omega

/-- A pure term other than `y` has a positive height. -/
theorem height_pos : ∀ {t : PureTerm}, t ≠ .var → 0 < t.height
  | .var, h => absurd rfl h
  | .pair _ _, _ => by rw [height]; omega

/-- A pure term of height `0` is `y`. -/
theorem eq_var_of_height_eq_zero : ∀ {t : PureTerm}, t.height = 0 → t = .var
  | .var, _ => rfl
  | .pair _ _, h => by rw [height] at h; omega

/-- Substitution does not decrease the size: `|g| ≤ |t[g/y]|`. -/
theorem nodes_le_subst (g : Term Symbol) : ∀ t : PureTerm, nodes g ≤ nodes (t.subst g)
  | .var => Nat.le_refl _
  | .pair a b => by
    rw [subst_pair]
    change nodes g ≤ 1 + nodes (a.subst g) + nodes (b.subst g)
    have := nodes_le_subst g a
    omega

/-- A pure term other than `y` increases the size: `|g| < |t[g/y]|`. -/
theorem nodes_lt_subst (g : Term Symbol) : ∀ {t : PureTerm}, t ≠ .var → nodes g < nodes (t.subst g)
  | .var, h => absurd rfl h
  | .pair a b, _ => by
    rw [subst_pair]
    change nodes g < 1 + nodes (a.subst g) + nodes (b.subst g)
    have := nodes_le_subst g a
    omega

/-! ## Lemma "Right factors" -/

/-- **`φ ↦ φ[g/y]` is injective** (Lemma "Right factors", last sentence, for pure `φ` and any
term `g`). -/
theorem subst_injective (g : Term Symbol) : ∀ {t t' : PureTerm}, t.subst g = t'.subst g → t = t'
  | .var, .var, _ => rfl
  | .var, .pair a b, h => by
    have h' := congrArg ProtectedFork.height h
    rw [subst_var, height_subst, height] at h'
    omega
  | .pair a b, .var, h => by
    have h' := congrArg ProtectedFork.height h
    rw [subst_var, height_subst, height] at h'
    omega
  | .pair a b, .pair a' b', h => by
    rw [subst_pair, subst_pair] at h
    injection h with ha hb
    rw [subst_injective g ha, subst_injective g hb]

/-- **Right factors**, for any `g` that is not a pure term other than `y` applied to `g'`: if
`t[g/y] = t'[g'/y]`, then `g' = φ[g/y]` and `t = t' φ` for a pure `φ`. -/
theorem right_factor {g g' : Term Symbol} (hg : ∀ s : PureTerm, g = s.subst g' → s = .var) :
    ∀ {t t' : PureTerm}, t.subst g = t'.subst g' → ∃ φ : PureTerm, g' = φ.subst g ∧ t = t'.mul φ
  | t, .var, h => ⟨t, h.symm, rfl⟩
  | .var, .pair a' b', h => absurd (hg _ h) fun h' => nomatch h'
  | .pair a b, .pair a' b', h => by
    rw [subst_pair, subst_pair] at h
    injection h with ha hb
    obtain ⟨φ, hφ, rfl⟩ := right_factor hg ha
    obtain ⟨φ', hφ', rfl⟩ := right_factor hg hb
    obtain rfl : φ = φ' := subst_injective g (hφ.symm.trans hφ')
    exact ⟨φ, hφ, rfl⟩

/-- **Lemma "Right factors"** (Paper IV, Appendix A.6, for pure `t` and `t'` and any terms `g` and
`g'`): if `t[g/y] = t'[g'/y]` and `|g| ≤ |g'|`, then `g' = φ[g/y]` and `t = t' φ` for a pure `φ`. -/
theorem right_factor_of_nodes_le {g g' : Term Symbol} (hgg : nodes g ≤ nodes g') {t t' : PureTerm}
    (h : t.subst g = t'.subst g') : ∃ φ : PureTerm, g' = φ.subst g ∧ t = t'.mul φ :=
  right_factor (fun s hs => by
    cases s with
    | var => rfl
    | pair a b =>
      have := nodes_lt_subst g' (t := .pair a b) fun h => nomatch h
      rw [← hs] at this
      omega) h

/-- **Lemma "Right factors"** with the heights compared instead of the sizes: if `t[g/y] =
t'[g'/y]` and `hgt(g) ≤ hgt(g')`, then `g' = φ[g/y]` and `t = t' φ` for a pure `φ`. -/
theorem right_factor_of_height_le {g g' : Term Symbol}
    (hgg : ProtectedFork.height g ≤ ProtectedFork.height g') {t t' : PureTerm}
    (h : t.subst g = t'.subst g') : ∃ φ : PureTerm, g' = φ.subst g ∧ t = t'.mul φ :=
  right_factor (fun s hs => by
    cases s with
    | var => rfl
    | pair a b =>
      have h1 := congrArg ProtectedFork.height hs
      rw [height_subst, height] at h1
      omega) h

/-- A pure term as a term over one symbol: `t[*/y]` for the symbol `*`. -/
def toTerm (t : PureTerm) : Term Unit := t.subst (.symbol ())

/-- The product over one symbol: `(t t')[*/y] = t[t'[*/y]/y]`. -/
theorem toTerm_mul (t t' : PureTerm) : (t.mul t').toTerm = t.subst t'.toTerm :=
  subst_mul t' _ t

/-- `t[*/y]` has the height of `t`. -/
theorem height_toTerm (t : PureTerm) : ProtectedFork.height t.toTerm = t.height := by
  rw [toTerm, height_subst]
  rfl

/-- **Right factors of a product**: if `t g = t' g'` for pure terms with `hgt(g) ≤ hgt(g')`, then
`g' = φ g` and `t = t' φ` for a pure `φ`. -/
theorem right_factor_mul {t t' g g' : PureTerm} (hgg : g.height ≤ g'.height)
    (h : t.mul g = t'.mul g') : ∃ φ : PureTerm, g' = φ.mul g ∧ t = t'.mul φ := by
  have h' : t.subst g.toTerm = t'.subst g'.toTerm := by
    rw [← toTerm_mul, ← toTerm_mul, h]
  obtain ⟨φ, hφ, ht⟩ :=
    right_factor_of_height_le (by rw [height_toTerm, height_toTerm]; exact hgg) h'
  refine ⟨φ, subst_injective (.symbol ()) ?_, ht⟩
  change g'.toTerm = (φ.mul g).toTerm
  rw [toTerm_mul]
  exact hφ

/-! ## Unique factorisation -/

/-- **An irreducible pure term**: one other than `y` that is not the product of two pure terms
other than `y`. -/
def Irreducible (t : PureTerm) : Prop :=
  t ≠ .var ∧ ∀ a b : PureTerm, t = a.mul b → a = .var ∨ b = .var

/-- **The product of a list** of pure terms, `φ₁ ⋯ φₙ`, and `y` for the empty list. -/
def prod : List PureTerm → PureTerm
  | [] => .var
  | φ :: w => φ.mul (prod w)

/-- The product of no factor is `y`. -/
@[simp] theorem prod_nil : prod [] = .var := rfl

/-- The product of `φ :: w` is `φ` times the product of `w`. -/
@[simp] theorem prod_cons (φ : PureTerm) (w : List PureTerm) : prod (φ :: w) = φ.mul (prod w) :=
  rfl

/-- The product of a concatenation is the product of the two products. -/
theorem prod_append (w' : List PureTerm) : ∀ w : List PureTerm,
    prod (w ++ w') = (prod w).mul (prod w')
  | [] => rfl
  | φ :: w => by rw [List.cons_append, prod_cons, prod_cons, prod_append w' w, mul_assoc]

/-- The product of `[φ]` is `φ`. -/
theorem prod_singleton (φ : PureTerm) : prod [φ] = φ := mul_var φ

/-- **Each irreducible factor has a height of at least `1`**, so a product of irreducible terms
has at least as large a height as it has factors. -/
theorem length_le_height_prod : ∀ {w : List PureTerm}, (∀ φ ∈ w, Irreducible φ) →
    w.length ≤ (prod w).height
  | [], _ => Nat.zero_le _
  | φ :: w, h => by
    rw [prod_cons, height_mul, List.length_cons]
    have h1 := height_pos (h φ List.mem_cons_self).1
    have h2 := length_le_height_prod fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ)
    omega

/-- Each factor of a product has at most the height of the product. -/
theorem height_le_height_prod : ∀ {w : List PureTerm} {φ : PureTerm}, φ ∈ w →
    φ.height ≤ (prod w).height
  | ψ :: w, φ, h => by
    rw [prod_cons, height_mul]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := height_le_height_prod h
      omega

/-- **Every pure term is a product of irreducible ones** (Paper IV, Appendix A.6, after Lemma
"Right factors"), by induction on its height. -/
theorem exists_factors (t : PureTerm) :
    ∃ w : List PureTerm, (∀ φ ∈ w, Irreducible φ) ∧ prod w = t := by
  induction hn : t.height using Nat.strongRecOn generalizing t with
  | _ n ih =>
    by_cases ht : t = .var
    · exact ⟨[], (fun _ h => nomatch h), ht.symm⟩
    by_cases hi : Irreducible t
    · exact ⟨[t], fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hi, prod_singleton t⟩
    have hab : ∃ a b : PureTerm, t = a.mul b ∧ a ≠ .var ∧ b ≠ .var :=
      Classical.byContradiction fun hno => hi ⟨ht, fun a b hab =>
        Classical.byContradiction fun hne =>
          hno ⟨a, b, hab, fun ha => hne (Or.inl ha), fun hb => hne (Or.inr hb)⟩⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := hab
    have hha := height_pos ha
    have hhb := height_pos hb
    rw [height_mul] at hn
    obtain ⟨wa, hwa, rfl⟩ := ih a.height (by omega) a rfl
    obtain ⟨wb, hwb, rfl⟩ := ih b.height (by omega) b rfl
    refine ⟨wa ++ wb, fun φ hφ => ?_, prod_append wb wa⟩
    rcases List.mem_append.mp hφ with h | h
    · exact hwa φ h
    · exact hwb φ h

/-- A list is empty or ends in a last member. -/
theorem eq_nil_or_append (w : List PureTerm) : w = [] ∨ ∃ u φ, w = u ++ [φ] := by
  rcases List.eq_nil_or_concat w with h | ⟨u, φ, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, φ, by rw [h, List.concat_eq_append]⟩

/-- Peeling the last factors: if `u φ = u' φ'` for irreducible `φ` and `φ'` with `hgt(φ) ≤
hgt(φ')`, then `φ = φ'` and `u = u'`. -/
theorem eq_of_mul_eq_mul {u u' φ φ' : PureTerm} (hφ : Irreducible φ) (hφ' : Irreducible φ')
    (hle : φ.height ≤ φ'.height) (h : u.mul φ = u'.mul φ') : φ = φ' ∧ u = u' := by
  obtain ⟨χ, hχ, hu⟩ := right_factor_mul hle h
  rcases hφ'.2 χ φ hχ with hc | hc
  · subst hc
    exact ⟨hχ.symm, by rw [hu, mul_var]⟩
  · exact absurd hc hφ.1

/-- **The factorisation is unique** (Paper IV, Appendix A.6, after Lemma "Right factors"): two
lists of irreducible pure terms with one product are equal. -/
theorem factors_unique : ∀ {w w' : List PureTerm}, (∀ φ ∈ w, Irreducible φ) →
    (∀ φ ∈ w', Irreducible φ) → prod w = prod w' → w = w' := by
  intro w w' hw hw' h
  induction hn : (prod w).height using Nat.strongRecOn generalizing w w' with
  | _ n ih =>
    rcases eq_nil_or_append w with rfl | ⟨u, φ, rfl⟩
    · rcases eq_nil_or_append w' with rfl | ⟨u', φ', rfl⟩
      · rfl
      · have h1 := length_le_height_prod hw'
        rw [← h, prod_nil, height, List.length_append] at h1
        simp at h1
    rcases eq_nil_or_append w' with rfl | ⟨u', φ', rfl⟩
    · have h1 := length_le_height_prod hw
      rw [h, prod_nil, height, List.length_append] at h1
      simp at h1
    have hu : ∀ ψ ∈ u, Irreducible ψ := fun ψ hψ => hw ψ (List.mem_append_left _ hψ)
    have hu' : ∀ ψ ∈ u', Irreducible ψ := fun ψ hψ => hw' ψ (List.mem_append_left _ hψ)
    have hφ : Irreducible φ := hw φ (List.mem_append_right _ List.mem_cons_self)
    have hφ' : Irreducible φ' := hw' φ' (List.mem_append_right _ List.mem_cons_self)
    rw [prod_append, prod_append, prod_singleton, prod_singleton] at h
    obtain ⟨hφφ, huu⟩ : φ = φ' ∧ prod u = prod u' := by
      rcases Nat.le_total φ.height φ'.height with hle | hle
      · exact eq_of_mul_eq_mul hφ hφ' hle h
      · obtain ⟨h1, h2⟩ := eq_of_mul_eq_mul hφ' hφ hle h.symm
        exact ⟨h1.symm, h2.symm⟩
    subst hφφ
    have hlt : (prod u).height < n := by
      rw [← hn, prod_append, prod_singleton, height_mul]
      have := height_pos hφ.1
      omega
    rw [ih _ hlt hu hu' huu rfl]

/-- **The word of a pure term**: its irreducible factors, in order, chosen (`exists_factors`) and
unique (`factors_unique`). -/
noncomputable def word (t : PureTerm) : List PureTerm := (exists_factors t).choose

/-- The factors in the word of a pure term are irreducible. -/
theorem irreducible_of_mem_word {t φ : PureTerm} (h : φ ∈ word t) : Irreducible φ :=
  (exists_factors t).choose_spec.1 φ h

/-- The product of the word of `t` is `t`. -/
@[simp] theorem prod_word (t : PureTerm) : prod (word t) = t := (exists_factors t).choose_spec.2

/-- Any list of irreducible factors of `t` is its word. -/
theorem eq_word {t : PureTerm} {w : List PureTerm} (hw : ∀ φ ∈ w, Irreducible φ)
    (h : prod w = t) : w = word t :=
  factors_unique hw (fun _ => irreducible_of_mem_word) (by rw [h, prod_word])

/-- **The word of a product** is the concatenation of the words. -/
theorem word_mul (s t : PureTerm) : word (s.mul t) = word s ++ word t :=
  (eq_word (fun φ hφ => (List.mem_append.mp hφ).elim irreducible_of_mem_word
    irreducible_of_mem_word) (by rw [prod_append, prod_word, prod_word])).symm

/-- A term has at most as many irreducible factors as its height. -/
theorem length_word_le (t : PureTerm) : (word t).length ≤ t.height := by
  have := length_le_height_prod fun _ => irreducible_of_mem_word (t := t)
  rwa [prod_word] at this

/-- Each irreducible factor of a term has at most its height. -/
theorem height_le_of_mem_word {t φ : PureTerm} (h : φ ∈ word t) : φ.height ≤ t.height := by
  have := height_le_height_prod h
  rwa [prod_word] at this

/-! ## Tails -/

/-- A pure term applied to a ground term is ground. -/
theorem absent_subst {g : Term Symbol} {x : Nat} (hg : Term.Absent x g) :
    ∀ t : PureTerm, Term.Absent x (t.subst g)
  | .var => hg
  | .pair a b => ⟨absent_subst hg a, absent_subst hg b⟩

/-- A ground term applied to by a pure term is the ground term of its argument. -/
theorem absent_of_absent_subst {g : Term Symbol} {x : Nat} :
    ∀ {t : PureTerm}, Term.Absent x (t.subst g) → Term.Absent x g
  | .var, h => h
  | .pair a _, h => absent_of_absent_subst (t := a) h.1

/-- **A tail** (Paper IV, Appendix A.6): a ground term `g` with `g = t[g'/y]`, for a pure `t` and a
ground `g'`, only when `t = y`. A symbol is a tail. -/
def IsTail (g : Term Symbol) : Prop :=
  (∀ x, Term.Absent x g) ∧
    ∀ (t : PureTerm) (g' : Term Symbol), (∀ x, Term.Absent x g') → g = t.subst g' → t = .var

/-- **Every ground term is a pure term applied to a tail** (Paper IV, Appendix A.6): take the tail
of least height. -/
theorem exists_tail {g : Term Symbol} (hg : ∀ x, Term.Absent x g) :
    ∃ (t : PureTerm) (g₀ : Term Symbol), IsTail g₀ ∧ g = t.subst g₀ := by
  induction hn : ProtectedFork.height g using Nat.strongRecOn generalizing g with
  | _ n ih =>
    by_cases ht : IsTail g
    · exact ⟨.var, g, ht, rfl⟩
    have h' : ∃ (s : PureTerm) (g' : Term Symbol), (∀ x, Term.Absent x g') ∧ g = s.subst g' ∧
        s ≠ .var :=
      Classical.byContradiction fun hno => ht ⟨hg, fun s g' hg' hs =>
        Classical.byContradiction fun hne => hno ⟨s, g', hg', hs, hne⟩⟩
    obtain ⟨s, g', hg', rfl, hs⟩ := h'
    have hlt : ProtectedFork.height g' < n := by
      rw [← hn, height_subst]
      have := height_pos hs
      omega
    obtain ⟨t, g₀, h₀, rfl⟩ := ih _ hlt hg' rfl
    exact ⟨s.mul t, g₀, h₀, (subst_mul t g₀ s).symm⟩

/-- **The tail and its pure term are unique** (Paper IV, Appendix A.6): if `t[g₀/y] = t'[g₀'/y]`
for tails `g₀` and `g₀'`, then `t = t'` and `g₀ = g₀'`. -/
theorem tail_unique {t t' : PureTerm} {g₀ g₀' : Term Symbol} (h₀ : IsTail g₀) (h₀' : IsTail g₀')
    (h : t.subst g₀ = t'.subst g₀') : t = t' ∧ g₀ = g₀' := by
  rcases Nat.le_total (ProtectedFork.height g₀) (ProtectedFork.height g₀') with hle | hle
  · obtain ⟨φ, hφ, ht⟩ := right_factor_of_height_le hle h
    obtain rfl := h₀'.2 φ g₀ h₀.1 hφ
    exact ⟨by rw [ht, mul_var], hφ.symm⟩
  · obtain ⟨φ, hφ, ht⟩ := right_factor_of_height_le hle h.symm
    obtain rfl := h₀.2 φ g₀' h₀'.1 hφ
    exact ⟨by rw [ht, mul_var], hφ⟩

open Classical in
/-- **The pure term and the tail of a ground term**, chosen (`exists_tail`) and unique
(`tail_unique`); `(y, g)` for a term that is not ground. -/
noncomputable def tailOf (g : Term Symbol) : PureTerm × Term Symbol :=
  if hg : ∀ x, Term.Absent x g then ((exists_tail hg).choose, (exists_tail hg).choose_spec.choose)
  else (.var, g)

/-- For a ground `g`, `(tailOf g).2` is a tail, and `g` is `(tailOf g).1` applied to it. -/
theorem tailOf_spec {g : Term Symbol} (hg : ∀ x, Term.Absent x g) :
    IsTail (tailOf g).2 ∧ g = (tailOf g).1.subst (tailOf g).2 := by
  unfold tailOf
  split
  · next h => exact (exists_tail h).choose_spec.choose_spec
  · next h => exact absurd hg h

/-- **The tail of `s[g/y]`**: the tail of `g`, under `s` times the pure term of `g`. -/
theorem tailOf_subst {g : Term Symbol} (hg : ∀ x, Term.Absent x g) (s : PureTerm) :
    tailOf (s.subst g) = (s.mul (tailOf g).1, (tailOf g).2) := by
  have hsg : ∀ x, Term.Absent x (s.subst g) := fun x => absent_subst (hg x) s
  obtain ⟨h₁, h₂⟩ := tailOf_spec hsg
  obtain ⟨h₃, h₄⟩ := tailOf_spec hg
  have h : (tailOf (s.subst g)).1.subst (tailOf (s.subst g)).2 =
      (s.mul (tailOf g).1).subst (tailOf g).2 := by
    rw [← h₂, subst_mul, ← h₄]
  obtain ⟨e₁, e₂⟩ := tail_unique h₁ h₃ h
  exact Prod.ext e₁ e₂

end PureTerm

end Matchings
end Contraction
