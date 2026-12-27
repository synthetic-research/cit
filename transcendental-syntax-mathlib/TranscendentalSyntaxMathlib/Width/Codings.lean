import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Tauto
import TranscendentalSyntax.Terms.Size
import TranscendentalSyntax.Terms.Unification.PrincipalRenaming

/-!
# Codings

Lemma 7.11, "Codings" (RES-081), of Paper IV (Resources) at main c21fa109, Section 7.6
("Comparing words"), with its proof in Appendix A.6.6, parts (1) to (3): a context places a term
at an address among fresh variables, two contexts unify according to their addresses, and codes
of words part. Parts (4) and (5), on tiles, are in `Width/CodingTiles.lean`.

* **Contexts** (`wrapAlong`, `kappa`): `κ_ω(t)` is `t` placed at the address `ω` among fresh
  variables, `κ_Λ(t) = t`, `κ_{1ω}(t) = (κ_ω(t), y)` and `κ_{2ω}(t) = (y, κ_ω(t))`, with a new
  variable `y` at each letter (`kappa_nil`, `kappa_cons_false`, `kappa_cons_true`).
* **(1)** (`kappa_append`): `κ_ω(κ_{ω'}(t)) = κ_{ωω'}(t)`.
* **(2)** (`kappa_solvable_of_not_prefix`, `kappa_solvable_iff_of_eq`,
  `kappa_solvable_iff_of_append`): for fresh variables (`FreshFor`), `κ_ω(t) ≐ κ_{ω'}(t')` is
  solvable if neither address is a prefix of the other; if the addresses are equal, exactly when
  `t ≐ t'` is; and if `ω'` is `ω` followed by `ζ`, exactly when `t ≐ κ_ζ(t')` is. Where the
  addresses part, a unifier sends the variable of each first letter to the other side
  (`kappa_solvable_of_letters_ne`); a common first letter is dropped by sending one of its
  variables to the other (`kappa_solvable_cons_iff`).
* **(3)** (`wordCode`, `wordCode_not_prefix`): the code of an address replaces each letter `1`
  by `11` and `2` by `12`. For different addresses `w` and `w'`, neither of the codes followed by
  `2` is a prefix of the other, as a code reads in blocks of two letters that begin with `1`
  (`eq_of_wordCode_prefix`).

**Readings.**
* An address is a list of letters read from the root, `false` for `1` (the left of a pair) and
  `true` for `2` (the right). A context's address `ω` is a list of letters with their fresh
  variables, and its letters alone are `ω.map Prod.fst`. So (1) is an equality: the paper's "up to
  the names of the fresh variables" is the choice of these variables.
* "Fresh" is `FreshFor ω ω' t t'`: the variables of the two contexts are pairwise different and
  absent from `t` and `t'`. The terms `t` and `t'` may share variables.
* Solvable means having a unifier, as in Section 7.
* In (3), a list is a prefix of itself, so the two codes followed by `2` also differ.

Uses, from the core: `Term` with its constructors, `subst`, `subst_var`, `subst_pair` and
`subst_id`, `Term.pair.injEq`, `Term.Absent`, `Term.subst_congr_of_absent`,
`ResourceOverlay.nodes`. From Mathlib: `Function.update`, `Function.update_self`,
`Function.update_of_ne`. From Lean's library, besides the rules of equality and of the
connectives: `Prod.fst`, `Prod.snd`, `List.map`, `List.Nodup`, the prefix relation `<+:`,
`List.flatMap`, `List.length_cons`, `List.length_pos_iff`, `List.map_cons`, `List.map_append`,
`List.map_map`, `List.cons_append`, `List.append_assoc`, `List.mem_append`, `List.mem_cons`,
`List.mem_append_left`, `List.nodup_cons`, `List.nodup_append`, `List.Nodup.sublist`,
`List.sublist_append_left`, `List.nil_prefix`, `List.cons_prefix_cons`, `List.cons.injEq`,
`Function.comp_def`, `Nat.le_refl`, `not_or`, `ne_eq`, `eq_comm`, `true_and`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax

universe u

variable {Symbol : Type u}

/-! ## Contexts -/

/-- **A context along an address** (Lemma 7.11, `κ_ω`): `t` placed at the end of the path of the
letters, read from the root, with the term of each letter beside the path. The letter `false`
(the paper's `1`) puts the path on the left, and `true` (`2`) on the right. -/
def wrapAlong : List (Bool × Term Symbol) → Term Symbol → Term Symbol
  | [], t => t
  | (false, s) :: c, t => .pair (wrapAlong c t) s
  | (true, s) :: c, t => .pair s (wrapAlong c t)

/-- Wrapping along `c ++ c'` wraps along `c'`, then along `c`. -/
theorem wrapAlong_append (c c' : List (Bool × Term Symbol)) (t : Term Symbol) :
    wrapAlong (c ++ c') t = wrapAlong c (wrapAlong c' t) := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨b, s⟩ := p
    cases b <;> simp only [List.cons_append, wrapAlong, ih]

/-- A substitution acts on a context through its terms. -/
theorem subst_wrapAlong (σ : Nat → Term Symbol) (c : List (Bool × Term Symbol))
    (t : Term Symbol) :
    (wrapAlong c t).subst σ = wrapAlong (c.map fun p => (p.1, p.2.subst σ)) (t.subst σ) := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨b, s⟩ := p
    cases b <;> simp only [wrapAlong, List.map_cons, Term.subst_pair, ih]

/-- A context has at least one node more than the term in it for each letter. -/
theorem nodes_wrapAlong (c : List (Bool × Term Symbol)) (t : Term Symbol) :
    ResourceOverlay.nodes t + c.length ≤ ResourceOverlay.nodes (wrapAlong c t) := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons p c ih =>
    obtain ⟨b, s⟩ := p
    cases b <;> simp only [wrapAlong, ResourceOverlay.nodes, List.length_cons] <;> omega

/-- A context with a letter differs from the term in it. -/
theorem wrapAlong_ne_self {c : List (Bool × Term Symbol)} (hc : c ≠ []) (t : Term Symbol) :
    wrapAlong c t ≠ t := fun h => by
  have h₁ := nodes_wrapAlong c t
  have h₂ := List.length_pos_iff.mpr hc
  rw [h] at h₁
  omega

/-- **The context `κ_ω`** (Lemma 7.11): `t` placed at the address `ω` among its fresh variables,
each letter `(b, y)` with its variable `y`. -/
def kappa (ω : List (Bool × Nat)) (t : Term Symbol) : Term Symbol :=
  wrapAlong (ω.map fun p => (p.1, .var p.2)) t

/-- `κ_Λ(t) = t`. -/
theorem kappa_nil (t : Term Symbol) : kappa [] t = t := rfl

/-- `κ_{1ω}(t) = (κ_ω(t), y)`. -/
theorem kappa_cons_false (y : Nat) (ω : List (Bool × Nat)) (t : Term Symbol) :
    kappa ((false, y) :: ω) t = .pair (kappa ω t) (.var y) := rfl

/-- `κ_{2ω}(t) = (y, κ_ω(t))`. -/
theorem kappa_cons_true (y : Nat) (ω : List (Bool × Nat)) (t : Term Symbol) :
    kappa ((true, y) :: ω) t = .pair (.var y) (kappa ω t) := rfl

/-- **Lemma 7.11(1)** ("Codings", RES-081): `κ_ω(κ_{ω'}(t)) = κ_{ωω'}(t)`, the letters of `ωω'`
carrying the fresh variables of `ω`, then those of `ω'`. -/
theorem kappa_append (ω ω' : List (Bool × Nat)) (t : Term Symbol) :
    kappa (ω ++ ω') t = kappa ω (kappa ω' t) := by
  simp only [kappa, List.map_append, wrapAlong_append]

/-- A substitution acts on `κ_ω(t)` through its fresh variables and `t`. -/
theorem subst_kappa (σ : Nat → Term Symbol) (ω : List (Bool × Nat)) (t : Term Symbol) :
    (kappa ω t).subst σ = wrapAlong (ω.map fun p => (p.1, σ p.2)) (t.subst σ) := by
  simp only [kappa, subst_wrapAlong, List.map_map, Function.comp_def, Term.subst_var]

/-- A variable is absent from `κ_ω(t)` exactly when it is none of the fresh variables of `ω` and
is absent from `t`. -/
theorem absent_kappa_iff {x : Nat} (ω : List (Bool × Nat)) (t : Term Symbol) :
    Term.Absent x (kappa ω t) ↔ x ∉ ω.map Prod.snd ∧ Term.Absent x t := by
  induction ω with
  | nil => simp [kappa_nil]
  | cons p ω ih =>
    obtain ⟨b, y⟩ := p
    cases b
    · rw [kappa_cons_false]
      simp only [Term.Absent, ih, List.map_cons, List.mem_cons, not_or, ne_eq, @eq_comm _ y x]
      tauto
    · rw [kappa_cons_true]
      simp only [Term.Absent, ih, List.map_cons, List.mem_cons, not_or, ne_eq, @eq_comm _ y x]
      tauto

/-! ## Lemma 7.11(2): equations between contexts -/

/-- **Fresh variables** (Lemma 7.11): the variables of the contexts along `ω` and `ω'` are
pairwise different and absent from `t` and `t'`. -/
def FreshFor (ω ω' : List (Bool × Nat)) (t t' : Term Symbol) : Prop :=
  (ω.map Prod.snd ++ ω'.map Prod.snd).Nodup ∧
    ∀ y ∈ ω.map Prod.snd ++ ω'.map Prod.snd, Term.Absent y t ∧ Term.Absent y t'

variable {t t' : Term Symbol}

/-- After a first letter on each side, the contexts are still fresh; the variables of the two
first letters are different, and absent from the two remaining contexts. -/
theorem FreshFor.cons {b b' : Bool} {y y' : Nat} {ω ω' : List (Bool × Nat)}
    (h : FreshFor ((b, y) :: ω) ((b', y') :: ω') t t') :
    FreshFor ω ω' t t' ∧ y ≠ y' ∧ Term.Absent y (kappa ω t) ∧ Term.Absent y (kappa ω' t') ∧
      Term.Absent y' (kappa ω t) ∧ Term.Absent y' (kappa ω' t') := by
  obtain ⟨hn, hv⟩ := h
  simp only [List.map_cons, List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
    List.mem_cons, not_or] at hn
  obtain ⟨⟨hy₁, hyy, hy₂⟩, hω, ⟨hy'₂, hω'⟩, hd⟩ := hn
  have hv' : ∀ z ∈ ω.map Prod.snd ++ ω'.map Prod.snd, Term.Absent z t ∧ Term.Absent z t' :=
    fun z hz => hv z (by
      simp only [List.map_cons, List.cons_append, List.mem_append, List.mem_cons] at hz ⊢
      tauto)
  have hyt := hv y (by simp)
  have hy't := hv y' (by simp)
  have hy'₁ : y' ∉ ω.map Prod.snd := fun h => hd y' h y' (by simp) rfl
  refine ⟨⟨List.nodup_append.mpr ⟨hω, hω', fun a ha b hb => hd a ha b (by simp [hb])⟩, hv'⟩,
    hyy, ?_, ?_, ?_, ?_⟩ <;> rw [absent_kappa_iff] <;> tauto

/-- A substitution updated at a variable absent from a term acts on the term as before. -/
theorem subst_update_of_absent {θ : Nat → Term Symbol} {x : Nat} {u : Term Symbol}
    (s : Term Symbol) (hx : Term.Absent x u) : u.subst (Function.update θ x s) = u.subst θ :=
  Term.subst_congr_of_absent fun v hv => Function.update_of_ne (by rintro rfl; exact hv hx) _ _

/-- A term from which `y` and `y'` are absent is fixed by the substitution that moves only them. -/
theorem subst_update₂_of_absent {y y' : Nat} {s s' u : Term Symbol} (hy : Term.Absent y u)
    (hy' : Term.Absent y' u) :
    u.subst (Function.update (Function.update Term.var y s) y' s') = u := by
  rw [subst_update_of_absent _ hy', subst_update_of_absent _ hy, Term.subst_id]

/-- **One first letter on both sides** (proof of Lemma 7.11(2)): two contexts whose addresses
begin with one letter unify exactly when the contexts after it do; a unifier of the latter sends
the variable of the second first letter to that of the first. -/
theorem kappa_solvable_cons_iff {b : Bool} {y y' : Nat} {ω ω' : List (Bool × Nat)}
    (h : FreshFor ((b, y) :: ω) ((b, y') :: ω') t t') :
    (∃ θ : Nat → Term Symbol,
        (kappa ((b, y) :: ω) t).subst θ = (kappa ((b, y') :: ω') t').subst θ) ↔
      ∃ θ : Nat → Term Symbol, (kappa ω t).subst θ = (kappa ω' t').subst θ := by
  obtain ⟨-, hyy, -, -, h₁, h₂⟩ := h.cons
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    cases b
    · rw [kappa_cons_false, kappa_cons_false] at hθ
      simp only [Term.subst_pair, Term.pair.injEq] at hθ
      exact hθ.1
    · rw [kappa_cons_true, kappa_cons_true] at hθ
      simp only [Term.subst_pair, Term.pair.injEq] at hθ
      exact hθ.2
  · rintro ⟨θ, hθ⟩
    refine ⟨Function.update θ y' (θ y), ?_⟩
    cases b
    · rw [kappa_cons_false, kappa_cons_false]
      simp only [Term.subst_pair, Term.subst_var, subst_update_of_absent _ h₁,
        subst_update_of_absent _ h₂, Function.update_self, Function.update_of_ne hyy, hθ]
    · rw [kappa_cons_true, kappa_cons_true]
      simp only [Term.subst_pair, Term.subst_var, subst_update_of_absent _ h₁,
        subst_update_of_absent _ h₂, Function.update_self, Function.update_of_ne hyy, hθ]

/-- **Two different first letters** (proof of Lemma 7.11(2)): two contexts whose addresses begin
with different letters unify, by sending the variable of each first letter to the context on the
other side. -/
theorem kappa_solvable_of_letters_ne {b b' : Bool} {y y' : Nat} {ω ω' : List (Bool × Nat)}
    (hb : b ≠ b') (h : FreshFor ((b, y) :: ω) ((b', y') :: ω') t t') :
    ∃ θ : Nat → Term Symbol,
      (kappa ((b, y) :: ω) t).subst θ = (kappa ((b', y') :: ω') t').subst θ := by
  obtain ⟨-, hyy, h₁, h₂, h₃, h₄⟩ := h.cons
  refine ⟨Function.update (Function.update Term.var y (kappa ω' t')) y' (kappa ω t), ?_⟩
  cases b <;> cases b'
  · exact absurd rfl hb
  · rw [kappa_cons_false, kappa_cons_true]
    simp only [Term.subst_pair, Term.subst_var, subst_update₂_of_absent h₁ h₃,
      subst_update₂_of_absent h₂ h₄, Function.update_self, Function.update_of_ne hyy]
  · rw [kappa_cons_true, kappa_cons_false]
    simp only [Term.subst_pair, Term.subst_var, subst_update₂_of_absent h₁ h₃,
      subst_update₂_of_absent h₂ h₄, Function.update_self, Function.update_of_ne hyy]
  · exact absurd rfl hb

/-- **Lemma 7.11(2), addresses that part** ("Codings", RES-081): if neither of the addresses of
`ω` and `ω'` is a prefix of the other, and the contexts are fresh, `κ_ω(t) ≐ κ_{ω'}(t')` is
solvable. -/
theorem kappa_solvable_of_not_prefix :
    ∀ {ω ω' : List (Bool × Nat)}, ¬ ω.map Prod.fst <+: ω'.map Prod.fst →
      ¬ ω'.map Prod.fst <+: ω.map Prod.fst → FreshFor ω ω' t t' →
        ∃ θ : Nat → Term Symbol, (kappa ω t).subst θ = (kappa ω' t').subst θ
  | [], _, h, _, _ => absurd List.nil_prefix h
  | _ :: _, [], _, h, _ => absurd List.nil_prefix h
  | (b, y) :: ω, (b', y') :: ω', h, h', hf => by
    by_cases hb : b = b'
    · subst hb
      simp only [List.map_cons, List.cons_prefix_cons, true_and] at h h'
      exact (kappa_solvable_cons_iff hf).mpr (kappa_solvable_of_not_prefix h h' hf.cons.1)
    · exact kappa_solvable_of_letters_ne hb hf

/-- **Lemma 7.11(2), equal addresses** ("Codings", RES-081): if `ω` and `ω'` have the same letters,
and the contexts are fresh, `κ_ω(t) ≐ κ_{ω'}(t')` is solvable exactly when `t ≐ t'` is. -/
theorem kappa_solvable_iff_of_eq :
    ∀ {ω ω' : List (Bool × Nat)}, ω.map Prod.fst = ω'.map Prod.fst → FreshFor ω ω' t t' →
      ((∃ θ : Nat → Term Symbol, (kappa ω t).subst θ = (kappa ω' t').subst θ) ↔
        ∃ θ : Nat → Term Symbol, t.subst θ = t'.subst θ)
  | [], [], _, _ => Iff.rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (b, y) :: ω, (b', y') :: ω', h, hf => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hb, h⟩ := h
    subst hb
    exact (kappa_solvable_cons_iff hf).trans (kappa_solvable_iff_of_eq h hf.cons.1)

/-- **Lemma 7.11(2), an address and its extension** ("Codings", RES-081): if `ω₁` has the letters
of `ω`, and the contexts are fresh, `κ_ω(t) ≐ κ_{ω₁ζ}(t')` is solvable exactly when
`t ≐ κ_ζ(t')` is. -/
theorem kappa_solvable_iff_of_append {ω ω₁ ζ : List (Bool × Nat)}
    (hw : ω₁.map Prod.fst = ω.map Prod.fst) (hf : FreshFor ω (ω₁ ++ ζ) t t') :
    (∃ θ : Nat → Term Symbol, (kappa ω t).subst θ = (kappa (ω₁ ++ ζ) t').subst θ) ↔
      ∃ θ : Nat → Term Symbol, t.subst θ = (kappa ζ t').subst θ := by
  rw [kappa_append]
  obtain ⟨hn, hv⟩ := hf
  rw [List.map_append, ← List.append_assoc] at hn hv
  refine kappa_solvable_iff_of_eq hw.symm
    ⟨List.Nodup.sublist (List.sublist_append_left _ _) hn, fun y hy => ⟨?_, ?_⟩⟩
  · exact (hv y (List.mem_append_left _ hy)).1
  · rw [absent_kappa_iff]
    exact ⟨fun hz => (List.nodup_append.mp hn).2.2 y hy y hz rfl,
      (hv y (List.mem_append_left _ hy)).2⟩

/-! ## Lemma 7.11(3): codes -/

/-- **The code of an address** (Lemma 7.11): each letter `1` becomes `11` and each letter `2`
becomes `12`; with `false` for `1` and `true` for `2`, each letter `b` becomes `false, b`. -/
def wordCode (w : List Bool) : List Bool :=
  w.flatMap fun b => [false, b]

/-- The code of `b w` is `1 b` followed by the code of `w`. -/
theorem wordCode_cons (b : Bool) (w : List Bool) :
    wordCode (b :: w) = false :: b :: wordCode w := rfl

/-- A code followed by `2` is a prefix of another only if the addresses are equal: a code reads in
blocks of two letters that begin with `1`. -/
theorem eq_of_wordCode_prefix :
    ∀ {w w' : List Bool}, wordCode w ++ [true] <+: wordCode w' ++ [true] → w = w'
  | [], [], _ => rfl
  | [], b :: w', h => by simp [wordCode] at h
  | b :: w, [], h => by simp [wordCode] at h
  | b :: w, b' :: w', h => by
    simp only [wordCode_cons, List.cons_append, List.cons_prefix_cons, true_and] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_wordCode_prefix h]

/-- **Lemma 7.11(3)** ("Codings", RES-081): for different addresses `w` and `w'`, neither of the
codes followed by `2` is a prefix of the other. -/
theorem wordCode_not_prefix {w w' : List Bool} (h : w ≠ w') :
    ¬ wordCode w ++ [true] <+: wordCode w' ++ [true] ∧
      ¬ wordCode w' ++ [true] <+: wordCode w ++ [true] :=
  ⟨fun hp => h (eq_of_wordCode_prefix hp), fun hp => h (eq_of_wordCode_prefix hp).symm⟩

end Matchings
end Contraction
