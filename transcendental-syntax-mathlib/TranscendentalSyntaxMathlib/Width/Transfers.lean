import TranscendentalSyntaxMathlib.Width.AddressAutomaton

/-!
# Transfers

The transfers of the proofs of rows 9 and 12 of Table 5 of Theorem 7.12, "Decidable fragments"
(RES-082), of Paper IV (Resources), Section 7.7: the part *Transfers* of the proof of row 9 in
Appendix A.6, "Rows 9 and 12: transfers".

* **Transfers** (`Transfer`, `Transfer.apply`): a transfer is a term whose leaves are symbols to
  write, `sym c`, and addresses to read, `read α`. Applied to a value `v`, it writes its symbols
  and reads at each address the subterm of `v` there. The paper lists the same data as entries
  `ω' ↦ c` and `ω' ↦ α`, one for each leaf at the address `ω'`.
* **At an address** (`Transfer.atAddr`, `Transfer.apply_atAddr`, `Transfer.exists_atAddr`): the
  transfer that computes the subterm at `ω` of the value of `F`. It is the subterm of `F` at `ω`
  or, below an address leaf `α` of `F` at `ω₃`, with `ω = ζ ++ ω₃`, the address leaf `ζ ++ α`
  (`Transfer.atAddr_spec`), and it is undefined below a symbol leaf.
* **Composition** (`Transfer.andThen`, `Transfer.apply_andThen`, `Transfer.exists_andThen`): `G`
  after `F` replaces each address leaf `ω₁` of `G` by the transfer of `F` at `ω₁`. It computes the
  value of `G` at the value of `F`, and it is defined whenever that value is. Its leaves are the
  symbol leaves of `G`, and below each address leaf `ω₁` of `G` the leaves of the transfer of `F`
  at `ω₁` (`Transfer.andThen_leaf`). These are the paper's composite entries, for an address
  leaf `ω₁` of `G` at `ω₂` and an entry `ω₃ ↦ x` of `F`: when `ω₁ = ω₃ζ`, the entry `ω₂ ↦ xζ`
  if `x` is an address, and `ω₂ ↦ x` if `x` is a symbol and `ζ` is empty, while nothing is
  read below a symbol, so that the composite is undefined when `x` is a symbol and `ζ` is not
  empty; when `ω₃ = ω₁ζ` with `ζ` not empty, the entry `ω₂ζ ↦ x`; and the symbol leaves of `G`
  are kept.
* **Turns** (`turnTransfer`, `apply_turnTransfer`, `subtermAt_turnTransfer`): the transfer from
  `t` to `t'` writes the symbols of `t'` and reads each variable of `t'` at its first place in `t`
  (`firstPlace`). When it has no variable leaf, it maps `t[θ]` to `t'[θ]` for every `θ`. A
  variable leaf is a variable of `t'` without a place in `t` (`turnTransfer_var`), so there is
  none when every variable of `t'` has a place in `t` (`exists_firstPlace`); and no transfer is
  composed with a variable leaf (`Transfer.andThen_ne_var`).

**Addresses.** As in `Width/Rounds.lean`, an address is read from the place up to the root: the
child `b` of the place at `α` is at `b :: α`, and the subterm at `ζ ++ α` is the subterm at `ζ` of
the subterm at `α` (`subtermAt_append`). The paper's address `ω₃ζ` is `ζ ++ ω₃` here.

Uses, from the core: `Term`, `Term.subst`, `Term.vars`, `height`. From Lean: `Option.or`,
`Option.or_eq_some_iff`, `List.append_inj'`. From Mathlib: `List.eq_nil_or_concat'`. From this
package: `Width/Rounds.lean` (`Address`, `child?`, `subtermAt`, `subtermAt_cons_eq_some`) and
`Width/AddressAutomaton.lean` (`subtermAt_append`, `subtermAt_subst`, `subtermAt_pair_append`,
`eq_nil_of_subtermAt_eq_some`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork

universe u v

variable {Symbol : Type v}

/-! ## Subterms of pairs and of leaves -/

section Subterms

/-- **The subterm of a pair at an address**: the pair itself at the root, and otherwise a subterm
of the side that the last letter names. -/
theorem subtermAt_pair_eq_some {l r x : Term Symbol} {ω : Address} :
    subtermAt (.pair l r) ω = some x ↔ (ω = [] ∧ x = .pair l r) ∨
      ∃ ω' b, ω = ω' ++ [b] ∧ subtermAt (if b then r else l) ω' = some x := by
  rcases List.eq_nil_or_concat' ω with rfl | ⟨ω', b, rfl⟩
  · simp only [subtermAt, Option.some.injEq]
    constructor
    · rintro rfl
      exact Or.inl ⟨trivial, rfl⟩
    · rintro (⟨-, rfl⟩ | ⟨ω', b, h, -⟩)
      · rfl
      · exact absurd h.symm (by simp)
  · rw [subtermAt_pair_append]
    constructor
    · intro h
      exact Or.inr ⟨ω', b, rfl, h⟩
    · rintro (⟨h, -⟩ | ⟨ω'', b', he, h⟩)
      · exact absurd h (by simp)
      · obtain ⟨rfl, hb⟩ := List.append_inj' he rfl
        simp only [List.cons.injEq, and_true] at hb
        subst hb
        exact h

/-- A term of height `0`, a variable or a symbol, has a subterm only at the root: itself. -/
theorem subtermAt_of_height_zero {t x : Term Symbol} {ω : Address} (ht : height t = 0)
    (h : subtermAt t ω = some x) : ω = [] ∧ x = t := by
  obtain rfl := eq_nil_of_subtermAt_eq_some ht h
  simp only [subtermAt, Option.some.injEq] at h
  exact ⟨rfl, h.symm⟩

end Subterms

/-! ## Transfers and their values -/

/-- **A transfer** (the proof of row 9 of Theorem 7.12, part *Transfers*): a term whose leaves are
symbols to write, `inl c`, and addresses to read, `inr α`. A variable is not a leaf of any transfer
the proofs build; at one, a transfer is undefined. -/
abbrev Transfer (Symbol : Type v) := Term (Symbol ⊕ Address)

namespace Transfer

/-- The leaf that writes the symbol `c`. -/
abbrev sym (c : Symbol) : Transfer Symbol := .symbol (.inl c)

/-- The leaf that reads the subterm at the address `α`. -/
abbrev read (α : Address) : Transfer Symbol := .symbol (.inr α)

/-- **A transfer applied to a value** `v`: a symbol leaf `c` gives `c`, an address leaf `α` the
subterm of `v` at `α`, and a pair the pair of the values of its sides. It is undefined at a
variable, and at an address that is not one of `v`. -/
def apply : Transfer Symbol → Term Symbol → Option (Term Symbol)
  | .var _, _ => none
  | .symbol (.inl c), _ => some (.symbol c)
  | .symbol (.inr α), v => subtermAt v α
  | .pair l r, v => (apply l v).bind fun a => (apply r v).map fun b => .pair a b

/-- A pair applies to a pair: the values of its two sides. -/
theorem apply_pair_eq_some {l r : Transfer Symbol} {v u : Term Symbol} :
    apply (.pair l r) v = some u ↔
      ∃ a b, apply l v = some a ∧ apply r v = some b ∧ u = .pair a b := by
  simp only [apply, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- **The subterms of a transfer compute the subterms of its value**: when `F` applies to `v`,
its subterm at `ω` applies to `v` too, and gives the subterm at `ω` of the value of `F`. -/
theorem apply_subtermAt {F : Transfer Symbol} {v w : Term Symbol} (hF : apply F v = some w) :
    ∀ {ω : Address} {K : Transfer Symbol}, subtermAt F ω = some K →
      ∃ u, apply K v = some u ∧ subtermAt w ω = some u
  | [], K, h => by
    simp only [subtermAt, Option.some.injEq] at h
    subst h
    exact ⟨w, hF, rfl⟩
  | b :: ω, K, h => by
    obtain ⟨l, r, hlr, rfl⟩ := subtermAt_cons_eq_some.mp h
    obtain ⟨u, hu, hwu⟩ := apply_subtermAt hF hlr
    obtain ⟨a, c, ha, hc, rfl⟩ := apply_pair_eq_some.mp hu
    refine ⟨if b then c else a, ?_, subtermAt_cons_eq_some.mpr ⟨a, c, hwu, rfl⟩⟩
    cases b
    · exact ha
    · exact hc

/-! ## The transfer at an address -/

/-- **The child `b` of the output of a transfer**: the side `b` of a pair; below an address leaf
`α`, the address leaf `b :: α`, which reads the child `b` of the subterm at `α`; nothing below a
symbol leaf or a variable. -/
def child? (b : Bool) : Transfer Symbol → Option (Transfer Symbol)
  | .pair l r => some (if b then r else l)
  | .symbol (.inr α) => some (.symbol (.inr (b :: α)))
  | .symbol (.inl _) => none
  | .var _ => none

/-- **The transfer of `F` at the address `ω`** of its output: the subterm of `F` at `ω`, continued
below an address leaf by deeper address leaves (`Transfer.child?`). It computes the subterm at `ω`
of the value of `F` (`apply_atAddr`). -/
def atAddr (F : Transfer Symbol) : Address → Option (Transfer Symbol)
  | [] => some F
  | b :: ω => (atAddr F ω).bind (Transfer.child? b)

/-- **What the transfer at an address is**: the subterm of `F` at `ω`, or, when `ω = ζ ++ ω₃`
with `ζ ≠ []` and `F` has the address leaf `α` at `ω₃`, the address leaf `ζ ++ α`. -/
theorem atAddr_spec {F : Transfer Symbol} : ∀ {ω : Address} {K : Transfer Symbol},
    atAddr F ω = some K → subtermAt F ω = some K ∨
      ∃ ζ ω₃ α, ω = ζ ++ ω₃ ∧ ζ ≠ [] ∧ subtermAt F ω₃ = some (read α) ∧ K = read (ζ ++ α)
  | [], K, h => by
    simp only [atAddr, Option.some.injEq] at h
    subst h
    exact Or.inl rfl
  | b :: ω, K, h => by
    simp only [atAddr, Option.bind_eq_some_iff] at h
    obtain ⟨K', hK', hK⟩ := h
    rcases atAddr_spec hK' with hs | ⟨ζ, ω₃, α, rfl, -, hα, rfl⟩
    · cases K' with
      | var y => simp [Transfer.child?] at hK
      | symbol s =>
        cases s with
        | inl c => simp [Transfer.child?] at hK
        | inr α =>
          simp only [Transfer.child?, Option.some.injEq] at hK
          subst hK
          exact Or.inr ⟨[b], ω, α, rfl, List.cons_ne_nil _ _, hs, rfl⟩
      | pair l r =>
        simp only [Transfer.child?, Option.some.injEq] at hK
        subst hK
        exact Or.inl (subtermAt_cons_eq_some.mpr ⟨l, r, hs, rfl⟩)
    · simp only [Transfer.child?, Option.some.injEq] at hK
      subst hK
      exact Or.inr ⟨b :: ζ, ω₃, α, rfl, List.cons_ne_nil _ _, hα, rfl⟩

/-- **Every subterm of the value has a transfer**: when `F` applies to `v` with the value `w`, the
transfer of `F` at an address of `w` exists, and gives the subterm of `w` there. -/
theorem exists_atAddr {F : Transfer Symbol} {v w : Term Symbol} (hF : apply F v = some w) :
    ∀ {ω : Address} {u : Term Symbol}, subtermAt w ω = some u →
      ∃ K, atAddr F ω = some K ∧ apply K v = some u
  | [], u, h => by
    simp only [subtermAt, Option.some.injEq] at h
    subst h
    exact ⟨F, rfl, hF⟩
  | b :: ω, u, h => by
    obtain ⟨l, r, hlr, rfl⟩ := subtermAt_cons_eq_some.mp h
    obtain ⟨K, hK, hKv⟩ := exists_atAddr hF hlr
    cases K with
    | var y => simp [apply] at hKv
    | symbol s =>
      cases s with
      | inl c => simp [apply] at hKv
      | inr α =>
        refine ⟨read (b :: α), by simp [atAddr, hK, Transfer.child?], ?_⟩
        exact subtermAt_cons_eq_some.mpr ⟨l, r, hKv, rfl⟩
    | pair kl kr =>
      obtain ⟨a, c, ha, hc, he⟩ := apply_pair_eq_some.mp hKv
      obtain ⟨rfl, rfl⟩ := Term.pair.inj he
      refine ⟨if b then kr else kl, by simp [atAddr, hK, Transfer.child?], ?_⟩
      cases b
      · exact ha
      · exact hc

/-- **The transfer at an address computes the subterm there**: when `F` applies to `v` with the
value `w`, the transfer of `F` at `ω` gives the subterm of `w` at `ω`, or nothing when there is
none. -/
theorem apply_atAddr {F K : Transfer Symbol} {v w : Term Symbol} {ω : Address}
    (hF : apply F v = some w) (h : atAddr F ω = some K) : apply K v = subtermAt w ω := by
  rcases atAddr_spec h with hs | ⟨ζ, ω₃, α, rfl, -, hα, rfl⟩
  · obtain ⟨u, hu, hwu⟩ := apply_subtermAt hF hs
    rw [hu, hwu]
  · obtain ⟨u, hu, hwu⟩ := apply_subtermAt hF hα
    have hu' : subtermAt v α = some u := hu
    show subtermAt v (ζ ++ α) = subtermAt w (ζ ++ ω₃)
    rw [subtermAt_append, subtermAt_append, hwu, hu']

/-! ## Composition -/

/-- **The transfer `G` after the transfer `F`** (the paper's composition, `F` the earlier and `G`
the later): each address leaf `ω₁` of `G` replaced by the transfer of `F` at `ω₁`, and its symbol
leaves kept. It is undefined when `G` has a variable, or when one of these transfers is. -/
def andThen (F : Transfer Symbol) : Transfer Symbol → Option (Transfer Symbol)
  | .var _ => none
  | .symbol (.inl c) => some (.symbol (.inl c))
  | .symbol (.inr ω₁) => atAddr F ω₁
  | .pair l r => (andThen F l).bind fun a => (andThen F r).map fun b => .pair a b

/-- **Composition computes the composite value**: when `F` applies to `v` with the value `w`,
`G` after `F` gives at `v` what `G` gives at `w`. -/
theorem apply_andThen {F : Transfer Symbol} {v w : Term Symbol} (hF : apply F v = some w) :
    ∀ {G H : Transfer Symbol}, andThen F G = some H → apply H v = apply G w
  | .var _, H, h => by simp [andThen] at h
  | .symbol (.inl c), H, h => by
    simp only [andThen, Option.some.injEq] at h
    subst h
    rfl
  | .symbol (.inr _), _, h => apply_atAddr hF h
  | .pair l r, H, h => by
    simp only [andThen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [apply, apply_andThen hF ha, apply_andThen hF hb]

/-- **Composition is defined along values**: when `F` applies to `v` with the value `w`, and `G`
applies to `w` with the value `u`, then `G` after `F` is defined and gives `u` at `v`. -/
theorem exists_andThen {F : Transfer Symbol} {v w : Term Symbol} (hF : apply F v = some w) :
    ∀ {G : Transfer Symbol} {u : Term Symbol}, apply G w = some u →
      ∃ H, andThen F G = some H ∧ apply H v = some u
  | .var _, u, h => by simp [apply] at h
  | .symbol (.inl c), u, h => ⟨.symbol (.inl c), rfl, h⟩
  | .symbol (.inr _), u, h => exists_atAddr hF h
  | .pair l r, u, h => by
    obtain ⟨a, b, ha, hb, rfl⟩ := apply_pair_eq_some.mp h
    obtain ⟨Hl, hHl, hHlv⟩ := exists_andThen hF ha
    obtain ⟨Hr, hHr, hHrv⟩ := exists_andThen hF hb
    exact ⟨.pair Hl Hr, by simp [andThen, hHl, hHr], by simp [apply, hHlv, hHrv]⟩

/-- **A composite has no variable where it is defined**: if `G` after `F` is defined, `G` has no
variable. -/
theorem andThen_ne_var {F : Transfer Symbol} : ∀ {G H : Transfer Symbol} {ω : Address} {y : Nat},
    andThen F G = some H → subtermAt G ω ≠ some (.var y)
  | .var _, H, ω, y, h => by simp [andThen] at h
  | .symbol _, H, ω, y, _ => fun hω => by
    obtain ⟨-, he⟩ := subtermAt_of_height_zero rfl hω
    cases he
  | .pair l r, H, ω, y, h => fun hω => by
    simp only [andThen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    rcases subtermAt_pair_eq_some.mp hω with ⟨-, he⟩ | ⟨ω', c, -, hω'⟩
    · cases he
    · cases c
      · exact andThen_ne_var ha (by simpa using hω')
      · exact andThen_ne_var hb (by simpa using hω')

/-- **The leaves of a composite**: a leaf `x` of `G` after `F`, at the address `ω`, is a symbol
leaf of `G` at `ω`, or, for an address leaf `ω₁` of `G` at `ω₂`, a leaf at `ζ` of the transfer of
`F` at `ω₁`, where `ω = ζ ++ ω₂`. -/
theorem andThen_leaf {F : Transfer Symbol} : ∀ {G H x : Transfer Symbol} {ω : Address},
    andThen F G = some H → subtermAt H ω = some x → (∀ l r, x ≠ .pair l r) →
      (subtermAt G ω = some x ∧ ∀ α, x ≠ read α) ∨
        ∃ ζ ω₂ ω₁ K, ω = ζ ++ ω₂ ∧ subtermAt G ω₂ = some (read ω₁) ∧ atAddr F ω₁ = some K ∧
          subtermAt K ζ = some x
  | .var _, H, x, ω, h, _, _ => by simp [andThen] at h
  | .symbol (.inl c), H, x, ω, h, hx, _ => by
    simp only [andThen, Option.some.injEq] at h
    subst h
    obtain ⟨rfl, rfl⟩ := subtermAt_of_height_zero rfl hx
    exact Or.inl ⟨rfl, fun α h => by cases h⟩
  | .symbol (.inr ω₁), H, x, ω, h, hx, _ =>
    Or.inr ⟨ω, [], ω₁, H, (List.append_nil ω).symm, rfl, h, hx⟩
  | .pair l r, H, x, ω, h, hx, hleaf => by
    simp only [andThen, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases subtermAt_pair_eq_some.mp hx with ⟨-, rfl⟩ | ⟨ω', c, rfl, hω'⟩
    · exact absurd rfl (hleaf a b)
    · cases c
      · simp only [Bool.false_eq_true, ↓reduceIte] at hω'
        rcases andThen_leaf ha hω' hleaf with ⟨hG, hne⟩ | ⟨ζ, ω₂, ω₁, K, rfl, hG, hK, hKζ⟩
        · exact Or.inl ⟨by rw [subtermAt_pair_append]; exact hG, hne⟩
        · refine Or.inr ⟨ζ, ω₂ ++ [false], ω₁, K, by simp, ?_, hK, hKζ⟩
          rw [subtermAt_pair_append]
          exact hG
      · simp only [↓reduceIte] at hω'
        rcases andThen_leaf hb hω' hleaf with ⟨hG, hne⟩ | ⟨ζ, ω₂, ω₁, K, rfl, hG, hK, hKζ⟩
        · exact Or.inl ⟨by rw [subtermAt_pair_append]; exact hG, hne⟩
        · refine Or.inr ⟨ζ, ω₂ ++ [true], ω₁, K, by simp, ?_, hK, hKζ⟩
          rw [subtermAt_pair_append]
          exact hG

end Transfer

/-! ## Turns -/

section Turns

/-- **The first place of the variable `y` in `t`**, from the left, when `y` occurs in `t`. -/
def firstPlace (y : Nat) : Term Symbol → Option Address
  | .var x => if x = y then some [] else none
  | .symbol _ => none
  | .pair l r => ((firstPlace y l).map (· ++ [false])).or ((firstPlace y r).map (· ++ [true]))

/-- The first place of `y` in `t` is a place of `y`. -/
theorem subtermAt_firstPlace {y : Nat} : ∀ {t : Term Symbol} {ω : Address},
    firstPlace y t = some ω → subtermAt t ω = some (.var y)
  | .var x, ω, h => by
    simp only [firstPlace] at h
    split at h
    · rename_i hxy
      simp only [Option.some.injEq] at h
      subst h hxy
      rfl
    · cases h
  | .symbol _, ω, h => by cases h
  | .pair l r, ω, h => by
    simp only [firstPlace, Option.or_eq_some_iff, Option.map_eq_some_iff,
      Option.map_eq_none_iff] at h
    rcases h with ⟨ω', h', rfl⟩ | ⟨-, ω', h', rfl⟩
    · rw [subtermAt_pair_append]
      exact subtermAt_firstPlace h'
    · rw [subtermAt_pair_append]
      exact subtermAt_firstPlace h'

/-- A variable of `t` has a first place in `t`. -/
theorem exists_firstPlace {y : Nat} :
    ∀ {t : Term Symbol}, y ∈ t.vars → ∃ ω, firstPlace y t = some ω
  | .var x, h => by
    simp only [Term.vars, List.mem_singleton] at h
    subst h
    exact ⟨[], by simp [firstPlace]⟩
  | .symbol _, h => by simp [Term.vars] at h
  | .pair l r, h => by
    simp only [Term.vars, List.mem_append] at h
    simp only [firstPlace]
    cases hl : firstPlace y l with
    | some ω => exact ⟨ω ++ [false], by simp⟩
    | none =>
      rcases h with h | h
      · obtain ⟨ω, hω⟩ := exists_firstPlace h
        rw [hω] at hl
        cases hl
      · obtain ⟨ω, hω⟩ := exists_firstPlace h
        exact ⟨ω ++ [true], by simp [hω]⟩

/-- **The transfer of a turn** from the argument `t` to the argument `t'` of one index (the proof
of row 9, part *Transfers*): `t'` with each symbol `c` written, `sym c`, and each variable `y` read
at its first place in `t`. A variable of `t'` without a place in `t` stays a variable, and no
transfer is composed with it (`Transfer.andThen_ne_var`). -/
def turnTransfer (t : Term Symbol) : Term Symbol → Transfer Symbol
  | .var y => ((firstPlace y t).map Transfer.read).getD (.var y)
  | .symbol c => Transfer.sym c
  | .pair l r => .pair (turnTransfer t l) (turnTransfer t r)

/-- **The subterms of a turn transfer** are the turn transfers of the subterms of `t'`. -/
theorem subtermAt_turnTransfer (t t' : Term Symbol) : ∀ ω : Address,
    subtermAt (turnTransfer t t') ω = (subtermAt t' ω).map (turnTransfer t)
  | [] => rfl
  | b :: ω => by
    simp only [subtermAt, subtermAt_turnTransfer t t' ω]
    rcases subtermAt t' ω with _ | u
    · rfl
    · show child? b (turnTransfer t u) = (child? b u).map (turnTransfer t)
      cases u with
      | var y =>
        show child? b (((firstPlace y t).map Transfer.read).getD (.var y)) = none
        cases firstPlace y t <;> rfl
      | symbol c => rfl
      | pair l r => cases b <;> rfl

/-- **A turn transfer computes the next argument**: when the transfer from `t` to `t'` has no
variable, so that every variable of `t'` has a place in `t`, it maps `t[θ]` to `t'[θ]`. -/
theorem apply_turnTransfer {t : Term Symbol} (θ : Nat → Term Symbol) : ∀ {t' : Term Symbol},
    (∀ ω y, subtermAt (turnTransfer t t') ω ≠ some (.var y)) →
      Transfer.apply (turnTransfer t t') (t.subst θ) = some (t'.subst θ)
  | .var y, h => by
    cases hf : firstPlace y t with
    | none =>
      refine absurd ?_ (h [] y)
      simp [turnTransfer, hf, subtermAt]
    | some ω =>
      rw [show turnTransfer t (.var y) = Transfer.read ω by simp [turnTransfer, hf]]
      exact subtermAt_subst θ (subtermAt_firstPlace hf)
  | .symbol _, _ => rfl
  | .pair l r, h => by
    have hl := apply_turnTransfer θ (t' := l) fun ω y hω => h (ω ++ [false]) y (by
      rw [show turnTransfer t (.pair l r) = .pair (turnTransfer t l) (turnTransfer t r) from rfl,
        subtermAt_pair_append]
      exact hω)
    have hr := apply_turnTransfer θ (t' := r) fun ω y hω => h (ω ++ [true]) y (by
      rw [show turnTransfer t (.pair l r) = .pair (turnTransfer t l) (turnTransfer t r) from rfl,
        subtermAt_pair_append]
      exact hω)
    show Transfer.apply (.pair (turnTransfer t l) (turnTransfer t r)) (t.subst θ) =
      some (.pair (l.subst θ) (r.subst θ))
    exact Transfer.apply_pair_eq_some.mpr ⟨_, _, hl, hr, rfl⟩

/-- **The variables that a turn transfer keeps**: a variable of the transfer from `t` to `t'` is a
variable of `t'` at the same address, without a place in `t`. -/
theorem turnTransfer_var {t t' : Term Symbol} {ω : Address} {y : Nat}
    (h : subtermAt (turnTransfer t t') ω = some (.var y)) :
    subtermAt t' ω = some (.var y) ∧ firstPlace y t = none := by
  rw [subtermAt_turnTransfer] at h
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp h
  cases u with
  | var x =>
    simp only [turnTransfer] at he
    cases hf : firstPlace x t with
    | none =>
      rw [hf] at he
      cases he
      exact ⟨hu, hf⟩
    | some ω₁ =>
      rw [hf] at he
      cases he
  | symbol c => cases he
  | pair l r => cases he

/-- **The address leaves of a turn transfer**: an address leaf `ω₁` of the transfer from `t` to
`t'`, at `ω₂`, reads a place of a variable `y` of `t'` at `ω₂`: `t` has `y` at `ω₁`. -/
theorem turnTransfer_read {t t' : Term Symbol} {ω₂ ω₁ : Address}
    (h : subtermAt (turnTransfer t t') ω₂ = some (Transfer.read ω₁)) :
    ∃ y, subtermAt t' ω₂ = some (.var y) ∧ subtermAt t ω₁ = some (.var y) := by
  rw [subtermAt_turnTransfer] at h
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp h
  cases u with
  | var y =>
    simp only [turnTransfer] at he
    cases hf : firstPlace y t with
    | none =>
      rw [hf] at he
      cases he
    | some ω =>
      rw [hf] at he
      cases he
      exact ⟨y, hu, subtermAt_firstPlace hf⟩
  | symbol c => cases he
  | pair l r => cases he

/-- **The symbol leaves of a turn transfer**: a symbol leaf `c` of the transfer from `t` to `t'` is
the symbol of `t'` at the same address. -/
theorem turnTransfer_sym {t t' : Term Symbol} {ω : Address} {c : Symbol}
    (h : subtermAt (turnTransfer t t') ω = some (Transfer.sym c)) :
    subtermAt t' ω = some (.symbol c) := by
  rw [subtermAt_turnTransfer] at h
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp h
  cases u with
  | var y =>
    simp only [turnTransfer] at he
    cases hf : firstPlace y t with
    | none =>
      rw [hf] at he
      cases he
    | some ω =>
      rw [hf] at he
      cases he
  | symbol c' =>
    cases he
    exact hu
  | pair l r => cases he

end Turns

end Matchings
end Contraction
