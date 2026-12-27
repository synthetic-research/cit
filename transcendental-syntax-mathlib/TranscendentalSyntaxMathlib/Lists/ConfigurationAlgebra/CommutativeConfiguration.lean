import TranscendentalSyntax.Terms.Lists
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Configuration
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Matching
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.PlacedConfiguration

/-!
# Ranked lists modulo a commutative symbol

Paper II (Algebra) at main 1bc4e5e9, Section 3.5 (*Separating instances*): the configurations of
*commutative contraction*, defined before Proposition 3.14 (ALG-026), on which Remark 3.15
(ALG-124) is stated. A ranked signature gives each symbol an arity, its ranked terms are written in
the calculus of pairs, a binary symbol `f` is commutative, and the configurations on positions are
the ranked lists on positions up to variants fixing positions, with terms taken modulo
commutativity.

* `Term.binary f nil t t'`: the application `f(t, t')` of a binary symbol, the tuple
  `(f, (t, (t', nil)))`.
* `Term.EqModComm f nil`: equality modulo the commutativity of `f`, the least congruence of the
  calculus of pairs that relates `f(t, t')` and `f(t', t)` for all terms `t` and `t'`. It commutes
  with substitution (`EqModComm.subst`) and keeps the variables of a term
  (`EqModComm.mem_vars_iff`). `Item.EqModComm`: the same head, and arguments equal modulo
  commutativity.
* `Term.Ranked ar nil`: the ranked terms over the arities `ar`, written as in the paper: a constant
  `c` is the symbol `c`, `g(t)` is the pair `(g, t)`, and `g(t₁, …, tₖ)` with `k ≥ 2` is the tuple
  `(g, (t₁, (…, (tₖ, nil))))`. Substituting ranked terms keeps terms ranked (`Ranked.subst`). The
  paper also asks `ar nil = 0`; nothing here uses it. `PlacedList.Ranked`: the ranked lists on
  positions, whose items have ranked arguments; substitution of ranked terms and removing positions
  keep them ranked (`PlacedList.Ranked.subst`, `PlacedList.Ranked.rest`).
* `PlacedList.CommVariant f nil`: variants fixing positions modulo commutativity.
* `CommutativeConfiguration ar f nil Pos`: the ranked lists on positions in `Pos` up to these
  variants, with their positions (`positions`), their types (`typ`, the heads of the items, as for
  `PlacedConfiguration`) and the transports along the permutations of `Pos` (a `MulAction`).
* `CommutativeConfiguration.varCount`: the number of variables of the items at a set of positions,
  which variants modulo commutativity keep; `mk_ne_mk_of_varCount_ne` and `mk_ofEmbedding_ne`
  separate configurations by it.
* `PlacedList.ofEmbedding`: the list with the item `F i` at the position `ι i`, for `i` in a finite
  set, and `PlacedList.rest`: a list without two of its positions, the list of the other positions
  of a pair. `CommutativeConfiguration.mk_rest_subst_ofEmbedding` and `mk_rest_ofEmbedding`
  compute the configurations of the rest of such a list, with or without a substitution.

Paper II's configurations of commutative contraction also have a product. Remark 3.15 does not use
it (`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/NoStagedContraction.lean`), so it is not
defined here. Commutativity is taken on all terms of the calculus of pairs and then restricted to
the ranked lists. For a binary symbol, `Term.binary f nil t t'` is also the core's encoding of
`f(t, t')` (`RankedTerm.encode` in `TranscendentalSyntax/Sources/RankedTerms.lean`), which writes
constants and unary applications differently.

The package declarations used are `PlacedList` with the constructor `mk`, the fields `positions`
and `item`, and `transport`, `mem_transport_positions`, `transport_one`, `transport_mul`, `subst`,
`itemVars`, `mem_itemVars` and `mk.injEq`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`);
`Item.rename_id`, `Item.rename_rename`, `Item.rename_perm_symm` and `Item.mem_vars_rename`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Configuration.lean`); and `Item.head`,
`Item.head_rename`, `Item.arg`, `Item.arg_subst` and `Item.vars_eq_arg_vars`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`). The core declarations used
are `Term`, `Term.var`, `Term.symbol`, `Term.pair`, `Term.list`, `Term.subst`, `Term.subst_list`,
`Term.vars`, `Item`, `Item.term`, `Item.subst`, `Item.rename`, `Item.vars` and `Sign`.
-/

namespace Contraction

open TranscendentalSyntax

universe u v w

variable {Symbol : Type u}

/-! ## Binary applications and commutativity -/

namespace Term

/-- The application `f(t, t')` of a binary symbol `f` (Paper II, Section 3.5): the tuple
`(f, (t, (t', nil)))` of the calculus of pairs. -/
def binary (f nil : Symbol) (t t' : Term Symbol) : Term Symbol :=
  .pair (.symbol f) (.pair t (.pair t' (.symbol nil)))

@[simp] theorem subst_binary (ρ : ℕ → Term Symbol) (f nil : Symbol) (t t' : Term Symbol) :
    (binary f nil t t').subst ρ = binary f nil (t.subst ρ) (t'.subst ρ) := rfl

theorem mem_vars_binary {f nil : Symbol} {t t' : Term Symbol} {x : ℕ} :
    x ∈ (binary f nil t t').vars ↔ x ∈ t.vars ∨ x ∈ t'.vars := by
  simp [binary, Term.vars]

/-- Two terms are *equal modulo the commutativity of `f`* (Paper II, Section 3.5, terms taken
modulo commutativity): the least congruence of the calculus of pairs that relates `f(t, t')` and
`f(t', t)` for all terms `t` and `t'`. -/
inductive EqModComm (f nil : Symbol) : Term Symbol → Term Symbol → Prop
  | refl (t : Term Symbol) : EqModComm f nil t t
  | swap (t t' : Term Symbol) : EqModComm f nil (binary f nil t t') (binary f nil t' t)
  | pair {a a' b b' : Term Symbol} :
      EqModComm f nil a a' → EqModComm f nil b b' → EqModComm f nil (.pair a b) (.pair a' b')
  | symm {s t : Term Symbol} : EqModComm f nil s t → EqModComm f nil t s
  | trans {s t t' : Term Symbol} :
      EqModComm f nil s t → EqModComm f nil t t' → EqModComm f nil s t'

namespace EqModComm

variable {f nil : Symbol}

/-- Equality modulo commutativity commutes with substitution. -/
theorem subst {s t : Term Symbol} (h : EqModComm f nil s t) (ρ : ℕ → Term Symbol) :
    EqModComm f nil (s.subst ρ) (t.subst ρ) := by
  induction h with
  | refl t => exact .refl _
  | swap t t' =>
    rw [subst_binary, subst_binary]
    exact .swap _ _
  | pair _ _ iha ihb => exact .pair iha ihb
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Equality modulo commutativity keeps the variables of a term. -/
theorem mem_vars_iff {s t : Term Symbol} (h : EqModComm f nil s t) {x : ℕ} :
    x ∈ s.vars ↔ x ∈ t.vars := by
  induction h with
  | refl => exact Iff.rfl
  | swap t t' => rw [mem_vars_binary, mem_vars_binary, or_comm]
  | pair _ _ iha ihb => simp only [Term.vars, List.mem_append, iha, ihb]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

end EqModComm

/-- The *ranked terms* over the arities `ar` (Paper II, Section 3.5): the variables, the constants
`c` with `ar c = 0`, and the applications of a symbol `g` with `ar g ≥ 1` to `ar g` ranked terms,
which are the pair `(g, t₁)` when `ar g = 1` and the tuple `(g, (t₁, (…, (tₖ, nil))))` when
`ar g = k ≥ 2`. -/
inductive Ranked (ar : Symbol → ℕ) (nil : Symbol) : Term Symbol → Prop
  | var (x : ℕ) : Ranked ar nil (.var x)
  | const {c : Symbol} : ar c = 0 → Ranked ar nil (.symbol c)
  | unary {g : Symbol} {t : Term Symbol} : ar g = 1 → Ranked ar nil t →
      Ranked ar nil (.pair (.symbol g) t)
  | app {g : Symbol} {ts : List (Term Symbol)} : ar g = ts.length → 2 ≤ ts.length →
      (∀ t ∈ ts, Ranked ar nil t) → Ranked ar nil (.pair (.symbol g) (Term.list nil ts))

/-- An application of a symbol of arity two to two ranked terms is ranked. -/
theorem ranked_binary {ar : Symbol → ℕ} {f nil : Symbol} (hf : ar f = 2) {t t' : Term Symbol}
    (ht : Ranked ar nil t) (ht' : Ranked ar nil t') : Ranked ar nil (binary f nil t t') :=
  Ranked.app (ar := ar) (nil := nil) (g := f) (ts := [t, t']) (by simp [hf]) (by simp)
    (by simp [ht, ht'])

/-- Substituting ranked terms for variables keeps terms ranked (Paper II, Section 3.5). -/
theorem Ranked.subst {ar : Symbol → ℕ} {nil : Symbol} {t : Term Symbol} (ht : Ranked ar nil t)
    {θ : ℕ → Term Symbol} (hθ : ∀ x, Ranked ar nil (θ x)) : Ranked ar nil (t.subst θ) := by
  induction ht with
  | var x => exact hθ x
  | const h => exact .const h
  | unary h _ ih => exact .unary h ih
  | @app g ts h hlen _ ih =>
    show Ranked ar nil (.pair (.symbol g) ((Term.list nil ts).subst θ))
    rw [TranscendentalSyntax.Term.subst_list]
    refine .app (by rw [List.length_map]; exact h) (by rw [List.length_map]; exact hlen) ?_
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    exact ih t ht

/-- Updating a substitution by ranked terms at one variable keeps its values ranked. -/
theorem Ranked.update {ar : Symbol → ℕ} {nil : Symbol} {θ : ℕ → Term Symbol}
    (hθ : ∀ x, Ranked ar nil (θ x)) (x : ℕ) {t : Term Symbol} (ht : Ranked ar nil t) :
    ∀ y, Ranked ar nil (Function.update θ x t y) := fun y => by
  rcases eq_or_ne y x with rfl | h
  · rw [Function.update_self]
    exact ht
  · rw [Function.update_of_ne h]
    exact hθ y

end Term

namespace Item

/-- Two items are *equal modulo the commutativity of `f`* when they have the same head, the sign
and the symbol of a literal or nothing for a term, and arguments equal modulo commutativity. -/
def EqModComm (f nil : Symbol) (i i' : Item Symbol) : Prop :=
  Item.head i = Item.head i' ∧ Term.EqModComm f nil (Item.arg i) (Item.arg i')

namespace EqModComm

variable {f nil : Symbol}

theorem refl (i : Item Symbol) : EqModComm f nil i i := ⟨rfl, .refl _⟩

theorem symm {i i' : Item Symbol} (h : EqModComm f nil i i') : EqModComm f nil i' i :=
  ⟨h.1.symm, h.2.symm⟩

theorem trans {i i' i'' : Item Symbol} (h : EqModComm f nil i i') (h' : EqModComm f nil i' i'') :
    EqModComm f nil i i'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Equality modulo commutativity commutes with renaming. -/
theorem rename {i i' : Item Symbol} (h : EqModComm f nil i i') (g : ℕ → ℕ) :
    EqModComm f nil (i.rename g) (i'.rename g) := by
  refine ⟨by rw [Item.head_rename, Item.head_rename, h.1], ?_⟩
  simp only [TranscendentalSyntax.Item.rename, Item.arg_subst]
  exact h.2.subst _

/-- Equality modulo commutativity keeps the variables of an item. -/
theorem mem_vars_iff {i i' : Item Symbol} (h : EqModComm f nil i i') {x : ℕ} :
    x ∈ i.vars ↔ x ∈ i'.vars := by
  rw [Item.vars_eq_arg_vars, Item.vars_eq_arg_vars]
  exact h.2.mem_vars_iff

end EqModComm

end Item

/-! ## Variants modulo commutativity and ranked lists -/

namespace PlacedList

variable {Pos : Type v}

/-- Two lists on positions are *variants fixing positions modulo the commutativity of `f`* (Paper
II, Section 3.5, the configurations of commutative contraction) when they have the same positions
and one renaming of the variables takes the item of the first at each position to an item equal,
modulo commutativity, to the item of the second there. -/
def CommVariant (f nil : Symbol) (L L' : PlacedList Symbol Pos) : Prop :=
  L.positions = L'.positions ∧
    ∃ σ : Equiv.Perm ℕ, ∀ p ∈ L.positions, Item.EqModComm f nil (L'.item p) ((L.item p).rename σ)

namespace CommVariant

variable {f nil : Symbol}

theorem refl (L : PlacedList Symbol Pos) : CommVariant f nil L L :=
  ⟨rfl, 1, fun p _ => by
    rw [Equiv.Perm.coe_one, Item.rename_id]
    exact Item.EqModComm.refl _⟩

theorem symm {L L' : PlacedList Symbol Pos} (h : CommVariant f nil L L') :
    CommVariant f nil L' L := by
  obtain ⟨hpos, σ, hσ⟩ := h
  refine ⟨hpos.symm, σ.symm, fun p hp => ?_⟩
  have h' := (hσ p (by rwa [hpos])).rename σ.symm
  rw [Item.rename_perm_symm] at h'
  exact h'.symm

theorem trans {L L' L'' : PlacedList Symbol Pos} (h : CommVariant f nil L L')
    (h' : CommVariant f nil L' L'') : CommVariant f nil L L'' := by
  obtain ⟨hpos, σ, hσ⟩ := h
  obtain ⟨hpos', τ, hτ⟩ := h'
  refine ⟨hpos.trans hpos', τ * σ, fun p hp => ?_⟩
  have h₁ := (hσ p hp).rename τ
  rw [Item.rename_rename] at h₁
  rw [Equiv.Perm.coe_mul]
  exact (hτ p (hpos ▸ hp)).trans h₁

/-- Two lists with the same positions and the same items there are variants. -/
theorem of_eqOn {L L' : PlacedList Symbol Pos} (hpos : L.positions = L'.positions)
    (h : ∀ p ∈ L.positions, L'.item p = L.item p) : CommVariant f nil L L' :=
  ⟨hpos, 1, fun p hp => by
    rw [h p hp, Equiv.Perm.coe_one, Item.rename_id]
    exact Item.EqModComm.refl _⟩

theorem transport {L L' : PlacedList Symbol Pos} (π : Equiv.Perm Pos)
    (h : CommVariant f nil L L') : CommVariant f nil (L.transport π) (L'.transport π) := by
  obtain ⟨hpos, σ, hσ⟩ := h
  refine ⟨by rw [PlacedList.transport, PlacedList.transport, hpos], σ, fun p hp => ?_⟩
  exact hσ _ (mem_transport_positions.1 hp)

end CommVariant

/-- A list on positions is *ranked* (Paper II, Section 3.5) when the item at each of its positions
has a ranked argument: it is a ranked term, or a literal of a ranked term. -/
def Ranked (ar : Symbol → ℕ) (nil : Symbol) (L : PlacedList Symbol Pos) : Prop :=
  ∀ p ∈ L.positions, Term.Ranked ar nil (Item.arg (L.item p))

theorem Ranked.transport {ar : Symbol → ℕ} {nil : Symbol} {L : PlacedList Symbol Pos}
    (h : L.Ranked ar nil) (π : Equiv.Perm Pos) : (L.transport π).Ranked ar nil :=
  fun _ hp => h _ (mem_transport_positions.1 hp)

theorem Ranked.subst {ar : Symbol → ℕ} {nil : Symbol} {L : PlacedList Symbol Pos}
    (h : L.Ranked ar nil) {θ : ℕ → Term Symbol} (hθ : ∀ x, Term.Ranked ar nil (θ x)) :
    (L.subst θ).Ranked ar nil := fun p hp => by
  show Term.Ranked ar nil (Item.arg ((L.item p).subst θ))
  rw [Item.arg_subst]
  exact (h p hp).subst hθ

/-! ### Lists given by a family over an embedding -/

/-- The list on positions with the item `F i` at the position `ι i`, for `i ∈ S`. -/
noncomputable def ofEmbedding {I : Type w} (ι : I ↪ Pos) (S : Finset I) (F : I → Item Symbol) :
    PlacedList Symbol Pos :=
  ⟨S.map ι, Function.extend ι F fun _ => .term (.var 0)⟩

section OfEmbedding

variable {I : Type w} (ι : I ↪ Pos) (S : Finset I) (F : I → Item Symbol)

@[simp] theorem positions_ofEmbedding : (ofEmbedding ι S F).positions = S.map ι := rfl

@[simp] theorem item_ofEmbedding (i : I) : (ofEmbedding ι S F).item (ι i) = F i :=
  ι.injective.extend_apply F (fun _ => .term (.var 0)) i

theorem mem_positions_ofEmbedding {i : I} : ι i ∈ (ofEmbedding ι S F).positions ↔ i ∈ S :=
  Finset.mem_map' ι

variable {ι S F}

theorem ranked_ofEmbedding {ar : Symbol → ℕ} {nil : Symbol}
    (h : ∀ i ∈ S, Term.Ranked ar nil (Item.arg (F i))) : (ofEmbedding ι S F).Ranked ar nil := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hp
  rw [item_ofEmbedding]
  exact h i hi

/-- Substitution in a list given by a family is substitution in the family, up to the items off
its positions. -/
theorem commVariant_subst_ofEmbedding {f nil : Symbol} (θ : ℕ → Term Symbol) :
    CommVariant f nil ((ofEmbedding ι S F).subst θ) (ofEmbedding ι S fun i => (F i).subst θ) :=
  CommVariant.of_eqOn rfl fun p hp => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
    simp [PlacedList.subst]

/-- Two families whose items are equal modulo commutativity on `S` give variants. -/
theorem commVariant_ofEmbedding_of_eqModComm {f nil : Symbol} {G : I → Item Symbol}
    (h : ∀ i ∈ S, Item.EqModComm f nil (G i) (F i)) :
    CommVariant f nil (ofEmbedding ι S F) (ofEmbedding ι S G) :=
  ⟨rfl, 1, fun p hp => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hp
    rw [item_ofEmbedding, item_ofEmbedding, Equiv.Perm.coe_one, Item.rename_id]
    exact h i hi⟩

/-- Two families that agree on `S` give variants. -/
theorem commVariant_ofEmbedding_congr {f nil : Symbol} {G : I → Item Symbol}
    (h : ∀ i ∈ S, G i = F i) : CommVariant f nil (ofEmbedding ι S F) (ofEmbedding ι S G) :=
  commVariant_ofEmbedding_of_eqModComm fun i hi => by
    rw [h i hi]
    exact Item.EqModComm.refl _

end OfEmbedding

variable [DecidableEq Pos]

/-- The list `L` without the positions `p` and `q`: for a pair `{p, q}`, the list of the other
positions (Paper II, Remark 3.15). -/
def rest (L : PlacedList Symbol Pos) (p q : Pos) : PlacedList Symbol Pos :=
  ⟨L.positions \ {p, q}, L.item⟩

theorem rest_ofEmbedding {I : Type w} [DecidableEq I] (ι : I ↪ Pos) (S : Finset I)
    (F : I → Item Symbol) (i j : I) :
    (ofEmbedding ι S F).rest (ι i) (ι j) = ofEmbedding ι (S \ {i, j}) F := by
  simp only [rest, ofEmbedding, mk.injEq, and_true]
  rw [Finset.map_sdiff, Finset.map_insert, Finset.map_singleton]

theorem Ranked.rest {ar : Symbol → ℕ} {nil : Symbol} {L : PlacedList Symbol Pos}
    (h : L.Ranked ar nil) (p q : Pos) : (L.rest p q).Ranked ar nil :=
  fun r hr => h r (Finset.mem_sdiff.1 hr).1

/-- The variables of the items at the positions of `L` that lie in `Q`: those of the list on
these positions (`itemVars`). -/
def varsOn (L : PlacedList Symbol Pos) (Q : Finset Pos) : Finset ℕ :=
  itemVars ⟨Q ∩ L.positions, L.item⟩

theorem mem_varsOn {L : PlacedList Symbol Pos} {Q : Finset Pos} {y : ℕ} :
    y ∈ L.varsOn Q ↔ ∃ p ∈ Q, p ∈ L.positions ∧ y ∈ (L.item p).vars := by
  simp [varsOn, mem_itemVars, Finset.mem_inter, and_assoc]

/-- Variants modulo commutativity have as many variables at each set of positions. -/
theorem CommVariant.card_varsOn {f nil : Symbol} {L L' : PlacedList Symbol Pos}
    (h : CommVariant f nil L L') (Q : Finset Pos) : (L'.varsOn Q).card = (L.varsOn Q).card := by
  obtain ⟨hpos, σ, hσ⟩ := h
  have key : L'.varsOn Q = (L.varsOn Q).map σ.toEmbedding := by
    ext y
    rw [Finset.mem_map_equiv, mem_varsOn, mem_varsOn]
    constructor
    · rintro ⟨p, hpQ, hp, hy⟩
      have hpL : p ∈ L.positions := by rwa [hpos]
      refine ⟨p, hpQ, hpL, ?_⟩
      obtain ⟨x, hx, rfl⟩ := Item.mem_vars_rename.1 ((hσ p hpL).mem_vars_iff.1 hy)
      simpa using hx
    · rintro ⟨p, hpQ, hp, hy⟩
      refine ⟨p, hpQ, hpos ▸ hp, (hσ p hp).mem_vars_iff.2 ?_⟩
      exact Item.mem_vars_rename.2 ⟨_, hy, by simp⟩
  rw [key, Finset.card_map]

/-- The variables of a list given by a family, at the positions of a set of indices. -/
theorem varsOn_ofEmbedding {I : Type w} [DecidableEq I] (ι : I ↪ Pos) (S Q : Finset I)
    (F : I → Item Symbol) :
    (ofEmbedding ι S F).varsOn (Q.map ι) = (Q ∩ S).biUnion fun i => (F i).vars.toFinset := by
  ext y
  rw [mem_varsOn, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hpQ, hp, hy⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hpQ
    rw [mem_positions_ofEmbedding] at hp
    rw [item_ofEmbedding] at hy
    exact ⟨i, Finset.mem_inter.2 ⟨hi, hp⟩, List.mem_toFinset.2 hy⟩
  · rintro ⟨i, hi, hy⟩
    obtain ⟨hiQ, hiS⟩ := Finset.mem_inter.1 hi
    refine ⟨ι i, Finset.mem_map_of_mem ι hiQ, (mem_positions_ofEmbedding ι S F).2 hiS, ?_⟩
    rw [item_ofEmbedding]
    exact List.mem_toFinset.1 hy

end PlacedList

/-! ## The configurations of commutative contraction -/

/-- Variants fixing positions modulo commutativity, on the ranked lists on positions. -/
def rankedCommSetoid (ar : Symbol → ℕ) (f nil : Symbol) (Pos : Type v) :
    Setoid {L : PlacedList Symbol Pos // L.Ranked ar nil} where
  r L L' := L.1.CommVariant f nil L'.1
  iseqv := ⟨fun L => .refl L.1, .symm, .trans⟩

/-- **The configurations of commutative contraction** (Paper II at main 1bc4e5e9, Section 3.5,
before Proposition 3.14, ALG-026): the ranked lists on positions in `Pos` up to variants fixing
positions, with terms taken modulo the commutativity of `f`. -/
def CommutativeConfiguration (ar : Symbol → ℕ) (f nil : Symbol) (Pos : Type v) : Type (max u v) :=
  Quotient (rankedCommSetoid ar f nil Pos)

namespace CommutativeConfiguration

variable {ar : Symbol → ℕ} {nil : Symbol} {Pos : Type v}

/-- The configuration of a ranked list on positions. -/
def mk (f : Symbol) (L : PlacedList Symbol Pos) (hL : L.Ranked ar nil) :
    CommutativeConfiguration ar f nil Pos :=
  Quotient.mk _ ⟨L, hL⟩

variable {f : Symbol}

theorem mk_eq_mk {L L' : PlacedList Symbol Pos} {hL : L.Ranked ar nil} {hL' : L'.Ranked ar nil} :
    mk f L hL = mk f L' hL' ↔ L.CommVariant f nil L' :=
  Quotient.eq

@[elab_as_elim]
theorem ind {motive : CommutativeConfiguration ar f nil Pos → Prop}
    (h : ∀ L hL, motive (mk f L hL)) (C : CommutativeConfiguration ar f nil Pos) : motive C :=
  Quotient.ind (fun L => h L.1 L.2) C

/-- The positions of a configuration. -/
def positions (C : CommutativeConfiguration ar f nil Pos) : Finset Pos :=
  Quotient.liftOn C (fun L => L.1.positions) fun _ _ h => h.1

@[simp] theorem positions_mk (L : PlacedList Symbol Pos) (hL : L.Ranked ar nil) :
    (mk f L hL).positions = L.positions := rfl

/-! ### Transport -/

/-- Permutations of `Pos` transport configurations: the item at `p` moves to `π p`. -/
instance : MulAction (Equiv.Perm Pos) (CommutativeConfiguration ar f nil Pos) where
  smul π := Quotient.map (fun L => ⟨L.1.transport π, L.2.transport π⟩)
    fun _ _ h => PlacedList.CommVariant.transport π h
  one_smul C := Quotient.inductionOn C fun L =>
    congrArg (Quotient.mk _) (Subtype.ext (PlacedList.transport_one L.1))
  mul_smul π π' C := Quotient.inductionOn C fun L =>
    congrArg (Quotient.mk _) (Subtype.ext (PlacedList.transport_mul π π' L.1))

theorem smul_mk (π : Equiv.Perm Pos) (L : PlacedList Symbol Pos) (hL : L.Ranked ar nil) :
    π • mk f L hL = mk f (L.transport π) (hL.transport π) := rfl

theorem positions_smul (π : Equiv.Perm Pos) (C : CommutativeConfiguration ar f nil Pos) :
    (π • C).positions = C.positions.map π.toEmbedding := by
  induction C using ind with
  | h L hL => rfl

variable [DecidableEq Pos]

/-- The type of a configuration at a position: the head of its item there, the sign and the symbol
of a literal or `none` for a term, and `none` off the positions. These are the types of Paper II at
main 1bc4e5e9, Proposition 3.11(2) (ALG-023), which commutative contraction takes in Section 3.5. -/
def typ (C : CommutativeConfiguration ar f nil Pos) (p : Pos) : Option (Sign × Symbol) :=
  Quotient.liftOn C (fun L => if p ∈ L.1.positions then Item.head (L.1.item p) else none)
    fun L L' h => by
      obtain ⟨hpos, σ, hσ⟩ := h
      by_cases hp : p ∈ L.1.positions
      · have hp' : p ∈ L'.1.positions := hpos ▸ hp
        simp only [hp, hp', ↓reduceIte]
        rw [(hσ p hp).1, Item.head_rename]
      · have hp' : p ∉ L'.1.positions := hpos ▸ hp
        simp only [hp, hp', ↓reduceIte]

theorem typ_mk_of_mem {L : PlacedList Symbol Pos} {hL : L.Ranked ar nil} {p : Pos}
    (hp : p ∈ L.positions) : (mk f L hL).typ p = Item.head (L.item p) := by
  simp only [typ, mk, Quotient.liftOn_mk, hp, ↓reduceIte]

theorem typ_mk_of_not_mem {L : PlacedList Symbol Pos} {hL : L.Ranked ar nil} {p : Pos}
    (hp : p ∉ L.positions) : (mk f L hL).typ p = none := by
  simp only [typ, mk, Quotient.liftOn_mk, hp, ↓reduceIte]

theorem typ_smul (π : Equiv.Perm Pos) (C : CommutativeConfiguration ar f nil Pos) (p : Pos) :
    (π • C).typ (π p) = C.typ p := by
  induction C using ind with
  | h L hL =>
    rw [smul_mk]
    by_cases hp : p ∈ L.positions
    · rw [typ_mk_of_mem (PlacedList.mem_transport_positions.2 (by simpa using hp)),
        typ_mk_of_mem hp]
      simp [PlacedList.transport]
    · rw [typ_mk_of_not_mem (fun h => hp (by simpa using PlacedList.mem_transport_positions.1 h)),
        typ_mk_of_not_mem hp]

/-! ### Separating configurations -/

/-- The number of variables of the items at the positions of a configuration that lie in `Q`. -/
def varCount (C : CommutativeConfiguration ar f nil Pos) (Q : Finset Pos) : ℕ :=
  Quotient.liftOn C (fun L => (L.1.varsOn Q).card) fun _ _ h => (h.card_varsOn Q).symm

@[simp] theorem varCount_mk (L : PlacedList Symbol Pos) (hL : L.Ranked ar nil) (Q : Finset Pos) :
    (mk f L hL).varCount Q = (L.varsOn Q).card := rfl

/-- A list given by a family, without two positions and with a substitution applied, has the
configuration of the family substituted at the other positions. -/
theorem mk_rest_subst_ofEmbedding {I : Type w} [DecidableEq I] {ι : I ↪ Pos} {S S' : Finset I}
    {F G : I → Item Symbol} {i j : I} {θ : ℕ → Term Symbol} (hS : S \ {i, j} = S')
    (hG : ∀ l ∈ S', G l = (F l).subst θ)
    {hL : (((PlacedList.ofEmbedding ι S F).rest (ι i) (ι j)).subst θ).Ranked ar nil}
    {hL' : (PlacedList.ofEmbedding ι S' G).Ranked ar nil} :
    mk f (((PlacedList.ofEmbedding ι S F).rest (ι i) (ι j)).subst θ) hL =
      mk f (PlacedList.ofEmbedding ι S' G) hL' := by
  rw [mk_eq_mk, PlacedList.rest_ofEmbedding, hS]
  exact (PlacedList.commVariant_subst_ofEmbedding θ).trans
    (PlacedList.commVariant_ofEmbedding_congr hG)

/-- A list given by a family, without two positions, has the configuration of the family at the
other positions. -/
theorem mk_rest_ofEmbedding {I : Type w} [DecidableEq I] {ι : I ↪ Pos} {S S' : Finset I}
    {F G : I → Item Symbol} {i j : I} (hS : S \ {i, j} = S') (hG : ∀ l ∈ S', G l = F l)
    {hL : ((PlacedList.ofEmbedding ι S F).rest (ι i) (ι j)).Ranked ar nil}
    {hL' : (PlacedList.ofEmbedding ι S' G).Ranked ar nil} :
    mk f ((PlacedList.ofEmbedding ι S F).rest (ι i) (ι j)) hL =
      mk f (PlacedList.ofEmbedding ι S' G) hL' := by
  rw [mk_eq_mk, PlacedList.rest_ofEmbedding, hS]
  exact PlacedList.commVariant_ofEmbedding_congr hG

/-- Lists with different numbers of variables at some set of positions give different
configurations. -/
theorem mk_ne_mk_of_varCount_ne {L L' : PlacedList Symbol Pos} {hL : L.Ranked ar nil}
    {hL' : L'.Ranked ar nil} {Q : Finset Pos} (h : (L.varsOn Q).card ≠ (L'.varsOn Q).card) :
    mk f L hL ≠ mk f L' hL' := fun e => h (by
  rw [← varCount_mk (f := f) L hL Q, ← varCount_mk (f := f) L' hL' Q, e])

omit [DecidableEq Pos] in
/-- Lists given by families with different numbers of variables at the positions of some set of
indices give different configurations. -/
theorem mk_ofEmbedding_ne {I : Type w} [DecidableEq I] {ι : I ↪ Pos} {S S' : Finset I}
    {F G : I → Item Symbol} {hL : (PlacedList.ofEmbedding ι S F).Ranked ar nil}
    {hL' : (PlacedList.ofEmbedding ι S' G).Ranked ar nil} (Q : Finset I)
    (h : ((Q ∩ S).biUnion fun i => (F i).vars.toFinset).card ≠
      ((Q ∩ S').biUnion fun i => (G i).vars.toFinset).card) :
    mk f (PlacedList.ofEmbedding ι S F) hL ≠ mk f (PlacedList.ofEmbedding ι S' G) hL' := by
  classical
  exact mk_ne_mk_of_varCount_ne (Q := Q.map ι) (by
    rwa [PlacedList.varsOn_ofEmbedding, PlacedList.varsOn_ofEmbedding])

end CommutativeConfiguration

end Contraction
