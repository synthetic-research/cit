import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Embedding.Basic
import TranscendentalSyntax.Interactions.Sign

/-!
# The rules of execution behind the category Prog

Paper III (Logic) at 964c2c6a, Section 2, proves that the series at `1` form a compact closed
category `Prog` (Theorem 2.8, LOG-008). Its proof uses a few rules of execution only. This module
states them as the axioms of a class, `ExecutionRules`, so that the category can be built from
any family of series that satisfies them:

* the series form a commutative monoid under `+`, with the empty series `0` as unit
  (Definition 2.5, LOG-005);
* staging (X2) and independent parts (X3) of Lemma 2.6 (LOG-006);
* the support of an execution, from the step *Composition* of the proof of Theorem 2.8;
* the relabelling equation `(ρσ)_{ρ(R)} = ρ(σ_R)` of the paragraph after Lemma 2.6;
* the identity law, from the step *Identities* of the proof of Theorem 2.8: executing a series
  together with the wires from its symbols on `T` to a copy of `T` relabels `T` to the copy.

**Symbol types.** Paper III works in one set `Sym` of symbols and replaces interfaces that share
symbols by relabelled copies (Definition 2.7, LOG-007). Here the series form a family `Series α`,
one for each type `α` of the symbols of literals, and relabelling goes along injections `α ↪ β`
between different symbol types. Relabelling acts on the symbols of literals only: Paper III says
that "terms, and the symbols inside them, are left alone", so the arguments of literals are not
part of the symbol type. A morphism `R → S` of `Prog` is then a series over `R ⊕ S`, a disjoint
union that is a canonical choice of copies (`TranscendentalSyntaxMathlib/ExecutionRules/Category.lean`). Two rules
come with this choice, which Paper III does not need to state in one set of symbols: relabelling
is injective, and a series whose literals all have their symbols in the range of an injection is
a relabelling along it (`exists_relabel`).

**Derived rules.** The module also proves: staging in the form `(σ_R)_S = σ_{R ∪ S}`
(`execute_execute`); a summand without literals on `S` is left alone by executing `S`
(`execute_add_of_noLiteralOn`); (X3) without the hypothesis `R ∩ S = ∅`
(`execute_add_execute_of_noLiteralOn`); conversely, (X2) and (X3) from these two rules, support
and `σ_∅ = σ` (`staging_of_rules`, `independent_of_rules`); the identity law along any injections
with disjoint ranges (`execute_relabel_add_wires`); and the composite of two families of wires
(`execute_wires_add_wires`).

It uses the core's `TranscendentalSyntax.Sign` and `TranscendentalSyntax.Sign.flip`.
-/

namespace Contraction.Logic

open TranscendentalSyntax (Sign)
open Function (Embedding)

universe u v

/-- The wire of the sign `s` from `a` to `b`, given the wires `wire a b`, each standing for the
clause `[a⁻(y), b⁺(y)]`: it is `wire a b` for `s = +` and `wire b a` for `s = −`, that is, the
clause `[a^∓(y), b^±(y)]` for `s = ±`. It takes a literal of the sign `s` on `a` and passes it on
to `b`; the wires of the identity `id_R` of Definition 2.7 (LOG-007) are those of the signs of
`R`, from each symbol of `R` to its copy. -/
def signedWire {α : Type u} {W : Type v} (wire : α → α → W) : Sign → α → α → W
  | .pos, a, b => wire a b
  | .neg, a, b => wire b a

/-- A wire read backwards, with the opposite sign, is the same clause. -/
@[simp] theorem signedWire_flip {α : Type u} {W : Type v} (wire : α → α → W) (s : Sign)
    (a b : α) : signedWire wire s.flip b a = signedWire wire s a b := by
  cases s <;> rfl

/-- The embedding of `α ⊕ β` that two embeddings with disjoint ranges give. -/
def sumElimEmbedding {α β γ : Type*} (f : α ↪ γ) (g : β ↪ γ) (h : ∀ a b, f a ≠ g b) :
    α ⊕ β ↪ γ :=
  ⟨Sum.elim f g, f.injective.sumElim g.injective h⟩

@[simp] theorem sumElimEmbedding_apply {α β γ : Type*} (f : α ↪ γ) (g : β ↪ γ)
    (h : ∀ a b, f a ≠ g b) (x : α ⊕ β) : sumElimEmbedding f g h x = Sum.elim f g x := rfl

/-- **The rules of execution** that the proof of Paper III's Theorem 2.8 (LOG-008), at 964c2c6a,
uses, for a family of series `Series α`, one for each type `α` of the symbols of literals.

The data are the sum of series (an instance argument, Definition 2.5, LOG-005), their literals
(`HasLiteral`, a symbol and a sign), relabelling (`relabel`), the wires (`wire`) and execution on
a set of symbols (`execute`, Definition 2.5). The axioms are the rules of Lemma 2.6 (LOG-006) that
the proof uses, support, relabelling and the identity law, each with its source in its
docstring. Lemma 2.6's (X1), presentation invariance, is not among them: the proof of Theorem 2.8
does not use it. -/
class ExecutionRules (Series : Type u → Type v) [∀ α, AddCommMonoid (Series α)] where
  /-- Relabelling along an injection `e` of symbols replaces the symbol `a` of each literal by
  `e a`; terms, and the symbols inside them, are left alone (Paper III, the paragraph after
  Lemma 2.6). It is additive, as it acts clause by clause. -/
  relabel {α β : Type u} (e : α ↪ β) : Series α →+ Series β
  /-- Relabelling along the identity changes nothing. -/
  relabel_refl {α : Type u} (σ : Series α) : relabel (Embedding.refl α) σ = σ
  /-- Relabelling along `e` and then along `e'` is relabelling along their composite. -/
  relabel_trans {α β γ : Type u} (e : α ↪ β) (e' : β ↪ γ) (σ : Series α) :
    relabel (e.trans e') σ = relabel e' (relabel e σ)
  /-- Relabelling along an injection loses nothing. -/
  relabel_injective {α β : Type u} (e : α ↪ β) : Function.Injective (relabel e)
  /-- `HasLiteral σ a s`: a clause of `σ` has a literal with the symbol `a` and the sign `s`. -/
  HasLiteral {α : Type u} : Series α → α → Sign → Prop
  /-- The empty series has no clause, hence no literal (Definition 2.5). -/
  not_hasLiteral_zero {α : Type u} (a : α) (s : Sign) : ¬HasLiteral (0 : Series α) a s
  /-- A literal of `σ + τ` is a literal of `σ` or of `τ`. -/
  hasLiteral_add {α : Type u} {σ τ : Series α} {a : α} {s : Sign} :
    HasLiteral (σ + τ) a s → HasLiteral σ a s ∨ HasLiteral τ a s
  /-- The literals of `ρσ` are those of `σ`, with their symbols relabelled and their signs. -/
  hasLiteral_relabel {α β : Type u} (e : α ↪ β) {σ : Series α} {b : β} {s : Sign} :
    HasLiteral (relabel e σ) b s ↔ ∃ a, e a = b ∧ HasLiteral σ a s
  /-- A series whose literals all have their symbols in the range of an injection `e` is a
  relabelling along `e`: it has no clause outside the range. In Paper III's one set of symbols
  this is the identification of a series that lies on an interface with a series over its
  symbols. -/
  exists_relabel {α β : Type u} (e : α ↪ β) (σ : Series β)
    (h : ∀ b s, HasLiteral σ b s → b ∈ Set.range e) : ∃ τ, relabel e τ = σ
  /-- The wire `[a⁻(y), b⁺(y)]`, a clause of weight `1` (Definition 2.7, LOG-007). -/
  wire {α : Type u} (a b : α) : Series α
  /-- Relabelling a wire relabels its two ends. -/
  relabel_wire {α β : Type u} (e : α ↪ β) (a b : α) : relabel e (wire a b) = wire (e a) (e b)
  /-- The literals of the wire `[a⁻(y), b⁺(y)]` are `a⁻` and `b⁺`. -/
  hasLiteral_wire {α : Type u} {a b c : α} {s : Sign} :
    HasLiteral (wire a b) c s → (c = a ∧ s = .neg) ∨ (c = b ∧ s = .pos)
  /-- The execution `σ_R` of a series on a set `R` of symbols (Definition 2.5, LOG-005). -/
  execute {α : Type u} (R : Set α) : Series α → Series α
  /-- **Support**, from the step *Composition* of the proof of Theorem 2.8 (LOG-008): `σ_R` has
  no literal on `R`, and its other literals are literals of `σ`, with their symbols and signs. -/
  hasLiteral_execute {α : Type u} {R : Set α} {σ : Series α} {a : α} {s : Sign} :
    HasLiteral (execute R σ) a s → a ∉ R ∧ HasLiteral σ a s
  /-- **Staging (X2)** of Lemma 2.6 (LOG-006), first part: `σ_∅ = σ`. -/
  execute_empty {α : Type u} (σ : Series α) : execute ∅ σ = σ
  /-- **Staging (X2)** of Lemma 2.6 (LOG-006): `(σ_R + τ)_S = (σ + τ)_{R ∪ S}` when `τ` has no
  literal on `R`. -/
  execute_add_execute {α : Type u} (R S : Set α) (σ τ : Series α)
    (hτ : ∀ a ∈ R, ∀ s, ¬HasLiteral τ a s) :
    execute S (execute R σ + τ) = execute (R ∪ S) (σ + τ)
  /-- **Independent parts (X3)** of Lemma 2.6 (LOG-006): `(σ + τ)_{R ∪ S} = σ_R + τ_S` when
  `R ∩ S = ∅`, `σ` has no literal on `S` and `τ` none on `R`. The hypothesis `R ∩ S = ∅` is not
  needed: see `execute_add_execute_of_noLiteralOn`. -/
  execute_union {α : Type u} (R S : Set α) (σ τ : Series α) (hRS : Disjoint R S)
    (hσ : ∀ a ∈ S, ∀ s, ¬HasLiteral σ a s) (hτ : ∀ a ∈ R, ∀ s, ¬HasLiteral τ a s) :
    execute (R ∪ S) (σ + τ) = execute R σ + execute S τ
  /-- **Relabelling**, the paragraph after Lemma 2.6 (LOG-006): `(ρσ)_{ρ(R)} = ρ(σ_R)`, here for
  an injection `ρ` between symbol types, where Paper III takes a bijection of its one set of
  symbols. -/
  relabel_execute {α β : Type u} (e : α ↪ β) (R : Set α) (σ : Series α) :
    relabel e (execute R σ) = execute (e '' R) (relabel e σ)
  /-- **The identity law**, the step *Identities* of the proof of Theorem 2.8 (LOG-008), which
  Paper III computes with Lemma 2.3 (Free action, LOG-003). Let the literals of `σ` on the
  symbols `T` have the signs `s`. Place `σ` in `(X ⊕ T) ⊕ T`, whose right summand is a copy of
  `T`, beside the wires of the signs `s` from each symbol of `T` to its copy, and execute `T`:
  the result is `σ` with `T` relabelled to the copy, weights kept. -/
  execute_add_wires {X T : Type u} [Fintype T] (σ : Series (X ⊕ T)) (s : T → Sign)
    (hs : ∀ t s', HasLiteral σ (Sum.inr t) s' → s' = s t) :
    execute (Set.range fun t : T => (Sum.inl (Sum.inr t) : (X ⊕ T) ⊕ T))
        (relabel Embedding.inl σ +
          ∑ t, signedWire wire (s t) (Sum.inl (Sum.inr t)) (Sum.inr t)) =
      relabel (Embedding.sumMap Embedding.inl (Embedding.refl T)) σ

namespace ExecutionRules

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {α β γ : Type u}

/-! ### Words for literals -/

/-- `σ` has no literal on the set of symbols `R`. -/
def NoLiteralOn (σ : Series α) (R : Set α) : Prop :=
  ∀ a ∈ R, ∀ s, ¬HasLiteral σ a s

/-- `σ` lies on the signs `sign`: each of its literals has the sign that `sign` gives its symbol
(Definition 2.7, LOG-007, where `sign` is that of an interface). -/
def LiesOn (σ : Series α) (sign : α → Sign) : Prop :=
  ∀ a s, HasLiteral σ a s → s = sign a

theorem noLiteralOn_empty (σ : Series α) : NoLiteralOn σ ∅ := fun _ h => h.elim

theorem NoLiteralOn.mono {σ : Series α} {R S : Set α} (h : NoLiteralOn σ S) (hRS : R ⊆ S) :
    NoLiteralOn σ R := fun a ha => h a (hRS ha)

theorem noLiteralOn_zero (R : Set α) : NoLiteralOn (0 : Series α) R :=
  fun a _ s => not_hasLiteral_zero a s

theorem NoLiteralOn.add {σ τ : Series α} {R : Set α} (hσ : NoLiteralOn σ R)
    (hτ : NoLiteralOn τ R) : NoLiteralOn (σ + τ) R := fun a ha s h =>
  (hasLiteral_add h).elim (hσ a ha s) (hτ a ha s)

theorem LiesOn.add {σ τ : Series α} {sign : α → Sign} (hσ : LiesOn σ sign)
    (hτ : LiesOn τ sign) : LiesOn (σ + τ) sign := fun a s h =>
  (hasLiteral_add h).elim (hσ a s) (hτ a s)

theorem liesOn_zero (sign : α → Sign) : LiesOn (0 : Series α) sign :=
  fun a s h => (not_hasLiteral_zero a s h).elim

/-- A literal of a finite sum is a literal of one of its terms. -/
theorem hasLiteral_sum {ι : Type*} (t : Finset ι) (f : ι → Series α) {a : α} {s : Sign}
    (h : HasLiteral (∑ i ∈ t, f i) a s) : ∃ i ∈ t, HasLiteral (f i) a s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact absurd (by simpa using h) (not_hasLiteral_zero a s)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi] at h
    rcases hasLiteral_add h with h | h
    · exact ⟨i, Finset.mem_insert_self i t, h⟩
    · obtain ⟨j, hj, h⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩

theorem LiesOn.sum {ι : Type*} (t : Finset ι) {f : ι → Series α} {sign : α → Sign}
    (h : ∀ i ∈ t, LiesOn (f i) sign) : LiesOn (∑ i ∈ t, f i) sign := fun a s ha => by
  obtain ⟨i, hi, ha⟩ := hasLiteral_sum t f ha
  exact h i hi a s ha

theorem NoLiteralOn.sum {ι : Type*} (t : Finset ι) {f : ι → Series α} {R : Set α}
    (h : ∀ i ∈ t, NoLiteralOn (f i) R) : NoLiteralOn (∑ i ∈ t, f i) R := fun a ha s h' => by
  obtain ⟨i, hi, h'⟩ := hasLiteral_sum t f h'
  exact h i hi a ha s h'

/-- A relabelled series has a literal on `R` only at the image of a literal on its preimage. -/
theorem noLiteralOn_relabel {e : α ↪ β} {σ : Series α} {R : Set β}
    (h : ∀ a s, HasLiteral σ a s → e a ∉ R) : NoLiteralOn (relabel e σ) R := fun b hb s hs => by
  obtain ⟨a, rfl, ha⟩ := (hasLiteral_relabel e).1 hs
  exact h a s ha hb

/-- A relabelled series lies on `sign'` if the series lies on signs that `sign'` extends. -/
theorem LiesOn.relabel {e : α ↪ β} {σ : Series α} {sign : α → Sign} {sign' : β → Sign}
    (h : LiesOn σ sign) (he : ∀ a, sign' (e a) = sign a) :
    LiesOn (ExecutionRules.relabel e σ) sign' := fun b s hs => by
  obtain ⟨a, rfl, ha⟩ := (hasLiteral_relabel e).1 hs
  rw [he]
  exact h a s ha

/-! ### Relabelling -/

theorem relabel_relabel (e : α ↪ β) (e' : β ↪ γ) (σ : Series α) :
    relabel e' (relabel e σ) = relabel (e.trans e') σ :=
  (relabel_trans e e' σ).symm

/-- Relabelling depends only on the map of symbols. -/
theorem relabel_congr {e e' : α ↪ β} (h : ∀ a, e a = e' a) (σ : Series α) :
    relabel e σ = relabel e' σ := by
  rw [DFunLike.ext e e' h]

theorem relabel_signedWire (e : α ↪ β) (s : Sign) (a b : α) :
    relabel e (signedWire wire s a b : Series α) = signedWire wire s (e a) (e b) := by
  cases s <;> exact relabel_wire e _ _

/-- The literals of the wire of the sign `s` from `a` to `b` are `a` with the sign `-s` and `b`
with the sign `s`. -/
theorem hasLiteral_signedWire {s : Sign} {a b c : α} {s' : Sign}
    (h : HasLiteral (signedWire wire s a b : Series α) c s') :
    (c = a ∧ s' = s.flip) ∨ (c = b ∧ s' = s) := by
  cases s
  · rcases hasLiteral_wire h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
  · rcases hasLiteral_wire h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
    · exact .inl ⟨h1, h2⟩

/-! ### Restriction -/

open Classical in
/-- The series over `α` whose relabelling along `e` is `σ`, when the literals of `σ` all have
their symbols in the range of `e` (`relabel_restrict`); `0` otherwise. -/
noncomputable def restrict (e : α ↪ β) (σ : Series β) : Series α :=
  if h : ∀ b s, HasLiteral σ b s → b ∈ Set.range e then (exists_relabel e σ h).choose else 0

theorem relabel_restrict (e : α ↪ β) {σ : Series β}
    (h : ∀ b s, HasLiteral σ b s → b ∈ Set.range e) : relabel e (restrict e σ) = σ := by
  unfold restrict
  split_ifs
  exact (exists_relabel e σ h).choose_spec

theorem restrict_relabel (e : α ↪ β) (σ : Series α) : restrict e (relabel e σ) = σ := by
  have h : ∀ b s, HasLiteral (relabel e σ) b s → b ∈ Set.range e := fun b s hs => by
    obtain ⟨a, rfl, -⟩ := (hasLiteral_relabel e).1 hs
    exact ⟨a, rfl⟩
  exact relabel_injective e (relabel_restrict e h)

/-! ### Derived rules of execution -/

/-- Staging (X2) with `τ = 0`: executing `R` and then `S` is executing `R ∪ S`. -/
theorem execute_execute (R S : Set α) (σ : Series α) :
    execute S (execute R σ) = execute (R ∪ S) σ := by
  simpa using execute_add_execute R S σ 0 (noLiteralOn_zero R)

/-- A summand without literals on `S` is left alone by executing `S`: (X3) with `R = ∅` and
`σ_∅ = σ` (X2). -/
theorem execute_add_of_noLiteralOn (S : Set α) {σ : Series α} (τ : Series α)
    (hσ : NoLiteralOn σ S) : execute S (σ + τ) = σ + execute S τ := by
  simpa [execute_empty] using
    execute_union ∅ S σ τ (Set.empty_disjoint S) hσ (noLiteralOn_empty τ)

/-- The same, with the inert summand on the right. -/
theorem execute_add_of_noLiteralOn' (S : Set α) (σ : Series α) {τ : Series α}
    (hτ : NoLiteralOn τ S) : execute S (σ + τ) = execute S σ + τ := by
  rw [add_comm, execute_add_of_noLiteralOn S σ hτ, add_comm]

/-- A series without literals on `S` is left alone by executing `S`, once `0_S = 0`. -/
theorem execute_of_noLiteralOn {S : Set α} {σ : Series α} (hσ : NoLiteralOn σ S)
    (h0 : execute S (0 : Series α) = 0) : execute S σ = σ := by
  simpa [h0] using execute_add_of_noLiteralOn S 0 hσ

/-- An execution has no literal on the executed set. -/
theorem noLiteralOn_execute (R : Set α) (σ : Series α) : NoLiteralOn (execute R σ) R :=
  fun _ ha _ h => (hasLiteral_execute h).1 ha

/-- An execution has no literal where the series has none. -/
theorem NoLiteralOn.execute {σ : Series α} {S : Set α} (h : NoLiteralOn σ S) (R : Set α) :
    NoLiteralOn (ExecutionRules.execute R σ) S :=
  fun a ha s h' => h a ha s (hasLiteral_execute h').2

/-- **Independent parts (X3) without `R ∩ S = ∅`**: `(σ + τ)_{R ∪ S} = σ_R + τ_S` as soon as `σ`
has no literal on `S` and `τ` none on `R`. Paper III's (X3) (LOG-006) assumes `R ∩ S = ∅` too;
the proof uses staging (X2), support, and (X3) with `R = ∅` only. -/
theorem execute_add_execute_of_noLiteralOn (R S : Set α) (σ τ : Series α)
    (hσ : NoLiteralOn σ S) (hτ : NoLiteralOn τ R) :
    execute (R ∪ S) (σ + τ) = execute R σ + execute S τ := by
  rw [← execute_add_execute R S σ τ hτ]
  exact execute_add_of_noLiteralOn S τ (hσ.execute R)

/-! ### The identity law along any injections -/

/-- **The identity law along injections.** Let the literals of `σ` on the symbols `T` have the
signs `s`. Relabel `σ` into `Ω` along `k`, add the wires of the signs `s` from `k (inr t)` to
`k' t`, where `k'` avoids the range of `k`, and execute the symbols `k (inr t)`: the result is
`σ` relabelled along `k` on `X` and `k'` on `T`. This is `execute_add_wires` relabelled into
`Ω`. -/
theorem execute_relabel_add_wires {X T Ω : Type u} [Fintype T] (σ : Series (X ⊕ T))
    (s : T → Sign) (hs : ∀ t s', HasLiteral σ (Sum.inr t) s' → s' = s t) (k : X ⊕ T ↪ Ω)
    (k' : T ↪ Ω) (hk : ∀ x t, k x ≠ k' t) :
    execute (Set.range fun t => k (Sum.inr t))
        (relabel k σ + ∑ t, signedWire wire (s t) (k (Sum.inr t)) (k' t)) =
      relabel (sumElimEmbedding (Embedding.inl.trans k) k' fun x t => hk (.inl x) t) σ := by
  have h := congrArg (relabel (sumElimEmbedding k k' hk)) (execute_add_wires σ s hs)
  rw [relabel_execute, map_add, map_sum, relabel_relabel, relabel_relabel] at h
  simp only [relabel_signedWire, sumElimEmbedding_apply, Sum.elim_inl, Sum.elim_inr] at h
  rw [← Set.range_comp] at h
  have e₁ : Embedding.inl.trans (sumElimEmbedding k k' hk) = k := by
    ext x
    rfl
  have e₂ : (Embedding.inl.sumMap (Embedding.refl T)).trans (sumElimEmbedding k k' hk) =
      sumElimEmbedding (Embedding.inl.trans k) k' fun x t => hk (.inl x) t := by
    ext x
    rcases x with x | t <;> rfl
  rw [e₁, e₂] at h
  exact h

/-- **Wires compose to wires.** For three injections `a`, `b` and `c` of `T` with disjoint
ranges, executing the middle ends of the wires from `a` to `b` and from `b` to `c`, all of the
signs `s`, gives the wires from `a` to `c`. This is the step of the proof of Theorem 2.8
(LOG-008), *Duality*, that "composes a wire with a wire". -/
theorem execute_wires_add_wires {T Ω : Type u} [Fintype T] (s : T → Sign) (a b c : T ↪ Ω)
    (hab : ∀ t t', a t ≠ b t') (hac : ∀ t t', a t ≠ c t') (hbc : ∀ t t', b t ≠ c t') :
    execute (Set.range b)
        ((∑ t, signedWire wire (s t) (a t) (b t) : Series Ω) +
          ∑ t, signedWire wire (s t) (b t) (c t)) =
      ∑ t, signedWire wire (s t) (a t) (c t) := by
  set σ : Series (T ⊕ T) := ∑ t, signedWire wire (s t) (Sum.inl t) (Sum.inr t)
  have hs : ∀ t s', HasLiteral σ (Sum.inr t) s' → s' = s t := fun t s' h => by
    obtain ⟨t', -, h⟩ := hasLiteral_sum _ _ h
    rcases hasLiteral_signedWire h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd h1 Sum.inr_ne_inl
    · cases Sum.inr_injective h1
      exact h2
  have hk : ∀ x t, sumElimEmbedding a b hab x ≠ c t := by
    rintro (x | x) t
    · exact hac x t
    · exact hbc x t
  have h := execute_relabel_add_wires σ s hs (sumElimEmbedding a b hab) c hk
  simp only [σ, map_sum, relabel_signedWire, sumElimEmbedding_apply, Sum.elim_inl,
    Sum.elim_inr] at h
  exact h

/-! ### (X2) and (X3) from simpler rules -/

section Simpler

variable {M : Type v} [AddCommMonoid M] (exec : Set α → M → M) (lit : M → α → Sign → Prop)

/-- (X2) of Lemma 2.6 (LOG-006) follows from `(σ_R)_S = σ_{R ∪ S}` and the rule that a summand
without literals on `R` is left alone by executing `R`. -/
theorem staging_of_rules (stage : ∀ R S σ, exec S (exec R σ) = exec (R ∪ S) σ)
    (inert : ∀ R σ τ, (∀ a ∈ R, ∀ s, ¬lit σ a s) → exec R (σ + τ) = σ + exec R τ)
    (R S : Set α) (σ τ : M) (hτ : ∀ a ∈ R, ∀ s, ¬lit τ a s) :
    exec S (exec R σ + τ) = exec (R ∪ S) (σ + τ) := by
  rw [← stage, add_comm σ, inert R τ σ hτ, add_comm]

/-- (X3) of Lemma 2.6 (LOG-006), without `R ∩ S = ∅`, follows from (X2), support and the rule
that a summand without literals on `S` is left alone by executing `S`. -/
theorem independent_of_rules
    (staging : ∀ R S σ τ, (∀ a ∈ R, ∀ s, ¬lit τ a s) → exec S (exec R σ + τ) = exec (R ∪ S) (σ + τ))
    (support : ∀ R σ a s, lit (exec R σ) a s → lit σ a s)
    (inert : ∀ R σ τ, (∀ a ∈ R, ∀ s, ¬lit σ a s) → exec R (σ + τ) = σ + exec R τ)
    (R S : Set α) (σ τ : M) (hσ : ∀ a ∈ S, ∀ s, ¬lit σ a s) (hτ : ∀ a ∈ R, ∀ s, ¬lit τ a s) :
    exec (R ∪ S) (σ + τ) = exec R σ + exec S τ := by
  rw [← staging R S σ τ hτ]
  exact inert S (exec R σ) τ fun a ha s h => hσ a ha s (support R σ a s h)

end Simpler

end ExecutionRules

end Contraction.Logic
