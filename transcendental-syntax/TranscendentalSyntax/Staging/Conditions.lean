import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Interactions.Isomorphism
import TranscendentalSyntax.Interactions.Occurrences

/-!
# Conditions on a staging

This module states the paper's conditions on a bracketing (Definition 4.3,
`def:conditions`) and the exact rigidity condition from the paragraph before
Proposition 4.10 (`prop:split`). They are stated for a staging with arbitrary pieces, as in
`Staging/Staging.lean`:

* `Ψ : ι → Clause Symbol` is the first part and `Ψ' : ι' → Clause Symbol` the rest;
* pieces `k : K` stand for interactions `rep k` over `Ψ`;
* `A` are the first-stage symbols and `C` the second-stage symbols.

The conditions:

* `Separated Ψ' Ψ A`, the paper's (Sep): no literal of `Ψ` with a symbol of `A` is
  complementary both to a literal of `Ψ` and to a literal of `Ψ'`.
* `Private Ψ' A`: no literal of `Ψ'` has a symbol of `A`. Closure needs this in place of
  (Sep).
* `KeepsPartners Ψ' Ψ rep C`, the paper's (L1). Suppose the literal at an unlinked
  occurrence of a piece has a symbol of `C` and is complementary to a literal of `Ψ'`.
  Then so is the item at the same position of the piece's resolvent.
* `FindsPartners Ψ' Ψ rep C`, the paper's (L2). Take a literal of `Ψ'` with a symbol of
  `C`, complementary to no literal of `Ψ'` but to one of `Ψ`. Then it is complementary to
  a literal of the resolvent of some piece.
* `Rigid Ψ' Ψ rep C c`, the paper's (Rig). Take a piece that is the clause of an instance
  of some accepted interaction over the staged programme. Every self-isomorphism of the
  piece fixes the instance of each of its unlinked occurrences.
* `RigidAt Ψ rep ε`, the paper's (Rig^exact) at `ε`: every reattachment `reattach Ψ rep ε α`
  of `ε` is isomorphic to `ε`. A reattachment moves the link ends at each instance of a
  piece by a self-isomorphism of that piece.

`RigidAt.of_rigid` proves what the paper notes before Proposition 4.10: (Rig) implies
(Rig^exact) at every accepted interaction over the staged programme. Nothing else is proved
here. The lemmas that use the conditions are in `Staging/Blocks.lean` and the modules
after it.

**The paper's star bracketing** is the case where:

* `K := Execution Ψ A c` and `rep := Execution.rep Ψ A c`;
* `A = C` contains every symbol;
* `c = .maximal`.

The paper's terms translate as follows:

* a ray is a literal, and a dual pair is a complementary pair;
* a free port of `δ_κ` is an unlinked occurrence of `rep κ`, and its template is the literal
  there;
* `u_κ` of the template is the item at the same position of the resolvent of `rep κ`;
* a correct saturated diagram over `Ψ' ⊎ Ex(Ψ)` is an accepted interaction over the staged
  programme.

With every symbol selected, the conditions on symbols are vacuous. Each definition is then
the paper's condition.

**Staging by symbols** has `ι'` empty. Then `Separated`, `Private`, `KeepsPartners` and
`FindsPartners` hold vacuously. The paper's condition (Lc) for it (`prop:colour`) is not
stated here.
-/

namespace TranscendentalSyntax

universe u u' w v

namespace Staging

open Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

section Conditions

variable (Ψ' : ι' → Clause Symbol) (Ψ : ι → Clause Symbol)

/-- **(Sep)** on the first-stage symbols `A` (Definition 4.3): no literal of `Ψ` with a
symbol of `A` is complementary both to a literal of `Ψ` and to a literal of `Ψ'`. -/
def Separated (A : Symbol → Prop) : Prop :=
  ∀ i (p : Nat) a, (Ψ i)[p]? = some (.literal a) → A a.symbol → HasPartner Ψ a →
    ¬ HasPartner Ψ' a

/-- **Privacy** of the first-stage symbols `A`: no literal of `Ψ'` has a symbol of `A`. -/
def Private (A : Symbol → Prop) : Prop :=
  ∀ j (p : Nat) b, (Ψ' j)[p]? = some (.literal b) → ¬ A b.symbol

variable [DecidableEq Symbol]

/-- **(L1)** (Definition 4.3). Let `u` be the `p`-th unlinked occurrence of a piece, holding a
literal `r` with a symbol of `C` that is complementary to a literal of `Ψ'`. Then the `p`-th
item of the piece's resolvent is a literal complementary to a literal of `Ψ'`. In the
paper, `r` is the template of a free port of `δ_κ`, and the item is `u_κ(r)`. -/
def KeepsPartners (rep : K → Interaction ι) (C : Symbol → Prop) : Prop :=
  ∀ k (p : Nat) u r a, ((rep k).unlinked Ψ)[p]? = some u → (rep k).literal Ψ u = some r →
    ((rep k).resolvent Ψ)[p]? = some (.literal a) → C r.symbol → HasPartner Ψ' r →
      HasPartner Ψ' a

/-- **(L2)** (Definition 4.3). A literal of `Ψ'` with a symbol of `C` may be complementary to
no literal of `Ψ'` but to one of `Ψ`. Then it is complementary to a literal of the
resolvent of some piece. -/
def FindsPartners (rep : K → Interaction ι) (C : Symbol → Prop) : Prop :=
  ∀ j (p : Nat) s, (Ψ' j)[p]? = some (.literal s) → C s.symbol → ¬ HasPartner Ψ' s →
    HasPartner Ψ s → HasPartner (fun k => (rep k).resolvent Ψ) s

/-- **(Rig)** (Definition 4.3). Let `k` be a piece that is the clause of an instance of an
interaction accepted over the staged programme. Then every self-isomorphism of `rep k` fixes
the instance of each unlinked occurrence of `rep k`. -/
def Rigid (rep : K → Interaction ι) (C : Symbol → Prop) (c : Completion) : Prop :=
  ∀ k, (∃ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c ∧
      Sum.inr k ∈ ε.instances) →
    ∀ (e : Iso (rep k) (rep k)) u, u ∈ (rep k).unlinked Ψ → e.toFun u.inst = u.inst

end Conditions

section Reattachment

variable (Ψ : ι → Clause Symbol) (rep : K → Interaction ι)

/-- The position that a self-isomorphism `e` of `δ` gives to position `p`. If `p` is the
place of an unlinked occurrence of `δ`, it is the place of that occurrence's image among the
unlinked occurrences of `δ`; any other position stays. -/
def movePosition {δ : Interaction ι} (e : Iso δ δ) (p : Nat) : Nat :=
  match (δ.unlinked Ψ)[p]? with
  | some u => (δ.unlinked Ψ).idxOf (u.relabel e.toFun)
  | none => p

/-- Where a reattachment moves an occurrence of `ε`. At an instance `n` of a piece `k`,
position `p` moves to `movePosition Ψ (α n k) p`. Occurrences elsewhere stay. -/
def reattachOccurrence (ε : Interaction (ι' ⊕ K)) (α : Nat → ∀ k, Iso (rep k) (rep k))
    (o : Occurrence) : Occurrence :=
  match ε.instances[o.inst]? with
  | some (.inr k) => ⟨o.inst, movePosition Ψ (α o.inst k) o.pos⟩
  | _ => o

/-- The **reattachment** of `ε` by self-isomorphisms `α n k` of the pieces (the paragraph
before Proposition 4.10). It has the same instances. Each link end at position `p` of an
instance `n` of a piece `k` moves to the position that `α n k` gives `p`. The paper
chooses one self-isomorphism per instance; only `α n k` for the piece `k` of instance `n`
matters here. -/
def reattach (ε : Interaction (ι' ⊕ K)) (α : Nat → ∀ k, Iso (rep k) (rep k)) :
    Interaction (ι' ⊕ K) where
  instances := ε.instances
  links := ε.links.map fun l =>
    (reattachOccurrence Ψ rep ε α l.1, reattachOccurrence Ψ rep ε α l.2)

/-- **(Rig^exact) at `ε`** (the paragraph before Proposition 4.10): every reattachment of `ε`
is isomorphic to `ε`. -/
def RigidAt (ε : Interaction (ι' ⊕ K)) : Prop :=
  ∀ α : Nat → ∀ k, Iso (rep k) (rep k), Isomorphic (reattach Ψ rep ε α) ε

variable {Ψ rep}

/-- A self-isomorphism that fixes the instance of every unlinked occurrence moves no
position. -/
theorem movePosition_eq_self {δ : Interaction ι} {e : Iso δ δ}
    (h : ∀ u ∈ δ.unlinked Ψ, e.toFun u.inst = u.inst) (p : Nat) :
    movePosition Ψ e p = p := by
  unfold movePosition
  split
  · rename_i u hu
    obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 hu
    have hfix : ((δ.unlinked Ψ)[p]).relabel e.toFun = (δ.unlinked Ψ)[p] := by
      have := h _ (List.getElem_mem hp)
      simp only [Occurrence.relabel, this]
    rw [hfix]
    exact unlinked_nodup.idxOf_getElem p hp
  · rfl

/-- (Rig) implies (Rig^exact) at every interaction accepted over the staged programme, as
the paper notes before Proposition 4.10: (Rig) makes every self-isomorphism fix the
positions, so every reattachment is the interaction itself. -/
theorem RigidAt.of_rigid [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol}
    {C : Symbol → Prop} {c : Completion} (hrig : Rigid Ψ' Ψ rep C c)
    {ε : Interaction (ι' ⊕ K)} (hε : ε.Accepted (staged Ψ' Ψ rep) C c) :
    RigidAt Ψ rep ε := by
  intro α
  have hocc : ∀ o, reattachOccurrence Ψ rep ε α o = o := by
    intro o
    unfold reattachOccurrence
    split
    · rename_i k hk
      rw [movePosition_eq_self (hrig k ⟨ε, hε, List.mem_of_getElem? hk⟩ (α o.inst k))]
    · rfl
  have : reattach Ψ rep ε α = ε := by
    obtain ⟨instances, links⟩ := ε
    simp [reattach, hocc]
  rw [this]
  exact Isomorphic.refl ε

end Reattachment

end Staging

end TranscendentalSyntax
