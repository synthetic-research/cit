import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Examples.Tools.Classes
import TranscendentalSyntax.Examples.Staging.Consumption
import TranscendentalSyntax.Cycles.Cycle
import TranscendentalSyntax.Examples.Staging.DropOut
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Execution.Trees
import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Audit.Consumption
import TranscendentalSyntax.Audit.DropOut
import TranscendentalSyntax.Audit.Linking
import TranscendentalSyntax.Audit.Orthogonality
import TranscendentalSyntax.Audit.Sharing
import TranscendentalSyntax.Audit.Staging
import TranscendentalSyntax.Audit.Statements
import TranscendentalSyntax.Audit.Witnesses
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022
import TranscendentalSyntax.Sources.Tests.Covers
import TranscendentalSyntax.Sources.Tests.Orthogonality

/-!
# Drop-out with a cycle: failures of ES2022's Lemmas 5.2 and 5.12 and Theorem 5.21 for ⊥fin, and
of the thesis's §69.44

The witnesses are `G = [+b, +b′]`, the stuck star `K = [−c, +c, +c, +e]`, `H = [−b, −b′, −e]` and
`J = [+a, −a, −e]`, with nullary colours and every colour selected. `J` is the paper's
`[+f, −f, −e]` with its colour `f` renamed `a`, since the examples' symbols have no `f`. No other
module computes these witnesses, so this module does (`Union`, `Staged`, `KAlone`, `JAlone`,
`JK`).

* **`(G ⊎ K) ⊎ H`** has no class (`Union.not_accepted`): `K` is stuck, the `−e` of `H` can only be
  linked to the `+e` of `K`, and the `+b` of `G` only to the `−b` of `H`.
* **`Ex(G ⊎ K) ⊎ H`**: `Ex(G ⊎ K) = G` (EXM's `Examples.DropOut.First`), and `H` linked to `G` on
  `b` and on `b′` is an accepted interaction whose links are not bridges, with the ray `−e`
  unlinked. Its covers are pairwise different classes, and the cover with `n` copies has `n` rays
  `−e` in its entry, so there are infinitely many classes and entries (`Staged.not_finiteClasses`,
  `Staged.not_finiteResolvents`).
* **`J ⊎ Ex(K ⊎ ∅)`**: `K ⊎ ∅` has no class (`KAlone.listing`), so this is `J` alone, whose `+a`
  linked to its own `−a` is an accepted loop with the ray `−e` unlinked. Its covers, the cycles of
  copies of `J`, give infinitely many classes and entries (`JAlone.not_finiteClasses`,
  `JAlone.not_finiteResolvents`).
* **`Ex(J ⊎ K) ⊎ ∅`**: the `−e` of `J` can only be linked to the `+e` of `K`, so `J ⊎ K` has no
  class (`JK.listing`), and neither has this union (`not_accepted_none`).

So:

* **ES2022's Lemma 5.2** (p. 45) fails for ⊥fin, in both readings, with `G ⊎ K` against `H`
  (`not_lemma52_fin`, F19): `(G ⊎ K) ⊥fin H` holds and `Ex(G ⊎ K) ⊥fin H` fails. So does
  **Lemma 5.12** (p. 48), through the behaviour `{H}^⊥` (`not_lemma512_fin`, F20).
* **ES2022's Theorem 5.21** (p. 50) fails for ⊥fin, in both readings, with `(J, K, ∅)`
  (`not_theorem521_fin`, F23): `J ⊥fin Ex(K ⊎ ∅)` fails and `Ex(J ⊎ K) ⊥fin ∅` holds. So does
  **the thesis's §69.44** (p. 331), whose third party is empty (`not_theorem6944_fin`).

Lemmas 5.2 and 5.12 are stated with every colour selected (`Lemma52`, `Lemma512`). Theorem 5.21
and §69.44 are refuted for the selections closed under `op`, which their printed forms imply
(`Theorem521.opClosed`, `Theorem6944.opClosed`).

**Premises.** The witnesses have no variable, so they meet ES2022's premises on shared variables
(`noSharedVariables_of_ground`). For the thesis, the third party is empty, so the three share no
ray (`separated_empty`, `noSharedRays₃_of_separated`).

Sources. The paper's Table `tab:audit`, rows of Lemma 5.2 ("`G ⊎ K` against `[−b, −b′, −e]`:
drop-out, for ⊥fin in both counts"), Lemma 5.12 ("the same, through behaviours"), Theorem 5.21 and
§69.44 ("`([+f, −f, −e], K, ∅)` for ⊥fin: drop-out, in both counts, with an inert third party"),
and its paragraph "Two witnesses in words", which computes the classes of `J`. The old library
proves the failures of Lemmas 5.2 and 5.12 in `Calibration/StuckStarCounterexample.lean`
(`lemma5_2_fails`, `lemma5_2_fails_classes`, `lemma5_12_fails`, `lemma5_12_fails_classes`), and
that of Theorem 5.21 in `Calibration/TrefoilCounterexample.lean` (`trefoil_fin_fails_holds`), with
`W = [+b, −b, −e]`, the same star up to a renaming of colours.
-/

namespace TranscendentalSyntax

namespace ES2022

namespace DropOutCycles

open Examples
open TranscendentalSyntax.Execution (Correspondence rep)

/-! ## The programmes -/

/-- `H = [−b, −b′, −e]`. -/
def H : Clause Sym :=
  [neg .b, neg .b', neg .e]

/-- `J = [+a, −a, −e]`, the paper's `[+f, −f, −e]` with its colour `f` renamed `a`. -/
def J : Clause Sym :=
  [pos .a, neg .a, neg .e]

namespace Union

/-- The clauses of `(G ⊎ K) ⊎ H`. -/
inductive Idx where
  | g
  | k
  | h
  deriving DecidableEq, Repr

/-- `G + K + H`. -/
def P : Idx → Clause Sym
  | .g => TripleA.G
  | .k => DropOut.K
  | .h => H

theorem hK (i : Idx) :
    P i = DropOut.K ∨ ∀ b ∈ (P i).filterMap Item.literal?, b.symbol ≠ .c := by
  cases i
  · exact Or.inr (by decide)
  · exact Or.inl rfl
  · exact Or.inr (by decide)

theorem not_mem_k {δ : Interaction Idx} (h : δ.Accepted P all .maximal) : Idx.k ∉ δ.instances :=
  DropOut.not_mem_of_eq_K hK h rfl

/-- `H` is in no accepted interaction: its `−e` can only be linked to the `+e` of `K`. -/
theorem not_mem_h {δ : Interaction Idx} (h : δ.Accepted P all .maximal) :
    Idx.h ∉ δ.instances := by
  intro hm
  obtain ⟨j, hj, b, hb, hs, he⟩ := h.exists_opposite hm (a := lit .neg .e) (by decide) trivial
    (requires_lit (P := P) (σ := .neg) (s := .e) (by decide) (j := Idx.k) (k := 3) rfl).2
  cases j
  · exact (by decide : ∀ b ∈ (P .g).filterMap Item.literal?,
      ¬ (b.sign ≠ Sign.neg ∧ b.symbol = .e)) b hb ⟨hs, he⟩
  · exact not_mem_k h hj
  · exact (by decide : ∀ b ∈ (P .h).filterMap Item.literal?,
      ¬ (b.sign ≠ Sign.neg ∧ b.symbol = .e)) b hb ⟨hs, he⟩

/-- `G` is in no accepted interaction: its `+b` can only be linked to the `−b` of `H`. -/
theorem not_mem_g {δ : Interaction Idx} (h : δ.Accepted P all .maximal) :
    Idx.g ∉ δ.instances := by
  intro hm
  obtain ⟨j, hj, b, hb, hs, he⟩ := h.exists_opposite hm (a := lit .pos .b) (by decide) trivial
    (requires_lit (P := P) (σ := .pos) (s := .b) (by decide) (j := Idx.h) (k := 0) rfl).2
  cases j
  · exact (by decide : ∀ b ∈ (P .g).filterMap Item.literal?,
      ¬ (b.sign ≠ Sign.pos ∧ b.symbol = .b)) b hb ⟨hs, he⟩
  · exact not_mem_k h hj
  · exact not_mem_h h hj

/-- **No class.** -/
theorem not_accepted (δ : Interaction Idx) : ¬ δ.Accepted P all .maximal :=
  Interaction.not_accepted_of_forall_not_mem fun h i => by
    cases i
    · exact not_mem_g h
    · exact not_mem_k h
    · exact not_mem_h h

end Union

namespace Staged

/-- The explicit staged programme `[−b, −b′, −e] + [+b, +b′]`: `H`, then one clause for the class
of `K + G`. -/
def Q : Unit ⊕ Unit → Clause Sym :=
  Sum.elim (fun _ => H) (fun _ => TripleA.G)

/-- The staged programme, `H` next to the execution of `K + G`, corresponds to `Q`. -/
noncomputable def staged :
    Correspondence
      (Staging.staged (fun _ : Unit => H) DropOut.First.P (rep DropOut.First.P all .maximal))
      Q all .maximal :=
  DropOut.First.listing.stagedCorrespondence (fun _ => H) (fun _ => TripleA.G)
    (fun _ => by
      show Clause.Variant
        ((Interaction.single DropOut.First.Idx.g).resolvent DropOut.First.P) TripleA.G
      rw [DropOut.First.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

theorem args (i : Unit ⊕ Unit) : ∀ x ∈ (Q i).filterMap Item.literal?, x.arg = .symbol .nil := by
  rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> decide

/-- `H` and `G`, linked on `b` and on `b′`. -/
def twoCycle : Interaction (Unit ⊕ Unit) :=
  ⟨[.inl (), .inr ()], [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]⟩

theorem twoCycle_connected : ∀ n < twoCycle.instances.length, twoCycle.Reaches 0 n := by
  intro n hn
  have hn : n < 2 := hn
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · exact .refl 0
  · exact .single ⟨(⟨0, 0⟩, ⟨1, 0⟩), by simp [twoCycle], Or.inl ⟨rfl, rfl⟩⟩

theorem twoCycle_admissible : twoCycle.Admissible Q all where
  nonempty := List.cons_ne_nil _ _
  complementary := by
    intro l hl
    simp only [twoCycle, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨lit .neg .b, lit .pos .b, rfl, rfl, trivial,
        lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
    · exact ⟨lit .neg .b', lit .pos .b', rfl, rfl, trivial,
        lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
  disjoint := by decide
  connected := twoCycle_connected

theorem twoCycle_unlinked : twoCycle.unlinked Q = [⟨0, 2⟩] := by
  decide

/-- The `−e` of `H` has no partner in `Q`. -/
theorem noPartner_e : ¬ HasPartner Q (lit .neg .e) :=
  not_hasPartner [lit .neg .b, lit .neg .b', lit .neg .e, lit .pos .b, lit .pos .b']
    (fun | .inl () => by decide | .inr () => by decide) (by decide)

/-- The 2-cycle is accepted: its one unlinked ray, `−e`, has no partner. -/
theorem twoCycle_accepted : twoCycle.Accepted Q all .maximal :=
  ⟨twoCycle_admissible, twoCycle_admissible.solvable_of_ground (arg_subst_of_nil args),
    Interaction.complete_maximal_of_unlinked fun o ho a ha => by
      rw [twoCycle_unlinked, List.mem_singleton] at ho
      subst ho
      have he : twoCycle.literal Q ⟨0, 2⟩ = some (lit .neg .e) := rfl
      rw [he, Option.some.injEq] at ha
      subst ha
      exact noPartner_e⟩

/-- Its link on `b` is not a bridge: the link on `b′` joins the same instances. -/
theorem twoCycle_not_isBridge : ¬ twoCycle.IsBridge (⟨0, 0⟩, ⟨1, 0⟩) :=
  Interaction.not_isBridge_of_parallel twoCycle_connected (l' := (⟨0, 1⟩, ⟨1, 1⟩))
    (by simp [twoCycle]) (by decide) (Or.inl ⟨rfl, rfl⟩)

/-- **Infinitely many classes**: the covers of the 2-cycle. -/
theorem not_finiteClasses : ¬ Execution.FiniteClasses Q all .maximal :=
  Execution.not_finiteClasses_of_not_isBridge twoCycle_accepted (by simp [twoCycle])
    twoCycle_not_isBridge

/-- **Infinitely many entries**: the cover with `n` copies leaves `n` rays `−e` unlinked. -/
theorem not_finiteResolvents : ¬ Execution.FiniteResolvents Q all .maximal :=
  Execution.not_finiteResolvents_of_not_isBridge twoCycle_accepted (by simp [twoCycle])
    twoCycle_not_isBridge (by rw [twoCycle_unlinked]; exact List.cons_ne_nil _ _)

end Staged

namespace KAlone

/-- The programme `K`. -/
def P : Unit → Clause Sym :=
  fun _ => DropOut.K

/-- **No class**: `K` is stuck. -/
theorem not_accepted (δ : Interaction Unit) : ¬ δ.Accepted P all .maximal :=
  Interaction.not_accepted_of_forall_not_mem fun h _ =>
    DropOut.not_mem_of_eq_K (fun _ => Or.inl rfl) h rfl

/-- The execution of `K` has no class. -/
def listing : Execution.Listing P all .maximal Empty where
  classes e := e.elim
  accepted e := e.elim
  distinct e := e.elim
  exhaustive δ h := absurd h (not_accepted δ)

end KAlone

namespace JAlone

/-- The explicit staged programme of `J ⊎ Ex(K ⊎ ∅)`: `J`, and no clause for the execution of
`K`. -/
def Q : Unit ⊕ Empty → Clause Sym :=
  Sum.elim (fun _ => J) Empty.elim

theorem args (i : Unit ⊕ Empty) : ∀ x ∈ (Q i).filterMap Item.literal?, x.arg = .symbol .nil := by
  rcases i with ⟨⟨⟩⟩ | e
  · decide
  · exact e.elim

/-- `J`, its `+a` linked to its own `−a`. -/
def loop : Interaction (Unit ⊕ Empty) :=
  Cycles.loopAt (.inl ())

theorem loop_admissible : loop.Admissible Q all where
  nonempty := List.cons_ne_nil _ _
  complementary := by
    intro l hl
    simp only [loop, Cycles.loopAt, List.mem_singleton] at hl
    subst hl
    exact ⟨lit .pos .a, lit .neg .a, rfl, rfl, trivial, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
  disjoint := by decide
  connected := Cycles.loopAt_connected _

theorem loop_unlinked : loop.unlinked Q = [⟨0, 2⟩] := by
  decide

/-- The `−e` of `J` has no partner in `Q`. -/
theorem noPartner_e : ¬ HasPartner Q (lit .neg .e) :=
  not_hasPartner [lit .pos .a, lit .neg .a, lit .neg .e]
    (fun | .inl () => by decide | .inr e => e.elim) (by decide)

/-- The loop is accepted: its one unlinked ray, `−e`, has no partner. -/
theorem loop_accepted : loop.Accepted Q all .maximal :=
  ⟨loop_admissible, loop_admissible.solvable_of_ground (arg_subst_of_nil args),
    Interaction.complete_maximal_of_unlinked fun o ho a ha => by
      rw [loop_unlinked, List.mem_singleton] at ho
      subst ho
      have he : loop.literal Q ⟨0, 2⟩ = some (lit .neg .e) := rfl
      rw [he, Option.some.injEq] at ha
      subst ha
      exact noPartner_e⟩

theorem loop_not_isBridge : ¬ loop.IsBridge (⟨0, 0⟩, ⟨0, 1⟩) :=
  Interaction.not_isBridge_of_loop (Cycles.loopAt_connected _) rfl

/-- **Infinitely many classes**: the cycles of copies of `J`. -/
theorem not_finiteClasses : ¬ Execution.FiniteClasses Q all .maximal :=
  Execution.not_finiteClasses_of_not_isBridge loop_accepted (List.mem_singleton_self _)
    loop_not_isBridge

/-- **Infinitely many entries**: the cycle of `n` copies of `J` leaves `n` rays `−e` unlinked. -/
theorem not_finiteResolvents : ¬ Execution.FiniteResolvents Q all .maximal :=
  Execution.not_finiteResolvents_of_not_isBridge loop_accepted (List.mem_singleton_self _)
    loop_not_isBridge (by rw [loop_unlinked]; exact List.cons_ne_nil _ _)

end JAlone

namespace JK

/-- The clauses of `J ⊎ K`. -/
inductive Idx where
  | j
  | k
  deriving DecidableEq, Repr

/-- `J + K`. -/
def P : Idx → Clause Sym
  | .j => J
  | .k => DropOut.K

theorem hK (i : Idx) :
    P i = DropOut.K ∨ ∀ b ∈ (P i).filterMap Item.literal?, b.symbol ≠ .c := by
  cases i
  · exact Or.inr (by decide)
  · exact Or.inl rfl

theorem not_mem_k {δ : Interaction Idx} (h : δ.Accepted P all .maximal) : Idx.k ∉ δ.instances :=
  DropOut.not_mem_of_eq_K hK h rfl

/-- `J` is in no accepted interaction: its `−e` can only be linked to the `+e` of `K`. -/
theorem not_mem_j {δ : Interaction Idx} (h : δ.Accepted P all .maximal) :
    Idx.j ∉ δ.instances := by
  intro hm
  obtain ⟨i', hi', b, hb, hs, he⟩ := h.exists_opposite hm (a := lit .neg .e) (by decide) trivial
    (requires_lit (P := P) (σ := .neg) (s := .e) (by decide) (j := Idx.k) (k := 3) rfl).2
  cases i'
  · exact (by decide : ∀ b ∈ (P .j).filterMap Item.literal?,
      ¬ (b.sign ≠ Sign.neg ∧ b.symbol = .e)) b hb ⟨hs, he⟩
  · exact not_mem_k h hi'

/-- **No class.** -/
theorem not_accepted (δ : Interaction Idx) : ¬ δ.Accepted P all .maximal :=
  Interaction.not_accepted_of_forall_not_mem fun h i => by
    cases i
    · exact not_mem_j h
    · exact not_mem_k h

/-- The execution of `J + K` has no class. -/
def listing : Execution.Listing P all .maximal Empty where
  classes e := e.elim
  accepted e := e.elim
  distinct e := e.elim
  exhaustive δ h := absurd h (not_accepted δ)

end JK

/-- The programme with no clause has no class. -/
theorem not_accepted_none (δ : Interaction (Empty ⊕ Empty)) :
    ¬ δ.Accepted (Sum.elim (Empty.elim : Empty → Clause Sym) Empty.elim) all .maximal :=
  Interaction.not_accepted_of_empty fun i => by
    rcases i with e | e <;> exact e.elim

/-! ## The constellations -/

/-- `H = [−b, −b′, −e]`. -/
def ΦH : Unit → Star Sym :=
  constellation fun _ => H

/-- `J = [+a, −a, −e]`. -/
def ΦJ : Unit → Star Sym :=
  constellation fun _ => J

theorem programme_ΦH : programme ΦH = fun _ => H :=
  programme_constellation _

theorem programme_ΦJ : programme ΦJ = fun _ => J :=
  programme_constellation _

theorem ground_ΦH : Ground ΦH := ground_constellation .nil fun _ _ => rfl

theorem ground_ΦJ : Ground ΦJ := ground_constellation .nil fun _ _ => rfl

/-- `(G ⊎ K) ⊎ H` is the programme `Union.P`. -/
def gkh :
    Correspondence (programme (union (union Consumption.ΦG DropOut.ΦK) ΦH)) Union.P all
      .maximal :=
  Correspondence.reindex
    (fun | .inl (.inl ()) => .g | .inl (.inr ()) => .k | .inr () => .h)
    (fun | .g => .inl (.inl ()) | .k => .inl (.inr ()) | .h => .inr ())
    (fun | .inl (.inl ()) => rfl | .inl (.inr ()) => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl (.inl ()) => rfl | .inl (.inr ()) => rfl | .inr () => rfl)
    all .maximal

/-- `G ⊎ K` is the programme `K + G` of `Examples/Staging/DropOut`. -/
def gk :
    Correspondence (programme (union Consumption.ΦG DropOut.ΦK)) DropOut.First.P all .maximal :=
  Correspondence.reindex (Sum.elim (fun _ => .g) (fun _ => .k))
    (fun | .k => .inr () | .g => .inl ())
    (fun | .inl () => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl () => rfl | .inr () => rfl)
    all .maximal

/-- `Ex(G ⊎ K) ⊎ H` is the programme `Staged.Q`. -/
noncomputable def stagedGK :
    Correspondence (programme (union (ex (union Consumption.ΦG DropOut.ΦK) allColours) ΦH))
      Staged.Q all .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl programme_ΦH Consumption.hS all .maximal).trans
    ((stagedCorrespondence gk (fun _ : Unit => H) all .maximal).trans Staged.staged)

/-- `K ⊎ ∅` is the programme `K`. -/
def kEmpty : Correspondence (programme (union DropOut.ΦK empty)) KAlone.P all .maximal :=
  Correspondence.reindex (Sum.elim id Empty.elim) Sum.inl
    (fun | .inl () => rfl | .inr e => e.elim)
    (fun _ => rfl)
    (fun | .inl () => rfl | .inr e => e.elim)
    all .maximal

/-- `J ⊎ Ex(K ⊎ ∅)` is the programme `JAlone.Q`. -/
noncomputable def left :
    Correspondence (programme (union ΦJ (ex (union DropOut.ΦK empty) allColours))) JAlone.Q all
      .maximal :=
  (unionExCorrespondence allColours_opClosed rfl programme_ΦJ Consumption.hS all .maximal).trans
    ((stagedCorrespondence kEmpty (fun _ : Unit => J) all .maximal).trans
      (KAlone.listing.stagedCorrespondence (fun _ => J) Empty.elim (fun e => e.elim) all .maximal))

/-- `J ⊎ K` is the programme `JK.P`. -/
def jk : Correspondence (programme (union ΦJ DropOut.ΦK)) JK.P all .maximal :=
  Correspondence.reindex (Sum.elim (fun _ => .j) (fun _ => .k))
    (fun | .j => .inl () | .k => .inr ())
    (fun | .inl () => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl () => rfl | .inr () => rfl)
    all .maximal

/-- `Ex(J ⊎ K) ⊎ ∅` is the programme with no clause. -/
noncomputable def right :
    Correspondence (programme (union (ex (union ΦJ DropOut.ΦK) allColours) empty))
      (Sum.elim (Empty.elim : Empty → Clause Sym) Empty.elim) all .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl programme_empty Consumption.hS all
      .maximal).trans
    ((stagedCorrespondence jk Empty.elim all .maximal).trans
      (JK.listing.stagedCorrespondence Empty.elim Empty.elim (fun e => e.elim) all .maximal))

/-! ## The tests -/

/-- `(G ⊎ K) ⊥fin H` holds in both readings: no class. -/
theorem orthogonal_fin_union (r : Reading) :
    Orthogonal r .fin allColours (union Consumption.ΦG DropOut.ΦK) ΦH := by
  cases r with
  | entries =>
    exact (orthogonal_fin_entries_iff_of allColours_opClosed Consumption.hS gkh).mpr
      ⟨[], fun δ h => absurd h (Union.not_accepted δ)⟩
  | counts =>
    exact (orthogonal_fin_counts_iff_of allColours_opClosed Consumption.hS gkh).mpr
      ⟨[], fun δ h => absurd h (Union.not_accepted δ)⟩

/-- `Ex(G ⊎ K) ⊥fin H` fails in both readings. -/
theorem not_orthogonal_fin_staged (r : Reading) :
    ¬ Orthogonal r .fin allColours (ex (union Consumption.ΦG DropOut.ΦK) allColours) ΦH := by
  cases r with
  | entries =>
    rw [orthogonal_fin_entries_iff_of allColours_opClosed Consumption.hS stagedGK]
    exact Staged.not_finiteResolvents
  | counts =>
    rw [orthogonal_fin_counts_iff_of allColours_opClosed Consumption.hS stagedGK]
    exact Staged.not_finiteClasses

/-- `J ⊥fin Ex(K ⊎ ∅)` fails in both readings. -/
theorem not_orthogonal_fin_left (r : Reading) :
    ¬ Orthogonal r .fin allColours ΦJ (ex (union DropOut.ΦK empty) allColours) := by
  cases r with
  | entries =>
    rw [orthogonal_fin_entries_iff_of allColours_opClosed Consumption.hS left]
    exact JAlone.not_finiteResolvents
  | counts =>
    rw [orthogonal_fin_counts_iff_of allColours_opClosed Consumption.hS left]
    exact JAlone.not_finiteClasses

/-- `Ex(J ⊎ K) ⊥fin ∅` holds in both readings: no class. -/
theorem orthogonal_fin_right (r : Reading) :
    Orthogonal r .fin allColours (ex (union ΦJ DropOut.ΦK) allColours) empty := by
  cases r with
  | entries =>
    exact (orthogonal_fin_entries_iff_of allColours_opClosed Consumption.hS right).mpr
      ⟨[], fun δ h => absurd h (not_accepted_none δ)⟩
  | counts =>
    exact (orthogonal_fin_counts_iff_of allColours_opClosed Consumption.hS right).mpr
      ⟨[], fun δ h => absurd h (not_accepted_none δ)⟩

/-! ## Premises -/

theorem noSharedVariables_union :
    NoSharedVariables (union Consumption.ΦG DropOut.ΦK) ΦH allColours :=
  noSharedVariables_of_ground
    ((Consumption.ground_ΦG.union DropOut.ground_ΦK).union ground_ΦH) _

theorem ground_triple (C : Colour Sym → Prop) : NoSharedVariables₃ ΦJ DropOut.ΦK empty C :=
  noSharedVariables₃_of_ground (ground_ΦJ.union (DropOut.ground_ΦK.union fun e => e.elim)) C

/-- In `(J, K, ∅)`, the third party is empty: it links nothing. -/
theorem separated_empty (C : Colour Sym → Prop) :
    Separated (union ΦJ (union DropOut.ΦK empty)) C (Third 2) :=
  fun _ _ _ _ _ => ⟨fun ⟨e, _⟩ => e.elim, fun ⟨e, _⟩ => e.elim⟩

/-! ## Lemmas 5.2 and 5.12 -/

/-- **ES2022's Lemma 5.2 fails for ⊥fin** (F19), in both readings: `G ⊎ K` against
`[−b, −b′, −e]`. -/
theorem not_lemma52_fin (r : Reading) : ¬ Lemma52.{0, 0} Sym r .fin := fun h =>
  not_orthogonal_fin_staged r
    ((h (Unit ⊕ Unit) Unit (union Consumption.ΦG DropOut.ΦK) ΦH noSharedVariables_union).mp
      (orthogonal_fin_union r))

/-- **ES2022's Lemma 5.12 fails for ⊥fin** (F20), in both readings, through
`{[−b, −b′, −e]}^⊥`. -/
theorem not_lemma512_fin (r : Reading) : ¬ Lemma512.{0, 0} Sym r .fin :=
  not_lemma512 (Φ := union Consumption.ΦG DropOut.ΦK) (Φ' := ΦH) fun h =>
    not_orthogonal_fin_staged r (h.mp (orthogonal_fin_union r))

/-! ## Theorem 5.21 and §69.44 -/

/-- **ES2022's Theorem 5.21 fails for ⊥fin** (F23), in both readings, with `(J, K, ∅)`, for
selections closed under `op`. -/
theorem not_theorem521_fin (r : Reading) : ¬ Theorem521.{0, 0} Sym .opClosed r .fin :=
  fun h => not_orthogonal_fin_left r
    ((h Unit Unit Empty ΦJ DropOut.ΦK empty allColours allColours_opClosed
      (ground_triple _)).mpr (orthogonal_fin_right r))

/-- **The thesis's §69.44 fails for ⊥fin** (F23), in both readings, with `(J, K, ∅)`, whose
third party is empty. -/
theorem not_theorem6944_fin (r : Reading) : ¬ Theorem6944.{0, 0} Sym .opClosed r .fin :=
  fun h => not_orthogonal_fin_left r
    ((h Unit Unit Empty ΦJ DropOut.ΦK empty allColours allColours_opClosed
      (noSharedRays₃_of_separated 2 (separated_empty _))).mpr (orthogonal_fin_right r))

end DropOutCycles

end ES2022

end TranscendentalSyntax
