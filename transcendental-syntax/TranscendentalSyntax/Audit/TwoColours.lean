import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Examples.Tools.Classes
import TranscendentalSyntax.Examples.Staging.Consumption
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Execution.Trees
import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Audit.Linking
import TranscendentalSyntax.Audit.Orthogonality
import TranscendentalSyntax.Audit.Sharing
import TranscendentalSyntax.Audit.Staging
import TranscendentalSyntax.Audit.Statements
import TranscendentalSyntax.Audit.Witnesses
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022
import TranscendentalSyntax.Sources.Tests.Roots
import TranscendentalSyntax.Sources.Tests.Orthogonality

/-!
# Two-colour consumption: failures of ES2022's Lemmas 5.2 and 5.12 and Corollary 5.22, and of the
thesis's §69.46

The witness is `[+c, +d] ⊎ [−c]` against `[−c, −d]`, and the triple
`(Φf, Φa, Φb) = ([+c, +d], [−c], [−c, −d])`, with nullary colours (`d` is a colour here) and every
colour selected. No other module computes it, so this module does (`Union`, `First`, `Staged`).

* **The union** `[+c, +d] ⊎ [−c] ⊎ [−c, −d]`, in either bracketing, has infinitely many classes:
  `[+c, +d]` and `[−c, −d]` linked on `c` and on `d` form an accepted interaction whose links are
  not bridges, so its covers are pairwise different classes (`Union.not_finiteClasses`). Each of
  its literals has a partner, so every class links every ray, and every entry is `[]`
  (`Union.resolventsAre`). That is the roots, the star of the uncoloured rays, of which the union
  has none.
* **`Ex([+c, +d] ⊎ [−c])`** has one class, `[+c, +d]` linked to `[−c]` on `c`, with the entry
  `[+d]` (`First.listing`, `First.resolvent`).
* **`Ex([+c, +d] ⊎ [−c]) ⊎ [−c, −d]`** has one class, `[+d]` linked to `[−c, −d]` on `d`, with the
  entry `[−c]` (`Staged.listing`, `Staged.resolvent`).

So, with `Φ = [+c, +d] ⊎ [−c]` and `Φ′ = [−c, −d]`, or `Φ = Φf ⊎ Φa` and `Φ′ = Φb`:

* **ES2022's Lemma 5.2** (p. 45) fails for ⊥R on sets (`not_lemma52_roots_entries`, F19): `Φ ⊥R Φ′`
  holds, with the one entry `[]`, the roots, and `Ex(Φ) ⊥R Φ′` fails, its one entry `[−c]` having a
  colour. On counts it fails for ⊥1 and ⊥fin (`not_lemma52_one_counts`, `not_lemma52_fin_counts`):
  the union has infinitely many classes, and `Ex(Φ) ⊎ Φ′` one.
* **ES2022's Lemma 5.12** (p. 48) fails in the same three cases, through the behaviour
  `{[−c, −d]}^⊥` (`not_lemma512_roots_entries`, `not_lemma512_one_counts`,
  `not_lemma512_fin_counts`, F20).
* **ES2022's Corollary 5.22** (p. 51) fails in the same three cases with the triple
  (`not_corollary522_roots_entries`, `not_corollary522_one_counts`, `not_corollary522_fin_counts`,
  F24), and so does **the thesis's §69.46** (p. 331), whose own reading counts classes
  (`not_corollary6946_roots_entries`, `not_corollary6946_one_counts`,
  `not_corollary6946_fin_counts`, F25).

Lemmas 5.2 and 5.12 are stated with every colour selected (`Lemma52`, `Lemma512`). Corollary 5.22
and §69.46 are refuted for the selections closed under `op`, which their printed forms imply
(`Corollary522.opClosed`, `Corollary6946.opClosed`).

**Premises.** The witnesses have no variable, so they meet ES2022's premises on shared variables
(`noSharedVariables_of_ground`). For §69.46, read over `Φa ⊎ Φb`, no ray of `Φa` is dual to a ray
of `Φb` (`noSharedRays_ab`).

**⊥R with the roots as printed** (`Test.printedRoots`, the old library's reading). The witnesses
have no variable, so they and the execution `Ex(Φf ⊎ Φa)` have ground terms (`Ground.groundTerms`,
`groundTerms_ex`), and on them ⊥R as printed is ⊥R (`orthogonal_printedRoots_iff_roots`). So the
facts above hold as printed (`orthogonal_printedRoots_left_entries`,
`orthogonal_printedRoots_right_entries`, `not_orthogonal_printedRoots_staged`), and so do the four
failures on sets (`not_lemma52_printedRoots_entries`, `not_lemma512_printedRoots_entries`,
`not_corollary522_printedRoots_entries`, `not_corollary6946_printedRoots_entries`).

Sources. The paper's Table `tab:audit`, rows of Lemma 5.2 ("`[+c, +d] ⊎ [−c]` against `[−c, −d]`:
consumption, separated by ⊥R alone, on sets"), Corollary 5.22 ("`([+c, +d], [−c], [−c, −d])`:
consumption") and §69.46 ("as for Cor. 5.22, except that `([+c], [−c], [−c])` separates the two
sides only on sets, while the thesis counts classes"). The old library proves the count failures
in `Calibration/AdjunctionCounterexample.lean` (`Classes.adjunction_fails_fin`,
`Classes.adjunction_fails_one`) and `Calibration/BehavioursClassesExamples.lean`
(`finClasses_lemma5_12_fails`), and the failure on sets in `Calibration/TrefoilCounterexample.lean`
(`lemma5_2_roots_fails_twoColour_holds`).
-/

namespace TranscendentalSyntax

namespace ES2022

namespace TwoColours

open Examples
open TranscendentalSyntax.Execution (Correspondence rep)

/-! ## The programmes -/

/-- `[+c, +d]`. -/
def plusCD : Clause Sym :=
  [pos .c, pos .d]

/-- `[−c, −d]`. -/
def minusCD : Clause Sym :=
  [neg .c, neg .d]

namespace Union

/-- The clauses of the triple `(Φf, Φa, Φb)`. -/
inductive Idx where
  | f
  | a
  | b
  deriving DecidableEq, Repr

/-- The union `[+c, +d] + [−c] + [−c, −d]`. -/
def P : Idx → Clause Sym
  | .f => plusCD
  | .a => [neg .c]
  | .b => minusCD

theorem args (i : Idx) : ∀ x ∈ (P i).filterMap Item.literal?, x.arg = .symbol .nil := by
  cases i <;> decide

/-- `[+c, +d]` and `[−c, −d]`, linked on `c` and on `d`. -/
def twoCycle : Interaction Idx :=
  ⟨[.f, .b], [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]⟩

theorem twoCycle_connected : ∀ n < twoCycle.instances.length, twoCycle.Reaches 0 n := by
  intro n hn
  have hn : n < 2 := hn
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · exact .refl 0
  · exact .single ⟨(⟨0, 0⟩, ⟨1, 0⟩), by simp [twoCycle], Or.inl ⟨rfl, rfl⟩⟩

theorem twoCycle_admissible : twoCycle.Admissible P all where
  nonempty := List.cons_ne_nil _ _
  complementary := by
    intro l hl
    simp only [twoCycle, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨lit .pos .c, lit .neg .c, rfl, rfl, trivial,
        lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
    · exact ⟨lit .pos .d, lit .neg .d, rfl, rfl, trivial,
        lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
  disjoint := by decide
  connected := twoCycle_connected

theorem twoCycle_unlinked : twoCycle.unlinked P = [] := by
  decide

/-- The 2-cycle is accepted. -/
theorem twoCycle_accepted : twoCycle.Accepted P all .maximal :=
  ⟨twoCycle_admissible, twoCycle_admissible.solvable_of_ground (arg_subst_of_nil args),
    Interaction.complete_of_unlinked fun o ho => by
      rw [twoCycle_unlinked] at ho
      cases ho⟩

/-- Its link on `c` is not a bridge: the link on `d` joins the same instances. -/
theorem twoCycle_not_isBridge : ¬ twoCycle.IsBridge (⟨0, 0⟩, ⟨1, 0⟩) :=
  Interaction.not_isBridge_of_parallel twoCycle_connected (l' := (⟨0, 1⟩, ⟨1, 1⟩))
    (by simp [twoCycle]) (by decide) (Or.inl ⟨rfl, rfl⟩)

/-- **Infinitely many classes**: the covers of the 2-cycle. -/
theorem not_finiteClasses : ¬ Execution.FiniteClasses P all .maximal :=
  Execution.not_finiteClasses_of_not_isBridge twoCycle_accepted (by simp [twoCycle])
    twoCycle_not_isBridge

/-- Every literal of the union has a partner. -/
theorem requires (i : Idx) :
    ∀ x ∈ P i, ∃ a, x = .literal a ∧ Completion.maximal.Requires P all a := by
  intro x hx
  cases i <;> simp only [P, plusCD, minusCD, List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact ⟨_, rfl, requires_lit (s := .c) (by decide) (j := Idx.a) (k := 0) rfl⟩
    · exact ⟨_, rfl, requires_lit (s := .d) (by decide) (j := Idx.b) (k := 1) rfl⟩
  · subst hx
    exact ⟨_, rfl, requires_lit (s := .c) (by decide) (j := Idx.f) (k := 0) rfl⟩
  · rcases hx with rfl | rfl
    · exact ⟨_, rfl, requires_lit (s := .c) (by decide) (j := Idx.f) (k := 0) rfl⟩
    · exact ⟨_, rfl, requires_lit (s := .d) (by decide) (j := Idx.f) (k := 1) rfl⟩

/-- Every class links every literal, so its resolvent is empty. -/
theorem resolvent_eq_nil {δ : Interaction Idx} (h : δ.Accepted P all .maximal) :
    δ.resolvent P = [] :=
  Interaction.resolvent_eq_nil_of_required h.complete fun i _ => requires i

/-- **Every entry is `[]`.** -/
theorem resolventsAre : Execution.ResolventsAre P all .maximal [[]] :=
  ⟨fun δ h => ⟨[], List.mem_singleton_self _, by
      rw [resolvent_eq_nil h]
      exact .refl _⟩,
    fun r hr => by
      rw [List.mem_singleton] at hr
      subst hr
      exact ⟨twoCycle, twoCycle_accepted, by
        rw [resolvent_eq_nil twoCycle_accepted]
        exact .refl _⟩⟩

end Union

namespace First

/-- The clauses of `Φf ⊎ Φa`. -/
inductive Idx where
  | f
  | a
  deriving DecidableEq, Repr

/-- `[+c, +d] + [−c]`. -/
def P : Idx → Clause Sym
  | .f => plusCD
  | .a => [neg .c]

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem noPartner_d : ¬ HasPartner P (lit .pos .d) :=
  not_hasPartner [lit .pos .c, lit .pos .d, lit .neg .c] (fun i => by cases i <;> decide)
    (by decide)

theorem requiredAt (δ : Interaction Idx) : Interaction.RequiredAt (fun _ => 0) P all δ := by
  intro i _ k a hk _ hpart
  cases i with
  | f =>
    rcases k with _ | _ | k
    · rfl
    · simp [P, plusCD, pos] at hk
      subst hk
      exact absurd hpart noPartner_d
    · simp [P, plusCD] at hk
  | a =>
    rcases k with _ | k
    · rfl
    · simp [P] at hk

theorem accepted : (Interaction.pair Idx.f Idx.a 0 0).Accepted P all .maximal :=
  ⟨Interaction.pair_admissible (a := lit .pos .c) (b := lit .neg .c) rfl rfl trivial
      (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    Interaction.pair_solvable (a := lit .pos .c) (b := lit .neg .c) rfl rfl Term.var rfl,
    Interaction.pair_complete
      (fun k₀ a hk hreq => by
        rcases k₀ with _ | _ | k₀
        · rfl
        · simp [P, plusCD, pos] at hk
          subst hk
          exact absurd hreq.2 noPartner_d
        · simp [P, plusCD] at hk)
      (fun k₀ _ hk _ => by
        rcases k₀ with _ | k₀
        · rfl
        · simp [P] at hk)⟩

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    δ.Isomorphic (Interaction.pair Idx.f Idx.a 0 0) := by
  rcases h.admissible.single_or_pair _ (requiredAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · cases i
    · exact absurd h (Interaction.single_not_accepted (k := 0) rfl
        (requires_lit (s := .c) (by decide) (j := Idx.a) (k := 0) rfl))
    · exact absurd h (Interaction.single_not_accepted (k := 0) rfl
        (requires_lit (s := .c) (by decide) (j := Idx.f) (k := 0) rfl))
  · cases i <;> cases j <;> simp [P, plusCD, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab
    · exact hiso
    · exact hiso.trans (Interaction.pair_isomorphic_swap _ _ _ _)

/-- **One class**, `[+c, +d]` linked to `[−c]`. -/
def listing : Execution.Listing P all .maximal Unit where
  classes _ := Interaction.pair Idx.f Idx.a 0 0
  accepted _ := accepted
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), exhaustive δ h⟩

/-- Its entry is `[+d]`. -/
theorem resolvent : (Interaction.pair Idx.f Idx.a 0 0).resolvent P = [pos .d] := by
  rw [Interaction.resolvent_eq_of_ground ground]
  rfl

end First

namespace Staged

/-- The explicit staged programme `[−c, −d] + [+d]`: `Φb`, then one clause for the class of
`Φf ⊎ Φa`. -/
def Q : Unit ⊕ Unit → Clause Sym :=
  Sum.elim (fun _ => minusCD) (fun _ => [pos .d])

/-- The staged programme, `[−c, −d]` next to the execution of `[+c, +d] + [−c]`, corresponds to
`Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged (fun _ : Unit => minusCD) First.P (rep First.P all .maximal))
      Q all .maximal :=
  First.listing.stagedCorrespondence (fun _ => minusCD) (fun _ => [pos .d])
    (fun _ => by
      show Clause.Variant ((Interaction.pair First.Idx.f First.Idx.a 0 0).resolvent First.P)
        [pos .d]
      rw [First.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

theorem ground (i : Unit ⊕ Unit) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i <;> rfl

theorem noPartner_c : ¬ HasPartner Q (lit .neg .c) :=
  not_hasPartner [lit .neg .c, lit .neg .d, lit .pos .d]
    (fun | .inl () => by decide | .inr () => by decide) (by decide)

/-- Where the required literal of each clause is: `−d` of `[−c, −d]` and `+d` of `[+d]`. -/
def p : Unit ⊕ Unit → Nat :=
  Sum.elim (fun _ => 1) (fun _ => 0)

theorem requiredAt (δ : Interaction (Unit ⊕ Unit)) : Interaction.RequiredAt p Q all δ := by
  intro i _ k a hk _ hpart
  rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases k with _ | _ | k
  · simp [Q, minusCD, neg] at hk
    subst hk
    exact absurd hpart noPartner_c
  · rfl
  · simp [Q, minusCD] at hk
  · rfl
  · simp [Q] at hk
  · simp [Q] at hk

/-- The class: `[−c, −d]` linked to `[+d]` on `d`. -/
def cls : Interaction (Unit ⊕ Unit) :=
  Interaction.pair (Sum.inl ()) (Sum.inr ()) 1 0

theorem accepted : cls.Accepted Q all .maximal :=
  ⟨Interaction.pair_admissible (a := lit .neg .d) (b := lit .pos .d) rfl rfl trivial
      (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    Interaction.pair_solvable (a := lit .neg .d) (b := lit .pos .d) rfl rfl Term.var rfl,
    Interaction.pair_complete
      (fun k₀ a hk hreq => by
        rcases k₀ with _ | _ | k₀
        · simp [Q, minusCD, neg] at hk
          subst hk
          exact absurd hreq.2 noPartner_c
        · rfl
        · simp [Q, minusCD] at hk)
      (fun k₀ _ hk _ => by
        rcases k₀ with _ | k₀
        · rfl
        · simp [Q] at hk)⟩

theorem exhaustive (δ : Interaction (Unit ⊕ Unit)) (h : δ.Accepted Q all .maximal) :
    δ.Isomorphic cls := by
  rcases h.admissible.single_or_pair p (requiredAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact absurd h (Interaction.single_not_accepted (k := 1) rfl
        (requires_lit (s := .d) (by decide) (j := Sum.inr ()) (k := 0) rfl))
    · exact absurd h (Interaction.single_not_accepted (k := 0) rfl
        (requires_lit (s := .d) (by decide) (j := Sum.inl ()) (k := 1) rfl))
  · rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rcases j with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      simp [p, Q, minusCD, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab
    · exact hiso
    · exact hiso.trans (Interaction.pair_isomorphic_swap _ _ _ _)

/-- **One class**, `[−c, −d]` linked to `[+d]`. -/
def listing : Execution.Listing Q all .maximal Unit where
  classes _ := cls
  accepted _ := accepted
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), exhaustive δ h⟩

/-- Its entry is `[−c]`. -/
theorem resolvent : cls.resolvent Q = [neg .c] := by
  rw [Interaction.resolvent_eq_of_ground ground]
  rfl

/-- The entry `[−c]` has a colour. -/
theorem not_noLiteral : ¬ (cls.resolvent Q).NoLiteral := by
  rw [resolvent]
  intro h
  exact absurd (h _ (List.mem_singleton_self _)) nofun

end Staged

/-! ## The constellations -/

/-- `Φf = [+c, +d]`. -/
def Φf : Unit → Star Sym :=
  constellation fun _ => plusCD

/-- `Φa = [−c]`. -/
def Φa : Unit → Star Sym :=
  constellation fun _ => [neg .c]

/-- `Φb = [−c, −d]`. -/
def Φb : Unit → Star Sym :=
  constellation fun _ => minusCD

theorem programme_Φb : programme Φb = fun _ => minusCD :=
  programme_constellation _

theorem ground_Φf : Ground Φf := ground_constellation .nil fun _ _ => rfl

theorem ground_Φa : Ground Φa := ground_constellation .nil fun _ _ => rfl

theorem ground_Φb : Ground Φb := ground_constellation .nil fun _ _ => rfl

/-- Every colour is selected; its underlying symbols are all symbols. -/
theorem hS : underlyingSymbols (allColours (Symbol := Sym)) = all :=
  underlyingSymbols_allColours

/-- `(Φf ⊎ Φa) ⊎ Φb`, the union of Lemma 5.2, is the programme `Union.P`. -/
def unionLeft : Correspondence (programme (union (union Φf Φa) Φb)) Union.P all .maximal :=
  Correspondence.reindex
    (fun | .inl (.inl ()) => .f | .inl (.inr ()) => .a | .inr () => .b)
    (fun | .f => .inl (.inl ()) | .a => .inl (.inr ()) | .b => .inr ())
    (fun | .inl (.inl ()) => rfl | .inl (.inr ()) => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl (.inl ()) => rfl | .inl (.inr ()) => rfl | .inr () => rfl)
    all .maximal

/-- `Φf ⊎ (Φa ⊎ Φb)`, the union of Corollary 5.22, is the programme `Union.P`. -/
def unionRight : Correspondence (programme (union Φf (union Φa Φb))) Union.P all .maximal :=
  Correspondence.reindex
    (fun | .inl () => .f | .inr (.inl ()) => .a | .inr (.inr ()) => .b)
    (fun | .f => .inl () | .a => .inr (.inl ()) | .b => .inr (.inr ()))
    (fun | .inl () => rfl | .inr (.inl ()) => rfl | .inr (.inr ()) => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl () => rfl | .inr (.inl ()) => rfl | .inr (.inr ()) => rfl)
    all .maximal

/-- `Φf ⊎ Φa` is the programme `First.P`. -/
def fa : Correspondence (programme (union Φf Φa)) First.P all .maximal :=
  Correspondence.reindex (Sum.elim (fun _ => .f) (fun _ => .a))
    (fun | .f => .inl () | .a => .inr ())
    (fun | .inl () => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl () => rfl | .inr () => rfl)
    all .maximal

/-- `Ex(Φf ⊎ Φa) ⊎ Φb` is the programme `Staged.Q`. -/
noncomputable def staged :
    Correspondence (programme (union (ex (union Φf Φa) allColours) Φb)) Staged.Q all .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl programme_Φb hS all .maximal).trans
    ((stagedCorrespondence fa (fun _ : Unit => minusCD) all .maximal).trans Staged.staged)

/-! ## The tests -/

theorem listsTerms_left : ListsTerms (Sum.elim (programme (union Φf Φa)) (programme Φb)) [] :=
  ⟨List.nodup_nil, fun i h => absurd (by rcases i with (⟨⟩ | ⟨⟩) | ⟨⟩ <;> rfl) h⟩

theorem listsTerms_right : ListsTerms (Sum.elim (programme Φf) (programme (union Φa Φb))) [] :=
  ⟨List.nodup_nil, fun i h => absurd (by rcases i with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl) h⟩

/-- `(Φf ⊎ Φa) ⊥R Φb` holds on sets: every entry is `[]`, the roots. -/
theorem orthogonal_roots_left_entries :
    Orthogonal .entries .roots allColours (union Φf Φa) Φb :=
  orthogonal_roots_entries_of allColours_opClosed hS unionLeft Union.resolventsAre []
    listsTerms_left (Clause.Variant.refl _)

/-- `Φf ⊥R Φa ⊎ Φb` holds on sets. -/
theorem orthogonal_roots_right_entries :
    Orthogonal .entries .roots allColours Φf (union Φa Φb) :=
  orthogonal_roots_entries_of allColours_opClosed hS unionRight Union.resolventsAre []
    listsTerms_right (Clause.Variant.refl _)

/-- `Ex(Φf ⊎ Φa) ⊥R Φb` fails in both readings: its entry `[−c]` has a colour. -/
theorem not_orthogonal_roots_staged (r : Reading) :
    ¬ Orthogonal r .roots allColours (ex (union Φf Φa) allColours) Φb :=
  not_orthogonal_roots_of_literal r allColours_opClosed hS staged Staged.accepted
    Staged.not_noLiteral

/-- `(Φf ⊎ Φa) ⊥1 Φb` fails on counts: infinitely many classes. -/
theorem not_orthogonal_one_left_counts :
    ¬ Orthogonal .counts .one allColours (union Φf Φa) Φb := by
  rw [orthogonal_one_counts_iff_of allColours_opClosed hS unionLeft]
  exact fun h => Union.not_finiteClasses h.finiteClasses

/-- `Φf ⊥1 Φa ⊎ Φb` fails on counts. -/
theorem not_orthogonal_one_right_counts :
    ¬ Orthogonal .counts .one allColours Φf (union Φa Φb) := by
  rw [orthogonal_one_counts_iff_of allColours_opClosed hS unionRight]
  exact fun h => Union.not_finiteClasses h.finiteClasses

/-- `(Φf ⊎ Φa) ⊥fin Φb` fails on counts. -/
theorem not_orthogonal_fin_left_counts :
    ¬ Orthogonal .counts .fin allColours (union Φf Φa) Φb := by
  rw [orthogonal_fin_counts_iff_of allColours_opClosed hS unionLeft]
  exact Union.not_finiteClasses

/-- `Φf ⊥fin Φa ⊎ Φb` fails on counts. -/
theorem not_orthogonal_fin_right_counts :
    ¬ Orthogonal .counts .fin allColours Φf (union Φa Φb) := by
  rw [orthogonal_fin_counts_iff_of allColours_opClosed hS unionRight]
  exact Union.not_finiteClasses

/-- `Ex(Φf ⊎ Φa) ⊥1 Φb` holds in both readings: one class. -/
theorem orthogonal_one_staged (r : Reading) :
    Orthogonal r .one allColours (ex (union Φf Φa) allColours) Φb :=
  orthogonal_one_of_listing r allColours_opClosed hS staged Staged.listing () fun _ => rfl

/-- `Ex(Φf ⊎ Φa) ⊥fin Φb` holds on counts. -/
theorem orthogonal_fin_staged_counts :
    Orthogonal .counts .fin allColours (ex (union Φf Φa) allColours) Φb :=
  (orthogonal_fin_counts_iff_of allColours_opClosed hS staged).mpr
    (Staged.listing.finiteClasses [()] fun _ => List.mem_singleton_self _)

/-! ## Premises -/

theorem noSharedVariables_left : NoSharedVariables (union Φf Φa) Φb allColours :=
  noSharedVariables_of_ground ((ground_Φf.union ground_Φa).union ground_Φb) _

theorem noSharedVariables_ab : NoSharedVariables Φa Φb allColours :=
  noSharedVariables_of_ground (ground_Φa.union ground_Φb) _

/-- No ray of `Φa` is dual to a ray of `Φb`: the premise of §69.46, read over `Φa ⊎ Φb`. -/
theorem noSharedRays_ab (C : Colour Sym → Prop) : NoSharedRays Φa Φb C :=
  NoLinkAcross.noSharedRays (noLinkAcross_of_isolated (by
    rintro ⟨⟩ r hr ⟨⟩ r' hr'
    revert r r'
    decide))

/-! ## Lemmas 5.2 and 5.12 -/

/-- **ES2022's Lemma 5.2 fails for ⊥R on sets** (F19): `[+c, +d] ⊎ [−c]` against `[−c, −d]`. -/
theorem not_lemma52_roots_entries : ¬ Lemma52.{0, 0} Sym .entries .roots := fun h =>
  not_orthogonal_roots_staged .entries
    ((h (Unit ⊕ Unit) Unit (union Φf Φa) Φb noSharedVariables_left).mp
      orthogonal_roots_left_entries)

/-- **ES2022's Lemma 5.2 fails for ⊥1 on counts.** -/
theorem not_lemma52_one_counts : ¬ Lemma52.{0, 0} Sym .counts .one := fun h =>
  not_orthogonal_one_left_counts
    ((h (Unit ⊕ Unit) Unit (union Φf Φa) Φb noSharedVariables_left).mpr
      (orthogonal_one_staged .counts))

/-- **ES2022's Lemma 5.2 fails for ⊥fin on counts.** -/
theorem not_lemma52_fin_counts : ¬ Lemma52.{0, 0} Sym .counts .fin := fun h =>
  not_orthogonal_fin_left_counts
    ((h (Unit ⊕ Unit) Unit (union Φf Φa) Φb noSharedVariables_left).mpr
      orthogonal_fin_staged_counts)

/-- **ES2022's Lemma 5.12 fails for ⊥R on sets** (F20), through the behaviour `{[−c, −d]}^⊥`. -/
theorem not_lemma512_roots_entries : ¬ Lemma512.{0, 0} Sym .entries .roots :=
  not_lemma512 (Φ := union Φf Φa) (Φ' := Φb) fun h =>
    not_orthogonal_roots_staged .entries (h.mp orthogonal_roots_left_entries)

/-- **ES2022's Lemma 5.12 fails for ⊥1 on counts.** -/
theorem not_lemma512_one_counts : ¬ Lemma512.{0, 0} Sym .counts .one :=
  not_lemma512 (Φ := union Φf Φa) (Φ' := Φb) fun h =>
    not_orthogonal_one_left_counts (h.mpr (orthogonal_one_staged .counts))

/-- **ES2022's Lemma 5.12 fails for ⊥fin on counts.** -/
theorem not_lemma512_fin_counts : ¬ Lemma512.{0, 0} Sym .counts .fin :=
  not_lemma512 (Φ := union Φf Φa) (Φ' := Φb) fun h =>
    not_orthogonal_fin_left_counts (h.mpr orthogonal_fin_staged_counts)

/-! ## Corollary 5.22 and §69.46 -/

/-- **ES2022's Corollary 5.22 fails for ⊥R on sets** (F24), for selections closed under `op`. -/
theorem not_corollary522_roots_entries : ¬ Corollary522.{0, 0} Sym .opClosed .entries .roots :=
  fun h => not_orthogonal_roots_staged .entries
    ((h Unit Unit Unit Φf Φa Φb allColours allColours_opClosed noSharedVariables_ab).mp
      orthogonal_roots_right_entries)

/-- **ES2022's Corollary 5.22 fails for ⊥1 on counts.** -/
theorem not_corollary522_one_counts : ¬ Corollary522.{0, 0} Sym .opClosed .counts .one :=
  fun h => not_orthogonal_one_right_counts
    ((h Unit Unit Unit Φf Φa Φb allColours allColours_opClosed noSharedVariables_ab).mpr
      (orthogonal_one_staged .counts))

/-- **ES2022's Corollary 5.22 fails for ⊥fin on counts.** -/
theorem not_corollary522_fin_counts : ¬ Corollary522.{0, 0} Sym .opClosed .counts .fin :=
  fun h => not_orthogonal_fin_right_counts
    ((h Unit Unit Unit Φf Φa Φb allColours allColours_opClosed noSharedVariables_ab).mpr
      orthogonal_fin_staged_counts)

/-- **The thesis's §69.46 fails for ⊥R on sets** (F25). -/
theorem not_corollary6946_roots_entries : ¬ Corollary6946.{0, 0} Sym .opClosed .entries .roots :=
  fun h => not_orthogonal_roots_staged .entries
    ((h Unit Unit Unit Φf Φa Φb allColours allColours_opClosed (noSharedRays_ab _)).mp
      orthogonal_roots_right_entries)

/-- **The thesis's §69.46 fails for ⊥1 on counts**, the thesis's own reading. -/
theorem not_corollary6946_one_counts : ¬ Corollary6946.{0, 0} Sym .opClosed .counts .one :=
  fun h => not_orthogonal_one_right_counts
    ((h Unit Unit Unit Φf Φa Φb allColours allColours_opClosed (noSharedRays_ab _)).mpr
      (orthogonal_one_staged .counts))

/-- **The thesis's §69.46 fails for ⊥fin on counts**, the thesis's own reading. -/
theorem not_corollary6946_fin_counts : ¬ Corollary6946.{0, 0} Sym .opClosed .counts .fin :=
  fun h => not_orthogonal_fin_right_counts
    ((h Unit Unit Unit Φf Φa Φb allColours allColours_opClosed (noSharedRays_ab _)).mpr
      orthogonal_fin_staged_counts)

/-! ## ⊥R with the roots as printed -/

/-- `(Φf ⊎ Φa) ⊥R Φb` holds on sets with the roots as printed. -/
theorem orthogonal_printedRoots_left_entries :
    Orthogonal .entries .printedRoots allColours (union Φf Φa) Φb :=
  (orthogonal_printedRoots_iff_roots (ground_Φf.union ground_Φa).groundTerms
    ground_Φb.groundTerms).mpr orthogonal_roots_left_entries

/-- `Φf ⊥R Φa ⊎ Φb` holds on sets with the roots as printed. -/
theorem orthogonal_printedRoots_right_entries :
    Orthogonal .entries .printedRoots allColours Φf (union Φa Φb) :=
  (orthogonal_printedRoots_iff_roots ground_Φf.groundTerms
    (ground_Φa.union ground_Φb).groundTerms).mpr orthogonal_roots_right_entries

/-- `Ex(Φf ⊎ Φa) ⊥R Φb` fails in both readings with the roots as printed. -/
theorem not_orthogonal_printedRoots_staged (r : Reading) :
    ¬ Orthogonal r .printedRoots allColours (ex (union Φf Φa) allColours) Φb := fun h =>
  not_orthogonal_roots_staged r
    ((orthogonal_printedRoots_iff_roots
      (groundTerms_ex (ground_Φf.union ground_Φa).groundTerms allColours)
      ground_Φb.groundTerms).mp h)

/-- **ES2022's Lemma 5.2 fails for ⊥R as printed, on sets.** -/
theorem not_lemma52_printedRoots_entries : ¬ Lemma52.{0, 0} Sym .entries .printedRoots :=
  fun h => not_orthogonal_printedRoots_staged .entries
    ((h (Unit ⊕ Unit) Unit (union Φf Φa) Φb noSharedVariables_left).mp
      orthogonal_printedRoots_left_entries)

/-- **ES2022's Lemma 5.12 fails for ⊥R as printed, on sets**, through `{[−c, −d]}^⊥`. -/
theorem not_lemma512_printedRoots_entries : ¬ Lemma512.{0, 0} Sym .entries .printedRoots :=
  not_lemma512 (Φ := union Φf Φa) (Φ' := Φb) fun h =>
    not_orthogonal_printedRoots_staged .entries (h.mp orthogonal_printedRoots_left_entries)

/-- **ES2022's Corollary 5.22 fails for ⊥R as printed, on sets**, for selections closed under
`op`. -/
theorem not_corollary522_printedRoots_entries :
    ¬ Corollary522.{0, 0} Sym .opClosed .entries .printedRoots :=
  fun h => not_orthogonal_printedRoots_staged .entries
    ((h Unit Unit Unit Φf Φa Φb allColours allColours_opClosed noSharedVariables_ab).mp
      orthogonal_printedRoots_right_entries)

/-- **The thesis's §69.46 fails for ⊥R as printed, on sets.** -/
theorem not_corollary6946_printedRoots_entries :
    ¬ Corollary6946.{0, 0} Sym .opClosed .entries .printedRoots :=
  fun h => not_orthogonal_printedRoots_staged .entries
    ((h Unit Unit Unit Φf Φa Φb allColours allColours_opClosed (noSharedRays_ab _)).mp
      orthogonal_printedRoots_right_entries)

end TwoColours

end ES2022

end TranscendentalSyntax
