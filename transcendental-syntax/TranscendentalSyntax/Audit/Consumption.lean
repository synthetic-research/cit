import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Examples.Staging.Consumption
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Audit.Constellations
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
# Consumption: failures of ES2022's Lemmas 3.17, 5.2 and 5.12, Theorems 5.20 and 5.21,
Corollary 5.22, and the thesis's §§69.43 and 69.46

The witnesses are the consumption examples of `Examples/Staging/Consumption.lean` (EXM), read as ES2022's
constellations: `[+c]`, `[−c]`, `[+c] ⊎ [−c]` and `G = [+b, +b′]`, whose colours are nullary
(literals with the constant `nil` as argument). Every colour is selected (`allColours`), which is
closed under `op`, so ES2022's execution is the library's on structural maximality
(`Sources/Correspondence`); `Audit/Staging` carries each nested execution to the staged
programme whose execution `Examples/Staging/Consumption.lean` lists. The witnesses have no variable, so they
meet ES2022's premises on shared variables (`noSharedVariables_of_ground`); for the thesis, the
premise on shared rays is met by an inert third party (`noSharedRays₃_of_separated`) or by the
absence of links across (`NoLinkAcross.noSharedRays`).

* **Lemma 3.17** (p. 28) fails in both readings (`not_lemma317`, F11): `Φ = [+c] ⊎ [−c]`,
  `Φ′ = [−c]`, `A = B` all colours. `Ex(Ex(Φ) ⊎ Φ′)` has the entries `[−c]` and `[]`, and
  `Ex(Φ ⊎ Φ′)` the entry `[]` only: executing `Φ` first consumes the `+c` that `Φ′` needs.
* **Theorem 5.20** (p. 50) fails in both readings, with the triple `([+c], [−c], [−c])`
  (`not_theorem520`, F21) and with `𝒜 = ([−c], [+c] ⊎ [−c], G)` (`not_theorem520_tripleA`, F10);
  so does the thesis's §69.43 with `𝒜`, whose third party `G` links nothing
  (`not_theorem6943_tripleA`).
* **Theorem 5.21** (p. 50) fails for ⊥1 on sets with `([+c], [−c], [−c])`
  (`not_theorem521_one_entries`, F22): `[+c] ⊥1 Ex([−c] ⊎ [−c])` holds and
  `Ex([+c] ⊎ [−c]) ⊥1 [−c]` does not.
* **Corollary 5.22** (p. 51) fails for ⊥1 and ⊥R on sets with `(Φ_f, Φ_a, Φ_b) =
  ([+c], [−c], [−c])` (`not_corollary522_one_entries`, `not_corollary522_roots_entries`, F24); so
  does the thesis's §69.46, whose premise holds since `[−c]` and `[−c]` do not link
  (`not_corollary6946_one_entries`, `not_corollary6946_roots_entries`, F25). The thesis counts
  classes (§§69.3–69.4), and on counts this triple separates the two sides for no test
  (`counts_iff`), as the paper notes.
* **Lemma 5.2** (p. 45) fails for ⊥1 and ⊥R on sets with `[+c] ⊎ [−c]` against `[−c]`
  (`not_lemma52_one_entries`, `not_lemma52_roots_entries`, F19), and so does **Lemma 5.12**
  (p. 48), through the behaviour `{[−c]}^⊥` (`not_lemma512_one_entries`,
  `not_lemma512_roots_entries`, F20).
* **⊥R with the roots as printed** (`Test.printedRoots`, the old library's reading). The witnesses
  have no variable, so they have ground terms (`Ground.groundTerms`), and on them ⊥R as printed is
  ⊥R (`orthogonal_printedRoots_iff_roots`). So the facts above hold as printed
  (`orthogonal_printedRoots_plus_minusMinus`, `orthogonal_printedRoots_pair_minus`), and the four
  failures of ⊥R on sets hold for ⊥R as printed, which implies ⊥1
  (`Orthogonal.one_of_printedRoots`): `not_corollary522_printedRoots_entries`,
  `not_corollary6946_printedRoots_entries`, `not_lemma52_printedRoots_entries`,
  `not_lemma512_printedRoots_entries`.

Each statement is refuted for the selections closed under `op`, hence as printed. The equalities
and tests that fail are those of `Audit/Statements`, in the readings named.
-/

namespace TranscendentalSyntax

namespace ES2022

namespace Consumption

open Examples
open TranscendentalSyntax.Execution (Correspondence rep)

/-! ## The constellations -/

/-- `[+c]`. -/
def Φplus : Unit → Star Sym :=
  constellation fun _ => [pos .c]

/-- `[−c]`. -/
def Φminus : Unit → Star Sym :=
  constellation fun _ => [neg .c]

/-- `[+c] ⊎ [−c]`, the constellation of `Examples.Pair.P`. -/
def Φpair : Pair.Idx → Star Sym :=
  constellation Pair.P

/-- `G = [+b, +b′]`. -/
def ΦG : Unit → Star Sym :=
  constellation fun _ => TripleA.G

theorem Φplus_eq : Φplus () = [.coloured ⟨.pos, .c⟩ (.symbol .nil)] := rfl

theorem Φminus_eq : Φminus () = [.coloured ⟨.neg, .c⟩ (.symbol .nil)] := rfl

theorem ΦG_eq :
    ΦG () = [.coloured ⟨.pos, .b⟩ (.symbol .nil), .coloured ⟨.pos, .b'⟩ (.symbol .nil)] := rfl

theorem programme_Φminus : programme Φminus = fun _ => [neg .c] :=
  programme_constellation _

theorem programme_Φplus : programme Φplus = fun _ => [pos .c] :=
  programme_constellation _

theorem programme_Φpair : programme Φpair = Pair.P :=
  programme_constellation _

theorem programme_ΦG : programme ΦG = fun _ => TripleA.G :=
  programme_constellation _

theorem ground_Φplus : Ground Φplus := ground_constellation .nil fun _ _ => rfl

theorem ground_Φminus : Ground Φminus := ground_constellation .nil fun _ _ => rfl

theorem ground_Φpair : Ground Φpair := ground_constellation .nil Pair.ground

theorem ground_ΦG : Ground ΦG := ground_constellation .nil fun _ _ => rfl

/-- Every colour is selected; its underlying symbols are all symbols. -/
theorem hS : underlyingSymbols (allColours (Symbol := Sym)) = all :=
  underlyingSymbols_allColours

/-! ## The executions -/

/-- The programme `[−c] + []` of the staged execution has two classes with resolvents of
different lengths: not one resolvent. -/
theorem not_oneResolvent_consumed : ¬ Execution.OneResolvent Consumed.Q all .maximal := by
  refine not_oneResolvent_of_lengths Consumed.listing (k := .inl ()) (k' := .inr ()) ?_
  show ((Interaction.single (Sum.inl () : Unit ⊕ Unit)).resolvent Consumed.Q).length ≠
    ((Interaction.single (Sum.inr () : Unit ⊕ Unit)).resolvent Consumed.Q).length
  rw [Consumed.resolvent, Consumed.resolvent]
  decide

/-- `[+c] + [−c] + [−c]` and the staged `[−c] + []` differ on sets. -/
theorem not_sameResolvents_three_consumed :
    ¬ Execution.SameResolvents Three.P all .maximal Consumed.Q all .maximal := fun h =>
  Consumed.not_sameResolvents (Consumed.staged.sameResolvents.trans
    (h.symm.trans Consumed.direct.sameResolvents.symm))

/-- `[+c] ⊎ [−c]` next to `[−c]` is `[+c] + [−c] + [−c]`. -/
noncomputable def directPair :
    Correspondence (programme (union Φpair Φminus)) Three.P all .maximal :=
  (unionCorrespondence programme_Φpair programme_Φminus all .maximal).trans
    ((_root_.TranscendentalSyntax.Orthogonal.swap Pair.P (fun _ : Unit => [neg .c]) all
      .maximal).trans Consumed.direct)

/-- `Ex([+c] ⊎ [−c]) ⊎ [−c]` is the staged `[−c] + []`. -/
noncomputable def stagedPair :
    Correspondence (programme (union (ex Φpair allColours) Φminus)) Consumed.Q all .maximal :=
  (exUnionCorrespondence allColours_opClosed programme_Φpair programme_Φminus hS all
    .maximal).trans Consumed.staged

/-- `[+c] ⊎ [−c]`, with the stars `[+c]` and `[−c]` apart, is `Examples.Pair.P`. -/
def plusMinus : Correspondence (programme (union Φplus Φminus)) Pair.P all .maximal :=
  Correspondence.reindex (Sum.elim (fun _ => .x) (fun _ => .y))
    (fun | .x => .inl () | .y => .inr ())
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    all .maximal

/-- `Ex([+c] ⊎ [−c]) ⊎ [−c]`, with `[+c]` and `[−c]` apart, is the staged `[−c] + []`. -/
noncomputable def stagedPlusMinus :
    Correspondence (programme (union (ex (union Φplus Φminus) allColours) Φminus)) Consumed.Q
      all .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl programme_Φminus hS all .maximal).trans
    ((stagedCorrespondence plusMinus (fun _ : Unit => [neg .c]) all .maximal).trans
      Consumed.staged)

/-- `[−c] ⊎ [−c]`, whose literals have no partner. -/
theorem noPartner_minusMinus (i : Unit ⊕ Unit) (k : Nat) (a : Literal Sym)
    (hk : (programme (union Φminus Φminus) i)[k]? = some (.literal a)) :
    ¬ HasPartner (programme (union Φminus Φminus)) a :=
  no_partner [lit .neg .c] (fun | .inl () => by decide | .inr () => by decide) (by decide) hk

/-- The classes of `[−c] ⊎ [−c]`: each star alone. -/
def minusMinusListing :
    Execution.Listing (programme (union Φminus Φminus)) all .maximal (Unit ⊕ Unit) :=
  lonelyListing noPartner_minusMinus

/-- `[+c] ⊎ Ex([−c] ⊎ [−c])` is `[+c] + [−c] + [−c]`. -/
noncomputable def plusStagedMinusMinus :
    Correspondence (programme (union Φplus (ex (union Φminus Φminus) allColours))) Three.P all
      .maximal :=
  (unionExCorrespondence allColours_opClosed rfl programme_Φplus hS all .maximal).trans
    ((minusMinusListing.stagedCorrespondence (fun _ : Unit => [pos .c])
      (fun _ : Unit ⊕ Unit => [neg .c])
      (fun k => by
        show Clause.Variant
          ((Interaction.single k).resolvent (programme (union Φminus Φminus))) [neg .c]
        rw [Interaction.resolvent_eq_of_ground (fun i _ => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)]
        rcases k with ⟨⟩ | ⟨⟩ <;> exact Clause.Variant.refl _)
      all .maximal).trans
      (Correspondence.reindex
        (Sum.elim (fun _ => .x) (Sum.elim (fun _ => .y₁) (fun _ => .y₂)))
        (fun | .x => .inl () | .y₁ => .inr (.inl ()) | .y₂ => .inr (.inr ()))
        (fun i => by rcases i with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl)
        (fun i => by cases i <;> rfl)
        (fun i => by rcases i with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl)
        all .maximal))

/-- `[+c] ⊎ ([−c] ⊎ [−c])` is `[+c] + [−c] + [−c]`. -/
def plusMinusMinus :
    Correspondence (programme (union Φplus (union Φminus Φminus))) Three.P all .maximal :=
  Correspondence.reindex
    (Sum.elim (fun _ => .x) (Sum.elim (fun _ => .y₁) (fun _ => .y₂)))
    (fun | .x => .inl () | .y₁ => .inr (.inl ()) | .y₂ => .inr (.inr ()))
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl)
    all .maximal

/-- The clauses of `[+c] + [−c] + [−c]` and of its presentations have no term: the roots are
`[]`. -/
theorem listsTerms_nil {ι : Type} {P : ι → Clause Sym} (h : ∀ i, (P i).terms = []) :
    ListsTerms P [] :=
  ⟨List.nodup_nil, fun i hi => absurd (h i) hi⟩

/-! ## Lemma 3.17 -/

/-- **ES2022's Lemma 3.17 fails** (F11), in both readings, already for selections closed under
`op`: `Φ = [+c] ⊎ [−c]`, `Φ′ = [−c]`, all colours. -/
theorem not_lemma317 (r : Reading) : ¬ Lemma317.{0, 0} Sym .opClosed r := fun h =>
  not_same_of_correspondences allColours_union_opClosed underlyingSymbols_allColours_union
    stagedPair directPair (fun h' => not_sameResolvents_three_consumed h'.symm) r
    (h Pair.Idx Unit Φpair Φminus allColours allColours allColours_opClosed allColours_opClosed
      (noSharedVariables_of_ground (ground_Φpair.union ground_Φminus) _))

theorem not_lemma317_all (r : Reading) : ¬ Lemma317.{0, 0} Sym .all r :=
  fun h => not_lemma317 r h.opClosed

/-! ## Theorem 5.20 and §69.43 -/

/-- **ES2022's Theorem 5.20 fails** (F21), in both readings, for selections closed under `op`:
the triple `([+c], [−c], [−c])`, all colours. -/
theorem not_theorem520 (r : Reading) : ¬ Theorem520.{0, 0} Sym .opClosed r := fun h =>
  not_same_of_correspondences allColours_opClosed hS plusStagedMinusMinus stagedPlusMinus
    not_sameResolvents_three_consumed r
    (h Unit Unit Unit Φplus Φminus Φminus allColours allColours_opClosed
      (noSharedVariables₃_of_ground (ground_Φplus.union (ground_Φminus.union ground_Φminus)) _))

/-- `[+c] ⊎ [−c]` next to `G`, with `G` apart, is the programme the right bracketing of `𝒜`
executes first. -/
def pairG : Correspondence (programme (union Φpair ΦG)) TripleA.Right.P all .maximal :=
  Correspondence.reindex
    (Sum.elim (fun | .x => .x | .y => .y) (fun _ => .g))
    (fun | .x => .inl .x | .y => .inl .y | .g => .inr ())
    (fun | .inl .x => rfl | .inl .y => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl .x => rfl | .inl .y => rfl | .inr () => rfl)
    all .maximal

/-- `[−c]` next to `[+c] ⊎ [−c]` is the programme the left bracketing of `𝒜` executes first. -/
def minusPair : Correspondence (programme (union Φminus Φpair)) Three.P all .maximal :=
  Correspondence.reindex
    (Sum.elim (fun _ => .y₁) (fun | .x => .x | .y => .y₂))
    (fun | .y₁ => .inl () | .x => .inr .x | .y₂ => .inr .y)
    (fun | .inl () => rfl | .inr .x => rfl | .inr .y => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl () => rfl | .inr .x => rfl | .inr .y => rfl)
    all .maximal

/-- The right bracketing of `𝒜`, `[−c] ⊎ Ex([+c] ⊎ [−c] ⊎ G)`. -/
noncomputable def rightA :
    Correspondence (programme (union Φminus (ex (union Φpair ΦG) allColours)))
      (Staging.staged (fun _ : Unit => [neg .c]) TripleA.Right.P
        (rep TripleA.Right.P all .maximal)) all .maximal :=
  (unionExCorrespondence allColours_opClosed rfl programme_Φminus hS all .maximal).trans
    (stagedCorrespondence pairG (fun _ : Unit => [neg .c]) all .maximal)

/-- The left bracketing of `𝒜`, `Ex([−c] ⊎ [+c] ⊎ [−c]) ⊎ G`. -/
noncomputable def leftA :
    Correspondence (programme (union (ex (union Φminus Φpair) allColours) ΦG))
      (Staging.staged (fun _ : Unit => TripleA.G) Three.P (rep Three.P all .maximal)) all
      .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl programme_ΦG hS all .maximal).trans
    (stagedCorrespondence minusPair (fun _ : Unit => TripleA.G) all .maximal)

/-- **ES2022's Theorem 5.20 fails with the triple `𝒜`** (F10), in both readings. -/
theorem not_theorem520_tripleA (r : Reading) : ¬ Theorem520.{0, 0} Sym .opClosed r := fun h =>
  not_same_of_correspondences allColours_opClosed hS rightA leftA TripleA.bracketings_differ r
    (h Unit Pair.Idx Unit Φminus Φpair ΦG allColours allColours_opClosed
      (noSharedVariables₃_of_ground (ground_Φminus.union (ground_Φpair.union ground_ΦG)) _))

/-- In `𝒜`, the third party `G` links nothing: no ray of it has a colour opposite to that of a ray
of the union. -/
theorem separated_G (C : Colour Sym → Prop) :
    Separated (union Φminus (union Φpair ΦG)) C (Third 2) := by
  refine separated_of_isolated ?_
  rintro i ⟨⟨⟩, rfl⟩
  intro r hr i' r' hr'
  match i' with
  | .inl () => revert r r'; decide
  | .inr (.inl .x) => revert r r'; decide
  | .inr (.inl .y) => revert r r'; decide
  | .inr (.inr ()) => revert r r'; decide

/-- **The thesis's §69.43 fails with the triple `𝒜`**, in both readings: its third party links
nothing, so the three share no ray. -/
theorem not_theorem6943_tripleA (r : Reading) : ¬ Theorem6943.{0, 0} Sym .opClosed r := fun h =>
  not_same_of_correspondences allColours_opClosed hS rightA leftA TripleA.bracketings_differ r
    (h Unit Pair.Idx Unit Φminus Φpair ΦG allColours allColours_opClosed
      (noSharedRays₃_of_separated 2 (separated_G _)))

/-! ## Theorem 5.21 -/

/-- **ES2022's Theorem 5.21 fails for ⊥1 on sets** (F22): with `([+c], [−c], [−c])`,
`[+c] ⊥1 Ex([−c] ⊎ [−c])` holds and `Ex([+c] ⊎ [−c]) ⊥1 [−c]` does not. -/
theorem not_theorem521_one_entries : ¬ Theorem521.{0, 0} Sym .opClosed .entries .one := by
  intro h
  have h' := h Unit Unit Unit Φplus Φminus Φminus allColours allColours_opClosed
    (noSharedVariables₃_of_ground (ground_Φplus.union (ground_Φminus.union ground_Φminus)) _)
  rw [orthogonal_one_entries_iff_of allColours_opClosed hS plusStagedMinusMinus,
    orthogonal_one_entries_iff_of allColours_opClosed hS stagedPlusMinus] at h'
  exact not_oneResolvent_consumed (h'.mp Three.oneResolvent)

/-! ## Corollary 5.22 and §69.46 -/

theorem terms_plusMinusMinus (i : Unit ⊕ (Unit ⊕ Unit)) :
    (Sum.elim (programme Φplus) (programme (union Φminus Φminus)) i).terms = [] := by
  rcases i with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl

theorem terms_pairMinus (i : Pair.Idx ⊕ Unit) :
    (Sum.elim (programme Φpair) (programme Φminus) i).terms = [] := by
  match i with
  | .inl .x => rfl
  | .inl .y => rfl
  | .inr () => rfl

/-- `[+c] ⊥ [−c] ⊎ [−c]` on sets, for ⊥1. -/
theorem orthogonal_one_plus_minusMinus :
    Orthogonal .entries .one allColours Φplus (union Φminus Φminus) :=
  (orthogonal_one_entries_iff_of allColours_opClosed hS plusMinusMinus).mpr Three.oneResolvent

/-- `[+c] ⊥ [−c] ⊎ [−c]` on sets, for ⊥R: the only entry is `[]`, the roots. -/
theorem orthogonal_roots_plus_minusMinus :
    Orthogonal .entries .roots allColours Φplus (union Φminus Φminus) :=
  orthogonal_roots_entries_of allColours_opClosed hS plusMinusMinus Three.resolventsAre []
    (listsTerms_nil terms_plusMinusMinus) (Clause.Variant.refl _)

/-- `Ex([+c] ⊎ [−c]) ⊥ [−c]` fails on sets, for ⊥1. -/
theorem not_orthogonal_one_stagedPlusMinus :
    ¬ Orthogonal .entries .one allColours (ex (union Φplus Φminus) allColours) Φminus := by
  rw [orthogonal_one_entries_iff_of allColours_opClosed hS stagedPlusMinus]
  exact not_oneResolvent_consumed

/-- **ES2022's Corollary 5.22 fails for ⊥1 on sets** (F24): `(Φ_f, Φ_a, Φ_b) = ([+c], [−c], [−c])`.
-/
theorem not_corollary522_one_entries :
    ¬ Corollary522.{0, 0} Sym .opClosed .entries .one := fun h =>
  not_orthogonal_one_stagedPlusMinus
    ((h Unit Unit Unit Φplus Φminus Φminus allColours allColours_opClosed
      (noSharedVariables_of_ground (ground_Φminus.union ground_Φminus) _)).mp
      orthogonal_one_plus_minusMinus)

/-- **ES2022's Corollary 5.22 fails for ⊥R on sets** (F24), with the same triple. -/
theorem not_corollary522_roots_entries :
    ¬ Corollary522.{0, 0} Sym .opClosed .entries .roots := fun h =>
  not_orthogonal_one_stagedPlusMinus
    (Orthogonal.one_of_roots
      ((h Unit Unit Unit Φplus Φminus Φminus allColours allColours_opClosed
        (noSharedVariables_of_ground (ground_Φminus.union ground_Φminus) _)).mp
        orthogonal_roots_plus_minusMinus))

/-- `[−c]` and `[−c]` do not link: the premise of §69.46, read over `Φ_a ⊎ Φ_b`. -/
theorem noSharedRays_minusMinus (C : Colour Sym → Prop) : NoSharedRays Φminus Φminus C :=
  NoLinkAcross.noSharedRays (noLinkAcross_of_isolated (by
    rintro ⟨⟩ r hr ⟨⟩ r' hr'
    revert r r'
    decide))

/-- **On counts the triple separates nothing**: for each test, `[+c] ⊥ [−c] ⊎ [−c]` holds on counts
exactly when `Ex([+c] ⊎ [−c]) ⊥ [−c]` does. Both sides fail ⊥1 and ⊥R, with the roots renamed
apart or as printed, and both pass ⊥fin. This is the paper's remark on §69.46, whose orthogonality
counts classes. -/
theorem counts_iff (t : Test) :
    Orthogonal .counts t allColours Φplus (union Φminus Φminus) ↔
      Orthogonal .counts t allColours (ex (union Φplus Φminus) allColours) Φminus := by
  have hone : ¬ Orthogonal .counts .one allColours Φplus (union Φminus Φminus) := by
    rw [orthogonal_one_counts_iff_of allColours_opClosed hS plusMinusMinus]
    exact Three.not_oneClass
  have hone' :
      ¬ Orthogonal .counts .one allColours (ex (union Φplus Φminus) allColours) Φminus := by
    rw [orthogonal_one_counts_iff_of allColours_opClosed hS stagedPlusMinus]
    exact Consumed.listing.not_oneClass (k := .inl ()) (k' := .inr ()) Sum.inl_ne_inr
  cases t with
  | fin =>
      rw [orthogonal_fin_counts_iff_of allColours_opClosed hS plusMinusMinus,
        orthogonal_fin_counts_iff_of allColours_opClosed hS stagedPlusMinus]
      exact iff_of_true (Three.listing.finiteClasses [.one, .two] fun k => by cases k <;> simp)
        (Consumed.listing.finiteClasses [.inl (), .inr ()] fun
          | .inl () => List.mem_cons_self
          | .inr () => List.mem_cons_of_mem _ List.mem_cons_self)
  | one => exact iff_of_false hone hone'
  | roots =>
      exact iff_of_false (fun h => hone h.one_of_roots) (fun h => hone' h.one_of_roots)
  | printedRoots =>
      exact iff_of_false (fun h => hone h.one_of_printedRoots)
        (fun h => hone' h.one_of_printedRoots)

/-- **The thesis's §69.46 fails for ⊥1 on sets** (F25), with the same triple. -/
theorem not_corollary6946_one_entries :
    ¬ Corollary6946.{0, 0} Sym .opClosed .entries .one := fun h =>
  not_orthogonal_one_stagedPlusMinus
    ((h Unit Unit Unit Φplus Φminus Φminus allColours allColours_opClosed
      (noSharedRays_minusMinus _)).mp orthogonal_one_plus_minusMinus)

/-- **The thesis's §69.46 fails for ⊥R on sets** (F25), with the same triple. -/
theorem not_corollary6946_roots_entries :
    ¬ Corollary6946.{0, 0} Sym .opClosed .entries .roots := fun h =>
  not_orthogonal_one_stagedPlusMinus
    (Orthogonal.one_of_roots
      ((h Unit Unit Unit Φplus Φminus Φminus allColours allColours_opClosed
        (noSharedRays_minusMinus _)).mp orthogonal_roots_plus_minusMinus))

/-! ## Lemmas 5.2 and 5.12 -/

/-- `[+c] ⊎ [−c] ⊥ [−c]` on sets, for ⊥1. -/
theorem orthogonal_one_pair_minus : Orthogonal .entries .one allColours Φpair Φminus :=
  (orthogonal_one_entries_iff_of allColours_opClosed hS directPair).mpr Three.oneResolvent

/-- `[+c] ⊎ [−c] ⊥ [−c]` on sets, for ⊥R. -/
theorem orthogonal_roots_pair_minus : Orthogonal .entries .roots allColours Φpair Φminus :=
  orthogonal_roots_entries_of allColours_opClosed hS directPair Three.resolventsAre []
    (listsTerms_nil terms_pairMinus) (Clause.Variant.refl _)

/-- `Ex([+c] ⊎ [−c]) ⊥ [−c]` fails on sets, for ⊥1. -/
theorem not_orthogonal_one_stagedPair :
    ¬ Orthogonal .entries .one allColours (ex Φpair allColours) Φminus := by
  rw [orthogonal_one_entries_iff_of allColours_opClosed hS stagedPair]
  exact not_oneResolvent_consumed

theorem ground_pair_minus : NoSharedVariables Φpair Φminus allColours :=
  noSharedVariables_of_ground (ground_Φpair.union ground_Φminus) _

/-- **ES2022's Lemma 5.2 fails for ⊥1 on sets** (F19): `[+c] ⊎ [−c]` against `[−c]`. -/
theorem not_lemma52_one_entries : ¬ Lemma52.{0, 0} Sym .entries .one := fun h =>
  not_orthogonal_one_stagedPair
    ((h Pair.Idx Unit Φpair Φminus ground_pair_minus).mp orthogonal_one_pair_minus)

/-- **ES2022's Lemma 5.2 fails for ⊥R on sets** (F19), with the same pair. -/
theorem not_lemma52_roots_entries : ¬ Lemma52.{0, 0} Sym .entries .roots := fun h =>
  not_orthogonal_one_stagedPair (Orthogonal.one_of_roots
    ((h Pair.Idx Unit Φpair Φminus ground_pair_minus).mp orthogonal_roots_pair_minus))

/-- **ES2022's Lemma 5.12 fails for ⊥1 on sets** (F20), through the behaviour `{[−c]}^⊥`. -/
theorem not_lemma512_one_entries : ¬ Lemma512.{0, 0} Sym .entries .one :=
  not_lemma512 (Φ := Φpair) (Φ' := Φminus) fun h =>
    not_orthogonal_one_stagedPair (h.mp orthogonal_one_pair_minus)

/-- **ES2022's Lemma 5.12 fails for ⊥R on sets** (F20), through the behaviour `{[−c]}^⊥`. -/
theorem not_lemma512_roots_entries : ¬ Lemma512.{0, 0} Sym .entries .roots :=
  not_lemma512 (Φ := Φpair) (Φ' := Φminus) fun h =>
    not_orthogonal_one_stagedPair (Orthogonal.one_of_roots (h.mp orthogonal_roots_pair_minus))

/-! ## ⊥R with the roots as printed -/

/-- `[+c] ⊥ [−c] ⊎ [−c]` on sets, for ⊥R as printed. -/
theorem orthogonal_printedRoots_plus_minusMinus :
    Orthogonal .entries .printedRoots allColours Φplus (union Φminus Φminus) :=
  (orthogonal_printedRoots_iff_roots ground_Φplus.groundTerms
    (ground_Φminus.union ground_Φminus).groundTerms).mpr orthogonal_roots_plus_minusMinus

/-- `[+c] ⊎ [−c] ⊥ [−c]` on sets, for ⊥R as printed. -/
theorem orthogonal_printedRoots_pair_minus :
    Orthogonal .entries .printedRoots allColours Φpair Φminus :=
  (orthogonal_printedRoots_iff_roots ground_Φpair.groundTerms ground_Φminus.groundTerms).mpr
    orthogonal_roots_pair_minus

/-- **ES2022's Corollary 5.22 fails for ⊥R as printed, on sets**, with `([+c], [−c], [−c])`. -/
theorem not_corollary522_printedRoots_entries :
    ¬ Corollary522.{0, 0} Sym .opClosed .entries .printedRoots := fun h =>
  not_orthogonal_one_stagedPlusMinus
    (Orthogonal.one_of_printedRoots
      ((h Unit Unit Unit Φplus Φminus Φminus allColours allColours_opClosed
        (noSharedVariables_of_ground (ground_Φminus.union ground_Φminus) _)).mp
        orthogonal_printedRoots_plus_minusMinus))

/-- **The thesis's §69.46 fails for ⊥R as printed, on sets**, with the same triple. -/
theorem not_corollary6946_printedRoots_entries :
    ¬ Corollary6946.{0, 0} Sym .opClosed .entries .printedRoots := fun h =>
  not_orthogonal_one_stagedPlusMinus
    (Orthogonal.one_of_printedRoots
      ((h Unit Unit Unit Φplus Φminus Φminus allColours allColours_opClosed
        (noSharedRays_minusMinus _)).mp orthogonal_printedRoots_plus_minusMinus))

/-- **ES2022's Lemma 5.2 fails for ⊥R as printed, on sets**, with `[+c] ⊎ [−c]` against `[−c]`. -/
theorem not_lemma52_printedRoots_entries : ¬ Lemma52.{0, 0} Sym .entries .printedRoots := fun h =>
  not_orthogonal_one_stagedPair (Orthogonal.one_of_printedRoots
    ((h Pair.Idx Unit Φpair Φminus ground_pair_minus).mp orthogonal_printedRoots_pair_minus))

/-- **ES2022's Lemma 5.12 fails for ⊥R as printed, on sets**, through the behaviour `{[−c]}^⊥`. -/
theorem not_lemma512_printedRoots_entries : ¬ Lemma512.{0, 0} Sym .entries .printedRoots :=
  not_lemma512 (Φ := Φpair) (Φ' := Φminus) fun h =>
    not_orthogonal_one_stagedPair
      (Orthogonal.one_of_printedRoots (h.mp orthogonal_printedRoots_pair_minus))

end Consumption

end ES2022

end TranscendentalSyntax
