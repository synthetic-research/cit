import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Examples.Staging.DropOut
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Audit.Consumption
import TranscendentalSyntax.Audit.Sharing
import TranscendentalSyntax.Audit.Staging
import TranscendentalSyntax.Audit.Statements
import TranscendentalSyntax.Audit.Witnesses
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022

/-!
# Drop-out: failures of ES2022's Theorems 5.20 and 5.21 and Lemmas 5.2 and 5.12, and of the
thesis's §§69.43 and 69.44

The witnesses are the drop-out examples of `Examples/Staging/DropOut.lean` (EXM), read as ES2022's
constellations: `[−e]`, the stuck star `K = [−c, +c, +c, +e]` and `G = [+b, +b′]`, with nullary
colours and every colour selected. `K` lies in no class, so `K ⊎ G` executes to `G`, and the `−e`
that only `K` could link drops out of every class of a union with `K`.

* **Theorem 5.20** (p. 50) fails in both readings with `ℬ = ([−e], K, G)` (`not_theorem520`, F10):
  `Ex([−e] ⊎ Ex(K ⊎ G))` has the entries `[−e]` and `G`, and `Ex(Ex([−e] ⊎ K) ⊎ G)` the entry `G`
  only. So does the thesis's §69.43, whose premise holds since `G` links nothing
  (`not_theorem6943`).
* **Theorem 5.21** (p. 50) fails for ⊥1 in both readings with the same triple (`not_theorem521_one`,
  F23): `[−e] ⊥1 Ex(K ⊎ G)` fails, with two classes whose entries differ, and
  `Ex([−e] ⊎ K) ⊥1 G` holds, with one class. So does the thesis's §69.44 (`not_theorem6944_one`).
* **Lemma 5.2** (p. 45) fails for ⊥1 in both readings with `K ⊎ G` against `[−e]`
  (`not_lemma52_one`, F19): the union has one class, `G` alone, and `Ex(K ⊎ G) ⊎ [−e]` two. So does
  **Lemma 5.12** (p. 48), through the behaviour `{[−e]}^⊥` (`not_lemma512_one`, F20). The paper's
  witness for this row is `K ⊎ [d]`, with an uncoloured `d`, which serves ⊥R as well; `G` serves
  ⊥1 alone, since the roots of these programmes are empty and `G` is not.

The witnesses have no variable, so they meet ES2022's premises on shared variables
(`noSharedVariables_of_ground`). For the thesis, the third party `G` links nothing: no ray of it has
a colour opposite to that of a ray of the triple (`separated_G`), and the three share no ray
(`noSharedRays₃_of_separated`). Each statement is refuted for the selections closed under `op`,
hence as printed.
-/

namespace TranscendentalSyntax

namespace ES2022

namespace DropOut

open Examples Examples.DropOut Consumption
open TranscendentalSyntax.Execution (Correspondence rep)

/-! ## The constellations -/

/-- `[−e]`. -/
def Φe : Unit → Star Sym :=
  constellation fun _ => [neg .e]

/-- The stuck star `K = [−c, +c, +c, +e]`. -/
def ΦK : Unit → Star Sym :=
  constellation fun _ => K

theorem ΦK_eq :
    ΦK () = [.coloured ⟨.neg, .c⟩ (.symbol .nil), .coloured ⟨.pos, .c⟩ (.symbol .nil),
      .coloured ⟨.pos, .c⟩ (.symbol .nil), .coloured ⟨.pos, .e⟩ (.symbol .nil)] := rfl

theorem programme_Φe : programme Φe = fun _ => [neg .e] :=
  programme_constellation _

theorem ground_Φe : Ground Φe := ground_constellation .nil fun _ _ => rfl

theorem ground_ΦK : Ground ΦK := ground_constellation .nil fun _ _ => rfl

/-! ## The executions -/

/-- `K ⊎ G` is the programme `K + G` of `Examples/Staging/DropOut`. -/
def kG : Correspondence (programme (union ΦK ΦG)) First.P all .maximal :=
  Correspondence.reindex (Sum.elim (fun _ => .k) (fun _ => .g))
    (fun | .k => .inl () | .g => .inr ())
    (fun | .inl () => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl () => rfl | .inr () => rfl)
    all .maximal

/-- `[−e] ⊎ K` is the programme `[−e] + K` of `Examples/Staging/DropOut`. -/
def eK : Correspondence (programme (union Φe ΦK)) Left.P all .maximal :=
  Correspondence.reindex (Sum.elim (fun _ => .ne) (fun _ => .k))
    (fun | .ne => .inl () | .k => .inr ())
    (fun | .inl () => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl () => rfl | .inr () => rfl)
    all .maximal

/-- `K ⊎ G ⊎ [−e]` is the union `[−e] + K + G` of `Examples/Staging/DropOut`. -/
def kGe : Correspondence (programme (union (union ΦK ΦG) Φe)) Union.P all .maximal :=
  Correspondence.reindex (Sum.elim (Sum.elim (fun _ => .k) (fun _ => .g)) (fun _ => .ne))
    (fun | .ne => .inr () | .k => .inl (.inl ()) | .g => .inl (.inr ()))
    (fun | .inl (.inl ()) => rfl | .inl (.inr ()) => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl (.inl ()) => rfl | .inl (.inr ()) => rfl | .inr () => rfl)
    all .maximal

/-- The right bracketing of `ℬ`, `[−e] ⊎ Ex(K ⊎ G)`, is the staged programme of `[−e]` and
`K + G`. -/
noncomputable def right₀ :
    Correspondence (programme (union Φe (ex (union ΦK ΦG) allColours)))
      (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P all .maximal)) all
      .maximal :=
  (unionExCorrespondence allColours_opClosed rfl programme_Φe hS all .maximal).trans
    (stagedCorrespondence kG (fun _ : Unit => [neg .e]) all .maximal)

/-- The left bracketing of `ℬ`, `Ex([−e] ⊎ K) ⊎ G`, is the staged programme of `G` and
`[−e] + K`. -/
noncomputable def left₀ :
    Correspondence (programme (union (ex (union Φe ΦK) allColours) ΦG))
      (Staging.staged (fun _ : Unit => TripleA.G) Left.P (rep Left.P all .maximal)) all
      .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl programme_ΦG hS all .maximal).trans
    (stagedCorrespondence eK (fun _ : Unit => TripleA.G) all .maximal)

/-- `[−e] ⊎ Ex(K ⊎ G)` is the programme `[−e] + G`. -/
noncomputable def right :
    Correspondence (programme (union Φe (ex (union ΦK ΦG) allColours))) Staged.Q all .maximal :=
  right₀.trans Staged.staged

/-- `Ex([−e] ⊎ K) ⊎ G` is the programme `G`. -/
noncomputable def left :
    Correspondence (programme (union (ex (union Φe ΦK) allColours) ΦG)) LeftStaged.Q all
      .maximal :=
  left₀.trans LeftStaged.staged

/-- `Ex(K ⊎ G) ⊎ [−e]` is the programme `[−e] + G`. -/
noncomputable def stagedKG :
    Correspondence (programme (union (ex (union ΦK ΦG) allColours) Φe)) Staged.Q all .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl programme_Φe hS all .maximal).trans
    ((stagedCorrespondence kG (fun _ : Unit => [neg .e]) all .maximal).trans Staged.staged)

/-- The two classes of `[−e] + G` have entries of different lengths. -/
theorem staged_lengths :
    ((Staged.listing.classes .lone).resolvent Staged.Q).length ≠
      ((Staged.listing.classes .inert).resolvent Staged.Q).length := by
  show ((Staged.classes .lone).resolvent Staged.Q).length ≠
    ((Staged.classes .inert).resolvent Staged.Q).length
  rw [Staged.resolvent, Staged.resolvent]
  decide

/-! ## Premises -/

theorem ground_triple (C : Colour Sym → Prop) : NoSharedVariables₃ Φe ΦK ΦG C :=
  noSharedVariables₃_of_ground (ground_Φe.union (ground_ΦK.union ground_ΦG)) C

/-- In `ℬ`, the third party `G` links nothing: no ray of it has a colour opposite to that of a ray
of the union. -/
theorem separated_G (C : Colour Sym → Prop) :
    Separated (union Φe (union ΦK ΦG)) C (Third 2) := by
  refine separated_of_isolated ?_
  rintro i ⟨⟨⟩, rfl⟩
  intro r hr i' r' hr'
  match i' with
  | .inl () => revert r r'; decide
  | .inr (.inl ()) => revert r r'; decide
  | .inr (.inr ()) => revert r r'; decide

/-! ## Theorem 5.20 and §69.43 -/

/-- **ES2022's Theorem 5.20 fails with the triple `ℬ`** (F10), in both readings, for selections
closed under `op`. -/
theorem not_theorem520 (r : Reading) : ¬ Theorem520.{0, 0} Sym .opClosed r := fun h =>
  not_same_of_correspondences allColours_opClosed hS right₀ left₀ bracketings_differ r
    (h Unit Unit Unit Φe ΦK ΦG allColours allColours_opClosed (ground_triple _))

/-- **The thesis's §69.43 fails with the triple `ℬ`**, in both readings: its third party links
nothing. -/
theorem not_theorem6943 (r : Reading) : ¬ Theorem6943.{0, 0} Sym .opClosed r := fun h =>
  not_same_of_correspondences allColours_opClosed hS right₀ left₀ bracketings_differ r
    (h Unit Unit Unit Φe ΦK ΦG allColours allColours_opClosed
      (noSharedRays₃_of_separated 2 (separated_G _)))

/-! ## Theorem 5.21 and §69.44 -/

/-- `[−e] ⊥1 Ex(K ⊎ G)` fails in both readings. -/
theorem not_orthogonal_one_right (r : Reading) :
    ¬ Orthogonal r .one allColours Φe (ex (union ΦK ΦG) allColours) :=
  not_orthogonal_one_of_listing r allColours_opClosed hS right Staged.listing staged_lengths

/-- `Ex([−e] ⊎ K) ⊥1 G` holds in both readings. -/
theorem orthogonal_one_left (r : Reading) :
    Orthogonal r .one allColours (ex (union Φe ΦK) allColours) ΦG :=
  orthogonal_one_of_listing r allColours_opClosed hS left LeftStaged.listing (.inl ())
    fun | .inl () => rfl

/-- **ES2022's Theorem 5.21 fails for ⊥1** (F23), in both readings, with the triple `ℬ`. -/
theorem not_theorem521_one (r : Reading) : ¬ Theorem521.{0, 0} Sym .opClosed r .one := fun h =>
  not_orthogonal_one_right r
    ((h Unit Unit Unit Φe ΦK ΦG allColours allColours_opClosed (ground_triple _)).mpr
      (orthogonal_one_left r))

/-- **The thesis's §69.44 fails for ⊥1** (F23), in both readings, with the triple `ℬ`, whose third
party links nothing. -/
theorem not_theorem6944_one (r : Reading) : ¬ Theorem6944.{0, 0} Sym .opClosed r .one := fun h =>
  not_orthogonal_one_right r
    ((h Unit Unit Unit Φe ΦK ΦG allColours allColours_opClosed
      (noSharedRays₃_of_separated 2 (separated_G _))).mpr (orthogonal_one_left r))

/-! ## Lemmas 5.2 and 5.12 -/

/-- `K ⊎ G ⊥1 [−e]` holds in both readings: the union has one class, `G` alone. -/
theorem orthogonal_one_union (r : Reading) : Orthogonal r .one allColours (union ΦK ΦG) Φe :=
  orthogonal_one_of_listing r allColours_opClosed hS kGe Union.listing () fun _ => rfl

/-- `Ex(K ⊎ G) ⊥1 [−e]` fails in both readings. -/
theorem not_orthogonal_one_staged (r : Reading) :
    ¬ Orthogonal r .one allColours (ex (union ΦK ΦG) allColours) Φe :=
  not_orthogonal_one_of_listing r allColours_opClosed hS stagedKG Staged.listing staged_lengths

/-- **ES2022's Lemma 5.2 fails for ⊥1** (F19), in both readings: `K ⊎ G` against `[−e]`. -/
theorem not_lemma52_one (r : Reading) : ¬ Lemma52.{0, 0} Sym r .one := fun h =>
  not_orthogonal_one_staged r
    ((h (Unit ⊕ Unit) Unit (union ΦK ΦG) Φe
      (noSharedVariables_of_ground ((ground_ΦK.union ground_ΦG).union ground_Φe) _)).mp
      (orthogonal_one_union r))

/-- **ES2022's Lemma 5.12 fails for ⊥1** (F20), in both readings, through the behaviour
`{[−e]}^⊥`. -/
theorem not_lemma512_one (r : Reading) : ¬ Lemma512.{0, 0} Sym r .one :=
  not_lemma512 (Φ := union ΦK ΦG) (Φ' := Φe) fun h =>
    not_orthogonal_one_staged r (h.mp (orthogonal_one_union r))

end DropOut

end ES2022

end TranscendentalSyntax
