import TranscendentalSyntax.Staging.Staging
import TranscendentalSyntax.Examples.Tools.Classes
import TranscendentalSyntax.Examples.Staging.Consumption
import TranscendentalSyntax.Examples.Staging.DropOut
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Audit.DropOut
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
# Drop-out with an uncoloured ray: failures of ES2022's Lemmas 5.2 and 5.12 and Theorem 5.21, and
of the thesis's §69.44

The witnesses are `[−e]`, the stuck star `K = [−c, +c, +c, +e]` and `[d]`, whose ray `d` is
uncoloured, with nullary colours and every colour selected. No other module computes them, so this
module does (`Union`, `First`, `Staged`, `LeftD`).

* **`K ⊎ [d] ⊎ [−e]`** has one class, `[d]` alone (`Union.listing`): `K` is stuck, and `[−e]` can
  only be linked to the `+e` of `K`. Its entry `[d]` is the star of uncoloured rays.
* **`Ex(K ⊎ [d])`** has one class, `[d]` alone (`First.listing`), so **`Ex(K ⊎ [d]) ⊎ [−e]`** and
  **`[−e] ⊎ Ex(K ⊎ [d])`** have two classes, `[−e]` alone and `[d]` alone (`Staged.listing`), whose
  entries are not variants of each other.
* **`Ex([−e] ⊎ K)`** has no class (`Examples.DropOut.Left.listing`), so **`Ex([−e] ⊎ K) ⊎ [d]`** has
  one class, `[d]` alone (`LeftD.listing`), whose entry is the roots.

So:

* **ES2022's Lemma 5.2** (p. 45) fails for ⊥1 and ⊥R, in both readings, with `K ⊎ [d]` against
  `[−e]` (`not_lemma52_one`, `not_lemma52_roots`, F19): `(K ⊎ [d]) ⊥ [−e]` holds and
  `Ex(K ⊎ [d]) ⊥ [−e]` fails. So does **Lemma 5.12** (p. 48), through the behaviour `{[−e]}^⊥`
  (`not_lemma512_one`, `not_lemma512_roots`, F20).
* **ES2022's Theorem 5.21** (p. 50) fails for ⊥R, in both readings, with `([−e], K, [d])`
  (`not_theorem521_roots`, F23): `[−e] ⊥R Ex(K ⊎ [d])` fails and `Ex([−e] ⊎ K) ⊥R [d]` holds. So
  does **the thesis's §69.44** (p. 331), whose third party `[d]` links nothing
  (`not_theorem6944_roots`).

Lemmas 5.2 and 5.12 are stated with every colour selected (`Lemma52`, `Lemma512`). Theorem 5.21
and §69.44 are refuted for the selections closed under `op`, which their printed forms imply
(`Theorem521.opClosed`, `Theorem6944.opClosed`).

**Premises.** The witnesses have no variable, so they meet ES2022's premises on shared variables
(`noSharedVariables_of_ground`). For the thesis, the third party `[d]` has no coloured ray, so no
ray of it is dual to a ray of the triple (`separated_D`), and the three share no ray
(`noSharedRays₃_of_separated`).

**⊥R with the roots as printed** (`Test.printedRoots`, the old library's reading). The witnesses
have no variable, so they and their executions have ground terms (`Ground.groundTerms`,
`groundTerms_ex`), and on them ⊥R as printed is ⊥R (`orthogonal_printedRoots_iff_roots`). So the
facts above hold as printed, in both readings (`orthogonal_printedRoots_union`,
`not_orthogonal_printedRoots_staged`, `not_orthogonal_printedRoots_left`,
`orthogonal_printedRoots_right`), and so do the four failures (`not_lemma52_printedRoots`,
`not_lemma512_printedRoots`, `not_theorem521_printedRoots`, `not_theorem6944_printedRoots`).

Sources. The paper's Table `tab:audit`, rows of Lemma 5.2 ("`K ⊎ [d]` against `[−e]`: drop-out, for
⊥1 and ⊥R in both counts"), Lemma 5.12 ("the same, through behaviours"), Theorem 5.21 and §69.44
("`([−e], K, [d])` for ⊥R […]: drop-out, in both counts, with an inert third party"). The old
library proves them in `Calibration/TrefoilCounterexample.lean` (`lemma5_2_oneClasses_fails_holds`,
`lemma5_2_rootsClasses_fails_holds`, `lemma5_2_dropOut_sets`, `trefoil_roots_fails_holds`).
-/

namespace TranscendentalSyntax

namespace ES2022

namespace DropOutUncoloured

open Examples
open TranscendentalSyntax.Execution (Correspondence rep)

/-! ## The programmes -/

/-- `[d]`, whose ray is uncoloured. -/
def D : Clause Sym :=
  [const .d]

namespace Union

/-- The clauses of `K ⊎ [d] ⊎ [−e]`. -/
inductive Idx where
  | k
  | d
  | ne
  deriving DecidableEq, Repr

/-- `K + [d] + [−e]`. -/
def P : Idx → Clause Sym
  | .k => DropOut.K
  | .d => D
  | .ne => [neg .e]

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem hK (i : Idx) :
    P i = DropOut.K ∨ ∀ b ∈ (P i).filterMap Item.literal?, b.symbol ≠ .c := by
  cases i
  · exact Or.inl rfl
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)

theorem not_mem_k {δ : Interaction Idx} (h : δ.Accepted P all .maximal) : Idx.k ∉ δ.instances :=
  DropOut.not_mem_of_eq_K hK h rfl

theorem requiredAt {δ : Interaction Idx} (hk : Idx.k ∉ δ.instances) :
    Interaction.RequiredAt (fun _ => 0) P all δ := by
  intro i hi k a hka _ _
  cases i
  · exact absurd hi hk
  · rcases k with _ | k <;> simp [P, D, const] at hka
  · rcases k with _ | k
    · rfl
    · simp [P] at hka

/-- Every accepted interaction is `[d]` alone. -/
theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    δ.Isomorphic (Interaction.single .d) := by
  rcases h.admissible.single_or_pair _ (requiredAt (not_mem_k h)) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · cases i
    · exact absurd (List.mem_singleton_self _) (not_mem_k h)
    · exact ⟨Interaction.Iso.refl _⟩
    · exact absurd h (Interaction.single_not_accepted (k := 0) rfl
        (requires_lit (s := .e) (by decide) (j := Idx.k) (k := 3) rfl))
  · exfalso
    cases i <;> cases j <;> simp [P, DropOut.K, D, pos, neg, const] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab

/-- **One class**, `[d]` alone. -/
def listing : Execution.Listing P all .maximal Unit where
  classes _ := Interaction.single .d
  accepted _ := Interaction.single_accepted fun k a hk _ => by
    rcases k with _ | k <;> simp [P, D, const] at hk
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), exhaustive δ h⟩

theorem resolvent : (Interaction.single Idx.d).resolvent P = D := by
  rw [Interaction.resolvent_eq_of_ground ground]
  rfl

/-- Its one entry is `[d]`. -/
theorem resolventsAre : Execution.ResolventsAre P all .maximal [D] :=
  listing.resolventsAre [D]
    (fun _ => ⟨D, List.mem_singleton_self _, by
      show Clause.Variant ((Interaction.single Idx.d).resolvent P) D
      rw [resolvent]
      exact Clause.Variant.refl _⟩)
    (fun r hr => ⟨(), by
      rw [List.mem_singleton] at hr
      subst hr
      show Clause.Variant ((Interaction.single Idx.d).resolvent P) D
      rw [resolvent]
      exact Clause.Variant.refl _⟩)

end Union

namespace First

/-- The clauses of `K ⊎ [d]`. -/
inductive Idx where
  | k
  | d
  deriving DecidableEq, Repr

/-- `K + [d]`. -/
def P : Idx → Clause Sym
  | .k => DropOut.K
  | .d => D

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem hK (i : Idx) :
    P i = DropOut.K ∨ ∀ b ∈ (P i).filterMap Item.literal?, b.symbol ≠ .c := by
  cases i
  · exact Or.inl rfl
  · exact Or.inr (by decide)

theorem not_mem_k {δ : Interaction Idx} (h : δ.Accepted P all .maximal) : Idx.k ∉ δ.instances :=
  DropOut.not_mem_of_eq_K hK h rfl

theorem requiredAt {δ : Interaction Idx} (hk : Idx.k ∉ δ.instances) :
    Interaction.RequiredAt (fun _ => 0) P all δ := by
  intro i hi k a hka _ _
  cases i
  · exact absurd hi hk
  · rcases k with _ | k <;> simp [P, D, const] at hka

/-- Every accepted interaction is `[d]` alone. -/
theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    δ.Isomorphic (Interaction.single .d) := by
  rcases h.admissible.single_or_pair _ (requiredAt (not_mem_k h)) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · cases i
    · exact absurd (List.mem_singleton_self _) (not_mem_k h)
    · exact ⟨Interaction.Iso.refl _⟩
  · exfalso
    cases i <;> cases j <;> simp [P, DropOut.K, D, pos, neg, const] at ha hb
    subst ha hb
    simp [lit_complementary_iff] at hab

/-- **One class**, `[d]` alone: `Ex(K ⊎ [d]) = [d]`. -/
def listing : Execution.Listing P all .maximal Unit where
  classes _ := Interaction.single .d
  accepted _ := Interaction.single_accepted fun k a hk _ => by
    rcases k with _ | k <;> simp [P, D, const] at hk
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), exhaustive δ h⟩

theorem resolvent : (Interaction.single Idx.d).resolvent P = D := by
  rw [Interaction.resolvent_eq_of_ground ground]
  rfl

end First

namespace Staged

/-- The explicit staged programme `[−e] + [d]`: `[−e]`, then one clause for the class of
`K ⊎ [d]`. -/
def Q : Unit ⊕ Unit → Clause Sym :=
  Sum.elim (fun _ => [neg .e]) (fun _ => D)

/-- The staged programme, `[−e]` next to the execution of `K + [d]`, corresponds to `Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P all .maximal))
      Q all .maximal :=
  First.listing.stagedCorrespondence (fun _ => [neg .e]) (fun _ => D)
    (fun _ => by
      show Clause.Variant ((Interaction.single First.Idx.d).resolvent First.P) D
      rw [First.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

theorem ground (i : Unit ⊕ Unit) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i <;> rfl

theorem noPartner {i : Unit ⊕ Unit} {k : Nat} {a : Literal Sym}
    (hk : (Q i)[k]? = some (.literal a)) : ¬ HasPartner Q a :=
  no_partner [lit .neg .e] (fun | .inl () => by decide | .inr () => by decide) (by decide) hk

/-- **Two classes**, `[−e]` alone and `[d]` alone. -/
def listing : Execution.Listing Q all .maximal (Unit ⊕ Unit) :=
  lonelyListing fun _ _ _ hk => noPartner hk

theorem accepted_e : (Interaction.single (Sum.inl () : Unit ⊕ Unit)).Accepted Q all .maximal :=
  listing.accepted (.inl ())

theorem accepted_d : (Interaction.single (Sum.inr () : Unit ⊕ Unit)).Accepted Q all .maximal :=
  listing.accepted (.inr ())

theorem resolvent_e : (Interaction.single (Sum.inl () : Unit ⊕ Unit)).resolvent Q = [neg .e] := by
  rw [Interaction.resolvent_eq_of_ground ground]
  rfl

theorem resolvent_d : (Interaction.single (Sum.inr () : Unit ⊕ Unit)).resolvent Q = D := by
  rw [Interaction.resolvent_eq_of_ground ground]
  rfl

theorem not_oneClass : ¬ Execution.OneClass Q all .maximal :=
  listing.not_oneClass (k := .inl ()) (k' := .inr ()) (by decide)

/-- The entries `[−e]` and `[d]` are not variants: `[d]` has no literal. -/
theorem not_oneResolvent : ¬ Execution.OneResolvent Q all .maximal := by
  rintro ⟨δ, -, hall⟩
  have h := (hall _ accepted_e).trans (hall _ accepted_d).symm
  rw [resolvent_e, resolvent_d] at h
  have hn := h.noLiteral fun x hx => by
    rw [D, List.mem_singleton] at hx
    subst hx
    rfl
  exact absurd (hn _ (List.mem_singleton_self _)) nofun

end Staged

namespace LeftD

/-- The explicit staged programme of `Ex([−e] ⊎ K) ⊎ [d]`: `[d]`, and no clause for the execution
of `[−e] + K`. -/
def Q : Unit ⊕ Empty → Clause Sym :=
  Sum.elim (fun _ => D) Empty.elim

/-- The staged programme, `[d]` next to the execution of `[−e] + K`, corresponds to `Q`. -/
noncomputable def staged :
    Correspondence
      (Staging.staged (fun _ : Unit => D) DropOut.Left.P (rep DropOut.Left.P all .maximal))
      Q all .maximal :=
  DropOut.Left.listing.stagedCorrespondence (fun _ => D) Empty.elim (fun e => e.elim) all .maximal

theorem ground (i : Unit ⊕ Empty) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i with
  | inl u => rfl
  | inr e => exact e.elim

theorem noPartner (i : Unit ⊕ Empty) (k : Nat) (a : Literal Sym)
    (hk : (Q i)[k]? = some (.literal a)) : ¬ HasPartner Q a := by
  rcases i with ⟨⟩ | e
  · rcases k with _ | k <;> simp [Q, D, const] at hk
  · exact e.elim

/-- **One class**, `[d]` alone. -/
def listing : Execution.Listing Q all .maximal (Unit ⊕ Empty) :=
  lonelyListing noPartner

theorem oneClass : Execution.OneClass Q all .maximal :=
  listing.oneClass (.inl ()) fun | .inl () => rfl | .inr e => e.elim

theorem resolvent : (Interaction.single (Sum.inl () : Unit ⊕ Empty)).resolvent Q = D := by
  rw [Interaction.resolvent_eq_of_ground ground]
  rfl

/-- Its one entry is `[d]`. -/
theorem resolventsAre : Execution.ResolventsAre Q all .maximal [D] :=
  listing.resolventsAre [D]
    (fun
      | .inl () => ⟨D, List.mem_singleton_self _, by
          show Clause.Variant ((Interaction.single (Sum.inl () : Unit ⊕ Empty)).resolvent Q) D
          rw [resolvent]
          exact Clause.Variant.refl _⟩
      | .inr e => e.elim)
    (fun r hr => ⟨.inl (), by
      rw [List.mem_singleton] at hr
      subst hr
      show Clause.Variant ((Interaction.single (Sum.inl () : Unit ⊕ Empty)).resolvent Q) D
      rw [resolvent]
      exact Clause.Variant.refl _⟩)

end LeftD

/-! ## The constellations -/

/-- `[d]`. -/
def ΦD : Unit → Star Sym :=
  constellation fun _ => D

theorem programme_ΦD : programme ΦD = fun _ => D :=
  programme_constellation _

theorem ground_ΦD : Ground ΦD := ground_constellation .nil fun _ _ => rfl

/-- Every colour is selected; its underlying symbols are all symbols. -/
theorem hS : underlyingSymbols (allColours (Symbol := Sym)) = all :=
  underlyingSymbols_allColours

/-- `(K ⊎ [d]) ⊎ [−e]` is the programme `Union.P`. -/
def kde :
    Correspondence (programme (union (union DropOut.ΦK ΦD) DropOut.Φe)) Union.P all .maximal :=
  Correspondence.reindex
    (fun | .inl (.inl ()) => .k | .inl (.inr ()) => .d | .inr () => .ne)
    (fun | .k => .inl (.inl ()) | .d => .inl (.inr ()) | .ne => .inr ())
    (fun | .inl (.inl ()) => rfl | .inl (.inr ()) => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl (.inl ()) => rfl | .inl (.inr ()) => rfl | .inr () => rfl)
    all .maximal

/-- `K ⊎ [d]` is the programme `First.P`. -/
def kd : Correspondence (programme (union DropOut.ΦK ΦD)) First.P all .maximal :=
  Correspondence.reindex (Sum.elim (fun _ => .k) (fun _ => .d))
    (fun | .k => .inl () | .d => .inr ())
    (fun | .inl () => rfl | .inr () => rfl)
    (fun i => by cases i <;> rfl)
    (fun | .inl () => rfl | .inr () => rfl)
    all .maximal

/-- `Ex(K ⊎ [d]) ⊎ [−e]` is the programme `Staged.Q`. -/
noncomputable def stagedRight :
    Correspondence (programme (union (ex (union DropOut.ΦK ΦD) allColours) DropOut.Φe))
      Staged.Q all .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl DropOut.programme_Φe hS all .maximal).trans
    ((stagedCorrespondence kd (fun _ : Unit => [neg .e]) all .maximal).trans Staged.staged)

/-- `[−e] ⊎ Ex(K ⊎ [d])` is the programme `Staged.Q`. -/
noncomputable def stagedLeft :
    Correspondence (programme (union DropOut.Φe (ex (union DropOut.ΦK ΦD) allColours)))
      Staged.Q all .maximal :=
  (unionExCorrespondence allColours_opClosed rfl DropOut.programme_Φe hS all .maximal).trans
    ((stagedCorrespondence kd (fun _ : Unit => [neg .e]) all .maximal).trans Staged.staged)

/-- `Ex([−e] ⊎ K) ⊎ [d]` is the programme `LeftD.Q`. -/
noncomputable def leftD :
    Correspondence (programme (union (ex (union DropOut.Φe DropOut.ΦK) allColours) ΦD))
      LeftD.Q all .maximal :=
  (exUnionCorrespondence allColours_opClosed rfl programme_ΦD hS all .maximal).trans
    ((stagedCorrespondence DropOut.eK (fun _ : Unit => D) all .maximal).trans LeftD.staged)

/-- `[−e] ⊎ K` has no class, in ES2022's execution. -/
theorem not_class (κ : Execution (union DropOut.Φe DropOut.ΦK) allColours) : False := by
  obtain ⟨δ, h⟩ : ∃ δ : Interaction (Unit ⊕ Unit),
      δ.Accepted (programme (union DropOut.Φe DropOut.ΦK)) (underlyingSymbols allColours)
        .maximal :=
    ⟨_, TranscendentalSyntax.Execution.rep_accepted _ _ _
      (Execution.toExecution allColours_opClosed κ)⟩
  rw [hS] at h
  exact DropOut.Left.not_accepted _ (DropOut.eK.accepted_toFun _ h)

/-! ## The tests -/

/-- The star of `(K ⊎ [d]) ⊎ [−e]` with an uncoloured ray, `[d]`. -/
def termsUnion : List ((Unit ⊕ Unit) ⊕ Unit) :=
  [.inl (.inr ())]

theorem listsTerms_union :
    ListsTerms (Sum.elim (programme (union DropOut.ΦK ΦD)) (programme DropOut.Φe)) termsUnion :=
  ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun
    | .inl (.inl ()) => fun h => absurd rfl h
    | .inl (.inr ()) => fun _ => List.mem_singleton_self _
    | .inr () => fun h => absurd rfl h⟩

/-- `(K ⊎ [d]) ⊥1 [−e]` holds in both readings: one class. -/
theorem orthogonal_one_union (r : Reading) :
    Orthogonal r .one allColours (union DropOut.ΦK ΦD) DropOut.Φe :=
  orthogonal_one_of_listing r allColours_opClosed hS kde Union.listing () fun _ => rfl

/-- `(K ⊎ [d]) ⊥R [−e]` holds in both readings: its one entry `[d]` is the roots. -/
theorem orthogonal_roots_union (r : Reading) :
    Orthogonal r .roots allColours (union DropOut.ΦK ΦD) DropOut.Φe := by
  cases r with
  | entries =>
    exact orthogonal_roots_entries_of allColours_opClosed hS kde Union.resolventsAre termsUnion
      listsTerms_union (Clause.Variant.refl _)
  | counts =>
    exact orthogonal_roots_counts_of allColours_opClosed hS kde
      (Union.listing.oneClass () fun _ => rfl) Union.resolventsAre termsUnion listsTerms_union
      (Clause.Variant.refl _)

/-- `Ex(K ⊎ [d]) ⊥1 [−e]` fails in both readings: two classes, `[−e]` and `[d]`. -/
theorem not_orthogonal_one_staged (r : Reading) :
    ¬ Orthogonal r .one allColours (ex (union DropOut.ΦK ΦD) allColours) DropOut.Φe :=
  not_orthogonal_one_of r allColours_opClosed hS stagedRight Staged.not_oneClass
    Staged.not_oneResolvent

/-- `Ex(K ⊎ [d]) ⊥R [−e]` fails in both readings. -/
theorem not_orthogonal_roots_staged (r : Reading) :
    ¬ Orthogonal r .roots allColours (ex (union DropOut.ΦK ΦD) allColours) DropOut.Φe :=
  fun h => not_orthogonal_one_staged r h.one_of_roots

/-- `[−e] ⊥R Ex(K ⊎ [d])` fails in both readings. -/
theorem not_orthogonal_roots_left (r : Reading) :
    ¬ Orthogonal r .roots allColours DropOut.Φe (ex (union DropOut.ΦK ΦD) allColours) :=
  fun h => not_orthogonal_one_of r allColours_opClosed hS stagedLeft Staged.not_oneClass
    Staged.not_oneResolvent h.one_of_roots

/-- The star of `Ex([−e] ⊎ K) ⊎ [d]` with an uncoloured ray, `[d]`. -/
def termsLeftD : List (Execution (union DropOut.Φe DropOut.ΦK) allColours ⊕ Unit) :=
  [.inr ()]

theorem listsTerms_leftD :
    ListsTerms (Sum.elim (programme (ex (union DropOut.Φe DropOut.ΦK) allColours))
      (programme ΦD)) termsLeftD :=
  ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun
    | .inl κ => (not_class κ).elim
    | .inr () => fun _ => List.mem_singleton_self _⟩

/-- `Ex([−e] ⊎ K) ⊥R [d]` holds in both readings: one class, `[d]`, the roots. -/
theorem orthogonal_roots_right (r : Reading) :
    Orthogonal r .roots allColours (ex (union DropOut.Φe DropOut.ΦK) allColours) ΦD := by
  cases r with
  | entries =>
    exact orthogonal_roots_entries_of allColours_opClosed hS leftD LeftD.resolventsAre
      termsLeftD listsTerms_leftD (Clause.Variant.refl _)
  | counts =>
    exact orthogonal_roots_counts_of allColours_opClosed hS leftD LeftD.oneClass
      LeftD.resolventsAre termsLeftD listsTerms_leftD (Clause.Variant.refl _)

/-! ## Premises -/

theorem noSharedVariables_union :
    NoSharedVariables (union DropOut.ΦK ΦD) DropOut.Φe allColours :=
  noSharedVariables_of_ground ((DropOut.ground_ΦK.union ground_ΦD).union DropOut.ground_Φe) _

theorem ground_triple (C : Colour Sym → Prop) :
    NoSharedVariables₃ DropOut.Φe DropOut.ΦK ΦD C :=
  noSharedVariables₃_of_ground (DropOut.ground_Φe.union (DropOut.ground_ΦK.union ground_ΦD)) C

/-- In `([−e], K, [d])`, the third party `[d]` links nothing: its ray is uncoloured. -/
theorem separated_D (C : Colour Sym → Prop) :
    Separated (union DropOut.Φe (union DropOut.ΦK ΦD)) C (Third 2) := by
  refine separated_of_isolated ?_
  rintro i ⟨⟨⟩, rfl⟩
  intro r hr i' r' hr'
  match i' with
  | .inl () => revert r r'; decide
  | .inr (.inl ()) => revert r r'; decide
  | .inr (.inr ()) => revert r r'; decide

/-! ## Lemmas 5.2 and 5.12 -/

/-- **ES2022's Lemma 5.2 fails for ⊥1** (F19), in both readings: `K ⊎ [d]` against `[−e]`. -/
theorem not_lemma52_one (r : Reading) : ¬ Lemma52.{0, 0} Sym r .one := fun h =>
  not_orthogonal_one_staged r
    ((h (Unit ⊕ Unit) Unit (union DropOut.ΦK ΦD) DropOut.Φe noSharedVariables_union).mp
      (orthogonal_one_union r))

/-- **ES2022's Lemma 5.2 fails for ⊥R** (F19), in both readings. -/
theorem not_lemma52_roots (r : Reading) : ¬ Lemma52.{0, 0} Sym r .roots := fun h =>
  not_orthogonal_roots_staged r
    ((h (Unit ⊕ Unit) Unit (union DropOut.ΦK ΦD) DropOut.Φe noSharedVariables_union).mp
      (orthogonal_roots_union r))

/-- **ES2022's Lemma 5.12 fails for ⊥1** (F20), in both readings, through `{[−e]}^⊥`. -/
theorem not_lemma512_one (r : Reading) : ¬ Lemma512.{0, 0} Sym r .one :=
  not_lemma512 (Φ := union DropOut.ΦK ΦD) (Φ' := DropOut.Φe) fun h =>
    not_orthogonal_one_staged r (h.mp (orthogonal_one_union r))

/-- **ES2022's Lemma 5.12 fails for ⊥R** (F20), in both readings, through `{[−e]}^⊥`. -/
theorem not_lemma512_roots (r : Reading) : ¬ Lemma512.{0, 0} Sym r .roots :=
  not_lemma512 (Φ := union DropOut.ΦK ΦD) (Φ' := DropOut.Φe) fun h =>
    not_orthogonal_roots_staged r (h.mp (orthogonal_roots_union r))

/-! ## Theorem 5.21 and §69.44 -/

/-- **ES2022's Theorem 5.21 fails for ⊥R** (F23), in both readings, with `([−e], K, [d])`, for
selections closed under `op`. -/
theorem not_theorem521_roots (r : Reading) : ¬ Theorem521.{0, 0} Sym .opClosed r .roots :=
  fun h => not_orthogonal_roots_left r
    ((h Unit Unit Unit DropOut.Φe DropOut.ΦK ΦD allColours allColours_opClosed
      (ground_triple _)).mpr (orthogonal_roots_right r))

/-- **The thesis's §69.44 fails for ⊥R** (F23), in both readings, with `([−e], K, [d])`, whose
third party links nothing. -/
theorem not_theorem6944_roots (r : Reading) : ¬ Theorem6944.{0, 0} Sym .opClosed r .roots :=
  fun h => not_orthogonal_roots_left r
    ((h Unit Unit Unit DropOut.Φe DropOut.ΦK ΦD allColours allColours_opClosed
      (noSharedRays₃_of_separated 2 (separated_D _))).mpr (orthogonal_roots_right r))

/-! ## ⊥R with the roots as printed -/

/-- `(K ⊎ [d]) ⊥R [−e]` holds in both readings with the roots as printed. -/
theorem orthogonal_printedRoots_union (r : Reading) :
    Orthogonal r .printedRoots allColours (union DropOut.ΦK ΦD) DropOut.Φe :=
  (orthogonal_printedRoots_iff_roots (DropOut.ground_ΦK.union ground_ΦD).groundTerms
    DropOut.ground_Φe.groundTerms).mpr (orthogonal_roots_union r)

/-- `Ex(K ⊎ [d]) ⊥R [−e]` fails in both readings with the roots as printed. -/
theorem not_orthogonal_printedRoots_staged (r : Reading) :
    ¬ Orthogonal r .printedRoots allColours (ex (union DropOut.ΦK ΦD) allColours) DropOut.Φe :=
  fun h => not_orthogonal_roots_staged r
    ((orthogonal_printedRoots_iff_roots
      (groundTerms_ex (DropOut.ground_ΦK.union ground_ΦD).groundTerms allColours)
      DropOut.ground_Φe.groundTerms).mp h)

/-- `[−e] ⊥R Ex(K ⊎ [d])` fails in both readings with the roots as printed. -/
theorem not_orthogonal_printedRoots_left (r : Reading) :
    ¬ Orthogonal r .printedRoots allColours DropOut.Φe (ex (union DropOut.ΦK ΦD) allColours) :=
  fun h => not_orthogonal_roots_left r
    ((orthogonal_printedRoots_iff_roots DropOut.ground_Φe.groundTerms
      (groundTerms_ex (DropOut.ground_ΦK.union ground_ΦD).groundTerms allColours)).mp h)

/-- `Ex([−e] ⊎ K) ⊥R [d]` holds in both readings with the roots as printed. -/
theorem orthogonal_printedRoots_right (r : Reading) :
    Orthogonal r .printedRoots allColours (ex (union DropOut.Φe DropOut.ΦK) allColours) ΦD :=
  (orthogonal_printedRoots_iff_roots
    (groundTerms_ex (DropOut.ground_Φe.union DropOut.ground_ΦK).groundTerms allColours)
    ground_ΦD.groundTerms).mpr (orthogonal_roots_right r)

/-- **ES2022's Lemma 5.2 fails for ⊥R as printed**, in both readings. -/
theorem not_lemma52_printedRoots (r : Reading) : ¬ Lemma52.{0, 0} Sym r .printedRoots := fun h =>
  not_orthogonal_printedRoots_staged r
    ((h (Unit ⊕ Unit) Unit (union DropOut.ΦK ΦD) DropOut.Φe noSharedVariables_union).mp
      (orthogonal_printedRoots_union r))

/-- **ES2022's Lemma 5.12 fails for ⊥R as printed**, in both readings, through `{[−e]}^⊥`. -/
theorem not_lemma512_printedRoots (r : Reading) : ¬ Lemma512.{0, 0} Sym r .printedRoots :=
  not_lemma512 (Φ := union DropOut.ΦK ΦD) (Φ' := DropOut.Φe) fun h =>
    not_orthogonal_printedRoots_staged r (h.mp (orthogonal_printedRoots_union r))

/-- **ES2022's Theorem 5.21 fails for ⊥R as printed**, in both readings, with `([−e], K, [d])`, for
selections closed under `op`. -/
theorem not_theorem521_printedRoots (r : Reading) :
    ¬ Theorem521.{0, 0} Sym .opClosed r .printedRoots :=
  fun h => not_orthogonal_printedRoots_left r
    ((h Unit Unit Unit DropOut.Φe DropOut.ΦK ΦD allColours allColours_opClosed
      (ground_triple _)).mpr (orthogonal_printedRoots_right r))

/-- **The thesis's §69.44 fails for ⊥R as printed**, in both readings, with `([−e], K, [d])`. -/
theorem not_theorem6944_printedRoots (r : Reading) :
    ¬ Theorem6944.{0, 0} Sym .opClosed r .printedRoots :=
  fun h => not_orthogonal_printedRoots_left r
    ((h Unit Unit Unit DropOut.Φe DropOut.ΦK ΦD allColours allColours_opClosed
      (noSharedRays₃_of_separated 2 (separated_D _))).mpr (orthogonal_printedRoots_right r))

end DropOutUncoloured

end ES2022

end TranscendentalSyntax
