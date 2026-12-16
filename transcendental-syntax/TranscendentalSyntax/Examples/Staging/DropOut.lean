import TranscendentalSyntax.Examples.Staging.Consumption
import TranscendentalSyntax.Execution.Stuck

/-!
# Drop-out: the triple ℬ

Every symbol is selected, and the completion is structural maximality. A literal can lose its
partners when the clauses that carry them produce no class of the first stage.

Take `K = [−c, +c, +c, +e]`, which is stuck (`Execution/Stuck.lean`): it is the only clause with a
literal of symbol `c`, and it has two `+c` for one `−c`, so it occurs in no accepted interaction
(`DropOut.Union.not_mem_k`, `DropOut.First.not_mem_k`, `DropOut.Left.not_mem_k`). With
`G = [+b, +b']` as in the triple 𝒜, take the right bracketing of `ℬ = ([−e], K, G)`: `Ψ = K + G`
executes first and `Ψ' = [−e]` is kept.

* The union `[−e] + K + G` has one class, `G` alone (`DropOut.Union.listing`): the only partner of
  `−e` is the `+e` of `K`, so an accepted interaction with an instance of `[−e]` would need one of
  `K`.
* `K + G` executes first to one class, `G` alone (`DropOut.First.listing`). The staged programme
  corresponds to the explicit programme `[−e] + G` (`DropOut.Staged.staged`), whose literals have no
  partner: it has two classes, `[−e]` alone and `G` alone (`DropOut.Staged.listing`).
* So the direct and the staged execution differ on sets: `[−e]` is a resolvent of the staged
  execution and of no class of the direct one (`DropOut.not_sameResolvents`). The direct
  programme of `Staging/Staging.lean` is the union up to the order of its clauses
  (`DropOut.direct`).
* The left bracketing executes `[−e] + K` first. It has no class (`DropOut.Left.not_accepted`), so
  the staged programme corresponds to `G` alone (`DropOut.LeftStaged.staged`), with one class
  (`DropOut.LeftStaged.listing`). The two bracketings differ on sets, and associativity fails
  (`DropOut.bracketings_differ`).

Equal on sets is `Execution.SameResolvents`, a reading of `Execution/Readings.lean`.

Sources. The paper's Example 3.5(2) (`ex:eligibility`, drop-out): "`Ψ = K ⊎ G` and `Ψ' = [−e]`.
By Lemma 3.3, `K` lies in no class, so `Ex(Ψ) = G` and `S = {[−e], G}`. In the union, the only
partner of `−e` is the `+e` of `K` […]. So no class contains `[−e]`, and `U = {G}`." It is the
third row of Table `tab:irredundance` (Proposition `prop:irredundance`, (L2) fails by drop-out),
and the triple `ℬ` is item F10. Lemma 3.3 (`lem:stuck`, item F35) is
`Interaction.stuckClause_not_mem_instances_maximal`. The paper's nullary colours are literals here,
whose argument is the constant `nil`.
-/

namespace TranscendentalSyntax

namespace Examples

open Interaction Execution

namespace DropOut

/-- `K = [−c, +c, +c, +e]`. -/
def K : Clause Sym :=
  [neg .c, pos .c, pos .c, pos .e]

/-- `K` is the paper's stuck clause. -/
theorem K_eq : K = stuckClause Sym.c Sym.e (.symbol .nil) (.symbol .nil) :=
  rfl

/-- Every literal of the programmes of the triple. -/
def lits : List (Literal Sym) :=
  [lit .neg .e, lit .neg .c, lit .pos .c, lit .pos .e, lit .pos .b, lit .pos .b']

/-- In a programme whose clauses are `[−e]`, `K` and `G`, only `K` has a literal of symbol `c`. -/
theorem only_k {ι : Type} {P : ι → Clause Sym} (hP : ∀ i, P i = [neg .e] ∨ P i = K ∨
    P i = TripleA.G) (i : ι) (k : Nat) (b : Literal Sym) (hk : (P i)[k]? = some (.literal b))
    (hb : b.symbol = .c) : P i = stuckClause Sym.c Sym.e (.symbol .nil) (.symbol .nil) := by
  rcases hP i with h | h | h <;> rw [h] at hk ⊢
  · rcases k with _ | k <;> simp [neg] at hk
    subst hk
    simp [lit] at hb
  · rfl
  · rcases k with _ | _ | k <;> simp [TripleA.G, pos] at hk <;> subst hk <;> simp [lit] at hb

namespace Union

/-- `[−e] + K + G`. -/
inductive Idx where
  | ne
  | k
  | g
  deriving DecidableEq, Repr

/-- The union of the triple. -/
def P : Idx → Clause Sym
  | .ne => [neg .e]
  | .k => K
  | .g => TripleA.G

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem mem_lits (i : Idx) : ∀ b ∈ (P i).filterMap Item.literal?, b ∈ lits := by
  cases i <;> decide

theorem noPartner_G {k : Nat} {a : Literal Sym} (hk : TripleA.G[k]? = some (.literal a)) :
    ¬ HasPartner P a := by
  rcases k with _ | _ | k <;> simp [TripleA.G, pos] at hk <;> subst hk <;>
    exact not_hasPartner lits mem_lits (by decide)

/-- **`K` is stuck** (Lemma 3.3): no accepted interaction has an instance of it. -/
theorem not_mem_k {δ : Interaction Idx} (h : δ.Accepted P all .maximal) : Idx.k ∉ δ.instances :=
  fun hk => stuckClause_not_mem_instances_maximal (by decide) trivial
    (only_k fun i => by cases i <;> simp [P]) h.admissible h.complete _ hk rfl

theorem linkableAt {δ : Interaction Idx} (hk : Idx.k ∉ δ.instances) :
    LinkableAt (fun _ => 0) P all δ := by
  intro i hi k a hka _ hpart
  cases i
  · rcases k with _ | k
    · rfl
    · simp [P] at hka
  · exact absurd hi hk
  · exact absurd hpart (noPartner_G hka)

/-- Every accepted interaction is `G` alone. -/
theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    δ.Isomorphic (single .g) := by
  rcases h.admissible.single_or_pair _ (linkableAt (not_mem_k h)) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · cases i
    · exact absurd h (single_not_accepted (k := 0) rfl (requires_lit (s := .e) (by decide)
        (j := Idx.k) (k := 3) rfl))
    · exact absurd (List.mem_singleton_self _) (not_mem_k h)
    · exact ⟨Iso.refl _⟩
  · exfalso
    cases i <;> cases j <;> simp [P, K, TripleA.G, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab

/-- **One class**, `G` alone. -/
def listing : Listing P all .maximal Unit where
  classes _ := single .g
  accepted _ := single_accepted fun _ _ hk hreq => noPartner_G hk hreq.2
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), exhaustive δ h⟩

theorem resolvent : (single Idx.g).resolvent P = TripleA.G := by
  rw [resolvent_eq_of_ground ground]
  rfl

end Union

namespace First

/-- `Ψ = K + G`. -/
inductive Idx where
  | k
  | g
  deriving DecidableEq, Repr

/-- The programme executed first. -/
def P : Idx → Clause Sym
  | .k => K
  | .g => TripleA.G

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (P i).subst ρ = P i := by
  cases i <;> rfl

theorem mem_lits (i : Idx) : ∀ b ∈ (P i).filterMap Item.literal?, b ∈ lits := by
  cases i <;> decide

theorem noPartner_G {k : Nat} {a : Literal Sym} (hk : TripleA.G[k]? = some (.literal a)) :
    ¬ HasPartner P a := by
  rcases k with _ | _ | k <;> simp [TripleA.G, pos] at hk <;> subst hk <;>
    exact not_hasPartner lits mem_lits (by decide)

/-- **`K` is stuck** (Lemma 3.3): no accepted interaction has an instance of it. -/
theorem not_mem_k {δ : Interaction Idx} (h : δ.Accepted P all .maximal) : Idx.k ∉ δ.instances :=
  fun hk => stuckClause_not_mem_instances_maximal (by decide) trivial
    (only_k fun i => by cases i <;> simp [P]) h.admissible h.complete _ hk rfl

theorem linkableAt {δ : Interaction Idx} (hk : Idx.k ∉ δ.instances) :
    LinkableAt (fun _ => 0) P all δ := by
  intro i hi k a hka _ hpart
  cases i
  · exact absurd hi hk
  · exact absurd hpart (noPartner_G hka)

/-- Every accepted interaction is `G` alone. -/
theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted P all .maximal) :
    δ.Isomorphic (single .g) := by
  rcases h.admissible.single_or_pair _ (linkableAt (not_mem_k h)) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · cases i
    · exact absurd (List.mem_singleton_self _) (not_mem_k h)
    · exact ⟨Iso.refl _⟩
  · exfalso
    cases i <;> cases j <;> simp [P, K, TripleA.G, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab

/-- **One class**, `G` alone. -/
def listing : Listing P all .maximal Unit where
  classes _ := single .g
  accepted _ := single_accepted fun _ _ hk hreq => noPartner_G hk hreq.2
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), exhaustive δ h⟩

theorem resolvent : (single Idx.g).resolvent P = TripleA.G := by
  rw [resolvent_eq_of_ground ground]
  rfl

end First

namespace Staged

/-- The explicit staged programme `[−e] + G`: `Ψ' = [−e]`, then one clause for the class of `Ψ`. -/
def Q : Unit ⊕ Unit → Clause Sym :=
  Sum.elim (fun _ => [neg .e]) (fun _ => TripleA.G)

/-- The staged programme, `[−e]` next to the execution of `K + G`, corresponds to `Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P all .maximal))
      Q all .maximal :=
  First.listing.stagedCorrespondence (fun _ => [neg .e]) (fun _ => TripleA.G)
    (fun _ => by
      show Clause.Variant ((single First.Idx.g).resolvent First.P) TripleA.G
      rw [First.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

theorem ground (i : Unit ⊕ Unit) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i <;> rfl

theorem noPartner {i : Unit ⊕ Unit} {k : Nat} {a : Literal Sym}
    (hk : (Q i)[k]? = some (.literal a)) : ¬ HasPartner Q a :=
  no_partner [lit .neg .e, lit .pos .b, lit .pos .b']
    (fun i => by
      cases i with
      | inl u =>
        cases u
        decide
      | inr u =>
        cases u
        decide)
    (by decide) hk

/-- The two classes: each clause alone. -/
inductive Cls where
  | lone
  | inert
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction (Unit ⊕ Unit)
  | .lone => single (.inl ())
  | .inert => single (.inr ())

/-- Their resolvents. -/
def res : Cls → Clause Sym
  | .lone => [neg .e]
  | .inert => TripleA.G

theorem accepted (k : Cls) : (classes k).Accepted Q all .maximal := by
  cases k <;> exact single_accepted fun _ _ hk hreq => noPartner hk hreq.2

theorem exhaustive (δ : Interaction (Unit ⊕ Unit)) (h : δ.Accepted Q all .maximal) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair (fun _ => 0)
      (linkableAt_of_no_partner _ fun _ _ _ hk => noPartner hk) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · cases i with
    | inl u => exact ⟨.lone, ⟨Iso.refl _⟩⟩
    | inr u => exact ⟨.inert, ⟨Iso.refl _⟩⟩
  · exact absurd ⟨j, _, b, hb, hab⟩ (noPartner ha)

theorem distinct (k k' : Cls) (h : (classes k).Isomorphic (classes k')) : k = k' := by
  cases k <;> cases k' <;>
    first
    | rfl
    | (have h' := single_isomorphic_single h; cases h')

/-- **Two classes**, `[−e]` alone and `G` alone. -/
def listing : Listing Q all .maximal Cls :=
  ⟨classes, accepted, distinct, exhaustive⟩

theorem resolvent (k : Cls) : (classes k).resolvent Q = res k := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

end Staged

/-- The direct programme, `[−e]` next to `K + G`, is the union, up to the order of its clauses. -/
def direct :
    Correspondence (Staging.direct (fun _ : Unit => [neg .e]) First.P) Union.P all .maximal :=
  Correspondence.reindex
    (fun | .inl () => .ne | .inr .k => .k | .inr .g => .g)
    (fun | .ne => .inl () | .k => .inr .k | .g => .inr .g)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    (fun i => by cases i <;> rfl)
    (fun i => by
      cases i with
      | inl u => rfl
      | inr i => cases i <;> rfl)
    all .maximal

/-- **Different on sets**: `[−e]` is a resolvent of the staged execution, and no class of the direct
execution has a variant of it. -/
theorem not_sameResolvents :
    ¬ SameResolvents
      (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P all .maximal)) all .maximal
      (Staging.direct (fun _ : Unit => [neg .e]) First.P) all .maximal := by
  intro h
  obtain ⟨h, -⟩ := sameResolvents_iff.1 (h.trans direct.sameResolvents)
  obtain ⟨δ, hδ, hv⟩ := h _ ((Staged.listing.transfer Staged.staged).accepted .lone)
  have h₁ := Staged.listing.resolvent_transfer Staged.staged .lone
  rw [show Staged.listing.classes .lone = Staged.classes .lone from rfl,
    Staged.resolvent] at h₁
  have h₂ := (Union.exhaustive δ hδ).elim fun e => e.resolvent_variant Union.P
  rw [Union.resolvent] at h₂
  have hlen := (h₁.symm.trans (hv.trans h₂)).length_eq
  simp [Staged.res, TripleA.G] at hlen

/-! ### The left bracketing of `ℬ`: `[−e] + K` first, then `G` -/

namespace Left

/-- `[−e] + K`. -/
inductive Idx where
  | ne
  | k
  deriving DecidableEq, Repr

/-- The programme executed first in the left bracketing. -/
def P : Idx → Clause Sym
  | .ne => [neg .e]
  | .k => K

/-- **`K` is stuck** (Lemma 3.3): no accepted interaction has an instance of it. -/
theorem not_mem_k {δ : Interaction Idx} (h : δ.Accepted P all .maximal) : Idx.k ∉ δ.instances :=
  fun hk => stuckClause_not_mem_instances_maximal (by decide) trivial
    (only_k fun i => by cases i <;> simp [P]) h.admissible h.complete _ hk rfl

theorem linkableAt {δ : Interaction Idx} (hk : Idx.k ∉ δ.instances) :
    LinkableAt (fun _ => 0) P all δ := by
  intro i hi k a hka _ _
  cases i
  · rcases k with _ | k
    · rfl
    · simp [P] at hka
  · exact absurd hi hk

/-- **No class**: `[−e]` needs the `+e` of `K`, which is stuck. -/
theorem not_accepted (δ : Interaction Idx) : ¬ δ.Accepted P all .maximal := by
  intro h
  rcases h.admissible.single_or_pair _ (linkableAt (not_mem_k h)) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, -, ha, hb, -, hab⟩
  · cases i
    · exact single_not_accepted (k := 0) rfl (requires_lit (s := .e) (by decide)
        (j := Idx.k) (k := 3) rfl) h
    · exact not_mem_k h (List.mem_singleton_self _)
  · cases i <;> cases j <;> simp [P, K, pos, neg] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab

/-- The execution of `[−e] + K` has no class. -/
def listing : Listing P all .maximal Empty where
  classes e := e.elim
  accepted e := e.elim
  distinct e := e.elim
  exhaustive δ h := absurd h (not_accepted δ)

end Left

namespace LeftStaged

/-- The explicit staged programme of the left bracketing: `G`, and no clause for the execution of
`[−e] + K`. -/
def Q : Unit ⊕ Empty → Clause Sym :=
  Sum.elim (fun _ => TripleA.G) Empty.elim

/-- The staged programme of the left bracketing, `G` next to the execution of `[−e] + K`,
corresponds to `Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged (fun _ : Unit => TripleA.G) Left.P (rep Left.P all .maximal))
      Q all .maximal :=
  Left.listing.stagedCorrespondence (fun _ => TripleA.G) Empty.elim (fun e => e.elim) all .maximal

theorem ground (i : Unit ⊕ Empty) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i with
  | inl u => rfl
  | inr e => exact e.elim

theorem noPartner (i : Unit ⊕ Empty) (k : Nat) (a : Literal Sym)
    (hk : (Q i)[k]? = some (.literal a)) : ¬ HasPartner Q a :=
  no_partner [lit .pos .b, lit .pos .b']
    (fun i => by
      cases i with
      | inl u =>
        cases u
        decide
      | inr e => exact e.elim)
    (by decide) hk

/-- **One class**, `G` alone. -/
def listing : Listing Q all .maximal (Unit ⊕ Empty) :=
  lonelyListing noPartner

theorem resolvent : (single (Sum.inl () : Unit ⊕ Empty)).resolvent Q = TripleA.G := by
  rw [resolvent_eq_of_ground ground]
  rfl

end LeftStaged

/-- **Associativity fails**: `[−e]` is a resolvent of the right bracketing of `ℬ`, and the left
bracketing has the resolvent `G` only. -/
theorem bracketings_differ :
    ¬ SameResolvents
      (Staging.staged (fun _ : Unit => [neg .e]) First.P (rep First.P all .maximal)) all .maximal
      (Staging.staged (fun _ : Unit => TripleA.G) Left.P (rep Left.P all .maximal)) all
      .maximal := by
  intro h
  obtain ⟨h, -⟩ := sameResolvents_iff.1 h
  obtain ⟨δ, hδ, hv⟩ := h _ ((Staged.listing.transfer Staged.staged).accepted .lone)
  have h₁ := Staged.listing.resolvent_transfer Staged.staged .lone
  rw [show Staged.listing.classes .lone = Staged.classes .lone from rfl,
    Staged.resolvent] at h₁
  obtain ⟨k, ⟨e⟩⟩ := (LeftStaged.listing.transfer LeftStaged.staged).exhaustive δ hδ
  have h₂ := (e.resolvent_variant _).trans
    (LeftStaged.listing.resolvent_transfer LeftStaged.staged k)
  rcases k with ⟨⟩ | k
  · rw [show LeftStaged.listing.classes (.inl ()) = single (.inl ()) from rfl,
      LeftStaged.resolvent] at h₂
    have hlen := (h₁.symm.trans (hv.trans h₂)).length_eq
    simp [Staged.res, TripleA.G] at hlen
  · exact k.elim

end DropOut

end Examples

end TranscendentalSyntax
