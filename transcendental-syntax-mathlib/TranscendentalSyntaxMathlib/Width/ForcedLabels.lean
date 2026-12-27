import TranscendentalSyntaxMathlib.Width.SiteGraphs

/-!
# Forced labels

Lemma A.29, "Forced labels" (RES-114), of Paper IV (Resources) at main 2318641a, Appendix A.6
("Forced labels"): a matching `Γ` is solvable exactly when no site has two different labels
forced at it and the sites at which a label is forced have bounded depth; if so, and these depths
are at most `n`, then `Γ` has a ground unifier under which every argument on `R` has height at
most `n + 1`. The site graph is in `Width/SiteGraphs.lean`.

* **Only if** (`ForcedAt.eq_of_solves`, `exists_forced_depth_le`): under a unifier `θ`, a move
  keeps the value `t_r^γ[θ]|_ω` of a site (`siteValue_eq_of_move`), and a labelled site has a value
  with its label. So a label forced at a site is the label of its value, and the site lies no
  deeper than the height of its argument under `θ`.
* **If** (`exists_unifier_of_forced`, `exists_ground_unifier_of_forced`): the term of the forced
  labels `t̄_{γ, r}` (`forcedTerm`) is built from the root down: a pair where `pair` is forced, the
  symbol where a symbol is forced, and `nil` where no label is. Each variable takes the term of
  the forced labels at one of its places, the same at all of them (`forcedSubst_eq`). Then
  `t_r^γ[σ] = t̄_{γ, r}`, by induction on the argument (`subst_forcedSubst`), and linked
  occurrences have one `t̄`, as link moves join their sites.
* **Lemma A.29** (`solvable_iff_forced`, `exists_ground_unifier_of_forced`), with the sites on
  `R`; and a variant with the sites at every position (`solvable_iff_forced_everywhere`,
  `exists_ground_unifier_of_forced_everywhere`).

**Readings.** The paper takes a ground unifier for the "only if"; any unifier will do here. The
paper's `nil` is any term `e` here: `σ` is a unifier for every `e`, ground when `e` is ground, and
within height `n + 1` when `e` has height `0`. A symbol `c` gives the paper's statement, and the
variable `0` gives the "if" of the equivalence with no symbol at hand. The sites lie at the
positions on `R`, as in Section 7 of the paper. In the variant, the sites for the predicate true
lie at every position, and the height bound covers every argument.

**Addresses** are read from the place up to the root, as in `Width/Rounds.lean`.

Uses, from the core: `Interaction` with `literal`, `argument`, `equations` and `occurrences`,
`Interaction.argument_eq_some`, `Interaction.solves_equations_iff`,
`Interaction.mem_occurrences_iff`, `Interaction.literal_eq_some`, `slot`, `Solves`,
`Term.Absent`, `Term.rename`, `Term.subst`, `Term.subst_pair`, `Term.subst_symbol`,
`Term.subst_var`, `height`. From this package: `Width/SiteGraphs.lean` (`SiteLabel`,
`labelOf`, `labelOf_subst`, `LabelledSite`, `SiteMove`, `ForcedAt`, `SiteMove.symm`,
`LabelledSite.forcedAt`, `ForcedAt.of_move`, `IsMatching.mono`), `Width/Rounds.lean` (`Address`,
`subtermAt`, `child?`, `length_add_height_le`), `Width/AddressAutomaton.lean`
(`subtermAt_append`, `subtermAt_subst`), `Width/PrunedUnifiers.lean` (`VarPlaceOn`) and
`Width/Matchings.lean` (`IsMatching`). From Mathlib: `Finset.sup`, `Finset.le_sup`,
`List.mem_toFinset`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v

variable {ι : Type u} {Symbol : Type v}

/-! ## Only if: the values of the sites under a unifier -/

section Values

variable (P : ι → Clause Symbol) (Γ : TranscendentalSyntax.Interaction ι)

/-- **The value of a site** under `θ` (proof of Lemma A.29): the subterm, at its address, of the
argument of its occurrence renamed by its instance and substituted by `θ`, when it exists. -/
def siteValue (θ : Nat → Term Symbol) (s : Occurrence × Address) : Option (Term Symbol) :=
  (Γ.argument P s.1).bind fun t => subtermAt (t.subst θ) s.2

variable {P Γ} {R : Symbol → Prop} {θ : Nat → Term Symbol} {s s' : Occurrence × Address}
  {ℓ : SiteLabel Symbol}

/-- Below a place of a variable, the value of a site is a subterm of the value of the variable. -/
theorem siteValue_of_varPlaceOn {x : Nat} {t : Occurrence × Address} (ht : VarPlaceOn P R Γ x t)
    (ζ : Address) : siteValue P Γ θ (t.1, ζ ++ t.2) = subtermAt (θ x) ζ := by
  obtain ⟨o, ω⟩ := t
  obtain ⟨a, ha, -, hx⟩ := ht
  change Γ.literal P o = some a at ha
  change subtermAt (a.arg.rename (slot o.inst)) ω = some (.var x) at hx
  have harg : Γ.argument P o = some (a.arg.rename (slot o.inst)) :=
    Interaction.argument_eq_some.mpr ⟨a, ha, rfl⟩
  simp only [siteValue, harg, Option.bind_some, subtermAt_append, subtermAt_subst θ hx,
    Term.subst_var]

/-- **A move keeps the value of a site** under a unifier of a matching (proof of Lemma A.29): a
link joins two arguments with one value, and a sharing move joins two places of one variable. -/
theorem siteValue_eq_of_move (hΓ : IsMatching P R Γ) (hθ : Solves (Γ.equations P) θ)
    (h : SiteMove P R Γ s s') : siteValue P Γ θ s = siteValue P Γ θ s' := by
  cases h with
  | @link o o' ω hl =>
    have key : ∀ {o o' : Occurrence}, (o, o') ∈ Γ.links →
        siteValue P Γ θ (o, ω) = siteValue P Γ θ (o', ω) := by
      intro o o' hl
      obtain ⟨a, b, ha, hb, -, -⟩ := hΓ.partners _ hl
      have hs : Γ.argument P o = some (a.arg.rename (slot o.inst)) :=
        Interaction.argument_eq_some.mpr ⟨a, ha, rfl⟩
      have ht : Γ.argument P o' = some (b.arg.rename (slot o'.inst)) :=
        Interaction.argument_eq_some.mpr ⟨b, hb, rfl⟩
      have he := Interaction.solves_equations_iff.mp hθ _ hl _ _ hs ht
      simp only [siteValue, hs, ht, Option.bind_some, he]
    rcases hl with hl | hl
    · exact key hl
    · exact (key hl).symm
  | share ζ hs hs' _ =>
    rw [siteValue_of_varPlaceOn hs, siteValue_of_varPlaceOn hs']

/-- A labelled site has a value with its label. -/
theorem LabelledSite.exists_siteValue (h : LabelledSite P R Γ s ℓ) :
    ∃ v, siteValue P Γ θ s = some v ∧ labelOf v = some ℓ := by
  obtain ⟨o, ω⟩ := s
  obtain ⟨u, ⟨a, ha, -, hu⟩, hl⟩ := h
  change Γ.literal P o = some a at ha
  change subtermAt (a.arg.rename (slot o.inst)) ω = some u at hu
  have harg : Γ.argument P o = some (a.arg.rename (slot o.inst)) :=
    Interaction.argument_eq_some.mpr ⟨a, ha, rfl⟩
  refine ⟨u.subst θ, ?_, labelOf_subst θ hl⟩
  simp only [siteValue, harg, Option.bind_some]
  exact subtermAt_subst θ hu

/-- **A forced label is the label of the value** of the site under a unifier of a matching. -/
theorem ForcedAt.exists_siteValue (hΓ : IsMatching P R Γ) (hθ : Solves (Γ.equations P) θ)
    (h : ForcedAt P R Γ s ℓ) : ∃ v, siteValue P Γ θ s = some v ∧ labelOf v = some ℓ := by
  obtain ⟨s₀, h₀, hp⟩ := h
  induction hp with
  | refl => exact h₀.exists_siteValue
  | tail _ hm ih => rwa [← siteValue_eq_of_move hΓ hθ hm]

/-- **Lemma A.29, only if, one label**: under a unifier of a matching, no site has two different
labels forced at it. -/
theorem ForcedAt.eq_of_solves (hΓ : IsMatching P R Γ) (hθ : Solves (Γ.equations P) θ)
    {ℓ' : SiteLabel Symbol} (h : ForcedAt P R Γ s ℓ) (h' : ForcedAt P R Γ s ℓ') : ℓ = ℓ' := by
  obtain ⟨v, hv, hl⟩ := h.exists_siteValue hΓ hθ
  obtain ⟨v', hv', hl'⟩ := h'.exists_siteValue hΓ hθ
  rw [hv] at hv'
  cases hv'
  rw [hl] at hl'
  exact Option.some.inj hl'

/-- Under a unifier of a matching, a site with a forced label lies no deeper than the height of
the argument of its occurrence, substituted. -/
theorem ForcedAt.length_le (hΓ : IsMatching P R Γ) (hθ : Solves (Γ.equations P) θ)
    (h : ForcedAt P R Γ s ℓ) :
    ∃ t, Γ.argument P s.1 = some t ∧ s.2.length ≤ height (t.subst θ) := by
  obtain ⟨v, hv, -⟩ := h.exists_siteValue hΓ hθ
  obtain ⟨t, ht, hv⟩ := Option.bind_eq_some_iff.mp hv
  exact ⟨t, ht, le_trans (Nat.le_add_right _ _) (length_add_height_le hv)⟩

/-- **Lemma A.29, only if, bounded depths**: under a unifier of a matching, the sites with a
forced label have bounded depth, at most the largest height of an argument under the unifier. -/
theorem exists_forced_depth_le (hΓ : IsMatching P R Γ) (hθ : Solves (Γ.equations P) θ) :
    ∃ n, ∀ s ℓ, ForcedAt P R Γ s ℓ → s.2.length ≤ n := by
  classical
  refine ⟨(Γ.occurrences P).toFinset.sup fun o =>
    ((Γ.argument P o).map fun t => height (t.subst θ)).getD 0, fun s ℓ h => ?_⟩
  obtain ⟨t, ht, hle⟩ := h.length_le hΓ hθ
  have hmem : s.1 ∈ (Γ.occurrences P).toFinset := by
    obtain ⟨a, ha, -⟩ := Interaction.argument_eq_some.mp ht
    exact List.mem_toFinset.mpr
      (Interaction.mem_occurrences_iff.mpr ⟨_, Interaction.literal_eq_some.mp ha⟩)
  have hsup := Finset.le_sup
    (f := fun o => ((Γ.argument P o).map fun t => height (t.subst θ)).getD 0) hmem
  simp only [ht, Option.map_some, Option.getD_some] at hsup
  exact hle.trans hsup

end Values

/-! ## If: the unifier of the forced labels -/

section Construction

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (Γ : TranscendentalSyntax.Interaction ι)

open Classical in
/-- **The label forced at a site**, when a label is. -/
noncomputable def forcedLabel (s : Occurrence × Address) : Option (SiteLabel Symbol) :=
  if h : ∃ ℓ, ForcedAt P R Γ s ℓ then some h.choose else none

/-- **The term built from labels** `f`, from the address `ω` down, with the fuel `k`: at the label
`pair`, the pair of the terms built at the two children; at a symbol, the symbol; at no label, and
when the fuel is spent, the term `e`, the paper's `nil`. -/
def labelTerm (e : Term Symbol) (f : Address → Option (SiteLabel Symbol)) :
    Nat → Address → Term Symbol
  | 0, _ => e
  | k + 1, ω =>
    match f ω with
    | some .pair => .pair (labelTerm e f k (false :: ω)) (labelTerm e f k (true :: ω))
    | some (.symbol a) => .symbol a
    | none => e

/-- **The term of the forced labels** `t̄_o` (proof of Lemma A.29), at the address `ω` of the
occurrence `o`, for forced sites of depth at most `n`: `pair` where `pair` is forced, a symbol
where it is forced, and `e` elsewhere. The fuel `n + 2 - |ω|` reaches below every forced
address. -/
noncomputable def forcedTerm (e : Term Symbol) (n : Nat) (o : Occurrence) (ω : Address) :
    Term Symbol :=
  labelTerm e (fun ω' => forcedLabel P R Γ (o, ω')) (n + 2 - ω.length) ω

open Classical in
/-- **The unifier of the forced labels** (proof of Lemma A.29): a variable with a place on `R`
takes the term of the forced labels at one of its places, chosen once; any other variable takes
`e`. -/
noncomputable def forcedSubst (e : Term Symbol) (n : Nat) : Nat → Term Symbol := fun x =>
  if h : ∃ s, VarPlaceOn P R Γ x s then forcedTerm P R Γ e n h.choose.1 h.choose.2 else e

end Construction

section Labels

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {s s' : Occurrence × Address} {ℓ : SiteLabel Symbol}

/-- A label forced at a site is the forced label, when no site has two. -/
theorem forcedLabel_eq_some
    (hU : ∀ s ℓ ℓ', ForcedAt P R Γ s ℓ → ForcedAt P R Γ s ℓ' → ℓ = ℓ')
    (h : ForcedAt P R Γ s ℓ) : forcedLabel P R Γ s = some ℓ := by
  unfold forcedLabel
  split
  · rename_i hex
    exact congrArg some (hU _ _ _ hex.choose_spec h)
  · rename_i hne
    exact absurd ⟨ℓ, h⟩ hne

/-- The forced label is forced. -/
theorem forcedAt_of_forcedLabel (h : forcedLabel P R Γ s = some ℓ) : ForcedAt P R Γ s ℓ := by
  unfold forcedLabel at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec
  · exact nomatch h

/-- **Two sites joined by a move have one forced label**, when no site has two. -/
theorem forcedLabel_eq_of_move
    (hU : ∀ s ℓ ℓ', ForcedAt P R Γ s ℓ → ForcedAt P R Γ s ℓ' → ℓ = ℓ')
    (hm : SiteMove P R Γ s s') : forcedLabel P R Γ s = forcedLabel P R Γ s' := by
  cases hs : forcedLabel P R Γ s with
  | none =>
    cases hs' : forcedLabel P R Γ s' with
    | none => rfl
    | some ℓ' =>
      have h := forcedLabel_eq_some hU ((forcedAt_of_forcedLabel hs').of_move hm.symm)
      rw [hs] at h
      exact nomatch h
  | some ℓ => exact (forcedLabel_eq_some hU ((forcedAt_of_forcedLabel hs).of_move hm)).symm

/-- No label is forced deeper than a bound on the forced depths. -/
theorem forcedLabel_eq_none {n : Nat} (hB : ∀ s ℓ, ForcedAt P R Γ s ℓ → s.2.length ≤ n)
    {o : Occurrence} {ω : Address} (h : n < ω.length) : forcedLabel P R Γ (o, ω) = none := by
  cases hs : forcedLabel P R Γ (o, ω) with
  | none => rfl
  | some ℓ => exact absurd (hB _ _ (forcedAt_of_forcedLabel hs)) (Nat.not_le.mpr h)

end Labels

section LabelTerm

variable {e : Term Symbol} {f : Address → Option (SiteLabel Symbol)}

/-- A term built from labels has no variable but those of `e`. -/
theorem absent_labelTerm {y : Nat} (he : Term.Absent y e) :
    ∀ (k : Nat) (ω : Address), Term.Absent y (labelTerm e f k ω)
  | 0, _ => he
  | k + 1, ω => by
    unfold labelTerm
    split
    · exact show Term.Absent y _ ∧ Term.Absent y _ from
        ⟨absent_labelTerm he k _, absent_labelTerm he k _⟩
    · trivial
    · exact he

/-- **The height of a term built from labels**: when `e` has height `0` and `pair` labels only
addresses of length at most `n`, the term built from an address `ω` of length at most `n + 1` has
height at most `n + 1 - |ω|`, with any fuel. -/
theorem height_labelTerm {n : Nat} (he : height e = 0)
    (hf : ∀ ω, f ω = some .pair → ω.length ≤ n) :
    ∀ (k : Nat) (ω : Address), ω.length ≤ n + 1 → height (labelTerm e f k ω) + ω.length ≤ n + 1
  | 0, ω, hω => by
    simp only [labelTerm, he]
    omega
  | k + 1, ω, hω => by
    unfold labelTerm
    split
    · rename_i hp
      have hω' := hf ω hp
      have h₁ := height_labelTerm he hf k (false :: ω) (by simp only [List.length_cons]; omega)
      have h₂ := height_labelTerm he hf k (true :: ω) (by simp only [List.length_cons]; omega)
      simp only [List.length_cons] at h₁ h₂
      have hm := max_le
        (show height (labelTerm e f k (false :: ω)) ≤ n - ω.length by omega)
        (show height (labelTerm e f k (true :: ω)) ≤ n - ω.length by omega)
      change 1 + max (height (labelTerm e f k (false :: ω)))
        (height (labelTerm e f k (true :: ω))) + ω.length ≤ n + 1
      omega
    · change 0 + ω.length ≤ n + 1
      omega
    · rw [he]
      omega

end LabelTerm

section Forced

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {e : Term Symbol} {n : Nat} {o : Occurrence} {ω : Address}

/-- Where `pair` is forced, the term of the forced labels is the pair of those at the children. -/
theorem forcedTerm_of_pair (hB : ∀ s ℓ, ForcedAt P R Γ s ℓ → s.2.length ≤ n)
    (h : forcedLabel P R Γ (o, ω) = some .pair) :
    forcedTerm P R Γ e n o ω =
      .pair (forcedTerm P R Γ e n o (false :: ω)) (forcedTerm P R Γ e n o (true :: ω)) := by
  have hω : ω.length ≤ n := hB _ _ (forcedAt_of_forcedLabel h)
  have hk : n + 2 - ω.length = (n + 2 - (false :: ω).length) + 1 := by
    simp only [List.length_cons]
    omega
  have hk' : n + 2 - (true :: ω).length = n + 2 - (false :: ω).length := by
    simp only [List.length_cons]
  unfold forcedTerm
  rw [hk, hk']
  simp only [labelTerm, h]

/-- Where a symbol is forced, the term of the forced labels is the symbol. -/
theorem forcedTerm_of_symbol (hB : ∀ s ℓ, ForcedAt P R Γ s ℓ → s.2.length ≤ n) {a : Symbol}
    (h : forcedLabel P R Γ (o, ω) = some (.symbol a)) : forcedTerm P R Γ e n o ω = .symbol a := by
  have hω : ω.length ≤ n := hB _ _ (forcedAt_of_forcedLabel h)
  have hk : n + 2 - ω.length = (n + 1 - ω.length) + 1 := by omega
  unfold forcedTerm
  rw [hk]
  simp only [labelTerm, h]

/-- Where no label is forced, the term of the forced labels is `e`. -/
theorem forcedTerm_of_none (h : forcedLabel P R Γ (o, ω) = none) :
    forcedTerm P R Γ e n o ω = e := by
  unfold forcedTerm
  generalize n + 2 - ω.length = k
  cases k with
  | zero => rfl
  | succ k => simp only [labelTerm, h]

/-- **Sites with the same forced labels below them have one term of the forced labels.** -/
theorem forcedTerm_congr (hB : ∀ s ℓ, ForcedAt P R Γ s ℓ → s.2.length ≤ n) {o' : Occurrence}
    (m : Nat) :
    ∀ {ω ω' : Address}, n + 2 - ω.length ≤ m →
      (∀ ζ, forcedLabel P R Γ (o, ζ ++ ω) = forcedLabel P R Γ (o', ζ ++ ω')) →
        forcedTerm P R Γ e n o ω = forcedTerm P R Γ e n o' ω' := by
  induction m with
  | zero =>
    intro ω ω' hm h
    have h₀ : forcedLabel P R Γ (o, ω) = forcedLabel P R Γ (o', ω') := h []
    have hl : forcedLabel P R Γ (o, ω) = none := forcedLabel_eq_none hB (by omega)
    rw [forcedTerm_of_none hl, forcedTerm_of_none (h₀.symm.trans hl)]
  | succ m ih =>
    intro ω ω' hm h
    have h₀ : forcedLabel P R Γ (o, ω) = forcedLabel P R Γ (o', ω') := h []
    cases hl : forcedLabel P R Γ (o, ω) with
    | none => rw [forcedTerm_of_none hl, forcedTerm_of_none (h₀.symm.trans hl)]
    | some ℓ =>
      cases ℓ with
      | symbol a =>
        rw [forcedTerm_of_symbol hB hl, forcedTerm_of_symbol hB (h₀.symm.trans hl)]
      | pair =>
        have hω : ω.length ≤ n := hB _ _ (forcedAt_of_forcedLabel hl)
        have hc : ∀ b, forcedTerm P R Γ e n o (b :: ω) = forcedTerm P R Γ e n o' (b :: ω') :=
          fun b => ih (by simp only [List.length_cons]; omega) fun ζ => by
            simpa only [List.append_assoc, List.singleton_append] using h (ζ ++ [b])
        rw [forcedTerm_of_pair hB hl, forcedTerm_of_pair hB (h₀.symm.trans hl), hc false, hc true]

/-- **One value for each variable** (proof of Lemma A.29): the unifier of the forced labels gives a
variable the term of the forced labels at any of its places, as sharing moves join the sites below
two places. -/
theorem forcedSubst_eq (hU : ∀ s ℓ ℓ', ForcedAt P R Γ s ℓ → ForcedAt P R Γ s ℓ' → ℓ = ℓ')
    (hB : ∀ s ℓ, ForcedAt P R Γ s ℓ → s.2.length ≤ n) {x : Nat} {s : Occurrence × Address}
    (hs : VarPlaceOn P R Γ x s) : forcedSubst P R Γ e n x = forcedTerm P R Γ e n s.1 s.2 := by
  unfold forcedSubst
  split
  · rename_i hex
    refine forcedTerm_congr hB _ le_rfl fun ζ => ?_
    by_cases heq : hex.choose = s
    · rw [heq]
    · exact forcedLabel_eq_of_move hU (.share ζ hex.choose_spec hs heq)
  · rename_i hne
    exact absurd ⟨s, hs⟩ hne

/-- **The arguments under the unifier of the forced labels** (proof of Lemma A.29): at an
occurrence on `R`, the subterm of the argument at `ω`, substituted, is the term of the forced
labels at `ω`, by induction on the subterm. A labelled site has its own label forced at it, and a
place of a variable has the term of the forced labels there. -/
theorem subst_forcedSubst (hU : ∀ s ℓ ℓ', ForcedAt P R Γ s ℓ → ForcedAt P R Γ s ℓ' → ℓ = ℓ')
    (hB : ∀ s ℓ, ForcedAt P R Γ s ℓ → s.2.length ≤ n) {a : Literal Symbol}
    (ho : Γ.literal P o = some a) (hR : R a.symbol) :
    ∀ {ω : Address} {u : Term Symbol}, subtermAt (a.arg.rename (slot o.inst)) ω = some u →
      u.subst (forcedSubst P R Γ e n) = forcedTerm P R Γ e n o ω
  | ω, .var x, h => forcedSubst_eq hU hB (s := (o, ω)) ⟨a, ho, hR, h⟩
  | ω, .symbol b, h => by
    have hl : LabelledSite P R Γ (o, ω) (.symbol b) := ⟨_, ⟨a, ho, hR, h⟩, rfl⟩
    rw [Term.subst_symbol, forcedTerm_of_symbol hB (forcedLabel_eq_some hU hl.forcedAt)]
  | ω, .pair l r, h => by
    have hl : LabelledSite P R Γ (o, ω) .pair := ⟨_, ⟨a, ho, hR, h⟩, rfl⟩
    have hl' : subtermAt (a.arg.rename (slot o.inst)) (false :: ω) = some l := by
      simp [subtermAt, h, child?]
    have hr' : subtermAt (a.arg.rename (slot o.inst)) (true :: ω) = some r := by
      simp [subtermAt, h, child?]
    rw [Term.subst_pair, forcedTerm_of_pair hB (forcedLabel_eq_some hU hl.forcedAt),
      subst_forcedSubst hU hB ho hR hl', subst_forcedSubst hU hB ho hR hr']

/-- **Lemma A.29, if, the unifier** ("Forced labels", RES-114): when no site of a matching has two
different labels forced at it and the forced sites have depth at most `n`, the unifier of the
forced labels solves its equations, whatever `e`, and the argument at each occurrence on `R`,
substituted, is the term of its forced labels. -/
theorem exists_unifier_of_forced (hΓ : IsMatching P R Γ) (e : Term Symbol)
    (hU : ∀ s ℓ ℓ', ForcedAt P R Γ s ℓ → ForcedAt P R Γ s ℓ' → ℓ = ℓ')
    (hB : ∀ s ℓ, ForcedAt P R Γ s ℓ → s.2.length ≤ n) :
    Solves (Γ.equations P) (forcedSubst P R Γ e n) ∧ ∀ o a, Γ.literal P o = some a → R a.symbol →
      (a.arg.rename (slot o.inst)).subst (forcedSubst P R Γ e n) = forcedTerm P R Γ e n o [] := by
  refine ⟨Interaction.solves_equations_iff.mpr fun l hl s t hs ht => ?_,
    fun o a ho hR => subst_forcedSubst hU hB ho hR (ω := []) rfl⟩
  obtain ⟨a, b, ha, hb, hR, hc⟩ := hΓ.partners l hl
  obtain ⟨a', ha', rfl⟩ := Interaction.argument_eq_some.mp hs
  obtain ⟨b', hb', rfl⟩ := Interaction.argument_eq_some.mp ht
  rw [ha] at ha'
  rw [hb] at hb'
  cases ha'
  cases hb'
  have hRb : R b.symbol := hc.2.1 ▸ hR
  rw [subst_forcedSubst hU hB ha hR (ω := []) rfl, subst_forcedSubst hU hB hb hRb (ω := []) rfl]
  exact forcedTerm_congr hB _ le_rfl fun ζ => forcedLabel_eq_of_move hU (.link (Or.inl hl))

/-- **Lemma A.29, if** ("Forced labels", RES-114): when no site of a matching has two different
labels forced at it and the forced sites have depth at most `n`, the matching has a ground unifier
under which every argument on `R` of every instance, linked or not, has height at most `n + 1`.
The symbol `c` plays the paper's `nil`. -/
theorem exists_ground_unifier_of_forced (c : Symbol) (hΓ : IsMatching P R Γ)
    (hU : ∀ s ℓ ℓ', ForcedAt P R Γ s ℓ → ForcedAt P R Γ s ℓ' → ℓ = ℓ')
    (hB : ∀ s ℓ, ForcedAt P R Γ s ℓ → s.2.length ≤ n) :
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst σ) ≤ n + 1 := by
  obtain ⟨hσ, harg⟩ := exists_unifier_of_forced hΓ (.symbol c) hU hB
  refine ⟨forcedSubst P R Γ (.symbol c) n, hσ, fun x y => ?_, fun o a ho hR => ?_⟩
  · unfold forcedSubst
    split
    · exact absent_labelTerm (e := .symbol c) (y := y) trivial _ _
    · trivial
  · rw [harg o a ho hR]
    have h := height_labelTerm (e := .symbol c) (f := fun ω => forcedLabel P R Γ (o, ω)) rfl
      (fun ω h => hB _ _ (forcedAt_of_forcedLabel (s := (o, ω)) h)) (n + 2) [] (Nat.zero_le _)
    simpa [forcedTerm] using h

/-- **Lemma A.29** ("Forced labels", RES-114): a matching is solvable exactly when no site has two
different labels forced at it and the sites at which a label is forced have bounded depth. -/
theorem solvable_iff_forced (hΓ : IsMatching P R Γ) :
    (∃ θ, Solves (Γ.equations P) θ) ↔
      (∀ s ℓ ℓ', ForcedAt P R Γ s ℓ → ForcedAt P R Γ s ℓ' → ℓ = ℓ') ∧
        ∃ n, ∀ s ℓ, ForcedAt P R Γ s ℓ → s.2.length ≤ n := by
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨fun s ℓ ℓ' h h' => h.eq_of_solves hΓ hθ h', exists_forced_depth_le hΓ hθ⟩
  · rintro ⟨hU, n, hB⟩
    exact ⟨_, (exists_unifier_of_forced (n := n) hΓ (.var 0) hU hB).1⟩

/-! ## A variant: the sites at every position -/

/-- **Lemma A.29 with the sites at every position, the equivalence** (a variant of "Forced
labels", RES-114): the sites for the predicate true, of which a matching on `R` is a matching. -/
theorem solvable_iff_forced_everywhere (hΓ : IsMatching P R Γ) :
    (∃ θ, Solves (Γ.equations P) θ) ↔
      (∀ s ℓ ℓ', ForcedAt P (fun _ => True) Γ s ℓ →
        ForcedAt P (fun _ => True) Γ s ℓ' → ℓ = ℓ') ∧
        ∃ n, ∀ s ℓ, ForcedAt P (fun _ => True) Γ s ℓ → s.2.length ≤ n :=
  solvable_iff_forced (hΓ.mono fun _ _ => trivial)

/-- **Lemma A.29 with the sites at every position, the bound** (a variant of "Forced labels",
RES-114): the ground unifier bounds every argument, on `R` or not, by `n + 1`. -/
theorem exists_ground_unifier_of_forced_everywhere (c : Symbol) (hΓ : IsMatching P R Γ)
    (hU : ∀ s ℓ ℓ', ForcedAt P (fun _ => True) Γ s ℓ → ForcedAt P (fun _ => True) Γ s ℓ' → ℓ = ℓ')
    (hB : ∀ s ℓ, ForcedAt P (fun _ => True) Γ s ℓ → s.2.length ≤ n) :
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
      ∀ o a, Γ.literal P o = some a → height ((a.arg.rename (slot o.inst)).subst σ) ≤ n + 1 := by
  obtain ⟨σ, hσ, hg, hh⟩ := exists_ground_unifier_of_forced c (hΓ.mono fun _ _ => trivial) hU hB
  exact ⟨σ, hσ, hg, fun o a ho => hh o a ho trivial⟩

end Forced

end Matchings
end Contraction
