import TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Isomorphisms
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Adequacy

/-!
# Symmetric hiding adequacy

The first paper at 0a8a6b16, Theorem 6.33 (symmetric hiding adequacy) and the paragraph after its
proof. As in the core's form of its Theorem 6.11 (`TranscendentalSyntax.Staging.Labelled.Adequacy`
and `.Fibres`), the context comes first: the paper's `X ∖ A + W` is `W.union (X.hide A)` and its
`X + W` is `W.union X`. The groupoid `S` has the accepted interactions over `X ∖ A + W` on `B` and
their symmetric isomorphisms (`SymmetricIso`, in `TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Isomorphisms`), and
`U` the accepted interactions over `X + W` on `B` and their isomorphisms (the package's
`InstanceIso`).

* **The functor `E`** (`SymmetricIso.expansion`, over any staged programme with exposed, solvable
  pieces; `SymmetricIso.acceptedExpansion` over `X ∖ A + W`). The expansion `E(π, g)` of a
  symmetric isomorphism is `g_v` from the copy at `v` onto the copy at `π v`, and `π` on the
  instances of the rest (`extend_expansion_inr`, `extend_expansion_inl`): the package's
  `frameExpansionIso` of the pair that the symmetric isomorphism is
  (`SymmetricIso.equivFrameIso`). It preserves identities and composites (`expansion_refl`,
  `expansion_trans`) and keeps residuals up to variants (`SymmetricIso.residual_variant`).
* **Faithfulness and fullness** (`expansion_injective`, `expansion_bijective`,
  `acceptedExpansion_bijective`). `E` is a bijection from the symmetric isomorphisms `δ' → δ''`
  onto the isomorphisms `exp(δ') → exp(δ'')`, over pieces no two of which are isomorphic, as no
  two representatives of classes are (`EnrichedObject.eq_of_isomorphic_rep`). This is the
  package's bijection between pairs and isomorphisms of expansions
  (`frameExpansionIso_injective`, `frameExpansionIso_surjective`). Its fullness descends an
  isomorphism of expansions through the map of copies, which rests on the core's
  `Staging.toFun_offset_add` (an isomorphism of expansions maps copies onto copies), proved from
  the two halves of the decomposition lemma (`TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Decomposition`).
* **Every object of `U` is isomorphic to an expansion** (`exists_accepted_iso_expand`): the
  core's Theorem 6.11(1) (`EnrichedObject.expansionClass_surjective`).
* **Part 1, classes** (`SymmetricClass`, `SymmetricClass.expansionEquiv`). Expansion induces a
  bijection from the symmetric classes onto the classes of `X + W` on `B`, which keeps residuals
  up to variants (`SymmetricClass.residual_expansionClass`). So, for every clause `η`, the
  symmetric classes whose resolvent is a variant of `η` are in bijection with the classes in
  `U_η` (`SymmetricClass.withResolventEquiv`).
* **Part 2, automorphisms** (`autMulEquiv`, `card_symmetricIso_self`): `E` maps `Aut_sym(δ')`
  isomorphically onto `Aut(exp(δ'))`, as groups.
* **Part 3, fibres** (`expansionClass_eq_iff_toSymmetricClass_eq`,
  `expansionClass_eq_expand_iff`). Two classes of `X ∖ A + W` on `B` have the same image under
  the core's `q` (`EnrichedObject.expansionClass`) exactly when they lie in one symmetric class
  (`toSymmetricClass`): the fibre of `q` over the class of `exp(δ')` is the set of classes
  contained in the symmetric class of `δ'`.
* **The paragraph after the proof** (`finsum_inv_autCard_symmetricClass`). By parts 2 and 3, the
  first identity of Theorem 6.27(1) (`finsum_inv_autCard_fibre`) reads
  `∑_{[δ''] ⊆ [δ']_sym} 1/|Aut(δ'')| = ∏_v |Aut(δ_{κ(v)})| / |Aut_sym(δ')|`.

The paper assumes `A ⊆ B` (`hAB`) and `W` free of `A` (`hW`) throughout. Here faithfulness needs
neither; fullness, the residuals and parts 2 and 3 need `A ⊆ B` only; part 1 and the
essential surjectivity need both. The units of an expansion (the core's `Staging.Same`) are
its copies whether or not `W` is free of `A`: a link between an instance of `W` and a copy is not
inner. Neither rigidity nor finiteness is assumed.

Core declarations used: `Staging.offset_add_lt_length`, `Staging.exists_block`,
`EnrichedObject.exposedPieces_rep`, `EnrichedObject.admissible_staged`,
`EnrichedObject.accepted_expand`, `EnrichedObject.residual_expand_variant`,
`EnrichedObject.residual_variant`, `EnrichedObject.eq_of_isomorphic_rep`,
`EnrichedObject.expansionClass`, `EnrichedObject.expansionClass_mk`,
`EnrichedObject.expansionClass_surjective`, `EnrichedExecution.mk_eq_mk`,
`EnrichedExecution.exists_mk`, `EnrichedExecution.residual_mk`,
`EnrichedExecution.residual_values`, `EnrichedExecution.isomorphic_rep`. Package declarations
used: `frameExpansionIso`, `frameExpansionIso_apply_inr`, `frameExpansionIso_apply_inl`,
`frameExpansionIso_injective`, `frameExpansionIso_surjective`, `Frame.isos_toFun`,
`InstanceIso.ofIso`, `InstanceIso.toIso`, `InstanceIso.autCard_eq_of_isomorphic`,
`InstanceIso.prod_map_instances`, `isomorphic_iff_nonempty_instanceIso`, `pieceAutProduct`,
`hiddenAutProduct`, `finsum_inv_autCard_fibre`.
-/

namespace Contraction

open TranscendentalSyntax Staging
open scoped NNRat

universe u u' w v

/-- The map of instance numbers of a composite, on the instances. -/
theorem InstanceIso.extend_trans_of_lt {ι : Type u} {δ δ' δ'' : TranscendentalSyntax.Interaction ι}
    (f : InstanceIso δ δ') (g : InstanceIso δ' δ'') {N : Nat} (hN : N < δ.instances.length) :
    InstanceIso.extend (f.trans g).toEquiv N =
      InstanceIso.extend g.toEquiv (InstanceIso.extend f.toEquiv N) := by
  rw [InstanceIso.extend_of_lt _ hN, InstanceIso.extend_of_lt _ hN,
    InstanceIso.extend_of_lt _ (f.toEquiv ⟨N, hN⟩).2]
  rfl

/-- An automorphism of the piece at an instance of a piece `k` keeps the instances of `rep k`. -/
theorem extend_pieceAut_lt {ι : Type u} {ι' : Type u'} {K : Type w}
    {rep : K → TranscendentalSyntax.Interaction ι} {s : ι' ⊕ K} {k : K} (h : s = .inr k)
    (g : InstanceIso (pieceAt rep s) (pieceAt rep s)) {m : Nat}
    (hm : m < (rep k).instances.length) :
    InstanceIso.extend g.toEquiv m < (rep k).instances.length := by
  subst h
  exact InstanceIso.extend_lt _ hm

/-! ## The expansion of a symmetric isomorphism -/

section Staged

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v} [DecidableEq Symbol]
  {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → TranscendentalSyntax.Interaction ι} {A C : Symbol → Prop}
  {δ₁ δ₂ δ₃ : TranscendentalSyntax.Interaction (ι' ⊕ K)}

namespace SymmetricIso

variable (hp : ExposedPieces Ψ rep A) (hsol : ∀ k, (rep k).Solvable Ψ)

/-- **The expansion `E(π, g)` of a symmetric isomorphism** (the first paper at 0a8a6b16, the step
*Expansion of a symmetric isomorphism* of the proof of Theorem 6.33): `g_v` from the copy at `v`
onto the copy at `π v`, and `π` on the instances of the rest. It is the package's
`frameExpansionIso` of the frame of `f` and the isomorphism from the reattachment along it. -/
noncomputable def expansion (h₁ : δ₁.Admissible (staged Ψ' Ψ rep) C)
    (h₂ : δ₂.Admissible (staged Ψ' Ψ rep) C) (f : SymmetricIso Ψ rep δ₁ δ₂) :
    InstanceIso (expand Ψ rep δ₁) (expand Ψ rep δ₂) :=
  frameExpansionIso hp hsol h₁ h₂ f.frame (f.iso (linksAtInstances_pieces hp))

variable {hp hsol}

/-- `E(π, g)` sends the instances of the copy at an instance `n` of a piece into the copy at
`π n`, moved within it by `g_n`. -/
theorem extend_expansion_inr (h₁ : δ₁.Admissible (staged Ψ' Ψ rep) C)
    (h₂ : δ₂.Admissible (staged Ψ' Ψ rep) C) (f : SymmetricIso Ψ rep δ₁ δ₂) {n : Nat}
    (hn : n < δ₁.instances.length) {k : K} (hs : δ₁.instances[n] = .inr k) {m : Nat}
    (hm : m < (rep k).instances.length) :
    InstanceIso.extend (f.expansion hp hsol h₁ h₂).toEquiv (offset rep δ₁ n + m) =
      offset rep δ₂ (f.toEquiv ⟨n, hn⟩) + InstanceIso.extend (f.frame ⟨n, hn⟩).toEquiv m := by
  have hs' : δ₁.instances[n]? = some (.inr k) := List.getElem?_eq_some_iff.2 ⟨hn, hs⟩
  have hN := offset_add_lt_length (Ψ := Ψ) (rep := rep) hs' (m := m) (by simpa using hm)
  rw [InstanceIso.extend_of_lt _ hN, expansion, frameExpansionIso_apply_inr hp hsol h₁ h₂ _ _ hs'
    hm hN, Frame.isos_toFun _ _ hn hs,
    InstanceIso.extend_of_lt (f.iso (linksAtInstances_pieces hp)).toEquiv hn]
  rfl

/-- `E(π, g)` sends the instance at an instance `n` of the rest to the instance at `π n`. -/
theorem extend_expansion_inl (h₁ : δ₁.Admissible (staged Ψ' Ψ rep) C)
    (h₂ : δ₂.Admissible (staged Ψ' Ψ rep) C) (f : SymmetricIso Ψ rep δ₁ δ₂) {n : Nat}
    (hn : n < δ₁.instances.length) {j : ι'} (hs : δ₁.instances[n] = .inl j) :
    InstanceIso.extend (f.expansion hp hsol h₁ h₂).toEquiv (offset rep δ₁ n) =
      offset rep δ₂ (f.toEquiv ⟨n, hn⟩) := by
  have hs' : δ₁.instances[n]? = some (.inl j) := List.getElem?_eq_some_iff.2 ⟨hn, hs⟩
  have hN := offset_add_lt_length (Ψ := Ψ) (rep := rep) hs' (m := 0) (by simp)
  rw [Nat.add_zero] at hN
  rw [InstanceIso.extend_of_lt _ hN, expansion,
    frameExpansionIso_apply_inl hp hsol h₁ h₂ _ _ hs' hN,
    InstanceIso.extend_of_lt (f.iso (linksAtInstances_pieces hp)).toEquiv hn]
  rfl

/-- **`E` preserves identities.** -/
theorem expansion_refl (h₁ : δ₁.Admissible (staged Ψ' Ψ rep) C) :
    (refl δ₁ : SymmetricIso Ψ rep δ₁ δ₁).expansion hp hsol h₁ h₁ = InstanceIso.refl _ := by
  refine InstanceIso.ext_extend fun N hN => ?_
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block (Ψ := Ψ) hN
  obtain ⟨hn, hs₁⟩ := List.getElem?_eq_some_iff.1 hs
  rw [InstanceIso.extend_refl]
  cases s with
  | inl j =>
      have h0 : m = 0 := by simpa using hm
      subst h0
      exact extend_expansion_inl h₁ h₁ (refl δ₁) hn hs₁
  | inr k =>
      rw [extend_expansion_inr h₁ h₁ (refl δ₁) hn hs₁ (by simpa using hm), refl_frame,
        InstanceIso.extend_refl]
      rfl

/-- **`E` preserves composition.** -/
theorem expansion_trans (h₁ : δ₁.Admissible (staged Ψ' Ψ rep) C)
    (h₂ : δ₂.Admissible (staged Ψ' Ψ rep) C) (h₃ : δ₃.Admissible (staged Ψ' Ψ rep) C)
    (f : SymmetricIso Ψ rep δ₁ δ₂) (g : SymmetricIso Ψ rep δ₂ δ₃) :
    (f.trans (linksAtInstances_pieces hp) g).expansion hp hsol h₁ h₃ =
      (f.expansion hp hsol h₁ h₂).trans (g.expansion hp hsol h₂ h₃) := by
  refine InstanceIso.ext_extend fun N hN => ?_
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block (Ψ := Ψ) hN
  obtain ⟨hn, hs₁⟩ := List.getElem?_eq_some_iff.1 hs
  have hs₂ : δ₂.instances[(f.toEquiv ⟨n, hn⟩ : Nat)] = s := (f.index_eq ⟨n, hn⟩).trans hs₁
  rw [InstanceIso.extend_trans_of_lt _ _ hN]
  cases s with
  | inl j =>
      have h0 : m = 0 := by simpa using hm
      subst h0
      rw [Nat.add_zero, extend_expansion_inl h₁ h₃ _ hn hs₁, extend_expansion_inl h₁ h₂ f hn hs₁,
        extend_expansion_inl h₂ h₃ g (f.toEquiv ⟨n, hn⟩).2 hs₂]
      rfl
  | inr k =>
      have hm' : m < (rep k).instances.length := by simpa using hm
      have hfm := extend_pieceAut_lt hs₁ (f.frame ⟨n, hn⟩) hm'
      rw [extend_expansion_inr h₁ h₃ _ hn hs₁ hm', extend_expansion_inr h₁ h₂ f hn hs₁ hm',
        extend_expansion_inr h₂ h₃ g (f.toEquiv ⟨n, hn⟩).2 hs₂ hfm, extend_trans_frame]
      rfl

variable (hp hsol)

/-- `E` is `frameExpansionIso` on the pairs of a frame and an isomorphism from the reattachment. -/
theorem expansion_eq_comp (h₁ : δ₁.Admissible (staged Ψ' Ψ rep) C)
    (h₂ : δ₂.Admissible (staged Ψ' Ψ rep) C) :
    (fun f : SymmetricIso Ψ rep δ₁ δ₂ => f.expansion hp hsol h₁ h₂) =
      (fun x => frameExpansionIso hp hsol h₁ h₂ x.1 x.2) ∘
        equivFrameIso (linksAtInstances_pieces hp) :=
  rfl

/-- **Faithfulness** (the step *Faithfulness* of the proof of Theorem 6.33): distinct symmetric
isomorphisms have distinct expansions. -/
theorem expansion_injective (h₁ : δ₁.Admissible (staged Ψ' Ψ rep) C)
    (h₂ : δ₂.Admissible (staged Ψ' Ψ rep) C) :
    Function.Injective (fun f : SymmetricIso Ψ rep δ₁ δ₂ => f.expansion hp hsol h₁ h₂) := by
  rw [expansion_eq_comp]
  exact (frameExpansionIso_injective hp hsol h₁ h₂).comp (equivFrameIso _).injective

/-- **Faithfulness and fullness** (the steps *Faithfulness* and *Fullness* of the proof of
Theorem 6.33): `E` is a bijection from the symmetric isomorphisms `δ₁ → δ₂` onto the
isomorphisms of their expansions, over pieces no two of which are isomorphic. -/
theorem expansion_bijective (hAC : ∀ x, A x → C x)
    (hinj : ∀ k k', TranscendentalSyntax.Interaction.Isomorphic (rep k) (rep k') → k = k')
    (h₁ : δ₁.Admissible (staged Ψ' Ψ rep) C) (h₂ : δ₂.Admissible (staged Ψ' Ψ rep) C) :
    Function.Bijective (fun f : SymmetricIso Ψ rep δ₁ δ₂ => f.expansion hp hsol h₁ h₂) := by
  rw [expansion_eq_comp]
  exact ⟨(frameExpansionIso_injective hp hsol h₁ h₂).comp (equivFrameIso _).injective,
    (frameExpansionIso_surjective hp hsol hAC hinj h₁ h₂).comp (equivFrameIso _).surjective⟩

/-- `E` as an equivalence between the symmetric isomorphisms and the isomorphisms of expansions. -/
noncomputable def expansionEquiv (hAC : ∀ x, A x → C x)
    (hinj : ∀ k k', TranscendentalSyntax.Interaction.Isomorphic (rep k) (rep k') → k = k')
    (h₁ : δ₁.Admissible (staged Ψ' Ψ rep) C) (h₂ : δ₂.Admissible (staged Ψ' Ψ rep) C) :
    SymmetricIso Ψ rep δ₁ δ₂ ≃ InstanceIso (expand Ψ rep δ₁) (expand Ψ rep δ₂) :=
  Equiv.ofBijective _ (expansion_bijective hp hsol hAC hinj h₁ h₂)

end SymmetricIso

end Staged

/-! ## Symmetric hiding adequacy -/

section Hiding

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : EnrichedObject ι Symbol}
  {A : Symbol → Prop} {W : EnrichedObject κ Symbol} {B : Symbol → Prop}
  {δ₁ δ₂ δ₃ : TranscendentalSyntax.Interaction (κ ⊕ EnrichedExecution X A)}

omit [DecidableEq Symbol] in
/-- The representatives of the classes of `X` on `A` are solvable. -/
theorem solvable_rep (c : EnrichedExecution X A) :
    (EnrichedExecution.rep X A c).Solvable X.values :=
  (EnrichedExecution.rep_accepted X A c).solvable

namespace SymmetricIso

/-- **The functor `E`** of Theorem 6.33 on the symmetric isomorphisms of accepted interactions
over `X ∖ A + W` on `B`: the expansion `E(π, g)`. -/
noncomputable def acceptedExpansion (h₁ : (W.union (X.hide A)).Accepted B δ₁)
    (h₂ : (W.union (X.hide A)).Accepted B δ₂)
    (f : SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₂) :
    InstanceIso (expand X.values (EnrichedExecution.rep X A) δ₁)
      (expand X.values (EnrichedExecution.rep X A) δ₂) :=
  f.expansion EnrichedObject.exposedPieces_rep solvable_rep (EnrichedObject.admissible_staged h₁)
    (EnrichedObject.admissible_staged h₂)

/-- `E` preserves identities. -/
theorem acceptedExpansion_refl (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    (refl δ₁ : SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₁).acceptedExpansion h₁ h₁ =
      InstanceIso.refl _ :=
  expansion_refl _

/-- `E` preserves composition. -/
theorem acceptedExpansion_trans (h₁ : (W.union (X.hide A)).Accepted B δ₁)
    (h₂ : (W.union (X.hide A)).Accepted B δ₂) (h₃ : (W.union (X.hide A)).Accepted B δ₃)
    (f : SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₂)
    (g : SymmetricIso X.values (EnrichedExecution.rep X A) δ₂ δ₃) :
    (f.trans linksAtInstances_rep g).acceptedExpansion h₁ h₃ =
      (f.acceptedExpansion h₁ h₂).trans (g.acceptedExpansion h₂ h₃) :=
  expansion_trans _ _ _ f g

/-- **`E` is a bijection** from the symmetric isomorphisms `δ₁ → δ₂` onto the isomorphisms
`exp(δ₁) → exp(δ₂)`, for `A ⊆ B`. -/
theorem acceptedExpansion_bijective (hAB : ∀ s, A s → B s) (h₁ : (W.union (X.hide A)).Accepted B δ₁)
    (h₂ : (W.union (X.hide A)).Accepted B δ₂) :
    Function.Bijective (fun f : SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₂ =>
      f.acceptedExpansion h₁ h₂) :=
  expansion_bijective _ _ hAB EnrichedObject.eq_of_isomorphic_rep _ _

/-- **`E` keeps residuals up to variants** (Theorem 6.33): for `A ⊆ B`, symmetrically isomorphic
accepted interactions over `X ∖ A + W` have variant residuals, as their expansions are isomorphic
and expansion keeps residuals up to variants. -/
theorem residual_variant (hAB : ∀ s, A s → B s) (h₁ : (W.union (X.hide A)).Accepted B δ₁)
    (h₂ : (W.union (X.hide A)).Accepted B δ₂)
    (f : SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₂) :
    LabelledClause.Variant ((W.union (X.hide A)).residual δ₁)
      ((W.union (X.hide A)).residual δ₂) := by
  have hE₁ := EnrichedObject.accepted_expand hAB h₁
  have hE₂ := EnrichedObject.accepted_expand hAB h₂
  have e := (f.acceptedExpansion h₁ h₂).toIso (linksAtInstances_of_admissible hE₁.admissible)
    (linksAtInstances_of_admissible hE₂.admissible)
  exact ((EnrichedObject.residual_expand_variant hAB h₁).symm.trans
    (EnrichedObject.residual_variant e hE₁.solvable)).trans
      (EnrichedObject.residual_expand_variant hAB h₂)

end SymmetricIso

/-- **Every object of `U` is isomorphic to an expansion** (Theorem 6.33, from the core's
Theorem 6.11(1), `EnrichedObject.expansionClass_surjective`): for `A ⊆ B` and `W` free of `A`,
every accepted interaction over `X + W` on `B` is isomorphic to the expansion of an accepted
interaction over `X ∖ A + W`. -/
theorem exists_accepted_iso_expand (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    {δ : TranscendentalSyntax.Interaction (κ ⊕ ι)} (hδ : (W.union X).Accepted B δ) :
    ∃ δ' : TranscendentalSyntax.Interaction (κ ⊕ EnrichedExecution X A),
      ∃ _ : (W.union (X.hide A)).Accepted B δ',
        Nonempty (InstanceIso (expand X.values (EnrichedExecution.rep X A) δ') δ) := by
  obtain ⟨c, hc⟩ := EnrichedObject.expansionClass_surjective hAB hW (EnrichedExecution.mk _ B δ hδ)
  obtain ⟨δ', hδ', rfl⟩ := EnrichedExecution.exists_mk _ B c
  rw [EnrichedObject.expansionClass_mk, EnrichedExecution.mk_eq_mk] at hc
  obtain ⟨e⟩ := hc
  exact ⟨δ', hδ', ⟨InstanceIso.ofIso e⟩⟩

/-! ### Symmetric classes -/

variable (X A W B) in
/-- Symmetric isomorphism of accepted interactions over `X ∖ A + W` on `B`. -/
def symmetricSetoid :
    Setoid {δ : TranscendentalSyntax.Interaction (κ ⊕ EnrichedExecution X A) //
      (W.union (X.hide A)).Accepted B δ} where
  r δ δ' := Nonempty (SymmetricIso X.values (EnrichedExecution.rep X A) δ.1 δ'.1)
  iseqv := ⟨fun δ => ⟨SymmetricIso.refl δ.1⟩, fun ⟨f⟩ => ⟨f.symm linksAtInstances_rep⟩,
    fun ⟨f⟩ ⟨g⟩ => ⟨f.trans linksAtInstances_rep g⟩⟩

variable (X A W B) in
/-- The **symmetric classes** (Definition 6.32): the accepted interactions over `X ∖ A + W` on `B`,
up to symmetric isomorphism. -/
def SymmetricClass : Type u :=
  Quotient (symmetricSetoid X A W B)

namespace SymmetricClass

/-- The symmetric class of an accepted interaction. -/
def mk (δ : TranscendentalSyntax.Interaction (κ ⊕ EnrichedExecution X A))
    (h : (W.union (X.hide A)).Accepted B δ) : SymmetricClass X A W B :=
  Quotient.mk _ ⟨δ, h⟩

theorem mk_eq_mk {h₁ : (W.union (X.hide A)).Accepted B δ₁}
    {h₂ : (W.union (X.hide A)).Accepted B δ₂} :
    mk δ₁ h₁ = mk δ₂ h₂ ↔ Nonempty (SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₂) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem exists_mk (s : SymmetricClass X A W B) : ∃ δ h, mk δ h = s := by
  obtain ⟨⟨δ, h⟩, rfl⟩ := Quotient.exists_rep s
  exact ⟨δ, h, rfl⟩

/-- **The map of symmetric classes** (Theorem 6.33(1)): the class of the expansion of a
representative. Symmetrically isomorphic interactions have isomorphic expansions, by `E`. -/
noncomputable def expansionClass (hAB : ∀ s, A s → B s) :
    SymmetricClass X A W B → EnrichedExecution (W.union X) B :=
  Quotient.lift
    (fun δ => EnrichedExecution.mk (W.union X) B (expand X.values (EnrichedExecution.rep X A) δ.1)
      (EnrichedObject.accepted_expand hAB δ.2))
    (fun δ δ' (h : Nonempty (SymmetricIso X.values (EnrichedExecution.rep X A) δ.1 δ'.1)) =>
      h.elim fun f => (EnrichedExecution.mk_eq_mk _ B).2
        ((isomorphic_iff_nonempty_instanceIso
          (linksAtInstances_of_admissible (EnrichedObject.accepted_expand hAB δ.2).admissible)
          (linksAtInstances_of_admissible (EnrichedObject.accepted_expand hAB δ'.2).admissible)).2
            ⟨f.acceptedExpansion δ.2 δ'.2⟩))

theorem expansionClass_mk (hAB : ∀ s, A s → B s) (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    expansionClass hAB (mk δ₁ h₁) =
      EnrichedExecution.mk (W.union X) B (expand X.values (EnrichedExecution.rep X A) δ₁)
        (EnrichedObject.accepted_expand hAB h₁) :=
  rfl

/-- Two accepted interactions with isomorphic expansions are symmetrically isomorphic, by the
fullness of `E`. -/
theorem expansionClass_injective (hAB : ∀ s, A s → B s) :
    Function.Injective (expansionClass (X := X) (W := W) hAB) := by
  intro s s' h
  obtain ⟨δ₁, h₁, rfl⟩ := exists_mk s
  obtain ⟨δ₂, h₂, rfl⟩ := exists_mk s'
  rw [expansionClass_mk, expansionClass_mk, EnrichedExecution.mk_eq_mk] at h
  obtain ⟨e⟩ := h
  obtain ⟨f, -⟩ := (SymmetricIso.acceptedExpansion_bijective hAB h₁ h₂).2 (InstanceIso.ofIso e)
  exact mk_eq_mk.2 ⟨f⟩

/-- Every class of `X + W` is the image of a symmetric class, when `W` is free of `A`. -/
theorem expansionClass_surjective (hAB : ∀ s, A s → B s) (hW : W.Avoids A) :
    Function.Surjective (expansionClass (X := X) (W := W) hAB) := by
  intro d
  obtain ⟨δ, hδ, rfl⟩ := EnrichedExecution.exists_mk _ B d
  obtain ⟨δ', hδ', ⟨f⟩⟩ := exists_accepted_iso_expand hAB hW hδ
  exact ⟨mk δ' hδ', (EnrichedExecution.mk_eq_mk _ B).2 ((isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_of_admissible (EnrichedObject.accepted_expand hAB hδ').admissible)
    (linksAtInstances_of_admissible hδ.admissible)).2 ⟨f⟩)⟩

/-- **Classes** (Theorem 6.33(1)): for `A ⊆ B` and `W` free of `A`, expansion induces a bijection
from the symmetric classes over `X ∖ A + W` on `B` onto the classes of `X + W` on `B`. -/
noncomputable def expansionEquiv (hAB : ∀ s, A s → B s) (hW : W.Avoids A) :
    SymmetricClass X A W B ≃ EnrichedExecution (W.union X) B :=
  Equiv.ofBijective _ ⟨expansionClass_injective hAB, expansionClass_surjective hAB hW⟩

@[simp] theorem expansionEquiv_apply (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (s : SymmetricClass X A W B) : expansionEquiv hAB hW s = expansionClass hAB s :=
  rfl

/-- The residual of a symmetric class: the residual of a representative, the same up to variants
for all representatives (`SymmetricIso.residual_variant`). -/
noncomputable def residual (s : SymmetricClass X A W B) : LabelledClause Symbol :=
  (W.union (X.hide A)).residual (Quotient.out s).1

/-- The resolvent of a symmetric class: the values of its residual. -/
noncomputable def resolvent (s : SymmetricClass X A W B) : Clause Symbol :=
  (residual s).values

theorem residual_mk (hAB : ∀ s, A s → B s) (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    LabelledClause.Variant ((W.union (X.hide A)).residual δ₁) (residual (mk δ₁ h₁)) := by
  obtain ⟨f⟩ := Quotient.mk_out (s := symmetricSetoid X A W B) (⟨δ₁, h₁⟩ :
    {δ : TranscendentalSyntax.Interaction (κ ⊕ EnrichedExecution X A) //
      (W.union (X.hide A)).Accepted B δ})
  exact (SymmetricIso.residual_variant hAB (Quotient.out (mk δ₁ h₁)).2 h₁ f).symm

/-- **The bijection keeps residuals up to variants** (Theorem 6.33(1)). -/
theorem residual_expansionClass (hAB : ∀ s, A s → B s) (s : SymmetricClass X A W B) :
    LabelledClause.Variant (EnrichedExecution.residual (W.union X) B (expansionClass hAB s))
      (residual s) := by
  obtain ⟨δ, h, rfl⟩ := exists_mk s
  rw [expansionClass_mk]
  exact ((EnrichedExecution.residual_mk _ B _ (EnrichedObject.accepted_expand hAB h)).symm.trans
    (EnrichedObject.residual_expand_variant hAB h)).trans (residual_mk hAB h)

/-- **Counts** (Theorem 6.33(1)): for every clause `η`, the symmetric classes whose resolvent is a
variant of `η` are in bijection with the classes in `U_η`. -/
noncomputable def withResolventEquiv (hAB : ∀ s, A s → B s) (hW : W.Avoids A)
    (η : Clause Symbol) :
    {s : SymmetricClass X A W B // Clause.Variant (resolvent s) η} ≃
      EnrichedExecution.WithResolvent (W.union X) B η :=
  (expansionEquiv hAB hW).subtypeEquiv fun s => by
    have h := (residual_expansionClass hAB s).values
    rw [EnrichedExecution.residual_values] at h
    exact ⟨fun h' => h.trans h', fun h' => h.symm.trans h'⟩

end SymmetricClass

/-! ### Automorphisms -/

/-- **Automorphisms** (Theorem 6.33(2)): for `A ⊆ B` and an accepted interaction `δ'` over
`X ∖ A + W` on `B`, `E` maps `Aut_sym(δ')` isomorphically onto `Aut(exp(δ'))`. -/
noncomputable def autMulEquiv (hAB : ∀ s, A s → B s) (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₁ ≃*
      InstanceIso (expand X.values (EnrichedExecution.rep X A) δ₁)
        (expand X.values (EnrichedExecution.rep X A) δ₁) :=
  MulEquiv.ofBijective
    ({ toFun := fun f => f.acceptedExpansion h₁ h₁
       map_one' := SymmetricIso.acceptedExpansion_refl h₁
       map_mul' := fun f g => SymmetricIso.acceptedExpansion_trans h₁ h₁ h₁ g f } :
      SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₁ →*
        InstanceIso (expand X.values (EnrichedExecution.rep X A) δ₁)
          (expand X.values (EnrichedExecution.rep X A) δ₁))
    (SymmetricIso.acceptedExpansion_bijective hAB h₁ h₁)

@[simp] theorem autMulEquiv_apply (hAB : ∀ s, A s → B s)
    (h₁ : (W.union (X.hide A)).Accepted B δ₁)
    (f : SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₁) :
    autMulEquiv hAB h₁ f = f.acceptedExpansion h₁ h₁ :=
  rfl

/-- `|Aut_sym(δ')| = |Aut(exp(δ'))|`. -/
theorem card_symmetricIso_self (hAB : ∀ s, A s → B s) (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    Nat.card (SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₁) =
      InstanceIso.autCard (expand X.values (EnrichedExecution.rep X A) δ₁) :=
  Nat.card_congr (autMulEquiv hAB h₁).toEquiv

/-! ### Fibres -/

/-- The symmetric class of a class of `X ∖ A + W`: isomorphic interactions are symmetrically
isomorphic, with identities at every instance. -/
noncomputable def toSymmetricClass :
    EnrichedExecution (W.union (X.hide A)) B → SymmetricClass X A W B :=
  Quotient.lift (fun δ => SymmetricClass.mk δ.1 δ.2)
    (fun δ δ' (h : TranscendentalSyntax.Interaction.Isomorphic δ.1 δ'.1) =>
      h.elim fun e => SymmetricClass.mk_eq_mk.2 ⟨SymmetricIso.ofInstanceIso (InstanceIso.ofIso e)⟩)

theorem toSymmetricClass_mk (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    toSymmetricClass (EnrichedExecution.mk _ B δ₁ h₁) = SymmetricClass.mk δ₁ h₁ :=
  rfl

/-- The map of symmetric classes after `toSymmetricClass` is the core's map `q`. -/
theorem expansionClass_toSymmetricClass (hAB : ∀ s, A s → B s)
    (c : EnrichedExecution (W.union (X.hide A)) B) :
    SymmetricClass.expansionClass hAB (toSymmetricClass c) =
      EnrichedObject.expansionClass X A W B hAB c := by
  obtain ⟨δ, h, rfl⟩ := EnrichedExecution.exists_mk _ B c
  rfl

/-- **Fibres** (Theorem 6.33(3)): two classes of `X ∖ A + W` on `B` have the same image under `q`
exactly when they lie in one symmetric class. -/
theorem expansionClass_eq_iff_toSymmetricClass_eq (hAB : ∀ s, A s → B s)
    (c c' : EnrichedExecution (W.union (X.hide A)) B) :
    EnrichedObject.expansionClass X A W B hAB c = EnrichedObject.expansionClass X A W B hAB c' ↔
      toSymmetricClass c = toSymmetricClass c' := by
  rw [← expansionClass_toSymmetricClass hAB c, ← expansionClass_toSymmetricClass hAB c']
  exact (SymmetricClass.expansionClass_injective hAB).eq_iff

/-- **The fibre of `q` over the class of `exp(δ')`** (Theorem 6.33(3)) is the set of classes
contained in the symmetric class of `δ'`. -/
theorem expansionClass_eq_expand_iff (hAB : ∀ s, A s → B s)
    (h₁ : (W.union (X.hide A)).Accepted B δ₁) (c : EnrichedExecution (W.union (X.hide A)) B) :
    EnrichedObject.expansionClass X A W B hAB c =
        EnrichedExecution.mk (W.union X) B (expand X.values (EnrichedExecution.rep X A) δ₁)
          (EnrichedObject.accepted_expand hAB h₁) ↔
      toSymmetricClass c = SymmetricClass.mk δ₁ h₁ := by
  rw [← EnrichedObject.expansionClass_mk hAB δ₁ h₁]
  exact expansionClass_eq_iff_toSymmetricClass_eq hAB c _

/-- **The first identity of Theorem 6.27(1), read on symmetric classes** (the paragraph after the
proof of Theorem 6.33): for `A ⊆ B` and an accepted `δ'` over `X ∖ A + W` on `B`,
`∑_{[δ''] ⊆ [δ']_sym} 1/|Aut(δ'')| = ∏_v |Aut(δ_{κ(v)})| / |Aut_sym(δ')|`, the sum over the classes
contained in the symmetric class of `δ'` and the product over its instances. -/
theorem finsum_inv_autCard_symmetricClass (hAB : ∀ s, A s → B s)
    (h₁ : (W.union (X.hide A)).Accepted B δ₁) :
    ∑ᶠ c : {c : EnrichedExecution (W.union (X.hide A)) B //
        toSymmetricClass c = SymmetricClass.mk δ₁ h₁},
      ((InstanceIso.autCard (EnrichedExecution.rep (W.union (X.hide A)) B c.1) : ℚ≥0))⁻¹ =
        (pieceAutProduct (EnrichedExecution.rep X A) δ₁ : ℚ≥0) /
          Nat.card (SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₁) := by
  set c₀ := EnrichedExecution.mk _ B δ₁ h₁
  have hfib := finsum_inv_autCard_fibre hAB (c₀ := c₀) rfl
  rw [← finsum_comp_equiv (Equiv.subtypeEquivRight fun c =>
    (expansionClass_eq_iff_toSymmetricClass_eq hAB c c₀).symm)] at hfib
  have hprod : hiddenAutProduct c₀ = pieceAutProduct (EnrichedExecution.rep X A) δ₁ := by
    obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso
      (linksAtInstances_of_admissible h₁.admissible)
      (linksAtInstances_of_admissible (EnrichedExecution.rep_accepted _ B c₀).admissible)).1
        (EnrichedExecution.isomorphic_rep _ B δ₁ h₁)
    unfold hiddenAutProduct pieceAutProduct
    exact f.prod_map_instances _
  have hcard : InstanceIso.autCard (EnrichedExecution.rep (W.union X) B
      (EnrichedObject.expansionClass X A W B hAB c₀)) =
        Nat.card (SymmetricIso X.values (EnrichedExecution.rep X A) δ₁ δ₁) := by
    rw [card_symmetricIso_self hAB h₁]
    exact InstanceIso.autCard_eq_of_isomorphic
      (linksAtInstances_of_admissible (EnrichedObject.accepted_expand hAB h₁).admissible)
      (linksAtInstances_of_admissible (EnrichedExecution.rep_accepted _ B _).admissible)
      (EnrichedExecution.isomorphic_rep _ B _ _)
  rw [hprod, hcard] at hfib
  exact hfib

end Hiding

end Contraction
