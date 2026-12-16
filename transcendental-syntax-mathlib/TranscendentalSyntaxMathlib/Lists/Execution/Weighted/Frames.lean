import Mathlib.Algebra.BigOperators.Fin
import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Automorphisms
import TranscendentalSyntax.Staging.Fibres

/-!
# Frames

The first paper at f4bcd4dd, the proof of Theorem 6.27 (weighted hiding adequacy): frames, the
contractions along them, orbits, stabilisers and the count, in the form of the paragraph after
the proof, which fixes one contraction and reads the others as its reattachments. This module
states them for arbitrary pieces over a staged programme, as the core's
`Staging/Reattachment.lean` states reattachments; `TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Adequacy`
applies them to hiding.

Fix an interaction `ε` over the staged programme `Staging.staged Ψ' Ψ rep`, admissible on `C`,
over pieces `rep k` that are exposed (`Staging.ExposedPieces`) and solvable, no two of them
isomorphic, as the representatives of the classes of an execution are.

* **Frames** (`Frame`). A frame of `ε` is an automorphism, on the instances (the package's
  `InstanceIso`), of the piece at each instance of `ε` (`pieceAt`: `rep k` at an instance of a
  piece `k`, the interaction with no instance at an instance of the rest). There are as many
  frames as the product, over the instances of `ε`, of the numbers of automorphisms of their
  pieces (`card_frame`, `pieceAutProduct`): the paper's `|F(Γ)| = ∏_j |Aut(δ_{κ_j})|`, with
  `ε` in the place of the contraction along the frame `π⁰` that the paragraph after the proof
  fixes. Read as the core's self-isomorphisms of the pieces (`Frame.isos`, the identity past the
  last instance), a frame gives the reattachment of `ε` along it (`Staging.reattach`), the
  paper's contraction along the frame. Every reattachment of `ε` is the reattachment along a
  frame (`reattach_isos_ofIsos`), because a reattachment reads its self-isomorphisms only on the
  instances (`reattach_congr`).
* **Isomorphisms of expansions, as one bijection** (`frameExpansionIso_injective`,
  `frameExpansionIso_surjective`). Let `ε₁` and `ε₂` be two such interactions. A frame `t` of `ε₁`
  and an isomorphism `ψ` from the reattachment of `ε₁` along `t` to `ε₂` give an isomorphism from
  the expansion of `ε₁` to the expansion of `ε₂` (`frameExpansionIso`): the core's isomorphism of
  a reattachment on each copy (`Staging.reattachIso`), then the expansion of `ψ`
  (`Staging.expandIso`). Every isomorphism between these two expansions arises so from exactly
  one pair `(t, ψ)`. Its restrictions to the copies (`Staging.pieceRestrictions`) give `t`, and
  it then descends to `ψ` through the map of copies (`copyImageIso`, the isomorphism that the
  core's `Staging.isomorphic_of_expand_fix` builds, kept here as data).
* **Orbits and stabilisers.** Take for `ε₂` the reattachment of `ε` along a frame `t₀`. The
  expansion of `ε` is the paper's `Γ`, up to isomorphism; the frames `t` whose reattachment is
  isomorphic to that along `t₀` are the orbit of `t₀`, and the automorphisms `ψ` of the
  reattachment along `t₀` are its stabiliser. For two different interactions, the pairs
  `(t, ψ)` are the symmetric isomorphisms of the first paper at 0a8a6b16 (Definition 6.32), and
  the bijection is the step of the proof of its Theorem 6.33 (symmetric hiding adequacy) that
  `TranscendentalSyntaxMathlib.Lists.Execution.Symmetric.Adequacy` formalises.
* **The count** (`card_isomorphic_mul_autCard`): the frames whose reattachment is isomorphic to
  that along `t`, times the number of automorphisms of that reattachment, are as many as the
  automorphisms of the expansion of `ε`. This is the orbit–stabiliser theorem of the proof,
  obtained by counting the pairs `(t, ψ)` instead of through a group action.
-/

namespace Contraction

open TranscendentalSyntax Staging

universe u u' w v

namespace InstanceIso

variable {ι : Type u} {δ δ' : TranscendentalSyntax.Interaction ι}

/-- Two isomorphisms on the instances are equal when their extensions agree on the instances. -/
theorem ext_extend {f g : InstanceIso δ δ'}
    (h : ∀ n < δ.instances.length, extend f.toEquiv n = extend g.toEquiv n) : f = g :=
  ext (Equiv.ext fun n => Fin.ext (by
    have := h n n.2
    rwa [extend_of_lt _ n.2, extend_of_lt _ n.2] at this))

/-- Between two isomorphic interactions there are as many isomorphisms as automorphisms of
either. -/
theorem card_eq_autCard (f₀ : InstanceIso δ δ') : Nat.card (InstanceIso δ δ') = autCard δ' :=
  Nat.card_congr
    { toFun := fun f => f₀.symm.trans f
      invFun := fun g => f₀.trans g
      left_inv := fun f => ext (Equiv.ext fun n => by simp)
      right_inv := fun g => ext (Equiv.ext fun n => by simp) }

/-- The interaction with no instance has exactly one automorphism. -/
theorem autCard_nil : autCard (⟨[], []⟩ : TranscendentalSyntax.Interaction ι) = 1 := by
  rw [autCard, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun f g => ext (Equiv.ext fun n => absurd n.2 (by simp))⟩, ⟨refl _⟩⟩

end InstanceIso

/-! ## Frames -/

section Frames

variable {ι : Type u} {ι' : Type u'} {K : Type w}

/-- The piece at an instance of a staged interaction: `rep k` at an instance of a piece `k`, and
the interaction with no instance at an instance of the rest. -/
def pieceAt (rep : K → TranscendentalSyntax.Interaction ι) :
    ι' ⊕ K → TranscendentalSyntax.Interaction ι
  | .inl _ => ⟨[], []⟩
  | .inr k => rep k

/-- A **frame** of a staged interaction `ε`: an automorphism, on the instances, of the piece at
each instance of `ε`. -/
def Frame (rep : K → TranscendentalSyntax.Interaction ι)
    (ε : TranscendentalSyntax.Interaction (ι' ⊕ K)) : Type :=
  ∀ n : Fin ε.instances.length,
    InstanceIso (pieceAt rep ε.instances[n]) (pieceAt rep ε.instances[n])

instance (rep : K → TranscendentalSyntax.Interaction ι)
    (ε : TranscendentalSyntax.Interaction (ι' ⊕ K)) : Finite (Frame rep ε) := by
  unfold Frame
  infer_instance

/-- The product, over the instances of `ε`, of the numbers of automorphisms of their pieces (`1`
at an instance of the rest): the number of frames of `ε`. -/
noncomputable def pieceAutProduct (rep : K → TranscendentalSyntax.Interaction ι)
    (ε : TranscendentalSyntax.Interaction (ι' ⊕ K)) : ℕ :=
  (ε.instances.map (Sum.elim (fun _ => 1) fun k => InstanceIso.autCard (rep k))).prod

variable {rep : K → TranscendentalSyntax.Interaction ι}

theorem autCard_pieceAt (s : ι' ⊕ K) :
    InstanceIso.autCard (pieceAt rep s) =
      Sum.elim (fun _ => 1) (fun k => InstanceIso.autCard (rep k)) s := by
  cases s with
  | inl _ => exact InstanceIso.autCard_nil
  | inr _ => rfl

/-- **The number of frames** is the product of the numbers of automorphisms of the pieces. -/
theorem card_frame (ε : TranscendentalSyntax.Interaction (ι' ⊕ K)) :
    Nat.card (Frame rep ε) = pieceAutProduct rep ε := by
  unfold Frame pieceAutProduct
  rw [Nat.card_pi, ← Fin.prod_univ_fun_getElem]
  exact Finset.prod_congr rfl fun n _ => autCard_pieceAt _

/-- An automorphism of the piece at an instance of a piece `k`, as the core's self-isomorphism
of `rep k`, the identity past the last instance. -/
def pieceAutToIso (hl : ∀ k, LinksAtInstances (rep k)) :
    (s : ι' ⊕ K) → InstanceIso (pieceAt rep s) (pieceAt rep s) → (k : K) → s = .inr k →
      TranscendentalSyntax.Interaction.Iso (rep k) (rep k)
  | .inl _, _, _, h => (Sum.inl_ne_inr h).elim
  | .inr _, f, _, rfl => f.toIso (hl _) (hl _)

theorem pieceAutToIso_toFun (hl : ∀ k, LinksAtInstances (rep k)) {s : ι' ⊕ K}
    (f : InstanceIso (pieceAt rep s) (pieceAt rep s)) {k : K} (h : s = .inr k) :
    (pieceAutToIso hl s f k h).toFun = InstanceIso.extend f.toEquiv := by
  subst h
  rfl

/-- The automorphism of the piece at an instance that a self-isomorphism of `rep k` restricts
to, at an instance of the piece `k`. -/
def pieceAutOfIso : (s : ι' ⊕ K) →
    (∀ k, s = .inr k → TranscendentalSyntax.Interaction.Iso (rep k) (rep k)) →
      InstanceIso (pieceAt rep s) (pieceAt rep s)
  | .inl _, _ => InstanceIso.refl _
  | .inr k, g => InstanceIso.ofIso (g k rfl)

theorem extend_pieceAutOfIso {s : ι' ⊕ K}
    (g : ∀ k, s = .inr k → TranscendentalSyntax.Interaction.Iso (rep k) (rep k)) {k : K}
    (h : s = .inr k) {m : ℕ} (hm : m < (rep k).instances.length) :
    InstanceIso.extend (pieceAutOfIso s g).toEquiv m = (g k h).toFun m := by
  subst h
  exact InstanceIso.extend_of_lt (δ₁ := pieceAt rep (.inr k)) _ hm

theorem pieceAut_eq_of_inl {s : ι' ⊕ K} {j : ι'} (h : s = .inl j)
    (f g : InstanceIso (pieceAt rep s) (pieceAt rep s)) : f = g := by
  subst h
  exact InstanceIso.ext (Equiv.ext fun n => absurd n.2 (by simp [pieceAt]))

theorem pieceAut_eq_of_inr {s : ι' ⊕ K} {k : K} (h : s = .inr k)
    {f g : InstanceIso (pieceAt rep s) (pieceAt rep s)}
    (hfg : ∀ m < (rep k).instances.length,
      InstanceIso.extend f.toEquiv m = InstanceIso.extend g.toEquiv m) : f = g := by
  subst h
  exact InstanceIso.ext_extend hfg

/-- A frame as the core's self-isomorphisms of the pieces, as reattachments take them: at an
instance `n` of a piece `k`, the automorphism of the frame there; the identity elsewhere. -/
noncomputable def Frame.isos (hl : ∀ k, LinksAtInstances (rep k))
    {ε : TranscendentalSyntax.Interaction (ι' ⊕ K)} (t : Frame rep ε) (n : ℕ) (k : K) :
    TranscendentalSyntax.Interaction.Iso (rep k) (rep k) := by
  classical
  exact if h : ∃ hn : n < ε.instances.length, ε.instances[n] = .inr k then
    pieceAutToIso hl _ (t ⟨n, h.1⟩) k h.2
  else TranscendentalSyntax.Interaction.Iso.refl _

theorem Frame.isos_toFun (hl : ∀ k, LinksAtInstances (rep k))
    {ε : TranscendentalSyntax.Interaction (ι' ⊕ K)} (t : Frame rep ε) {n : ℕ}
    (hn : n < ε.instances.length) {k : K} (hk : ε.instances[n] = .inr k) :
    (t.isos hl n k).toFun = InstanceIso.extend (t ⟨n, hn⟩).toEquiv := by
  unfold Frame.isos
  rw [dite_eq_left ⟨hn, hk⟩]
  exact pieceAutToIso_toFun hl (t ⟨n, hn⟩) hk

theorem Frame.isos_toFun_of_getElem? (hl : ∀ k, LinksAtInstances (rep k))
    {ε : TranscendentalSyntax.Interaction (ι' ⊕ K)} (t : Frame rep ε) {n : ℕ} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) :
    (t.isos hl n k).toFun =
      InstanceIso.extend (t ⟨n, (List.getElem?_eq_some_iff.1 hs).1⟩).toEquiv :=
  t.isos_toFun hl _ (List.getElem?_eq_some_iff.1 hs).2

/-- The frame of self-isomorphisms of the pieces: at an instance `n` of a piece `k`, the
restriction of `α n k` to the instances. -/
def Frame.ofIsos (ε : TranscendentalSyntax.Interaction (ι' ⊕ K))
    (α : ℕ → ∀ k, TranscendentalSyntax.Interaction.Iso (rep k) (rep k)) : Frame rep ε :=
  fun n => pieceAutOfIso ε.instances[n] fun k _ => α n k

theorem Frame.isos_ofIsos_toFun (hl : ∀ k, LinksAtInstances (rep k))
    {ε : TranscendentalSyntax.Interaction (ι' ⊕ K)}
    (α : ℕ → ∀ k, TranscendentalSyntax.Interaction.Iso (rep k) (rep k)) {n : ℕ} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) {m : ℕ} (hm : m < (rep k).instances.length) :
    ((Frame.ofIsos ε α).isos hl n k).toFun m = (α n k).toFun m := by
  rw [Frame.isos_toFun_of_getElem? hl _ hs]
  exact extend_pieceAutOfIso _ (List.getElem?_eq_some_iff.1 hs).2 hm

end Frames

/-! ## Reattachments along frames -/

section Reattach

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}
  {Ψ : ι → Clause Symbol} {rep : K → TranscendentalSyntax.Interaction ι}

/-- A self-isomorphism moves positions as its map on the instances says. -/
theorem movePosition_congr {δ : TranscendentalSyntax.Interaction ι}
    {e e' : TranscendentalSyntax.Interaction.Iso δ δ}
    (h : ∀ m < δ.instances.length, e.toFun m = e'.toFun m) (p : ℕ) :
    movePosition Ψ e p = movePosition Ψ e' p := by
  cases hu : (δ.unlinked Ψ)[p]? with
  | none => rw [movePosition_of_none e hu, movePosition_of_none e' hu]
  | some u =>
      rw [movePosition_of_getElem? e hu, movePosition_of_getElem? e' hu]
      have hlt := TranscendentalSyntax.Interaction.inst_lt_of_mem_unlinked
        (List.mem_of_getElem? hu)
      simp only [Occurrence.relabel, h _ hlt]

/-- **A reattachment reads its self-isomorphisms only on the instances** of the pieces at the
instances of `ε`. -/
theorem reattach_congr {ε : TranscendentalSyntax.Interaction (ι' ⊕ K)}
    {α α' : ℕ → ∀ k, TranscendentalSyntax.Interaction.Iso (rep k) (rep k)}
    (h : ∀ n k, ε.instances[n]? = some (.inr k) →
      ∀ m < (rep k).instances.length, (α n k).toFun m = (α' n k).toFun m) :
    reattach Ψ rep ε α = reattach Ψ rep ε α' := by
  have ho : ∀ o, reattachOccurrence Ψ rep ε α o = reattachOccurrence Ψ rep ε α' o := by
    intro o
    obtain ⟨n, p⟩ := o
    cases hs : ε.instances[n]? with
    | none => rw [reattachOccurrence_none hs, reattachOccurrence_none hs]
    | some s =>
        cases s with
        | inl j => rw [reattachOccurrence_inl hs, reattachOccurrence_inl hs]
        | inr k =>
            rw [reattachOccurrence_inr hs, reattachOccurrence_inr hs,
              movePosition_congr (h n k hs)]
  unfold reattach
  simp only [ho]

/-- **Every reattachment is the reattachment along a frame.** -/
theorem reattach_isos_ofIsos (hl : ∀ k, LinksAtInstances (rep k))
    {ε : TranscendentalSyntax.Interaction (ι' ⊕ K)}
    (α : ℕ → ∀ k, TranscendentalSyntax.Interaction.Iso (rep k) (rep k)) :
    reattach Ψ rep ε ((Frame.ofIsos ε α).isos hl) = reattach Ψ rep ε α :=
  reattach_congr fun _ _ hs _ hm => Frame.isos_ofIsos_toFun hl α hs hm

variable {A : Symbol → Prop}

/-- The links of exposed pieces join instances. -/
theorem linksAtInstances_pieces (hp : ExposedPieces Ψ rep A) (k : K) :
    LinksAtInstances (rep k) :=
  linksAtInstances_of_admissible (hp.admissible k)

end Reattach

/-! ## Isomorphisms of expansions that fix the copies -/

section Descent

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v} [DecidableEq Symbol]
  {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → TranscendentalSyntax.Interaction ι} {A C : Symbol → Prop}
  {ε₁ ε₂ : TranscendentalSyntax.Interaction (ι' ⊕ K)}

/-- When an isomorphism of expansions fixes, on each copy, the instances of the unlinked
occurrences of the piece, so does its inverse (the step `hfix'` of the core's
`Staging.isomorphic_of_expand_fix`). -/
theorem pieceFun_symm_of_fix (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', TranscendentalSyntax.Interaction.Isomorphic (rep k) (rep k') → k = k')
    (e : TranscendentalSyntax.Interaction.Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂))
    (hfix : ∀ (n : ℕ) (k : K), ε₁.instances[n]? = some (.inr k) →
      ∀ u ∈ (rep k).unlinked Ψ, pieceFun e n u.inst = u.inst)
    (n' : ℕ) (k : K) (hn' : ε₂.instances[n']? = some (.inr k)) (u : Occurrence)
    (hu : u ∈ (rep k).unlinked Ψ) :
    pieceFun e.symm n' u.inst = u.inst := by
  have hn'lt := (List.getElem?_eq_some_iff.1 hn').1
  obtain ⟨n, hnd⟩ : ∃ n, copyImage e.symm n' = n := ⟨_, rfl⟩
  have hback : copyImage e n = n' := by
    have := copyImage_symm hp hAC hε₂ hε₁ e.symm hn'lt
    rw [hnd] at this
    exact this
  have hn : ε₁.instances[n]? = some (.inr k) := by
    rw [← hnd, label_copyImage hp hAC hε₂ hε₁ hinj e.symm hn'lt]
    exact hn'
  have h := hfix n k hn u hu
  have := pieceFun_symm hp hAC hε₁ hε₂ e hn (m := u.inst)
    (by simpa using TranscendentalSyntax.Interaction.inst_lt_of_mem_unlinked hu)
  rw [h, hback] at this
  exact this

/-- **The isomorphism of staged interactions under an isomorphism of expansions that fixes the
copies**: the map of copies `Staging.copyImage e`, an isomorphism when `e` fixes, on each copy,
the instances of the unlinked occurrences of the piece. This is the isomorphism of the core's
`Staging.isomorphic_of_expand_fix`, kept as data. -/
def copyImageIso (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', TranscendentalSyntax.Interaction.Isomorphic (rep k) (rep k') → k = k')
    (e : TranscendentalSyntax.Interaction.Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂))
    (hfix : ∀ (n : ℕ) (k : K), ε₁.instances[n]? = some (.inr k) →
      ∀ u ∈ (rep k).unlinked Ψ, pieceFun e n u.inst = u.inst) :
    TranscendentalSyntax.Interaction.Iso ε₁ ε₂ where
  toFun := copyImage e
  invFun := copyImage e.symm
  toFun_lt _ hn := copyImage_lt hp hAC hε₁ hε₂ e hn
  invFun_lt _ hn := copyImage_lt hp hAC hε₂ hε₁ e.symm hn
  left_inv _ hn := copyImage_symm hp hAC hε₁ hε₂ e hn
  right_inv _ hn := copyImage_symm hp hAC hε₂ hε₁ e.symm hn
  label _ hn := label_copyImage hp hAC hε₁ hε₂ hinj e hn
  links_fwd _ hl := links_copyImage hp hAC hε₁ hε₂ hinj e hfix hl
  links_bwd _ hl := links_copyImage hp hAC hε₂ hε₁ hinj e.symm
    (pieceFun_symm_of_fix hp hAC hε₁ hε₂ hinj e hfix) hl

end Descent

/-! ## Isomorphisms of expansions from frames, and the count -/

section Count

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v} [DecidableEq Symbol]
  {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → TranscendentalSyntax.Interaction ι} {A C : Symbol → Prop}
  {ε ε₁ ε₂ : TranscendentalSyntax.Interaction (ι' ⊕ K)}

/-- The isomorphism from the expansion of `ε₁` to the expansion of `ε₂` that a frame `t` of `ε₁`
and an isomorphism `ψ` from the reattachment of `ε₁` along `t` to `ε₂` give: the isomorphism of
the reattachment along `t` on each copy, then the expansion of `ψ`. -/
noncomputable def frameExpansionIso (hp : ExposedPieces Ψ rep A)
    (hsol : ∀ k, (rep k).Solvable Ψ) (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C)
    (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C) (t : Frame rep ε₁)
    (ψ : InstanceIso (reattach Ψ rep ε₁ (t.isos (linksAtInstances_pieces hp))) ε₂) :
    InstanceIso (expand Ψ rep ε₁) (expand Ψ rep ε₂) :=
  InstanceIso.ofIso ((reattachIso hε₁ hp.admissible (t.isos (linksAtInstances_pieces hp))).trans
    (expandIso (ψ.toIso (linksAtInstances_of_admissible (admissible_reattach hsol hε₁ _))
        (linksAtInstances_of_admissible hε₂))
      (fun _ ho => (admissible_reattach hsol hε₁ _).exists_item ho)
      (fun _ ho => hε₂.exists_item ho)
      (fun k _ hu => (hp.admissible k).inst_lt_of_mem_endpoints hu)))

/-- Where `frameExpansionIso` sends the instances of the copy at an instance `n` of a piece `k`:
into the copy at the image of `n` under `ψ`, moved within it by the automorphism of `t` at `n`. -/
theorem frameExpansionIso_apply_inr (hp : ExposedPieces Ψ rep A)
    (hsol : ∀ k, (rep k).Solvable Ψ) (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C)
    (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C) (t : Frame rep ε₁)
    (ψ : InstanceIso (reattach Ψ rep ε₁ (t.isos (linksAtInstances_pieces hp))) ε₂) {n m : ℕ}
    {k : K} (hs : ε₁.instances[n]? = some (.inr k)) (hm : m < (rep k).instances.length)
    (hN : offset rep ε₁ n + m < (expand Ψ rep ε₁).instances.length) :
    ((frameExpansionIso hp hsol hε₁ hε₂ t ψ).toEquiv ⟨offset rep ε₁ n + m, hN⟩ : ℕ) =
      offset rep ε₂ (InstanceIso.extend ψ.toEquiv n) +
        (t.isos (linksAtInstances_pieces hp) n k).toFun m := by
  rw [frameExpansionIso, InstanceIso.ofIso_toEquiv_apply]
  show expandMap rep _ (copyRelabel rep ε₁
    (fun n k => (t.isos (linksAtInstances_pieces hp) n k).toFun) (offset rep ε₁ n + m)) = _
  rw [copyRelabel_inr hs hm]
  exact expandMap_offset (ε := reattach Ψ rep ε₁ (t.isos (linksAtInstances_pieces hp))) _ hs
    (by simpa using (t.isos (linksAtInstances_pieces hp) n k).toFun_lt m hm)

/-- Where `frameExpansionIso` sends the instance of the block at an instance `n` of the rest: to
the block at the image of `n` under `ψ`. -/
theorem frameExpansionIso_apply_inl (hp : ExposedPieces Ψ rep A)
    (hsol : ∀ k, (rep k).Solvable Ψ) (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C)
    (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C) (t : Frame rep ε₁)
    (ψ : InstanceIso (reattach Ψ rep ε₁ (t.isos (linksAtInstances_pieces hp))) ε₂) {n : ℕ}
    {j : ι'} (hs : ε₁.instances[n]? = some (.inl j))
    (hN : offset rep ε₁ n < (expand Ψ rep ε₁).instances.length) :
    ((frameExpansionIso hp hsol hε₁ hε₂ t ψ).toEquiv ⟨offset rep ε₁ n, hN⟩ : ℕ) =
      offset rep ε₂ (InstanceIso.extend ψ.toEquiv n) := by
  rw [frameExpansionIso, InstanceIso.ofIso_toEquiv_apply]
  show expandMap rep _ (copyRelabel rep ε₁
    (fun n k => (t.isos (linksAtInstances_pieces hp) n k).toFun) (offset rep ε₁ n)) = _
  rw [copyRelabel_inl hs]
  have := expandMap_offset (ε := reattach Ψ rep ε₁ (t.isos (linksAtInstances_pieces hp)))
    (rep := rep) (ψ.toIso (linksAtInstances_of_admissible (admissible_reattach hsol hε₁ _))
        (linksAtInstances_of_admissible hε₂)) hs (m := 0) (by simp)
  rw [Nat.add_zero, Nat.add_zero] at this
  exact this

/-- **Distinct pairs give distinct isomorphisms of expansions**: an isomorphism given by
`frameExpansionIso` determines, copy by copy, the image of each instance under `ψ` and the
automorphism of `t` there. -/
theorem frameExpansionIso_injective (hp : ExposedPieces Ψ rep A)
    (hsol : ∀ k, (rep k).Solvable Ψ) (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C)
    (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C) :
    Function.Injective (fun p : (t : Frame rep ε₁) ×
        InstanceIso (reattach Ψ rep ε₁ (t.isos (linksAtInstances_pieces hp))) ε₂ =>
      frameExpansionIso hp hsol hε₁ hε₂ p.1 p.2) := by
  rintro ⟨t₁, ψ₁⟩ ⟨t₂, ψ₂⟩ h
  have hval : ∀ N (hN : N < (expand Ψ rep ε₁).instances.length),
      ((frameExpansionIso hp hsol hε₁ hε₂ t₁ ψ₁).toEquiv ⟨N, hN⟩ : ℕ) =
        ((frameExpansionIso hp hsol hε₁ hε₂ t₂ ψ₂).toEquiv ⟨N, hN⟩ : ℕ) := fun N hN => by
    simp only at h
    rw [h]
  have key : ∀ n (hn : n < ε₁.instances.length),
      InstanceIso.extend ψ₁.toEquiv n = InstanceIso.extend ψ₂.toEquiv n ∧
        ∀ k, ε₁.instances[n]? = some (.inr k) → ∀ m < (rep k).instances.length,
          (t₁.isos (linksAtInstances_pieces hp) n k).toFun m =
            (t₂.isos (linksAtInstances_pieces hp) n k).toFun m := by
    intro n hn
    obtain ⟨s, hs⟩ : ∃ s, ε₁.instances[n]? = some s := ⟨_, List.getElem?_eq_getElem hn⟩
    have hs₁ := getElem?_toFun (ψ₁.toIso (linksAtInstances_of_admissible
      (admissible_reattach hsol hε₁ _)) (linksAtInstances_of_admissible hε₂)) hs
    have hs₂ := getElem?_toFun (ψ₂.toIso (linksAtInstances_of_admissible
      (admissible_reattach hsol hε₁ _)) (linksAtInstances_of_admissible hε₂)) hs
    cases s with
    | inl j =>
        have hN := offset_add_lt_length (Ψ := Ψ) (rep := rep) hs (m := 0) (by simp)
        rw [Nat.add_zero] at hN
        have h₀ := hval _ hN
        rw [frameExpansionIso_apply_inl hp hsol hε₁ hε₂ t₁ ψ₁ hs,
          frameExpansionIso_apply_inl hp hsol hε₁ hε₂ t₂ ψ₂ hs] at h₀
        exact ⟨(offset_add_inj (m := 0) (m' := 0) rep hs₁ (by simp) hs₂ (by simp) h₀).1,
          fun k hk => by simp [hs] at hk⟩
    | inr k =>
        have hk0 : 0 < (rep k).instances.length :=
          List.length_pos_iff.2 (hp.admissible k).nonempty
        have hboth : ∀ m < (rep k).instances.length,
            InstanceIso.extend ψ₁.toEquiv n = InstanceIso.extend ψ₂.toEquiv n ∧
              (t₁.isos (linksAtInstances_pieces hp) n k).toFun m =
                (t₂.isos (linksAtInstances_pieces hp) n k).toFun m := by
          intro m hm
          have hN := offset_add_lt_length (Ψ := Ψ) (rep := rep) hs (m := m) (by simpa using hm)
          have h₀ := hval _ hN
          rw [frameExpansionIso_apply_inr hp hsol hε₁ hε₂ t₁ ψ₁ hs hm,
            frameExpansionIso_apply_inr hp hsol hε₁ hε₂ t₂ ψ₂ hs hm] at h₀
          exact offset_add_inj rep hs₁
            (by simpa using (t₁.isos (linksAtInstances_pieces hp) n k).toFun_lt m hm) hs₂
            (by simpa using (t₂.isos (linksAtInstances_pieces hp) n k).toFun_lt m hm) h₀
        refine ⟨(hboth 0 hk0).1, fun k' hk' m hm => ?_⟩
        rw [hs] at hk'
        cases hk'
        exact (hboth m hm).2
  have ht : t₁ = t₂ := by
    funext n
    obtain ⟨s, hs⟩ : ∃ s, ε₁.instances[n] = s := ⟨_, rfl⟩
    cases s with
    | inl j => exact pieceAut_eq_of_inl hs _ _
    | inr k =>
        refine pieceAut_eq_of_inr hs fun m hm => ?_
        have hs' : ε₁.instances[(n : ℕ)]? = some (.inr k) :=
          List.getElem?_eq_some_iff.2 ⟨n.2, hs⟩
        rw [← Frame.isos_toFun (linksAtInstances_pieces hp) t₁ n.2 hs,
          ← Frame.isos_toFun (linksAtInstances_pieces hp) t₂ n.2 hs]
        exact (key n n.2).2 k hs' m hm
  subst ht
  have hψ : ψ₁ = ψ₂ := InstanceIso.ext_extend fun n hn => (key n hn).1
  subst hψ
  rfl

/-- **Every isomorphism of the expansions comes from a pair**: its restrictions to the copies
are a frame `t`, and composed with the inverse of the isomorphism of the reattachment along `t`
on each copy, it fixes every copy and descends to an isomorphism `ψ` from the reattachment along
`t` to `ε₂`. -/
theorem frameExpansionIso_surjective (hp : ExposedPieces Ψ rep A)
    (hsol : ∀ k, (rep k).Solvable Ψ) (hAC : ∀ x, A x → C x)
    (hinj : ∀ k k', TranscendentalSyntax.Interaction.Isomorphic (rep k) (rep k') → k = k')
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C) :
    Function.Surjective (fun p : (t : Frame rep ε₁) ×
        InstanceIso (reattach Ψ rep ε₁ (t.isos (linksAtInstances_pieces hp))) ε₂ =>
      frameExpansionIso hp hsol hε₁ hε₂ p.1 p.2) := by
  intro f
  have hlE : LinksAtInstances (expand Ψ rep ε₁) :=
    linksAtInstances_of_admissible (admissible_expand hAC hε₁ hp.admissible)
  have hlE₂ : LinksAtInstances (expand Ψ rep ε₂) :=
    linksAtInstances_of_admissible (admissible_expand hAC hε₂ hp.admissible)
  set e := f.toIso hlE hlE₂ with he_def
  set t : Frame rep ε₁ := Frame.ofIsos ε₁ (pieceRestrictions hp hAC hε₁ hε₂ hinj e) with ht
  have hRt := admissible_reattach hsol hε₁ (t.isos (linksAtInstances_pieces hp))
  set E' := (reattachIso hε₁ hp.admissible (t.isos (linksAtInstances_pieces hp))).symm.trans e
    with hE'_def
  have hisos : ∀ n k, ε₁.instances[n]? = some (.inr k) → ∀ x < (rep k).instances.length,
      (t.isos (linksAtInstances_pieces hp) n k).toFun x = pieceFun e n x := by
    intro n k hs x hx
    rw [ht, Frame.isos_ofIsos_toFun _ _ hs hx, pieceRestrictions_toFun hp hAC hε₁ hε₂ hinj e hs]
  have hE' : ∀ N, E'.toFun N = e.toFun (copyRelabel rep ε₁
      (fun n k => (t.isos (linksAtInstances_pieces hp) n k).invFun) N) := fun _ => rfl
  have hval : ∀ n (s : ι' ⊕ K), ε₁.instances[n]? = some s → ∀ m < width rep s,
      E'.toFun (offset rep ε₁ n + m) = offset rep ε₂ (copyImage e n) + m := by
    intro n s hs m hm
    rw [hE']
    cases s with
    | inl j =>
        have h0 : m = 0 := by simpa using hm
        subst h0
        rw [Nat.add_zero, Nat.add_zero, copyRelabel_inl hs]
        obtain ⟨s', hs', hm', he⟩ := toFun_offset_add hp hAC hε₁ hε₂ e hs (m := 0) (by simp)
        have hlab := label_copyImage hp hAC hε₁ hε₂ hinj e (List.getElem?_eq_some_iff.1 hs).1
        rw [hs] at hlab
        rw [hlab] at hs'
        cases hs'
        have h0 : pieceFun e n 0 = 0 := by simpa using hm'
        rw [Nat.add_zero] at he
        rw [he, h0]
        rfl
    | inr k =>
        have hm' : m < (rep k).instances.length := by simpa using hm
        rw [copyRelabel_inr hs hm']
        have hinv := (t.isos (linksAtInstances_pieces hp) n k).invFun_lt m hm'
        obtain ⟨s', hs', hm'', he⟩ := toFun_offset_add hp hAC hε₁ hε₂ e hs
          (m := (t.isos (linksAtInstances_pieces hp) n k).invFun m) (by simpa using hinv)
        rw [he, ← hisos n k hs _ hinv, (t.isos (linksAtInstances_pieces hp) n k).right_inv m hm']
  have hfix : ∀ (n : ℕ) (k : K),
      (reattach Ψ rep ε₁ (t.isos (linksAtInstances_pieces hp))).instances[n]? = some (.inr k) →
        ∀ u ∈ (rep k).unlinked Ψ, pieceFun E' n u.inst = u.inst := by
    intro n k hs u hu
    have hs₀ : ε₁.instances[n]? = some (.inr k) := hs
    have hlt := TranscendentalSyntax.Interaction.inst_lt_of_mem_unlinked hu
    have hlab := label_copyImage hp hAC hε₁ hε₂ hinj e (List.getElem?_eq_some_iff.1 hs₀).1
    rw [hs₀] at hlab
    have hloc := locate_offset rep hlab (m := u.inst) (by simpa using hlt)
    show (locate (widths rep ε₂) (E'.toFun (offset rep ε₁ n + u.inst))).2 = u.inst
    rw [hval n _ hs₀ u.inst (by simpa using hlt)]
    exact congrArg Prod.snd hloc
  have hcopy : ∀ n < ε₁.instances.length, copyImage E' n = copyImage e n := by
    intro n hn
    obtain ⟨s, hs⟩ : ∃ s, ε₁.instances[n]? = some s := ⟨_, List.getElem?_eq_getElem hn⟩
    have hlab := label_copyImage hp hAC hε₁ hε₂ hinj e hn
    rw [hs] at hlab
    have h0 := hval n s hs 0 (width_pos hp s)
    have hc := copyOf_offset_add (rep := rep) hlab (m := 0) (width_pos hp s)
    show copyOf rep ε₂ (E'.toFun (offset rep ε₁ n + 0)) = _
    rw [h0]
    exact hc
  refine ⟨⟨t, InstanceIso.ofIso (copyImageIso hp hAC hRt hε₂ hinj E' hfix)⟩, ?_⟩
  show frameExpansionIso hp hsol hε₁ hε₂ t _ = f
  apply InstanceIso.ext
  apply Equiv.ext
  rintro ⟨N, hNlt⟩
  apply Fin.ext
  obtain ⟨n, s, hs, m, hm, rfl⟩ := exists_block (Ψ := Ψ) hNlt
  have hn := (List.getElem?_eq_some_iff.1 hs).1
  have hψ : InstanceIso.extend
      (InstanceIso.ofIso (copyImageIso hp hAC hRt hε₂ hinj E' hfix)).toEquiv n =
        copyImage e n :=
    (InstanceIso.extend_of_lt _
      (show n < (reattach Ψ rep ε₁ (t.isos (linksAtInstances_pieces hp))).instances.length
        from hn)).trans (hcopy n hn)
  obtain ⟨s', hs', hm', he⟩ := toFun_offset_add hp hAC hε₁ hε₂ e hs hm
  cases s with
  | inl j =>
      have h0 : m = 0 := by simpa using hm
      subst h0
      have hlab := label_copyImage hp hAC hε₁ hε₂ hinj e hn
      rw [hs] at hlab
      rw [hlab] at hs'
      cases hs'
      have hp0 : pieceFun e n 0 = 0 := by simpa using hm'
      calc ((frameExpansionIso hp hsol hε₁ hε₂ t _).toEquiv ⟨offset rep ε₁ n + 0, hNlt⟩ : ℕ)
          = offset rep ε₂ (InstanceIso.extend
              (InstanceIso.ofIso (copyImageIso hp hAC hRt hε₂ hinj E' hfix)).toEquiv n) :=
            frameExpansionIso_apply_inl hp hsol hε₁ hε₂ t _ hs hNlt
        _ = offset rep ε₂ (copyImage e n) + pieceFun e n 0 := by rw [hψ, hp0]; rfl
        _ = e.toFun (offset rep ε₁ n + 0) := he.symm
        _ = (f.toEquiv ⟨offset rep ε₁ n + 0, hNlt⟩ : ℕ) :=
            InstanceIso.toIso_toFun_of_lt f hlE hlE₂ hNlt
  | inr k =>
      have hm₀ : m < (rep k).instances.length := by simpa using hm
      calc ((frameExpansionIso hp hsol hε₁ hε₂ t _).toEquiv ⟨offset rep ε₁ n + m, hNlt⟩ : ℕ)
          = offset rep ε₂ (InstanceIso.extend
              (InstanceIso.ofIso (copyImageIso hp hAC hRt hε₂ hinj E' hfix)).toEquiv n) +
                (t.isos (linksAtInstances_pieces hp) n k).toFun m :=
            frameExpansionIso_apply_inr hp hsol hε₁ hε₂ t _ hs hm₀ hNlt
        _ = offset rep ε₂ (copyImage e n) + pieceFun e n m := by rw [hψ, hisos n k hs m hm₀]
        _ = e.toFun (offset rep ε₁ n + m) := he.symm
        _ = (f.toEquiv ⟨offset rep ε₁ n + m, hNlt⟩ : ℕ) :=
            InstanceIso.toIso_toFun_of_lt f hlE hlE₂ hNlt

/-- **The count of the orbit and the stabiliser of a frame** (the proof of Theorem 6.27, orbits,
stabilisers and counting). The frames `t'` whose reattachment is isomorphic to the reattachment
along `t`, times the number of automorphisms of the reattachment along `t`, are as many as the
automorphisms of the expansion of `ε`. -/
theorem card_isomorphic_mul_autCard (hp : ExposedPieces Ψ rep A)
    (hsol : ∀ k, (rep k).Solvable Ψ) (hAC : ∀ x, A x → C x)
    (hinj : ∀ k k', TranscendentalSyntax.Interaction.Isomorphic (rep k) (rep k') → k = k')
    (hε : ε.Admissible (staged Ψ' Ψ rep) C) (t : Frame rep ε) :
    Nat.card {t' : Frame rep ε // TranscendentalSyntax.Interaction.Isomorphic
        (reattach Ψ rep ε (t'.isos (linksAtInstances_pieces hp)))
        (reattach Ψ rep ε (t.isos (linksAtInstances_pieces hp)))} *
      InstanceIso.autCard (reattach Ψ rep ε (t.isos (linksAtInstances_pieces hp))) =
        InstanceIso.autCard (expand Ψ rep ε) := by
  classical
  have : Fintype (Frame rep ε) := Fintype.ofFinite _
  have hRt := admissible_reattach hsol hε (t.isos (linksAtInstances_pieces hp))
  have hR : ∀ t' : Frame rep ε,
      LinksAtInstances (reattach Ψ rep ε (t'.isos (linksAtInstances_pieces hp))) :=
    fun t' => linksAtInstances_of_admissible (admissible_reattach hsol hε _)
  have h1 := Nat.card_eq_of_bijective _
    ⟨frameExpansionIso_injective hp hsol hε hRt,
      frameExpansionIso_surjective hp hsol hAC hinj hε hRt⟩
  rw [Nat.card_sigma] at h1
  have h2 : Nat.card (InstanceIso (expand Ψ rep ε)
      (expand Ψ rep (reattach Ψ rep ε (t.isos (linksAtInstances_pieces hp))))) =
        InstanceIso.autCard (expand Ψ rep ε) := by
    rw [InstanceIso.card_eq_autCard (frameExpansionIso hp hsol hε hRt t (InstanceIso.refl _)),
      InstanceIso.autCard_eq (frameExpansionIso hp hsol hε hRt t (InstanceIso.refl _))]
  have h3 : ∀ t' : Frame rep ε,
      Nat.card (InstanceIso (reattach Ψ rep ε (t'.isos (linksAtInstances_pieces hp)))
        (reattach Ψ rep ε (t.isos (linksAtInstances_pieces hp)))) =
      if TranscendentalSyntax.Interaction.Isomorphic
          (reattach Ψ rep ε (t'.isos (linksAtInstances_pieces hp)))
          (reattach Ψ rep ε (t.isos (linksAtInstances_pieces hp))) then
        InstanceIso.autCard (reattach Ψ rep ε (t.isos (linksAtInstances_pieces hp))) else 0 := by
    intro t'
    split_ifs with h
    · obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso (hR t') (hR t)).1 h
      exact InstanceIso.card_eq_autCard f
    · have : IsEmpty (InstanceIso (reattach Ψ rep ε (t'.isos (linksAtInstances_pieces hp)))
          (reattach Ψ rep ε (t.isos (linksAtInstances_pieces hp)))) :=
        ⟨fun f => h ((isomorphic_iff_nonempty_instanceIso (hR t') (hR t)).2 ⟨f⟩)⟩
      exact Nat.card_of_isEmpty
  rw [Finset.sum_congr rfl fun t' _ => h3 t', Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, h2] at h1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h1

end Count

end Contraction
