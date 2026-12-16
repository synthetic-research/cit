import TranscendentalSyntaxMathlib.Lists.Execution.Weighted.Frames
import TranscendentalSyntax.Staging.Labelled.Fibres

/-!
# Symmetric isomorphisms

The first paper at 0a8a6b16, Definition 6.32 (symmetric isomorphisms) and the paragraph after it.
They are stated for interactions over a staged programme `Staging.staged Ψ' Ψ rep`, as the core's
`Staging/Reattachment.lean` states reattachments; the last section reads them over
`W ⊎ Hide_A(X)` (`W.union (X.hide A)`, the paper's `X ∖ A + W`), whose values are the staged
programme over the representatives `δ_κ` of the classes of `X` on `A`
(`EnrichedObject.values_union_hide`).

* **Moving positions** (`InstanceIso.movePosition`). An automorphism `g` on the instances of a
  piece moves position `p` of its residual, the `p`-th unlinked occurrence of the piece, to the
  place of the image of that occurrence: the paper's `g_v(p)`. It is the core's
  `Staging.movePosition`, read on the instances (`InstanceIso.movePosition_eq_toIso`). For pieces
  whose links join instances, moves compose (`InstanceIso.movePosition_trans`) and the inverse
  undoes them (`InstanceIso.movePosition_symm`, `InstanceIso.movePosition_symm'`), so an
  automorphism moves positions bijectively (`InstanceIso.movePosition_bijective`).
* **Symmetric isomorphisms** (`SymmetricIso`). A symmetric isomorphism `(π, g) : δ → δ'` is a
  bijection `π` of the instances that keeps indices (`toEquiv`, `index_eq`), with an automorphism
  `g_v` of the piece at each instance `v` (`frame`, a `Frame` of `δ`; at an instance of the rest
  the piece has no instance, so `g_v` is the identity and moves no position,
  `movePosition_pieceAt_inl`), such that `(v, p) — (w, q) ↦ (π v, g_v p) — (π w, g_w q)` carries
  the links of `δ` onto those of `δ'` (`linked_iff`). As the package's `InstanceIso` does for
  isomorphisms, the condition is an equivalence for every pair of occurrences at instances. The
  definition reads as the paper's when the links of the pieces join instances. That holds over
  `X ∖ A + W` (`linksAtInstances_rep`), and every theorem of the symmetric hiding modules that
  needs it assumes it (`hl`, or `hp` through `linksAtInstances_pieces`). There each `g_v` moves
  positions bijectively (`InstanceIso.movePosition_bijective`), so, as `π` is a bijection,
  `linked_iff` carries the links at instances onto the links at instances. For a piece with a
  link to a missing instance, an `InstanceIso` is weaker than an automorphism; no theorem uses
  that case.
* **The groupoid** (`SymmetricIso.refl`, `SymmetricIso.trans`, `SymmetricIso.symm`). Symmetric
  isomorphisms compose, `(π', g') ∘ (π, g) = (π' π, (g'_{π v} g_v)_v)`, and have inverses, with
  the laws of a groupoid (`refl_trans`, `trans_refl`, `trans_assoc`, `trans_symm`,
  `symm_trans`); the symmetric automorphisms of `δ` form the group `Aut_sym(δ)`
  (`SymmetricIso.autGroup`). Composites and inverses are taken when the links of the pieces join
  instances (`hl`), as those of admissible pieces do.
* **Isomorphisms and reattachments** (the paragraph after Definition 6.32). The isomorphisms of
  interactions are the symmetric isomorphisms whose automorphisms are all identities
  (`SymmetricIso.instanceIsoEquiv`), and the reattachment along a frame `t` (the core's
  `Staging.reattach` along `Frame.isos`, the paper's `δ'^α` of Definition 6.10) is the image of
  `δ` under `(id, t)` (`SymmetricIso.toReattach`). So a symmetric isomorphism is a reattachment
  followed by an isomorphism (`SymmetricIso.toReattach_trans_ofInstanceIso`): the symmetric
  isomorphisms `δ → δ'` are the pairs of a frame `t` of `δ` and an isomorphism from the
  reattachment along `t` to `δ'` (`SymmetricIso.equivFrameIso`). The package's
  `frameExpansionIso` takes such pairs.
* **Over `X ∖ A + W`.** The symmetric automorphisms of an interaction form a group (an instance),
  and a symmetric isomorphism keeps acceptance (`accepted_of_symmetricIso`): the image of an
  accepted interaction, when admissible, is isomorphic to a reattachment, which is accepted
  (`EnrichedObject.accepted_reattach_hide`).

Core declarations used: `Staging.movePosition`, `Staging.movePosition_of_getElem?`,
`Staging.movePosition_of_none`, `Staging.getElem?_movePosition`, `Staging.movePosition_symm`,
`Staging.movePosition_symm'`, `Staging.reattach`, `Staging.reattachOccurrence_inl`,
`Staging.reattachOccurrence_inr`, `Staging.reattachOccurrence_injective`,
`Interaction.unlinked_nodup`, `Interaction.inst_lt_of_mem_unlinked`,
`EnrichedObject.exposedPieces_rep`, `EnrichedObject.accepted_reattach_hide`,
`EnrichedObject.accepted_of_iso`. Package declarations used: `InstanceIso`,
`InstanceIso.extend`, `InstanceIso.toIso`, `InstanceIso.ext_extend`, `LinksAtInstances`,
`pieceAt`, `Frame`, `Frame.isos`, `Frame.isos_toFun`, `movePosition_congr`,
`linksAtInstances_pieces`.
-/

namespace Contraction

open TranscendentalSyntax Staging

universe u u' w v

/-! ## Moving positions by automorphisms on the instances -/

namespace InstanceIso

section Positions

variable {ι : Type u} {Symbol : Type v} (Ψ : ι → Clause Symbol)
  {δ : TranscendentalSyntax.Interaction ι}

/-- The position that an automorphism `g` on the instances of `δ` gives to position `p`: the
place, among the unlinked occurrences of `δ`, of the image of the `p`-th one; any other position
stays. This is the core's `Staging.movePosition`, read on the instances. -/
def movePosition (g : InstanceIso δ δ) (p : Nat) : Nat :=
  match (δ.unlinked Ψ)[p]? with
  | some u => (δ.unlinked Ψ).idxOf (u.relabel (extend g.toEquiv))
  | none => p

variable {Ψ}

theorem movePosition_of_getElem? (g : InstanceIso δ δ) {p : Nat} {u : Occurrence}
    (hu : (δ.unlinked Ψ)[p]? = some u) :
    g.movePosition Ψ p = (δ.unlinked Ψ).idxOf (u.relabel (extend g.toEquiv)) := by
  unfold movePosition
  rw [hu]

theorem movePosition_of_none (g : InstanceIso δ δ) {p : Nat}
    (hu : (δ.unlinked Ψ)[p]? = none) : g.movePosition Ψ p = p := by
  unfold movePosition
  rw [hu]

/-- On an interaction whose links join instances, it is the core's `Staging.movePosition` of the
extension. -/
theorem movePosition_eq_toIso (g : InstanceIso δ δ) (hl : LinksAtInstances δ) (p : Nat) :
    g.movePosition Ψ p = Staging.movePosition Ψ (g.toIso hl hl) p := by
  cases hu : (δ.unlinked Ψ)[p]? with
  | none => rw [g.movePosition_of_none hu, Staging.movePosition_of_none _ hu]
  | some u =>
      rw [g.movePosition_of_getElem? hu, Staging.movePosition_of_getElem? _ hu]
      rfl

/-- The identity moves no position. -/
@[simp] theorem movePosition_refl (p : Nat) : (refl δ).movePosition Ψ p = p := by
  cases hu : (δ.unlinked Ψ)[p]? with
  | none => exact movePosition_of_none _ hu
  | some u =>
      rw [movePosition_of_getElem? _ hu]
      have hlt := TranscendentalSyntax.Interaction.inst_lt_of_mem_unlinked
        (List.mem_of_getElem? hu)
      have hu' : u.relabel (extend (refl δ).toEquiv) = u := by
        rw [Occurrence.relabel, extend_of_lt _ hlt]
        rfl
      rw [hu']
      obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.1 hu
      exact TranscendentalSyntax.Interaction.unlinked_nodup.idxOf_getElem p hp

/-- An automorphism moves the `p`-th unlinked occurrence to its image. -/
theorem getElem?_movePosition (g : InstanceIso δ δ) (hl : LinksAtInstances δ) {p : Nat}
    {u : Occurrence} (hu : (δ.unlinked Ψ)[p]? = some u) :
    (δ.unlinked Ψ)[g.movePosition Ψ p]? = some (u.relabel (extend g.toEquiv)) := by
  rw [g.movePosition_eq_toIso hl]
  exact Staging.getElem?_movePosition (g.toIso hl hl) hu

/-- Moving by a composite is moving by one, then by the other. -/
theorem movePosition_trans (hl : LinksAtInstances δ) (g h : InstanceIso δ δ) (p : Nat) :
    (g.trans h).movePosition Ψ p = h.movePosition Ψ (g.movePosition Ψ p) := by
  cases hu : (δ.unlinked Ψ)[p]? with
  | none => rw [movePosition_of_none _ hu, movePosition_of_none _ hu, movePosition_of_none _ hu]
  | some u =>
      rw [movePosition_of_getElem? _ hu, movePosition_of_getElem? h (g.getElem?_movePosition hl hu)]
      have hlt := TranscendentalSyntax.Interaction.inst_lt_of_mem_unlinked
        (List.mem_of_getElem? hu)
      simp only [Occurrence.relabel, extend_of_lt _ hlt,
        extend_of_lt _ (g.toEquiv ⟨u.inst, hlt⟩).2, trans_toEquiv, Equiv.trans_apply, Fin.eta]

/-- Moving by the inverse undoes a move. -/
theorem movePosition_symm (hl : LinksAtInstances δ) (g : InstanceIso δ δ) (p : Nat) :
    g.symm.movePosition Ψ (g.movePosition Ψ p) = p := by
  rw [g.movePosition_eq_toIso hl, g.symm.movePosition_eq_toIso hl,
    movePosition_congr (e := g.symm.toIso hl hl) (e' := (g.toIso hl hl).symm) (fun _ _ => rfl)]
  exact Staging.movePosition_symm _ p

/-- Moving undoes a move by the inverse. -/
theorem movePosition_symm' (hl : LinksAtInstances δ) (g : InstanceIso δ δ) (p : Nat) :
    g.movePosition Ψ (g.symm.movePosition Ψ p) = p := by
  rw [g.movePosition_eq_toIso hl, g.symm.movePosition_eq_toIso hl,
    movePosition_congr (e := g.symm.toIso hl hl) (e' := (g.toIso hl hl).symm) (fun _ _ => rfl)]
  exact Staging.movePosition_symm' _ p

/-- On an interaction whose links join instances, an automorphism moves positions bijectively:
the move by its inverse undoes the move on both sides. -/
theorem movePosition_bijective (hl : LinksAtInstances δ) (g : InstanceIso δ δ) :
    Function.Bijective (g.movePosition Ψ) :=
  Function.bijective_iff_has_inverse.2
    ⟨g.symm.movePosition Ψ, movePosition_symm hl g, movePosition_symm' hl g⟩

end Positions

section Extend

variable {ι : Type u} {δ : TranscendentalSyntax.Interaction ι}

@[simp] theorem extend_refl (m : Nat) : extend (refl δ).toEquiv m = m := by
  unfold extend
  split_ifs <;> rfl

theorem extend_trans (g h : InstanceIso δ δ) (m : Nat) :
    extend (g.trans h).toEquiv m = extend h.toEquiv (extend g.toEquiv m) := by
  by_cases hm : m < δ.instances.length
  · rw [extend_of_lt _ hm, extend_of_lt _ hm, extend_of_lt _ (g.toEquiv ⟨m, hm⟩).2]
    rfl
  · simp only [extend, hm, dite_false]

theorem extend_symm (g : InstanceIso δ δ) (m : Nat) :
    extend g.symm.toEquiv (extend g.toEquiv m) = m := by
  by_cases hm : m < δ.instances.length
  · rw [extend_of_lt _ hm, extend_of_lt _ (g.toEquiv ⟨m, hm⟩).2]
    simp
  · simp only [extend, hm, dite_false]

theorem extend_symm' (g : InstanceIso δ δ) (m : Nat) :
    extend g.toEquiv (extend g.symm.toEquiv m) = m := by
  by_cases hm : m < δ.instances.length
  · rw [extend_of_lt _ hm, extend_of_lt _ (g.symm.toEquiv ⟨m, hm⟩).2]
    simp
  · simp only [extend, hm, dite_false]

end Extend

end InstanceIso

/-! ## Automorphisms of the pieces at instances -/

section Pieces

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v} {Ψ : ι → Clause Symbol}
  {rep : K → TranscendentalSyntax.Interaction ι}

/-- The pieces at instances have their links at instances when the pieces do. -/
theorem linksAtInstances_pieceAt (hl : ∀ k, LinksAtInstances (rep k)) :
    ∀ s : ι' ⊕ K, LinksAtInstances (pieceAt rep s)
  | .inl _ => fun _ h => by simp [pieceAt] at h
  | .inr k => hl k

/-- At an instance of the rest, an automorphism of the piece moves no position. -/
theorem movePosition_pieceAt_inl {s : ι' ⊕ K} {j : ι'} (h : s = .inl j)
    (g : InstanceIso (pieceAt rep s) (pieceAt rep s)) (p : Nat) : g.movePosition Ψ p = p := by
  subst h
  exact g.movePosition_of_none (by
    simp [pieceAt, TranscendentalSyntax.Interaction.unlinked,
      TranscendentalSyntax.Interaction.occurrences])

/-- At an instance of a piece `k`, an automorphism of the piece moves positions as a
self-isomorphism of `rep k` with the same map on the instances does. -/
theorem movePosition_pieceAt_inr {s : ι' ⊕ K} {k : K} (h : s = .inr k)
    (g : InstanceIso (pieceAt rep s) (pieceAt rep s))
    {e : TranscendentalSyntax.Interaction.Iso (rep k) (rep k)}
    (he : ∀ m < (rep k).instances.length, e.toFun m = InstanceIso.extend g.toEquiv m) (p : Nat) :
    g.movePosition Ψ p = Staging.movePosition Ψ e p := by
  subst h
  cases hu : ((rep k).unlinked Ψ)[p]? with
  | none => rw [g.movePosition_of_none hu, Staging.movePosition_of_none e hu]
  | some u =>
      rw [g.movePosition_of_getElem? hu, Staging.movePosition_of_getElem? e hu]
      have hlt := TranscendentalSyntax.Interaction.inst_lt_of_mem_unlinked
        (List.mem_of_getElem? hu)
      simp only [Occurrence.relabel, he _ hlt]
      rfl

/-- An automorphism of the piece at an instance, read at an instance of the same index. -/
def pieceAutCast {s s' : ι' ⊕ K} (h : s = s') (g : InstanceIso (pieceAt rep s) (pieceAt rep s)) :
    InstanceIso (pieceAt rep s') (pieceAt rep s') :=
  h ▸ g

@[simp] theorem pieceAutCast_rfl {s : ι' ⊕ K} (g : InstanceIso (pieceAt rep s) (pieceAt rep s)) :
    pieceAutCast rfl g = g :=
  rfl

@[simp] theorem extend_pieceAutCast {s s' : ι' ⊕ K} (h : s = s')
    (g : InstanceIso (pieceAt rep s) (pieceAt rep s)) (m : Nat) :
    InstanceIso.extend (pieceAutCast h g).toEquiv m = InstanceIso.extend g.toEquiv m := by
  subst h
  rfl

@[simp] theorem movePosition_pieceAutCast {s s' : ι' ⊕ K} (h : s = s')
    (g : InstanceIso (pieceAt rep s) (pieceAt rep s)) (p : Nat) :
    (pieceAutCast h g).movePosition Ψ p = g.movePosition Ψ p := by
  subst h
  rfl

/-- A frame read at two equal instances. -/
theorem extend_frame_congr {ε : TranscendentalSyntax.Interaction (ι' ⊕ K)} (t : Frame rep ε)
    {x y : Fin ε.instances.length} (h : x = y) (m : Nat) :
    InstanceIso.extend (t x).toEquiv m = InstanceIso.extend (t y).toEquiv m := by
  subst h
  rfl

theorem extend_frame_symm_congr {ε : TranscendentalSyntax.Interaction (ι' ⊕ K)} (t : Frame rep ε)
    {x y : Fin ε.instances.length} (h : x = y) (m : Nat) :
    InstanceIso.extend (t x).symm.toEquiv m = InstanceIso.extend (t y).symm.toEquiv m := by
  subst h
  rfl

end Pieces

/-! ## Reattachments along frames, on occurrences -/

section Reattach

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v} {Ψ : ι → Clause Symbol}
  {rep : K → TranscendentalSyntax.Interaction ι} {ε : TranscendentalSyntax.Interaction (ι' ⊕ K)}

/-- The reattachment along a frame moves position `p` of an instance `n` to the position the
automorphism of the frame at `n` gives it. -/
theorem reattachOccurrence_isos (hl : ∀ k, LinksAtInstances (rep k)) (t : Frame rep ε)
    (n : Fin ε.instances.length) (p : Nat) :
    reattachOccurrence Ψ rep ε (t.isos hl) ⟨n, p⟩ = ⟨n, (t n).movePosition Ψ p⟩ := by
  obtain ⟨s, hs⟩ : ∃ s, ε.instances[n] = s := ⟨_, rfl⟩
  have hs' : ε.instances[(n : Nat)]? = some s := List.getElem?_eq_some_iff.2 ⟨n.2, hs⟩
  cases s with
  | inl j => rw [reattachOccurrence_inl hs', movePosition_pieceAt_inl hs]
  | inr k =>
      rw [reattachOccurrence_inr hs', movePosition_pieceAt_inr hs (t n)
        (e := t.isos hl n k) (fun m _ => by rw [Frame.isos_toFun hl t n.2 hs])]

/-- **A reattachment carries links onto links**: two reattached occurrences are linked in the
reattachment exactly when the occurrences are linked. -/
theorem linked_reattach_iff (α : Nat → ∀ k, TranscendentalSyntax.Interaction.Iso (rep k) (rep k))
    (o o' : Occurrence) :
    (reattach Ψ rep ε α).Linked (reattachOccurrence Ψ rep ε α o)
        (reattachOccurrence Ψ rep ε α o') ↔ ε.Linked o o' := by
  have hinj : Function.Injective fun l : Link =>
      (reattachOccurrence Ψ rep ε α l.1, reattachOccurrence Ψ rep ε α l.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    rw [reattachOccurrence_injective h.1, reattachOccurrence_injective h.2]
  exact or_congr (List.mem_map_of_injective hinj (a := (o, o')) (l := ε.links))
    (List.mem_map_of_injective hinj (a := (o', o)) (l := ε.links))

end Reattach

/-! ## Symmetric isomorphisms -/

section Symmetric

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-- A **symmetric isomorphism** `(π, g) : δ → δ'` (the first paper at 0a8a6b16, Definition 6.32)
between two interactions over a staged programme: a bijection `π` of their instances that keeps
indices, with an automorphism `g_v` of the piece at each instance `v` (a frame of `δ`, the
identity at an instance of the rest), such that `(v, p) — (w, q) ↦ (π v, g_v p) — (π w, g_w q)`
carries the links of `δ` onto those of `δ'`.

It reads as the paper's definition when the links of the pieces join instances
(`∀ k, LinksAtInstances (rep k)`), as over `X ∖ A + W` (`linksAtInstances_rep`) and in every
theorem of the symmetric hiding modules that needs it (`hl`, or `hp`). There each `g_v` moves
positions bijectively (`InstanceIso.movePosition_bijective`), so `linked_iff` carries the links
at instances onto the links at instances. For a piece with a link to a missing instance, an
`InstanceIso` is weaker than an automorphism; no theorem uses that case. -/
structure SymmetricIso (Ψ : ι → Clause Symbol) (rep : K → TranscendentalSyntax.Interaction ι)
    (δ δ' : TranscendentalSyntax.Interaction (ι' ⊕ K)) where
  /-- The bijection `π` of the instances. -/
  toEquiv : Fin δ.instances.length ≃ Fin δ'.instances.length
  /-- `π` keeps the index of each instance. -/
  index_eq : ∀ n, δ'.instances[toEquiv n] = δ.instances[n]
  /-- The automorphisms `g_v` of the pieces at the instances. -/
  frame : Frame rep δ
  /-- The links of `δ` are carried onto those of `δ'`. -/
  linked_iff : ∀ (n m : Fin δ.instances.length) (p q : Nat),
    δ.Linked ⟨n, p⟩ ⟨m, q⟩ ↔
      δ'.Linked ⟨toEquiv n, (frame n).movePosition Ψ p⟩ ⟨toEquiv m, (frame m).movePosition Ψ q⟩

namespace SymmetricIso

variable {Ψ : ι → Clause Symbol} {rep : K → TranscendentalSyntax.Interaction ι}
  {δ δ' δ'' δ''' : TranscendentalSyntax.Interaction (ι' ⊕ K)}

@[ext] theorem ext {f g : SymmetricIso Ψ rep δ δ'} (h : f.toEquiv = g.toEquiv)
    (h' : f.frame = g.frame) : f = g := by
  cases f
  cases g
  cases h
  cases h'
  rfl

/-- Two frames are equal when their automorphisms agree on the instances. -/
theorem frame_ext {t t' : Frame rep δ}
    (h : ∀ n m, InstanceIso.extend (t n).toEquiv m = InstanceIso.extend (t' n).toEquiv m) :
    t = t' :=
  funext fun n => InstanceIso.ext_extend fun m _ => h n m

/-- The identity. -/
def refl (δ : TranscendentalSyntax.Interaction (ι' ⊕ K)) : SymmetricIso Ψ rep δ δ where
  toEquiv := Equiv.refl _
  index_eq _ := rfl
  frame _ := InstanceIso.refl _
  linked_iff n m p q := by
    simp only [InstanceIso.movePosition_refl, Equiv.refl_apply]

@[simp] theorem refl_toEquiv : (refl δ : SymmetricIso Ψ rep δ δ).toEquiv = Equiv.refl _ := rfl

@[simp] theorem refl_frame (n : Fin δ.instances.length) :
    (refl δ : SymmetricIso Ψ rep δ δ).frame n = InstanceIso.refl _ := rfl

variable (hl : ∀ k, LinksAtInstances (rep k))

/-- The composite `(π', g') ∘ (π, g) = (π' π, (g'_{π v} g_v)_v)`. -/
def trans (f : SymmetricIso Ψ rep δ δ') (g : SymmetricIso Ψ rep δ' δ'') :
    SymmetricIso Ψ rep δ δ'' where
  toEquiv := f.toEquiv.trans g.toEquiv
  index_eq n := (g.index_eq (f.toEquiv n)).trans (f.index_eq n)
  frame n := (f.frame n).trans (pieceAutCast (f.index_eq n) (g.frame (f.toEquiv n)))
  linked_iff n m p q := by
    rw [f.linked_iff n m p q, g.linked_iff (f.toEquiv n) (f.toEquiv m),
      InstanceIso.movePosition_trans (linksAtInstances_pieceAt hl _),
      InstanceIso.movePosition_trans (linksAtInstances_pieceAt hl _),
      movePosition_pieceAutCast, movePosition_pieceAutCast]
    rfl

@[simp] theorem trans_toEquiv (f : SymmetricIso Ψ rep δ δ') (g : SymmetricIso Ψ rep δ' δ'') :
    (f.trans hl g).toEquiv = f.toEquiv.trans g.toEquiv := rfl

theorem extend_trans_frame (f : SymmetricIso Ψ rep δ δ') (g : SymmetricIso Ψ rep δ' δ'')
    (n : Fin δ.instances.length) (m : Nat) :
    InstanceIso.extend ((f.trans hl g).frame n).toEquiv m =
      InstanceIso.extend (g.frame (f.toEquiv n)).toEquiv
        (InstanceIso.extend (f.frame n).toEquiv m) := by
  show InstanceIso.extend ((f.frame n).trans _).toEquiv m = _
  rw [InstanceIso.extend_trans, extend_pieceAutCast]

theorem index_eq_symm (f : SymmetricIso Ψ rep δ δ') (n : Fin δ'.instances.length) :
    δ.instances[f.toEquiv.symm n] = δ'.instances[n] := by
  have h := f.index_eq (f.toEquiv.symm n)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The inverse `(π⁻¹, (g_{π⁻¹ v}⁻¹)_v)`. -/
def symm (f : SymmetricIso Ψ rep δ δ') : SymmetricIso Ψ rep δ' δ where
  toEquiv := f.toEquiv.symm
  index_eq := f.index_eq_symm
  frame n := pieceAutCast (f.index_eq_symm n) (f.frame (f.toEquiv.symm n)).symm
  linked_iff n m p q := by
    rw [movePosition_pieceAutCast, movePosition_pieceAutCast, f.linked_iff,
      InstanceIso.movePosition_symm' (linksAtInstances_pieceAt hl _),
      InstanceIso.movePosition_symm' (linksAtInstances_pieceAt hl _)]
    simp only [Equiv.apply_symm_apply]

@[simp] theorem symm_toEquiv (f : SymmetricIso Ψ rep δ δ') :
    (f.symm hl).toEquiv = f.toEquiv.symm := rfl

theorem extend_symm_frame (f : SymmetricIso Ψ rep δ δ') (n : Fin δ'.instances.length)
    (m : Nat) :
    InstanceIso.extend ((f.symm hl).frame n).toEquiv m =
      InstanceIso.extend (f.frame (f.toEquiv.symm n)).symm.toEquiv m := by
  show InstanceIso.extend (pieceAutCast _ _).toEquiv m = _
  rw [extend_pieceAutCast]

/-! ### The groupoid laws -/

theorem refl_trans (f : SymmetricIso Ψ rep δ δ') : (refl δ).trans hl f = f := by
  refine ext (Equiv.refl_trans _) (frame_ext fun n m => ?_)
  rw [extend_trans_frame, refl_frame, InstanceIso.extend_refl]
  rfl

theorem trans_refl (f : SymmetricIso Ψ rep δ δ') : f.trans hl (refl δ') = f := by
  refine ext (Equiv.trans_refl _) (frame_ext fun n m => ?_)
  rw [extend_trans_frame, refl_frame, InstanceIso.extend_refl]

theorem trans_assoc (f : SymmetricIso Ψ rep δ δ') (g : SymmetricIso Ψ rep δ' δ'')
    (h : SymmetricIso Ψ rep δ'' δ''') :
    (f.trans hl g).trans hl h = f.trans hl (g.trans hl h) := by
  refine ext (Equiv.trans_assoc _ _ _) (frame_ext fun n m => ?_)
  rw [extend_trans_frame, extend_trans_frame, extend_trans_frame, extend_trans_frame]
  rfl

theorem trans_symm (f : SymmetricIso Ψ rep δ δ') : f.trans hl (f.symm hl) = refl δ := by
  refine ext (Equiv.self_trans_symm _) (frame_ext fun n m => ?_)
  rw [extend_trans_frame, extend_symm_frame,
    extend_frame_symm_congr f.frame (f.toEquiv.symm_apply_apply n), InstanceIso.extend_symm,
    refl_frame, InstanceIso.extend_refl]

theorem symm_trans (f : SymmetricIso Ψ rep δ δ') : (f.symm hl).trans hl f = refl δ' := by
  refine ext (Equiv.symm_trans_self _) (frame_ext fun n m => ?_)
  rw [extend_trans_frame, extend_symm_frame, symm_toEquiv, InstanceIso.extend_symm',
    refl_frame, InstanceIso.extend_refl]

/-- **The automorphism group** `Aut_sym(δ)`: the symmetric isomorphisms from `δ` to itself, under
composition, `f * g` being `g` followed by `f` (as for `InstanceIso.instGroup`). -/
abbrev autGroup : Group (SymmetricIso Ψ rep δ δ) where
  mul f g := g.trans hl f
  one := refl δ
  inv f := f.symm hl
  mul_assoc f g h := (trans_assoc hl h g f).symm
  one_mul f := trans_refl hl f
  mul_one f := refl_trans hl f
  inv_mul_cancel f := trans_symm hl f

/-! ### Isomorphisms and reattachments -/

variable {hl} in
/-- Reattached links, read at the moved positions. -/
theorem linked_reattach_frame_iff (t : Frame rep δ) (n m : Fin δ.instances.length) (p q : Nat) :
    (reattach Ψ rep δ (t.isos hl)).Linked ⟨n, (t n).movePosition Ψ p⟩ ⟨m, (t m).movePosition Ψ q⟩ ↔
      δ.Linked ⟨n, p⟩ ⟨m, q⟩ := by
  rw [← reattachOccurrence_isos hl t n, ← reattachOccurrence_isos hl t m]
  exact linked_reattach_iff _ _ _

/-- Reattached links, read at the positions before the move. -/
theorem linked_reattach_frame_iff' (t : Frame rep δ) (n m : Fin δ.instances.length) (p q : Nat) :
    (reattach Ψ rep δ (t.isos hl)).Linked ⟨n, p⟩ ⟨m, q⟩ ↔
      δ.Linked ⟨n, (t n).symm.movePosition Ψ p⟩ ⟨m, (t m).symm.movePosition Ψ q⟩ := by
  have h := linked_reattach_frame_iff (Ψ := Ψ) (hl := hl) t n m ((t n).symm.movePosition Ψ p)
    ((t m).symm.movePosition Ψ q)
  rwa [InstanceIso.movePosition_symm' (linksAtInstances_pieceAt hl _),
    InstanceIso.movePosition_symm' (linksAtInstances_pieceAt hl _)] at h

include hl in
/-- The links of `δ'`, read back through `f`. -/
theorem linked_iff' (f : SymmetricIso Ψ rep δ δ') (n m : Fin δ.instances.length) (p q : Nat) :
    δ.Linked ⟨n, (f.frame n).symm.movePosition Ψ p⟩ ⟨m, (f.frame m).symm.movePosition Ψ q⟩ ↔
      δ'.Linked ⟨f.toEquiv n, p⟩ ⟨f.toEquiv m, q⟩ := by
  rw [f.linked_iff, InstanceIso.movePosition_symm' (linksAtInstances_pieceAt hl _),
    InstanceIso.movePosition_symm' (linksAtInstances_pieceAt hl _)]

/-- The isomorphism on the instances from the reattachment of `δ` along the frame of `f` to `δ'`:
the bijection `π` of `f`. -/
def iso (f : SymmetricIso Ψ rep δ δ') : InstanceIso (reattach Ψ rep δ (f.frame.isos hl)) δ' where
  toEquiv := f.toEquiv
  index_eq := f.index_eq
  linked_iff n m p q :=
    (linked_reattach_frame_iff' hl f.frame n m p q).trans (f.linked_iff' hl n m p q)

@[simp] theorem iso_toEquiv (f : SymmetricIso Ψ rep δ δ') : (f.iso hl).toEquiv = f.toEquiv := rfl

/-- The symmetric isomorphism of a frame `t` of `δ` and an isomorphism on the instances from the
reattachment of `δ` along `t` to `δ'`. -/
def ofFrameIso (t : Frame rep δ) (ψ : InstanceIso (reattach Ψ rep δ (t.isos hl)) δ') :
    SymmetricIso Ψ rep δ δ' where
  toEquiv := ψ.toEquiv
  index_eq := ψ.index_eq
  frame := t
  linked_iff n m p q := (linked_reattach_frame_iff t n m p q).symm.trans (ψ.linked_iff n m _ _)

/-- **A symmetric isomorphism is a frame and an isomorphism from the reattachment along it.** -/
def equivFrameIso :
    SymmetricIso Ψ rep δ δ' ≃
      (t : Frame rep δ) × InstanceIso (reattach Ψ rep δ (t.isos hl)) δ' where
  toFun f := ⟨f.frame, f.iso hl⟩
  invFun x := ofFrameIso hl x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivFrameIso_apply (f : SymmetricIso Ψ rep δ δ') :
    equivFrameIso hl f = ⟨f.frame, f.iso hl⟩ := rfl

/-- An isomorphism on the instances, as the symmetric isomorphism whose automorphisms are
identities. -/
def ofInstanceIso (f : InstanceIso δ δ') : SymmetricIso Ψ rep δ δ' where
  toEquiv := f.toEquiv
  index_eq := f.index_eq
  frame _ := InstanceIso.refl _
  linked_iff n m p q := by simpa only [InstanceIso.movePosition_refl] using f.linked_iff n m p q

@[simp] theorem ofInstanceIso_toEquiv (f : InstanceIso δ δ') :
    (ofInstanceIso f : SymmetricIso Ψ rep δ δ').toEquiv = f.toEquiv := rfl

@[simp] theorem ofInstanceIso_frame (f : InstanceIso δ δ') (n : Fin δ.instances.length) :
    (ofInstanceIso f : SymmetricIso Ψ rep δ δ').frame n = InstanceIso.refl _ := rfl

/-- **The isomorphisms of interactions are the symmetric isomorphisms whose automorphisms are all
identities** (the paragraph after Definition 6.32). -/
def instanceIsoEquiv :
    InstanceIso δ δ' ≃
      {f : SymmetricIso Ψ rep δ δ' // f.frame = fun _ => InstanceIso.refl _} where
  toFun f := ⟨ofInstanceIso f, rfl⟩
  invFun f :=
    { toEquiv := f.1.toEquiv
      index_eq := f.1.index_eq
      linked_iff := fun n m p q => by
        have h := f.1.linked_iff n m p q
        rw [f.2] at h
        simpa only [InstanceIso.movePosition_refl] using h }
  left_inv _ := rfl
  right_inv f := Subtype.ext (ext rfl f.2.symm)

/-- The reattachment along a frame `t` is the image of `δ` under `(id, t)` (the paragraph after
Definition 6.32). -/
def toReattach (t : Frame rep δ) : SymmetricIso Ψ rep δ (reattach Ψ rep δ (t.isos hl)) where
  toEquiv := Equiv.refl _
  index_eq _ := rfl
  frame := t
  linked_iff n m p q := (linked_reattach_frame_iff t n m p q).symm

@[simp] theorem toReattach_frame (t : Frame rep δ) : (toReattach (Ψ := Ψ) hl t).frame = t := rfl

/-- **A symmetric isomorphism is a reattachment followed by an isomorphism** (the paragraph after
Definition 6.32): `f` is `(id, g)` followed by `(π, id)`. -/
theorem toReattach_trans_ofInstanceIso (f : SymmetricIso Ψ rep δ δ') :
    (toReattach hl f.frame).trans hl (ofInstanceIso (f.iso hl)) = f := by
  refine ext (Equiv.refl_trans _) (frame_ext fun n m => ?_)
  rw [extend_trans_frame, ofInstanceIso_frame, InstanceIso.extend_refl, toReattach_frame]

end SymmetricIso

end Symmetric

/-! ## Symmetric isomorphisms over `X ∖ A + W` -/

section Hiding

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u} {X : EnrichedObject ι Symbol}
  {A B : Symbol → Prop} {W : EnrichedObject κ Symbol}

omit [DecidableEq Symbol] in
/-- The representatives of the classes of `X` on `A` have their links at instances. -/
theorem linksAtInstances_rep (c : EnrichedExecution X A) :
    LinksAtInstances (EnrichedExecution.rep X A c) :=
  linksAtInstances_pieces EnrichedObject.exposedPieces_rep c

omit [DecidableEq Symbol] in
/-- **The group `Aut_sym(δ')`** of an interaction over `X ∖ A + W` (Definition 6.32). -/
noncomputable instance instGroupSymmetricIso
    (δ : TranscendentalSyntax.Interaction (κ ⊕ EnrichedExecution X A)) :
    Group (SymmetricIso X.values (EnrichedExecution.rep X A) δ δ) :=
  SymmetricIso.autGroup linksAtInstances_rep

/-- **A symmetric isomorphism keeps acceptance** (the paragraph after Definition 6.32): the
image of an accepted interaction over `X ∖ A + W` under a symmetric isomorphism, if admissible,
is accepted, as an interaction isomorphic to a reattachment. -/
theorem accepted_of_symmetricIso
    {δ δ' : TranscendentalSyntax.Interaction (κ ⊕ EnrichedExecution X A)}
    (hδ : (W.union (X.hide A)).Accepted B δ)
    (hδ' : δ'.Admissible (W.union (X.hide A)).values B)
    (f : SymmetricIso X.values (EnrichedExecution.rep X A) δ δ') :
    (W.union (X.hide A)).Accepted B δ' := by
  have hR := EnrichedObject.accepted_reattach_hide hδ (f.frame.isos linksAtInstances_rep)
  exact EnrichedObject.accepted_of_iso
    ((f.iso linksAtInstances_rep).toIso (linksAtInstances_of_admissible hR.admissible)
      (linksAtInstances_of_admissible hδ')) hR hδ'

end Hiding

end Contraction
