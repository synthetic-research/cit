import Mathlib.Data.Finite.Perm
import Mathlib.SetTheory.Cardinal.Finite
import TranscendentalSyntax.Execution.Rigidity

/-!
# Automorphisms of the first paper's interactions

The contraction paper at a38b294d, Section 6, counts the automorphisms of an interaction in
Definition 6.3 (the symmetry weight `1/|Aut Γ|`), and the paragraph after Definition 6.2 says that
its isomorphisms are those of the first paper. This module counts the automorphisms of the
interactions of the first paper at f4bcd4dd, as the core library formalises them
(`TranscendentalSyntax.Interaction`), with the isomorphisms of its Definition 2.6: a bijection of
the instances that keeps indices and carries the links of one interaction onto those of the other,
positions included.

The core's `Interaction.Iso` stores such a bijection as two maps `ℕ → ℕ`, constrained only below
the number of instances, so the isomorphisms of an interaction with itself form an infinite type,
which is never counted. Here they are taken on the instances.

* An *isomorphism on the instances* (`InstanceIso δ δ'`) is a bijection
  `Fin δ.instances.length ≃ Fin δ'.instances.length` of the instance numbers that keeps the index
  of each instance (`InstanceIso.index_eq`) and carries links onto links
  (`InstanceIso.linked_iff`): two occurrences `(n, p)` and `(m, q)` of instances of `δ` are linked,
  in either order (`Interaction.Linked`), exactly when `(f n, p)` and `(f m, q)` are.
* **Which links the condition covers.** It covers the links whose two ends are instances, and only
  those: a link that names a number past the last instance is not seen. Among interactions whose
  links all join instances (`LinksAtInstances`), admissible ones in particular
  (`linksAtInstances_of_admissible`), this is the condition of Definition 2.6. An admissible
  interaction lists no link twice, in either orientation (`endpoints.Nodup`), so carrying linked
  pairs of occurrences is carrying links.
* **Restriction and extension** (the first paper's isomorphisms are the core's). Every
  `Interaction.Iso` restricts to an isomorphism on the instances (`InstanceIso.ofIso`), with no
  hypothesis, and two have the same restriction exactly when they agree below the number of
  instances (`InstanceIso.ofIso_eq_ofIso_iff`). When the links of both interactions join
  instances, every isomorphism on the instances extends, by the identity past the last instance,
  to an `Interaction.Iso` whose restriction it is (`InstanceIso.toIso`,
  `InstanceIso.ofIso_toIso`). So two such interactions are isomorphic exactly when there is an
  isomorphism on the instances between them (`isomorphic_iff_nonempty_instanceIso`).
* **The automorphism group.** The isomorphisms on the instances of `δ` with itself form a finite
  group (`InstanceIso.instGroup`, `InstanceIso.instFinite`), which embeds in the permutations of
  the instance numbers (`InstanceIso.toPerm`, `InstanceIso.toPerm_injective`). Its order
  `InstanceIso.autCard δ` is positive (`InstanceIso.autCard_pos`), and isomorphic interactions
  have the same order (`InstanceIso.autCard_eq`, `InstanceIso.autCard_eq_of_isomorphic`).
* **Rigidity.** The order is `1` exactly when every automorphism fixes every instance
  (`InstanceIso.autCard_eq_one_iff`; with the core's isomorphisms,
  `InstanceIso.autCard_eq_one_iff_forall_iso`). So an admissible tree has exactly one
  automorphism (`InstanceIso.autCard_eq_one_of_isTree`), by the core's
  `Interaction.Iso.toFun_eq_self_of_isTree`, the first paper's Lemma 5.8 (rigidity).
-/

namespace Contraction

open TranscendentalSyntax

universe u

variable {ι : Type u}

/-- The links of an interaction join instances: both ends of each link name an instance. -/
def LinksAtInstances (δ : TranscendentalSyntax.Interaction ι) : Prop :=
  ∀ l ∈ δ.links, l.1.inst < δ.instances.length ∧ l.2.inst < δ.instances.length

/-- The links of an admissible interaction join instances. -/
theorem linksAtInstances_of_admissible {Symbol : Type*} {P : ι → Clause Symbol}
    {A : Symbol → Prop} {δ : TranscendentalSyntax.Interaction ι} (h : δ.Admissible P A) :
    LinksAtInstances δ :=
  fun _ hl => h.inst_lt_of_mem_links hl

/-- An *isomorphism on the instances* of two interactions of the first paper (Definition 2.6): a
bijection of the instance numbers that keeps the index of each instance and carries links onto
links, positions included. It speaks only of the links whose two ends are instances. -/
structure InstanceIso (δ δ' : TranscendentalSyntax.Interaction ι) where
  /-- The bijection of the instance numbers. -/
  toEquiv : Fin δ.instances.length ≃ Fin δ'.instances.length
  index_eq : ∀ n, δ'.instances[toEquiv n] = δ.instances[n]
  linked_iff : ∀ (n m : Fin δ.instances.length) (p q : ℕ),
    δ.Linked ⟨n, p⟩ ⟨m, q⟩ ↔ δ'.Linked ⟨toEquiv n, p⟩ ⟨toEquiv m, q⟩

namespace InstanceIso

variable {δ δ' δ'' : TranscendentalSyntax.Interaction ι}

@[ext] theorem ext {f g : InstanceIso δ δ'} (h : f.toEquiv = g.toEquiv) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity isomorphism. -/
@[simps] def refl (δ : TranscendentalSyntax.Interaction ι) : InstanceIso δ δ where
  toEquiv := Equiv.refl _
  index_eq _ := rfl
  linked_iff _ _ _ _ := Iff.rfl

/-- The inverse isomorphism. -/
@[simps] def symm (f : InstanceIso δ δ') : InstanceIso δ' δ where
  toEquiv := f.toEquiv.symm
  index_eq n := by
    have h := f.index_eq (f.toEquiv.symm n)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  linked_iff n m p q := by
    have h := f.linked_iff (f.toEquiv.symm n) (f.toEquiv.symm m) p q
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

/-- The composite of two isomorphisms. -/
@[simps] def trans (f : InstanceIso δ δ') (g : InstanceIso δ' δ'') : InstanceIso δ δ'' where
  toEquiv := f.toEquiv.trans g.toEquiv
  index_eq n := (g.index_eq (f.toEquiv n)).trans (f.index_eq n)
  linked_iff n m p q := (f.linked_iff n m p q).trans (g.linked_iff _ _ p q)

theorem injective_toEquiv : Function.Injective (toEquiv : InstanceIso δ δ' → _) :=
  fun _ _ h => ext h

instance instFinite : Finite (InstanceIso δ δ') :=
  Finite.of_injective _ injective_toEquiv

/-! ## Restriction and extension -/

/-- The *restriction* of an isomorphism of the core to the instances. -/
def ofIso (e : TranscendentalSyntax.Interaction.Iso δ δ') : InstanceIso δ δ' where
  toEquiv :=
    { toFun := fun n => ⟨e.toFun n, e.toFun_lt n n.2⟩
      invFun := fun m => ⟨e.invFun m, e.invFun_lt m m.2⟩
      left_inv := fun n => Fin.ext (e.left_inv n n.2)
      right_inv := fun m => Fin.ext (e.right_inv m m.2) }
  index_eq n := by
    have h := e.label n n.2
    rw [List.getElem?_eq_getElem (e.toFun_lt n n.2), List.getElem?_eq_getElem n.2] at h
    exact Option.some.inj h
  linked_iff n m p q := by
    constructor
    · rintro (h | h)
      · exact e.links_fwd _ h
      · exact (e.links_fwd _ h).symm
    · intro h
      change δ'.Linked ⟨e.toFun n, p⟩ ⟨e.toFun m, q⟩ at h
      rcases h with h | h
      · have h' := e.links_bwd _ h
        simp only [Occurrence.relabel] at h'
        rwa [e.left_inv n n.2, e.left_inv m m.2] at h'
      · have h' := e.links_bwd _ h
        simp only [Occurrence.relabel] at h'
        rw [e.left_inv n n.2, e.left_inv m m.2] at h'
        exact h'.symm

@[simp] theorem ofIso_toEquiv_apply (e : TranscendentalSyntax.Interaction.Iso δ δ')
    (n : Fin δ.instances.length) : ((ofIso e).toEquiv n : ℕ) = e.toFun n := rfl

/-- **Two isomorphisms of the core with the same restriction agree on the instances**, and
conversely. -/
theorem ofIso_eq_ofIso_iff {e e' : TranscendentalSyntax.Interaction.Iso δ δ'} :
    ofIso e = ofIso e' ↔ ∀ n < δ.instances.length, e.toFun n = e'.toFun n := by
  constructor
  · intro h n hn
    have := congrArg (fun f : InstanceIso δ δ' => (f.toEquiv ⟨n, hn⟩ : ℕ)) h
    simpa using this
  · intro h
    ext n
    exact h n n.2

/-- The map of instance numbers of an isomorphism on the instances, extended by the identity past
the last instance. -/
def extend {δ₁ δ₂ : TranscendentalSyntax.Interaction ι}
    (g : Fin δ₁.instances.length → Fin δ₂.instances.length) (n : ℕ) : ℕ :=
  if h : n < δ₁.instances.length then g ⟨n, h⟩ else n

theorem extend_of_lt {δ₁ δ₂ : TranscendentalSyntax.Interaction ι}
    (g : Fin δ₁.instances.length → Fin δ₂.instances.length) {n : ℕ}
    (h : n < δ₁.instances.length) : extend g n = g ⟨n, h⟩ := by
  simp only [extend, h, ↓reduceDIte]

theorem extend_lt {δ₁ δ₂ : TranscendentalSyntax.Interaction ι}
    (g : Fin δ₁.instances.length → Fin δ₂.instances.length) {n : ℕ}
    (h : n < δ₁.instances.length) : extend g n < δ₂.instances.length := by
  rw [extend_of_lt g h]
  exact (g ⟨n, h⟩).2

/-- An isomorphism on the instances carries the links of `δ` to links of `δ'`, when the links of
`δ` join instances. -/
theorem linked_extend (f : InstanceIso δ δ') (hδ : LinksAtInstances δ) {l : Link}
    (hl : l ∈ δ.links) :
    δ'.Linked (l.1.relabel (extend f.toEquiv)) (l.2.relabel (extend f.toEquiv)) := by
  obtain ⟨h₁, h₂⟩ := hδ l hl
  have h := (f.linked_iff ⟨l.1.inst, h₁⟩ ⟨l.2.inst, h₂⟩ l.1.pos l.2.pos).1 (Or.inl hl)
  simpa only [Occurrence.relabel, extend_of_lt _ h₁, extend_of_lt _ h₂] using h

/-- The *extension* of an isomorphism on the instances to an isomorphism of the core, by the
identity past the last instance, when the links of both interactions join instances. -/
def toIso (f : InstanceIso δ δ') (hδ : LinksAtInstances δ) (hδ' : LinksAtInstances δ') :
    TranscendentalSyntax.Interaction.Iso δ δ' where
  toFun := extend f.toEquiv
  invFun := extend f.toEquiv.symm
  toFun_lt _ h := extend_lt _ h
  invFun_lt _ h := extend_lt _ h
  left_inv n h := by
    rw [extend_of_lt _ h, extend_of_lt _ (f.toEquiv ⟨n, h⟩).2]
    simp
  right_inv m h := by
    rw [extend_of_lt _ h, extend_of_lt _ (f.toEquiv.symm ⟨m, h⟩).2]
    simp
  label n h := by
    rw [extend_of_lt _ h, List.getElem?_eq_getElem (f.toEquiv ⟨n, h⟩).2,
      List.getElem?_eq_getElem h]
    exact congrArg some (f.index_eq ⟨n, h⟩)
  links_fwd _ hl := f.linked_extend hδ hl
  links_bwd _ hl := f.symm.linked_extend hδ' hl

theorem toIso_toFun_of_lt (f : InstanceIso δ δ') (hδ : LinksAtInstances δ)
    (hδ' : LinksAtInstances δ') {n : ℕ} (h : n < δ.instances.length) :
    (f.toIso hδ hδ').toFun n = f.toEquiv ⟨n, h⟩ :=
  extend_of_lt _ h

/-- The restriction of the extension is the isomorphism itself. -/
@[simp] theorem ofIso_toIso (f : InstanceIso δ δ') (hδ : LinksAtInstances δ)
    (hδ' : LinksAtInstances δ') : ofIso (f.toIso hδ hδ') = f := by
  ext n
  rw [ofIso_toEquiv_apply, toIso_toFun_of_lt f hδ hδ' n.2]

end InstanceIso

/-- **The first paper's isomorphisms are the core's.** Two interactions whose links join
instances, admissible ones in particular, are isomorphic exactly when there is an isomorphism on
the instances between them. -/
theorem isomorphic_iff_nonempty_instanceIso {δ δ' : TranscendentalSyntax.Interaction ι}
    (hδ : LinksAtInstances δ) (hδ' : LinksAtInstances δ') :
    TranscendentalSyntax.Interaction.Isomorphic δ δ' ↔ Nonempty (InstanceIso δ δ') :=
  ⟨fun ⟨e⟩ => ⟨InstanceIso.ofIso e⟩, fun ⟨f⟩ => ⟨f.toIso hδ hδ'⟩⟩

namespace InstanceIso

variable {δ δ' : TranscendentalSyntax.Interaction ι}

/-! ## The automorphism group -/

/-- The automorphisms of an interaction form a group, under composition. -/
instance instGroup : Group (InstanceIso δ δ) where
  mul f g := g.trans f
  one := refl δ
  inv := symm
  mul_assoc _ _ _ := ext rfl
  one_mul _ := ext rfl
  mul_one _ := ext rfl
  inv_mul_cancel f := ext (Equiv.self_trans_symm f.toEquiv)

theorem mul_toEquiv (f g : InstanceIso δ δ) : (f * g).toEquiv = g.toEquiv.trans f.toEquiv := rfl

theorem one_toEquiv : (1 : InstanceIso δ δ).toEquiv = Equiv.refl _ := rfl

theorem inv_toEquiv (f : InstanceIso δ δ) : f⁻¹.toEquiv = f.toEquiv.symm := rfl

/-- The automorphisms as permutations of the instance numbers. -/
def toPerm : InstanceIso δ δ →* Equiv.Perm (Fin δ.instances.length) where
  toFun f := f.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem toPerm_injective : Function.Injective (toPerm : InstanceIso δ δ →* _) :=
  injective_toEquiv

variable (δ) in
/-- The number of automorphisms of an interaction, `|Aut δ|`. -/
noncomputable def autCard : ℕ := Nat.card (InstanceIso δ δ)

theorem autCard_pos (δ : TranscendentalSyntax.Interaction ι) : 0 < autCard δ :=
  Nat.card_pos (α := InstanceIso δ δ)

/-- Conjugating by an isomorphism. -/
def conj (f : InstanceIso δ δ') : InstanceIso δ δ ≃* InstanceIso δ' δ' where
  toFun g := f.symm.trans (g.trans f)
  invFun g := f.trans (g.trans f.symm)
  left_inv g := ext (Equiv.ext fun n => by simp)
  right_inv g := ext (Equiv.ext fun n => by simp)
  map_mul' g g' := ext (Equiv.ext fun n => by simp [mul_toEquiv])

/-- Isomorphic interactions have the same number of automorphisms. -/
theorem autCard_eq (f : InstanceIso δ δ') : autCard δ' = autCard δ :=
  (Nat.card_congr f.conj.toEquiv).symm

theorem autCard_eq_of_isomorphic (hδ : LinksAtInstances δ) (hδ' : LinksAtInstances δ')
    (h : TranscendentalSyntax.Interaction.Isomorphic δ δ') : autCard δ' = autCard δ := by
  obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso hδ hδ').1 h
  exact f.autCard_eq

/-! ## Rigidity -/

/-- **An interaction has exactly one automorphism exactly when every automorphism fixes every
instance.** -/
theorem autCard_eq_one_iff : autCard δ = 1 ↔ ∀ f : InstanceIso δ δ, ∀ n, f.toEquiv n = n := by
  rw [autCard, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs, -⟩ f n
    rw [Subsingleton.elim f (refl δ)]
    rfl
  · intro h
    refine ⟨⟨fun f g => ext (Equiv.ext fun n => by rw [h f n, h g n])⟩, ⟨refl δ⟩⟩

/-- The same, with the core's isomorphisms: when the links join instances, an interaction has
exactly one automorphism exactly when every isomorphism of the core of the interaction with
itself fixes every instance. -/
theorem autCard_eq_one_iff_forall_iso (hδ : LinksAtInstances δ) :
    autCard δ = 1 ↔ ∀ e : TranscendentalSyntax.Interaction.Iso δ δ,
      ∀ n < δ.instances.length, e.toFun n = n := by
  rw [autCard_eq_one_iff]
  constructor
  · intro h e n hn
    have := h (ofIso e) ⟨n, hn⟩
    rw [Fin.ext_iff, ofIso_toEquiv_apply] at this
    exact this
  · intro h f n
    have := h (f.toIso hδ hδ) n n.2
    rw [toIso_toFun_of_lt f hδ hδ n.2] at this
    exact Fin.ext this

/-- **An admissible tree has exactly one automorphism**, by the core's rigidity lemma (the first
paper's Lemma 5.8). -/
theorem autCard_eq_one_of_isTree {Symbol : Type*} {P : ι → Clause Symbol} {A : Symbol → Prop}
    (hδ : δ.Admissible P A) (ht : δ.IsTree) : autCard δ = 1 :=
  (autCard_eq_one_iff_forall_iso (linksAtInstances_of_admissible hδ)).2 fun e =>
    TranscendentalSyntax.Interaction.Iso.toFun_eq_self_of_isTree hδ ht e

end InstanceIso

end Contraction
