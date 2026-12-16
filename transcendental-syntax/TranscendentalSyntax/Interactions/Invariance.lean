import TranscendentalSyntax.Interactions.Isomorphism
import TranscendentalSyntax.Interactions.Solvability
import TranscendentalSyntax.Interactions.Variants
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Connectivity
import TranscendentalSyntax.Interactions.Slots

/-!
# Invariance under isomorphism

What an isomorphism `e : Iso δ δ'` of interactions preserves.

* **Occurrences.** The item and the literal at an occurrence `o` of `δ` are those at its image
  `o.relabel e.toFun` (`Iso.item_relabel`, `Iso.literal_relabel`), and `o` is linked exactly
  when its image is (`Iso.relabel_mem_endpoints_iff`). So the unlinked occurrences of `δ'` are
  the images of those of `δ`, in another order (`Iso.unlinked_perm`).
* **Equations and solvability.** The equations of `δ'` are those of `δ`, with the variables of
  instance `n` renamed to those of instance `e.toFun n` (`renameSlots`): a unifier of the
  equations of `δ'` gives one of `δ`'s (`Iso.solves_rename`). So solvability is invariant
  (`Iso.solvable_iff`), with no hypothesis.
* **Resolvents.** Two principal unifiers of one interaction give variant resolvents
  (`resolventWith_variant`), and isomorphic interactions have variant resolvents
  (`Iso.resolvent_variant`), with no hypothesis: for interactions that are not solvable the
  placeholder resolvents are variants too.
* **Admissibility.** `Iso` relates the link lists by membership, through maps unconstrained
  outside the instance ranges, so it preserves neither disjointness nor the existence of the
  linked instances (see its docstring). Admissibility transfers when the target's links are
  disjoint and name existing instances (`Iso.admissible`). Between two interactions whose links
  are disjoint and name existing instances, admissible ones in particular, the isomorphism maps
  the linked occurrences of one bijectively onto those of the other (`Iso.endpoints_perm`,
  `Iso.endpoints_perm_of_admissible`) and admissibility is invariant (`Iso.admissible_iff`).

Sources. Among interactions whose links are disjoint and name existing occurrences, `Iso` is the
isomorphism of the paper's Definition 2.6 (`def:diagram`): a bijection on vertices and edges that
preserves the labels of vertices and of edges, hence positions. ES2022 takes the graph of a
diagram "up to renaming of the vertices and edges" (Definition 2.16). The paper's Definition 2.8
(`def:correct`, ES2022's Definitions 2.21 and 2.23) takes the principal solution "unique up to
renaming"; `resolventWith_variant` is the statement that the resolvent then is unique up to
renaming. `Iso.resolvent_variant` is what makes the star of a class in the paper's Definition 2.11
(`def:execution`, items F7 and F8) independent of its representative, up to renaming and
reordering.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

open FiniteUnification

variable {ι : Type u} {Symbol : Type v}

section Equations

variable {P : ι → Clause Symbol} {δ : Interaction ι}

theorem argument_eq_some {o : Occurrence} {t : Term Symbol} :
    δ.argument P o = some t ↔ ∃ a, δ.literal P o = some a ∧ a.arg.rename (slot o.inst) = t := by
  simp [argument]

theorem inst_lt_of_argument_eq_some {o : Occurrence} {t : Term Symbol}
    (h : δ.argument P o = some t) : o.inst < δ.instances.length := by
  obtain ⟨a, ha, -⟩ := argument_eq_some.mp h
  exact inst_lt_of_literal_eq_some ha

/-- The equations of an interaction: one for each link whose ends hold literals, between the
arguments of the two literals. -/
theorem mem_equations {q : Equation Symbol} :
    q ∈ δ.equations P ↔
      ∃ l ∈ δ.links, δ.argument P l.1 = some q.1 ∧ δ.argument P l.2 = some q.2 := by
  unfold equations
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, h⟩
    refine ⟨l, hl, ?_⟩
    cases h₁ : δ.argument P l.1 with
    | none => simp [h₁] at h
    | some s =>
        cases h₂ : δ.argument P l.2 with
        | none => simp [h₁, h₂] at h
        | some t =>
            simp only [h₁, h₂, Option.some.injEq] at h
            subst h
            exact ⟨rfl, rfl⟩
  · rintro ⟨l, hl, h₁, h₂⟩
    exact ⟨l, hl, by rw [h₁, h₂]⟩

theorem mem_equations_of_mem_links {l : Link} (hl : l ∈ δ.links) {s t : Term Symbol}
    (hs : δ.argument P l.1 = some s) (ht : δ.argument P l.2 = some t) :
    (s, t) ∈ δ.equations P :=
  mem_equations.mpr ⟨l, hl, hs, ht⟩

end Equations

section Resolvents

variable {P : ι → Clause Symbol} {δ : Interaction ι}

/-- Substituting into a resolvent is taking the resolvent with the composite substitution. -/
theorem resolventWith_subst (μ θ : Nat → Term Symbol) :
    (δ.resolventWith P μ).subst θ = δ.resolventWith P (fun v => (μ v).subst θ) := by
  unfold resolventWith Clause.subst
  rw [List.map_filterMap]
  congr 1
  funext o
  cases δ.item P o <;> simp [Item.subst_comp]

theorem resolventWith_instanceOf {μ ν : Nat → Term Symbol} (hμ : Principal (δ.equations P) μ)
    (hν : Solves (δ.equations P) ν) :
    Clause.InstanceOf (δ.resolventWith P μ) (δ.resolventWith P ν) := by
  obtain ⟨θ, hθ⟩ := hμ.2 ν hν
  refine ⟨θ, List.Perm.of_eq ?_⟩
  rw [resolventWith_subst]
  exact congrArg (δ.resolventWith P) (funext fun v => (hθ v).symm)

/-- Two principal unifiers of an interaction's equations give variant resolvents: each is an
instance of the other, in the same order. -/
theorem resolventWith_variant {μ ν : Nat → Term Symbol} (hμ : Principal (δ.equations P) μ)
    (hν : Principal (δ.equations P) ν) :
    Clause.Variant (δ.resolventWith P μ) (δ.resolventWith P ν) :=
  ⟨resolventWith_instanceOf hμ hν.1, resolventWith_instanceOf hν hμ.1⟩

end Resolvents

private theorem filterMap_congr {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
        filterMap_congr fun b hb => h b (List.mem_cons_of_mem a hb)]

namespace Iso

variable {δ δ' : Interaction ι} (e : Iso δ δ')

@[simp] theorem symm_toFun : e.symm.toFun = e.invFun := rfl

@[simp] theorem symm_invFun : e.symm.invFun = e.toFun := rfl

theorem relabel_relabel {o : Occurrence} (ho : o.inst < δ.instances.length) :
    (o.relabel e.toFun).relabel e.invFun = o := by
  cases o
  simp [Occurrence.relabel, e.left_inv _ ho]

theorem relabel_injective {o o' : Occurrence} (ho : o.inst < δ.instances.length)
    (ho' : o'.inst < δ.instances.length) (h : o.relabel e.toFun = o'.relabel e.toFun) :
    o = o' := by
  rw [← e.relabel_relabel ho, ← e.relabel_relabel ho', h]

section Occurrences

variable (P : ι → Clause Symbol)

/-- An isomorphism carries occurrences to occurrences: the item at an occurrence is the item
at its image. -/
theorem item_relabel {o : Occurrence} (ho : o.inst < δ.instances.length) :
    δ'.item P (o.relabel e.toFun) = δ.item P o := by
  simp only [item, Occurrence.relabel_inst, Occurrence.relabel_pos, e.label o.inst ho]

/-- An isomorphism carries occurrences to occurrences: the literal at an occurrence is the
literal at its image. -/
theorem literal_relabel {o : Occurrence} (ho : o.inst < δ.instances.length) :
    δ'.literal P (o.relabel e.toFun) = δ.literal P o := by
  simp only [literal, e.item_relabel P ho]

/-- The argument at the image of an occurrence is the argument at the occurrence, with the
variables of instance `n` renamed to those of instance `e.toFun n`. -/
theorem argument_relabel {o : Occurrence} (ho : o.inst < δ.instances.length) :
    δ'.argument P (o.relabel e.toFun) =
      (δ.argument P o).map (Term.rename (renameSlots e.toFun)) := by
  simp only [argument, e.literal_relabel P ho, Option.map_map, Occurrence.relabel_inst]
  congr 1
  funext a
  simp [Term.rename, Term.subst_comp]

end Occurrences

theorem relabel_mem_endpoints {o : Occurrence} (h : o ∈ δ.endpoints) :
    o.relabel e.toFun ∈ δ'.endpoints := by
  obtain ⟨l, hl, ho⟩ := mem_endpoints.mp h
  have hlink := e.links_fwd l hl
  rcases ho with rfl | rfl
  · exact hlink.left_mem_endpoints
  · exact hlink.right_mem_endpoints

/-- An occurrence is linked exactly when its image is. -/
theorem relabel_mem_endpoints_iff {o : Occurrence} (ho : o.inst < δ.instances.length) :
    o.relabel e.toFun ∈ δ'.endpoints ↔ o ∈ δ.endpoints := by
  refine ⟨fun h => ?_, e.relabel_mem_endpoints⟩
  have := e.symm.relabel_mem_endpoints h
  rwa [symm_toFun, e.relabel_relabel ho] at this

theorem relabel_mem_unlinked_iff (P : ι → Clause Symbol) {o : Occurrence}
    (ho : o.inst < δ.instances.length) :
    o.relabel e.toFun ∈ δ'.unlinked P ↔ o ∈ δ.unlinked P := by
  rw [mem_unlinked, mem_unlinked, e.relabel_mem_endpoints_iff ho, mem_occurrences_iff,
    mem_occurrences_iff, e.item_relabel P ho]

/-- The unlinked occurrences of `δ'` are the images of those of `δ`, in another order. -/
theorem unlinked_perm (P : ι → Clause Symbol) :
    ((δ.unlinked P).map (Occurrence.relabel e.toFun)).Perm (δ'.unlinked P) := by
  have hnd : ((δ.unlinked P).map (Occurrence.relabel e.toFun)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact unlinked_nodup.imp_of_mem fun ha hb hab hfab =>
      hab (e.relabel_injective (inst_lt_of_mem_unlinked ha) (inst_lt_of_mem_unlinked hb) hfab)
  rw [List.perm_ext_iff_of_nodup hnd unlinked_nodup]
  intro o'
  constructor
  · intro h
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
    exact (e.relabel_mem_unlinked_iff P (inst_lt_of_mem_unlinked ho)).mpr ho
  · intro h
    have hlt := inst_lt_of_mem_unlinked h
    refine List.mem_map.mpr ⟨o'.relabel e.invFun, ?_, e.symm.relabel_relabel hlt⟩
    exact (e.symm.relabel_mem_unlinked_iff P hlt).mpr h

/-- An isomorphism maps the linked occurrences of one interaction bijectively onto those of the
other, when the links of both are disjoint and name existing instances. -/
theorem endpoints_perm (hδ : ∀ o ∈ δ.endpoints, o.inst < δ.instances.length)
    (hnd : δ.endpoints.Nodup) (hδ' : ∀ o ∈ δ'.endpoints, o.inst < δ'.instances.length)
    (hnd' : δ'.endpoints.Nodup) :
    (δ.endpoints.map (Occurrence.relabel e.toFun)).Perm δ'.endpoints := by
  have hmap : (δ.endpoints.map (Occurrence.relabel e.toFun)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hnd.imp_of_mem fun ha hb hab hfab =>
      hab (e.relabel_injective (hδ _ ha) (hδ _ hb) hfab)
  rw [List.perm_ext_iff_of_nodup hmap hnd']
  intro o'
  constructor
  · intro h
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h
    exact e.relabel_mem_endpoints ho
  · intro h
    have hlt := hδ' o' h
    refine List.mem_map.mpr ⟨o'.relabel e.invFun, ?_, e.symm.relabel_relabel hlt⟩
    exact e.symm.relabel_mem_endpoints h

/-- Between admissible interactions, an isomorphism maps the linked occurrences of one
bijectively onto those of the other. -/
theorem endpoints_perm_of_admissible {P : ι → Clause Symbol} {A : Symbol → Prop}
    (hδ : δ.Admissible P A) (hδ' : δ'.Admissible P A) :
    (δ.endpoints.map (Occurrence.relabel e.toFun)).Perm δ'.endpoints :=
  e.endpoints_perm (fun _ => hδ.inst_lt_of_mem_endpoints) hδ.disjoint
    (fun _ => hδ'.inst_lt_of_mem_endpoints) hδ'.disjoint

section Solvability

variable (P : ι → Clause Symbol)

include e

/-- A unifier of the equations of `δ'` gives a unifier of the equations of `δ`, by renaming the
variables of each instance to those of its image. -/
theorem solves_rename {ρ : Nat → Term Symbol} (h : Solves (δ'.equations P) ρ) :
    Solves (δ.equations P) (fun v => ρ (renameSlots e.toFun v)) := by
  intro q hq
  obtain ⟨l, hl, h₁, h₂⟩ := mem_equations.mp hq
  have h₁' : δ'.argument P (l.1.relabel e.toFun) =
      some (q.1.rename (renameSlots e.toFun)) := by
    rw [e.argument_relabel P (inst_lt_of_argument_eq_some h₁), h₁]
    rfl
  have h₂' : δ'.argument P (l.2.relabel e.toFun) =
      some (q.2.rename (renameSlots e.toFun)) := by
    rw [e.argument_relabel P (inst_lt_of_argument_eq_some h₂), h₂]
    rfl
  rcases e.links_fwd l hl with hlink | hlink
  · have := h _ (mem_equations_of_mem_links hlink h₁' h₂')
    simp only [Term.subst_rename] at this
    exact this
  · have := h _ (mem_equations_of_mem_links hlink h₂' h₁')
    simp only [Term.subst_rename] at this
    exact this.symm

theorem solvable (h : δ.Solvable P) : δ'.Solvable P := by
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨_, e.symm.solves_rename P hρ⟩

/-- Solvability is invariant under isomorphism. -/
theorem solvable_iff : δ.Solvable P ↔ δ'.Solvable P :=
  ⟨e.solvable P, e.symm.solvable P⟩

end Solvability

section Resolvents

variable (P : ι → Clause Symbol)

/-- The resolvent of `δ'` is an instance of that of `δ`, up to order, when the substitution of
`δ'` on the variables of each image instance factors through the substitution of `δ` on the
variables of the instance. -/
theorem instanceOf_resolventWith {μ μ' θ : Nat → Term Symbol}
    (h : ∀ n < δ.instances.length, ∀ x, μ' (slot (e.toFun n) x) = (μ (slot n x)).subst θ) :
    Clause.InstanceOf (δ.resolventWith P μ) (δ'.resolventWith P μ') := by
  refine ⟨θ, List.Perm.trans (List.Perm.of_eq ?_) ((e.unlinked_perm P).filterMap _)⟩
  rw [resolventWith_subst]
  unfold resolventWith
  rw [List.filterMap_map]
  apply filterMap_congr
  intro o ho
  have hlt := inst_lt_of_mem_unlinked ho
  simp only [Function.comp_apply, e.item_relabel P hlt, Occurrence.relabel_inst]
  cases δ.item P o with
  | none => rfl
  | some x =>
      simp only [Option.map_some, Item.rename, Item.subst_comp, Term.subst_var]
      congr 2
      funext y
      exact (h o.inst hlt y).symm

include e in
theorem instanceOf_resolvent [DecidableEq Symbol] :
    Clause.InstanceOf (δ.resolvent P) (δ'.resolvent P) := by
  unfold resolvent
  cases hμ : δ.unifier P with
  | some μ =>
      obtain ⟨μ', hμ'⟩ :=
        solvable_iff_unifier.mp (e.solvable P (solvable_iff_unifier.mpr ⟨μ, hμ⟩))
      rw [hμ']
      simp only [Option.getD_some]
      obtain ⟨θ, hθ⟩ :=
        (unifier_principal hμ).2 _ (e.solves_rename P (unifier_principal hμ').1)
      exact e.instanceOf_resolventWith P fun n _ x => by simpa using hθ (slot n x)
  | none =>
      have hδ' : δ'.unifier P = none := by
        cases h' : δ'.unifier P with
        | none => rfl
        | some μ' =>
            obtain ⟨μ, hμ'⟩ :=
              solvable_iff_unifier.mp (e.symm.solvable P (solvable_iff_unifier.mpr ⟨μ', h'⟩))
            rw [hμ] at hμ'
            cases hμ'
      rw [hδ']
      simp only [Option.getD_none]
      exact e.instanceOf_resolventWith P (θ := fun v => .var (renameSlots e.toFun v))
        fun n _ x => by simp

include e in
/-- Isomorphic interactions have variant resolvents: each is, up to order, an instance of the
other. This holds for every isomorphism; for interactions that are not solvable it concerns the
placeholder resolvents. -/
theorem resolvent_variant [DecidableEq Symbol] :
    Clause.Variant (δ.resolvent P) (δ'.resolvent P) :=
  ⟨e.instanceOf_resolvent P, e.symm.instanceOf_resolvent P⟩

end Resolvents

section Admissibility

variable {P : ι → Clause Symbol} {A : Symbol → Prop}

theorem adjacent {a b : Nat} (h : δ.Adjacent a b) : δ'.Adjacent (e.toFun a) (e.toFun b) := by
  obtain ⟨l, hl, hab⟩ := h
  rcases e.links_fwd l hl with h' | h' <;> refine ⟨_, h', ?_⟩ <;>
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem reaches {a b : Nat} (h : δ.Reaches a b) : δ'.Reaches (e.toFun a) (e.toFun b) :=
  Reaches.map e.toFun e.adjacent h

include e in
/-- Admissibility transfers along an isomorphism to an interaction whose links are disjoint and
name existing instances. `Iso` alone guarantees neither: see its docstring. -/
theorem admissible (h : δ.Admissible P A) (hnd : δ'.endpoints.Nodup)
    (hex : ∀ o ∈ δ'.endpoints, o.inst < δ'.instances.length) : δ'.Admissible P A where
  nonempty := by
    intro hnil
    have := e.toFun_lt 0 (List.length_pos_iff.mpr h.nonempty)
    rw [hnil] at this
    exact Nat.not_lt_zero _ this
  complementary := by
    intro l' hl'
    have h₁ := hex l'.1 (Linked.left_mem_endpoints (Or.inl hl'))
    have h₂ := hex l'.2 (Linked.right_mem_endpoints (Or.inl hl'))
    rcases e.links_bwd l' hl' with hl | hl
    · obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary _ hl
      refine ⟨a, b, ?_, ?_, hA, hab⟩
      · rw [← e.symm.literal_relabel P h₁]
        exact ha
      · rw [← e.symm.literal_relabel P h₂]
        exact hb
    · obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary _ hl
      refine ⟨b, a, ?_, ?_, hab.2.1 ▸ hA, hab.symm⟩
      · rw [← e.symm.literal_relabel P h₁]
        exact hb
      · rw [← e.symm.literal_relabel P h₂]
        exact ha
  disjoint := hnd
  connected := by
    intro m hm
    have hr : ∀ k < δ'.instances.length, δ'.Reaches (e.toFun 0) k := by
      intro k hk
      have := e.reaches (h.connected (e.invFun k) (e.invFun_lt k hk))
      rwa [e.right_inv k hk] at this
    exact (hr 0 (Nat.lt_of_le_of_lt (Nat.zero_le m) hm)).symm.trans (hr m hm)

include e in
/-- Between two interactions whose links are disjoint and name existing instances, admissibility
is invariant under isomorphism. -/
theorem admissible_iff (hnd : δ.endpoints.Nodup)
    (hex : ∀ o ∈ δ.endpoints, o.inst < δ.instances.length) (hnd' : δ'.endpoints.Nodup)
    (hex' : ∀ o ∈ δ'.endpoints, o.inst < δ'.instances.length) :
    δ.Admissible P A ↔ δ'.Admissible P A :=
  ⟨fun h => e.admissible h hnd' hex', fun h => e.symm.admissible h hnd hex⟩

end Admissibility

end Iso

end Interaction

end TranscendentalSyntax
