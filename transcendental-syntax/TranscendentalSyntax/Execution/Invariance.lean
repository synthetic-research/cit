import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Execution.Execution

/-!
# Completion and execution are invariant under isomorphism

* **Completion.** For every completion, an interaction is complete exactly when an isomorphic one
  is (`Iso.complete_iff`), with no hypothesis.
* **Acceptance.** Acceptance transfers along an isomorphism to an interaction whose links are
  disjoint and name existing instances (`Iso.accepted`); `Iso` alone guarantees neither (see its
  docstring). The clean forms: acceptance transfers to an admissible interaction
  (`Iso.accepted_of_admissible`), it is invariant between two admissible interactions
  (`Iso.accepted_iff`), and two accepted interactions are in the same class exactly when they are
  isomorphic (`Execution.mk_eq_mk_iff`).
* **The resolvent of a class.** It is a variant of the resolvent of each accepted member of the
  class (`Execution.resolvent_mk_variant`): it does not depend on the representative the
  execution fixes, up to permutation and renaming.

Sources. The paper's Definition 2.11 (`def:execution`, items F7 and F8) presents an execution as
one star for each class, from a fixed representative, and as the set of entries, stars up to
renaming of variables and reordering of rays. `Execution.resolvent_mk_variant` is the statement
that the entry of a class does not depend on the representative. ES2022 defines execution from
the actualisations of correct saturated diagrams (Definition 2.27), with diagrams up to renaming
of vertices and edges (Definition 2.16).
-/

namespace TranscendentalSyntax

universe u v

variable {ι : Type u} {Symbol : Type v}

namespace Interaction

namespace Iso

variable {δ δ' : Interaction ι} (e : Iso δ δ') {P : ι → Clause Symbol} {A : Symbol → Prop}
  {c : Completion}

include e in
theorem complete (h : δ.Complete P A c) : δ'.Complete P A c := by
  intro o' a ha hreq
  have hlt := inst_lt_of_literal_eq_some ha
  have ha' : δ.literal P (o'.relabel e.invFun) = some a := by
    rw [← symm_toFun, e.symm.literal_relabel P hlt]
    exact ha
  have := e.relabel_mem_endpoints (h _ a ha' hreq)
  rwa [← symm_toFun, ← symm_invFun, e.symm.relabel_relabel hlt] at this

include e in
/-- For every completion, completeness is invariant under isomorphism. -/
theorem complete_iff : δ.Complete P A c ↔ δ'.Complete P A c :=
  ⟨e.complete, e.symm.complete⟩

include e in
/-- Acceptance transfers along an isomorphism to an interaction whose links are disjoint and
name existing instances. -/
theorem accepted (h : δ.Accepted P A c) (hnd : δ'.endpoints.Nodup)
    (hex : ∀ o ∈ δ'.endpoints, o.inst < δ'.instances.length) : δ'.Accepted P A c where
  admissible := e.admissible h.admissible hnd hex
  solvable := e.solvable P h.solvable
  complete := e.complete h.complete

include e in
/-- Acceptance transfers along an isomorphism to an admissible interaction. -/
theorem accepted_of_admissible (h : δ.Accepted P A c) (h' : δ'.Admissible P A) :
    δ'.Accepted P A c :=
  e.accepted h h'.disjoint fun _ => h'.inst_lt_of_mem_endpoints

include e in
/-- Between two admissible interactions, acceptance is invariant under isomorphism. -/
theorem accepted_iff (hδ : δ.Admissible P A) (hδ' : δ'.Admissible P A) :
    δ.Accepted P A c ↔ δ'.Accepted P A c :=
  ⟨fun h => e.accepted_of_admissible h hδ', fun h => e.symm.accepted_of_admissible h hδ⟩

end Iso

end Interaction

namespace Execution

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}

/-- Two accepted interactions are in the same class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {δ δ' : Interaction ι} (h : δ.Accepted P A c) (h' : δ'.Accepted P A c) :
    mk P A c δ h = mk P A c δ' h' ↔ Interaction.Isomorphic δ δ' :=
  ⟨fun hmk => Quotient.exact hmk, fun hiso => Quotient.sound hiso⟩

/-- The resolvent of a class is a variant of the resolvent of each accepted member: it does not
depend on the representative, up to permutation and renaming. -/
theorem resolvent_mk_variant [DecidableEq Symbol] {δ : Interaction ι} (h : δ.Accepted P A c) :
    Clause.Variant (resolvent P A c (mk P A c δ h)) (δ.resolvent P) := by
  obtain ⟨e⟩ := isomorphic_rep P A c δ h
  exact (e.resolvent_variant P).symm

end Execution

end TranscendentalSyntax
