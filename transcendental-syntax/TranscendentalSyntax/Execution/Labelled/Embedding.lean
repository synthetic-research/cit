import TranscendentalSyntax.Execution.Labelled.Enriched

/-!
# The embedding of programmes

The paper's Proposition `prop:embedding` (item F45 of its list of Lean declarations): for
every programme `P` and symbols `A`, the execution of `ι(P)` on `A` and the execution of `P` on
`A` with structural maximality have the same interactions, classes and resolvents, the labels
of the residuals are their templates, and, since `ι(Ψ ⊎ T) = ι(Ψ) ⊎ ι(T)`, the execution of
`ι(Ψ) ⊎ ι(T)` is that of `Ψ ⊎ T`.

* The requirement of `ι(P)` is the requirement of structural maximality
  (`EnrichedObject.required_embed`), so completeness is structural maximality
  (`EnrichedObject.complete_embed`), and the accepted interactions are the same
  (`EnrichedObject.accepted_embed`).
* The classes are in bijection by the identity on interactions, for every object equal to
  `ι(P)` (`EnrichedObject.embedClass`, `EnrichedObject.embedClassInv`,
  `EnrichedObject.embedClassInv_embedClass`, `EnrichedObject.embedClass_embedClassInv`).
* For each interaction, the residual's values are its resolvent over `P`
  (`EnrichedObject.residual_embed_values`), and its labels are the items of `P` at its unlinked
  occurrences (`EnrichedObject.residual_embed_labels`). For each class, the two resolvents are
  variants (`EnrichedObject.resolvent_embedClass`): each execution fixes its own
  representative, and the two are isomorphic.
* `EnrichedObject.embedding` collects the statement for `ι(P)`, and
  `EnrichedObject.embedding_union` for `ι(Ψ) ⊎ ι(T)`.

There is no hypothesis on `P`: the paper's constellations are in ES2022's objective fragment,
which every programme of this library is.
-/

namespace TranscendentalSyntax

universe u v

variable {Symbol : Type v}

namespace EnrichedObject

variable {ι κ : Type u}

/-- In `ι(P)`, a literal is required on `A` exactly when structural maximality requires it. -/
theorem required_embed {P : ι → Clause Symbol} {A : Symbol → Prop} {a : Literal Symbol} :
    (embed P).Required A a ↔ Completion.maximal.Requires P A a := by
  unfold Required Completion.Requires HasPartner
  simp only [obligation_embed]
  constructor
  · rintro ⟨hA, b, ⟨i, hb⟩, hab⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
    exact ⟨hA, i, k, b, hk, hab⟩
  · rintro ⟨hA, i, k, b, hk, hab⟩
    exact ⟨hA, b, ⟨i, List.mem_of_getElem? hk⟩, hab⟩

/-- Completeness in `ι(P)` is structural maximality in `P`. -/
theorem complete_embed {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι} :
    (embed P).Complete A δ ↔ δ.Complete P A .maximal := by
  unfold Complete Interaction.Complete
  rw [embed_labels]
  simp only [required_embed]

/-- **The interactions of `ι(P)`.** An interaction is accepted over `ι(P)` exactly when it is
accepted over `P` with structural maximality. -/
theorem accepted_embed {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι} :
    (embed P).Accepted A δ ↔ δ.Accepted P A .maximal := by
  have hv := embed_values P
  constructor
  · intro h
    have ha := h.admissible
    have hs := h.solvable
    rw [hv] at ha hs
    exact ⟨ha, hs, complete_embed.mp h.complete⟩
  · intro h
    have ha := h.admissible
    have hs := h.solvable
    rw [← hv] at ha hs
    exact ⟨ha, hs, complete_embed.mpr h.complete⟩

/-- The residual of an interaction over `ι(P)` has the resolvent over `P` as values. -/
theorem residual_embed_values [DecidableEq Symbol] {P : ι → Clause Symbol} (δ : Interaction ι) :
    ((embed P).residual δ).values = δ.resolvent P := by
  rw [residual_values, embed_values]

/-- The labels of the residual of an interaction over `ι(P)` are its templates: the items of
`P` at its unlinked occurrences, of which the values are instances. -/
theorem residual_embed_labels [DecidableEq Symbol] {P : ι → Clause Symbol} (δ : Interaction ι) :
    ((embed P).residual δ).labels = (δ.unlinked P).filterMap (δ.item P) := by
  unfold residual residualWith LabelledClause.labels
  rw [List.map_filterMap, embed_values]
  congr 1
  funext o
  rw [Option.map_map, ← embed_labels P, item_labels, embed_labels]
  rfl

variable {X : EnrichedObject ι Symbol} {P : ι → Clause Symbol} {A : Symbol → Prop}

theorem accepted_of_eq_embed (hX : X = embed P) {δ : Interaction ι} :
    X.Accepted A δ ↔ δ.Accepted P A .maximal := by
  subst hX
  exact accepted_embed

/-- The class map of the embedding: an object equal to `ι(P)` has the classes of `P` under
structural maximality, by the identity on interactions. -/
def embedClass (hX : X = embed P) (A : Symbol → Prop) :
    EnrichedExecution X A → Execution P A .maximal :=
  Quotient.lift (fun δ => Execution.mk P A .maximal δ.1 ((accepted_of_eq_embed hX).mp δ.2))
    fun _ _ h => Quotient.sound h

/-- The inverse of the class map of the embedding. -/
def embedClassInv (hX : X = embed P) (A : Symbol → Prop) :
    Execution P A .maximal → EnrichedExecution X A :=
  Quotient.lift (fun δ => EnrichedExecution.mk X A δ.1 ((accepted_of_eq_embed hX).mpr δ.2))
    fun _ _ h => Quotient.sound h

theorem embedClass_mk (hX : X = embed P) (δ : Interaction ι) (h : X.Accepted A δ) :
    embedClass hX A (EnrichedExecution.mk X A δ h) =
      Execution.mk P A .maximal δ ((accepted_of_eq_embed hX).mp h) :=
  rfl

theorem embedClassInv_embedClass (hX : X = embed P) :
    Function.LeftInverse (embedClassInv hX A) (embedClass hX A) := by
  intro c
  induction c using Quotient.ind
  rfl

theorem embedClass_embedClassInv (hX : X = embed P) :
    Function.RightInverse (embedClassInv hX A) (embedClass hX A) := by
  intro c
  induction c using Quotient.ind
  rfl

/-- The resolvent of a class of `ι(P)` is a variant of the resolvent of its class for `P`. -/
theorem resolvent_embedClass [DecidableEq Symbol] (hX : X = embed P)
    (c : EnrichedExecution X A) :
    Clause.Variant (EnrichedExecution.resolvent X A c)
      (Execution.resolvent P A .maximal (embedClass hX A c)) := by
  obtain ⟨δ, h, rfl⟩ := EnrichedExecution.exists_mk X A c
  have h' := (accepted_of_eq_embed hX).mp h
  rw [embedClass_mk]
  have h1 := (EnrichedExecution.resolvent_mk X A δ h).symm
  have hv : X.values = P := by
    subst hX
    exact embed_values P
  rw [hv] at h1
  obtain ⟨e⟩ := Execution.isomorphic_rep P A .maximal δ h'
  exact h1.trans (e.resolvent_variant P)

/-- **The embedding (Proposition `prop:embedding`).** For every programme `P` and symbols `A`,
the execution of `ι(P)` on `A` and the execution of `P` on `A` with structural maximality have
the same interactions, and their classes are in bijection, by the identity on interactions,
with resolvents that agree up to permutation and renaming. -/
theorem embedding [DecidableEq Symbol] (P : ι → Clause Symbol) (A : Symbol → Prop) :
    (∀ δ : Interaction ι, (embed P).Accepted A δ ↔ δ.Accepted P A .maximal) ∧
    Function.LeftInverse (embedClassInv rfl A) (embedClass (P := P) rfl A) ∧
    Function.RightInverse (embedClassInv rfl A) (embedClass (P := P) rfl A) ∧
    ∀ c, Clause.Variant (EnrichedExecution.resolvent (embed P) A c)
      (Execution.resolvent P A .maximal (embedClass rfl A c)) :=
  ⟨fun _ => accepted_embed, embedClassInv_embedClass rfl, embedClass_embedClassInv rfl,
    resolvent_embedClass rfl⟩

/-- **The embedding of a union.** Since `ι(Ψ ⊎ T) = ι(Ψ) ⊎ ι(T)`, the execution of
`ι(Ψ) ⊎ ι(T)` has the classes of `Ψ ⊎ T` with structural maximality, with resolvents that
agree up to permutation and renaming. -/
theorem embedding_union [DecidableEq Symbol] (Ψ : ι → Clause Symbol) (T : κ → Clause Symbol)
    (A : Symbol → Prop) :
    let h := (embed_union Ψ T).symm
    Function.LeftInverse (embedClassInv h A) (embedClass h A) ∧
    Function.RightInverse (embedClassInv h A) (embedClass h A) ∧
    ∀ c, Clause.Variant (EnrichedExecution.resolvent ((embed Ψ).union (embed T)) A c)
      (Execution.resolvent (Sum.elim Ψ T) A .maximal (embedClass h A c)) :=
  ⟨embedClassInv_embedClass _, embedClass_embedClassInv _, resolvent_embedClass _⟩

end EnrichedObject

end TranscendentalSyntax
