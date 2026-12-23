import TranscendentalSyntax.Staging.Labelled.Adequacy
import TranscendentalSyntax.Execution.Labelled.Embedding

/-!
# Hiding adequacy with a plain programme as the context

Read with the context as a second plain programme, hiding adequacy compares a partial execution
with the execution of the union. For plain programmes `Φ'` and `Φ` and symbols `A` and `B`, when
no literal of `Φ'` has a symbol in `B`:

* **Sets.** The execution of `ι(Φ') ⊎ Hide_B(ι(Φ))` on `A ∪ B` and the execution of
  `Φ' ⊎ Φ` on `A ∪ B`, with structural maximality, have the same resolvents, in the reading
  `≃_E` (`Readings.SameClauses`; `Programme.hide_embed_sameClauses`). It is hiding adequacy
  on sets (`Programme.hiding_sameClauses`) with `X = ι(Φ)`, `W = ι(Φ')`, `B` hidden and
  `A ∪ B` executed, followed by the embedding of the union, whose classes are matched with those
  of `Φ' ⊎ Φ` (`Programme.embed_union_sameCounts`, from `Programme.embedClass` and
  `Programme.embed_union`).
* **Counts.** When the map `q` of that instance is injective, the two executions are `≃_#`
  (`Readings.SameCounts`; `Programme.hide_embed_sameCounts_of_injective`), through
  `Programme.hiding_sameCounts_of_injective`.

No hypothesis on `Φ` is needed, and `A` and `B` need not be disjoint.

Source: the paper's Proposition `prop:H` (F50). The paper writes `Hide_B(ι(Φ)) ⊎ ι(Φ')` and
`Φ ⊎ Φ'`; the context comes first here, as in `Programme.ContextEquivE`. Its programmes are
objective constellations; every clause is objective here, since signs occur only at the head of a
literal. Its selections are closed under `op`; a selection here is a set of symbols, read with
both signs. The counts under the paper's rigidity condition `Rig_pub(B, A ∪ B)`, which makes `q`
injective (Theorem `thm:HA`, item 3), are in `Staging/Labelled/Fibres.lean`
(`Programme.hide_embed_sameCounts_of_rigidPub`).
-/

namespace TranscendentalSyntax

universe u v

namespace Programme

variable {Symbol : Type v} [DecidableEq Symbol] {ι κ : Type u}

omit [DecidableEq Symbol] in
/-- A plain programme with no literal on the symbols `B` gives a programme that avoids `B`: a
literal it requires is complementary to one of its literals, with the same symbol. -/
theorem avoids_embed {Φ : κ → Clause Symbol} {B : Symbol → Prop}
    (h : ∀ k a, Item.literal a ∈ Φ k → ¬ B a.symbol) : (embed Φ).Avoids B := fun a ha => by
  obtain ⟨b, ⟨k, hk⟩, hab⟩ := requirement_embed.mp ha
  rw [hab.2.1]
  exact h k b hk

/-- **The embedding of a union, in the reading `≃_#`** (Proposition `prop:embedding`, F45): the
classes of `ι(Φ') ⊎ ι(Φ)` and those of `Φ' ⊎ Φ` with structural maximality are matched, with
variant resolvents, since `ι(Φ' ⊎ Φ) = ι(Φ') ⊎ ι(Φ)` (`Programme.embed_union`). -/
theorem embed_union_sameCounts (Φ' : κ → Clause Symbol) (Φ : ι → Clause Symbol)
    (C : Symbol → Prop) :
    Readings.SameCounts (ProgrammeExecution.resolvent ((embed Φ').union (embed Φ)) C)
      (Execution.resolvent (Sum.elim Φ' Φ) C .maximal) :=
  ⟨{ toFun := embedClass (embed_union Φ' Φ).symm C
     invFun := embedClassInv (embed_union Φ' Φ).symm C
     left_inv := embedClassInv_embedClass _
     right_inv := embedClass_embedClassInv _
     variant := resolvent_embedClass _ }⟩

/-- **Proposition `prop:H`, on sets.** When no literal of `Φ'` has a symbol in `B`,
`Ex_{A∪B}(ι(Φ') ⊎ Hide_B(ι(Φ))) ≃_E Ex_{A∪B}(Φ' ⊎ Φ)`, the latter with structural maximality:
every class of either has a class of the other with a variant resolvent. -/
theorem hide_embed_sameClauses (Φ' : κ → Clause Symbol) (Φ : ι → Clause Symbol)
    (A B : Symbol → Prop) (h : ∀ k a, Item.literal a ∈ Φ' k → ¬ B a.symbol) :
    Readings.SameClauses
      (ProgrammeExecution.resolvent ((embed Φ').union ((embed Φ).hide B)) fun s => A s ∨ B s)
      (Execution.resolvent (Sum.elim Φ' Φ) (fun s => A s ∨ B s) .maximal) :=
  (hiding_sameClauses (X := embed Φ) (W := embed Φ') (A := B) (B := fun s => A s ∨ B s)
    (fun _ hs => Or.inr hs) (avoids_embed h)).trans (embed_union_sameCounts Φ' Φ _).sameClauses

/-- **Proposition `prop:H`, counts, from the injectivity of `q`.** When no literal of `Φ'` has a
symbol in `B` and the map `q` of hiding adequacy for `X = ι(Φ)`, `W = ι(Φ')`, `B` hidden and
`A ∪ B` executed is injective, `Ex_{A∪B}(ι(Φ') ⊎ Hide_B(ι(Φ))) ≃_# Ex_{A∪B}(Φ' ⊎ Φ)`: the classes
are matched with variant resolvents, so each resolvent has as many classes on both sides. -/
theorem hide_embed_sameCounts_of_injective (Φ' : κ → Clause Symbol) (Φ : ι → Clause Symbol)
    (A B : Symbol → Prop) (h : ∀ k a, Item.literal a ∈ Φ' k → ¬ B a.symbol)
    (hinj : Function.Injective
      (expansionClass (embed Φ) B (embed Φ') (fun s => A s ∨ B s) fun _ hs => Or.inr hs)) :
    Readings.SameCounts
      (ProgrammeExecution.resolvent ((embed Φ').union ((embed Φ).hide B)) fun s => A s ∨ B s)
      (Execution.resolvent (Sum.elim Φ' Φ) (fun s => A s ∨ B s) .maximal) :=
  (hiding_sameCounts_of_injective (fun _ hs => Or.inr hs) (avoids_embed h) hinj).trans
    (embed_union_sameCounts Φ' Φ _)

end Programme

end TranscendentalSyntax
