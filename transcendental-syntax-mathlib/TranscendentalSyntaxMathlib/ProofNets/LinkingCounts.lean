import TranscendentalSyntaxMathlib.ProofNets.MixCounts

/-!
# Counting the pairs of a linking

Paper III (Logic) at main 53df42cb, the proof of Theorem 8.29 (LOG-468), item (3) at `=λ[ ]`,
`app-proofs-configurations.tex`: "For a sequent `c = 1 - χ`, by counting leaves, tensors and
pars", where `χ` is the number of axiom links of a mix net minus the number of tensors of the
sequent; and the preamble of that proof: "a proof of a mix net uses `χ - 1` binary mixes".

* **One pair per positive leaf** (`IsLinking.card_filter_pos`): a linking of a set of leaves has
  as many pairs as the set has positive leaves, as each pair has one positive end and each
  positive leaf is the end of one pair.
* **`χ ≥ 1`** (`IsMixNet.tensors_lt_card`): a mix net of a formula has more pairs than the formula
  has tensors, as a proof of it with `m` binary mix rules has `t + m + 1` axioms
  (`CountedProofLinking.card_eq`), and such a proof exists by Fleury and Retoré's theorem
  (`IsMixNet.exists_countedProofLinking`).
* **`χ = 1` gives a proof net** (`IsMixNet.isProofNet_of_card_eq`; Paper III at main 53df42cb,
  the proof of Theorem 8.29 (LOG-468), item (2): "In all cases `χ = 1` and `π` is a proof net"): a
  mix net of a formula with one more pair than the formula has tensors is a proof net, as a proof
  of it has no mix rule by the same count, and a mix net with a proof without mix is a proof net
  (`IsMixNet.isProofNet_of_proofLinking`).

The exponent of the rescaling, which these counts compute, is in
`UniformPoints/SlackRescaling.lean`.

Core declarations used: `Sign`, `Sign.pos`. Package declarations used: `Formula`,
`Formula.tensors` (from `Switchings.lean` and `FormulaSteps.lean`); `IsLinking`,
`IsLinking.fst_mem`, `IsLinking.sign_fst`, `IsLinking.sign_snd`, `IsLinking.existsUnique`,
`IsMixNet`, `IsProofNet`, `Sequent.DistinctLeaves`, `Sequent.distinctLeaves_cons` (from
`Linkings.lean`); `Sequent.tensors`, `CountedProofLinking.card_eq`,
`CountedProofLinking.proofLinking_false`, `IsMixNet.exists_countedProofLinking`,
`IsMixNet.isProofNet_of_proofLinking` (from `MixCounts.lean`).
-/

namespace TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u} {Atom : Type v} {atom : Sym → Atom} {s : Sym → Sign}

/-- **A linking has one pair per positive leaf** (Paper III at main 53df42cb, the proof of
Theorem 8.29 (LOG-468), item (3) at `=λ[ ]`, "by counting leaves"): the first ends of the pairs
are exactly the positive leaves, and no two pairs share one. -/
theorem IsLinking.card_filter_pos {X : Finset Sym} {L : Finset (Sym × Sym)}
    (h : IsLinking atom s X L) : (X.filter fun a => s a = .pos).card = L.card := by
  classical
  have himage : L.image Prod.fst = X.filter fun a => s a = .pos := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨h.fst_mem p hp, h.sign_fst p hp⟩
    · rintro ⟨ha, hs⟩
      obtain ⟨p, ⟨hp, hpa⟩, -⟩ := h.existsUnique a ha
      rcases hpa with hpa | hpa
      · exact ⟨p, hp, hpa⟩
      · have hneg := h.sign_snd p hp
        rw [hpa, hs] at hneg
        cases hneg
  rw [← himage, Finset.card_image_of_injOn]
  intro p hp p' hp' hpp'
  obtain ⟨_, -, hq⟩ := h.existsUnique p.1 (h.fst_mem p hp)
  exact (hq p ⟨hp, Or.inl rfl⟩).trans (hq p' ⟨hp', Or.inl hpp'.symm⟩).symm

/-- **`χ ≥ 1` for a mix net** (Paper III at main 53df42cb, the proof of Theorem 8.29 (LOG-468):
"a proof of a mix net uses `χ - 1` binary mixes"): a mix net of `F` has more pairs than `F` has
tensors, by the count of the binary mix rules of a proof of it, which exists by the theorem of
Fleury and Retoré. -/
theorem IsMixNet.tensors_lt_card [DecidableEq Sym] {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsMixNet atom s F L) : F.tensors < L.card := by
  obtain ⟨m, hm⟩ := h.exists_countedProofLinking
  have hcard := hm.card_eq
    (Sequent.distinctLeaves_cons.2 ⟨h.1, by simp, by simp [Sequent.DistinctLeaves]⟩)
  simp only [Sequent.tensors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hcard
  omega

/-- **A mix net with `χ = 1` is a proof net** (Paper III at main 53df42cb, the proof of Theorem
8.29 (LOG-468), item (2): "In all cases `χ = 1` and `π` is a proof net"): a mix net of `F` with
one more pair than `F` has tensors has a proof with no mix rule, by the count of mix rules, and
so is a proof net. -/
theorem IsMixNet.isProofNet_of_card_eq [DecidableEq Sym] {F : Formula Sym}
    {L : Finset (Sym × Sym)} (h : IsMixNet atom s F L) (hc : L.card = F.tensors + 1) :
    IsProofNet atom s F L := by
  obtain ⟨m, hm⟩ := h.exists_countedProofLinking
  have hcard := hm.card_eq
    (Sequent.distinctLeaves_cons.2 ⟨h.1, by simp, by simp [Sequent.DistinctLeaves]⟩)
  simp only [Sequent.tensors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hcard
  obtain rfl : m = 0 := by omega
  exact h.isProofNet_of_proofLinking hm.proofLinking_false

end TranscendentalSyntax.ProofNets
