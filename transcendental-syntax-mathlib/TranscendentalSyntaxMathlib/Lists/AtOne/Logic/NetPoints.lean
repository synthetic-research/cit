import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.Foci
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.UniformProofs
import TranscendentalSyntaxMathlib.ProofNets.MixNets
import TranscendentalSyntaxMathlib.ProofNets.Sequentialization

/-!
# Proof nets and mix nets are uniform

Paper III (Logic) at main ade8d9eb: Lemma 5.3 (LOG-048, Section 5, the paragraph "Uniform
points", before Section 5.1), "Proof nets are uniform", for proof nets and for mix nets, for
tight types, on the series at 1 in one set of symbols. `UniformProofs` proves the lemma for the
linkings of proofs (`linkingSeries_mem_uniformPoints`), with the mix rule when the focus accepts
sums; this module applies it to nets, each the linking of a proof. It needs neither the record
focus nor the proof of Theorem 5.112, "Tight types at F_rec" (LOG-154), whose direction from
proof nets to uniform points uses this lemma (`uniformPoints_tight_eq` in `UniformProofNets`).

* **Proof nets and mix nets are uniform** (`IsProofNet.linkingSeries_mem_uniformPoints`,
  `IsMixNet.linkingSeries_mem_uniformPoints`): Lemma 5.3 for proof nets, at every focus and for
  every class of interpretations by tight types, with the proof without mix that sequentialization
  gives (`IsProofNet.proofLinking` in `Sequentialization`); and the lemma's clause for mix nets,
  at every focus that accepts sums, with the proof with mix that Fleury and Retoré's theorem gives
  (`IsMixNet.proofLinking` in `MixNets`). The paper states the lemma for interval types, hence for
  tight types.
* **Mix nets at `F_fin`, `F_GoI` and `F_set`**
  (`IsMixNet.linkingSeries_mem_uniformPoints_finAccepts`,
  `IsMixNet.linkingSeries_mem_uniformPoints_goiAccepts`,
  `IsMixNet.linkingSeries_mem_uniformPoints_setAccepts`): the clause for mix nets at the three
  foci of Definition 3.2 (LOG-015) that `Foci` reads on the series at 1 and proves to accept sums
  (`finAccepts_acceptsSums`, `goiAccepts_acceptsSums`, `setAccepts_acceptsSums`), as the second
  sentence of Lemma 5.3 notes.

Core declarations used: `Sign` (from `Interactions.Sign`). Package declarations used: `Formula`
(from `Switchings`); `IsProofNet`, `IsMixNet` (from `Linkings`); `linkingSeries` (from
`OneSetModel`); `linkingSeries_mem_uniformPoints` (from `UniformProofs`);
`UniformPoints.AcceptsSums` (from `UniformPoints/Soundness.lean`); `IsProofNet.proofLinking` (from
`Sequentialization`); `IsMixNet.proofLinking` (from `MixNets`); `Interpretation`,
`tightInterpretations`, `uniformPoints` (from `Interpretations`); `FinAccepts`, `GoIAccepts`,
`SetAccepts`, `finAccepts_acceptsSums`, `goiAccepts_acceptsSums`, `setAccepts_acceptsSums` (from
`Foci`); `Series` (from `AtOne.Series`).
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets

universe u v

/-! ## Proof nets and mix nets are uniform points -/

section Uniform

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type v}

/-- **Proof nets are uniform** (Paper III (Logic) at main 5b57eef5, Lemma 5.3 (LOG-048)), for
proof nets, tight types and every focus: the series of a proof net of `F` is a uniform point of
`F` for every class of interpretations by tight types. `linkingSeries_mem_uniformPoints` proves
it for the linking of a proof; sequentialization gives the proof. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsProofNet.linkingSeries_mem_uniformPoints
    {q : Series Sym → Prop} {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {C : Set (Interpretation Atom Sym)} (hC : C ⊆ tightInterpretations o) {F : Formula Sym}
    {L : Finset (Sym × Sym)} (h : IsProofNet atom s F L) :
    linkingSeries L ∈ uniformPoints q o atom s C F :=
  Contraction.AtOne.linkingSeries_mem_uniformPoints (mix := false) (fun h => nomatch h) hC h.1
    h.proofLinking

/-- **Mix nets are uniform** (Paper III (Logic) at main 1bc4e5e9, Lemma 5.3 (LOG-048), its second
sentence: Section 5, the paragraph "Uniform points", before Section 5.1), for tight types and every
focus that accepts sums: the series of a mix net of `F` is a uniform point of `F` for every class
of interpretations by tight types. Fleury and Retoré's theorem (`IsMixNet.proofLinking`) gives a
proof with mix, to which `linkingSeries_mem_uniformPoints` applies. As for proof nets, the lemma
is stated here for tight types, where the paper states it for interval types, hence for tight
types. That `F_fin`, `F_GoI` and `F_set` accept sums, as the paper notes, is proved in `Foci`
(`finAccepts_acceptsSums`, `goiAccepts_acceptsSums`, `setAccepts_acceptsSums`), and this lemma
at each of them below. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsMixNet.linkingSeries_mem_uniformPoints
    {q : Series Sym → Prop} {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {C : Set (Interpretation Atom Sym)} (hq : UniformPoints.AcceptsSums q)
    (hC : C ⊆ tightInterpretations o) {F : Formula Sym} {L : Finset (Sym × Sym)}
    (h : IsMixNet atom s F L) :
    linkingSeries L ∈ uniformPoints q o atom s C F :=
  Contraction.AtOne.linkingSeries_mem_uniformPoints (mix := true) (fun _ => hq) hC h.1
    h.proofLinking

end Uniform

/-! ## Mix nets at the three foci -/

section MixNets

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type v} {o : Sym} {atom : Sym → Atom}
  {s : Sym → Sign} {C : Set (Interpretation Atom Sym)} {F : Formula Sym} {L : Finset (Sym × Sym)}

/-- **Mix nets are uniform at `F_fin`** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048,
its second sentence, at the focus `F_fin` of Definition 3.2, LOG-015), for tight types: the series
of a mix net of `F` is a uniform point of `F` at `F_fin` for every class of interpretations by
tight types. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsMixNet.linkingSeries_mem_uniformPoints_finAccepts
    (hC : C ⊆ tightInterpretations o) (h : IsMixNet atom s F L) :
    linkingSeries L ∈ uniformPoints FinAccepts o atom s C F :=
  h.linkingSeries_mem_uniformPoints finAccepts_acceptsSums hC

/-- **Mix nets are uniform at `F_GoI`** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048,
its second sentence, at the focus `F_GoI` of Definition 3.2, LOG-015), for tight types: the series
of a mix net of `F` is a uniform point of `F` at `F_GoI` for every class of interpretations by
tight types. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsMixNet.linkingSeries_mem_uniformPoints_goiAccepts
    (hC : C ⊆ tightInterpretations o) (h : IsMixNet atom s F L) :
    linkingSeries L ∈ uniformPoints GoIAccepts o atom s C F :=
  h.linkingSeries_mem_uniformPoints goiAccepts_acceptsSums hC

/-- **Mix nets are uniform at `F_set`** (Paper III (Logic) at main f3ba9872, Lemma 5.3, LOG-048,
its second sentence, at the focus `F_set` of Definition 3.2, LOG-015), for tight types: the series
of a mix net of `F` is a uniform point of `F` at `F_set` for every class of interpretations by
tight types. -/
theorem _root_.TranscendentalSyntax.ProofNets.IsMixNet.linkingSeries_mem_uniformPoints_setAccepts
    (hC : C ⊆ tightInterpretations o) (h : IsMixNet atom s F L) :
    linkingSeries L ∈ uniformPoints SetAccepts o atom s C F :=
  h.linkingSeries_mem_uniformPoints setAccepts_acceptsSums hC

end MixNets

end Contraction.AtOne
