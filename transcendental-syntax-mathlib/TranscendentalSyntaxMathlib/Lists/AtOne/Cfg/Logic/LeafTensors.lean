import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.LiteralFree
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.LeafTensorProbes

/-!
# The uniform points of leaves beside a tensor of leaves over `Kar(Cfg)`

Paper III (Logic) at main 67ceca11, Theorem 8.29 (LOG-468), item (1): "let `Γ = ⊢ ℓ_1, …, ℓ_n,
G`, where the `ℓ_i` are literals, `G` is a tensor of literals `m_1, …, m_n`, and the occurrences
of each atom among the `ℓ_i` have one sign and those among the `m_j` the other. The uniform points
of `Γ` are exactly the series of its proof nets. In particular `e^w` is the only uniform point of
`⊢ α*, α`." Here for the interpretations of Definition 8.17 over `Kar(Cfg)` read in one set of
symbols (`CfgSeries.slackInterpretations`), at every focus, the empty one included. The sequent
is `G :: inputs.map Formula.leaf`, `⊢ G, ℓ_1, …, ℓ_n`, with `G` first: `G` is a formula without
pars, a tensor of its leaves `m_1, …, m_n`; the `ℓ_i` are the leaves of the list `inputs`; all
leaves are distinct; and the inputs on each atom `α` have the sign `ε α`, the leaves of `G` on
`α` the other. The points of a sequent do not depend on its order
(`UniformPoints.SlackInterpretation.seqPoints_perm`); its proof nets are those of the par of the
sequent in this order, by Danos and Regnier's theorem, and the linkings of proofs do not depend
on the order (exchange). The inclusion from proofs, at each interpretation, is
`CfgSeries.prod_wire_mem_seqPoints`; from proof nets it is
`CfgSeries.prod_wire_mem_slackUniformPoints`. The converse is new here, with the types of atoms
of `LeafTensorProbes.lean`.

* **Executing beside the probes** (`exists_pushforward_recordOn_eq_prod_probe`): in the
  interpretation of the probes with the codes `code` (`probeType`), each input meets only its
  probe, and the leaves of `G` on `α` meet the probes of the inputs on `α`. Executing the inputs
  beside their probes records the literals of a uniform point `z` on the inputs
  (`CfgSeries.expect_mul_prod_exp_recorder`); the composite is a point of `G`, a product of the
  probes of the inputs `τ b` read at the leaves `b` of `G`, for a map `τ` that keeps atoms.
* **No recorders in `z`** (`not_mem_of_term_mem`): with the code of a leaf `b₀` of `G`, which is
  no input, the composite has no recorder of an input, so `z` has no term `(a, u)` with `a` an
  input, which recording keeps and turning back would make a literal.
* **The wires** (`exists_toMul_eq_prod_wire`): with the codes `id`, turning back the recorders
  undoes recording on `z`, so `z` is the image of the product of the probes, the product of the
  wires `e^{[i⁺(y), j⁻(y)]}` of the pairs `{b, τ b}`.
* **A bijection** (`surjOn_of_toMul_eq_prod_wire`, `exists_bijOn_toMul_eq_prod_wire`): in the
  interpretation by the lone literals `[o^{-ε α}(y)]` (`zeroType`), an input that no `τ b` is
  keeps its literal, the composite is `0`, and `0` is no point of `G`; so `τ` is onto the
  inputs, and one-to-one as there are as many inputs as leaves of `G`.
* **The theorem** (`mem_slackUniformPoints_iff`, `mem_slackUniformPoints_iff_isProofNet`,
  `slackUniformPoints_axiom`): the uniform points are the series `e^π` of the linkings `π` of
  the proofs without mix of the sequent (`ProofLinking.of_leafTensor`), which are the proof nets
  of the par of the sequent by Danos and Regnier's theorem (`isProofNet_sequentPar_iff`); and
  `e^{[i⁺(y), j⁻(y)]}` is the only uniform point of `⊢ j, i` for leaves `i ≠ j` of one atom, `i`
  positive and `j` negative.

The proof departs from the paper's in four places. The paper's probes are the sums
`u^{(i)} = ∑_m [a^+(y_1), D_{i,1}(y_1), …, a^+(y_m), D_{i,m}(y_m)]` with distinct recorder symbols
outside a finite set `Q`; here they are exponentials with one code per input, and the recorders
are terms in the sequent's own symbols. The paper reads `τ` off the weights at `[ ]`; here it is
read off the membership of the composite in the type of `G`. The paper excludes plain terms by
choosing `Q` and proves `τ` one-to-one by the recorder `D_{i,1}` occurring twice; here a second
code excludes only the terms `(a, u)` with `a` an input, and the interpretation by lone literals
with the count of the leaves gives the bijection. The paper
counts `m! · f(W^m_σ) = 1`; here `z` is rebuilt as the image of its recording, with no count of
weights.

Package declarations used: `probe`, `literalSeries`, `probeType`, `side_probeType`, `zeroType`,
`side_zeroType`, `relabel_swap_probe`, `relabel_swap_literalSeries`,
`pushforward_unrecordOn_probe` (from `LeafTensorProbes.lean`); `CfgSeries.slackInterpretation`,
`CfgSeries.slackInterpretations`, `CfgSeries.prod_wire_mem_seqPoints`,
`CfgSeries.wire_eq_exp_neg` (from `SlackInterpretations.lean`); `CfgSeries.HasLiteral`,
`CfgSeries.wire`, `CfgSeries.execute_eq` (from `ProductModel.lean`); `CfgSeries.relabel` (from
`Lists/AtOne/Cfg/Relabelling.lean`); `Configuration.free_iff_heads` (from
`Lists/AtOne/Series.lean`); `Configuration.Free`, `Configuration.free_mul`,
`Configuration.free_one`, `Configuration.mk_surjective`, `Item.head` (from
`Lists/ConfigurationAlgebra/`); `mem_heads_mk_literal` (from `Lists/AtOne/Identity.lean`);
`expectCount_of_oneSign` (from `Lists/AtOne/Cfg/LiteralFree.lean`); `CfgSeries.single`,
`CfgSeries.single_apply_self`, `CfgSeries.zero_apply`, `CfgSeries.SupportedOn`,
`CfgSeries.SupportedOn.mul`, `CfgSeries.SupportedOn.prod`, `CfgSeries.SupportedOn.exp`,
`CfgSeries.supportedOn_single`, `CfgSeries.pushforward`, `CfgSeries.toSeries`,
`CfgSeries.ofSeries` (from `Lists/AtOne/Cfg/Product.lean`);
`CfgSeries.expect`, `CfgSeries.expect_single`, `CfgSeries.expect_zero`, `CfgSeries.expect_expect`,
`CfgSeries.expect_mul_of_supportedOn` (from `Lists/AtOne/Cfg/Expectation.lean`);
`Series.pushforward_pushforward`, `Series.pushforward_congr`, `Series.pushforward_id` (from
`Lists/AtOne/Prog/Symbols.lean`); `CfgWires.heads_wireConfiguration` (from
`Lists/AtOne/Cfg/Wires.lean`); `CfgRecorders.recorder`, `CfgRecorders.recordOn`,
`CfgRecorders.unrecordOn`, `CfgRecorders.unrecordItem`, `CfgRecorders.unrecordItem_recordLiteral`,
`CfgRecorders.unrecordItem_recorder_of_mem`, `CfgRecorders.mapItems_unrecordOn_gadget`,
`CfgRecorders.heads_mapItems_recordOn`, `CfgSeries.expect_mul_prod_exp_recorder`,
`CfgSeries.pushforward_prod`, `CfgSeries.pushforward_apply_ne_zero`, `CfgSeries.prod_single_one`
(from `Lists/AtOne/Cfg/Recorders.lean`); `Configuration.mapItems`, `Configuration.mapItems_mk`,
`Configuration.mapItems_mul`, `Configuration.mapItems_one`, `Configuration.mapItems_mapItems_mk`
(from `Lists/ConfigurationAlgebra/ItemMaps.lean`); `UniformPoints.OneSetExecution.execute` (from
`UniformPoints/Execution.lean`); `UniformPoints.slackUniformPoints`,
`UniformPoints.SlackInterpretation.seqPoints_cons_cond`,
`UniformPoints.SlackInterpretation.exists_eq_sum_of_mem_points`,
`UniformPoints.SlackInterpretation.sum_mem_seqTests_map_leaf` (from `UniformPoints/Slack.lean`);
`Sequent.leaves_map_leaf`, `Sequent.distinctLeaves_map_leaf`, `Formula.leaves_nonempty`,
`orientedPair`, `injOn_orientedPair`, `ProofLinking.of_leafTensor`,
`isProofNet_sequentPar_iff` (from `ProofNets/LeafTensors.lean`); `ProofLinking`,
`ProofLinking.axiomRule`, `Sequent.distinctLeaves_cons`, `IsProofNet`, `Sequent.par`,
`Formula.leaf`, `Formula.leaves`, `Formula.pars`, `Sequent.leaves`, `Sequent.DistinctLeaves`
(from `ProofNets/`). Core declarations used: `Sign.flip`, `Sign.flip_flip`, `Item.term`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets
open UniformPoints (slackUniformPoints)

universe u w

namespace CfgLeafTensors

variable {Sym : Type u} {Atom : Type w} [DecidableEq Sym]
variable {q : CfgSeries Sym → Prop} {s : Sym → Sign} {o : Sym} {atom : Sym → Atom}
  {G : Formula Sym} {inputs : List Sym} {ε : Atom → Sign}

/-! ## The steps of the proof -/

/-- **Executing beside the probes** (Paper III at main 67ceca11, the proof of Theorem 8.29(1):
"`f ∘ (u^{(1)} ⋯ u^{(n)})` is a product with one factor at each output leaf"): for a point `z`
of the sequent in the interpretation of the probes with the codes `code`, executing the inputs
beside their probes records the literals of `z` on the inputs, and the composite is a point of
`G`, so a product of probes, the probe of an input `τ b` of the atom of `b` at each leaf `b` of
`G`. -/
theorem exists_pushforward_recordOn_eq_prod_probe (hG : G.pars = 0)
    (hd : Sequent.DistinctLeaves (G :: inputs.map Formula.leaf))
    (hin : ∀ a ∈ inputs, s a = ε (atom a)) (hout : ∀ b ∈ G.leaves, s b = (ε (atom b)).flip)
    (code : Sym → Sym) {z : Additive (CfgSeries Sym)}
    (hz : z ∈ (CfgSeries.slackInterpretation q s o atom
      (probeType q o atom ε inputs code)).seqPoints (G :: inputs.map Formula.leaf)) :
    ∃ τ : Sym → Sym, (∀ b ∈ G.leaves, τ b ∈ inputs ∧ atom (τ b) = atom b) ∧
      CfgSeries.pushforward (Configuration.mapItems (CfgRecorders.recordOn inputs.toFinset code))
          (Additive.toMul z) =
        ∏ b ∈ G.leaves, probe b (s b).flip (code (τ b)) := by
  have : Nonempty Sym := ⟨o⟩
  obtain ⟨hdG, -, hdl⟩ := Sequent.distinctLeaves_cons.1 hd
  have hnodup : inputs.Nodup := Sequent.distinctLeaves_map_leaf.1 hdl
  have hf : ∀ a ∈ inputs, Additive.ofMul (probe a (s a) (code a)) ∈
      (CfgSeries.slackInterpretation q s o atom
        (probeType q o atom ε inputs code)).leafTests a := by
    intro a ha
    refine ⟨probe o (ε (atom a)) (code a), ?_, ?_⟩
    · show _ ∈ (probeType q o atom ε inputs code (atom a)).side (s a).flip
      rw [hin a ha, side_probeType]
      exact ⟨a, ⟨ha, rfl⟩, rfl⟩
    · show Additive.ofMul (CfgSeries.relabel (Equiv.swap o a) _) = _
      rw [relabel_swap_probe, ← hin a ha]
  have h := UniformPoints.SlackInterpretation.seqPoints_cons_cond _ hz _
    (UniformPoints.SlackInterpretation.sum_mem_seqTests_map_leaf _ _ hf)
  have hexec : Additive.toMul (UniformPoints.OneSetExecution.execute
      ↑(Sequent.leaves (inputs.map Formula.leaf))
      ((inputs.map fun a => Additive.ofMul (probe a (s a) (code a))).sum + z)) =
      CfgSeries.pushforward (Configuration.mapItems (CfgRecorders.recordOn inputs.toFinset code))
        (Additive.toMul z) := by
    rw [CfgSeries.execute_eq, toMul_ofMul, Sequent.leaves_map_leaf, toMul_add, toMul_list_sum,
      List.map_map, mul_comm,
      show inputs.map (Additive.toMul ∘ fun a => Additive.ofMul (probe a (s a) (code a))) =
        inputs.map fun a => probe a (s a) (code a) from rfl,
      ← List.prod_toFinset _ hnodup]
    exact CfgSeries.expect_mul_prod_exp_recorder s code inputs.toFinset _
      fun K hK a _ s' hs' =>
        (hz.1 a s' (⟨K, hK, hs'⟩ : CfgSeries.HasLiteral (Additive.toMul z) a s')).2
  obtain ⟨f', hf', hsum⟩ :=
    UniformPoints.SlackInterpretation.exists_eq_sum_of_mem_points _ hG hdG h
  have hprod := congrArg Additive.toMul hsum
  rw [hexec, toMul_sum] at hprod
  have hex : ∀ b ∈ G.leaves, ∃ a, (a ∈ inputs ∧ atom a = atom b) ∧
      Additive.toMul (f' b) = probe b (s b).flip (code a) := by
    intro b hb
    obtain ⟨σ, hσ, hσb⟩ := hf' b hb
    have hσ' : σ ∈ (probeType q o atom ε inputs code (atom b)).side (ε (atom b)).flip := by
      rw [← hout b hb]
      exact hσ
    rw [side_probeType] at hσ'
    obtain ⟨a, ha, rfl⟩ := hσ'
    refine ⟨a, ha, ?_⟩
    have hb' : Additive.toMul (f' b) =
        CfgSeries.relabel (Equiv.swap o b) (probe o (ε (atom b)) (code a)) := by
      rw [← hσb]
      rfl
    rw [hb', relabel_swap_probe, hout b hb, Sign.flip_flip]
  choose! τ hτ hτeq using hex
  exact ⟨τ, hτ, hprod.trans (Finset.prod_congr rfl hτeq)⟩

/-- **A uniform point has no recorder of an input** (Paper III at main 67ceca11, the proof of
Theorem 8.29(1): "so `f` has no plain term"): no configuration of a uniform point has a term
`(a, u)` with `a` an input. With the code of a leaf `b₀` of `G` for every input, the composite has
no recorder `(a, u)` of an input, but recording would keep such a term of `z`, and turning back
would make it a literal of `a`. -/
theorem not_mem_of_term_mem (hG : G.pars = 0)
    (hd : Sequent.DistinctLeaves (G :: inputs.map Formula.leaf))
    (hin : ∀ a ∈ inputs, s a = ε (atom a)) (hout : ∀ b ∈ G.leaves, s b = (ε (atom b)).flip)
    {z : Additive (CfgSeries Sym)}
    (hz : z ∈ slackUniformPoints (CfgSeries.slackInterpretations q s o atom)
      (G :: inputs.map Formula.leaf))
    {L : List (Item Sym)} (hL : Additive.toMul z (Configuration.mk L) ≠ 0) {a : Sym}
    {u : Term Sym} (hx : Item.term (.pair (.symbol a) u) ∈ L) : a ∉ inputs := by
  intro ha
  obtain ⟨-, hdisj, -⟩ := Sequent.distinctLeaves_cons.1 hd
  rw [Sequent.leaves_map_leaf] at hdisj
  obtain ⟨b₀, hb₀⟩ := G.leaves_nonempty
  have hb₀I : b₀ ∉ inputs.toFinset := Finset.disjoint_left.1 hdisj hb₀
  obtain ⟨_, -, hrec⟩ := exists_pushforward_recordOn_eq_prod_probe hG hd hin hout (fun _ => b₀)
    (hz _ ⟨_, rfl⟩)
  have hP : ∀ K K' : Configuration Sym,
      K.mapItems (CfgRecorders.unrecordOn inputs.toFinset s) = K →
      K'.mapItems (CfgRecorders.unrecordOn inputs.toFinset s) = K' →
      (K * K').mapItems (CfgRecorders.unrecordOn inputs.toFinset s) = K * K' :=
    fun K K' hK hK' => by rw [Configuration.mapItems_mul, hK, hK']
  have hfix : (∏ b ∈ G.leaves, probe b (s b).flip b₀).SupportedOn
      fun E => E.mapItems (CfgRecorders.unrecordOn inputs.toFinset s) = E := by
    refine CfgSeries.SupportedOn.prod hP (Configuration.mapItems_one _) _ fun b _ => ?_
    exact CfgSeries.SupportedOn.exp hP (Configuration.mapItems_one _)
      (CfgSeries.supportedOn_single
        (P := fun E => E.mapItems (CfgRecorders.unrecordOn inputs.toFinset s) = E)
        (CfgRecorders.mapItems_unrecordOn_gadget hb₀I _ _) 1)
  have hK := CfgSeries.pushforward_apply_ne_zero
    (Configuration.mapItems (CfgRecorders.recordOn inputs.toFinset fun _ => b₀)) hL
  rw [hrec] at hK
  have hhead : (s a, a) ∈ (((Configuration.mk L).mapItems
      (CfgRecorders.recordOn inputs.toFinset fun _ => b₀)).mapItems
        (CfgRecorders.unrecordOn inputs.toFinset s)).heads := by
    rw [Configuration.mapItems_mk, Configuration.mapItems_mk, List.map_map]
    refine ⟨_, List.mem_map_of_mem hx, ?_⟩
    show Item.head (CfgRecorders.unrecordItem inputs.toFinset s (CfgRecorders.recorder a u)) = _
    rw [CfgRecorders.unrecordItem_recorder_of_mem (List.mem_toFinset.2 ha)]
    rfl
  have hE : ((Configuration.mk L).mapItems
      (CfgRecorders.recordOn inputs.toFinset fun _ => b₀)).mapItems
        (CfgRecorders.unrecordOn inputs.toFinset s) =
      (Configuration.mk L).mapItems (CfgRecorders.recordOn inputs.toFinset fun _ => b₀) :=
    hfix _ hK
  rw [hE, CfgRecorders.heads_mapItems_recordOn] at hhead
  exact hhead.2 (List.mem_toFinset.2 ha)

/-- **A uniform point is a product of wires** (Paper III at main 67ceca11, the proof of Theorem
8.29(1): "`f = e^{π_σ}`"): a uniform point is `e^π` for the pairs `π` of the leaves `b` of `G`
with inputs `τ b` of their atoms. With the codes `id`, turning back the recorders undoes
recording on the configurations of `z`, as they have no recorder of an input
(`not_mem_of_term_mem`) and their literals on the inputs have the signs of the inputs; so `z` is
the image of the product of the probes, the product of the wires. -/
theorem exists_toMul_eq_prod_wire (hG : G.pars = 0)
    (hd : Sequent.DistinctLeaves (G :: inputs.map Formula.leaf))
    (hin : ∀ a ∈ inputs, s a = ε (atom a)) (hout : ∀ b ∈ G.leaves, s b = (ε (atom b)).flip)
    {z : Additive (CfgSeries Sym)}
    (hz : z ∈ slackUniformPoints (CfgSeries.slackInterpretations q s o atom)
      (G :: inputs.map Formula.leaf)) :
    ∃ τ : Sym → Sym, (∀ b ∈ G.leaves, τ b ∈ inputs ∧ atom (τ b) = atom b) ∧
      Additive.toMul z = ∏ b ∈ G.leaves,
        CfgSeries.wire (orientedPair s b (τ b)).1 (orientedPair s b (τ b)).2 := by
  have hzT := hz _ ⟨probeType q o atom ε inputs id, rfl⟩
  obtain ⟨τ, hτ, hrec⟩ := exists_pushforward_recordOn_eq_prod_probe hG hd hin hout id hzT
  refine ⟨τ, hτ, ?_⟩
  have hcongr : ∀ K, CfgSeries.toSeries (Additive.toMul z) K ≠ 0 →
      (Configuration.mapItems (CfgRecorders.unrecordOn inputs.toFinset s) ∘
        Configuration.mapItems (CfgRecorders.recordOn inputs.toFinset id)) K = id K := by
    intro K hK
    obtain ⟨L, rfl⟩ := Configuration.mk_surjective K
    refine Configuration.mapItems_mapItems_mk fun x hx => ?_
    refine CfgRecorders.unrecordItem_recordLiteral (fun a u hxa haI => ?_) (fun l hxl _ => ?_)
    · subst hxa
      exact not_mem_of_term_mem hG hd hin hout hz hK hx (List.mem_toFinset.1 haI)
    · subst hxl
      have hl : CfgSeries.HasLiteral (Additive.toMul z) l.symbol l.sign :=
        ⟨Configuration.mk L, hK, _, hx, rfl⟩
      exact (hzT.1 _ _ hl).2
  have hback : CfgSeries.pushforward
      (Configuration.mapItems (CfgRecorders.unrecordOn inputs.toFinset s))
      (CfgSeries.pushforward (Configuration.mapItems (CfgRecorders.recordOn inputs.toFinset id))
        (Additive.toMul z)) = Additive.toMul z := by
    show CfgSeries.ofSeries (Series.pushforward _ (Series.pushforward _
      (CfgSeries.toSeries (Additive.toMul z)))) = _
    rw [Series.pushforward_pushforward, Series.pushforward_congr hcongr, Series.pushforward_id]
    rfl
  rw [← hback, hrec, CfgSeries.pushforward_prod (Configuration.mapItems_mul _)
    (Configuration.mapItems_one _)]
  refine Finset.prod_congr rfl fun b hb => ?_
  obtain ⟨hτI, hτa⟩ := hτ b hb
  have hsτ : s (τ b) = (s b).flip := by rw [hin _ hτI, hτa, hout b hb, Sign.flip_flip]
  exact pushforward_unrecordOn_probe (a := τ b) (List.mem_toFinset.2 hτI) hsτ

/-- **Every input meets a leaf of `G`** (Paper III at main 67ceca11, the proof of Theorem
8.29(1): "so `τ` is a bijection"): for a uniform point `e^π`, `π` the pairs `{b, τ b}`, every
input is some `τ b`. In the interpretation by the lone literals `[o^{-ε α}(y)]`, executing the
inputs beside `[a^{-s a}(y)]` at each input `a` gives `0` when some input is no `τ b`: no wire
meets its literal. But `0` is no point of `G`, whose points are products of configurations of
the weight `1`. -/
theorem surjOn_of_toMul_eq_prod_wire (hG : G.pars = 0)
    (hd : Sequent.DistinctLeaves (G :: inputs.map Formula.leaf))
    (hin : ∀ a ∈ inputs, s a = ε (atom a)) (hout : ∀ b ∈ G.leaves, s b = (ε (atom b)).flip)
    {z : Additive (CfgSeries Sym)}
    (hz : z ∈ slackUniformPoints (CfgSeries.slackInterpretations q s o atom)
      (G :: inputs.map Formula.leaf))
    {τ : Sym → Sym} (hzτ : Additive.toMul z = ∏ b ∈ G.leaves,
      CfgSeries.wire (orientedPair s b (τ b)).1 (orientedPair s b (τ b)).2) :
    ∀ a ∈ inputs, ∃ b ∈ G.leaves, τ b = a := by
  intro i₀ hi₀
  by_contra hne'
  have hne : ∀ b ∈ G.leaves, τ b ≠ i₀ := fun b hb h => hne' ⟨b, hb, h⟩
  obtain ⟨hdG, hdisj, hdl⟩ := Sequent.distinctLeaves_cons.1 hd
  rw [Sequent.leaves_map_leaf] at hdisj
  have hnodup : inputs.Nodup := Sequent.distinctLeaves_map_leaf.1 hdl
  have hI : i₀ ∈ inputs.toFinset := List.mem_toFinset.2 hi₀
  have hzT := hz _ ⟨zeroType q o ε, rfl⟩
  have hf : ∀ a ∈ inputs, Additive.ofMul (literalSeries a (s a).flip) ∈
      (CfgSeries.slackInterpretation q s o atom (zeroType q o ε)).leafTests a := by
    intro a ha
    refine ⟨literalSeries o (ε (atom a)).flip, ?_, ?_⟩
    · show _ ∈ (zeroType q o ε (atom a)).side (s a).flip
      rw [hin a ha, side_zeroType]
      exact Set.mem_singleton _
    · show Additive.ofMul (CfgSeries.relabel (Equiv.swap o a) _) = _
      rw [relabel_swap_literalSeries, ← hin a ha]
  have h := UniformPoints.SlackInterpretation.seqPoints_cons_cond _ hzT _
    (UniformPoints.SlackInterpretation.sum_mem_seqTests_map_leaf _ _ hf)
  have hfree : ∀ K K' : Configuration Sym, K.Free {i₀} → K'.Free {i₀} → (K * K').Free {i₀} :=
    fun K K' hK hK' => Configuration.free_mul.2 ⟨hK, hK'⟩
  have hY : (Additive.toMul z *
      ∏ a ∈ inputs.toFinset.erase i₀, literalSeries a (s a).flip).SupportedOn
        (Configuration.Free {i₀}) := by
    refine CfgSeries.SupportedOn.mul hfree ?_ ?_
    · rw [hzτ]
      refine CfgSeries.SupportedOn.prod hfree (Configuration.free_one _) _ fun b hb => ?_
      have hb₀ : b ≠ i₀ := fun h => Finset.disjoint_left.1 hdisj hb (h ▸ hI)
      have hop : (orientedPair s b (τ b)).1 ≠ i₀ ∧ (orientedPair s b (τ b)).2 ≠ i₀ := by
        unfold orientedPair
        split_ifs
        · exact ⟨hb₀, hne b hb⟩
        · exact ⟨hne b hb, hb₀⟩
      rw [CfgSeries.wire_eq_exp_neg]
      refine CfgSeries.SupportedOn.exp hfree (Configuration.free_one _)
        (CfgSeries.supportedOn_single (Configuration.free_iff_heads.2 fun p hp hpi => ?_) 1)
      rw [Set.mem_singleton_iff] at hpi
      rcases CfgWires.heads_wireConfiguration.1 hp with rfl | rfl
      · exact hop.1 hpi
      · exact hop.2 hpi
    · refine CfgSeries.SupportedOn.prod hfree (Configuration.free_one _) _ fun a ha => ?_
      refine CfgSeries.supportedOn_single (Configuration.free_iff_heads.2 fun p hp hpi => ?_) 1
      rw [mem_heads_mk_literal] at hp
      subst hp
      exact Finset.ne_of_mem_erase ha (Set.mem_singleton_iff.1 hpi)
  have hC : CfgSeries.expect {i₀} (literalSeries i₀ (s i₀).flip) = 0 := by
    have hone : ∀ p ∈ (Configuration.mk [Item.literal ⟨(s i₀).flip, i₀, .var 0⟩]).heads,
        ∀ p' ∈ (Configuration.mk [Item.literal ⟨(s i₀).flip, i₀, .var 0⟩]).heads,
          p.2 = p'.2 → p.1 = p'.1 := by
      intro p hp p' hp' _
      rw [mem_heads_mk_literal.1 hp, mem_heads_mk_literal.1 hp']
    have hnf : ¬(Configuration.mk [Item.literal ⟨(s i₀).flip, i₀, .var 0⟩]).Free {i₀} :=
      fun hfr => Configuration.free_iff_heads.1 hfr _ (mem_heads_mk_literal.2 rfl)
        (Set.mem_singleton _)
    rw [literalSeries, CfgSeries.expect_single, expectCount_of_oneSign hone, ite_eq_right hnf,
      map_zero, smul_zero]
  have hIeq : (↑inputs.toFinset : Set Sym) = {i₀} ∪ ↑(inputs.toFinset.erase i₀) := by
    rw [← Set.insert_eq, ← Finset.coe_insert, Finset.insert_erase hI]
  have h0 : UniformPoints.OneSetExecution.execute ↑(Sequent.leaves (inputs.map Formula.leaf))
      ((inputs.map fun a => Additive.ofMul (literalSeries a (s a).flip)).sum + z) =
        Additive.ofMul 0 := by
    rw [CfgSeries.execute_eq, Sequent.leaves_map_leaf, toMul_add, toMul_list_sum, List.map_map,
      show inputs.map (Additive.toMul ∘ fun a => Additive.ofMul (literalSeries a (s a).flip)) =
        inputs.map fun a => literalSeries a (s a).flip from rfl,
      ← List.prod_toFinset _ hnodup, ← Finset.mul_prod_erase _ _ hI, hIeq,
      ← CfgSeries.expect_expect,
      show literalSeries i₀ (s i₀).flip *
          (∏ a ∈ inputs.toFinset.erase i₀, literalSeries a (s a).flip) * Additive.toMul z =
        (Additive.toMul z * ∏ a ∈ inputs.toFinset.erase i₀, literalSeries a (s a).flip) *
          literalSeries i₀ (s i₀).flip by ring,
      CfgSeries.expect_mul_of_supportedOn hY, hC, mul_zero, CfgSeries.expect_zero]
  rw [h0] at h
  obtain ⟨f', hf', hsum⟩ :=
    UniformPoints.SlackInterpretation.exists_eq_sum_of_mem_points _ hG hdG h
  have hex : ∀ b ∈ G.leaves, ∃ K, Additive.toMul (f' b) = CfgSeries.single K 1 := by
    intro b hb
    obtain ⟨σ, hσ, hσb⟩ := hf' b hb
    have hσ' : σ ∈ (zeroType q o ε (atom b)).side (ε (atom b)).flip := by
      rw [← hout b hb]
      exact hσ
    rw [side_zeroType, Set.mem_singleton_iff] at hσ'
    subst hσ'
    have hb' : Additive.toMul (f' b) =
        CfgSeries.relabel (Equiv.swap o b) (literalSeries o (ε (atom b)).flip) := by
      rw [← hσb]
      rfl
    exact ⟨_, hb'.trans (relabel_swap_literalSeries o b _)⟩
  have : Nonempty (Configuration Sym) := ⟨1⟩
  choose! K hK using hex
  have hprod := congrArg Additive.toMul hsum
  rw [toMul_ofMul, toMul_sum, Finset.prod_congr rfl hK, CfgSeries.prod_single_one] at hprod
  have h1 : (0 : CfgSeries Sym) (∏ b ∈ G.leaves, K b) =
      CfgSeries.single (∏ b ∈ G.leaves, K b) 1 (∏ b ∈ G.leaves, K b) := by
    rw [hprod]
  rw [CfgSeries.zero_apply, CfgSeries.single_apply_self] at h1
  exact zero_ne_one h1

/-! ## The theorem -/

/-- **A uniform point is the series of a bijection** (Paper III at main 67ceca11, Theorem
8.29(1) and its proof): for a formula `G` without pars beside as many leaves `inputs`, all
leaves distinct, the inputs on each atom `α` of the sign `ε α` and the leaves of `G` on `α` of
the other, a uniform point `z` of `⊢ G, inputs` for the interpretations of Definition 8.17, at
any focus, is `e^π` for the pairs `π` of the leaves `b` of `G` with the inputs `τ b`, `τ` a
bijection from the leaves of `G` onto the inputs that keeps atoms. -/
theorem exists_bijOn_toMul_eq_prod_wire (hG : G.pars = 0)
    (hd : Sequent.DistinctLeaves (G :: inputs.map Formula.leaf))
    (hcard : G.leaves.card = inputs.length)
    (hin : ∀ a ∈ inputs, s a = ε (atom a)) (hout : ∀ b ∈ G.leaves, s b = (ε (atom b)).flip)
    {z : Additive (CfgSeries Sym)}
    (hz : z ∈ slackUniformPoints (CfgSeries.slackInterpretations q s o atom)
      (G :: inputs.map Formula.leaf)) :
    ∃ τ : Sym → Sym, Set.BijOn τ ↑G.leaves {a | a ∈ inputs} ∧
      (∀ b ∈ G.leaves, atom (τ b) = atom b) ∧
      Additive.toMul z = ∏ b ∈ G.leaves,
        CfgSeries.wire (orientedPair s b (τ b)).1 (orientedPair s b (τ b)).2 := by
  obtain ⟨τ, hτ, hzτ⟩ := exists_toMul_eq_prod_wire hG hd hin hout hz
  have hsurj := surjOn_of_toMul_eq_prod_wire hG hd hin hout hz hzτ
  have hnodup : inputs.Nodup :=
    Sequent.distinctLeaves_map_leaf.1 (Sequent.distinctLeaves_cons.1 hd).2.2
  refine ⟨τ, ⟨fun b hb => (hτ b hb).1, Finset.injOn_of_surjOn_of_card_le τ
    (fun b hb => List.mem_toFinset.2 (hτ b hb).1) (fun a ha => ?_)
    (le_of_eq (by rw [List.toFinset_card_of_nodup hnodup, hcard])), fun a ha => ?_⟩,
    fun b hb => (hτ b hb).2, hzτ⟩
  · obtain ⟨b, hb, rfl⟩ := hsurj a (List.mem_toFinset.1 ha)
    exact ⟨b, hb, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := hsurj a ha
    exact ⟨b, hb, rfl⟩

/-- **The uniform points of leaves beside a tensor of leaves are the series of its proofs**
(Paper III at main 67ceca11, Theorem 8.29 (LOG-468), item (1), for the interpretations of
Definition 8.17 in one set of symbols, at every focus, the empty one included): for a formula `G`
without pars beside as many leaves `inputs`, all leaves distinct, the inputs on each atom `α` of
the sign `ε α` and the leaves of `G` on `α` of the other, the uniform points of `⊢ G, inputs` are
the series `e^π` of the linkings `π` of its proofs without mix. The inclusion of the series of
proofs is `CfgSeries.prod_wire_mem_seqPoints`; the converse is
`exists_bijOn_toMul_eq_prod_wire`, with the proof of the bijection
(`ProofLinking.of_leafTensor`). -/
theorem mem_slackUniformPoints_iff (hG : G.pars = 0)
    (hd : Sequent.DistinctLeaves (G :: inputs.map Formula.leaf))
    (hcard : G.leaves.card = inputs.length)
    (hin : ∀ a ∈ inputs, s a = ε (atom a)) (hout : ∀ b ∈ G.leaves, s b = (ε (atom b)).flip)
    {z : Additive (CfgSeries Sym)} :
    z ∈ slackUniformPoints (CfgSeries.slackInterpretations q s o atom)
        (G :: inputs.map Formula.leaf) ↔
      ∃ L, ProofLinking atom s false (G :: inputs.map Formula.leaf) L ∧
        z = Additive.ofMul (∏ p ∈ L, CfgSeries.wire p.1 p.2) := by
  constructor
  · intro hz
    obtain ⟨hdG, hdisj, hdl⟩ := Sequent.distinctLeaves_cons.1 hd
    rw [Sequent.leaves_map_leaf] at hdisj
    obtain ⟨τ, ⟨hmaps, hinj, hsurj⟩, hatom, hzτ⟩ :=
      exists_bijOn_toMul_eq_prod_wire hG hd hcard hin hout hz
    have hτ : ∀ b ∈ G.leaves, τ b ∈ inputs := fun b hb => hmaps hb
    refine ⟨G.leaves.image fun b => orientedPair s b (τ b),
      ProofLinking.of_leafTensor τ hG hdG (Sequent.distinctLeaves_map_leaf.1 hdl)
        (fun b hb => ⟨hτ b hb, hatom b hb, ?_⟩) hinj fun a ha => ?_, ?_⟩
    · rw [hin _ (hτ b hb), hatom b hb, hout b hb, Sign.flip_flip]
    · obtain ⟨b, hb, rfl⟩ := hsurj ha
      exact ⟨b, hb, rfl⟩
    · rw [Finset.prod_image (injOn_orientedPair (s := s) hdisj fun b hb =>
        List.mem_toFinset.2 (hτ b hb)), ← hzτ, ofMul_toMul]
  · rintro ⟨L, hL, rfl⟩ T ⟨A, rfl⟩
    exact CfgSeries.prod_wire_mem_seqPoints A hL hd

/-- **The uniform points of leaves beside a tensor of leaves are the series of its proof nets**
(Paper III at main 67ceca11, Theorem 8.29 (LOG-468), item (1): "The uniform points of `Γ` are
exactly the series of its proof nets", for the interpretations of Definition 8.17 in one set of
symbols, at every focus, the empty one included): the proof nets of a sequent are those of the
par of its formulas, by Danos and Regnier's theorem (`isProofNet_sequentPar_iff`). -/
theorem mem_slackUniformPoints_iff_isProofNet (hG : G.pars = 0)
    (hd : Sequent.DistinctLeaves (G :: inputs.map Formula.leaf))
    (hcard : G.leaves.card = inputs.length)
    (hin : ∀ a ∈ inputs, s a = ε (atom a)) (hout : ∀ b ∈ G.leaves, s b = (ε (atom b)).flip)
    {z : Additive (CfgSeries Sym)} :
    z ∈ slackUniformPoints (CfgSeries.slackInterpretations q s o atom)
        (G :: inputs.map Formula.leaf) ↔
      ∃ L, IsProofNet atom s (Sequent.par G (inputs.map Formula.leaf)) L ∧
        z = Additive.ofMul (∏ p ∈ L, CfgSeries.wire p.1 p.2) := by
  rw [mem_slackUniformPoints_iff hG hd hcard hin hout]
  exact exists_congr fun L => and_congr_left' (isProofNet_sequentPar_iff hd).symm

/-- **The identity is the only uniform point of `⊢ α*, α`** (Paper III at main 67ceca11, Theorem
8.29 (LOG-468), item (1): "In particular `e^w` is the only uniform point of `⊢ α*, α`", for the
interpretations of Definition 8.17 in one set of symbols, at every focus, the empty one
included): for distinct leaves `i` and `j` of one atom, `i` positive and `j` negative, the only
uniform point of `⊢ j, i` is the wire `e^{[i⁺(y), j⁻(y)]}`. -/
theorem slackUniformPoints_axiom {i j : Sym} (hij : i ≠ j) (hi : s i = .pos) (hj : s j = .neg)
    (hatom : atom i = atom j) :
    slackUniformPoints (CfgSeries.slackInterpretations q s o atom) [.leaf j, .leaf i] =
      {Additive.ofMul (CfgSeries.wire i j)} := by
  have hd : Sequent.DistinctLeaves (Formula.leaf j :: [i].map Formula.leaf) := by
    refine Sequent.distinctLeaves_cons.2 ⟨trivial, ?_,
      Sequent.distinctLeaves_map_leaf.2 (List.nodup_singleton i)⟩
    rw [Sequent.leaves_map_leaf]
    exact Finset.disjoint_singleton_left.2 fun h =>
      hij (List.mem_singleton.1 (List.mem_toFinset.1 h)).symm
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · intro hz
    obtain ⟨τ, hτ, -, hzτ⟩ := exists_bijOn_toMul_eq_prod_wire (G := .leaf j) (inputs := [i])
      (ε := fun _ => .pos) rfl hd (Finset.card_singleton j)
      (fun a ha => by rw [List.mem_singleton.1 ha]; exact hi)
      (fun b hb => by rw [Finset.mem_singleton.1 hb]; exact hj) hz
    have hτj : τ j = i :=
      List.mem_singleton.1 (hτ.mapsTo (Finset.mem_singleton_self j) : τ j ∈ [i])
    rw [← ofMul_toMul z, hzτ, Formula.leaves, Finset.prod_singleton, hτj, orientedPair, hj,
      ite_eq_right (by decide)]
  · rintro rfl T ⟨A, rfl⟩
    have h := CfgSeries.prod_wire_mem_seqPoints (q := q) A
      (ProofLinking.axiomRule (mix := false) hi hj hatom) hd
    rwa [Finset.prod_singleton] at h

end CfgLeafTensors

end Contraction.AtOne
