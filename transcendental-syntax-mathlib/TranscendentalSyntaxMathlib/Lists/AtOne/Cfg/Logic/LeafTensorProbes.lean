import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Logic.SlackInterpretations
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Recorders
import TranscendentalSyntaxMathlib.ProofNets.LeafTensors

/-!
# The probes of leaves beside a tensor of leaves over `Kar(Cfg)`

Paper III (Logic) at main 67ceca11, the proof of Theorem 8.29 (LOG-468), item (1), in one set of
symbols, in the model of `ProductModel.lean`: the types of atoms with which the proof probes a
uniform point of `⊢ G, ℓ_1, …, ℓ_n`, for a formula `G` without pars and leaves `ℓ_i`, the inputs
(`LeafTensors.lean`). They are interpretations of Definition 8.17 (LOG-457), with the types of
atoms of `SlackInterpretations.lean`.

* **Types without tests and their duals** (`oneSided`, `side_oneSided`): the series of a set `U`
  with the literals `o^t` as the series of the sign `t`, and none of the other sign; for `t`
  positive this is the type `A_U` of the proof in Paper III, with the points `U` and no tests, and
  for `t` negative its dual `A_U^*`. Each of its points meets each of its tests, as there are none
  of one of the two, so it is a type at every focus.
* **Probes and lone literals** (`probe`, `hasLiteral_probe`, `literalSeries`,
  `hasLiteral_literalSeries`): the probe at `a` of the sign `t` with the code `c` is
  `e^{[a^{-t}(y), (c, y)]}`, the exponential of the gadget of the recorder of `c`
  (`Cfg/Recorders.lean`), whose literals are `a^{-t}`; the lone literal `[a^t(y)]` has the literal
  `a^t`.
* **The types of the proof** (`probeType`, `side_probeType`, `zeroType`, `side_zeroType`): for
  inputs on an atom `α` of the sign `ε α`, the type of `α` whose series of the sign `-ε α` are the
  probes of those inputs with the codes `code`, renamed to `o`, and the type of `α` whose series
  of the sign `-ε α` is the lone literal `[o^{-ε α}(y)]`; neither has series of the sign `ε α`.
* **Renaming and turning back** (`relabel_swap_probe`, `relabel_swap_literalSeries`,
  `pushforward_unrecordOn_probe`): renaming `o ↦ l` takes the probe and the lone literal at `o` to
  those at `l`, as it changes the symbols of literals only; and turning back the recorders on `I`
  in the probe at `b` with the code of a leaf `a ∈ I` of the other sign gives the wire of
  `{b, a}`, its positive leaf first.

The declarations are in the namespace `CfgLeafTensors` of the theorem they serve.

Package declarations used: `CfgSeries.AtomType`, `CfgSeries.AtomType.side`,
`CfgSeries.wire_eq_exp_neg`, `CfgSeries.wire_eq_exp_pos` (from `SlackInterpretations.lean`);
`CfgSeries.HasLiteral`, `CfgSeries.wire` (from `ProductModel.lean`); `CfgSeries.relabel` (from
`Lists/AtOne/Cfg/Relabelling.lean`); `Configuration.relabel_mk`, `Configuration.relabel_mul`
(from `Lists/AtOne/Relabelling.lean`); `Configuration.heads_mul`, `Configuration.heads_one` (from
`Lists/AtOne/Series.lean`); `mem_heads_mk_literal` (from `Lists/AtOne/Identity.lean`);
`CfgSeries.single`, `CfgSeries.single_apply_of_ne`, `CfgSeries.exp`, `CfgSeries.SupportedOn.exp`,
`CfgSeries.supportedOn_single`, `CfgSeries.pushforward_exp`, `CfgSeries.pushforward_single` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgWires.gadgetConfiguration` (from
`Lists/AtOne/Cfg/Wires.lean`); `CfgRecorders.recorder`, `CfgRecorders.unrecordOn`,
`CfgRecorders.unrecordItem`, `CfgRecorders.unrecordItem_recorder_of_mem`,
`CfgRecorders.heads_gadgetConfiguration_recorder` (from `Lists/AtOne/Cfg/Recorders.lean`);
`Configuration.mapItems`, `Configuration.mapItems_mul`, `Configuration.mapItems_one` (from
`Lists/ConfigurationAlgebra/ItemMaps.lean`); `orientedPair` (from `ProofNets/LeafTensors.lean`).
Core declarations used: `Sign.flip_flip`, `GroundSemantics.relabelClause`,
`GroundSemantics.relabelItem`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax TranscendentalSyntax.ProofNets

universe u w

namespace CfgLeafTensors

variable {Sym : Type u}

/-! ## Types without tests and their duals -/

/-- **A type of an atom without tests, or without points**, on `o` at the focus `q` (Paper III
at main 67ceca11, the proof of Theorem 8.29(1): "`A_U := (({a}, e^{w_a}), U, false)`" and its
dual): the series of `U`, whose literals are `o^t`, as its series of the sign `t`, and no series
of the other sign. As it has no points or no tests, each point meets each test, at every
focus. -/
def oneSided (q : CfgSeries Sym → Prop) (o : Sym) (t : Sign) (U : Set (CfgSeries Sym))
    (hU : ∀ u ∈ U, ∀ a s, CfgSeries.HasLiteral u a s → a = o ∧ s = t) :
    CfgSeries.AtomType q o where
  points := {u | t = .pos ∧ u ∈ U}
  tests := {x | t = .neg ∧ x ∈ U}
  hasLiteral_points u hu a s h := by
    rw [← hu.1]
    exact hU u hu.2 a s h
  hasLiteral_tests x hx a s h := by
    rw [← hx.1]
    exact hU x hx.2 a s h
  meet _ hu _ hx := absurd (hu.1.symm.trans hx.1) (by decide)

/-- The series of the sign `t` of the type of `U` without series of the other sign are those of
`U`. -/
theorem side_oneSided (q : CfgSeries Sym → Prop) (o : Sym) (t : Sign) (U : Set (CfgSeries Sym))
    (hU : ∀ u ∈ U, ∀ a s, CfgSeries.HasLiteral u a s → a = o ∧ s = t) :
    (oneSided q o t U hU).side t = U := by
  ext u
  cases t
  · exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-! ## Probes and lone literals -/

/-- **The probe** at `a` of the sign `t` with the code `c`: `e^{[a^{-t}(y), (c, y)]}`, the
exponential of the gadget of the recorder of `c`. Executed beside a series whose literals on `a`
have the sign `t`, it records them (`CfgSeries.expect_mul_prod_exp_recorder`). -/
noncomputable def probe (a : Sym) (t : Sign) (c : Sym) : CfgSeries Sym :=
  CfgSeries.exp (CfgSeries.single (CfgWires.gadgetConfiguration t a (CfgRecorders.recorder c)) 1)

/-- The literals of the probe at `a` of the sign `t` are `a^{-t}`. -/
theorem hasLiteral_probe {a : Sym} {t : Sign} {c b : Sym} {s : Sign}
    (h : CfgSeries.HasLiteral (probe a t c) b s) : b = a ∧ s = t.flip := by
  obtain ⟨E, hE, hp⟩ := h
  have hsupp : (probe a t c).SupportedOn fun K => K.heads ⊆ {(t.flip, a)} :=
    CfgSeries.SupportedOn.exp (fun K K' hK hK' => by
        rw [Configuration.heads_mul]
        exact Set.union_subset hK hK')
      (by rw [Configuration.heads_one]; exact Set.empty_subset _)
      (CfgSeries.supportedOn_single (CfgRecorders.heads_gadgetConfiguration_recorder t a c).le 1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 (hsupp E hE hp))
  exact ⟨rfl, rfl⟩

/-- **The series of a lone literal** `[a^t(y)]`. -/
noncomputable def literalSeries (a : Sym) (t : Sign) : CfgSeries Sym :=
  CfgSeries.single (Configuration.mk [.literal ⟨t, a, .var 0⟩]) 1

/-- The literal of `[a^t(y)]` is `a^t`. -/
theorem hasLiteral_literalSeries {a : Sym} {t : Sign} {b : Sym} {s : Sign}
    (h : CfgSeries.HasLiteral (literalSeries a t) b s) : b = a ∧ s = t := by
  obtain ⟨E, hE, hp⟩ := h
  obtain rfl : E = Configuration.mk [.literal ⟨t, a, .var 0⟩] := by
    by_contra hne
    exact hE (CfgSeries.single_apply_of_ne hne 1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_heads_mk_literal.1 hp)
  exact ⟨rfl, rfl⟩

/-! ## The interpretations of the proof -/

variable {Atom : Type w}

/-- **The type of the atom `α` made of probes** at the focus `q`, with the codes `code`: the
probes `e^{[o^{-ε α}(y), (code a, y)]}` of the inputs `a` on `α`, renamed to `o`, as its series of
the sign `-ε α`, and none of the sign `ε α`. -/
noncomputable def probeType (q : CfgSeries Sym → Prop) (o : Sym) (atom : Sym → Atom)
    (ε : Atom → Sign) (inputs : List Sym) (code : Sym → Sym) (α : Atom) :
    CfgSeries.AtomType q o :=
  oneSided q o (ε α).flip ((fun a => probe o (ε α) (code a)) '' {a | a ∈ inputs ∧ atom a = α})
    (by
      rintro _ ⟨a, -, rfl⟩ b s h
      exact hasLiteral_probe h)

theorem side_probeType (q : CfgSeries Sym → Prop) (o : Sym) (atom : Sym → Atom)
    (ε : Atom → Sign) (inputs : List Sym) (code : Sym → Sym) (α : Atom) :
    (probeType q o atom ε inputs code α).side (ε α).flip =
      (fun a => probe o (ε α) (code a)) '' {a | a ∈ inputs ∧ atom a = α} :=
  side_oneSided _ _ _ _ _

/-- **The type of the atom `α` made of a lone literal** at the focus `q`: `[o^{-ε α}(y)]` as its
series of the sign `-ε α`, and none of the sign `ε α`. -/
noncomputable def zeroType (q : CfgSeries Sym → Prop) (o : Sym) (ε : Atom → Sign) (α : Atom) :
    CfgSeries.AtomType q o :=
  oneSided q o (ε α).flip {literalSeries o (ε α).flip} (by
    intro u hu b s h
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact hasLiteral_literalSeries h)

theorem side_zeroType (q : CfgSeries Sym → Prop) (o : Sym) (ε : Atom → Sign) (α : Atom) :
    (zeroType q o ε α).side (ε α).flip = {literalSeries o (ε α).flip} :=
  side_oneSided _ _ _ _ _

/-! ## Renaming and turning back -/

variable [DecidableEq Sym]

/-- Renaming `o ↦ l` takes the probe at `o` to the probe at `l`, with its sign and its code: the
renaming changes the symbols of literals only. -/
theorem relabel_swap_probe (o l : Sym) (t : Sign) (c : Sym) :
    CfgSeries.relabel (Equiv.swap o l) (probe o t c) = probe l t c := by
  rw [probe, probe, CfgSeries.relabel,
    CfgSeries.pushforward_exp (Configuration.relabel_mul _) rfl, CfgSeries.pushforward_single,
    CfgWires.gadgetConfiguration, CfgWires.gadgetConfiguration, Configuration.relabel_mk]
  simp [GroundSemantics.relabelClause, GroundSemantics.relabelItem, CfgRecorders.recorder]

/-- Renaming `o ↦ a` takes `[o^t(y)]` to `[a^t(y)]`. -/
theorem relabel_swap_literalSeries (o a : Sym) (t : Sign) :
    CfgSeries.relabel (Equiv.swap o a) (literalSeries o t) = literalSeries a t := by
  rw [literalSeries, literalSeries, CfgSeries.relabel, CfgSeries.pushforward_single,
    Configuration.relabel_mk]
  simp [GroundSemantics.relabelClause, GroundSemantics.relabelItem]

/-- Turning back the recorders on `I` in the probe at `b` with the code of a leaf `a ∈ I` of the
other sign gives the wire of `{b, a}`, its positive leaf first. -/
theorem pushforward_unrecordOn_probe {s : Sym → Sign} {I : Finset Sym} {b a : Sym} (ha : a ∈ I)
    (hs : s a = (s b).flip) :
    CfgSeries.pushforward (Configuration.mapItems (CfgRecorders.unrecordOn I s))
        (probe b (s b).flip a) =
      CfgSeries.wire (orientedPair s b a).1 (orientedPair s b a).2 := by
  have hu : (CfgWires.gadgetConfiguration (s b).flip b (CfgRecorders.recorder a)).mapItems
      (CfgRecorders.unrecordOn I s) =
      Configuration.mk [.literal ⟨s b, b, .var 0⟩, .literal ⟨(s b).flip, a, .var 0⟩] := by
    show Configuration.mk [.literal ⟨(s b).flip.flip, b, .var 0⟩,
      CfgRecorders.unrecordItem I s (CfgRecorders.recorder a (.var 0))] = _
    rw [CfgRecorders.unrecordItem_recorder_of_mem ha, hs, Sign.flip_flip]
  rw [probe, CfgSeries.pushforward_exp (Configuration.mapItems_mul _)
    (Configuration.mapItems_one _), CfgSeries.pushforward_single, hu, orientedPair]
  cases hb : s b with
  | pos =>
    rw [ite_eq_left rfl, CfgSeries.wire_eq_exp_neg]
    rfl
  | neg =>
    rw [ite_eq_right (by decide), CfgSeries.wire_eq_exp_pos]
    rfl

end CfgLeafTensors

end Contraction.AtOne
