import TranscendentalSyntax.Width.Scanner.Codes

/-!
# Ground codes: the replacement is one to one on the flows

Theorem 3.5 "Ground codes" (RES-210) of Paper IV (Resources), Section 3.3, from the proof of part
(2) (Appendix A.2): "The replacement is one to one on the flows and keeps the symbols of the
literals". That it keeps the symbols is `codeItem` in `Width/Scanner/CodeExecution.lean`; this
module proves that it is one to one.

* **One to one on the flows** (`codeFlow_inj`): for an injective `nm` and any ballasts, two flows
  of the scanner `σ_D` with the same new flow are equal. Every argument of a flow of the scanner
  is a record (`source_records`); the code `(nm q, pad^i(stop))` of a record tells its phase and
  its level apart, as the symbol `tag q i` does, and the rest of the record is kept, its ballast
  being fixed by its level.

Readings.

* (R11) The theorem needs no hypothesis on the ballasts `β`: the ballast of a record is replaced
  by `β i`, which depends only on the level `i`, and the code tells the level apart. Part (2)
  does not use the theorem: there the interactions of the new flows and of the scanner
  correspond through the index type `Source D` that the two programmes share (reading (R7) of
  `Width/Scanner/CodeExecution.lean`).

Uses, from the core: `Term` with `pair` and `symbol`, `Term.pair.inj`, `Term.symbol.inj`,
`ResourceOverlay.nodes`, `ResourceInteraction.Flow` with `input`, `output`, `left` and `right`;
and, from the scanner (`ResourceScanner`): `Phase`, `Sym`, `T`, `nodes_pad`, `record`, `source`,
`source_records`, `recode`, `codeFlow`.
-/

namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceOverlay ResourceInteraction

/-- **The replacement is one to one on the flows** (proof of Theorem 3.5(2) of Paper IV, RES-210:
"The replacement is one to one on the flows"): for an injective `nm` and any ballasts `β`, two
flows of the scanner `σ_D` that have the same new flow are equal. -/
theorem codeFlow_inj {nm : Phase → Sym} (hnm : Function.Injective nm) (β : Nat → T) {D : Nat}
    {f g : Flow Sym} (hf : f ∈ source D) (hg : g ∈ source D)
    (h : codeFlow nm β f = codeFlow nm β g) : f = g := by
  have key : ∀ {i i' : Nat} {q q' : Phase} {F C F' C' : T},
      recode nm β (record D i q F C) = recode nm β (record D i' q' F' C') →
      record D i q F C = record D i' q' F' C' := by
    intro i i' q q' F C F' C' e
    obtain ⟨hc, hb⟩ := Term.pair.inj e
    obtain ⟨-, hW⟩ := Term.pair.inj hb
    obtain ⟨hs, hp⟩ := Term.pair.inj hc
    have hi : i = i' := by
      have := congrArg nodes hp
      rw [nodes_pad, nodes_pad] at this
      omega
    subst hi
    obtain rfl := hnm (Term.symbol.inj hs)
    exact congrArg (Term.pair _) (congrArg (Term.pair _) hW)
  obtain ⟨-, -, ⟨_, _, _, _, -, hfl, -⟩, ⟨_, _, _, _, -, hfr, -⟩⟩ := source_records hf
  obtain ⟨-, -, ⟨_, _, _, _, -, hgl, -⟩, ⟨_, _, _, _, -, hgr, -⟩⟩ := source_records hg
  have hl : f.left = g.left := by
    rw [hfl, hgl]
    apply key
    rw [← hfl, ← hgl]
    exact congrArg Flow.left h
  have hr : f.right = g.right := by
    rw [hfr, hgr]
    apply key
    rw [← hfr, ← hgr]
    exact congrArg Flow.right h
  have hin : f.input = g.input := by
    have e := congrArg Flow.input h
    exact e
  have hout : f.output = g.output := by
    have e := congrArg Flow.output h
    exact e
  calc f = ⟨f.input, f.output, f.left, f.right⟩ := rfl
    _ = ⟨g.input, g.output, g.left, g.right⟩ := by rw [hin, hout, hl, hr]
    _ = g := rfl

end ResourceScanner
end TranscendentalSyntax
