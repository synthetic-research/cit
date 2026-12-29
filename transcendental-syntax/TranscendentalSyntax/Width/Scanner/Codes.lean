import TranscendentalSyntax.Width.Scanner.Bits

/-!
# Ground codes: the construction, and part (1)

Theorem 3.5 "Ground codes" (RES-210) of Paper IV (Resources), Section 3.3, with its proof
(Appendix A.2): the construction, and part (1) except size preservation in case (b), which comes
with the counts of part (3) in `Width/Scanner/CodeSizes.lean`, as in the proof ("Size preservation
in case (b) comes with the count of (3)"). Part (2) is left to a later module.

In each flow of the scanner `σ_D`, the theorem puts in place of each phase symbol `q_i` its code,
the ground term `(q, pad^i(stop))`, written with one of three new symbols, and in place of each
ballast `bl_i` a ground term `β_i`: (a) `pad`, or (b) `pad^{(D-i)(3D+3i+1)/2}(pad)`.

* **The construction** (`phaseCode`, `shortBallast`, `longBallast`, `recode`, `codeFlow`): "Write
  a record of the scanner as (φ, (bl_i, W)), ..., and the new record as (φ̂, (β_i, W)), with the
  code φ̂ of φ". `recode nm β` makes this replacement on a record and leaves other terms as they
  are; `codeFlow nm β` makes it in both arguments of a flow and keeps the literal symbols.
* **The records** (`source_records`): "Every argument of a flow of the scanner is a record", of a
  level at most `D`, whose subtrees `t` and `t'` are written with `pad`, `left`, `right`, `stop`
  and the variables `0`, `1` and `2`; the literal symbols are `a` or `p`, then `p` or `b`.
* **The variables keep their places** (`recode_record`): "In every record, old or new, W lies at
  the address 22, and the replacements change ground subterms outside W only; so every variable
  keeps its address": for ground ballasts, a recoded record has the variables of the record, in
  order, the same measure at every depth, and it is linear exactly when the record is.
* **The instances** (`freshNames`, `codes_instances`): `tag q (D+1)` are three distinct symbols
  outside the seven, which occur in no flow of `σ_D`, and the ballasts of (a) and (b),
  `shortBallast` and `longBallast D`, are ground and written with `pad`; so they meet the
  hypotheses of part (1).
* **Part (1)** (`codes_flows`): "The new flows are written with a, b, e, pad, left, right, stop,
  enter, turn and done, and the variables y_0, y_1 and y_2 ... the new flows are balanced, with the
  same ranks". The `4D + 3` new flows are written with the ten symbols of `codeSymbols nm` and the
  variables `0`, `1` and `2`, all of which occur when `D ≥ 1`; they are balanced, each with the
  rank of its flow in Theorem 3.3(1).

Readings.

* (R1) The three new symbols are `nm enter`, `nm turn` and `nm done`, for any `nm : Phase → Sym`
  that is injective and takes no value among the seven symbols `a`, `b`, `p`, `pad`, `left`,
  `right` and `stop`: any three distinct symbols outside the seven, for instance the fresh
  `tag q (D+1)` (`freshNames`), which occur in no flow of `σ_D` (`codes_instances`); the proofs use
  nothing about them beyond being distinct from each other and from the seven. The hidden symbol
  `e` is written `p`, as in Theorem 3.3.
* (R2) The new flows are indexed by the flows of the scanner: the flow `f` of `source D` becomes
  `codeFlow nm β f`.
* (R3) Balanced: the arguments are linear, and each variable sits at the same depth in both
  (`Linear`, `Profile`), as in Theorem 3.3(1); the rank is the number of distinct variables
  (`flowRank`).
* (R5) The construction and part (1) hold for every family `β` of ground ballasts, of which (a)
  and (b) are instances (`codes_instances`); the count of the symbols needs `β` written with
  `pad`.
* (R6) `D ≥ 1` is used only where it is needed: for all ten symbols and all three variables to
  occur.

Uses, from the core: `Term` with `pair`, `symbol` and `var`, `Term.vars`, `Term.Absent`;
`ResourceOverlay.Linear`; `ResourceClosure.measure`, `ResourceClosure.Profile`;
`ResourceInteraction.Flow` with `input`, `output`, `left` and `right`; and, from the scanner
(`ResourceScanner`): `Phase` with `enter`, `turn` and `done`; `Sym` with `tag`, `a`, `b`, `p`,
`pad`, `left`, `right` and `stop`, and `Sym.tag.inj`; `T`, `padN`, `ballast`, `record`, `frameL`,
`frameR`, `splitSource`, `leftTarget`, `rightTarget`, `downL`, `upL`, `downR`, `upR`, `leaf`,
`entry`, `exit`, `source`, `source_length`, `measure_pad`, `vars_pad`, `vars_record`, `flowRank`,
`scanner_flows`, `symbolList`, `symbolList_pad`, `symbolList_frameL`, `symbolList_frameR`,
`flowSymbols`, `ScannerSymbol`, `mem_scannerSymbols`, `source_symbols`.
-/

namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceOverlay ResourceClosure ResourceInteraction

/-! ## The construction -/

/-- **The code** of the phase symbol `q_i` (Paper IV, Theorem 3.5): the ground term
`(nm q, pad^i(stop))`, whose symbol records the phase and whose number of pads records the
level. -/
def phaseCode (nm : Phase → Sym) (q : Phase) (i : Nat) : T :=
  .pair (.symbol (nm q)) (padN i (.symbol .stop))

/-- The ballast of case (a) of Theorem 3.5: `β_i := pad`, at every level. -/
def shortBallast (_ : Nat) : T := .symbol .pad

/-- The ballast of case (b) of Theorem 3.5: `β_i := pad^{(D - i)(3D + 3i + 1)/2}(pad)`. -/
def longBallast (D i : Nat) : T := padN ((D - i) * (3*D + 3*i + 1) / 2) (.symbol .pad)

/-- **The replacement** of Theorem 3.5 on a record `(q_i, (bl, W))`: the code of `q_i` in place of
the phase symbol, and `β i` in place of the ballast, with `W` kept. Every argument of a flow of the
scanner is a record (`source_records`); other terms stay as they are. -/
def recode (nm : Phase → Sym) (β : Nat → T) : T → T
  | .pair (.symbol (.tag q i)) (.pair _ W) => .pair (phaseCode nm q i) (.pair (β i) W)
  | t => t

/-- **The new flow** of a flow of the scanner (reading (R2)): both arguments recoded, and the
literal symbols kept. -/
def codeFlow (nm : Phase → Sym) (β : Nat → T) (f : Flow Sym) : Flow Sym :=
  ⟨f.input, f.output, recode nm β f.left, recode nm β f.right⟩

/-- **The ten symbols** of the new flows: `a`, `b`, the hidden symbol `p` (Paper IV's `e`), `pad`,
`left`, `right` and `stop`, and the three new symbols. -/
def codeSymbols (nm : Phase → Sym) : List Sym :=
  [.a, .b, .p, .pad, .left, .right, .stop, nm .enter, nm .turn, nm .done]

/-- **Three fresh symbols** for the scanner `σ_D` (reading (R1)): `tag q (D+1)`, of a level that no
phase symbol of `σ_D` has. -/
def freshNames (D : Nat) (q : Phase) : Sym := .tag q (D+1)

/-- **The instances** (readings (R1) and (R5)): the symbols `tag q (D+1)` are distinct, none of
them is among the seven symbols `a`, `b`, `p`, `pad`, `left`, `right` and `stop`, and they occur in
no flow of the scanner `σ_D`, whose phase symbols have levels at most `D`; the ballasts of (a) and
(b) are ground and written with `pad`. So `freshNames D`, with `shortBallast` or `longBallast D`,
meets the hypotheses of `codes_flows`. -/
theorem codes_instances (D : Nat) :
    Function.Injective (freshNames D) ∧
    (∀ q, freshNames D q ∉ [Sym.a, .b, .p, .pad, .left, .right, .stop]) ∧
    (∀ f ∈ source D, ∀ q, freshNames D q ∉ flowSymbols f) ∧
    (∀ i, (shortBallast i).vars = [] ∧ ∀ s ∈ symbolList (shortBallast i), s = .pad) ∧
    ∀ i, (longBallast D i).vars = [] ∧ ∀ s ∈ symbolList (longBallast D i), s = .pad := by
  refine ⟨fun q q' h => (Sym.tag.inj h).1, fun q => by simp [freshNames], fun f hf q hs => ?_,
    fun i => ⟨rfl, by simp [shortBallast, symbolList]⟩, fun i => ⟨?_, fun s hs => ?_⟩⟩
  · have h := source_symbols D f hf _ hs
    rw [mem_scannerSymbols] at h
    cases q <;> simp [freshNames, ScannerSymbol] at h <;> omega
  · simp only [longBallast, vars_pad, Term.vars]
  · rw [longBallast, symbolList_pad] at hs
    rcases hs with ⟨h, -⟩ | h
    · exact h
    · simpa [symbolList] using h

/-! ## The records -/

/-- **Every argument of a flow of the scanner is a record** (proof of Theorem 3.5: "Every argument
of a flow of the scanner is a record"), of a level at most `D`, whose subtrees `t` and `t'` are
written with `pad`, `left`, `right` and `stop` and the variables `0`, `1` and `2`; the literal
symbols are `a` or `p` on the left, and `p` or `b` on the right. -/
theorem source_records {D : Nat} {f : Flow Sym} (hf : f ∈ source D) :
    (f.input = .a ∨ f.input = .p) ∧ (f.output = .p ∨ f.output = .b) ∧
    (∃ i q F C, i ≤ D ∧ f.left = record D i q F C ∧
      (∀ s ∈ symbolList F ++ symbolList C, s = .pad ∨ s = .left ∨ s = .right ∨ s = .stop) ∧
      ∀ x ∈ F.vars ++ C.vars, x < 3) ∧
    ∃ i q F C, i ≤ D ∧ f.right = record D i q F C ∧
      (∀ s ∈ symbolList F ++ symbolList C, s = .pad ∨ s = .left ∨ s = .right ∨ s = .stop) ∧
      ∀ x ∈ F.vars ++ C.vars, x < 3 := by
  rw [source, List.mem_append, List.mem_flatMap] at hf
  rcases hf with ⟨i, hi, hf⟩ | hf
  · rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      exact ⟨by simp [downL, upL, downR, upR], by simp [downL, upL, downR, upR],
        ⟨_, _, _, _, by omega, rfl, by simp [symbolList, symbolList_frameL, symbolList_frameR],
          by simp [Term.vars, frameL, frameR, vars_pad]⟩,
        ⟨_, _, _, _, by omega, rfl, by simp [symbolList, symbolList_frameL, symbolList_frameR],
          by simp [Term.vars, frameL, frameR, vars_pad]⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      exact ⟨by simp [leaf, entry, exit], by simp [leaf, entry, exit],
        ⟨_, _, _, _, by omega, rfl, by simp [symbolList], by simp [Term.vars]⟩,
        ⟨_, _, _, _, by omega, rfl, by simp [symbolList], by simp [Term.vars]⟩⟩

/-! ## The variables keep their places -/

/-- **The replacement keeps the variables, their depths and linearity** (proof of Theorem 3.5(1):
"In every record, old or new, W lies at the address 22, and the replacements change ground
subterms outside W only; so every variable keeps its address"): when the ballast `β i` of its
level is ground, a recoded record has the variables of the record, in order, the same measure at
every depth, and it is linear exactly when the record is. -/
theorem recode_record (nm : Phase → Sym) {β : Nat → T} (D i : Nat) (hβ : (β i).vars = [])
    (q : Phase) (F C : T) :
    (recode nm β (record D i q F C)).vars = (record D i q F C).vars ∧
    (∀ (g : Nat → Nat → Nat) (d : Nat), ResourceClosure.measure g d (recode nm β (record D i q F C))
      = ResourceClosure.measure g d (record D i q F C)) ∧
    (Linear (recode nm β (record D i q F C)) ↔ Linear (record D i q F C)) := by
  have hr : recode nm β (record D i q F C) =
      .pair (phaseCode nm q i) (.pair (β i) (.pair (padN (2*D+i) F) (padN (2*D-2*i) C))) := rfl
  -- a ground term has no measure, is linear, and misses every variable
  have hg : ∀ t : T, t.vars = [] →
      (∀ (g : Nat → Nat → Nat) (d : Nat), ResourceClosure.measure g d t = 0) ∧ Linear t ∧
        ∀ x, Term.Absent x t := by
    intro t
    induction t with
    | var x => intro h; simp [Term.vars] at h
    | symbol s => intro _; exact ⟨fun _ _ => rfl, trivial, fun _ => trivial⟩
    | pair a b iha ihb =>
      intro h
      simp only [Term.vars, List.append_eq_nil_iff] at h
      obtain ⟨ma, la, aa⟩ := iha h.1
      obtain ⟨mb, lb, ab⟩ := ihb h.2
      exact ⟨fun g d => by simp only [ResourceClosure.measure, ma, mb, Nat.add_zero],
        ⟨la, lb, fun x hx => absurd (aa x) hx⟩, fun x => ⟨aa x, ab x⟩⟩
  have hcode : (phaseCode nm q i).vars = [] := by
    simp only [phaseCode, Term.vars, vars_pad, List.nil_append]
  have hbal : (ballast D i).vars = [] := by
    simp only [ballast, vars_pad, Term.vars]
  -- a pair `(a, (b, W))` with `a` and `b` ground is linear exactly when `W` is
  have hlin : ∀ a b W : T, a.vars = [] → b.vars = [] →
      (Linear (.pair a (.pair b W)) ↔ Linear W) := by
    intro a b W ha hb
    obtain ⟨-, la, aa⟩ := hg a ha
    obtain ⟨-, lb, ab⟩ := hg b hb
    exact ⟨fun h => h.2.1.2.1, fun h => ⟨la, ⟨lb, h, fun x hx => absurd (ab x) hx⟩,
      fun x hx => absurd (aa x) hx⟩⟩
  refine ⟨?_, fun g d => ?_, ?_⟩
  · rw [hr, vars_record]
    simp only [Term.vars, hcode, hβ, vars_pad, List.nil_append]
  · rw [hr]
    simp only [record, ResourceClosure.measure, (hg _ hcode).1, (hg _ hβ).1, (hg _ hbal).1,
      measure_pad]
  · rw [hr]
    exact (hlin _ _ _ hcode hβ).trans (hlin (.symbol (.tag q i)) (ballast D i) _ rfl hbal).symm

/-! ## Part (1) -/

/-- **Theorem 3.5(1) of Paper IV** (*Ground codes*, RES-210), except size preservation in case (b),
which is in `codes_size`. For three new symbols `nm q`, distinct and outside the seven (reading
(R1)), and ground ballasts `β` written with `pad` (reading (R5)): the `4D + 3` new flows are
written with the ten symbols of `codeSymbols nm`, all of which occur when `D ≥ 1`, and with the
variables `0`, `1` and `2`, all of which occur in the new flow down left at the level `0` when
`D ≥ 1`; they are balanced, and each has the rank of its flow in Theorem 3.3(1) (reading (R3)). -/
theorem codes_flows (nm : Phase → Sym) (hnm : Function.Injective nm)
    (hout : ∀ q, nm q ∉ [Sym.a, .b, .p, .pad, .left, .right, .stop]) {β : Nat → T}
    (hβ : ∀ i, (β i).vars = []) (hβs : ∀ i, ∀ s ∈ symbolList (β i), s = .pad) (D : Nat) :
    ((source D).map (codeFlow nm β)).length = 4*D+3 ∧
    (codeSymbols nm).length = 10 ∧ (codeSymbols nm).Nodup ∧
    (∀ f ∈ source D, ∀ s ∈ flowSymbols (codeFlow nm β f), s ∈ codeSymbols nm) ∧
    (1 ≤ D → ∀ s ∈ codeSymbols nm, ∃ f ∈ source D, s ∈ flowSymbols (codeFlow nm β f)) ∧
    (∀ f ∈ source D,
      ∀ x ∈ (codeFlow nm β f).left.vars ++ (codeFlow nm β f).right.vars, x < 3) ∧
    (1 ≤ D → flowRank (codeFlow nm β (downL D 0)) = 3) ∧
    ∀ f ∈ source D, Linear (codeFlow nm β f).left ∧ Linear (codeFlow nm β f).right ∧
      Profile (codeFlow nm β f).left (codeFlow nm β f).right ∧
      flowRank (codeFlow nm β f) = flowRank f := by
  have hr : ∀ i q F C, recode nm β (record D i q F C) =
      .pair (phaseCode nm q i) (.pair (β i) (.pair (padN (2*D+i) F) (padN (2*D-2*i) C))) :=
    fun _ _ _ _ => rfl
  have hq : ∀ q, nm q ∈ codeSymbols nm := by intro q; cases q <;> simp [codeSymbols]
  have hpad : Sym.pad ∈ codeSymbols nm := by simp [codeSymbols]
  have hstop : Sym.stop ∈ codeSymbols nm := by simp [codeSymbols]
  -- the symbols of a recoded record of the scanner are among the ten
  have hsyms : ∀ i q F C, (∀ s ∈ symbolList F ++ symbolList C,
        s = .pad ∨ s = .left ∨ s = .right ∨ s = .stop) →
      ∀ s ∈ symbolList (recode nm β (record D i q F C)), s ∈ codeSymbols nm := by
    intro i q F C hW s hs
    have hW' : s ∈ symbolList F ∨ s ∈ symbolList C → s ∈ codeSymbols nm := by
      intro h
      rcases hW s (List.mem_append.mpr h) with rfl | rfl | rfl | rfl <;> simp [codeSymbols]
    rw [hr] at hs
    simp only [symbolList, phaseCode, List.mem_append, List.mem_singleton, symbolList_pad] at hs
    rcases hs with (rfl | ⟨rfl, -⟩ | rfl) | h | (⟨rfl, -⟩ | h) | (⟨rfl, -⟩ | h)
    · exact hq q
    · exact hpad
    · exact hstop
    · rw [hβs i s h]; exact hpad
    · exact hpad
    · exact hW' (Or.inl h)
    · exact hpad
    · exact hW' (Or.inr h)
  -- the variables of the new flows are those of the flows
  have hvars : ∀ f ∈ source D, (codeFlow nm β f).left.vars = f.left.vars ∧
      (codeFlow nm β f).right.vars = f.right.vars := by
    intro f hf
    obtain ⟨-, -, ⟨i, q, F, C, -, hl, -⟩, ⟨i', q', F', C', -, hl', -⟩⟩ := source_records hf
    change (recode nm β f.left).vars = f.left.vars ∧ (recode nm β f.right).vars = f.right.vars
    rw [hl, hl']
    exact ⟨(recode_record nm D i (hβ i) q F C).1, (recode_record nm D i' (hβ i') q' F' C').1⟩
  have hrank : ∀ f ∈ source D, flowRank (codeFlow nm β f) = flowRank f := by
    intro f hf
    simp only [flowRank, (hvars f hf).1, (hvars f hf).2]
  have hdl : 1 ≤ D → downL D 0 ∈ source D ∧ upL D 0 ∈ source D ∧ downR D 0 ∈ source D := by
    intro hD
    refine ⟨?_, ?_, ?_⟩ <;>
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hD, by simp⟩)
  have hlf : leaf D ∈ source D ∧ entry D ∈ source D ∧ exit D ∈ source D := by
    refine ⟨?_, ?_, ?_⟩ <;> exact List.mem_append_right _ (by simp)
  refine ⟨by rw [List.length_map, source_length], rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the ten symbols are distinct
    rw [show codeSymbols nm = [Sym.a, .b, .p, .pad, .left, .right, .stop] ++
      [nm .enter, nm .turn, nm .done] from rfl, List.nodup_append]
    refine ⟨by decide, ?_, fun x hx y hy h => ?_⟩
    · have h₁ : nm .enter ≠ nm .turn := fun h => nomatch hnm h
      have h₂ : nm .enter ≠ nm .done := fun h => nomatch hnm h
      have h₃ : nm .turn ≠ nm .done := fun h => nomatch hnm h
      simp [h₁, h₂, h₃]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact hout _ (h ▸ hx)
  · -- every symbol of a new flow is among the ten
    intro f hf s hs
    obtain ⟨hin, hou, ⟨i, q, F, C, -, hl, hW, -⟩, ⟨i', q', F', C', -, hl', hW', -⟩⟩ :=
      source_records hf
    change s ∈ f.input :: f.output ::
      (symbolList (recode nm β f.left) ++ symbolList (recode nm β f.right)) at hs
    rw [hl, hl'] at hs
    simp only [List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | rfl | h | h
    · rcases hin with h | h <;> rw [h] <;> simp [codeSymbols]
    · rcases hou with h | h <;> rw [h] <;> simp [codeSymbols]
    · exact hsyms i q F C hW s h
    · exact hsyms i' q' F' C' hW' s h
  · -- all ten occur when `D ≥ 1`
    intro hD s hs
    have h2D : 0 < 2*D := by omega
    obtain ⟨hdl₁, hul₁, hdr₁⟩ := hdl hD
    obtain ⟨hlf₁, hen₁, hex₁⟩ := hlf
    simp only [codeSymbols, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨entry D, hen₁, by simp [flowSymbols, codeFlow, entry]⟩
    · exact ⟨exit D, hex₁, by simp [flowSymbols, codeFlow, exit]⟩
    · exact ⟨leaf D, hlf₁, by simp [flowSymbols, codeFlow, leaf]⟩
    · exact ⟨entry D, hen₁, by
        simp [flowSymbols, codeFlow, entry, hr, symbolList, symbolList_pad, h2D]⟩
    · exact ⟨downL D 0, hdl₁, by
        simp [flowSymbols, codeFlow, downL, leftTarget, hr, symbolList, symbolList_pad,
          symbolList_frameL]⟩
    · exact ⟨downR D 0, hdr₁, by
        simp [flowSymbols, codeFlow, downR, rightTarget, hr, symbolList, symbolList_pad,
          symbolList_frameR]⟩
    · exact ⟨entry D, hen₁, by
        simp [flowSymbols, codeFlow, entry, hr, symbolList, phaseCode, symbolList_pad]⟩
    · exact ⟨entry D, hen₁, by simp [flowSymbols, codeFlow, entry, hr, symbolList, phaseCode]⟩
    · exact ⟨upL D 0, hul₁, by
        simp [flowSymbols, codeFlow, upL, splitSource, hr, symbolList, phaseCode]⟩
    · exact ⟨exit D, hex₁, by simp [flowSymbols, codeFlow, exit, hr, symbolList, phaseCode]⟩
  · -- the variables are `0`, `1` and `2`
    intro f hf x hx
    obtain ⟨-, -, ⟨i, q, F, C, -, hl, -, hvl⟩, ⟨i', q', F', C', -, hl', -, hvr⟩⟩ :=
      source_records hf
    rw [(hvars f hf).1, (hvars f hf).2, hl, hl', vars_record, vars_record] at hx
    rcases List.mem_append.mp hx with h | h
    · exact hvl x h
    · exact hvr x h
  · -- the flow down left at the level `0` has the rank `3`
    intro hD
    rw [hrank _ (hdl hD).1]
    exact ((scanner_flows D).2.2.1 0 (by omega)).1
  · -- balanced, with the ranks of the scanner
    intro f hf
    obtain ⟨-, -, ⟨i, q, F, C, -, hl, -⟩, ⟨i', q', F', C', -, hl', -⟩⟩ := source_records hf
    obtain ⟨hL, hR, hP, -⟩ := (scanner_flows D).2.1 f hf
    obtain ⟨-, ml, ll⟩ := recode_record nm D i (hβ i) q F C
    obtain ⟨-, mr, lr⟩ := recode_record nm D i' (hβ i') q' F' C'
    rw [hl] at hL hP
    rw [hl'] at hR hP
    refine ⟨?_, ?_, ?_, hrank f hf⟩
    · change Linear (recode nm β f.left)
      rw [hl]
      exact ll.mpr hL
    · change Linear (recode nm β f.right)
      rw [hl']
      exact lr.mpr hR
    · intro g
      change ResourceClosure.measure g 0 (recode nm β f.left) =
        ResourceClosure.measure g 0 (recode nm β f.right)
      rw [hl, hl', ml, mr]
      exact hP g

end ResourceScanner
end TranscendentalSyntax
