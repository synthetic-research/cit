import TranscendentalSyntax.Examples.Tools.Classes
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Examples.Staging.StagingBySymbols
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Audit.Sharing
import TranscendentalSyntax.Audit.Staging
import TranscendentalSyntax.Audit.Statements
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022

/-!
# Colour bracketing by instantiation: failures of ES2022's Theorem 3.18 and Lemma 3.17, and of the
thesis's Theorem 64.10 and Lemma 64.9, for selections closed under `op`

The witness is the paper's constellation of colour bracketing by instantiation (Section
`sec:mechanisms`), computed in `Examples/Staging/StagingBySymbols.lean` (MEC):

  `Φ = [+a(X), +b(X)] ⊎ [−b(0)] ⊎ [−a(Y), +c(Y)] ⊎ [−c(1)]`,

read as an ES2022 constellation. The selections are `A = {±b, ±c}` and `B = {±a}`, both closed
under `op` and disjoint.

* `Ex_A(Φ)` has two stars, `[+a(0)]` and `[−a(1)]`, which no longer link, so `Ex_B(Ex_A(Φ))` has
  two classes (`Examples.StagingBySymbols.staged_maximal`, carried here by `exCorrespondence`).
* `Ex_{A∪B}(Φ)` has no class: its one candidate needs `X = 0`, `X = Y` and `Y = 1`
  (`Examples.StagingBySymbols.direct_maximal`).
* So **ES2022's Theorem 3.18** (p. 29) fails in both readings for selections closed under `op`
  (`not_theorem318`, F16), and with it the thesis's **Theorem 64.10** (p. 304)
  (`not_theorem6410`). The premise `Φ ⋒_{A∪B} ∅ = ∅` always holds (`noSharedVariables_empty`).
* With `Φ′ = ∅`, **ES2022's Lemma 3.17** (p. 28) fails in both readings:
  `Ex_{±a,±b,±c}(Ex_{±b,±c}(Φ) ⊎ ∅)` has two classes and `Ex_{±a,±b,±c}(Φ ⊎ ∅)` none
  (`not_lemma317`, F18, the witness by instantiation). Lemma 3.17 names the selection of its inner
  execution `B`, so here `A = {±a}` and `B = {±b, ±c}`. So does the thesis's **Lemma 64.9**
  (p. 302) (`not_lemma649`), whose premise holds since nothing is shared with `∅`
  (`noSharedRays_empty`).

The library's computations are on all symbols; they carry over to the underlying symbols of the
selections, which contain every symbol of a literal of the programmes
(`Interaction.accepted_iff_of_symbols`).
-/

namespace TranscendentalSyntax

namespace ES2022

namespace ColourBracketing

open Examples.StagingBySymbols
open TranscendentalSyntax.Execution (Correspondence rep)

/-! ## The witness -/

/-- The constellation `[+a(X), +b(X)] ⊎ [−b(0)] ⊎ [−a(Y), +c(Y)] ⊎ [−c(1)]`. -/
def ΦI : Cl → Star Sym :=
  constellation Φ

theorem programme_ΦI : programme ΦI = Φ :=
  programme_constellation Φ

/-- The colours of symbol `b` or `c`. -/
def bcColours : Colour Sym → Prop :=
  fun c => c.symbol = .b ∨ c.symbol = .c

/-- The colours of symbol `a`. -/
def aColours : Colour Sym → Prop :=
  fun c => c.symbol = .a

theorem bcColours_opClosed : OpClosed bcColours :=
  fun _ h => h

theorem aColours_opClosed : OpClosed aColours :=
  fun _ h => h

theorem disjoint : Colour.Disjoint bcColours aColours := by
  rintro c (h | h) (h' : c.symbol = .a) <;> rw [h] at h' <;> cases h'

theorem underlyingSymbols_bcColours : underlyingSymbols bcColours = bc :=
  funext fun s => propext ⟨fun ⟨_, hc, he⟩ => by subst he; exact hc, fun h => ⟨⟨.pos, s⟩, h, rfl⟩⟩

/-! ## The two sides -/

/-- On selections that contain `a`, `b` and `c`, the programme accepts what it accepts on all
symbols. -/
theorem accepted_Φ_iff {S : Sym → Prop} (ha : S .a) (hb : S .b) (hc : S .c)
    (δ : Interaction Cl) : δ.Accepted Φ S .maximal ↔ δ.Accepted Φ all .maximal :=
  Interaction.accepted_iff_of_symbols (fun _ _ _ hk => by
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rcases literal_Φ hk with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
        ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      first | exact ha | exact hb | exact hc) .maximal δ

/-- **`Φ` has no class** on selections that contain `a`, `b` and `c`. -/
theorem not_accepted_Φ {S : Sym → Prop} (ha : S .a) (hb : S .b) (hc : S .c)
    (δ : Interaction Cl) : ¬ δ.Accepted Φ S .maximal := fun h => by
  obtain ⟨_, h', -⟩ := direct_maximal.complete δ ((accepted_Φ_iff ha hb hc δ).mp h) trivial
  cases h'

/-- **The staged programme has a class**, `[+a(0)]` alone, on selections that contain `a`. -/
theorem accepted_single_κb {S : Sym → Prop} (ha : S .a) :
    (Interaction.single (κb .maximal)).Accepted (T .maximal) S .maximal :=
  (Interaction.accepted_iff_of_symbols (fun _ _ _ hk => by
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rcases staged_literal maximal_ne hk with rfl | rfl <;> exact ha) .maximal _).mpr
    (staged_maximal.accepted _ (List.mem_cons_self ..))

/-- `Ex_{b,c}(Φ)` is the staged programme `T` of `Examples/Staging/StagingBySymbols`. -/
noncomputable def exBC (S : Sym → Prop) (c : Completion) :
    Correspondence (programme (ex ΦI bcColours)) (T .maximal) S c :=
  exCorrespondence bcColours_opClosed programme_ΦI underlyingSymbols_bcColours S c

/-! ## Theorem 3.18 and Theorem 64.10 -/

/-- **ES2022's Theorem 3.18 fails for selections closed under `op`** (F16), in both readings:
`Ex_B(Ex_A(Φ))` has two classes and `Ex_{A∪B}(Φ)` none. -/
theorem not_theorem318 (r : Reading) : ¬ Theorem318.{0, 0} Sym .opClosed r := fun h =>
  not_same_of_accepted aColours_opClosed (bcColours_opClosed.union aColours_opClosed)
    ((exBC _ .maximal).accepted_invFun _ (accepted_single_κb ⟨⟨.pos, .a⟩, rfl, rfl⟩))
    (fun δ hδ => by
      rw [programme_ΦI] at hδ
      exact not_accepted_Φ ⟨⟨.pos, .a⟩, Or.inr rfl, rfl⟩ ⟨⟨.pos, .b⟩, Or.inl (Or.inl rfl), rfl⟩
        ⟨⟨.pos, .c⟩, Or.inl (Or.inr rfl), rfl⟩ δ hδ)
    r
    (h Cl ΦI bcColours aColours bcColours_opClosed aColours_opClosed disjoint
      (noSharedVariables_empty ΦI _)).1

/-- **The thesis's Theorem 64.10 fails for selections closed under `op`**, in both readings. -/
theorem not_theorem6410 (r : Reading) : ¬ Theorem6410.{0, 0} Sym .opClosed r := fun h =>
  not_theorem318 r (theorem6410_iff_theorem318.mp h)

/-! ## Lemma 3.17 and Lemma 64.9, at `Φ′ = ∅` -/

/-- `Ex_{b,c}(Φ) ⊎ ∅` is the staged programme `T`. -/
noncomputable def exBCEmpty (S : Sym → Prop) (c : Completion) :
    Correspondence (programme (union (ex ΦI bcColours) empty)) (T .maximal) S c :=
  (exUnionCorrespondence bcColours_opClosed programme_ΦI programme_empty underlyingSymbols_bcColours
    S c).trans (emptyStagedCorrespondence Φ (rep Φ bc .maximal) S c)

/-- `Φ ⊎ ∅` is `Φ`. -/
def ΦIEmpty (S : Sym → Prop) (c : Completion) :
    Correspondence (programme (union ΦI empty)) Φ S c :=
  (unionCorrespondence programme_ΦI programme_empty S c).trans (sumEmptyCorrespondence Φ S c)

/-- The two sides of Lemma 3.17 differ for `Φ`, `Φ′ = ∅`, `A = {±a}` and `B = {±b, ±c}`. -/
theorem lemma317_sides (r : Reading) :
    ¬ Same r (preExecution ΦI empty aColours bcColours)
      (ex (union ΦI empty) (Colour.union aColours bcColours)) :=
  not_same_of_accepted (aColours_opClosed.union bcColours_opClosed)
    (aColours_opClosed.union bcColours_opClosed)
    ((exBCEmpty _ .maximal).accepted_invFun _ (accepted_single_κb ⟨⟨.pos, .a⟩, Or.inl rfl, rfl⟩))
    (fun δ hδ => not_accepted_Φ ⟨⟨.pos, .a⟩, Or.inl rfl, rfl⟩
      ⟨⟨.pos, .b⟩, Or.inr (Or.inl rfl), rfl⟩ ⟨⟨.pos, .c⟩, Or.inr (Or.inr rfl), rfl⟩ _
      ((ΦIEmpty _ .maximal).accepted_toFun δ hδ))
    r

/-- **ES2022's Lemma 3.17 fails at `Φ′ = ∅` for selections closed under `op`** (F18, the witness
by instantiation), in both readings. -/
theorem not_lemma317 (r : Reading) : ¬ Lemma317.{0, 0} Sym .opClosed r := fun h =>
  lemma317_sides r (h Cl Empty ΦI empty aColours bcColours aColours_opClosed bcColours_opClosed
    (noSharedVariables_empty ΦI _))

/-- **The thesis's Lemma 64.9 fails at `Φ′ = ∅` for selections closed under `op`**, in both
readings. -/
theorem not_lemma649 (r : Reading) : ¬ Lemma649.{0, 0} Sym .opClosed r := fun h =>
  lemma317_sides r (h Cl Empty ΦI empty aColours bcColours aColours_opClosed bcColours_opClosed
    (noSharedRays_empty ΦI _))

end ColourBracketing

end ES2022

end TranscendentalSyntax
