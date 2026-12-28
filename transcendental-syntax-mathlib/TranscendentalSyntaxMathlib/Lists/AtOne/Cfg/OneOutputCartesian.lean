import TranscendentalSyntaxMathlib.Algebra.KaroubiCartesian
import TranscendentalSyntaxMathlib.ExecutionRules.Pairing
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.OneOutput
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.InterfaceScalars

/-!
# `Kc` is cartesian

Paper III (Logic) at main c21fa109, Lemma 7.7 (LOG-093) after its first sentence, which
`Lists/AtOne/Cfg/OneOutput.lean` proves, for `Sym` infinite. In (1): "It is cartesian: `I` is
terminal, and `R ⊗ S` is a product of `R` and `S`, with the wires of `R` and of `S` as projections
and `f + g` as the pairing of `f : Q → R` and `g : Q → S`. Its cartesian structure is the
symmetric monoidal structure of `Prog`, restricted to `Kc`." And (2): "`Kar(Kc)` is cartesian,
with the terminal object `(I, 0)` and the products `(R ⊗ S, φ + ψ)` of `(R, φ)` and `(S, ψ)`, and
its cartesian structure is the symmetric monoidal structure of `Kar(Prog)`, restricted. So the
inclusion `J : Kar(Kc) → Kar(Prog)` is strict symmetric monoidal."

* **Counting** (`length_literalsOn_union`, `length_literalsOn_ne_zero_of_mem_heads`): the literals
  on a union of two disjoint sets are those on each, and a configuration with a head on a set has
  a literal on it.
* **A morphism into `I` with one output has no clause**, as the paper says after the lemma
  (`CalculusCfg.series_eq_zero_of_oneOutput`): each clause would have one literal on no symbol.
  So `I` is terminal in `Kc`, with the empty series `0` (`InterfaceProg.zeroTest`) as the morphism
  to it (`OneOutputProg.toUnitHom`, `OneOutputProg.eq_toUnitHom`).
* **The pairing** (`InterfaceProg.pair`): the pairing `f + g` of `ExecutionRules/Pairing.lean`,
  followed by the wires `μIso` onto `R ⊗ S`. It has one output when `f` and `g` have
  (`CalculusCfg.oneOutput_pair`), and it composes with tensor products, whiskers and unit
  isomorphisms (`InterfaceProg.pair_comp_tensorHom`, `InterfaceProg.pair_comp_rightUnitor`,
  `InterfaceProg.pair_comp_leftUnitor`).
* **Every morphism into `R ⊗ S` with one output is a pairing**
  (`CalculusCfg.exists_pair_eq_of_oneOutput`, `InterfaceProg.exists_pair_eq_of_oneOutput`): its
  clauses split by where their one output lies, on `R` or on `S`, and the two parts have one
  output.
* **`Kc` is cartesian** (`OneOutputProg.cartesianMonoidalCategory`), with the symmetric monoidal
  structure of `Prog` restricted to `Kc`. The projections are `R ◁ 0` and `0 ▷ S` followed by the
  unit isomorphisms, which are the wires of `R` and of `S` (`OneOutputProg.fst_hom_hom`,
  `OneOutputProg.snd_hom_hom`); the pairing is `f + g` (`OneOutputProg.cartesianLift_eq`,
  `OneOutputProg.lift_hom`); and the symmetry of `Prog` is the cartesian symmetry
  (`OneOutputProg.braiding_hom_eq`). The diagonal of `R` is the pairing of `id_R` with itself
  (`OneOutputProg.diag_hom`).
* **`Kar(Kc)` is cartesian** by `Algebra/KaroubiCartesian.lean`, with the monoidal structure of
  `Algebra/KaroubiMonoidal.lean`: the products are `(R ⊗ S, φ ⊗ ψ)`, where `φ ⊗ ψ`, read in `Sym`
  along any placement, is `φ + ψ`; the terminal object is the unit, whose idempotent `id_I` is the
  empty series (`OneOutputProg.karoubi_tensorUnit_p`), so it is `(I, 0)`; and its symmetry is the
  cartesian symmetry (`OneOutputProg.karoubi_braiding_hom_eq`). The inclusion `J` of `Kar(Kc)` in
  `Kar(Prog)` has identities as structure maps (`KaroubiCartesian.karoubiInclusion_ε`,
  `KaroubiCartesian.karoubiInclusion_μ`) and sends the symmetry to the symmetry
  (`OneOutputProg.karoubiInclusion_map_braiding`): it is strict symmetric monoidal.

Package declarations used: `KaroubiCartesian.karoubiInclusion` (from
`Algebra/KaroubiCartesian.lean`); the field `Logic.Prog.Hom.liesOn`, the field
`Logic.Prog.Hom.series`, `Logic.Prog.Relabelling.symm`, `Logic.Prog.comp_wires_series`,
`Logic.Prog.homSign`, the field `Logic.Prog.ports`, `Logic.Prog.wires` (from
`ExecutionRules/Category.lean`); `Logic.Prog.exists_pair_eq`, `Logic.Prog.fstWires`,
`Logic.Prog.pair`, `Logic.Prog.pair_comp_leftUnitor`, `Logic.Prog.pair_comp_rightUnitor`,
`Logic.Prog.pair_comp_tensorHom`, `Logic.Prog.sndWires`, `Logic.Prog.whiskerLeft_comp_rightUnitor`,
`Logic.Prog.whiskerRight_comp_leftUnitor` (from `ExecutionRules/Pairing.lean`);
`Logic.ExecutionRules.LiesOn`, `Logic.ExecutionRules.NoLiteralOn`,
`Logic.ExecutionRules.liesOn_zero`, `Logic.ExecutionRules.relabel` (from
`ExecutionRules/Rules.lean`); `CalculusCfg` (from `Lists/AtOne/Cfg/Category.lean`);
`CalculusCfg.OneOutput`, `length_literalsOn` (from `Lists/AtOne/Cfg/Injectivity.lean`);
`CalculusCfg.exists_of_relabel_ne_zero`, `CalculusCfg.length_literalsOn_mapSymbols_sumMap`,
`CalculusCfg.oneOutputHoms`, `CalculusCfg.oneOutput_comp`, `CalculusCfg.oneOutput_wires`,
`CalculusCfg.relabel_apply_mapSymbols`, `InterfaceProg.oneOutputHoms`, `OneOutputProg`,
`length_literalsOn_empty` (from `Lists/AtOne/Cfg/OneOutput.lean`); `literalsOn` (from
`Lists/AtOne/Identity.lean`); `CalculusProg`, `CalculusProg.toSym`, `CalculusProg.toSym_injective`,
`sortSeries` (from `Lists/AtOne/Prog/Calculus.lean`); `InterfaceProg.toSym_zeroTest`,
`InterfaceProg.zeroTest` (from `Lists/AtOne/Prog/InterfaceScalars.lean`); `Interface`,
`Interface.disjoint_empty_right`, `Interface.empty`, `Interface.emptyRelabelling`,
`Interface.place`, `Interface.toProg`, `InterfaceProg`, `InterfaceProg.empty`, `InterfaceProg.εIso`,
`InterfaceProg.μIso` (from `Lists/AtOne/Prog/Interfaces.lean`); `SortedSeries`,
`SortedSeries.sorted`, `mem_sortedSubmonoid` (from `Lists/AtOne/Prog/Rules.lean`);
`Configuration.free_iff_heads`, `Configuration.heads`, `Configuration.heads_mk`,
`Configuration.mk_out`, `Configuration.out` (from `Lists/AtOne/Series.lean`); `Configuration.Free`,
`IsLiteralOn` (from `Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration` (from
`Lists/ConfigurationAlgebra/Configuration.lean`); `Item.head`, `isLiteralOn_iff_head` (from
`Lists/ConfigurationAlgebra/Matching.lean`).

Core declarations used: `Item`, `Item.term`, the field `Literal.symbol`, `Sign`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory Limits Idempotents Contraction.Logic
open Function (Embedding)
open scoped MonoidalCategory

universe u

/-! ## Counting literals -/

section Counting

variable {S : Type u}

open Classical in
/-- **The literals on a union of two disjoint sets** are those on each. -/
theorem length_literalsOn_union {A B : Set S} (hAB : Disjoint A B) (L : List (Item S)) :
    (literalsOn (A ∪ B) L).length = (literalsOn A L).length + (literalsOn B L).length := by
  rw [length_literalsOn, length_literalsOn, length_literalsOn]
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    cases x with
    | term t =>
      have h₀ : ∀ C : Set S, decide (IsLiteralOn C (Item.term t)) = false :=
        fun C => decide_eq_false fun h => h
      rw [h₀, h₀, h₀]
      simp
    | literal a =>
      by_cases hA : a.symbol ∈ A
      · have hB : a.symbol ∉ B := Set.disjoint_left.1 hAB hA
        simp [IsLiteralOn, hA, hB]
        omega
      · by_cases hB : a.symbol ∈ B
        · simp [IsLiteralOn, hA, hB]
          omega
        · simp [IsLiteralOn, hA, hB]

/-- **A configuration with a head on `A` has a literal on `A`.** -/
theorem length_literalsOn_ne_zero_of_mem_heads {A : Set S} {E : Configuration S}
    {p : Sign × S} (hp : p ∈ E.heads) (hpA : p.2 ∈ A) : (literalsOn A E.out).length ≠ 0 := by
  classical
  rw [← Configuration.mk_out E, Configuration.heads_mk] at hp
  obtain ⟨x, hx, hxp⟩ : ∃ x ∈ E.out, Item.head x = some p := hp
  rw [length_literalsOn]
  exact (List.countP_pos_iff.2 ⟨x, hx, decide_eq_true
    (isLiteralOn_iff_head.2 ⟨p.1, p.2, hxp, hpA⟩)⟩).ne'

end Counting

/-! ## Pairing in Prog of the calculus -/

namespace CalculusCfg

variable {Γ : Type u} {Q R S : CalculusProg Γ}

/-- **A morphism with one output into an object without symbols has an empty series** (Paper III
at main c21fa109, after Lemma 7.7, LOG-093: "A morphism into `I` with one output has no
clause"): each of its clauses would have one literal on no symbol. -/
theorem series_eq_zero_of_oneOutput [hS : IsEmpty S.ports] {f : R ⟶ S} (hf : OneOutput f) :
    f.series = 0 := by
  refine Subtype.ext (funext fun E => ?_)
  show f.series.1 E = 0
  by_contra h
  have h1 := hf E h
  rw [Set.range_eq_empty, Set.image_empty, length_literalsOn_empty] at h1
  exact zero_ne_one h1

/-- A morphism with an empty series has one output. -/
theorem oneOutput_of_series_eq_zero {f : R ⟶ S} (hf : f.series = 0) : OneOutput f :=
  fun E hE => (hE (by rw [hf]; rfl)).elim

/-- **The pairing of two morphisms with one output has one output** (Paper III at main c21fa109,
Lemma 7.7 (1), LOG-093): each clause of `f + g` is one of `f`, placed on `Q* ⊗ R`, or one of `g`,
placed on `Q* ⊗ S`. -/
theorem oneOutput_pair {f : Q ⟶ R} {g : Q ⟶ S} (hf : OneOutput f) (hg : OneOutput g) :
    OneOutput (Prog.pair f g) := by
  intro E hE
  have hval : (Prog.pair f g).series.1 E =
      (ExecutionRules.relabel (Embedding.sumMap (Embedding.refl _) Embedding.inl) f.series).1 E +
        (ExecutionRules.relabel (Embedding.sumMap (Embedding.refl _) Embedding.inr)
          g.series).1 E :=
    rfl
  rw [hval] at hE
  by_cases h : (ExecutionRules.relabel (Embedding.sumMap (Embedding.refl _) Embedding.inl)
      f.series).1 E = 0
  · rw [h, zero_add] at hE
    obtain ⟨E₀, rfl, hE₀⟩ := exists_of_relabel_ne_zero _ hE
    exact (length_literalsOn_mapSymbols_sumMap _ (A := Set.range Sum.inr)
      (fun x => by cases x <;> simp) E₀).trans (hg E₀ hE₀)
  · obtain ⟨E₀, rfl, hE₀⟩ := exists_of_relabel_ne_zero _ h
    exact (length_literalsOn_mapSymbols_sumMap _ (A := Set.range Sum.inr)
      (fun x => by cases x <;> simp) E₀).trans (hf E₀ hE₀)

/-- **A morphism into `R ⊗ S` with one output is the pairing of two morphisms with one output**
(Paper III at main c21fa109, Lemma 7.7 (1), LOG-093, the uniqueness of the pairing): its clauses
split by where their one output lies, on `R` or on `S` (`Prog.exists_pair_eq`). -/
theorem exists_pair_eq_of_oneOutput {m : Q ⟶ R ⊗ S} (hm : OneOutput m) :
    ∃ (f : Q ⟶ R) (g : Q ⟶ S), OneOutput f ∧ OneOutput g ∧ Prog.pair f g = m := by
  classical
  obtain ⟨BS, hBS⟩ : ∃ B : Set ((Q.ports ⊕ (R.ports ⊕ S.ports)) ⊕ Γ),
      B = Sum.inl '' Set.range fun b : S.ports => Sum.inr (Sum.inr b) := ⟨_, rfl⟩
  obtain ⟨BR, hBR⟩ : ∃ B : Set ((Q.ports ⊕ (R.ports ⊕ S.ports)) ⊕ Γ),
      B = Sum.inl '' Set.range fun a : R.ports => Sum.inr (Sum.inl a) := ⟨_, rfl⟩
  have hunion : (Sum.inl '' Set.range (Sum.inr : (R ⊗ S).ports → Q.ports ⊕ (R ⊗ S).ports) :
      Set ((Q.ports ⊕ (R ⊗ S).ports) ⊕ Γ)) = BR ∪ BS := by
    rw [hBR, hBS]
    ext x
    constructor
    · rintro ⟨_, ⟨r | b, rfl⟩, rfl⟩
      · exact .inl ⟨_, ⟨r, rfl⟩, rfl⟩
      · exact .inr ⟨_, ⟨b, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨r, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
      · exact ⟨_, ⟨.inl r, rfl⟩, rfl⟩
      · exact ⟨_, ⟨.inr b, rfl⟩, rfl⟩
  have hdisj : Disjoint BR BS := by
    rw [hBR, hBS, Set.disjoint_left]
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩ ⟨_, ⟨b, rfl⟩, h⟩
    simp at h
  obtain ⟨σ, hσ⟩ : ∃ σ : SortedSeries Γ (Q.ports ⊕ (R.ports ⊕ S.ports)),
      ∀ E, σ.1 E = if E.Free BS then m.series.1 E else 0 :=
    ⟨⟨fun E => if E.Free BS then m.series.1 E else 0, mem_sortedSubmonoid.2 fun E hE =>
      m.series.sorted fun h => hE (by simp [h])⟩, fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : SortedSeries Γ (Q.ports ⊕ (R.ports ⊕ S.ports)),
      ∀ E, τ.1 E = if E.Free BS then 0 else m.series.1 E :=
    ⟨⟨fun E => if E.Free BS then 0 else m.series.1 E, mem_sortedSubmonoid.2 fun E hE =>
      m.series.sorted fun h => hE (by simp [h])⟩, fun _ => rfl⟩
  have hσm : ∀ E, σ.1 E ≠ 0 → m.series.1 E ≠ 0 := fun E hE h => hE (by rw [hσ, h, ite_self])
  have hτm : ∀ E, τ.1 E ≠ 0 → m.series.1 E ≠ 0 := fun E hE h => hE (by rw [hτ, h, ite_self])
  have hsum : m.series = σ + τ := by
    refine Subtype.ext (funext fun E => ?_)
    show m.series.1 E = σ.1 E + τ.1 E
    rw [hσ, hτ]
    by_cases h : E.Free BS <;> simp [h]
  have hlies : ∀ ν : SortedSeries Γ (Q.ports ⊕ (R.ports ⊕ S.ports)),
      (∀ E, ν.1 E ≠ 0 → m.series.1 E ≠ 0) →
        ExecutionRules.LiesOn ν (Prog.homSign Q (R ⊗ S)) :=
    fun ν hν a s ⟨E, hE, hp⟩ => m.liesOn a s ⟨E, hν E hE, hp⟩
  have hσS : ExecutionRules.NoLiteralOn σ
      (Set.range fun b : S.ports => Sum.inr (Sum.inr b)) := by
    rintro _ ⟨b, rfl⟩ s ⟨E, hE, hp⟩
    rw [hσ] at hE
    by_cases hF : E.Free BS
    · exact Configuration.free_iff_heads.1 hF _ hp (by rw [hBS]; exact ⟨_, ⟨b, rfl⟩, rfl⟩)
    · simp [hF] at hE
  have hτR : ExecutionRules.NoLiteralOn τ
      (Set.range fun a : R.ports => Sum.inr (Sum.inl a)) := by
    rintro _ ⟨r, rfl⟩ s ⟨E, hE, hp⟩
    have hmE := hτm E hE
    rw [hτ] at hE
    by_cases hF : E.Free BS
    · simp [hF] at hE
    · have h1 := hm E hmE
      rw [hunion, length_literalsOn_union hdisj] at h1
      obtain ⟨p, hp', hpB⟩ : ∃ p ∈ E.heads, p.2 ∈ BS := by
        by_contra hc
        exact hF (Configuration.free_iff_heads.2 fun p hp hpB => hc ⟨p, hp, hpB⟩)
      have hS := length_literalsOn_ne_zero_of_mem_heads hp' hpB
      have hR := length_literalsOn_ne_zero_of_mem_heads (A := BR) hp
        (by rw [hBR]; exact ⟨_, ⟨r, rfl⟩, rfl⟩)
      omega
  obtain ⟨f, g, hfg, hf, hg⟩ := Prog.exists_pair_eq hsum (hlies σ hσm) (hlies τ hτm) hσS hτR
  refine ⟨f, g, fun E₀ hE₀ => ?_, fun E₀ hE₀ => ?_, hfg⟩
  · have h1 := (relabel_apply_mapSymbols (Embedding.sumMap (Embedding.refl Q.ports)
      (Embedding.inl : R.ports ↪ R.ports ⊕ S.ports)) f.series E₀).trans_ne hE₀
    rw [hf] at h1
    exact (length_literalsOn_mapSymbols_sumMap _ (A := Set.range Sum.inr)
      (fun x => by cases x <;> simp) E₀).symm.trans (hm _ (hσm _ h1))
  · have h1 := (relabel_apply_mapSymbols (Embedding.sumMap (Embedding.refl Q.ports)
      (Embedding.inr : S.ports ↪ R.ports ⊕ S.ports)) g.series E₀).trans_ne hE₀
    rw [hg] at h1
    exact (length_literalsOn_mapSymbols_sumMap _ (A := Set.range Sum.inr)
      (fun x => by cases x <;> simp) E₀).symm.trans (hm _ (hτm _ h1))

end CalculusCfg

/-! ## Pairing in Paper III's `Prog` -/

namespace InterfaceProg

variable {Sym : Type u}

/-- **The empty series `0 : R → I`, in Prog of the calculus**: its series is empty. -/
theorem zeroTest_hom_series (R : InterfaceProg Sym) : (zeroTest R).hom.series = 0 := by
  have h : CalculusProg.toSym (R.place empty (Interface.disjoint_empty_right R))
      (zeroTest R).hom = 0 := toSym_zeroTest R
  have h0 : CalculusProg.toSym (R.place empty (Interface.disjoint_empty_right R))
      (⟨0, ExecutionRules.liesOn_zero _⟩ : R.toProg ⟶ (empty : InterfaceProg Sym).toProg) =
        0 := by
    show sortSeries.symm (ExecutionRules.relabel _ 0) = 0
    rw [map_zero, map_zero]
  exact congrArg Prog.Hom.series (CalculusProg.toSym_injective _ (h.trans h0.symm))

variable [Infinite Sym] {Q R S R' S' : InterfaceProg Sym}

/-- **The unit `I` of Paper III's `Prog` has no symbol.** -/
theorem isEmpty_ports_unit : IsEmpty (Interface.toProg (𝟙_ (InterfaceProg Sym))).ports :=
  inferInstanceAs (IsEmpty (Interface.empty : Interface Sym).symbols)

/-- **The pairing in Paper III's `Prog`** (Paper III at main c21fa109, Lemma 7.7 (1), LOG-093):
the pairing `f + g` of Prog of the calculus, followed by the wires `μIso` onto `R ⊗ S`. -/
noncomputable def pair (f : Q ⟶ R) (g : Q ⟶ S) : Q ⟶ R ⊗ S :=
  InducedCategory.homMk (Prog.pair f.hom g.hom ≫ (μIso R S).hom)

/-- The pairing, in Prog of the calculus. -/
theorem pair_hom (f : Q ⟶ R) (g : Q ⟶ S) :
    (pair f g).hom = Prog.pair f.hom g.hom ≫ (μIso R S).hom :=
  rfl

/-- **A tensor product after a pairing** is the pairing of the composites. -/
theorem pair_comp_tensorHom (f : Q ⟶ R) (g : Q ⟶ S) (f' : R ⟶ R') (g' : S ⟶ S') :
    pair f g ≫ (f' ⊗ₘ g') = pair (f ≫ f') (g ≫ g') := by
  ext1
  change (Prog.pair f.hom g.hom ≫ (μIso R S).hom) ≫
      ((μIso R S).inv ≫ (f'.hom ⊗ₘ g'.hom) ≫ (μIso R' S').hom) =
    Prog.pair (f.hom ≫ f'.hom) (g.hom ≫ g'.hom) ≫ (μIso R' S').hom
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, Prog.pair_comp_tensorHom]

/-- A whiskering on the left after a pairing composes its second morphism. -/
theorem pair_comp_whiskerLeft (f : Q ⟶ R) (g : Q ⟶ S) (g' : S ⟶ S') :
    pair f g ≫ (R ◁ g') = pair f (g ≫ g') := by
  rw [← MonoidalCategory.id_tensorHom, pair_comp_tensorHom, Category.comp_id]

/-- A whiskering on the right after a pairing composes its first morphism. -/
theorem pair_comp_whiskerRight (f : Q ⟶ R) (g : Q ⟶ S) (f' : R ⟶ R') :
    pair f g ≫ (f' ▷ S) = pair (f ≫ f') g := by
  rw [← MonoidalCategory.tensorHom_id, pair_comp_tensorHom, Category.comp_id]

/-- **The right unit after a pairing with an empty series** is the first morphism. -/
theorem pair_comp_rightUnitor (f : Q ⟶ R) (z : Q ⟶ 𝟙_ (InterfaceProg Sym))
    (hz : z.hom.series = 0) : pair f z ≫ (ρ_ R).hom = f := by
  ext1
  change (Prog.pair f.hom z.hom ≫ (μIso R _).hom) ≫ (((μIso R _).inv ≫
      (𝟙 R.toProg ⊗ₘ εIso.inv)) ≫ (ρ_ R.toProg).hom) = f.hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, Prog.pair_comp_tensorHom, Category.comp_id]
  refine Prog.pair_comp_rightUnitor _ _ ?_
  show (z.hom ≫ Prog.wires Interface.emptyRelabelling.symm).series = 0
  rw [Prog.comp_wires_series, hz, map_zero]

/-- **The left unit after a pairing with an empty series** is the second morphism. -/
theorem pair_comp_leftUnitor (z : Q ⟶ 𝟙_ (InterfaceProg Sym)) (g : Q ⟶ S)
    (hz : z.hom.series = 0) : pair z g ≫ (λ_ S).hom = g := by
  ext1
  change (Prog.pair z.hom g.hom ≫ (μIso _ S).hom) ≫ (((μIso _ S).inv ≫
      (εIso.inv ⊗ₘ 𝟙 S.toProg)) ≫ (λ_ S.toProg).hom) = g.hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, Prog.pair_comp_tensorHom, Category.comp_id]
  refine Prog.pair_comp_leftUnitor _ _ ?_
  show (z.hom ≫ Prog.wires Interface.emptyRelabelling.symm).series = 0
  rw [Prog.comp_wires_series, hz, map_zero]

/-- **A morphism into `R ⊗ S` with one output is the pairing of two morphisms with one output**
(Paper III at main c21fa109, Lemma 7.7 (1), LOG-093): read through the wires `μIso`, it is one in
Prog of the calculus (`CalculusCfg.exists_pair_eq_of_oneOutput`). -/
theorem exists_pair_eq_of_oneOutput {m : Q ⟶ R ⊗ S} (hm : CalculusCfg.OneOutput m.hom) :
    ∃ (f : Q ⟶ R) (g : Q ⟶ S), CalculusCfg.OneOutput f.hom ∧ CalculusCfg.OneOutput g.hom ∧
      pair f g = m := by
  obtain ⟨f, g, hf, hg, hfg⟩ := CalculusCfg.exists_pair_eq_of_oneOutput
    (CalculusCfg.oneOutput_comp hm (CalculusCfg.oneOutput_wires _) :
      CalculusCfg.OneOutput (m.hom ≫ (μIso R S).inv))
  refine ⟨InducedCategory.homMk f, InducedCategory.homMk g, hf, hg, ?_⟩
  ext1
  change Prog.pair f g ≫ (μIso R S).hom = m.hom
  rw [hfg, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end InterfaceProg

/-! ## `Kc` is cartesian -/

namespace OneOutputProg

open InterfaceProg

variable {Sym : Type u} [Infinite Sym]

/-- **The morphism to `I` in `Kc`**: the empty series `0` (`InterfaceProg.zeroTest`), which has
one output. -/
noncomputable def toUnitHom (X : OneOutputProg Sym) : X ⟶ 𝟙_ (OneOutputProg Sym) :=
  ⟨zeroTest X.obj, CalculusCfg.oneOutput_of_series_eq_zero (zeroTest_hom_series X.obj)⟩

/-- **Every morphism to `I` in `Kc` is the empty series** (Paper III at main c21fa109, after
Lemma 7.7: "A morphism into `I` with one output has no clause"). -/
theorem eq_toUnitHom {X : OneOutputProg Sym} (t : X ⟶ 𝟙_ (OneOutputProg Sym)) :
    t = toUnitHom X := by
  ext1
  ext1
  ext1
  exact (CalculusCfg.series_eq_zero_of_oneOutput (hS := isEmpty_ports_unit) t.property).trans
    (zeroTest_hom_series X.obj).symm

/-- **The pairing of `Kc`**: the pairing `f + g` of `Prog`, which has one output. -/
noncomputable def lift {T X Y : OneOutputProg Sym} (f : T ⟶ X) (g : T ⟶ Y) : T ⟶ X ⊗ Y :=
  ⟨InterfaceProg.pair f.hom g.hom, CalculusCfg.oneOutput_comp
    (CalculusCfg.oneOutput_pair f.property g.property) (CalculusCfg.oneOutput_wires _)⟩

/-- The pairing of `Kc` is that of `Prog`. -/
theorem lift_hom {T X Y : OneOutputProg Sym} (f : T ⟶ X) (g : T ⟶ Y) :
    (lift f g).hom = InterfaceProg.pair f.hom g.hom :=
  rfl

/-- The pairing followed by the first projection is the first morphism. -/
theorem lift_fst {T X Y : OneOutputProg Sym} (f : T ⟶ X) (g : T ⟶ Y) :
    lift f g ≫ (X ◁ toUnitHom Y ≫ (ρ_ X).hom) = f := by
  ext1
  change InterfaceProg.pair f.hom g.hom ≫ (X.obj ◁ zeroTest Y.obj ≫ (ρ_ X.obj).hom) = f.hom
  rw [← Category.assoc, pair_comp_whiskerLeft]
  exact pair_comp_rightUnitor _ _ (CalculusCfg.series_eq_zero_of_oneOutput
    (hS := isEmpty_ports_unit) (CalculusCfg.oneOutput_comp g.property (toUnitHom Y).property))

/-- The pairing followed by the second projection is the second morphism. -/
theorem lift_snd {T X Y : OneOutputProg Sym} (f : T ⟶ X) (g : T ⟶ Y) :
    lift f g ≫ (toUnitHom X ▷ Y ≫ (λ_ Y).hom) = g := by
  ext1
  change InterfaceProg.pair f.hom g.hom ≫ (zeroTest X.obj ▷ Y.obj ≫ (λ_ Y.obj).hom) = g.hom
  rw [← Category.assoc, pair_comp_whiskerRight]
  exact pair_comp_leftUnitor _ _ (CalculusCfg.series_eq_zero_of_oneOutput
    (hS := isEmpty_ports_unit) (CalculusCfg.oneOutput_comp f.property (toUnitHom X).property))

/-- **Every morphism of `Kc` into `X ⊗ Y` is a pairing** (Paper III at main c21fa109, Lemma 7.7
(1), LOG-093): it has one output, so its clauses split by where their output lies. -/
theorem exists_lift_eq {T X Y : OneOutputProg Sym} (m : T ⟶ X ⊗ Y) :
    ∃ (f : T ⟶ X) (g : T ⟶ Y), lift f g = m := by
  obtain ⟨f, g, hf, hg, hfg⟩ := InterfaceProg.exists_pair_eq_of_oneOutput (m := m.hom) m.property
  exact ⟨⟨f, hf⟩, ⟨g, hg⟩, WideSubcategory.hom_ext _ hfg⟩

/-- **`Kc` is cartesian** (Paper III at main c21fa109, Lemma 7.7 (1), LOG-093), with the
symmetric monoidal structure of `Prog`, restricted to `Kc`: `I` is terminal, with the empty
series as the morphism to it (`toUnitHom`), and `R ⊗ S` is a product of `R` and `S`, with the
pairing `f + g` (`lift`). -/
noncomputable instance cartesianMonoidalCategory :
    CartesianMonoidalCategory (OneOutputProg Sym) where
  toMonoidalCategory := inferInstance
  isTerminalTensorUnit := IsTerminal.ofUniqueHom toUnitHom fun _ t => eq_toUnitHom t
  fst X Y := X ◁ toUnitHom Y ≫ (ρ_ X).hom
  snd X Y := toUnitHom X ▷ Y ≫ (λ_ Y).hom
  fst_def _ _ := rfl
  snd_def _ _ := rfl
  tensorProductIsBinaryProduct _ _ :=
    BinaryFan.IsLimit.mk _ lift lift_fst lift_snd fun f g m h₁ h₂ => by
      obtain ⟨a, b, rfl⟩ := exists_lift_eq m
      have ha : a = f := (lift_fst a b).symm.trans h₁
      have hb : b = g := (lift_snd a b).symm.trans h₂
      rw [ha, hb]

/-- **The pairing of `Kc`, as a cartesian category, is `f + g`** (`lift`). -/
theorem cartesianLift_eq {T X Y : OneOutputProg Sym} (f : T ⟶ X) (g : T ⟶ Y) :
    CartesianMonoidalCategory.lift f g = lift f g :=
  rfl

/-- **The first projection of `Kc` is made of wires** (Paper III at main c21fa109, Lemma 7.7
(1), LOG-093): in Prog of the calculus, after the wires `μIso`, it is the identity of `X` placed
on its copy in `X ⊗ Y` (`Prog.fstWires`). -/
theorem fst_hom_hom (X Y : OneOutputProg Sym) :
    (CartesianMonoidalCategory.fst X Y).hom.hom =
      (μIso X.obj Y.obj).inv ≫ Prog.fstWires X.obj.toProg Y.obj.toProg := by
  have h0 : ((zeroTest Y.obj).hom ≫ (εIso (Sym := Sym)).inv).series = 0 := by
    show ((zeroTest Y.obj).hom ≫ Prog.wires Interface.emptyRelabelling.symm).series = 0
    rw [Prog.comp_wires_series, zeroTest_hom_series, map_zero]
  change ((μIso X.obj Y.obj).inv ≫ (X.obj.toProg ◁ (zeroTest Y.obj).hom) ≫
      (μIso X.obj _).hom) ≫ (((μIso X.obj _).inv ≫ (X.obj.toProg ◁ εIso.inv)) ≫
        (ρ_ X.obj.toProg).hom) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg ((μIso X.obj Y.obj).inv ≫ ·)
    ((MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm.trans
      (Prog.whiskerLeft_comp_rightUnitor _ h0))

/-- **The second projection of `Kc` is made of wires** (Paper III at main c21fa109, Lemma 7.7
(1), LOG-093): in Prog of the calculus, after the wires `μIso`, it is the identity of `Y` placed
on its copy in `X ⊗ Y` (`Prog.sndWires`). -/
theorem snd_hom_hom (X Y : OneOutputProg Sym) :
    (CartesianMonoidalCategory.snd X Y).hom.hom =
      (μIso X.obj Y.obj).inv ≫ Prog.sndWires X.obj.toProg Y.obj.toProg := by
  have h0 : ((zeroTest X.obj).hom ≫ (εIso (Sym := Sym)).inv).series = 0 := by
    show ((zeroTest X.obj).hom ≫ Prog.wires Interface.emptyRelabelling.symm).series = 0
    rw [Prog.comp_wires_series, zeroTest_hom_series, map_zero]
  change ((μIso X.obj Y.obj).inv ≫ ((zeroTest X.obj).hom ▷ Y.obj.toProg) ≫
      (μIso _ Y.obj).hom) ≫ (((μIso _ Y.obj).inv ≫ (εIso.inv ▷ Y.obj.toProg)) ≫
        (λ_ Y.obj.toProg).hom) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg ((μIso X.obj Y.obj).inv ≫ ·)
    ((MonoidalCategory.comp_whiskerRight_assoc _ _ _ _).symm.trans
      (Prog.whiskerRight_comp_leftUnitor _ h0))

/-- **The symmetry of `Kc` is its cartesian symmetry** (Paper III at main c21fa109, Lemma 7.7
(1), LOG-093: "Its cartesian structure is the symmetric monoidal structure of `Prog`, restricted
to `Kc`"): the symmetry of `Prog`, restricted to `Kc`, is the pairing of the two projections. -/
theorem braiding_hom_eq (X Y : OneOutputProg Sym) :
    (β_ X Y).hom = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd X Y)
      (CartesianMonoidalCategory.fst X Y) :=
  CartesianMonoidalCategory.lift_snd_fst.symm

/-- **The diagonal of `Kc`** (Paper III at main c21fa109, after Lemma 7.7): the pairing of the
identity of `X` with itself, whose series is the sum of the wires to the two copies of `X`. -/
theorem diag_hom (X : OneOutputProg Sym) :
    (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)).hom = InterfaceProg.pair (𝟙 X.obj) (𝟙 X.obj) :=
  rfl

/-- **The terminal object of `Kar(Kc)` is `(I, 0)`** (Paper III at main c21fa109, Lemma 7.7 (2),
LOG-093): the unit of the envelope, whose idempotent, the identity of `I`, is the empty
series. -/
theorem karoubi_tensorUnit_p :
    (𝟙_ (Karoubi (OneOutputProg Sym))).p = toUnitHom (𝟙_ (OneOutputProg Sym)) :=
  eq_toUnitHom _

/-- **The symmetry of `Kar(Kc)` is its cartesian symmetry** (Paper III at main c21fa109, Lemma
7.7 (2), LOG-093): the symmetry of the envelope, which comes from that of `Kc`
(`KaroubiMonoidal.braidedCategory`), is the pairing of the two projections. -/
theorem karoubi_braiding_hom_eq (P Q : Karoubi (OneOutputProg Sym)) :
    (β_ P Q).hom = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd P Q)
      (CartesianMonoidalCategory.fst P Q) :=
  CartesianMonoidalCategory.lift_snd_fst.symm

/-- **The inclusion `J : Kar(Kc) → Kar(Prog)` sends the symmetry to the symmetry** (Paper III at
main c21fa109, Lemma 7.7 (2), LOG-093): with the identities as structure maps
(`KaroubiCartesian.karoubiInclusion_ε`, `KaroubiCartesian.karoubiInclusion_μ`), `J` is strict
symmetric monoidal. -/
theorem karoubiInclusion_map_braiding (P Q : Karoubi (OneOutputProg Sym)) :
    (KaroubiCartesian.karoubiInclusion (oneOutputHoms (Sym := Sym))).map (β_ P Q).hom =
      (β_ ((KaroubiCartesian.karoubiInclusion (oneOutputHoms (Sym := Sym))).obj P)
        ((KaroubiCartesian.karoubiInclusion (oneOutputHoms (Sym := Sym))).obj Q)).hom :=
  rfl

end OneOutputProg

end Contraction.AtOne
