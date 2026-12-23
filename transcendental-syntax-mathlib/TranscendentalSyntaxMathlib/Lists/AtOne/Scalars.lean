import TranscendentalSyntaxMathlib.Lists.AtOne.Parts

/-!
# Scalars at 1

Paper III at 964c2c6a, Lemma 2.13 (LOG-013), items 1 to 4, read on series at 1, with the
composition `g ∘ f := (f + g)_S` of `Prog` (Definition 2.7 (LOG-007)). A *scalar* is a series
without literals (`Series.IsScalar`).

* **Item 1** (`Series.add_eq_zero_iff`, `Series.IsScalar.add`, `Series.isScalar_zero`,
  `Series.emptyConfiguration_ne_zero`): the scalars form a commutative monoid under the sum, with
  the empty series `0`; it is zero-sum-free, for all series, and nontrivial, as the empty
  configuration with weight `1` is a scalar other than `0`.
* **Item 2** (`Series.add_infinity`): the scalar `s_∞` (`Series.infinity`), with the weight `∞`
  at every configuration without literals, is absorbing: `s + s_∞ = s_∞` for every scalar `s`.
* **Item 3** (`Series.execution_add_scalar`, `Series.compose_add_scalar_left`,
  `Series.compose_add_scalar_right`): scalars pass through execution, so
  `g ∘ (f + s) = (g ∘ f) + s = (g + s) ∘ f`. This is inert parts (`Series.execution_add_inert`).
* **Item 4, the vacuum** (`Series.execution_eq_literalFree`): when the literals of `x` all have
  their symbols in `R`, with one sign for each symbol, `x_R` is the literal-free part of `x`
  (`Series.literalFree`). On an interface (`Series.execution_eq_literalFree_of_liesOn`): a
  morphism `x ∈ Prog(R, I)` lies on `R*`, so `x ∘ 0 = lfree(x)`, and `0 ∘ u = lfree(u)`. Two literals with one symbol and one sign are not complementary, so no
  admissible interaction has a link, and an accepted one is a single instance of a list without
  literals on `R` (`Programme.execution_of_links_eq_nil`, which also gives `σ_∅ = σ`).

Item 5, `dim R = ∞ · [ ]`, is not formalised here.

Core declarations used: `TranscendentalSyntax.Programme.single`,
`TranscendentalSyntax.Programme.eq_of_reaches`,
`TranscendentalSyntax.Programme.eq_of_isomorphic_single`, `Interaction.item_eq_some`,
`Interaction.literal_eq_some`, `Literal.Complementary`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax
open scoped ENNReal

universe u v

/-! ## Executions without links -/

section NoLinks

variable {Symbol : Type v} {I : Type u}

/-- A connected interaction without links is a single instance. -/
theorem eq_single_of_links_eq_nil {P : I → Clause Symbol} {A : Symbol → Prop}
    {δ : Interaction I} (h : δ.Admissible P A) (hl : δ.links = []) :
    ∃ i, δ = TranscendentalSyntax.Programme.single i := by
  obtain ⟨insts, links⟩ := δ
  simp only at hl
  subst hl
  cases insts with
  | nil => exact absurd rfl h.nonempty
  | cons i rest =>
    cases rest with
    | nil => exact ⟨i, rfl⟩
    | cons j rest =>
      exfalso
      have h1 := TranscendentalSyntax.Programme.eq_of_reaches rfl (h.connected 1 (by simp))
      exact absurd h1 Nat.one_ne_zero

/-- Under closure, a single instance is accepted on `R` exactly when its list has no literal on
`R`. -/
theorem accepted_single_iff {P : I → Clause Symbol} {R : Set Symbol} (i : I) :
    (TranscendentalSyntax.Programme.single i).Accepted P (· ∈ R) .closed ↔ ListFree R (P i) := by
  constructor
  · intro h x hx hR
    cases x with
    | term t => exact hR
    | literal a =>
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
      have hlit : (TranscendentalSyntax.Programme.single i).literal P ⟨0, k⟩ = some a := by
        refine Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨i, rfl, ?_⟩)
        rw [List.getElem?_eq_getElem hk, hkx]
      exact absurd (h.complete ⟨0, k⟩ a hlit hR) (by simp [TranscendentalSyntax.Programme.single,
        TranscendentalSyntax.Interaction.endpoints])
  · intro hfree
    refine ⟨{ nonempty := List.cons_ne_nil _ _
              complementary := fun _ hl => absurd hl List.not_mem_nil
              disjoint := List.nodup_nil
              connected := fun n hn => by
                have : n = 0 := by simpa [TranscendentalSyntax.Programme.single] using hn
                rw [this]
                exact Interaction.Reaches.refl 0 },
      ⟨Term.var, fun _ he => absurd he List.not_mem_nil⟩, fun o a ha hR => ?_⟩
    obtain ⟨j, hj, hk⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
    have hji : j = i := by
      have : o.inst < 1 := by
        have := (List.getElem?_eq_some_iff.1 hj).1
        simpa [TranscendentalSyntax.Programme.single] using this
      have h0 : o.inst = 0 := by omega
      rw [h0] at hj
      simpa [TranscendentalSyntax.Programme.single] using hj.symm
    subst hji
    exact absurd hR (hfree _ (List.mem_of_getElem? hk))

end NoLinks

namespace Programme

variable {Symbol : Type v} [DecidableEq Symbol] {I : Type u}

/-- **Executions without links.** When no admissible interaction on `R` has a link, the
execution on `R` keeps the lists without literals on `R`, with their weights. -/
theorem execution_of_links_eq_nil {P : Programme Symbol I} {R : Set Symbol}
    (hl : ∀ δ : Interaction I, δ.Admissible P.clause (· ∈ R) → δ.links = [])
    (D : Configuration Symbol) :
    P.execution R D = ∑' i : {i // ListFree R (P.clause i) ∧ Configuration.mk (P.clause i) = D},
      P.weight i := by
  let g : {i // ListFree R (P.clause i)} → Execution P.clause (· ∈ R) .closed :=
    fun i => Execution.mk P.clause _ .closed (TranscendentalSyntax.Programme.single i.1)
      ((accepted_single_iff i.1).2 i.2)
  have hg : Function.Bijective g := by
    refine ⟨fun i j hij => Subtype.ext (TranscendentalSyntax.Programme.eq_of_isomorphic_single
      ((Execution.mk_eq_mk_iff _ _).1 hij)), fun κ => ?_⟩
    induction κ using Quotient.inductionOn with
    | h δ =>
      obtain ⟨i, hi⟩ := eq_single_of_links_eq_nil δ.2.admissible (hl δ.1 δ.2.admissible)
      have hδ : (TranscendentalSyntax.Programme.single i).Accepted P.clause (· ∈ R) .closed :=
        hi ▸ δ.2
      refine ⟨⟨i, (accepted_single_iff i).1 hδ⟩, Quotient.sound ?_⟩
      show Interaction.Isomorphic (TranscendentalSyntax.Programme.single i) δ.1
      rw [hi]
      exact Interaction.Isomorphic.refl _
  have hres : ∀ i, P.residual R (g i) = Configuration.mk (P.clause i.1) :=
    fun i => (residual_mk ((accepted_single_iff i.1).2 i.2)).trans
      (mk_eq_mk_of_clauseVariant (resolvent_single_variant P.clause i.1).symm)
  have hwt : ∀ i, P.classWeight R (g i) = P.weight i.1 :=
    fun i => (classWeight_mk ((accepted_single_iff i.1).2 i.2)).trans
      (groupoidWeight_single P.weight i.1)
  let e := (Equiv.ofBijective g hg).subtypeEquiv
    (p := fun i => Configuration.mk (P.clause i.1) = D) (q := fun κ => P.residual R κ = D)
    fun i => by rw [Equiv.ofBijective_apply, hres]
  let e' : {i : {i // ListFree R (P.clause i)} // Configuration.mk (P.clause i.1) = D} ≃
      {i // ListFree R (P.clause i) ∧ Configuration.mk (P.clause i) = D} :=
    ⟨fun i => ⟨i.1.1, i.1.2, i.2⟩, fun i => ⟨⟨i.1, i.2.1⟩, i.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  calc P.execution R D
      = ∑' κ : {κ // P.residual R κ = D}, P.classWeight R κ := rfl
    _ = ∑' i : {i : {i // ListFree R (P.clause i)} // Configuration.mk (P.clause i.1) = D},
          P.classWeight R (e i) :=
        (e.tsum_eq fun κ => P.classWeight R κ.1).symm
    _ = ∑' i : {i : {i // ListFree R (P.clause i)} // Configuration.mk (P.clause i.1) = D},
          P.weight i.1.1 :=
        tsum_congr fun i => hwt i.1
    _ = _ := e'.tsum_eq fun i => P.weight i.1

end Programme

/-! ## The scalars -/

namespace Series

variable {Symbol : Type u}

/-- The series with the weight `w` at the configuration `E` and `0` elsewhere. -/
noncomputable def single (E : Configuration Symbol) (w : ℝ≥0∞) : Series Symbol := by
  classical exact fun D => if D = E then w else 0

/-- The empty configuration `[ ]`, with the weight `1`. -/
noncomputable def emptyConfiguration : Series Symbol :=
  single 1 1

/-- The *literal-free part* `lfree(σ)`: the clauses of `σ` without literals, with their
weights. -/
noncomputable def literalFree (σ : Series Symbol) : Series Symbol := by
  classical exact fun E => if E.Free Set.univ then σ E else 0

/-- The scalar `s_∞`, with the weight `∞` at every configuration without literals. -/
noncomputable def infinity : Series Symbol := by
  classical exact fun E => if E.Free Set.univ then ∞ else 0

theorem isScalar_iff {σ : Series Symbol} : σ.IsScalar ↔ ∀ E, σ E ≠ 0 → E.Free Set.univ :=
  Iff.rfl

theorem isScalar_zero : (0 : Series Symbol).IsScalar :=
  fun _ h => absurd rfl h

theorem IsScalar.add {s t : Series Symbol} (hs : s.IsScalar) (ht : t.IsScalar) :
    (s + t).IsScalar :=
  NoLiteralOn.add hs ht

/-- **Zero-sum-free** (Paper III at 964c2c6a, Lemma 2.13 (LOG-013), item 1): a sum of series is
empty only if both are. -/
theorem add_eq_zero_iff {σ τ : Series Symbol} : σ + τ = 0 ↔ σ = 0 ∧ τ = 0 := by
  constructor
  · intro h
    refine ⟨funext fun E => ?_, funext fun E => ?_⟩
    · exact (add_eq_zero.1 (congrFun h E)).1
    · exact (add_eq_zero.1 (congrFun h E)).2
  · rintro ⟨rfl, rfl⟩
    exact add_zero 0

theorem emptyConfiguration_isScalar : (emptyConfiguration : Series Symbol).IsScalar := by
  intro E hE
  classical
  by_cases h : E = 1
  · rw [h]
    exact Configuration.free_one _
  · exact absurd (by simp [emptyConfiguration, single, h]) hE

/-- **Nontrivial** (Paper III at 964c2c6a, Lemma 2.13 (LOG-013), item 1): `[ ] ≠ 0`. -/
theorem emptyConfiguration_ne_zero : (emptyConfiguration : Series Symbol) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [emptyConfiguration, single] at this

theorem infinity_isScalar : (infinity : Series Symbol).IsScalar := by
  intro E hE
  classical
  by_contra h
  exact hE (by simp [infinity, h])

/-- **`s_∞` is absorbing** (Paper III at 964c2c6a, Lemma 2.13 (LOG-013), item 2):
`s + s_∞ = s_∞` for every scalar `s`. -/
theorem add_infinity {s : Series Symbol} (hs : s.IsScalar) : s + infinity = infinity := by
  classical
  funext E
  simp only [Pi.add_apply, infinity]
  by_cases h : E.Free Set.univ
  · simp [h]
  · have : s E = 0 := by
      by_contra hE
      exact h (hs E hE)
    simp [h, this]

variable [DecidableEq Symbol]

/-- **Scalars pass through execution**: `(σ + s)_S = σ_S + s` for a scalar `s`. -/
theorem execution_add_scalar (σ : Series Symbol) {s : Series Symbol} (hs : s.IsScalar)
    (S : Set Symbol) : (σ + s).execution S = σ.execution S + s :=
  execution_add_inert σ s (hs.noLiteralOn S)

/-- **The action commutes with composition, on the left** (Paper III at 964c2c6a, Lemma 2.13
(LOG-013), item 3): `g ∘ (f + s) = (g ∘ f) + s`, with `g ∘ f := (f + g)_S`. -/
theorem compose_add_scalar_left (f g : Series Symbol) {s : Series Symbol} (hs : s.IsScalar)
    (S : Set Symbol) : (f + s + g).execution S = (f + g).execution S + s := by
  rw [add_right_comm, execution_add_scalar _ hs]

/-- **The action commutes with composition, on the right** (Paper III at 964c2c6a, Lemma 2.13
(LOG-013), item 3): `(g + s) ∘ f = (g ∘ f) + s`. -/
theorem compose_add_scalar_right (f g : Series Symbol) {s : Series Symbol} (hs : s.IsScalar)
    (S : Set Symbol) : (f + (g + s)).execution S = (f + g).execution S + s := by
  rw [← add_assoc, execution_add_scalar _ hs]

/-- **The vacuum** (Paper III at 964c2c6a, Lemma 2.13 (LOG-013), item 4). When every literal of
`x` has its symbol in `R`, and two literals of `x` with one symbol have one sign, `x_R` is the
literal-free part of `x`. For `x ∈ Prog(R, I)`, which lies on `R*`, this is
`x ∘ 0 = (0 + x)_R = lfree(x)`, and in the same way `0 ∘ u = lfree(u)`. -/
theorem execution_eq_literalFree {x : Series Symbol} {R : Set Symbol}
    (hR : ∀ E, x E ≠ 0 → ∀ p ∈ E.heads, p.2 ∈ R)
    (hsign : ∀ E E', x E ≠ 0 → x E' ≠ 0 → ∀ p ∈ E.heads, ∀ p' ∈ E'.heads, p.2 = p'.2 →
      p.1 = p'.1) :
    x.execution R = literalFree x := by
  classical
  funext D
  rw [← x.execution_eq_clauseProgramme]
  have hheads : ∀ (E : {E : Configuration Symbol // x E ≠ 0}) (a : Literal Symbol),
      Item.literal a ∈ x.clauseProgramme.clause E → (a.sign, a.symbol) ∈ E.1.heads := by
    intro E a ha
    rw [← Configuration.mk_out E.1, Configuration.heads_mk]
    exact ⟨_, ha, rfl⟩
  have hl : ∀ δ : Interaction {E : Configuration Symbol // x E ≠ 0},
      δ.Admissible x.clauseProgramme.clause (· ∈ R) → δ.links = [] := by
    intro δ hδ
    cases hlinks : δ.links with
    | nil => rfl
    | cons l ls =>
      exfalso
      obtain ⟨a, b, ha, hb, -, hab⟩ :=
        hδ.complementary l (by rw [hlinks]; exact List.mem_cons_self ..)
      obtain ⟨i, -, hi⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 ha)
      obtain ⟨j, -, hj⟩ := Interaction.item_eq_some.1 (Interaction.literal_eq_some.1 hb)
      exact hab.1 (hsign i.1 j.1 i.2 j.2 _ (hheads i a (List.mem_of_getElem? hi)) _
        (hheads j b (List.mem_of_getElem? hj)) hab.2.1)
  rw [Programme.execution_of_links_eq_nil hl D]
  -- a list of `x` has no literal on `R` exactly when it has no literal at all
  have hfree : ∀ E : {E : Configuration Symbol // x E ≠ 0},
      ListFree R (x.clauseProgramme.clause E) ↔ E.1.Free Set.univ := by
    intro E
    rw [← Configuration.free_mk, show Configuration.mk (x.clauseProgramme.clause E) = E.1 from
      Configuration.mk_out E.1, Configuration.free_iff_heads, Configuration.free_iff_heads]
    exact ⟨fun h p hp _ => h p hp (hR E.1 E.2 p hp), fun h p hp _ => h p hp (Set.mem_univ _)⟩
  simp only [literalFree]
  by_cases hD : x D = 0
  · rw [hD, ite_self]
    refine tsum_eq_zero_iff.2 fun i => ?_
    have : i.1.1 = D := (Configuration.mk_out i.1.1).symm.trans i.2.2
    exact absurd (this ▸ i.1.2) (not_not.2 hD)
  · by_cases hDf : D.Free Set.univ
    · simp only [hDf, ↓reduceIte]
      let i₀ : {i : {E : Configuration Symbol // x E ≠ 0} //
          ListFree R (x.clauseProgramme.clause i) ∧
            Configuration.mk (x.clauseProgramme.clause i) = D} :=
        ⟨⟨D, hD⟩, (hfree ⟨D, hD⟩).2 hDf, Configuration.mk_out D⟩
      rw [tsum_eq_single i₀ fun i hi => (hi (Subtype.ext (Subtype.ext
        ((Configuration.mk_out i.1.1).symm.trans i.2.2)))).elim]
      rfl
    · simp only [hDf, ↓reduceIte]
      refine tsum_eq_zero_iff.2 fun i => absurd ((hfree i.1).1 i.2.1) ?_
      rw [show i.1.1 = D from (Configuration.mk_out i.1.1).symm.trans i.2.2]
      exact hDf

/-- A set of heads gives *one sign to each symbol*, as an interface of `Prog` does. -/
def OneSignEach (H : Set (Sign × Symbol)) : Prop :=
  ∀ p ∈ H, ∀ p' ∈ H, p.2 = p'.2 → p.1 = p'.1

/-- **The vacuum, on an interface** (Paper III at 964c2c6a, Lemma 2.13 (LOG-013), item 4): a
series that lies on an interface `H`, a set of heads with one sign for each symbol, executes on
the symbols of `H` to its literal-free part. A morphism `x ∈ Prog(R, I)` lies on `R*`, so
`x ∘ 0 = (0 + x)_R = lfree(x)`; a morphism `u ∈ Prog(I, R)` lies on `R`, so
`0 ∘ u = (u + 0)_R = lfree(u)`. -/
theorem execution_eq_literalFree_of_liesOn {x : Series Symbol} {H : Set (Sign × Symbol)}
    (hx : x.LiesOn H) (hH : OneSignEach H) :
    x.execution (Prod.snd '' H) = literalFree x :=
  execution_eq_literalFree (fun E hE p hp => ⟨p, hx E hE hp, rfl⟩)
    fun E E' hE hE' p hp p' hp' h => hH p (hx E hE hp) p' (hx E' hE' hp') h

end Series

end Contraction.AtOne
