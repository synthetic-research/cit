import TranscendentalSyntaxMathlib.Connections.FiveFoci
import TranscendentalSyntaxMathlib.Connections.RootsTest

/-!
# The focus `F_rec`: the roots recorded inside `Prog`

The research record of Eng and Seiller's roots test `⊥^rts` shows that the test, which no focus
gives (Paper III (Logic) at main 1bc4e5e9, Section 3.3, after Lemma 3.5, LOG-018), is given by a
focus once the roots are recorded inside the series. This module formalises that on the scalars
of Paper III's series, as `Connections/FiveFoci.lean` does for the five foci: Theorem C(2) to (4),
being placed in Paper III Section 3.3, and Proposition F, being placed in Section 3.4 with
Proposition 3.12 (LOG-025) and Table 1.

**Records** (`Weights.Recording`). The scalars are `W → ℝ≥0∞`, with `W` read as the configurations
without literals. A record is a configuration without literals and without the record symbol `⋆`;
by Theorem C(1), which is the case without literals of Paper II (Algebra) at main 1bc4e5e9,
Proposition 2.8 (ALG-009), the records are the free commutative monoid on the connected ones. So a
record is taken here as a multiset `K` of connected configurations, its components, and `conf K` is
the configuration that is their product, with `conf 0 = [ ]`. A connected configuration
`c = [t₁, …, tₙ]` has the *record clause* `c^⋆ = [⋆(t₁), …, ⋆(tₙ)]`. The data asks that `conf`
and `c ↦ c^⋆` be injective and that no record be a record clause: records do not contain `⋆`,
record clauses do.

* **Theorem C(2)** (`Weights.Recording.scalar`, `Weights.Recording.scalar_injective`):
  `rec(K) := Σ_c m_c(K) δ_{c^⋆}`, where `m_c(K)` is the multiplicity of `c` in `K`, is an
  injective monoid map from the records under the product to the scalars under the sum. Its
  weights are natural numbers (`Weights.Recording.scalar_apply_recordClause`).
* **The records split off** (`Weights.Recording.add_record_inj`): `s + rec(K) = s' + rec(K')` for
  scalars without record clauses forces `s = s'` and `K = K'`.
* **The focus `F_rec`** (`Weights.recFocus`) accepts the scalars `δ_K + rec(K)`.
* **Theorem C(4) on the weights** (`Weights.recFocus_add_scalar_iff`): for a scalar `s` without
  record clauses, `F_rec(s + rec(K))` holds exactly when `s = δ_K`.
* **Proposition F** (`Weights.recFocus_empty`, `Weights.not_recFocus_zero`,
  `Weights.not_recFocus_top`, `Weights.absorbed_recFocus`, `Weights.not_isBounded_recFocus`,
  `Weights.recFocus_classes`): `F_rec` accepts `[ ]` and rejects `ζ` and `s_∞`; it absorbs only
  `ζ`, since `F_rec(s)` and `F_rec(s + c)` force `c = ζ` as weights are nonnegative; it is not
  bounded (Definition 3.11, LOG-024). So it lies in the third class of Proposition 3.12(3)
  (LOG-025), with `F_+` and `F_pow`.

**For `Prog`.** Over a model of the rules of execution with an additive equivalence `φ` from the
series over no symbols to `W → ℝ≥0∞`, the records go to the scalars of `Prog` through `φ`
(`Prog.recOf`), and `E(f, K) = f + rec(K)` is the functor `Prog.recording` of
`Connections/RecordedProg.lean`.
* **Theorem C(3) on scalars** (`Prog.recording_map_injective_scalar`): `E` is injective on the
  scalars of `Prog^rt` whose series have no record clause.
* **Theorem C(4) on scalars** (`Prog.focusOf_recording_iff`): for such a scalar `(s, K)` of
  `Prog^rt`, `F_rec(E(s, K))` holds exactly when `s = δ_K`, which is the focus `F_rts` of
  `Prog^rt` (`RootsData.canonical`).
* **Theorem C(4)** (`Prog.orth_iff_recFocus`): for roots data on `Prog` whose `δ_K` is the scalar
  of weight `1` at `K`, a point `u` and a test `x` whose outcome has no record clause satisfy
  `u ⊥^rts x` exactly when `F_rec` accepts `x̂ ∘ û`, where `û = u + rec(ρ(u))`.
* **Proposition F for `Prog`** (`Prog.absorbed_recFocus`, `Prog.recFocus_empty_closed`,
  `Prog.recFocus_union_not_closed`): the focus `F_rec` on `Prog` absorbs only `ζ`; `false` is
  closed on the points and the tests of every interface and `(I, false, false)` is an interval
  type and not a tight one (Proposition 3.14(1), LOG-027, and Example 4.4, LOG-031); `{ζ} ∪ q`
  has the closure `true` and is not closed, and the inclusion of the interval types into the
  compatible types has no adjoint (Proposition 3.14(3) and Theorem 4.7(3)(a), LOG-034).

Not formalised here: Theorem C(1), the freeness of the configurations without literals (Paper II
Proposition 2.8, ALG-009), which is about configurations and is a hypothesis here (records are
multisets of components); that the
roots of genuine series and the outcomes of genuine pairs have no record clause, which holds as
genuine series do not use `⋆`; and faithfulness of `E` beyond scalars.

It uses `MonoidFocus`, `MonoidFocus.absorbed` and `MonoidFocus.IsAbsorbing` (`Types/`),
`Prog.focusOf`, `Prog.hom_ext`, `Prog.Hom.addScalar_series` and `ExecutionRules.relabel_congr`
(`ExecutionRules/`, `Connections/ProgTypes.lean`), `Weights.IsBounded`,
`Weights.not_isBounded_of_forall_nat`, `Weights.not_isAbsorbing_of_absorbed_eq`,
`Weights.eq_zero_of_add_eq_self`, `Weights.single_ne_top`, `Prog.absorbed_focusOf_eq_id_iff`,
`Prog.isClosed_empty_focusOf`, `Prog.isInterval_not_isTight_focusOf`,
`Prog.not_isClosed_union_focusOf` and `Prog.no_adjoint_focusOf`
(`Connections/FiveFoci.lean`), `RecordedProg`, `Prog.recScalar`, `Prog.recording` and
`Prog.scalarOf_series` (`Connections/RecordedProg.lean`), and `RootsData`
(`Connections/RootsTest.lean`); no declaration of the core.
-/

open scoped ENNReal

namespace Contraction.Logic

open CategoryTheory MonoidalCategory Set ExecutionRules
open Function (Embedding)

universe u v w w'

namespace Weights

/-- **Records** (Theorem C, being placed in Paper III (Logic) Section 3.3): a record is a multiset
of connected configurations without literals, its components (Theorem C(1)); `conf K` is the
configuration that is their product, an element of the configurations without literals `W`, and
`recordClause c` is the record clause `c^⋆ = [⋆(t₁), …, ⋆(tₙ)]` of `c = [t₁, …, tₙ]`. -/
structure Recording (W : Type w) (Conn : Type w') where
  /-- The configuration of a record, the product of its components. -/
  conf : Multiset Conn → W
  /-- The record clause `c^⋆` of a connected configuration `c`. -/
  recordClause : Conn → W
  /-- A configuration has one multiset of components. -/
  conf_injective : Function.Injective conf
  /-- `c^⋆` determines `c`. -/
  recordClause_injective : Function.Injective recordClause
  /-- A record has no `⋆`, and a record clause has. -/
  conf_ne_recordClause : ∀ K c, conf K ≠ recordClause c

namespace Recording

variable {W : Type w} {Conn : Type w'} [DecidableEq W] (ρ : Recording W Conn)

/-- **The scalar of a record** (Theorem C(2)): `rec(K) := Σ_c m_c(K) δ_{c^⋆}`, an additive map from
the records, multiplied as configurations, to the scalars. -/
noncomputable def scalar : Multiset Conn →+ (W → ℝ≥0∞) where
  toFun K := (K.map fun c => (Pi.single (ρ.recordClause c) 1 : W → ℝ≥0∞)).sum
  map_zero' := by simp
  map_add' K L := by simp only [Multiset.map_add, Multiset.sum_add]

theorem scalar_cons (c : Conn) (K : Multiset Conn) :
    ρ.scalar (c ::ₘ K) = Pi.single (ρ.recordClause c) 1 + ρ.scalar K := by
  change (Multiset.map (fun c => (Pi.single (ρ.recordClause c) 1 : W → ℝ≥0∞)) (c ::ₘ K)).sum =
    _ + (Multiset.map (fun c => (Pi.single (ρ.recordClause c) 1 : W → ℝ≥0∞)) K).sum
  rw [Multiset.map_cons, Multiset.sum_cons]

/-- The weight of `rec(K)` at `c^⋆` is the multiplicity of `c` in `K`. -/
theorem scalar_apply_recordClause [DecidableEq Conn] (K : Multiset Conn) (c : Conn) :
    ρ.scalar K (ρ.recordClause c) = K.count c := by
  induction K using Multiset.induction_on with
  | empty => simp
  | cons a K ih =>
    rw [scalar_cons, Pi.add_apply, ih]
    by_cases h : c = a
    · subst h
      rw [Pi.single_eq_same, Multiset.count_cons_self]
      push_cast
      ring
    · rw [Pi.single_eq_of_ne (fun h' => h (ρ.recordClause_injective h')),
        Multiset.count_cons_of_ne h, zero_add]

/-- `rec(K)` has weight `0` away from the record clauses. -/
theorem scalar_apply_of_forall_ne (K : Multiset Conn) {E : W} (hE : ∀ c, E ≠ ρ.recordClause c) :
    ρ.scalar K E = 0 := by
  induction K using Multiset.induction_on with
  | empty => simp
  | cons a K ih => rw [scalar_cons, Pi.add_apply, ih, Pi.single_eq_of_ne (hE a), add_zero]

theorem scalar_apply_conf (K L : Multiset Conn) : ρ.scalar K (ρ.conf L) = 0 :=
  ρ.scalar_apply_of_forall_ne K (ρ.conf_ne_recordClause L)

theorem scalar_ne_top (K : Multiset Conn) (E : W) : ρ.scalar K E ≠ ∞ := by
  induction K using Multiset.induction_on with
  | empty => simp
  | cons a K ih =>
    rw [scalar_cons, Pi.add_apply]
    exact ENNReal.add_ne_top.2 ⟨single_ne_top _ ENNReal.one_ne_top E, ih⟩

/-- **Theorem C(2)** (being placed in Paper III (Logic) Section 3.3): `rec` is injective, as the
weight of `rec(K)` at `c^⋆` is the multiplicity of `c` in `K`. -/
theorem scalar_injective : Function.Injective ρ.scalar := by
  classical
  intro K L h
  ext c
  have h' := congrFun h (ρ.recordClause c)
  rw [scalar_apply_recordClause, scalar_apply_recordClause] at h'
  exact_mod_cast h'

/-- **The records split off** (Theorem C(3), being placed in Paper III (Logic) Section 3.3, on
scalars): if `s + rec(K) = s' + rec(K')` and neither `s` nor `s'` has a record clause, then
`s = s'` and `K = K'`. -/
theorem add_record_inj {s s' : W → ℝ≥0∞} (hs : ∀ c, s (ρ.recordClause c) = 0)
    (hs' : ∀ c, s' (ρ.recordClause c) = 0) {K K' : Multiset Conn}
    (h : s + ρ.scalar K = s' + ρ.scalar K') : s = s' ∧ K = K' := by
  classical
  have hK : K = K' := by
    ext c
    have h' := congrFun h (ρ.recordClause c)
    rw [Pi.add_apply, Pi.add_apply, hs, hs', zero_add, zero_add, scalar_apply_recordClause,
      scalar_apply_recordClause] at h'
    exact_mod_cast h'
  subst hK
  exact ⟨funext fun E => (ENNReal.add_left_inj (ρ.scalar_ne_top K E)).1 (congrFun h E), rfl⟩

end Recording

variable {W : Type w} {Conn : Type w'} [DecidableEq W] (ρ : Recording W Conn)

/-- **The focus `F_rec`** (Theorem C, being placed in Paper III (Logic) Section 3.3, and
Proposition F, being placed in Section 3.4): it accepts the scalars `δ_K + rec(K)`, the record
`K` with weight `1` together with its record clauses. -/
def recFocus : MonoidFocus (W → ℝ≥0∞) := fun s => ∃ K, s = Pi.single (ρ.conf K) 1 + ρ.scalar K

/-- **Theorem C(4) on the weights** (being placed in Paper III (Logic) Section 3.3): for a scalar
`s` without record clauses, `F_rec(s + rec(K))` holds exactly when `s = δ_K`. -/
theorem recFocus_add_scalar_iff {s : W → ℝ≥0∞} (hs : ∀ c, s (ρ.recordClause c) = 0)
    (K : Multiset Conn) : recFocus ρ (s + ρ.scalar K) ↔ s = Pi.single (ρ.conf K) 1 := by
  refine ⟨fun ⟨L, hL⟩ => ?_, fun h => ⟨K, by rw [h]⟩⟩
  have hδ : ∀ c, (Pi.single (ρ.conf L) 1 : W → ℝ≥0∞) (ρ.recordClause c) = 0 := fun c =>
    Pi.single_eq_of_ne (ρ.conf_ne_recordClause L c).symm _
  obtain ⟨h1, h2⟩ := ρ.add_record_inj hs hδ hL
  rw [h1, h2]

/-- **Proposition F** (being placed in Paper III (Logic) Section 3.4): `F_rec` accepts `[ ]`. -/
theorem recFocus_empty : recFocus ρ (Pi.single (ρ.conf 0) 1) :=
  ⟨0, by rw [map_zero, add_zero]⟩

theorem apply_conf_of_eq {s : W → ℝ≥0∞} {K : Multiset Conn}
    (h : s = Pi.single (ρ.conf K) 1 + ρ.scalar K) : s (ρ.conf K) = 1 := by
  rw [h, Pi.add_apply, Pi.single_eq_same, ρ.scalar_apply_conf, add_zero]

/-- **Proposition F**: `F_rec` rejects `ζ`. -/
theorem not_recFocus_zero : ¬ recFocus ρ 0 := fun ⟨_, h⟩ =>
  zero_ne_one (apply_conf_of_eq ρ h)

/-- **Proposition F**: `F_rec` rejects `s_∞`. -/
theorem not_recFocus_top : ¬ recFocus ρ ⊤ := fun ⟨_, h⟩ =>
  ENNReal.top_ne_one (apply_conf_of_eq ρ h)

/-- **Proposition F** (being placed in Paper III (Logic) Section 3.4): `F_rec` absorbs only `ζ`.
If `F_rec` accepts `[ ] + c`, the accepted scalar has a positive weight at `[ ]`, so it is
`δ_[ ] + rec([ ]) = [ ]`, and `c = ζ`. -/
theorem absorbed_recFocus : (recFocus ρ).absorbed = {0} := by
  ext c
  refine ⟨fun hc => ?_, fun hc => (mem_singleton_iff.1 hc) ▸ zero_mem_absorbed _⟩
  obtain ⟨K, hK⟩ := hc _ (recFocus_empty ρ)
  have hK0 : K = 0 := by
    by_contra hne
    have h := congrFun hK (ρ.conf 0)
    rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, ρ.scalar_apply_conf,
      Pi.single_eq_of_ne (fun h => hne (ρ.conf_injective h).symm), add_zero] at h
    exact one_ne_zero (add_eq_zero.1 h).1
  subst hK0
  rw [map_zero, add_zero] at hK
  exact mem_singleton_iff.2 (eq_zero_of_add_eq_self (single_ne_top _ ENNReal.one_ne_top) hK)

/-- **Proposition F**: `F_rec` is not bounded (Definition 3.11, LOG-024): the record of `n` copies
of a connected configuration `c` has the weight `n` at `c^⋆`. -/
theorem not_isBounded_recFocus [Nonempty Conn] : ¬ IsBounded (recFocus ρ) := by
  classical
  obtain ⟨c⟩ := ‹Nonempty Conn›
  refine not_isBounded_of_forall_nat (ρ.recordClause c) fun n =>
    ⟨_, ⟨Multiset.replicate n c, rfl⟩, le_of_eq ?_⟩
  rw [Pi.add_apply, Pi.single_eq_of_ne (ρ.conf_ne_recordClause _ c).symm, zero_add,
    Recording.scalar_apply_recordClause, Multiset.count_replicate_self]

/-- **Proposition F** (being placed in Paper III (Logic) Section 3.4, with Proposition 3.12(3),
LOG-025, and Table 1): `F_rec` is neither bounded nor absorbing, the third class of
Proposition 3.12, with `F_+` and `F_pow`. -/
theorem recFocus_classes [Nonempty Conn] :
    ¬ IsBounded (recFocus ρ) ∧ ¬ (recFocus ρ).IsAbsorbing :=
  ⟨not_isBounded_recFocus ρ, not_isAbsorbing_of_absorbed_eq (absorbed_recFocus ρ)⟩

end Weights

/-! ### For `Prog` -/

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {W : Type w} {Conn : Type w'} [DecidableEq W]
variable (φ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) ≃+ (W → ℝ≥0∞))
variable (ρ : Weights.Recording W Conn)

/-- The records as a monoid map into the scalars of `Prog`, written multiplicatively, through
`φ`. -/
noncomputable def recOf :
    Multiplicative (Multiset Conn) →* Multiplicative (Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) :=
  AddMonoidHom.toMultiplicative (φ.symm.toAddMonoidHom.comp ρ.scalar)

theorem series_recScalar (K : Multiplicative (Multiset Conn)) :
    φ (Hom.series (recScalar (recOf φ ρ) K)) = ρ.scalar (Multiplicative.toAdd K) := by
  rw [recScalar, scalarOf_series]
  exact φ.apply_symm_apply _

/-- A relabelling of the series over no symbols is the identity. -/
theorem relabel_scalar (e : PEmpty.{u + 1} ⊕ PEmpty.{u + 1} ↪ PEmpty.{u + 1} ⊕ PEmpty.{u + 1})
    (σ : Series (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) : relabel e σ = σ :=
  (relabel_congr (e' := Embedding.refl _) (fun a => isEmptyElim a) σ).trans (relabel_refl σ)

/-- The weights of `E(s, K) = s + rec(K)` for a scalar `(s, K)` of `Prog^rt`. -/
theorem series_recording_map
    (z : 𝟙_ (RecordedProg Series (Multiplicative (Multiset Conn))) ⟶ 𝟙_ _) :
    φ (Hom.series ((recording (recOf φ ρ)).map z)) =
      φ (Hom.series z.1) + ρ.scalar (Multiplicative.toAdd (OneObject.toElem z.2)) := by
  rw [recording_map, Hom.addScalar_series, relabel_scalar, map_add, series_recScalar]

/-- **Theorem C(3) on scalars** (being placed in Paper III (Logic) Section 3.3): `E` is injective
on the scalars of `Prog^rt` whose series have no record clause. -/
theorem recording_map_injective_scalar
    {z z' : 𝟙_ (RecordedProg Series (Multiplicative (Multiset Conn))) ⟶ 𝟙_ _}
    (hz : ∀ c, φ (Hom.series z.1) (ρ.recordClause c) = 0)
    (hz' : ∀ c, φ (Hom.series z'.1) (ρ.recordClause c) = 0)
    (h : (recording (recOf φ ρ)).map z = (recording (recOf φ ρ)).map z') : z = z' := by
  have h' := congrArg (fun f => φ (Hom.series f)) h
  simp only [series_recording_map] at h'
  obtain ⟨h1, h2⟩ := ρ.add_record_inj hz hz' h'
  exact Prod.hom_ext (hom_ext (φ.injective h1))
    (OneObject.hom_ext (congrArg Multiplicative.ofAdd h2))

/-- **Theorem C(4) on scalars** (being placed in Paper III (Logic) Section 3.3): for a scalar
`(s, K)` of `Prog^rt` whose series has no record clause, `F_rec` accepts `E(s, K) = s + rec(K)`
exactly when `s = δ_K`, which is the focus `F_rts(s, K)` of `Prog^rt`. -/
theorem focusOf_recording_iff
    (z : 𝟙_ (RecordedProg Series (Multiplicative (Multiset Conn))) ⟶ 𝟙_ _)
    (hz : ∀ c, φ (Hom.series z.1) (ρ.recordClause c) = 0) :
    focusOf (Weights.recFocus ρ ∘ φ) ((recording (recOf φ ρ)).map z) ↔
      φ (Hom.series z.1) = Pi.single (ρ.conf (Multiplicative.toAdd (OneObject.toElem z.2))) 1 := by
  change Weights.recFocus ρ (φ (Hom.series ((recording (recOf φ ρ)).map z))) ↔ _
  rw [series_recording_map]
  exact Weights.recFocus_add_scalar_iff ρ hz _

/-- **Theorem C(4)** (being placed in Paper III (Logic) Section 3.3): let roots data on `Prog` have
`δ_K` the scalar with the weight `1` at the record `K`. A point `u` and a test `x` whose outcome
has no record clause satisfy `u ⊥^rts x` exactly when `F_rec` accepts `x̂ ∘ û`, where
`û = u + rec(ρ(u))` and `x̂ = x + rec(ρ(x))`. -/
theorem orth_iff_recFocus
    (r : RootsData (Prog Series) (𝟙_ (Prog Series)) (Multiplicative (Multiset Conn)))
    (hdelta : ∀ K, φ (Hom.series (r.delta K)) = Pi.single (ρ.conf (Multiplicative.toAdd K)) 1)
    {R : Prog Series} (u : 𝟙_ (Prog Series) ⟶ R) (x : R ⟶ 𝟙_ (Prog Series))
    (hux : ∀ c, φ (Hom.series (u ≫ x)) (ρ.recordClause c) = 0) :
    r.Orth u x ↔ focusOf (Weights.recFocus ρ ∘ φ)
      (u.addScalar (recScalar (recOf φ ρ) (r.roots u)) ≫
        x.addScalar (recScalar (recOf φ ρ) (r.roots x))) := by
  let M' := Multiplicative (Multiset Conn)
  let X₀ : RecordedProg Series M' := (𝟙_ (Prog Series), OneObject.star M')
  let X₁ : RecordedProg Series M' := (R, OneObject.star M')
  let u' : X₀ ⟶ X₁ := (u, OneObject.ofElem (r.roots u))
  let x' : X₁ ⟶ X₀ := (x, OneObject.ofElem (r.roots x))
  have hE : u.addScalar (recScalar (recOf φ ρ) (r.roots u)) ≫
      x.addScalar (recScalar (recOf φ ρ) (r.roots x)) = (recording (recOf φ ρ)).map (u' ≫ x') := by
    rw [Functor.map_comp]
    rfl
  rw [hE]
  refine Iff.trans ?_ (focusOf_recording_iff φ ρ (u' ≫ x') hux).symm
  change u ≫ x = r.delta (r.roots u * r.roots x) ↔
    φ (Hom.series (u ≫ x)) = Pi.single (ρ.conf (Multiplicative.toAdd (r.roots x * r.roots u))) 1
  rw [mul_comm (r.roots x), ← hdelta]
  exact ⟨fun h => by rw [h], fun h => hom_ext (φ.injective h)⟩

/-- **Proposition F for `Prog`** (being placed in Paper III (Logic) Section 3.4): the focus
`F_rec` on the scalars of `Prog` absorbs only `ζ`. -/
theorem absorbed_recFocus : (focusOf (Weights.recFocus ρ ∘ φ)).absorbed = {𝟙 _} :=
  (absorbed_focusOf_eq_id_iff φ _).2 (Weights.absorbed_recFocus ρ)

/-- **Proposition 3.14(1)** (LOG-027) and **Example 4.4** (LOG-031) at `F_rec`, for `Prog`: it
rejects `s_∞`, so `false` is closed on the points and on the tests of every interface, and
`(I, false, false)` is an interval type and not a tight one. -/
theorem recFocus_empty_closed :
    (∀ R : Prog Series,
      (focusOf (Weights.recFocus ρ ∘ φ)).IsClosed (∅ : Set (𝟙_ (Prog Series) ⟶ R)) ∧
        (focusOf (Weights.recFocus ρ ∘ φ)).IsTestClosed (∅ : Set (R ⟶ 𝟙_ (Prog Series)))) ∧
      CompatibleType.IsInterval (focusOf (Weights.recFocus ρ ∘ φ))
        (CompatibleType.ofTests (focusOf (Weights.recFocus ρ ∘ φ)) (𝟙_ (Prog Series)) ∅) ∧
      ¬ CompatibleType.IsTight (focusOf (Weights.recFocus ρ ∘ φ))
        (CompatibleType.ofTests (focusOf (Weights.recFocus ρ ∘ φ)) (𝟙_ (Prog Series)) ∅) :=
  ⟨isClosed_empty_focusOf φ _ (Weights.not_recFocus_top ρ),
    isInterval_not_isTight_focusOf φ _ (Weights.not_recFocus_top ρ)⟩

/-- **Proposition 3.14(3)** (LOG-027) and **Theorem 4.7(3)(a)** (LOG-034) at `F_rec`, for `Prog`:
it rejects `ζ` and absorbs only `ζ`, so `{ζ} ∪ q` has the closure `true` and is closed neither on
the points nor on the tests of `I`, and the inclusion of the interval types into the compatible
types has neither a left nor a right adjoint. -/
theorem recFocus_union_not_closed :
    ((focusOf (Weights.recFocus ρ ∘ φ)).closure
        ({𝟙 _} ∪ (focusOf (Weights.recFocus ρ ∘ φ)).accepted) = univ ∧
      ¬ (focusOf (Weights.recFocus ρ ∘ φ)).IsClosed
        ({𝟙 _} ∪ (focusOf (Weights.recFocus ρ ∘ φ)).accepted) ∧
      ¬ (focusOf (Weights.recFocus ρ ∘ φ)).IsTestClosed
        ({𝟙 _} ∪ (focusOf (Weights.recFocus ρ ∘ φ)).accepted)) ∧
      ¬ (CompatibleType.IsInterval (focusOf (Weights.recFocus ρ ∘ φ))).ι.IsRightAdjoint ∧
      ¬ (CompatibleType.IsInterval (focusOf (Weights.recFocus ρ ∘ φ))).ι.IsLeftAdjoint := by
  have : Nonempty W := ⟨ρ.conf 0⟩
  exact ⟨not_isClosed_union_focusOf φ _ (Weights.not_recFocus_zero ρ) (Weights.absorbed_recFocus ρ),
    no_adjoint_focusOf φ _ (Weights.not_recFocus_zero ρ) (Weights.absorbed_recFocus ρ)⟩

end Prog

end Contraction.Logic
