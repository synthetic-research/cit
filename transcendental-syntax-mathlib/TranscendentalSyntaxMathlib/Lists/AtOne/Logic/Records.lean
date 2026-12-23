import TranscendentalSyntaxMathlib.Connections.RecordingFocus
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Components
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Calculus

/-!
# Records on the series at 1, and the focus `F_rec` on the scalars of their Prog

The concrete records of Theorem C, being placed in Paper III (Logic) Section 3.3, and the focus
`F_rec` of Proposition F, being placed in Section 3.4 with Proposition 3.12 (LOG-025) and Table 1,
on Paper III's own series at 1: `Connections/RecordingFocus.lean` states them over any data of
records (`Logic.Weights.Recording`), and this module gives that data for the series at 1.

**Records.** Let `m` be a reserved symbol, the `⋆` of the papers. The record of an item turns a
term `t` into the term `m(t)`, the pair of `m` and `t` (`recordItem`); the record of a
configuration is that of each item (`Configuration.record`), so the record clause of
`c = [t₁, …, tₙ]` is `c^⋆ = [m(t₁), …, m(tₙ)]`. It is injective and multiplicative
(`Configuration.record_injective`, `Configuration.record_mul`). A configuration is *free of
records* when `m` occurs in none of its terms (`Configuration.RecordFree`); a record clause of a
nonempty configuration without literals is not (`Configuration.not_recordFree_record`).

**The data.** The scalars are the weights on the configurations without literals
(`LiteralFree`). The records are the configurations without literals and free of records; by
Theorem C(1), the case without literals of Paper II (Algebra) at main 1bc4e5e9,
Proposition 2.8 (ALG-009), proved in `Lists/ConfigurationAlgebra/Components.lean`, they are the products of
the multisets of their connected ones, the record components (`RecordComponent`), each once
(`recordEquiv`). So `recording m` is data of records (`Logic.Weights.Recording`): `conf K` is the
product of `K`, and `recordClause c` is `c^⋆`. With it, `rec(K) = Σ_c m_c(K) δ_{c^⋆}` over the
components `c` of `K` (`recordSeries`), Theorem C(2), and the focus of
`Connections/RecordingFocus.lean` become those of the series at 1.

**The scalars of Prog at 1.** A scalar of `CalculusProg Sym` read in `Sym` (`scalarSeries`, the
`CalculusProg.toSym` of a scalar) has no literals, and every family of weights on the
configurations without literals is one such scalar, uniquely (`scalarWeights`, an additive
equivalence). So `F_rec` is a focus on the scalars of Prog at 1 (`recFocusAtOne`): it accepts a
scalar exactly when it is `δ_K + rec(K)` for a configuration `K` without literals and free of
records (`recFocusAtOne_iff`), Paper III's definition. Proposition F holds for it: it absorbs only
`ζ`; `false` is closed on the points and tests of every interface, so `(I, false, false)` is an
interval type and not a tight one; `{ζ} ∪ q` is not closed and the inclusion of the interval types
into the compatible types has no adjoint; and it is neither bounded nor absorbing, the third class
of Proposition 3.12(3) (`recFocusAtOne_absorbed`, `recFocusAtOne_empty_closed`,
`recFocusAtOne_union_not_closed`, `recFocusAtOne_classes`).

Core declarations used: `Term`, `Item`, `Item.vars`, `Item.rename`. Package declarations used:
`Configuration`, `Configuration.mk`, `Configuration.Free`, `Configuration.free_mul`,
`Configuration.free_iff_heads`, `Configuration.exists_apart`, `Configuration.mk_mul_mk_of_apart`,
`Configuration.components`, `Configuration.Connected`, `Configuration.prod_components`,
`Configuration.components_prod_of_connected`, `Configuration.forall_mem_components_iff`,
`Variant`, `IsLiteralOn`, `AtOne.Term.Within`, `AtOne.Series`, `AtOne.Series.single`,
`AtOne.sortSeries`, `AtOne.CalculusProg`, `AtOne.CalculusProg.toSym`,
`AtOne.CalculusProg.toSym_liesOn`, `AtOne.CalculusProg.exists_toSym`,
`AtOne.CalculusProg.toSym_injective`, `Logic.Prog.scalarOf`, `Logic.Prog.focusOf`,
`Logic.Weights.Recording`, `Logic.Weights.recFocus`, `Logic.Weights.recFocus_classes`,
`Logic.Prog.absorbed_recFocus`, `Logic.Prog.recFocus_empty_closed`,
`Logic.Prog.recFocus_union_not_closed`.
-/

namespace Contraction

open TranscendentalSyntax

universe u

variable {Sym : Type u}

/-! ## Records of items and configurations -/

/-- The *record* of an item under the reserved symbol `m`: a term `t` becomes the term `m(t)`, the
pair of the symbol `m` and `t`; a literal stays as it is. -/
def recordItem (m : Sym) : Item Sym → Item Sym
  | .term t => .term (.pair (.symbol m) t)
  | .literal a => .literal a

theorem recordItem_rename (m : Sym) (f : ℕ → ℕ) (x : Item Sym) :
    recordItem m (x.rename f) = (recordItem m x).rename f := by
  cases x <;> rfl

theorem recordItem_injective (m : Sym) : Function.Injective (recordItem m) := by
  rintro (t | a) (t' | a') h <;> simp_all [recordItem]

theorem vars_recordItem (m : Sym) (x : Item Sym) : (recordItem m x).vars = x.vars := by
  cases x <;> simp [recordItem, Item.vars, Term.vars]

theorem isLiteralOn_recordItem_iff (m : Sym) {A : Set Sym} {x : Item Sym} :
    IsLiteralOn A (recordItem m x) ↔ IsLiteralOn A x := by
  cases x <;> rfl

/-- An item *avoids* the symbol `m` when `m` occurs in none of its terms. -/
def AvoidsItem (m : Sym) : Item Sym → Prop
  | .term t => AtOne.Term.Within (· ≠ m) t
  | .literal a => AtOne.Term.Within (· ≠ m) a.arg

theorem avoidsItem_rename_iff (m : Sym) (f : ℕ → ℕ) (x : Item Sym) :
    AvoidsItem m (x.rename f) ↔ AvoidsItem m x := by
  cases x with
  | term t => exact ⟨AtOne.Term.Within.of_subst, fun h => h.subst fun _ => trivial⟩
  | literal a => exact ⟨AtOne.Term.Within.of_subst, fun h => h.subst fun _ => trivial⟩

theorem variant_map_recordItem (m : Sym) {L L' : List (Item Sym)} (h : Variant L L') :
    Variant (L.map (recordItem m)) (L'.map (recordItem m)) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, ?_⟩
  have hc : (Item.rename σ ∘ recordItem m) = (recordItem m ∘ Item.rename σ) :=
    funext fun x => (recordItem_rename m σ x).symm
  rw [List.map_map, hc, ← List.map_map]
  exact hσ.map _

namespace Configuration

/-- The *record* of a configuration under the reserved symbol `m`: the record of each item. For a
configuration `c = [t₁, …, tₙ]` of terms, it is the record clause `c^⋆ = [m(t₁), …, m(tₙ)]`. -/
def record (m : Sym) (E : Configuration Sym) : Configuration Sym :=
  Quotient.liftOn E (fun L => mk (L.map (recordItem m))) fun _ _ h =>
    mk_eq_mk.2 (variant_map_recordItem m h)

@[simp] theorem record_mk (m : Sym) (L : List (Item Sym)) :
    (mk L).record m = mk (L.map (recordItem m)) :=
  rfl

/-- `c^⋆` determines `c`. -/
theorem record_injective (m : Sym) : Function.Injective (record m) := by
  intro E E' hE
  obtain ⟨L, rfl⟩ := mk_surjective E
  obtain ⟨L', rfl⟩ := mk_surjective E'
  rw [record_mk, record_mk, mk_eq_mk] at hE
  obtain ⟨σ, hσ⟩ := hE
  refine mk_eq_mk.2 ⟨σ, ?_⟩
  have hc : (Item.rename σ ∘ recordItem m) = (recordItem m ∘ Item.rename σ) :=
    funext fun x => (recordItem_rename m σ x).symm
  rw [List.map_map, hc, ← List.map_map] at hσ
  exact (List.map_perm_map_iff (recordItem_injective m)).1 hσ

theorem record_one (m : Sym) : (1 : Configuration Sym).record m = 1 :=
  rfl

theorem varOf_map_recordItem (m : Sym) {x : ℕ} {L : List (Item Sym)} :
    VarOf x (L.map (recordItem m)) ↔ VarOf x L := by
  simp [VarOf, vars_recordItem]

theorem record_mul (m : Sym) (C D : Configuration Sym) :
    (C * D).record m = C.record m * D.record m := by
  induction C using ind with
  | h L =>
  induction D using ind with
  | h L' =>
  obtain ⟨L'', hL'', hap⟩ := exists_apart L' L
  rw [← hL'', mk_mul_mk_of_apart hap, record_mk, record_mk, record_mk, List.map_append,
    mk_mul_mk_of_apart fun x hx hx' =>
      hap x ((varOf_map_recordItem m).1 hx) ((varOf_map_recordItem m).1 hx')]

theorem free_record_iff (m : Sym) {A : Set Sym} {E : Configuration Sym} :
    (E.record m).Free A ↔ E.Free A := by
  induction E using ind with
  | h L =>
  simp only [record_mk, free_mk, ListFree, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, isLiteralOn_recordItem_iff]

/-- A configuration is *free of records* under `m` when `m` occurs in none of its terms. -/
def RecordFree (m : Sym) (E : Configuration Sym) : Prop :=
  Quotient.liftOn E (fun L => ∀ x ∈ L, AvoidsItem m x) fun L L' h => by
    obtain ⟨σ, hσ⟩ := h
    apply propext
    constructor
    · intro hL y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hσ.symm.subset hy)
      exact (avoidsItem_rename_iff m σ x).2 (hL x hx)
    · intro hL' x hx
      exact (avoidsItem_rename_iff m σ x).1 (hL' _ (hσ.subset (List.mem_map_of_mem hx)))

@[simp] theorem recordFree_mk (m : Sym) (L : List (Item Sym)) :
    (mk L).RecordFree m ↔ ∀ x ∈ L, AvoidsItem m x :=
  Iff.rfl

theorem recordFree_one (m : Sym) : (1 : Configuration Sym).RecordFree m := by
  rw [one_def, recordFree_mk]
  simp

theorem recordFree_mul (m : Sym) {C D : Configuration Sym} :
    (C * D).RecordFree m ↔ C.RecordFree m ∧ D.RecordFree m := by
  induction C using ind with
  | h L =>
  induction D using ind with
  | h L' =>
  obtain ⟨L'', hL'', hap⟩ := exists_apart L' L
  rw [← hL'', mk_mul_mk_of_apart hap]
  simp only [recordFree_mk, List.mem_append]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h, h'⟩ x (hx | hx)
    exacts [h x hx, h' x hx]

/-- **A record clause is not free of records**: the record of a nonempty configuration without
literals contains the symbol `m`. -/
theorem not_recordFree_record (m : Sym) {E : Configuration Sym} (hE : E ≠ 1)
    (hfree : E.Free Set.univ) : ¬ (E.record m).RecordFree m := by
  induction E using ind with
  | h L =>
  intro h
  cases L with
  | nil => exact hE rfl
  | cons x L =>
    rw [record_mk, recordFree_mk] at h
    rw [free_mk] at hfree
    have hx := h (recordItem m x) (List.mem_map_of_mem List.mem_cons_self)
    cases x with
    | term t => exact absurd rfl hx.1
    | literal a => exact hfree (.literal a) List.mem_cons_self (Set.mem_univ _)

/-- A configuration of one item is connected. -/
theorem connected_mk_singleton (x : Item Sym) : (mk [x]).Connected := by
  rw [Connected, components_mk, familyComponents_of_forall_eqvGen (⟨0, by simp⟩ : Fin 1)
    fun i => by rw [Subsingleton.elim i ⟨0, by simp⟩]; exact Relation.EqvGen.refl _,
    ofFamily_fin]

end Configuration

end Contraction

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory MonoidalCategory Contraction.Logic
open scoped ENNReal

universe u

variable {Sym : Type u}

/-! ## The data of records -/

/-- The configurations without literals over `Sym`, the configurations of the scalars. -/
abbrev LiteralFree (Sym : Type u) : Type u := {E : Configuration Sym // E.Free Set.univ}

/-- The *record components* under the reserved symbol `m`: the connected configurations without
literals in which `m` does not occur. -/
abbrev RecordComponent (m : Sym) : Type u :=
  {c : Configuration Sym // c.Connected ∧ c.Free Set.univ ∧ c.RecordFree m}

theorem free_prod {K : Multiset (Configuration Sym)} (h : ∀ D ∈ K, D.Free Set.univ) :
    K.prod.Free Set.univ :=
  (Configuration.prod_iff_of_mul_iff (Configuration.free_one _)
    (fun _ _ => Configuration.free_mul) K).2 h

theorem recordFree_prod (m : Sym) {K : Multiset (Configuration Sym)}
    (h : ∀ D ∈ K, D.RecordFree m) : K.prod.RecordFree m :=
  (Configuration.prod_iff_of_mul_iff (Configuration.recordFree_one m)
    (fun _ _ => Configuration.recordFree_mul m) K).2 h

theorem components_prod_map_val (m : Sym) (K : Multiset (RecordComponent m)) :
    Configuration.components (K.map Subtype.val).prod = K.map Subtype.val :=
  Configuration.components_prod_of_connected fun D hD => by
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hD
    exact c.2.1

/-- **The records on the series at 1** (Theorem C(1) and (2), being placed in Paper III (Logic)
Section 3.3): a record is a multiset of record components, `conf K` is their product, and
`recordClause c` is the record clause `c^⋆`. -/
def recording (m : Sym) : Weights.Recording (LiteralFree Sym) (RecordComponent m) where
  conf K := ⟨(K.map Subtype.val).prod, free_prod fun D hD => by
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hD
    exact c.2.2.1⟩
  recordClause c := ⟨c.1.record m, (Configuration.free_record_iff m).2 c.2.2.1⟩
  conf_injective K K' h := by
    have h' : (K.map Subtype.val).prod = (K'.map Subtype.val).prod := congrArg Subtype.val h
    exact Multiset.map_injective Subtype.val_injective
      ((components_prod_map_val m K).symm.trans
        ((congrArg Configuration.components h').trans (components_prod_map_val m K')))
  recordClause_injective c c' h :=
    Subtype.ext (Configuration.record_injective m (congrArg Subtype.val h))
  conf_ne_recordClause K c h := by
    have hK : ((K.map Subtype.val).prod).RecordFree m := recordFree_prod m fun D hD => by
      obtain ⟨c', -, rfl⟩ := Multiset.mem_map.1 hD
      exact c'.2.2.2
    have h' : (K.map Subtype.val).prod = c.1.record m := congrArg Subtype.val h
    exact Configuration.not_recordFree_record m c.2.1.ne_one c.2.2.1 (h' ▸ hK)

@[simp] theorem recording_conf_val (m : Sym) (K : Multiset (RecordComponent m)) :
    ((recording m).conf K).1 = (K.map Subtype.val).prod :=
  rfl

@[simp] theorem recording_recordClause_val (m : Sym) (c : RecordComponent m) :
    ((recording m).recordClause c).1 = c.1.record m :=
  rfl

/-- **Theorem C(1) at 1** (being placed in Paper III (Logic) Section 3.3; the case without
literals of Paper II (Algebra) at main 1bc4e5e9, Proposition 2.8, ALG-009): the configurations
without literals and free of records are the products of the multisets of record components,
each once. -/
noncomputable def recordEquiv (m : Sym) :
    Multiset (RecordComponent m) ≃
      {K : Configuration Sym // K.Free Set.univ ∧ K.RecordFree m} where
  toFun K := ⟨((recording m).conf K).1, ((recording m).conf K).2, recordFree_prod m fun D hD => by
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hD
    exact c.2.2.2⟩
  invFun K := (Configuration.components K.1).attach.map fun c =>
    ⟨c.1, Configuration.connected_of_mem_components c.2,
      (Configuration.forall_mem_components_iff (Configuration.free_one _)
        (fun _ _ => Configuration.free_mul) K.1).2 K.2.1 c.1 c.2,
      (Configuration.forall_mem_components_iff (Configuration.recordFree_one m)
        (fun _ _ => Configuration.recordFree_mul m) K.1).2 K.2.2 c.1 c.2⟩
  left_inv K := by
    apply Multiset.map_injective Subtype.val_injective
    simp only [recording_conf_val, Multiset.map_map, Function.comp_def]
    rw [Multiset.attach_map_val' _ (fun D => D), components_prod_map_val, Multiset.map_id']
  right_inv K := by
    apply Subtype.ext
    simp only [recording_conf_val, Multiset.map_map, Function.comp_def]
    rw [Multiset.attach_map_val' _ (fun D => D), Multiset.map_id']
    exact Configuration.prod_components K.1

theorem recordEquiv_apply_val (m : Sym) (K : Multiset (RecordComponent m)) :
    (recordEquiv m K).1 = (K.map Subtype.val).prod :=
  rfl

/-- The record scalar `rec(K) = Σ_c δ_{c^⋆}` of a configuration `K`, over its components `c`
(Theorem C(2), being placed in Paper III (Logic) Section 3.3), a series at 1. -/
noncomputable def recordSeries (m : Sym) (K : Configuration Sym) : Series Sym :=
  ((Configuration.components K).map fun c => Series.single (c.record m) 1).sum

theorem recordSeries_apply (m : Sym) (K E : Configuration Sym) :
    recordSeries m K E =
      ((Configuration.components K).map fun c => Series.single (c.record m) 1 E).sum := by
  rw [recordSeries, Pi.multiset_sum_apply, Multiset.map_map]
  rfl

/-- `rec` is a monoid map from the configurations under the product to the series under the sum
(Theorem C(2)). -/
theorem recordSeries_mul (m : Sym) (C D : Configuration Sym) :
    recordSeries m (C * D) = recordSeries m C + recordSeries m D := by
  rw [recordSeries, Configuration.components_mul, Multiset.map_add, Multiset.sum_add]
  rfl

theorem recordSeries_one (m : Sym) : recordSeries m 1 = 0 := by
  simp [recordSeries]

/-! ## The scalars of Prog at 1 -/

/-- The ports of the unit, placed in `Sym`: there are none. -/
def unitPorts : (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) ↪ Sym :=
  Function.Embedding.ofIsEmpty

/-- A scalar of Prog at 1, read in `Sym`: `CalculusProg.toSym` of the scalar with this series. -/
noncomputable def scalarSeries (σ : SortedSeries Sym (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) :
    Series Sym :=
  CalculusProg.toSym (R := 𝟙_ (CalculusProg Sym)) (S := 𝟙_ (CalculusProg Sym)) unitPorts
    (Prog.scalarOf σ)

theorem scalarSeries_add (σ τ : SortedSeries Sym (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) :
    scalarSeries (σ + τ) = scalarSeries σ + scalarSeries τ := by
  simp only [scalarSeries, CalculusProg.toSym, Prog.scalarOf_series, map_add]

theorem scalarSeries_zero :
    scalarSeries (0 : SortedSeries Sym (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})) = 0 := by
  simp only [scalarSeries, CalculusProg.toSym, Prog.scalarOf_series, map_zero]

/-- A scalar of Prog at 1 has no literals. -/
theorem free_of_scalarSeries_ne_zero {σ : SortedSeries Sym (PEmpty.{u + 1} ⊕ PEmpty.{u + 1})}
    {E : Configuration Sym} (h : scalarSeries σ E ≠ 0) : E.Free Set.univ := by
  rw [Configuration.free_iff_heads]
  intro p hp _
  obtain ⟨x, -, -⟩ := CalculusProg.toSym_liesOn (R := 𝟙_ (CalculusProg Sym))
    (S := 𝟙_ (CalculusProg Sym)) unitPorts (Prog.scalarOf σ) E h hp
  rcases x with x | x <;> exact PEmpty.elim x

theorem scalarSeries_injective :
    Function.Injective (scalarSeries : SortedSeries Sym (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) →
      Series Sym) := fun _ _ h =>
  congrArg Prog.Hom.series (CalculusProg.toSym_injective (R := 𝟙_ (CalculusProg Sym))
    (S := 𝟙_ (CalculusProg Sym)) unitPorts h)

/-- The weights of a scalar of Prog at 1 on the configurations without literals. -/
noncomputable def scalarWeightsHom :
    SortedSeries Sym (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) →+ (LiteralFree Sym → ℝ≥0∞) where
  toFun σ E := scalarSeries σ E.1
  map_zero' := by
    funext E
    rw [scalarSeries_zero]
    rfl
  map_add' σ τ := by
    funext E
    rw [scalarSeries_add]
    rfl

/-- **The scalars of Prog at 1 are the weights on the configurations without literals**: a
scalar of `CalculusProg Sym`, read in `Sym`, has no literals, and every family of weights on the
configurations without literals is one, uniquely. -/
noncomputable def scalarWeights :
    SortedSeries Sym (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}) ≃+ (LiteralFree Sym → ℝ≥0∞) :=
  AddEquiv.ofBijective scalarWeightsHom ⟨fun σ τ h => scalarSeries_injective (funext fun E => by
    by_cases hE : E.Free Set.univ
    · exact congrFun h ⟨E, hE⟩
    · rw [not_imp_comm.1 free_of_scalarSeries_ne_zero hE,
        not_imp_comm.1 free_of_scalarSeries_ne_zero hE]), fun w => by
    classical
    let s : Series Sym := fun E => if h : E.Free Set.univ then w ⟨E, h⟩ else 0
    have hs : s.LiesOn (CalculusProg.homHeads (R := 𝟙_ (CalculusProg Sym))
        (S := 𝟙_ (CalculusProg Sym)) unitPorts) := by
      intro E hE p hp
      have hfree : E.Free Set.univ := by
        by_contra hn
        exact hE (by simp [s, hn])
      exact absurd (Set.mem_univ p.2) (Configuration.free_iff_heads.1 hfree p hp)
    obtain ⟨f, hf⟩ := CalculusProg.exists_toSym (R := 𝟙_ (CalculusProg Sym))
      (S := 𝟙_ (CalculusProg Sym)) unitPorts hs
    refine ⟨f.series, funext fun E => ?_⟩
    show scalarSeries f.series E.1 = w E
    have : scalarSeries f.series = s := hf
    rw [this]
    simp [s, E.2]⟩

theorem scalarWeights_apply (σ : SortedSeries Sym (PEmpty.{u + 1} ⊕ PEmpty.{u + 1}))
    (E : LiteralFree Sym) : scalarWeights σ E = scalarSeries σ E.1 :=
  rfl

/-! ## The focus `F_rec` on the scalars of Prog at 1 -/

open Classical in
/-- **The focus `F_rec` on the scalars of Prog at 1** (Theorem C, being placed in Paper III
(Logic) Section 3.3, and Proposition F, being placed in Section 3.4): the focus of
`Connections/RecordingFocus.lean` for the records on the series at 1. -/
noncomputable def recFocusAtOne (m : Sym) :=
  Prog.focusOf (Series := SortedSeries Sym) (Weights.recFocus (recording m) ∘ scalarWeights)

open Classical in
/-- The weights of `δ_K + rec(K)` are those of the series `δ_K + rec(K)` at 1. -/
theorem recFocus_weights_apply (m : Sym) (K : Multiset (RecordComponent m))
    (E : LiteralFree Sym) :
    ((Pi.single ((recording m).conf K) (1 : ℝ≥0∞) : LiteralFree Sym → ℝ≥0∞) +
        (recording m).scalar K) E =
      (Series.single (K.map Subtype.val).prod 1 + recordSeries m (K.map Subtype.val).prod) E.1 := by
  rw [Pi.add_apply, Pi.add_apply, recordSeries_apply, components_prod_map_val, Multiset.map_map]
  congr 1
  · simp only [Pi.single_apply, Series.single, Subtype.ext_iff, recording_conf_val]
  · change ((K.map fun c => (Pi.single ((recording m).recordClause c) 1 :
      LiteralFree Sym → ℝ≥0∞)).sum) E = _
    rw [Pi.multiset_sum_apply, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun c _ => ?_
    simp only [Function.comp_apply, Pi.single_apply, Series.single, Subtype.ext_iff,
      recording_recordClause_val]

/-- `δ_K + rec(K)` has no literals when `K` has none. -/
theorem single_add_recordSeries_eq_zero (m : Sym) {K : Configuration Sym} (hK : K.Free Set.univ)
    {E : Configuration Sym} (hE : ¬ E.Free Set.univ) :
    (Series.single K 1 + recordSeries m K) E = 0 := by
  classical
  rw [Pi.add_apply, recordSeries_apply]
  have h₁ : Series.single K 1 E = 0 := by
    have hne : E ≠ K := by
      rintro rfl
      exact hE hK
    simp [Series.single, hne]
  rw [h₁, zero_add]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
  have hcfree : c.Free Set.univ := (Configuration.forall_mem_components_iff
    (Configuration.free_one _) (fun _ _ => Configuration.free_mul) K).2 hK c hc
  have hne : E ≠ c.record m := by
    rintro rfl
    exact hE ((Configuration.free_record_iff m).2 hcfree)
  simp [Series.single, hne]

open Classical in
/-- **`F_rec` at 1** (Theorem C, being placed in Paper III (Logic) Section 3.3): the focus
accepts a scalar of Prog at 1 exactly when, read in `Sym`, it is `δ_K + rec(K)` for a
configuration `K` without literals and free of records. -/
theorem recFocusAtOne_iff (m : Sym) (s : 𝟙_ (CalculusProg Sym) ⟶ 𝟙_ (CalculusProg Sym)) :
    recFocusAtOne m s ↔ ∃ K : Configuration Sym, K.Free Set.univ ∧ K.RecordFree m ∧
      scalarSeries s.series = Series.single K 1 + recordSeries m K := by
  constructor
  · rintro ⟨K', hK'⟩
    refine ⟨(recordEquiv m K').1, (recordEquiv m K').2.1, (recordEquiv m K').2.2,
      funext fun E => ?_⟩
    by_cases hE : E.Free Set.univ
    · have h := congrFun hK' ⟨E, hE⟩
      rw [recFocus_weights_apply] at h
      exact h
    · rw [single_add_recordSeries_eq_zero m (recordEquiv m K').2.1 hE]
      by_contra hne
      exact hE (free_of_scalarSeries_ne_zero hne)
  · rintro ⟨K, hK, hKr, hs⟩
    obtain ⟨K', hK'⟩ := (recordEquiv m).surjective ⟨K, hK, hKr⟩
    refine ⟨K', funext fun E => ?_⟩
    show scalarSeries s.series E.1 = _
    rw [recFocus_weights_apply, ← recordEquiv_apply_val, hK', hs]

/-- A record component: the configuration of one variable. -/
def variableComponent (m : Sym) : RecordComponent m :=
  ⟨Configuration.mk [.term (.var 0)], Configuration.connected_mk_singleton _, by
    simp [Configuration.free_mk, ListFree, IsLiteralOn], by
    simp [Configuration.recordFree_mk, AvoidsItem, AtOne.Term.Within]⟩

instance (m : Sym) : Nonempty (RecordComponent m) := ⟨variableComponent m⟩

open Classical in
/-- **Proposition F at 1** (being placed in Paper III (Logic) Section 3.4): `F_rec` on the scalars
of Prog at 1 absorbs only `ζ`. -/
theorem recFocusAtOne_absorbed (m : Sym) : (recFocusAtOne m).absorbed = {𝟙 _} :=
  Prog.absorbed_recFocus scalarWeights (recording m)

open Classical in
/-- **Proposition F at 1** (being placed in Paper III (Logic) Section 3.4, with Proposition 3.12(3),
LOG-025, and Table 1): on the weights of the scalars of Prog at 1, `F_rec` is neither bounded nor
absorbing, the third class of Proposition 3.12, with `F_+` and `F_pow`. -/
theorem recFocusAtOne_classes (m : Sym) :
    ¬ Weights.IsBounded (Weights.recFocus (recording m)) ∧
      ¬ (Weights.recFocus (recording m)).IsAbsorbing :=
  Weights.recFocus_classes (recording m)

open Classical in
/-- **Proposition 3.14(1)** (LOG-027) and **Example 4.4** (LOG-031) at `F_rec` on Prog at 1: `false`
is closed on the points and on the tests of every interface, and `(I, false, false)` is an
interval type and not a tight one. -/
theorem recFocusAtOne_empty_closed (m : Sym) :
    (∀ R : CalculusProg Sym,
      (recFocusAtOne m).IsClosed (∅ : Set (𝟙_ (CalculusProg Sym) ⟶ R)) ∧
        (recFocusAtOne m).IsTestClosed (∅ : Set (R ⟶ 𝟙_ (CalculusProg Sym)))) ∧
      CompatibleType.IsInterval (recFocusAtOne m)
        (CompatibleType.ofTests (recFocusAtOne m) (𝟙_ (CalculusProg Sym)) ∅) ∧
      ¬ CompatibleType.IsTight (recFocusAtOne m)
        (CompatibleType.ofTests (recFocusAtOne m) (𝟙_ (CalculusProg Sym)) ∅) :=
  Prog.recFocus_empty_closed scalarWeights (recording m)

open Classical in
/-- **Proposition 3.14(3)** (LOG-027) and **Theorem 4.7(3)(a)** (LOG-034) at `F_rec` on Prog
at 1: `{ζ} ∪ q` has the closure `true` and is closed neither on the points nor on the tests of
`I`, and the inclusion of the interval types into the compatible types has neither a left nor a
right adjoint. -/
theorem recFocusAtOne_union_not_closed (m : Sym) :
    ((recFocusAtOne m).closure ({𝟙 _} ∪ (recFocusAtOne m).accepted) = Set.univ ∧
      ¬ (recFocusAtOne m).IsClosed ({𝟙 _} ∪ (recFocusAtOne m).accepted) ∧
      ¬ (recFocusAtOne m).IsTestClosed ({𝟙 _} ∪ (recFocusAtOne m).accepted)) ∧
      ¬ (CompatibleType.IsInterval (recFocusAtOne m)).ι.IsRightAdjoint ∧
      ¬ (CompatibleType.IsInterval (recFocusAtOne m)).ι.IsLeftAdjoint :=
  Prog.recFocus_union_not_closed scalarWeights (recording m)

end Contraction.AtOne
