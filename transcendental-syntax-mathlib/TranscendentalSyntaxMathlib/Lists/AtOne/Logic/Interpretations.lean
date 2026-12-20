import TranscendentalSyntaxMathlib.Lists.AtOne.Relabelling
import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.BlockTests

/-!
# Interpretations by tight types and uniform points

Paper III (Logic) at main 1bc4e5e9, Definition 5.1 (LOG-046, uniform points) for tight types, and
Proposition 5.2 (LOG-047), item (1), for tight types, read on the series at 1 (Definition 2.5,
LOG-005) in the paper's one set of symbols, at any focus.

An *interpretation* gives each atom a tight type on the interface `{o}` with the sign `+`, by
generators of its points (`Interpretation`). A leaf `a` of a formula stands for the type of its
atom, or for its dual, *with `o` relabelled to `a`*: the relabelling is along the bijection
`Equiv.swap o a` of the symbols, which acts on the symbols of literals only and commutes with
execution (`Series.execution_relabel`, in `AtOne/Relabelling.lean`). The formula then stands for
the tight type that `Formula.type` (in `BlockTests`) builds from the generators of its leaves
(`leafGenerators`). A *uniform point* of a formula for a class `C` of interpretations is a series
on its interface that is a point of its type in every interpretation of `C` (`uniformPoints`).
"Every tight interpretation" is the class `tightInterpretations o`, and a finite list of
interpretations, such as the six of Corollary "Six interpretations" or the pairs of the research
records being placed in Section 5.6, is the class of its members.

* **Relabelling configurations** (`Configuration.heads_relabel`, `Configuration.relabel_of_free`,
  `Configuration.relabel_congr`, `Configuration.relabel_mul`): the heads of a relabelled
  configuration are the relabelled heads; a configuration without literals is fixed; the
  relabelling depends only on the symbols of the heads; and it is multiplicative.
* **Relabelling series** (`Series.relabel_add`, `Series.relabel_sum`, `Series.relabel_single`,
  `Series.relabel_relabel`, `Series.relabel_symm_relabel`, `Series.LiesOn.relabel`,
  `Series.relabel_of_isScalar`, `Series.relabel_eq_self`, `Series.relabel_congr`).
* **Polars commute with relabelling** (`polarOn_relabel`, `closureOn_relabel`): relabelling a
  predicate on an interface relabels its polar and its closure. A focus sees only scalars, which
  relabelling fixes, so this holds at every focus.
* **Closed predicates** (`polarOn_closed`): a polar is closed. **Types depend on the leaves only
  through their polars** (`Formula.type_congr`).
* **Interpretations** (`Interpretation`, `leafGenerators`, `tightInterpretations`) and the types of
  the leaves under them (`points_leaf_pos`, `tests_leaf_pos`, `points_leaf_neg`,
  `tests_leaf_neg`): a leaf `α` has the points and tests of `A`, a leaf `α*` those of `A*`, each
  relabelled to the leaf.
* **Uniform points** (`uniformPoints`, `mem_uniformPoints`, `mem_uniformPoints_list`,
  `uniformPoints_anti`): Definition 5.1 for any class of interpretations; a uniform point for every
  tight interpretation is one for every class of tight interpretations. Proposition 5.2(1) for
  tight types: the uniform points of a formula are a polar, the polar of the tests of the formula
  in all the interpretations of the class, so they form a closed predicate (`uniformPoints_eq_polarOn`, `closureOn_uniformPoints`);
  and a series that passes every test that a uniform point passes is a uniform point
  (`mem_uniformPoints_of_polarOn_subset`).

Core declarations used: `Sign`, `Sign.flip`, `Item`, `Literal`, `GroundSemantics.relabelItem`,
`GroundSemantics.relabelClause`. Package declarations used: `Configuration`, `Configuration.mk`,
`Configuration.ind`, `Configuration.heads`, `Configuration.heads_mk`, `listHeads`, `Item.head`,
`Configuration.free_iff_heads`, `Configuration.exists_apart`, `Configuration.mk_mul_mk_of_apart`,
`Apart`, `VarOf`, `Configuration.relabel`, `Configuration.relabel_mk`,
`Configuration.relabel_relabel`, `Configuration.relabel_symm_relabel`,
`Configuration.relabel_eq_iff`, `Series.relabel`, `Series.execution_relabel` (from
`AtOne/Relabelling.lean`); `Series.single`, `Series.LiesOn`, `Series.NoLiteralOn`,
`Series.execution` (from `AtOne.Series`, `AtOne.Scalars`); and from `InterfacePolars` and
`BlockTests`: `signedOn`, `flipSigns`, `polarOn`, `closureOn`, `polarOn_closureOn`,
`Series.LiesOn.execution_diff`, `Formula`, `Formula.type`, `Formula.points`, `Formula.tests`,
`Formula.points_eq_polarOn`, `Formula.tests_eq_polarOn`.
-/

namespace Contraction

open TranscendentalSyntax GroundSemantics
open scoped Pointwise

universe u v

/-! ## Relabelling configurations -/

namespace Configuration

variable {Sym : Type u}

theorem head_relabelItem (ρ : Sym → Sym) (x : Item Sym) :
    Item.head (relabelItem ρ x) = (Item.head x).map fun p => (p.1, ρ p.2) := by
  cases x <;> rfl

theorem listHeads_relabelClause (ρ : Sym → Sym) (L : Clause Sym) :
    listHeads (relabelClause ρ L) = (fun p => (p.1, ρ p.2)) '' listHeads L := by
  ext p
  simp only [listHeads, relabelClause, List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hp⟩
    rw [head_relabelItem] at hp
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨p', ⟨x, hx, hp'⟩, rfl⟩
  · rintro ⟨p', ⟨x, hx, hp'⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [head_relabelItem, hp']; rfl⟩

/-- The heads of a relabelled configuration are its heads, relabelled. -/
theorem heads_relabel (ρ : Sym → Sym) (E : Configuration Sym) :
    (E.relabel ρ).heads = (fun p => (p.1, ρ p.2)) '' E.heads := by
  induction E using Configuration.ind with
  | h L => rw [relabel_mk, heads_mk, heads_mk, listHeads_relabelClause]

/-- A relabelling depends only on the symbols of the heads. -/
theorem relabel_congr {ρ ρ' : Sym → Sym} {E : Configuration Sym}
    (h : ∀ p ∈ E.heads, ρ p.2 = ρ' p.2) : E.relabel ρ = E.relabel ρ' := by
  induction E using Configuration.ind with
  | h L =>
    rw [relabel_mk, relabel_mk]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    cases x with
    | term t => rfl
    | literal a =>
      show Item.literal { a with symbol := ρ a.symbol } = Item.literal { a with symbol := ρ' a.symbol }
      rw [h (a.sign, a.symbol) (by rw [heads_mk]; exact ⟨_, hx, rfl⟩)]

/-- A configuration without literals is fixed by every relabelling. -/
theorem relabel_of_free {E : Configuration Sym} (h : E.Free Set.univ) (ρ : Sym → Sym) :
    E.relabel ρ = E := by
  have h' : E.relabel ρ = E.relabel id :=
    relabel_congr fun p hp => absurd (Set.mem_univ p.2) (free_iff_heads.1 h p hp)
  rw [h', relabel_id]

theorem varOf_relabelClause (ρ : Sym → Sym) {x : ℕ} {L : Clause Sym} :
    VarOf x (relabelClause ρ L) ↔ VarOf x L := by
  simp only [VarOf, relabelClause, List.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
    exact ⟨y, hy, by cases y <;> exact hx⟩
  · rintro ⟨y, hy, hx⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by cases y <;> exact hx⟩

/-- Relabelling is multiplicative. -/
theorem relabel_mul (ρ : Sym → Sym) (C D : Configuration Sym) :
    (C * D).relabel ρ = C.relabel ρ * D.relabel ρ := by
  induction C using Configuration.ind with | h L => ?_
  induction D using Configuration.ind with | h L' => ?_
  obtain ⟨L'', hL'', hap⟩ := exists_apart L' L
  have hap' : Apart (relabelClause ρ L) (relabelClause ρ L'') := fun x hx hx' =>
    hap x ((varOf_relabelClause ρ).1 hx) ((varOf_relabelClause ρ).1 hx')
  rw [← hL'', mk_mul_mk_of_apart hap, relabel_mk, relabel_mk, relabel_mk,
    mk_mul_mk_of_apart hap', relabelClause, List.map_append]
  rfl

end Configuration

namespace AtOne

variable {Sym : Type u}

/-! ## Relabelling series -/

namespace Series

theorem relabel_apply (e : Sym ≃ Sym) (σ : Series Sym) (D : Configuration Sym) :
    σ.relabel e D = σ (D.relabel e.symm) :=
  rfl

theorem relabel_add (e : Sym ≃ Sym) (σ τ : Series Sym) :
    (σ + τ).relabel e = σ.relabel e + τ.relabel e :=
  rfl

theorem relabel_zero (e : Sym ≃ Sym) : (0 : Series Sym).relabel e = 0 :=
  rfl

theorem relabel_sum {ι : Type*} (e : Sym ≃ Sym) (b : Finset ι) (f : ι → Series Sym) :
    (∑ i ∈ b, f i).relabel e = ∑ i ∈ b, (f i).relabel e := by
  funext D
  simp only [relabel_apply, Finset.sum_apply]

theorem relabel_single (e : Sym ≃ Sym) (E : Configuration Sym) (w : ENNReal) :
    (single E w).relabel e = single (E.relabel e) w := by
  classical
  funext D
  rw [relabel_apply]
  unfold single
  simp only [Configuration.relabel_eq_iff, Equiv.symm_symm]

theorem relabel_relabel (e e' : Sym ≃ Sym) (σ : Series Sym) :
    (σ.relabel e).relabel e' = σ.relabel (e.trans e') := by
  funext D
  rw [relabel_apply, relabel_apply, relabel_apply, Configuration.relabel_relabel]
  rfl

theorem relabel_symm_relabel (e : Sym ≃ Sym) (σ : Series Sym) :
    (σ.relabel e).relabel e.symm = σ := by
  funext D
  rw [relabel_apply, relabel_apply, Equiv.symm_symm, Configuration.relabel_symm_relabel]

theorem relabel_relabel_symm (e : Sym ≃ Sym) (σ : Series Sym) :
    (σ.relabel e.symm).relabel e = σ := by
  funext D
  rw [relabel_apply, relabel_apply, Equiv.symm_symm, Configuration.relabel_relabel_symm]

/-- The relabelled signed symbols. -/
def relabelHeads (e : Sym ≃ Sym) (H : Set (Sign × Sym)) : Set (Sign × Sym) :=
  (fun p => (p.1, e p.2)) '' H

/-- A relabelled series lies on the relabelled signed symbols. -/
theorem LiesOn.relabel {σ : Series Sym} {H : Set (Sign × Sym)} (h : σ.LiesOn H) (e : Sym ≃ Sym) :
    (σ.relabel e).LiesOn (relabelHeads e H) := by
  intro D hD
  have h' := h _ hD
  have hD' : D = (D.relabel e.symm).relabel e := (Configuration.relabel_symm_relabel e.symm D).symm
  rw [hD', Configuration.heads_relabel]
  exact Set.image_mono h'

/-- A relabelling fixes a series whose clauses have their heads on symbols that it fixes. -/
theorem relabel_eq_self {σ : Series Sym} {H : Set (Sign × Sym)} (h : σ.LiesOn H) {e : Sym ≃ Sym}
    (he : ∀ p ∈ H, e p.2 = p.2) : σ.relabel e = σ := by
  have hfix : ∀ {f : Sym ≃ Sym}, (∀ p ∈ H, f p.2 = p.2) → ∀ D, σ D ≠ 0 → D.relabel f = D := by
    intro f hf D hD
    rw [Configuration.relabel_congr (ρ' := id) fun p hp => hf p (h D hD hp),
      Configuration.relabel_id]
  have he' : ∀ p ∈ H, e.symm p.2 = p.2 := fun p hp => by
    conv_lhs => rw [← he p hp]
    exact e.symm_apply_apply _
  funext D
  rw [relabel_apply]
  by_cases hD : σ D = 0
  · rw [hD]
    by_contra hne
    have h1 := hfix he (D.relabel e.symm) hne
    rw [Configuration.relabel_relabel_symm] at h1
    rw [← h1] at hne
    exact hne hD
  · rw [hfix he' D hD]

/-- **A relabelling depends only on the symbols of the literals**: two bijections that agree on
the symbols of the heads relabel a series alike. -/
theorem relabel_congr {σ : Series Sym} {H : Set (Sign × Sym)} (h : σ.LiesOn H) {e e' : Sym ≃ Sym}
    (he : ∀ p ∈ H, e p.2 = e' p.2) : σ.relabel e = σ.relabel e' := by
  have h1 : σ.relabel (e.trans e'.symm) = σ :=
    relabel_eq_self h fun p hp => by
      show e'.symm (e p.2) = p.2
      rw [he p hp, Equiv.symm_apply_apply]
  calc σ.relabel e = ((σ.relabel (e.trans e'.symm)).relabel e') := by
        rw [relabel_relabel]
        congr 1
        ext a
        simp
    _ = σ.relabel e' := by rw [h1]

/-- **Scalars are fixed by relabelling**: a series without literals is its own relabelling. -/
theorem relabel_of_isScalar {σ : Series Sym} (h : σ.NoLiteralOn Set.univ) (e : Sym ≃ Sym) :
    σ.relabel e = σ :=
  relabel_eq_self (H := ∅) (fun E hE => fun p hp =>
    absurd (Set.mem_univ p.2) (Configuration.free_iff_heads.1 (h E hE) p hp))
    fun _ hp => hp.elim

end Series

/-! ## Polars commute with relabelling -/

theorem relabelHeads_signedOn (e : Sym ≃ Sym) (t : Sym → Sign) (R : Set Sym) :
    Series.relabelHeads e (signedOn t R) = signedOn (fun a => t (e.symm a)) (e '' R) := by
  ext p
  simp only [Series.relabelHeads, signedOn, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨hq, hqt⟩, rfl⟩
    exact ⟨⟨q.2, hq, rfl⟩, by simpa using hqt⟩
  · rintro ⟨⟨a, ha, hpa⟩, hpt⟩
    refine ⟨(p.1, a), ⟨ha, ?_⟩, ?_⟩
    · rw [hpt, ← hpa, Equiv.symm_apply_apply]
    · rw [hpa]

theorem signedOn_congr {t t' : Sym → Sign} {R : Set Sym} (h : ∀ a ∈ R, t a = t' a) :
    signedOn t R = signedOn t' R := by
  ext p
  simp only [signedOn, Set.mem_ofPred_eq]
  exact ⟨fun hp => ⟨hp.1, hp.2.trans (h _ hp.1)⟩, fun hp => ⟨hp.1, hp.2.trans (h _ hp.1).symm⟩⟩

variable [DecidableEq Sym] (q : Series Sym → Prop)

theorem polarOn_congr {t t' : Sym → Sign} {R : Set Sym} (h : ∀ a ∈ R, t a = t' a)
    (U : Set (Series Sym)) : polarOn q t R U = polarOn q t' R U := by
  rw [polarOn, polarOn, signedOn_congr h]

theorem closureOn_congr {t t' : Sym → Sign} {R : Set Sym} (h : ∀ a ∈ R, t a = t' a)
    (U : Set (Series Sym)) : closureOn q t R U = closureOn q t' R U := by
  rw [closureOn, closureOn, polarOn_congr q h,
    polarOn_congr q (t := flipSigns t) (t' := flipSigns t') fun a ha => by
      rw [flipSigns, flipSigns, h a ha]]

variable {q}

/-- The execution of a series on its whole interface is a scalar. -/
theorem noLiteralOn_univ_execution {σ : Series Sym} {t : Sym → Sign} {R : Set Sym}
    (h : σ.LiesOn (signedOn t R ∪ signedOn (flipSigns t) R)) :
    (σ.execution R).NoLiteralOn Set.univ := by
  intro E hE
  refine Configuration.free_iff_heads.2 fun p hp _ => ?_
  obtain ⟨hpH, hpR⟩ := h.execution_diff R E hE hp
  rcases hpH with hpH | hpH
  · exact hpR hpH.1
  · exact hpR hpH.1

/-- Relabelling a member of a polar gives a member of the polar of the relabelled predicate. -/
theorem relabel_mem_polarOn {t : Sym → Sign} {R : Set Sym} {U : Set (Series Sym)}
    (hU : ∀ u ∈ U, u.LiesOn (signedOn (flipSigns t) R)) (e : Sym ≃ Sym) {x : Series Sym}
    (hx : x ∈ polarOn q t R U) :
    x.relabel e ∈ polarOn q (fun a => t (e.symm a)) (e '' R) (Series.relabel e '' U) := by
  refine ⟨?_, ?_⟩
  · rw [← relabelHeads_signedOn]
    exact hx.1.relabel e
  · rintro _ ⟨u, hu, rfl⟩
    rw [← Series.relabel_add, Series.execution_relabel,
      Series.relabel_of_isScalar (noLiteralOn_univ_execution (t := t)
        (((hU u hu).mono Set.subset_union_right).add (hx.1.mono Set.subset_union_left)))]
    exact hx.2 u hu

/-- **Polars commute with relabelling**: along a bijection `e` of the symbols, the polar of the
relabelled predicate on the relabelled interface is the relabelled polar. -/
theorem polarOn_relabel {t : Sym → Sign} {R : Set Sym} {U : Set (Series Sym)}
    (hU : ∀ u ∈ U, u.LiesOn (signedOn (flipSigns t) R)) (e : Sym ≃ Sym) :
    polarOn q (fun a => t (e.symm a)) (e '' R) (Series.relabel e '' U) =
      Series.relabel e '' polarOn q t R U := by
  refine Set.Subset.antisymm (fun y hy => ?_) ?_
  · have hU' : ∀ u ∈ Series.relabel e '' U,
        u.LiesOn (signedOn (flipSigns fun a => t (e.symm a)) (e '' R)) := by
      rintro _ ⟨u, hu, rfl⟩
      have := (hU u hu).relabel e
      rwa [relabelHeads_signedOn] at this
    have h := relabel_mem_polarOn hU' e.symm hy
    have hR : e.symm '' (e '' R) = R := e.symm_image_image R
    have hUU : Series.relabel e.symm '' (Series.relabel e '' U) = U := by
      rw [Set.image_image]
      simp only [Series.relabel_symm_relabel, Set.image_id']
    rw [hR, hUU, polarOn_congr q (t' := t) fun a _ => by simp] at h
    exact ⟨_, h, Series.relabel_relabel_symm e y⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact relabel_mem_polarOn hU e hx

/-- **Closures commute with relabelling.** -/
theorem closureOn_relabel {t : Sym → Sign} {R : Set Sym} {U : Set (Series Sym)}
    (hU : ∀ u ∈ U, u.LiesOn (signedOn t R)) (e : Sym ≃ Sym) :
    closureOn q (fun a => t (e.symm a)) (e '' R) (Series.relabel e '' U) =
      Series.relabel e '' closureOn q t R U := by
  have hU' : ∀ u ∈ U, u.LiesOn (signedOn (flipSigns (flipSigns t)) R) := by
    rwa [flipSigns_flipSigns]
  have hP : ∀ x ∈ polarOn q (flipSigns t) R U, x.LiesOn (signedOn (flipSigns t) R) :=
    fun x hx => hx.1
  rw [closureOn, closureOn, ← polarOn_relabel (t := t) (fun x hx => hP x hx) e,
    ← polarOn_relabel (t := flipSigns t) hU' e]
  rfl

/-! ## Closed predicates and types -/

/-- **A polar is closed** (Paper III at main 1bc4e5e9, Lemma 3.4 (LOG-017), item (2)). -/
theorem polarOn_closed {t : Sym → Sign} {R : Set Sym} {X : Set (Series Sym)}
    (hX : ∀ x ∈ X, x.LiesOn (signedOn (flipSigns t) R)) :
    closureOn q t R (polarOn q t R X) = polarOn q t R X := by
  have h := polarOn_closureOn (q := q) (t := flipSigns t) (R := R) (U := X) hX
  rw [closureOn, flipSigns_flipSigns] at h
  exact h

namespace Formula

variable {s : Sym → Sign} {V V' : Sym → Set (Series Sym)}

/-- **A type depends on its leaves only through their polars**: two families of generators whose
polars agree at each leaf give the same type. -/
theorem type_congr : ∀ {F : Formula Sym},
    (∀ a ∈ F.leaves, polarOn q (flipSigns s) {a} (V a) = polarOn q (flipSigns s) {a} (V' a)) →
    F.type q s V = F.type q s V'
  | .leaf a, h => by
    have ha := h a (Finset.mem_singleton_self a)
    show (closureOn q s {a} (V a), polarOn q (flipSigns s) {a} (V a)) =
      (closureOn q s {a} (V' a), polarOn q (flipSigns s) {a} (V' a))
    rw [closureOn, closureOn, ha]
  | .tensor G H, h => by
    have hG := type_congr (F := G) fun a ha => h a (Finset.mem_union_left _ ha)
    have hH := type_congr (F := H) fun a ha => h a (Finset.mem_union_right _ ha)
    show (closureOn q s ↑(G.leaves ∪ H.leaves) ((type q s V G).1 + (type q s V H).1),
        polarOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) ((type q s V G).1 + (type q s V H).1)) =
      (closureOn q s ↑(G.leaves ∪ H.leaves) ((type q s V' G).1 + (type q s V' H).1),
        polarOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) ((type q s V' G).1 + (type q s V' H).1))
    rw [hG, hH]
  | .par G H, h => by
    have hG := type_congr (F := G) fun a ha => h a (Finset.mem_union_left _ ha)
    have hH := type_congr (F := H) fun a ha => h a (Finset.mem_union_right _ ha)
    show (polarOn q s ↑(G.leaves ∪ H.leaves) ((type q s V G).2 + (type q s V H).2),
        closureOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) ((type q s V G).2 + (type q s V H).2)) =
      (polarOn q s ↑(G.leaves ∪ H.leaves) ((type q s V' G).2 + (type q s V' H).2),
        closureOn q (flipSigns s) ↑(G.leaves ∪ H.leaves) ((type q s V' G).2 + (type q s V' H).2))
    rw [hG, hH]

theorem points_congr {F : Formula Sym}
    (h : ∀ a ∈ F.leaves, polarOn q (flipSigns s) {a} (V a) = polarOn q (flipSigns s) {a} (V' a)) :
    F.points q s V = F.points q s V' := by
  rw [points, points, type_congr h]

theorem tests_congr {F : Formula Sym}
    (h : ∀ a ∈ F.leaves, polarOn q (flipSigns s) {a} (V a) = polarOn q (flipSigns s) {a} (V' a)) :
    F.tests q s V = F.tests q s V' := by
  rw [tests, tests, type_congr h]

end Formula

/-! ## Interpretations -/

/-- **An interpretation by tight types** (Paper III at main 1bc4e5e9, Definition 5.1 (LOG-046)):
for each atom, generators of the points of a tight type on the interface `{o}` with the sign
`+`. The type has the points `cl(G)` and the tests `pol(G)`; every tight type is of this form,
with its points as generators. -/
abbrev Interpretation (Atom : Type v) (Sym : Type u) : Type (max u v) := Atom → Set (Series Sym)

/-- The signs of the points of an atom's type on `{o}`. -/
def posSigns : Sym → Sign := fun _ => .pos

/-- The signs of its tests. -/
def negSigns : Sym → Sign := fun _ => .neg

omit [DecidableEq Sym] in
@[simp] theorem flipSigns_posSigns : flipSigns (posSigns : Sym → Sign) = negSigns := rfl

omit [DecidableEq Sym] in
@[simp] theorem flipSigns_negSigns : flipSigns (negSigns : Sym → Sign) = posSigns := rfl

variable {Atom : Type v}

/-- **The interpretations by tight types**: those whose generators lie on `{o}` with the sign `+`.
-/
def tightInterpretations (o : Sym) : Set (Interpretation Atom Sym) :=
  {I | ∀ α, ∀ g ∈ I α, g.LiesOn (signedOn posSigns {o})}

variable (q)

/-- The generators of an atom's type on `{o}` seen from a leaf of the sign `τ`: the generators of
its points at a leaf `α` (`τ = +`), and all its tests, the points of its dual, at a leaf `α*`. -/
def sideGenerators (o : Sym) (G : Set (Series Sym)) : Sign → Set (Series Sym)
  | .pos => G
  | .neg => polarOn q negSigns {o} G

/-- **The generators of the leaves** under an interpretation `I`: at a leaf `a`, those of the type
of its atom, or of its dual when the sign `s a` of its points is `-`, relabelled from `o` to `a`
along `Equiv.swap o a`. -/
def leafGenerators (o : Sym) (atom : Sym → Atom) (s : Sym → Sign) (I : Interpretation Atom Sym)
    (a : Sym) : Set (Series Sym) :=
  Series.relabel (Equiv.swap o a) '' sideGenerators q o (I (atom a)) (s a)

variable {q}

theorem swap_image_singleton (o a : Sym) : (Equiv.swap o a) '' {o} = {a} := by
  rw [Set.image_singleton, Equiv.swap_apply_left]

/-- The tests of a leaf `α`, of the sign `+`: the tests of the type of its atom, relabelled. -/
theorem tests_leaf_pos {o : Sym} {atom : Sym → Atom} {s : Sym → Sign} {I : Interpretation Atom Sym}
    (hI : I ∈ tightInterpretations o) {a : Sym} (ha : s a = .pos) :
    (Formula.leaf a).tests q s (leafGenerators q o atom s I) =
      Series.relabel (Equiv.swap o a) '' polarOn q negSigns {o} (I (atom a)) := by
  rw [Formula.tests_leaf, leafGenerators, ha, sideGenerators, ← swap_image_singleton o a,
    ← polarOn_relabel (t := negSigns) (hI (atom a)) (Equiv.swap o a)]
  exact polarOn_congr q (fun b hb => by
    rw [swap_image_singleton] at hb
    rw [Set.mem_singleton_iff.1 hb, flipSigns, ha]; rfl) _

/-- The points of a leaf `α`, of the sign `+`: the points of the type of its atom, relabelled. -/
theorem points_leaf_pos {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {I : Interpretation Atom Sym} (hI : I ∈ tightInterpretations o) {a : Sym} (ha : s a = .pos) :
    (Formula.leaf a).points q s (leafGenerators q o atom s I) =
      Series.relabel (Equiv.swap o a) '' closureOn q posSigns {o} (I (atom a)) := by
  rw [Formula.points_leaf, leafGenerators, ha, sideGenerators, ← swap_image_singleton o a,
    ← closureOn_relabel (t := posSigns) (hI (atom a)) (Equiv.swap o a)]
  exact closureOn_congr q (fun b hb => by
    rw [swap_image_singleton] at hb
    rw [Set.mem_singleton_iff.1 hb, ha]; rfl) _

/-- The points of a leaf `α*`, of the sign `-`: the tests of the type of its atom, relabelled. -/
theorem points_leaf_neg {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {I : Interpretation Atom Sym} (hI : I ∈ tightInterpretations o) {a : Sym} (ha : s a = .neg) :
    (Formula.leaf a).points q s (leafGenerators q o atom s I) =
      Series.relabel (Equiv.swap o a) '' polarOn q negSigns {o} (I (atom a)) := by
  have hP : ∀ x ∈ polarOn q negSigns {o} (I (atom a)), x.LiesOn (signedOn negSigns {o}) :=
    fun x hx => hx.1
  have hG : ∀ g ∈ I (atom a), g.LiesOn (signedOn (flipSigns negSigns) {o}) := hI (atom a)
  rw [Formula.points_leaf, leafGenerators, ha, sideGenerators, ← swap_image_singleton o a]
  conv_rhs => rw [← polarOn_closed hG]
  rw [← closureOn_relabel (t := negSigns) hP (Equiv.swap o a)]
  exact closureOn_congr q (fun b hb => by
    rw [swap_image_singleton] at hb
    rw [Set.mem_singleton_iff.1 hb, ha]; rfl) _

/-- The tests of a leaf `α*`, of the sign `-`: the points of the type of its atom, relabelled. -/
theorem tests_leaf_neg {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {I : Interpretation Atom Sym} {a : Sym} (ha : s a = .neg) :
    (Formula.leaf a).tests q s (leafGenerators q o atom s I) =
      Series.relabel (Equiv.swap o a) '' closureOn q posSigns {o} (I (atom a)) := by
  have hP : ∀ x ∈ polarOn q negSigns {o} (I (atom a)),
      x.LiesOn (signedOn (flipSigns posSigns) {o}) := fun x hx => hx.1
  rw [Formula.tests_leaf, leafGenerators, ha, sideGenerators, ← swap_image_singleton o a, closureOn,
    flipSigns_posSigns, ← polarOn_relabel (t := posSigns) hP (Equiv.swap o a)]
  exact polarOn_congr q (fun b hb => by
    rw [swap_image_singleton] at hb
    rw [Set.mem_singleton_iff.1 hb, flipSigns, ha]; rfl) _

/-! ## Uniform points -/

variable (q)

/-- **The uniform points of a formula** (Paper III at main 1bc4e5e9, Definition 5.1 (LOG-046)), for
a class `C` of interpretations: the series on the interface of the formula that are points of its
type in every interpretation of `C`. The leaves of the formula are symbols, with the atoms
`atom` and the signs `s` of their points: `+` at a leaf `α`, `-` at a leaf `α*`. -/
def uniformPoints (o : Sym) (atom : Sym → Atom) (s : Sym → Sign) (C : Set (Interpretation Atom Sym))
    (F : Formula Sym) : Set (Series Sym) :=
  {u | u.LiesOn (signedOn s ↑F.leaves) ∧
    ∀ I ∈ C, u ∈ F.points q s (leafGenerators q o atom s I)}

variable {q}

theorem mem_uniformPoints {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {C : Set (Interpretation Atom Sym)} {F : Formula Sym} {u : Series Sym} :
    u ∈ uniformPoints q o atom s C F ↔ u.LiesOn (signedOn s ↑F.leaves) ∧
      ∀ I ∈ C, u ∈ F.points q s (leafGenerators q o atom s I) :=
  Iff.rfl

/-- **A finite list of interpretations is a class**, such as the six interpretations of the
corollary "Six interpretations" or a pair: its uniform points are the series on the interface that
are points in each interpretation of the list. -/
theorem mem_uniformPoints_list {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {l : List (Interpretation Atom Sym)} {F : Formula Sym} {u : Series Sym} :
    u ∈ uniformPoints q o atom s {I | I ∈ l} F ↔ u.LiesOn (signedOn s ↑F.leaves) ∧
      ∀ I ∈ l, u ∈ F.points q s (leafGenerators q o atom s I) :=
  Iff.rfl

/-- More interpretations, fewer uniform points. -/
theorem uniformPoints_anti {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {C C' : Set (Interpretation Atom Sym)} (h : C ⊆ C') (F : Formula Sym) :
    uniformPoints q o atom s C' F ⊆ uniformPoints q o atom s C F :=
  fun _ hu => ⟨hu.1, fun I hI => hu.2 I (h hI)⟩

/-- **The uniform points are a polar** (Paper III at main 1bc4e5e9, Proposition 5.2 (LOG-047), item
(1), for tight types): the polar of the tests of the formula in all the interpretations of the
class. -/
theorem uniformPoints_eq_polarOn (o : Sym) (atom : Sym → Atom) (s : Sym → Sign)
    (C : Set (Interpretation Atom Sym)) (F : Formula Sym) :
    uniformPoints q o atom s C F =
      polarOn q s ↑F.leaves (⋃ I ∈ C, F.tests q s (leafGenerators q o atom s I)) := by
  ext u
  simp only [uniformPoints, polarOn, Set.mem_ofPred_eq, Set.mem_iUnion]
  refine and_congr_right fun hu => ⟨fun h x ⟨I, hI, hx⟩ => ?_, fun h I hI => ?_⟩
  · have := h I hI
    rw [Formula.points_eq_polarOn] at this
    exact this.2 x hx
  · rw [Formula.points_eq_polarOn]
    exact ⟨hu, fun x hx => h x ⟨I, hI, hx⟩⟩

/-- **The uniform points form a closed predicate** (Paper III at main 1bc4e5e9, Proposition 5.2
(LOG-047), item (1), for tight types). -/
theorem closureOn_uniformPoints (o : Sym) (atom : Sym → Atom) (s : Sym → Sign)
    (C : Set (Interpretation Atom Sym)) (F : Formula Sym) :
    closureOn q s ↑F.leaves (uniformPoints q o atom s C F) = uniformPoints q o atom s C F := by
  rw [uniformPoints_eq_polarOn]
  refine polarOn_closed fun x hx => ?_
  simp only [Set.mem_iUnion] at hx
  obtain ⟨I, -, hx⟩ := hx
  exact Formula.liesOn_of_mem_tests hx

/-- **A series that passes every test that a uniform point passes is a uniform point** (Paper III
at main 1bc4e5e9, Proposition 5.2 (LOG-047), item (1), second sentence, for tight types): if
`pol(u) ≤ pol(u')` on the interface of the formula, then `u'` is a uniform point with `u`. -/
theorem mem_uniformPoints_of_polarOn_subset {o : Sym} {atom : Sym → Atom} {s : Sym → Sign}
    {C : Set (Interpretation Atom Sym)} {F : Formula Sym} {u u' : Series Sym}
    (hu : u ∈ uniformPoints q o atom s C F) (hu' : u'.LiesOn (signedOn s ↑F.leaves))
    (h : polarOn q (flipSigns s) ↑F.leaves {u} ⊆ polarOn q (flipSigns s) ↑F.leaves {u'}) :
    u' ∈ uniformPoints q o atom s C F := by
  rw [uniformPoints_eq_polarOn] at hu ⊢
  refine ⟨hu', fun x hx => ?_⟩
  have hxu : x ∈ polarOn q (flipSigns s) ↑F.leaves {u} := by
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨I, -, hx'⟩ := hx
      exact Formula.liesOn_of_mem_tests hx'
    · rw [Set.mem_singleton_iff.1 hv, add_comm]
      exact hu.2 x hx
  have := (h hxu).2 u' (Set.mem_singleton u')
  rwa [add_comm] at this

end AtOne

end Contraction
