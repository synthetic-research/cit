import TranscendentalSyntaxMathlib.Algebra.FullSubgroupoids
import TranscendentalSyntaxMathlib.ContractionSystems.MapsAndEquivalences

/-!
# Comparing selections

Paper I (Structure) at main 63647c06, Section 4.3: Proposition 4.20 (*Comparing selections*,
`staging:prop:compare`, STR-402), with the proof of its appendix, for every contraction system
that satisfies (C2), selections with marks in `ℕ` and groupoids `X` over `R_k^L`: part (1); part
(2) but its last two sentences, on the groupoid of the pairs `(Γ, ξ)` and the sum over classes; and
part (3) but its last sentence, the converse under (R_L); with the definitions before it.

* `Selection.support`: the support `|σ| := (min(n, 1), Q)` of a selection. `AgreeOn`: two
  selections agree on a set of types `L`, they give the same number of marks to every two
  complementary types in `L` and require the same types of `L`. `SimpleOn`: `σ` agrees with `|σ|`
  on `L`; `simpleOn_iff`: no two complementary types in `L` have two marks or more.
* `OverTypes L X`: `X` lies over `R_k^L`, the types of its configurations lie in `L`;
  `overTypes_fam`, `overTypes_int`: so do its families and, under (C1), its executions.
* `intAgree`: **Proposition 4.20(1)**: for selections `σ` and `τ` that agree on `L`,
  `Int_σ(X) = Int_τ(X)`, a map over `R_k` with the identity bijections on residuals
  (`intAgree_pos`) that keeps weights and degrees (`intAgree_keeps`), is bijective on objects
  (`intAgree_bijective`) and is an equivalence (`intAgree_isEquivalence`).
* `forgetMarks`: forgetting marks, `U_σ : Int_σ(X) → Int_{|σ|}(X)`, `(Δ, c) ↦ Δ`.
  **Proposition 4.20(2)**: a map over `R_k` with the identity bijections on residuals
  (`forgetMarks_pos`), natural in `X` (`forgetMarks_naturality`), that keeps weights and degrees
  (`forgetMarks_keeps`), faithful (`forgetMarks_faithful`) and surjective on objects, each `Δ`
  being `U_σ(Δ, 1)` (`forgetMarks_surjective`, `Execution.unmark`).
* `forgetMarks_tfae`: **Proposition 4.20(3)**: `U_σ` is an equivalence exactly when it is an
  isomorphism, bijective on objects and full, exactly when `n(λ) ≤ 1` for every link `λ` of every
  object of `Int_{|σ|}(X)` (`MarksAtMostOne`); `forgetMarks_isEquivalence` is the last implication,
  and `marksAtMostOne_of_full` the converse through `Execution.markTwo`, the marks `2` at one link
  and `1` at the others. `marksAtMostOne_of_simpleOn`: this holds when `σ` is simple on `L`.
* `genericOver`: the generic groupoid `R_k^L`, the full subgroupoid of `R_k` on the
  configurations whose types lie in `L` (`TypesIn`), with every weight and degree `1`;
  `toGenericOver`: the map `p : X → R_k^L` over `R_k`. **Proposition 4.20(3)**: `U_σ` is an
  isomorphism at every groupoid over `R_k^L` if it is one at `R_k^L`
  (`forgetMarks_isEquivalence_of_genericOver`), as `Int_{|σ|}(p)` keeps links and their types
  (`marksAtMostOne_of_genericOver`).

Readings of the paper's text:
* "`Int_σ(X) = Int_{σ'}(X)`, with the same residuals, weights and degrees" in (1) is read as the
  map `intAgree`: the identity on families, matchings, marks, residuals and morphisms, bijective on
  objects and an equivalence, so an isomorphism of groupoids over `R_k`. In Lean an execution of
  `σ` is not one of `τ`, as it carries the bounds of its marks by `σ`.
* An isomorphism of groupoids is a functor bijective on objects and fully faithful; `U_σ` is
  faithful, so (3) asks it to be bijective on objects and full.
* "Natural in `X`" is the equation `U_σ ∘ Int_σ(G, a) = Int_{|σ|}(G, a) ∘ U_σ` of maps over `R_k`,
  for every map `(G, a) : X → X'` over `R_k`, with the maps of Lemma "Maps and equivalences"(2).
* "It is an isomorphism at every groupoid over `R_k^L` if it is one at `R_k^L`" is proved for
  equivalences, which (3) shows are the isomorphisms. `R_k^L` has the universes of `R_k`; `X` may
  have any.
* The paper's selections `𝗌 = (𝗇, 𝖰)` and `𝗌'` are written `σ` and `τ`, as in the rest of the
  library, with the marks `n = σ.marks`, in `ℕ` as in `Algebra/Selections.lean`, and the
  requirement `Q = σ.required`.

By hand remain, in (2), the groupoid of the pairs `(Γ, ξ)`, equivalent to the discrete groupoid on
the markings of `Δ`, and `∑_{[Γ]} 1/|Aut(Γ)| = N_σ(Δ)/|Aut(Δ)|`; in (3), that under (R_L) both
hold only if `σ` is simple on `L`; and (4).

The proofs are the paper's.

The package declarations used are `Selection` with its fields `marks` and `required`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `GroupoidOver` with its fields `proj`,
`weight`, `degree`, `weight_eq_of_hom` and `degree_eq_of_hom`, `GroupoidOver.Bundled` with its
fields `Obj` and `over`, `MapOver` with its fields `functor` and `iso`, `MapOver.comp` and
`MapOver.Keeps` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `FullSubgroupoid` and
`FullSubgroupoid.incl` (`TranscendentalSyntaxMathlib/Algebra/FullSubgroupoids.lean`);
`ContractionSystem` with its fields `Compl` and `typ`, `Configurations` with its fields `S` and
`C`, `ConfigurationHom.toEquiv`, `hom_ext`, `Natural`, `TypesKept`,
`ContractionSystem.GroupoidOver`, `ContractionSystem.MapOver` and `sym2Equiv`
(`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`); `prod`
(`TranscendentalSyntaxMathlib/ContractionSystems/ProductsOfFamilies.lean`); `Marked` with its
fields `y`, `N`, `c`, `res`, `isMatching`, `contract_eq`, `complete`, `one_le`, `le_marks` and
`eq_zero`, `Marked.Hom` with its fields `base`, `map_N` and `map_c`, `Marked.ext`,
`Marked.hom_ext`, `MapOver.pos`, `pairTypes` and `pairTypes_toEquiv`
(`TranscendentalSyntaxMathlib/ContractionSystems/MarkedMatchings.lean`); `Family`, `Family.Pos`,
`typ_prod`, `fam`, `famMap`, `Execution` with its fields `toMarked` and `connected`, `int`,
`intMapObj` and `intMap` (`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`); and
`Execution.ext` and `MapOver.ext_pos`
(`TranscendentalSyntaxMathlib/ContractionSystems/MapsAndEquivalences.lean`). No core declaration
is used.
-/

open CategoryTheory

universe u v w w' x x' y y'

namespace Contraction

namespace Selection

variable {Ty : Type*}

/-- **The support** `|σ| := (min(n, 1), Q)` of a selection `σ = (n, Q)` (Paper I, before
Proposition 4.20, `staging:prop:compare`): one mark on each pair that `σ` marks, and the same
required types. -/
def support (σ : Selection ℕ Ty) : Selection ℕ Ty :=
  ⟨fun e => min (σ.marks e) 1, σ.required⟩

/-- The marks of the support are `min(n, 1)`. -/
@[simp] theorem support_marks (σ : Selection ℕ Ty) (e : Sym2 Ty) :
    σ.support.marks e = min (σ.marks e) 1 :=
  rfl

/-- The support requires the types that `σ` requires. -/
@[simp] theorem support_required (σ : Selection ℕ Ty) : σ.support.required = σ.required :=
  rfl

end Selection

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  (K : ContractionSystem Sym Ty Conf)

/-! ## Agreement and simplicity -/

/-- Two selections **agree on** a set of types `L` (Paper I, before Proposition 4.20,
`staging:prop:compare`, STR-402): they give the same number of marks to every two complementary
types in `L`, possibly equal, and they require the same types of `L`. -/
def AgreeOn (L : Set Ty) (σ τ : Selection ℕ Ty) : Prop :=
  (∀ a ∈ L, a ∈ σ.required ↔ a ∈ τ.required) ∧
    ∀ a ∈ L, ∀ b ∈ L, K.Compl a b → σ.marks s(a, b) = τ.marks s(a, b)

/-- A selection is **simple on** `L` (Paper I, before Proposition 4.20) when it agrees with its
support on `L`. -/
def SimpleOn (L : Set Ty) (σ : Selection ℕ Ty) : Prop :=
  K.AgreeOn L σ σ.support

variable {K}

/-- Every selection agrees with itself. -/
theorem AgreeOn.refl (L : Set Ty) (σ : Selection ℕ Ty) : K.AgreeOn L σ σ :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ => rfl⟩

/-- Agreement is symmetric. -/
theorem AgreeOn.symm {L : Set Ty} {σ τ : Selection ℕ Ty} (h : K.AgreeOn L σ τ) :
    K.AgreeOn L τ σ :=
  ⟨fun a ha => (h.1 a ha).symm, fun a ha b hb hab => (h.2 a ha b hb hab).symm⟩

/-- Agreement is transitive. -/
theorem AgreeOn.trans {L : Set Ty} {σ τ ρ : Selection ℕ Ty} (h : K.AgreeOn L σ τ)
    (h' : K.AgreeOn L τ ρ) : K.AgreeOn L σ ρ :=
  ⟨fun a ha => (h.1 a ha).trans (h'.1 a ha),
    fun a ha b hb hab => (h.2 a ha b hb hab).trans (h'.2 a ha b hb hab)⟩

/-- A selection is simple on `L` exactly when no two complementary types in `L` have two marks or
more. -/
theorem simpleOn_iff {L : Set Ty} {σ : Selection ℕ Ty} :
    K.SimpleOn L σ ↔ ∀ a ∈ L, ∀ b ∈ L, K.Compl a b → σ.marks s(a, b) ≤ 1 := by
  refine ⟨fun h a ha b hb hab => ?_, fun h => ⟨fun _ _ => Iff.rfl, fun a ha b hb hab => ?_⟩⟩
  · have e := h.2 a ha b hb hab
    rw [Selection.support_marks] at e
    omega
  · rw [Selection.support_marks]
    have e := h a ha b hb hab
    omega

/-! ## Groupoids over `R_k^L` -/

/-- A groupoid over `R_k` **lies over `R_k^L`** (Paper I, Section 4.1, the paragraph "The groupoid
of configurations") when the types of its configurations lie in `L`. -/
def OverTypes (L : Set Ty) (X : GroupoidOver.{u, v, w, w', x, x'} K) : Prop :=
  ∀ (z : X.Obj) (r : (X.over.proj.obj z).S), K.typ (X.over.proj.obj z).C r ∈ L

/-- The families of a groupoid over `R_k^L` lie over `R_k^L`: the types of a product are those of
its factors. -/
theorem overTypes_fam {L : Set Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}
    (hX : OverTypes L X) : OverTypes L (fam X) := fun F r => by
  show K.typ (K.prod _ _) r ∈ L
  rw [K.typ_prod]
  exact hX _ _

/-- Under (C1), the executions of a groupoid over `R_k^L` lie over `R_k^L`: the types of a
residual are those of the family at the positions left. -/
theorem overTypes_int (h1 : K.TypesKept) (h2 : K.Natural) (σ : Selection ℕ Ty) {L : Set Ty}
    {X : GroupoidOver.{u, v, w, w', x, x'} K} (hX : OverTypes L X) :
    OverTypes L (int h2 σ X) := fun e r => by
  show K.typ e.toMarked.res r ∈ L
  rw [h1 e.toMarked.isMatching _ e.toMarked.contract_eq]
  exact overTypes_fam hX _ _

/-- The types of a pair of a family of `X` are those of the members at its two positions. -/
theorem pairTypes_fam {X : GroupoidOver.{u, v, w, w', x, x'} K} (F : Family X)
    (a b : F.Pos) :
    K.pairTypes ((fam X).over.proj.obj F).C s(a, b) =
      s(K.typ (X.over.proj.obj (F.member a.1)).C a.2,
        K.typ (X.over.proj.obj (F.member b.1)).C b.2) :=
  (congrArg₂ (fun p q => s(p, q)) (K.typ_prod _ a) (K.typ_prod _ b) :)

/-- A pair of a matching of a family of a groupoid over `R_k^L` joins two complementary types in
`L`. -/
theorem exists_pairTypes_of_mem {L : Set Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}
    (hX : OverTypes L X) {σ : Selection ℕ Ty} (z : K.Marked σ (fam X)) {t : Sym2 z.y.Pos}
    (ht : t ∈ z.N) : ∃ a ∈ L, ∃ b ∈ L, K.Compl a b ∧
      K.pairTypes ((fam X).over.proj.obj z.y).C t = s(a, b) := by
  obtain ⟨a, b, -, rfl, hab⟩ := z.isMatching.1 t ht
  exact ⟨_, overTypes_fam hX _ a, _, overTypes_fam hX _ b, hab, rfl⟩

/-! ## Proposition 4.20(1): selections that agree on `L` -/

section Agree

variable {L : Set Ty} {σ τ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- An execution of `σ` read as one of a selection `τ` that agrees with `σ` on `L`, for `X` over
`R_k^L`: the same family, matching, marks and residual. -/
def Execution.agree (hX : OverTypes L X) (h : K.AgreeOn L σ τ) (e : Execution σ X) :
    Execution τ X where
  toMarked :=
    { y := e.toMarked.y
      N := e.toMarked.N
      c := e.toMarked.c
      res := e.toMarked.res
      isMatching := e.toMarked.isMatching
      contract_eq := e.toMarked.contract_eq
      complete := fun r hr => e.toMarked.complete r ((h.1 _ (overTypes_fam hX _ r)).2 hr)
      one_le := e.toMarked.one_le
      le_marks := fun t ht => by
        obtain ⟨a, ha, b, hb, hab, e'⟩ := exists_pairTypes_of_mem hX e.toMarked ht
        have hle := e.toMarked.le_marks t ht
        rw [e'] at hle ⊢
        rwa [← h.2 a ha b hb hab]
      eq_zero := e.toMarked.eq_zero }
  connected := e.connected

/-- Reading an execution into a selection that agrees on `L`, and back, gives it again. -/
theorem Execution.agree_agree (hX : OverTypes L X) (h : K.AgreeOn L σ τ) (e : Execution σ X) :
    (e.agree hX h).agree hX h.symm = e :=
  rfl

variable (h2 : K.Natural)

/-- **Proposition 4.20(1)** (Paper I, `staging:prop:compare`, STR-402): for selections `σ` and
`τ` that agree on `L` and `X` over `R_k^L`, `Int_σ(X)` read as `Int_τ(X)`: the identity on
families, matchings, marks and morphisms, with the identity bijections on residuals. -/
noncomputable def intAgree (hX : OverTypes L X) (h : K.AgreeOn L σ τ) :
    MapOver (int h2 σ X) (int h2 τ X) where
  functor :=
    { obj := Execution.agree hX h
      map := fun {e e'} f =>
        let g : Marked.Hom e.toMarked e'.toMarked := f
        (⟨g.base, g.map_N, g.map_c⟩ :
          Marked.Hom (e.agree hX h).toMarked (e'.agree hX h).toMarked)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  iso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    ContractionSystem.hom_ext <| Equiv.ext fun _ => rfl

/-- The bijections of `intAgree` on residuals are identities: the residuals are the same. -/
theorem intAgree_pos (hX : OverTypes L X) (h : K.AgreeOn L σ τ) (e : (int h2 σ X).Obj)
    (r : ((int h2 σ X).over.proj.obj e).S) : (intAgree h2 hX h).pos e r = r :=
  rfl

/-- `intAgree` keeps weights and degrees. -/
theorem intAgree_keeps (hX : OverTypes L X) (h : K.AgreeOn L σ τ) :
    (intAgree h2 hX h).Keeps :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- `intAgree` is bijective on objects, with the inverse `intAgree` back. -/
theorem intAgree_bijective (hX : OverTypes L X) (h : K.AgreeOn L σ τ) :
    Function.Bijective (intAgree h2 hX h).functor.obj :=
  ⟨fun _ _ he => congrArg (Execution.agree hX h.symm) he,
    fun e' => ⟨e'.agree hX h.symm, rfl⟩⟩

/-- `intAgree` is full. -/
instance intAgree_full (hX : OverTypes L X) (h : K.AgreeOn L σ τ) :
    (intAgree h2 hX h).functor.Full where
  map_surjective {e e'} f :=
    ⟨(⟨f.base, f.map_N, f.map_c⟩ : Marked.Hom e.toMarked e'.toMarked), rfl⟩

/-- `intAgree` is faithful. -/
instance intAgree_faithful (hX : OverTypes L X) (h : K.AgreeOn L σ τ) :
    (intAgree h2 hX h).functor.Faithful where
  map_injective {_ _} {f g} hfg := Marked.hom_ext (by
    have hb := congrArg Marked.Hom.base hfg
    exact hb)

/-- `intAgree` is essentially surjective, being surjective on objects. -/
instance intAgree_essSurj (hX : OverTypes L X) (h : K.AgreeOn L σ τ) :
    (intAgree h2 hX h).functor.EssSurj where
  mem_essImage e' := ⟨e'.agree hX h.symm, ⟨Iso.refl _⟩⟩

/-- `intAgree` is an equivalence of groupoids. -/
instance (hX : OverTypes L X) (h : K.AgreeOn L σ τ) :
    (intAgree h2 hX h).functor.IsEquivalence where

/-- **Proposition 4.20(1)**: `intAgree` is an equivalence over `R_k`; it is bijective on objects
(`intAgree_bijective`), so an isomorphism of groupoids. -/
theorem intAgree_isEquivalence (hX : OverTypes L X) (h : K.AgreeOn L σ τ) :
    (intAgree h2 hX h).functor.IsEquivalence :=
  inferInstance

end Agree

/-! ## Proposition 4.20(2): forgetting marks -/

section Forget

variable {σ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}
  {X' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- `U_σ(Δ, c) = Δ`: an execution of `σ` with its marks forgotten, an execution of `|σ|` whose
marks are all `1`. -/
def Execution.forgetMarks (e : Execution σ X) : Execution σ.support X where
  toMarked :=
    { y := e.toMarked.y
      N := e.toMarked.N
      c := fun t => min (e.toMarked.c t) 1
      res := e.toMarked.res
      isMatching := e.toMarked.isMatching
      contract_eq := e.toMarked.contract_eq
      complete := e.toMarked.complete
      one_le := fun t ht => by
        have := e.toMarked.one_le t ht
        omega
      le_marks := fun t ht => by
        have := e.toMarked.le_marks t ht
        rw [Selection.support_marks]
        omega
      eq_zero := fun t ht => by
        rw [e.toMarked.eq_zero t ht]
        rfl }
  connected := e.connected

/-- An execution of `|σ|` read as one of `σ`, with the same marks, all `1`: the object `(Δ, 1)`
above `Δ`. -/
def Execution.unmark (Δ : Execution σ.support X) : Execution σ X where
  toMarked :=
    { y := Δ.toMarked.y
      N := Δ.toMarked.N
      c := Δ.toMarked.c
      res := Δ.toMarked.res
      isMatching := Δ.toMarked.isMatching
      contract_eq := Δ.toMarked.contract_eq
      complete := Δ.toMarked.complete
      one_le := Δ.toMarked.one_le
      le_marks := fun t ht => by
        have := Δ.toMarked.le_marks t ht
        rw [Selection.support_marks] at this
        omega
      eq_zero := Δ.toMarked.eq_zero }
  connected := Δ.connected

/-- The marks of an execution of `|σ|` are at most `1`. -/
theorem Execution.c_le_one (Δ : Execution σ.support X) (t : Sym2 Δ.toMarked.y.Pos) :
    Δ.toMarked.c t ≤ 1 := by
  by_cases ht : t ∈ Δ.toMarked.N
  · have := Δ.toMarked.le_marks t ht
    rw [Selection.support_marks] at this
    omega
  · rw [Δ.toMarked.eq_zero t ht]
    exact Nat.zero_le 1

/-- Every execution `Δ` of `|σ|` is `U_σ(Δ, 1)`. -/
theorem Execution.forgetMarks_unmark (Δ : Execution σ.support X) : Δ.unmark.forgetMarks = Δ :=
  Execution.ext <| Marked.ext rfl HEq.rfl <| heq_of_eq <| funext fun t => by
    show min (Δ.toMarked.c t) 1 = Δ.toMarked.c t
    have := Δ.c_le_one t
    omega

variable (h2 : K.Natural)

/-- **Forgetting marks** (Paper I, before Proposition 4.20): `U_σ : Int_σ(X) → Int_{|σ|}(X)`,
`(Δ, c) ↦ Δ`, `g ↦ g`, with the identity bijections on residuals. -/
noncomputable def forgetMarks : MapOver (int h2 σ X) (int h2 σ.support X) where
  functor :=
    { obj := Execution.forgetMarks
      map := fun {e e'} f =>
        let g : Marked.Hom e.toMarked e'.toMarked := f
        (⟨g.base, g.map_N, fun t => congrArg (fun n => min n 1) (g.map_c t)⟩ :
          Marked.Hom e.forgetMarks.toMarked e'.forgetMarks.toMarked)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  iso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    ContractionSystem.hom_ext <| Equiv.ext fun _ => rfl

/-- **Proposition 4.20(2)**: the bijections of `U_σ` on residuals are identities. -/
theorem forgetMarks_pos (e : (int h2 σ X).Obj) (r : ((int h2 σ X).over.proj.obj e).S) :
    (forgetMarks h2).pos e r = r :=
  rfl

/-- **Proposition 4.20(2)**: `U_σ` keeps weights and degrees. -/
theorem forgetMarks_keeps : (forgetMarks h2 (σ := σ) (X := X)).Keeps :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Proposition 4.20(2)**: `U_σ` is faithful. -/
instance forgetMarks_faithful : (forgetMarks h2 (σ := σ) (X := X)).functor.Faithful where
  map_injective {_ _} {f g} hfg := Marked.hom_ext (by
    have hb := congrArg Marked.Hom.base hfg
    exact hb)

/-- **Proposition 4.20(2)**: `U_σ` is surjective on objects, each `Δ` being `U_σ(Δ, 1)`. -/
theorem forgetMarks_surjective :
    Function.Surjective (forgetMarks h2 (σ := σ) (X := X)).functor.obj :=
  fun Δ => ⟨Δ.unmark, Δ.forgetMarks_unmark⟩

/-- **Proposition 4.20(2)**: `U_σ` is natural in maps `X → X'` over `R_k`. -/
theorem forgetMarks_naturality (F : MapOver X X') :
    (intMap F h2 σ).comp (forgetMarks h2) = (forgetMarks h2).comp (intMap F h2 σ.support) :=
  MapOver.ext_pos rfl fun _ _ => HEq.rfl

/-! ## Proposition 4.20(3): when forgetting marks is an equivalence -/

/-- `n(λ) ≤ 1` for every link `λ` of every object of `Int_{|σ|}(X)`. -/
def MarksAtMostOne (σ : Selection ℕ Ty) (X : GroupoidOver.{u, v, w, w', x, x'} K) : Prop :=
  ∀ (Δ : Execution σ.support X), ∀ t ∈ Δ.toMarked.N,
    σ.marks (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t) ≤ 1

/-- When `n(λ) ≤ 1` on links, the marks of an execution of `σ` are at most `1`. -/
theorem Execution.c_le_one_of_marksAtMostOne (hm : MarksAtMostOne σ X) (e : Execution σ X)
    (t : Sym2 e.toMarked.y.Pos) : e.toMarked.c t ≤ 1 := by
  by_cases ht : t ∈ e.toMarked.N
  · exact (e.toMarked.le_marks t ht).trans (hm e.forgetMarks t ht)
  · rw [e.toMarked.eq_zero t ht]
    exact Nat.zero_le 1

/-- When `n(λ) ≤ 1` on links, every execution of `σ` is `(U_σ(Γ), 1)`. -/
theorem Execution.unmark_forgetMarks (hm : MarksAtMostOne σ X) (e : Execution σ X) :
    e.forgetMarks.unmark = e :=
  Execution.ext <| Marked.ext rfl HEq.rfl <| heq_of_eq <| funext fun t => by
    show min (e.toMarked.c t) 1 = e.toMarked.c t
    have := e.c_le_one_of_marksAtMostOne hm t
    omega

/-- **Proposition 4.20(3)**: when `n(λ) ≤ 1` for every link `λ` of every object of
`Int_{|σ|}(X)`, `U_σ` is bijective on objects. -/
theorem forgetMarks_bijective (hm : MarksAtMostOne σ X) :
    Function.Bijective (forgetMarks h2 (σ := σ) (X := X)).functor.obj :=
  ⟨fun e e' he => by
      rw [← e.unmark_forgetMarks hm, ← e'.unmark_forgetMarks hm]
      exact congrArg Execution.unmark he,
    forgetMarks_surjective h2⟩

/-- **Proposition 4.20(3)**: when `n(λ) ≤ 1` for every link `λ` of every object of
`Int_{|σ|}(X)`, `U_σ` is full. -/
theorem forgetMarks_full (hm : MarksAtMostOne σ X) :
    (forgetMarks h2 (σ := σ) (X := X)).functor.Full where
  map_surjective {e e'} f :=
    ⟨(⟨f.base, f.map_N, fun t => by
        have hf : min (e'.toMarked.c (Sym2.map ((fam X).over.proj.map f.base).toEquiv t)) 1 =
            min (e.toMarked.c t) 1 := f.map_c t
        rwa [Nat.min_eq_left (e'.c_le_one_of_marksAtMostOne hm _),
          Nat.min_eq_left (e.c_le_one_of_marksAtMostOne hm t)] at hf⟩ :
        Marked.Hom e.toMarked e'.toMarked), rfl⟩

/-- The marks of an execution of `|σ|` are `1` on its links. -/
theorem Execution.c_eq_one (Δ : Execution σ.support X) {t : Sym2 Δ.toMarked.y.Pos}
    (ht : t ∈ Δ.toMarked.N) : Δ.toMarked.c t = 1 := by
  have := Δ.toMarked.one_le t ht
  have := Δ.c_le_one t
  omega

open Classical in
/-- An execution `Δ` of `|σ|` with the mark `2` at one link `t₀` and `1` at the others, an
execution of `σ` when `n(t₀) ≥ 2`. -/
noncomputable def Execution.markTwo (Δ : Execution σ.support X) {t₀ : Sym2 Δ.toMarked.y.Pos}
    (ht₀ : t₀ ∈ Δ.toMarked.N)
    (h₂ : 2 ≤ σ.marks (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t₀)) :
    Execution σ X where
  toMarked :=
    { y := Δ.toMarked.y
      N := Δ.toMarked.N
      c := fun t => if t = t₀ then 2 else Δ.toMarked.c t
      res := Δ.toMarked.res
      isMatching := Δ.toMarked.isMatching
      contract_eq := Δ.toMarked.contract_eq
      complete := Δ.toMarked.complete
      one_le := fun t ht => by
        split_ifs
        · exact Nat.le_succ 1
        · exact Δ.toMarked.one_le t ht
      le_marks := fun t ht => by
        split_ifs with h
        · subst h
          exact h₂
        · have := Δ.toMarked.le_marks t ht
          rw [Selection.support_marks] at this
          omega
      eq_zero := fun t ht => by
        have hne : t ≠ t₀ := fun h => ht (h ▸ ht₀)
        simp only [hne, ↓reduceIte]
        exact Δ.toMarked.eq_zero t ht }
  connected := Δ.connected

/-- `markTwo` has the mark `2` at `t₀`. -/
theorem Execution.markTwo_c_self (Δ : Execution σ.support X) {t₀ : Sym2 Δ.toMarked.y.Pos}
    (ht₀ : t₀ ∈ Δ.toMarked.N)
    (h₂ : 2 ≤ σ.marks (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t₀)) :
    (Δ.markTwo ht₀ h₂).toMarked.c t₀ = 2 := by
  simp [Execution.markTwo]

/-- `markTwo` has the marks of `Δ` away from `t₀`. -/
theorem Execution.markTwo_c_of_ne (Δ : Execution σ.support X) {t₀ : Sym2 Δ.toMarked.y.Pos}
    (ht₀ : t₀ ∈ Δ.toMarked.N)
    (h₂ : 2 ≤ σ.marks (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t₀))
    {t : Sym2 Δ.toMarked.y.Pos} (h : t ≠ t₀) :
    (Δ.markTwo ht₀ h₂).toMarked.c t = Δ.toMarked.c t := by
  simp [Execution.markTwo, h]

/-- `U_σ` forgets the mark `2` of `markTwo`: it sends `(Δ, d)` to `Δ`. -/
theorem Execution.forgetMarks_markTwo (Δ : Execution σ.support X) {t₀ : Sym2 Δ.toMarked.y.Pos}
    (ht₀ : t₀ ∈ Δ.toMarked.N)
    (h₂ : 2 ≤ σ.marks (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t₀)) :
    (Δ.markTwo ht₀ h₂).forgetMarks = Δ :=
  Execution.ext <| Marked.ext rfl HEq.rfl <| heq_of_eq <| funext fun t => by
    show min ((Δ.markTwo ht₀ h₂).toMarked.c t) 1 = Δ.toMarked.c t
    by_cases h : t = t₀
    · have h₁ : (Δ.markTwo ht₀ h₂).toMarked.c t = 2 := by
        rw [h]
        exact Δ.markTwo_c_self ht₀ h₂
      have h₃ : Δ.toMarked.c t = 1 := by
        rw [h]
        exact Δ.c_eq_one ht₀
      omega
    · rw [Δ.markTwo_c_of_ne ht₀ h₂ h]
      have := Δ.c_le_one t
      omega

/-- **Proposition 4.20(3)**, the converse: if `U_σ` is full, then `n(λ) ≤ 1` for every link `λ`
of every object `Δ` of `Int_{|σ|}(X)`. Otherwise, with `d` marking a link `t₀` with `2` and the
others with `1`, `U_σ(Δ, 1) = Δ = U_σ(Δ, d)`, but no morphism `(Δ, 1) → (Δ, d)` exists: it
would carry a link marked `1` to `t₀`, marked `2`. -/
theorem marksAtMostOne_of_full (hf : (forgetMarks h2 (σ := σ) (X := X)).functor.Full) :
    MarksAtMostOne σ X := by
  intro Δ t₀ ht₀
  by_contra hlt
  have h₂ : 2 ≤ σ.marks (K.pairTypes ((fam X).over.proj.obj Δ.toMarked.y).C t₀) := by omega
  have heq : Δ.unmark.forgetMarks = (Δ.markTwo ht₀ h₂).forgetMarks :=
    Δ.forgetMarks_unmark.trans (Δ.forgetMarks_markTwo ht₀ h₂).symm
  obtain ⟨g, -⟩ := hf.map_surjective (X := Δ.unmark) (Y := Δ.markTwo ht₀ h₂) (eqToHom heq)
  let s : Δ.toMarked.y.Pos ≃ Δ.toMarked.y.Pos := ((fam X).over.proj.map g.base).toEquiv
  have hmem : Sym2.map s.symm t₀ ∈ Δ.toMarked.N := by
    have hN : Δ.toMarked.N.map (sym2Equiv s).toEmbedding = Δ.toMarked.N := g.map_N
    rw [← hN] at ht₀
    obtain ⟨t, ht, hts⟩ := Finset.mem_map.1 ht₀
    have : Sym2.map s t = t₀ := hts
    rw [← this, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id]
    exact ht
  have hst : Sym2.map s (Sym2.map s.symm t₀) = t₀ := by
    rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]
  have h21 : (2 : ℕ) = 1 :=
    calc (2 : ℕ) = (Δ.markTwo ht₀ h₂).toMarked.c t₀ := (Δ.markTwo_c_self ht₀ h₂).symm
      _ = (Δ.markTwo ht₀ h₂).toMarked.c (Sym2.map s (Sym2.map s.symm t₀)) :=
          congrArg (Δ.markTwo ht₀ h₂).toMarked.c hst.symm
      _ = Δ.toMarked.c (Sym2.map s.symm t₀) := g.map_c _
      _ = 1 := Δ.c_eq_one hmem
  omega

/-- **Proposition 4.20(3)**: `U_σ` is an equivalence exactly when it is an isomorphism, bijective
on objects and full, exactly when `n(λ) ≤ 1` for every link `λ` of every object of
`Int_{|σ|}(X)`. -/
theorem forgetMarks_tfae :
    [(forgetMarks h2 (σ := σ) (X := X)).functor.IsEquivalence,
      Function.Bijective (forgetMarks h2 (σ := σ) (X := X)).functor.obj ∧
        (forgetMarks h2 (σ := σ) (X := X)).functor.Full,
      MarksAtMostOne σ X].TFAE := by
  tfae_have 1 → 3 := fun h => marksAtMostOne_of_full h2 h.full
  tfae_have 3 → 2 := fun hm => ⟨forgetMarks_bijective h2 hm, forgetMarks_full h2 hm⟩
  tfae_have 2 → 1 := fun ⟨hb, hfull⟩ =>
    { faithful := inferInstance
      full := hfull
      essSurj := ⟨fun Δ => ⟨_, ⟨eqToIso ((hb.2 Δ).choose_spec)⟩⟩⟩ }
  tfae_finish

/-- **Proposition 4.20(3)**: when `n(λ) ≤ 1` for every link `λ` of every object of
`Int_{|σ|}(X)`, `U_σ` is an equivalence. -/
theorem forgetMarks_isEquivalence (hm : MarksAtMostOne σ X) :
    (forgetMarks h2 (σ := σ) (X := X)).functor.IsEquivalence :=
  ((forgetMarks_tfae h2 (σ := σ) (X := X)).out 3 1).1 hm

/-- **Proposition 4.20(3)**: for `X` over `R_k^L`, `n(λ) ≤ 1` for every link `λ` of every object
of `Int_{|σ|}(X)` when `σ` is simple on `L`, so `U_σ` is then an isomorphism. -/
theorem marksAtMostOne_of_simpleOn {L : Set Ty} (hX : OverTypes L X) (hσ : K.SimpleOn L σ) :
    MarksAtMostOne σ X := fun Δ _ ht => by
  obtain ⟨a, ha, b, hb, hab, e⟩ := exists_pairTypes_of_mem hX Δ.toMarked ht
  rw [e]
  exact simpleOn_iff.1 hσ a ha b hb hab

end Forget

/-! ## Proposition 4.20(3): the generic groupoid `R_k^L` -/

section Generic

variable (K) in
/-- The configurations of `R_k` whose types all lie in `L`. -/
def TypesIn (L : Set Ty) (C : K.Configurations) : Prop :=
  ∀ r, K.typ C.C r ∈ L

variable (K) in
/-- **The generic groupoid `R_k^L`** (Paper I, Section 4.1 and before Proposition 4.20): the full
subgroupoid of `R_k` on the configurations whose types lie in `L`, over `R_k` by its inclusion, with
every weight and degree `1`. -/
def genericOver (L : Set Ty) : GroupoidOver.{u, v, w, w', max (u + 1) v, u} K where
  Obj := FullSubgroupoid K.Configurations (K.TypesIn L)
  «over» :=
    { proj := FullSubgroupoid.incl _ _
      weight := fun _ => 1
      degree := fun _ => 1
      weight_eq_of_hom := fun _ => rfl
      degree_eq_of_hom := fun _ => rfl }

/-- `R_k^L` lies over `R_k^L`. -/
theorem overTypes_genericOver (L : Set Ty) : OverTypes L (genericOver K L) :=
  fun z r => z.2 r

variable {L : Set Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- **The map `p : X → R_k^L`** over `R_k` of a groupoid over `R_k^L` (Paper I, before
Proposition 4.20): its functor `p`, with the identity isomorphism. -/
def toGenericOver (hX : OverTypes L X) : MapOver X (genericOver K L) where
  functor :=
    { obj := fun z => (⟨X.over.proj.obj z, hX z⟩ : {C : K.Configurations // K.TypesIn L C})
      map := fun f => InducedCategory.homMk (X.over.proj.map f)
      map_id := fun z => InducedCategory.hom_ext (X.over.proj.map_id z)
      map_comp := fun f g => InducedCategory.hom_ext (X.over.proj.map_comp f g) }
  iso := Iso.refl _

variable (h2 : K.Natural) {σ : Selection ℕ Ty}

include h2 in
/-- **Proposition 4.20(3)**: if `n(λ) ≤ 1` for every link `λ` of every object of
`Int_{|σ|}(R_k^L)`, then for every groupoid `X` over `R_k^L`: `p` carries the links of an object of
`Int_{|σ|}(X)` to links of one of `Int_{|σ|}(R_k^L)` with the same types. -/
theorem marksAtMostOne_of_genericOver (hX : OverTypes L X)
    (h : MarksAtMostOne σ (genericOver K L)) : MarksAtMostOne σ X := by
  intro Δ t ht
  have hmem : Sym2.map ((famMap (toGenericOver hX)).pos Δ.toMarked.y) t ∈
      (intMapObj (toGenericOver hX) h2 σ.support Δ).toMarked.N :=
    Finset.mem_map_of_mem _ ht
  have e := pairTypes_toEquiv ((famMap (toGenericOver hX)).iso.hom.app Δ.toMarked.y) t
  rw [← e]
  exact h _ _ hmem

/-- **Proposition 4.20(3)**: `U_σ` is an isomorphism at every groupoid over `R_k^L` if it is one
at `R_k^L`; by `forgetMarks_tfae`, an equivalence is one. -/
theorem forgetMarks_isEquivalence_of_genericOver (hX : OverTypes L X)
    (h : (forgetMarks h2 (σ := σ) (X := genericOver K L)).functor.IsEquivalence) :
    (forgetMarks h2 (σ := σ) (X := X)).functor.IsEquivalence :=
  forgetMarks_isEquivalence h2
    (marksAtMostOne_of_genericOver h2 hX (marksAtMostOne_of_full h2 h.full))

end Generic

end ContractionSystem

end Contraction
