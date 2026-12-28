import TranscendentalSyntaxMathlib.Algebra.FibredCardinality
import TranscendentalSyntaxMathlib.Algebra.PolynomialExtensions

/-!
# The shapes of an extension

Paper I (Structure) at main c21fa109: the functor from an extension to its shapes, from Section
"Execution is a polynomial functor" (the paragraph after Lemma "Fibred cardinality", STR-100);
and the locally finite polynomials with the first claim of Theorem "Counts compose" (STR-127),
from Section "What a context can see", subsection "Counts", with the paragraph *Finiteness* of its
proof (the appendix "Counts compose" of the proofs for that section). Everything holds for every
polynomial `F` from `I` to `J` and every groupoid `X` over `I`.

* `Extension.toShape F p`: the functor `Ext_F(X) → Sh`, `(b, x) ↦ b` and `(β, ξ) ↦ β`, which
  forgets the objects at the leaves; followed by `polout`, it is the projection of the extension
  to `J` (`Extension.toShape_comp_output`).
* `Extension.transport e β` and `Extension.transportHom e β`: for `e = (b, x)` and `β : b ⟶ b'`,
  the object `(b', x')` with `x'_{β_* s} := x_s` and `ω'_{β_* s} := ω_s polin(β_s)⁻¹`, and the
  morphism `(β, (id_{x_s})_s)` to it, which lies over `β`. So `toShape` lifts every morphism to
  every object over its source (`Extension.liftsMorphisms_toShape`), as the paper says
  after Lemma "Fibred cardinality".
* `Extension.fibredCardinality_toShape`: **the extension shape by shape**. Lemma "Fibred
  cardinality" for `toShape` computes the weighted cardinality of `Ext_F(X)` from the fibres
  over the shapes, as the paper says after that lemma, when every shape has finitely many
  automorphisms and `Ext_F(X)` is finite in each degree.
* `Extension.replace e y h` and `Extension.replaceHom e y h`: for morphisms `h_s : x_s ⟶ y_s`, the
  object `(b, (y_s, p(h_s) ω_s)_s)` and the morphism `(id_b, (h_s)_s)` to it.
* `Extension.degree_over`, `Extension.degree_obj_le_degree_over`,
  `Extension.card_leaves_le_degree_over` and `Extension.one_le_degree_over`: the degree
  `∑_s n(x_s)` of `(b, x)` bounds the degree of each object at its leaves and, when degrees are at
  least `1`, the number of its leaves.
* `LocallyFinite F`: **locally finite polynomials**. Every shape has finitely many automorphisms
  and at least one leaf, and, for every finite family of objects of `I`, finitely many classes of
  shapes have leaves whose inputs are, through some bijection, variants of the objects of the
  family.
* `LocallyFinite.finite_setOf_degree` and `LocallyFinite.finiteInEachDegree`: **the first claim of
  Theorem "Counts compose"**. When `I` has finite hom-sets, `F` is locally finite and `X` is finite
  in each degree with degrees at least `1`, `Ext_F(X)` is finite in each degree, with degrees at
  least `1`.

Readings of the paper's text:
* Paper I's groupoid `ℛ` of labelled lists (`LabelledLists` in Lean) is read as any groupoid `I`
  with finite hom-sets, and a polynomial from `ℛ` to `ℛ` as one from `I` to any groupoid `J`. The
  claim at `ℛ` is stated in
  `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledCountsCompose.lean`.
* Two labelled lists are variants when there is a morphism from one to the other
  (Definition "The groupoid `ℛ`"); here, when there is a morphism of `I`. "A finite family" is
  read as a family `L : Fin n → I`: every finite family is one up to a bijection, which the
  condition absorbs. "Finitely many classes of shapes have leaves whose inputs are ..." is read as:
  finitely many classes contain a shape whose leaves have that property.
* "Finite in each degree" is read as finitely many automorphisms of each object (so finite
  hom-sets) and finitely many classes of each degree, as in
  `TranscendentalSyntaxMathlib/Algebra/TwistedInertia.lean`. The degrees of `X` are at least `1`,
  as the paper's are; its weights, in a commutative monoid, play no part.
* The degree of `(b, x)` is `∑_u n(x_u)`, that of `Extension.over`.
* After Lemma "Fibred cardinality", the weights are those of the paper, in `[0, ∞]` (Mathlib's
  `ℝ≥0∞`), and the weight of `(b, x)` is `∏_u w(x_u)`, that of `Extension.over`. The paper
  assumes that every shape has a leaf, and the degrees at least `1` of "finite in each degree";
  the computation uses neither.

The proof of finiteness is the paper's: an object of degree `m` has at most `m` leaves, each with
an object of degree at most `m`; its shape lies in one of finitely many classes; lifting moves it
over the chosen shape of its class (`transport`), and morphisms at the leaves move its objects to
the chosen objects of their classes (`replace`), with one of finitely many frames.

The package declarations used are `LiftsMorphisms`, `finite_hom_of_finite_aut`,
`weightedCardinality` and `fibredCardinality_weighted`
(`TranscendentalSyntaxMathlib/Algebra/FibredCardinality.lean`); `IsoClasses`, `isoClass`,
`isoClass_eq_iff` and `isoClass_out` (`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`);
`GroupoidPolynomial` with `leaf`, `liftTo`, `liftTo_comp`, `liftTo_id_self`,
`input_map_liftTo_id_comp`, `eq_of_map_id` and `leavesEquiv`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidPolynomials.lean`); `GroupoidPolynomial.Extension`
with its fields `shape`, `obj` and `frame`, `Extension.Hom` with its field `shape`,
`Extension.proj`, `Extension.over` and `Extension.finite_hom`
(`TranscendentalSyntaxMathlib/Algebra/PolynomialExtensions.lean`); and `GroupoidOver` with its
fields `proj`, `weight`, `degree`, `weight_eq_of_hom` and `degree_eq_of_hom`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v w u₁ v₁ u₂ v₂ u' v' w'

namespace GroupoidPolynomial

variable {I : Type u₁} [Groupoid.{v₁} I] {J : Type u₂} [Groupoid.{v₂} J]

/-- The input of the lift of a morphism of shapes that equals an identity, at a leaf `s`, is the
identity of the input of `s`, read along `s = t`. -/
theorem input_map_liftTo_of_eq_id (F : GroupoidPolynomial.{u, v, w} I J) {b : F.Shape}
    {γ : b ⟶ b} (hγ : γ = 𝟙 b) {s t : F.leaves.obj b} (h : F.leaves.map γ s = t)
    (hst : s = t) :
    F.input.map (F.liftTo γ h) =
      eqToHom (congrArg (fun s => F.input.obj (F.leaf b s)) hst) := by
  subst hγ hst
  rw [F.liftTo_id_self h, F.input.map_id, eqToHom_refl]

/-- `β⁻¹_* β_* s = s`. -/
theorem map_inv_map (F : GroupoidPolynomial.{u, v, w} I J) {b b' : F.Shape} (β : b ⟶ b')
    (s : F.leaves.obj b) : F.leaves.map (Groupoid.inv β) (F.leaves.map β s) = s :=
  (F.leavesEquiv β).symm_apply_apply s

namespace Extension

variable {F : GroupoidPolynomial.{u, v, w} I J} {Y : Type u'} [Groupoid.{v'} Y] {p : Y ⥤ I}

variable (F p) in
/-- **The functor `Ext_F(X) → Sh` that forgets the objects at the leaves**: `(b, x) ↦ b` and
`(β, ξ) ↦ β`. -/
@[simps] def toShape : F.Extension p ⥤ F.Shape where
  obj e := e.shape
  map f := f.shape

variable (F p) in
/-- The projection of the extension to `J` is the output of its shapes. -/
theorem toShape_comp_output : toShape F p ⋙ F.output = proj F p :=
  rfl

/-- **The lift of a morphism of shapes** `β : b ⟶ b'` at an object `e = (b, x)`: the object
`(b', x')` with `x'_{β_* s} := x_s` and `ω'_{β_* s} := ω_s polin(β_s)⁻¹`, written with the lift
of `β⁻¹` at `β_* s`, whose input is `polin(β_s)⁻¹`. -/
def transport (e : F.Extension p) {b' : F.Shape} (β : e.shape ⟶ b') : F.Extension p where
  shape := b'
  obj t := e.obj (F.leaves.map (Groupoid.inv β) t)
  frame t := F.input.map (F.liftTo (Groupoid.inv β) (s := t) rfl) ≫ e.frame _

/-- **The morphism `(β, (id_{x_s})_s) : e ⟶ e.transport β`**, which lies over `β`. -/
def transportHom (e : F.Extension p) {b' : F.Shape} (β : e.shape ⟶ b') :
    e ⟶ e.transport β :=
  Hom.mk β (fun s t h => eqToHom (congrArg e.obj (by subst h; exact (F.map_inv_map β s).symm)))
    fun s t h => by
      subst h
      have key : ∀ (s' : F.leaves.obj e.shape) (hs : s = s'),
          e.frame s ≫ p.map (eqToHom (congrArg e.obj hs)) =
            eqToHom (congrArg (fun s => F.input.obj (F.leaf e.shape s)) hs) ≫ e.frame s' := by
        rintro s' rfl
        simp
      change e.frame s ≫ p.map (eqToHom (congrArg e.obj (F.map_inv_map β s).symm)) =
        F.input.map (F.liftTo β rfl) ≫ F.input.map (F.liftTo (Groupoid.inv β) rfl) ≫
          e.frame (F.leaves.map (Groupoid.inv β) (F.leaves.map β s))
      rw [← Category.assoc, ← F.input.map_comp,
        F.liftTo_comp β (Groupoid.inv β) rfl rfl (F.leaves.map_comp_apply β (Groupoid.inv β) s),
        F.input_map_liftTo_of_eq_id (Groupoid.comp_inv β) _ (F.map_inv_map β s).symm]
      exact key _ (F.map_inv_map β s).symm

/-- **`toShape` lifts every morphism to every object over its source** (Paper I, Section
"Execution is a polynomial functor", after Lemma "Fibred cardinality"): `β : b ⟶ b'` lifts at
`(b, x)` to `(β, (id_{x_s})_s)`. -/
instance liftsMorphisms_toShape : LiftsMorphisms (toShape F p) where
  exists_lift e {_} β := by
    change e.shape ⟶ _ at β
    exact ⟨e.transport β, transportHom e β, Functor.IsHomLift.map (transportHom e β)⟩

/-- **Changing the objects at the leaves** of `e = (b, x)` along morphisms `h_s : x_s ⟶ y_s`: the
object `(b, (y_s, p(h_s) ω_s)_s)`. -/
def replace (e : F.Extension p) (y : F.leaves.obj e.shape → Y) (h : ∀ s, e.obj s ⟶ y s) :
    F.Extension p :=
  ⟨e.shape, y, fun s => e.frame s ≫ p.map (h s)⟩

/-- The morphism `(id_b, (h_s)_s) : e ⟶ e.replace y h`. -/
def replaceHom (e : F.Extension p) (y : F.leaves.obj e.shape → Y) (h : ∀ s, e.obj s ⟶ y s) :
    e ⟶ e.replace y h :=
  Hom.mk (𝟙 e.shape) (fun s t hst => eqToHom (congrArg e.obj (F.eq_of_map_id hst)) ≫ h t)
    fun s t hst => by
      obtain rfl := F.eq_of_map_id hst
      change e.frame s ≫ p.map (eqToHom (congrArg e.obj (F.eq_of_map_id hst)) ≫ h s) =
        F.input.map (F.liftTo (𝟙 e.shape) hst) ≫ e.frame s ≫ p.map (h s)
      rw [F.input_map_liftTo_id_comp hst]
      simp

section Degrees

variable {W : Type w'} [CommMonoid W] (X : GroupoidOver I W Y)

/-- The degree of `(b, x)` is the sum `∑_s n(x_s)` of the degrees of the objects at its leaves. -/
theorem degree_over (e : F.Extension X.proj) : (over F X).degree e = ∑ s, X.degree (e.obj s) :=
  rfl

/-- The object at a leaf has at most the degree of `(b, x)`. -/
theorem degree_obj_le_degree_over (e : F.Extension X.proj) (s : F.leaves.obj e.shape) :
    X.degree (e.obj s) ≤ (over F X).degree e := by
  rw [degree_over]
  exact Finset.single_le_sum (f := fun s => X.degree (e.obj s)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ s)

/-- With degrees at least `1`, `(b, x)` has at most as many leaves as its degree. -/
theorem card_leaves_le_degree_over (h1 : ∀ x, 1 ≤ X.degree x) (e : F.Extension X.proj) :
    Fintype.card (F.leaves.obj e.shape) ≤ (over F X).degree e := by
  rw [degree_over, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun s _ => h1 (e.obj s)

/-- With degrees at least `1`, an object with a leaf has degree at least `1`. -/
theorem one_le_degree_over (h1 : ∀ x, 1 ≤ X.degree x) (e : F.Extension X.proj)
    (hs : Nonempty (F.leaves.obj e.shape)) : 1 ≤ (over F X).degree e := by
  obtain ⟨s⟩ := hs
  exact (h1 (e.obj s)).trans (degree_obj_le_degree_over X e s)

end Degrees

section ShapeByShape

open scoped ENNReal

variable (X : GroupoidOver I ℝ≥0∞ Y)

/-- **The extension shape by shape** (Paper I, Section "Execution is a polynomial functor", the
paragraph after Lemma "Fibred cardinality"): Lemma "Fibred cardinality" for `toShape`, which lifts
every morphism (`liftsMorphisms_toShape`). When every shape has finitely many automorphisms and
`Ext_F(X)`, with the degree `∑_s n(x_s)` and the weight `∏_s w(x_s)` of `Extension.over`, has
finitely many automorphisms of each object and finitely many classes of each degree, every fibre
of `toShape` is finite in each degree, and in each degree `d`
`|Ext_F(X)|_{w,d} = ∑_{[b]} |toShape⁻¹(b)|_{w,d}/|Aut b|`, the sum running over the shapes `B(ℓ)`
chosen in the classes `ℓ`, with finitely many nonzero terms; the identity is read in `[0, ∞]`. -/
theorem fibredCardinality_toShape [∀ b : F.Shape, Finite (b ⟶ b)]
    [∀ e : F.Extension X.proj, Finite (e ⟶ e)]
    (hX : ∀ d, {κ : IsoClasses (F.Extension X.proj) | (over F X).degree κ.out = d}.Finite)
    (B : IsoClasses F.Shape → F.Shape) (hB : ∀ l, isoClass (B l) = l) :
    (∀ b : F.Shape, (∀ a a' : (toShape F X.proj).Fiber b, Finite (a ⟶ a')) ∧
      ∀ d, {μ : IsoClasses ((toShape F X.proj).Fiber b) |
        (over F X).degree μ.out.1 = d}.Finite) ∧
    ∀ d, (Function.support fun l : IsoClasses F.Shape =>
        PowerSeries.coeff d (weightedCardinality
          (fun a : (toShape F X.proj).Fiber (B l) => (over F X).degree a.1)
          fun a => (over F X).weight a.1) / (Nat.card (B l ⟶ B l) : ℝ≥0∞)).Finite ∧
      PowerSeries.coeff d (weightedCardinality (over F X).degree (over F X).weight) =
        ∑ᶠ l : IsoClasses F.Shape, PowerSeries.coeff d (weightedCardinality
          (fun a : (toShape F X.proj).Fiber (B l) => (over F X).degree a.1)
          fun a => (over F X).weight a.1) / (Nat.card (B l ⟶ B l) : ℝ≥0∞) :=
  fibredCardinality_weighted _ (over F X).degree_eq_of_hom _ (over F X).weight_eq_of_hom hX B hB

end ShapeByShape

end Extension

/-- **A locally finite polynomial** (Paper I, Section "What a context can see", before Theorem
"Counts compose"): every shape has finitely many automorphisms and at least one leaf, and, for
every finite family `L` of objects of `I`, finitely many classes of shapes have leaves whose
inputs are, through some bijection, variants of the objects of the family. -/
structure LocallyFinite (F : GroupoidPolynomial.{u, v, w} I J) : Prop where
  /-- Every shape has finitely many automorphisms. -/
  finite_aut (b : F.Shape) : Finite (b ⟶ b)
  /-- Every shape has a leaf. -/
  nonempty_leaves (b : F.Shape) : Nonempty (F.leaves.obj b)
  /-- For every family `L : Fin n → I`, finitely many classes of shapes contain a shape `b` with
  a bijection `σ : Lf_b ≃ Fin n` and a morphism from the input of each leaf `s` to `L (σ s)`. -/
  finite_classes (n : ℕ) (L : Fin n → I) :
    {κ : IsoClasses F.Shape | ∃ b, isoClass b = κ ∧ ∃ σ : F.leaves.obj b ≃ Fin n,
      ∀ s, Nonempty (F.input.obj (F.leaf b s) ⟶ L (σ s))}.Finite

namespace LocallyFinite

variable {F : GroupoidPolynomial.{u, v, w} I J} (hF : F.LocallyFinite) {W : Type w'}
  [CommMonoid W] {Y : Type u'} [Groupoid.{v'} Y] (X : GroupoidOver I W Y)

include hF in
/-- With finitely many classes of each degree in `X` and degrees at least `1`, the extension of a
locally finite polynomial has finitely many classes of each degree, when `I` has finite
hom-sets. -/
theorem finite_setOf_degree [∀ K K' : I, Finite (K ⟶ K')]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (h1 : ∀ x, 1 ≤ X.degree x)
    (d : ℕ) :
    {κ : IsoClasses (F.Extension X.proj) | (Extension.over F X).degree κ.out = d}.Finite := by
  classical
  -- the classes of `X` of degree at most `d`, and their objects of `I`
  set S : Set (IsoClasses Y) := {κ | X.degree κ.out ≤ d} with hS
  have hSf : S.Finite := by
    refine (Set.Finite.biUnion (Finset.range (d + 1)).finite_toSet fun m _ => hX m).subset ?_
    intro κ hκ
    exact Set.mem_iUnion₂.2 ⟨X.degree κ.out,
      Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hκ)), rfl⟩
  set R : Set I := (fun κ : IsoClasses Y => X.proj.obj κ.out) '' S with hR
  have hRf : R.Finite := hSf.image _
  -- the classes of shapes whose inputs are variants of at most `d` of these objects
  set T : Set (IsoClasses F.Shape) := ⋃ n ∈ ((Finset.range (d + 1) : Finset ℕ) : Set ℕ),
    ⋃ L ∈ Set.pi Set.univ (fun _ : Fin n => R), {κ | ∃ b, isoClass b = κ ∧
      ∃ σ : F.leaves.obj b ≃ Fin n, ∀ s, Nonempty (F.input.obj (F.leaf b s) ⟶ L (σ s))} with hT
  have hTf : T.Finite := Set.Finite.biUnion (Finset.range (d + 1)).finite_toSet fun n _ =>
    Set.Finite.biUnion (Set.Finite.pi fun _ => hRf) fun L _ => hF.finite_classes n L
  have : Finite T := hTf.to_subtype
  have : Finite S := hSf.to_subtype
  -- every class of degree `d` has an object over a chosen shape with chosen objects at its leaves
  let Φ : (Σ (κ : T) (c : F.leaves.obj κ.1.out → S),
      ∀ s, F.input.obj (F.leaf κ.1.out s) ⟶ X.proj.obj (c s).1.out) →
      IsoClasses (F.Extension X.proj) := fun q =>
    isoClass ⟨q.1.1.out, fun s => (q.2.1 s).1.out, q.2.2⟩
  refine (Set.finite_range Φ).subset ?_
  intro κ' hκ'
  change (Extension.over F X).degree κ'.out = d at hκ'
  set e := κ'.out with he
  obtain ⟨β⟩ : Nonempty (e.shape ⟶ (isoClass e.shape).out) :=
    isoClass_eq_iff.1 (isoClass_out _).symm
  set e₁ := e.transport β with he₁
  have hdeg₁ : (Extension.over F X).degree e₁ = d :=
    ((Extension.over F X).degree_eq_of_hom (Extension.transportHom e β)).trans hκ'
  let g : ∀ s, e₁.obj s ⟶ (isoClass (e₁.obj s)).out := fun s =>
    Classical.choice (isoClass_eq_iff.1 (isoClass_out _).symm)
  have hS₁ (s : F.leaves.obj e₁.shape) : isoClass (e₁.obj s) ∈ S := by
    change X.degree (isoClass (e₁.obj s)).out ≤ d
    rw [X.degree_eq_of_hom (g s), ← hdeg₁]
    exact Extension.degree_obj_le_degree_over X e₁ s
  have hT₁ : isoClass e.shape ∈ T := by
    let σ := Fintype.equivFin (F.leaves.obj e.shape)
    let k (s : F.leaves.obj e.shape) : e.obj s ⟶ (isoClass (e.obj s)).out :=
      Classical.choice (isoClass_eq_iff.1 (isoClass_out _).symm)
    refine Set.mem_iUnion₂.2 ⟨Fintype.card (F.leaves.obj e.shape), Finset.mem_coe.2
      (Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Extension.card_leaves_le_degree_over X h1 e).trans hκ'.le))), Set.mem_iUnion₂.2
      ⟨fun i => X.proj.obj (isoClass (e.obj (σ.symm i))).out, fun i _ => ⟨_, ?_, rfl⟩,
        e.shape, rfl, σ, fun s => ?_⟩⟩
    · change X.degree (isoClass (e.obj (σ.symm i))).out ≤ d
      rw [X.degree_eq_of_hom (k (σ.symm i)), ← hκ']
      exact Extension.degree_obj_le_degree_over X e _
    · simp only [Equiv.symm_apply_apply]
      exact ⟨e.frame s ≫ X.proj.map (k s)⟩
  refine ⟨⟨⟨isoClass e.shape, hT₁⟩, fun s => ⟨isoClass (e₁.obj s), hS₁ s⟩,
    fun s => e₁.frame s ≫ X.proj.map (g s)⟩, ?_⟩
  change isoClass (e₁.replace _ g) = κ'
  rw [← isoClass_out κ']
  exact isoClass_eq_iff.2 ⟨Groupoid.inv (Extension.replaceHom e₁ _ g) ≫
    Groupoid.inv (Extension.transportHom e β)⟩

include hF in
/-- **The extension of a locally finite polynomial is finite in each degree** (Paper I, Theorem
"Counts compose", STR-127, its first claim). Let `I` have finite hom-sets, `F` be locally finite,
and `X` have finitely many automorphisms of each object, finitely many classes of each degree and
degrees at least `1`. Then `Ext_F(X)` has finite hom-sets, finitely many classes of each degree
and degrees at least `1`. -/
theorem finiteInEachDegree [∀ K K' : I, Finite (K ⟶ K')] [∀ x : Y, Finite (x ⟶ x)]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (h1 : ∀ x, 1 ≤ X.degree x) :
    (∀ e e' : F.Extension X.proj, Finite (e ⟶ e')) ∧
      (∀ d, {κ : IsoClasses (F.Extension X.proj) |
        (Extension.over F X).degree κ.out = d}.Finite) ∧
      ∀ e, 1 ≤ (Extension.over F X).degree e := by
  have := hF.finite_aut
  exact ⟨Extension.finite_hom (fun y y' => finite_hom_of_finite_aut y y')
      (fun b b' => finite_hom_of_finite_aut b b'), hF.finite_setOf_degree X hX h1,
    fun e => Extension.one_le_degree_over X h1 e (hF.nonempty_leaves e.shape)⟩

end LocallyFinite

end GroupoidPolynomial

end Contraction
