import TranscendentalSyntaxMathlib.Algebra.Characters
import TranscendentalSyntaxMathlib.Algebra.FibredCardinality

/-!
# Twisted inertia

Paper I (Structure) at main c21fa109, the appendix "Twisted inertia" of the proofs for Section
"What a context can see": the twisted inertia groupoid `Λ_{K,y}(X)` and Lemma `lem:inertia`
(STR-189), for a groupoid `X` over any groupoid `B` with finite hom-sets, with the characters of
Definition "Framed fibres and characters" (STR-125) and the cardinality of Section "Execution is a
polynomial functor".

* `natCard_inv_mul_mul_mem`: for a subgroup `H` of a group `G` and `y ∈ G`, the number of
  the `a ∈ G` with `a⁻¹ y a ∈ H` is `|H|` times the number of the cosets of `H` that `y` fixes.
  `natCard_fiber_monoidHom`: a fibre of a homomorphism has `|ker|` elements, or none.
* `GroupoidOver.TwistedPair y x`: the set `Θ_y(x)` of the pairs `(ψ, g)` of a frame
  `ψ : K ⟶ p(x)` of `x` by `K` and an automorphism `g` of `x` with `p(g) ψ = ψ y`.
  `framingHom x ψ`: the homomorphism `g ↦ ψ⁻¹ p(g) ψ` from `Aut(x)` to `Aut(K)`, whose image is
  the framed image (`range_framingHom`). `twistedPairEquiv`: for a frame `ψ` of `x`, the map
  `(ψ', g) ↦ (ψ'⁻¹ ψ, g)` is a bijection from `Θ_y(x)` onto the pairs `(a, g)` with
  `ψ⁻¹ p(g) ψ = a⁻¹ y a`.
* `natCard_twistedPair`: `|Θ_y(x)| = |Fix_y(Aut(K)/H)| |Aut(x)|` for the framed image `H` of any
  frame of `x` by `K`; `natCard_twistedPair_eq_zero`: `Θ_y(x)` is empty when `x` has no frame.
* `character_eq_finsum_twistedPair`: **the first identity of the lemma**,
  `χ_X(n, K; y) = ∑_x |Θ_y(x)|/|Aut x|`, by the lemma on cosets (`character_eq_finsum`).
* `GroupoidOver.TwistedInertia y`, with `TwistedInertia.Hom`, the groupoid `TwistedInertia.groupoid`
  and `TwistedInertia.degree`: **the twisted inertia groupoid** `Λ_{K,y}(X)`, whose objects are the
  triples `(x, ψ, g)` with `p(g) ψ = ψ y`, whose morphisms `(x, ψ, g) ⟶ (x', ψ', g')` are the
  morphisms `h : x ⟶ x'` with `p(h) ψ = ψ'` and `h g = g' h`, and which gives `(x, ψ, g)` the
  degree of `x`. `TwistedInertia.comp_hom`, `TwistedInertia.eqToHom_hom` and
  `TwistedInertia.mk_eq_mk`: its morphisms and objects through their components.
* `TwistedInertia.forget`: the functor `(x, ψ, g) ↦ x`, which lifts morphisms and whose fibres
  are discrete; `fiberClassesEquiv x`: the classes of its fibre over `x` are the pairs `Θ_y(x)`.
  `instFiniteHom` and `finite_setOf_degree`: `Λ_{K,y}(X)` is finite in each degree.
  `coeff_cardinality_eq_finsum`: `|Λ_{K,y}(X)|_n = ∑_x |Θ_y(x)|/|Aut x|`.
* `coeff_cardinality_twistedInertia` and `twistedInertia`: **Lemma `lem:inertia`**: `Λ_{K,y}(X)`
  is finite in each degree, `χ_X(n, K; y) = ∑_x |Θ_y(x)|/|Aut x|`, and `|Λ_{K,y}(X)| = χ_X(K; y)`.

Conventions are those of `TranscendentalSyntaxMathlib/Algebra/Characters.lean`: composition is
diagrammatic, so the paper's `p(g) ψ = ψ y` is `y.asIso.hom ≫ ψ = ψ ≫ X.proj.map g`.

Readings of the paper's statement:
* Paper I's groupoid `ℛ` of labelled lists (`LabelledLists` in Lean) is read as any groupoid `B`
  with finite hom-sets; the lemma at `ℛ` is stated in
  `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/LabelledInertia.lean`.
* "`X` as in Definition "Framed fibres and characters"" is read as: `X` has degrees at least `1`,
  finitely many automorphisms of each object and finitely many classes of each degree, which is
  "finite in each degree". The weights play no part. The degrees at least `1` are used only for
  the identity of the series at the degree `0`, where `χ_X(K; y)` has no term.
* The identities are read in `ℚ`: characters are natural numbers and cardinalities have their
  coefficients in `ℚ`; the identity of the series is read coefficientwise, through `ℕ → ℚ`.
* "The sum running over one object `x` in each class of degree `n`" is read as the sum over the
  classes `κ` of degree `n` of the terms at `b(κ)`, for any choice `b` of an object in each class.

The proof differs from the paper's. For the first identity, the paper counts `Θ_y(x)` along the
orbits of `Aut(x)` on the frames of `x`, each orbit fixed by `y` giving `|Aut(x)|` pairs; here
`|Θ_y(x)|` is counted through `twistedPairEquiv`, by the elements `a` of `Aut(K)` with `a⁻¹ y a`
in the framed image, each with a coset of the kernel of `framingHom`, and the lemma on cosets
turns the count into the character. For the second, the paper takes the part of `Λ_{K,y}(X)`
over the class of `x` to the groupoid of the action of `Aut(x)` on `Θ_y(x)` and counts its
classes by the orbit-stabiliser theorem; here Lemma "Fibred cardinality" (STR-100,
`fibredCardinality`), applied to `TwistedInertia.forget`, gives
`|Λ_{K,y}(X)|_n = ∑_x |Θ_y(x)|/|Aut x|` directly, the fibre over `x` being discrete with the
classes `Θ_y(x)`.

The package declarations used are `GroupoidOver.FramedPair` with its fields `obj`, `frame` and
`degree_obj`, `GroupoidOver.character`, `GroupoidOver.characterSeries`,
`GroupoidOver.coeff_characterSeries`, `GroupoidOver.character_eq_finsum`,
`GroupoidOver.character_eq_zero_of_isEmpty`, `GroupoidOver.classesOver`,
`GroupoidOver.finite_classesOver`, `GroupoidOver.framedImage` and `mk_mem_fixedBy_quotient_iff`
(`TranscendentalSyntaxMathlib/Algebra/Characters.lean`); `LiftsMorphisms`, `cardinality`,
`coeff_cardinality`, `fibredCardinality`, `finite_hom_of_finite_aut`,
`finite_setOf_degree_of_fiber`, `natCard_aut`, `natCard_hom_self_pos`, `overHom` and
`overHom_fiberHom` (`TranscendentalSyntaxMathlib/Algebra/FibredCardinality.lean`); `IsoClasses`,
`isoClass`, `isoClass_eq_iff` and `isoClass_out`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSeries.lean`); and `GroupoidOver` with its fields
`proj`, `degree` and `degree_eq_of_hom` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`).
No core declaration is used.
-/

namespace Contraction

open CategoryTheory MulAction

universe u v u' v' w

/-! ### Cosets fixed by an element -/

section Cosets

variable {G : Type*} [Group G]

/-- The elements `a` with `a⁻¹ y a ∈ H` are `|H|` times as many as the cosets of `H` that `y`
fixes. -/
theorem natCard_inv_mul_mul_mem (H : Subgroup G) (y : G) :
    Nat.card {a : G // a⁻¹ * y * a ∈ H} = Nat.card H * Nat.card (fixedBy (G ⧸ H) y) := by
  have e : {a : G // a⁻¹ * y * a ∈ H} ≃ (QuotientGroup.mk ⁻¹' fixedBy (G ⧸ H) y : Set G) :=
    Equiv.subtypeEquivRight fun _ => mk_mem_fixedBy_quotient_iff.symm
  rw [Nat.card_congr (e.trans (QuotientGroup.preimageMkEquivSubgroupProdSet H _)), Nat.card_prod]

/-- The elements that a homomorphism sends to `t` are as many as its kernel when `t` lies in its
image, and there are none otherwise. -/
theorem natCard_fiber_monoidHom {M : Type*} [Group M] (f : G →* M) (t : M)
    [Decidable (t ∈ f.range)] :
    Nat.card {g : G // f g = t} = if t ∈ f.range then Nat.card f.ker else 0 := by
  by_cases ht : t ∈ f.range
  · rw [ite_eq_left ht]
    obtain ⟨g₀, rfl⟩ := ht
    exact Nat.card_congr (MonoidHom.fiberEquivKer f g₀)
  · rw [ite_eq_right ht, Nat.card_eq_zero]
    exact Or.inl ⟨fun g => ht ⟨g.1, g.2⟩⟩

end Cosets

namespace GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w} {Y : Type u'} [Groupoid.{v'} Y]
  (X : GroupoidOver B W Y) {K : B}

/-! ### The pairs `Θ_y(x)` -/

/-- `Θ_y(x)`: the pairs `(ψ, g)` of a frame `ψ : K ⟶ p(x)` of `x` by `K` and an automorphism `g`
of `x` with `p(g) ψ = ψ y`, in diagrammatic order `y ≫ ψ = ψ ≫ p(g)`. -/
abbrev TwistedPair (y : Aut K) (x : Y) : Type _ :=
  {q : (K ⟶ X.proj.obj x) × (x ⟶ x) // y.asIso.hom ≫ q.1 = q.1 ≫ X.proj.map q.2}

/-- The homomorphism `g ↦ ψ⁻¹ p(g) ψ` from `Aut(x)` to `Aut(K)` of a frame `ψ : K ⟶ p(x)`, whose
image is the framed image (`range_framingHom`). -/
noncomputable def framingHom (x : Y) (ψ : K ⟶ X.proj.obj x) : Aut x →* Aut K :=
  (Aut.autMulEquivOfIso (asIso ψ).symm).toMonoidHom.comp (X.proj.mapAut x)

/-- The image of `g ↦ ψ⁻¹ p(g) ψ` is the framed image `ψ⁻¹ p(Aut x) ψ`. -/
theorem range_framingHom (x : Y) (ψ : K ⟶ X.proj.obj x) :
    (X.framingHom x ψ).range = X.framedImage x ψ := by
  rw [framingHom, MonoidHom.range_comp]
  rfl

/-- `ψ⁻¹ p(g) ψ = t` exactly when `p(g) ψ = ψ t`, in diagrammatic order `t ≫ ψ = ψ ≫ p(g)`. -/
theorem framingHom_eq_iff {x : Y} {ψ : K ⟶ X.proj.obj x} {g : Aut x} {t : Aut K} :
    X.framingHom x ψ g = t ↔ t.asIso.hom ≫ ψ = ψ ≫ X.proj.map g.asIso.hom := by
  constructor
  · rintro rfl
    simp [framingHom]
  · intro h
    ext
    simp only [framingHom, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      Aut.autMulEquivOfIso_apply_asIso, Functor.mapAut_apply_asIso, Iso.symm_symm_eq,
      Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv]
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- `Θ_y(x)` is the set of the pairs `(a, g)` of `a ∈ Aut(K)` and `g ∈ Aut(x)` with
`a⁻¹ y a = ψ⁻¹ p(g) ψ`, for a frame `ψ`: the pair `(ψ', g)` gives `a = ψ'⁻¹ ψ`, in diagrammatic
order `a = ψ ≫ ψ'⁻¹`. -/
noncomputable def twistedPairEquiv (y : Aut K) (x : Y) (ψ : K ⟶ X.proj.obj x) :
    X.TwistedPair y x ≃ Σ a : Aut K, {g : Aut x // X.framingHom x ψ g = a⁻¹ * y * a} where
  toFun q := ⟨Aut.of (asIso (ψ ≫ inv q.1.1)), ⟨Aut.of (asIso q.1.2), X.framingHom_eq_iff.2 (by
    simp [reassoc_of% q.2])⟩⟩
  invFun s := ⟨(s.1.asIso.inv ≫ ψ, s.2.1.asIso.hom), by
    have h := X.framingHom_eq_iff.1 s.2.2
    simp only [Aut.mul_asIso, Aut.inv_asIso, Iso.trans_hom, Iso.symm_hom, Category.assoc] at h
    dsimp only
    rw [Category.assoc, ← h]
    simp⟩
  left_inv q := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    simp
  right_inv s := by
    obtain ⟨a, g, hg⟩ := s
    have ha : Aut.of (asIso (ψ ≫ inv (a.asIso.inv ≫ ψ))) = a := by
      ext
      simp
    have hg' : Aut.of (asIso g.asIso.hom) = g := by
      ext
      simp
    exact Sigma.subtype_ext ha hg'

/-- **The number of the pairs `Θ_y(x)`**: for every frame `ψ` of `x` by `K`,
`|Θ_y(x)| = |Aut(x)|` times the number of the cosets of the framed image `ψ⁻¹ p(Aut x) ψ` that `y`
fixes. -/
theorem natCard_twistedPair [Finite (K ⟶ K)] {x : Y} [Finite (x ⟶ x)] (y : Aut K)
    (ψ : K ⟶ X.proj.obj x) :
    Nat.card (X.TwistedPair y x) =
      Nat.card (fixedBy (Aut K ⧸ X.framedImage x ψ) y) * Nat.card (x ⟶ x) := by
  classical
  have := Fintype.ofFinite (Aut K)
  set f := X.framingHom x ψ
  rw [Nat.card_congr (X.twistedPairEquiv y x ψ), Nat.card_sigma]
  simp only [natCard_fiber_monoidHom]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, range_framingHom,
    natCard_inv_mul_mul_mem, ← range_framingHom, ← natCard_aut x,
    ← Subgroup.card_mul_index f.ker, Subgroup.index_ker]
  ring

/-- There are no pairs `(ψ, g)` when `x` has no frame by `K`. -/
theorem natCard_twistedPair_eq_zero {y : Aut K} {x : Y} (h : IsEmpty (K ⟶ X.proj.obj x)) :
    Nat.card (X.TwistedPair y x) = 0 :=
  Nat.card_eq_zero.2 (Or.inl ⟨fun q => h.false q.1.1⟩)

/-- **The character as a sum over classes** (Lemma `lem:inertia`, STR-189, the first identity): when
`B` has finite hom-sets and `X` has finitely many classes of degree `n` and finitely many
automorphisms of each object, `χ_X(n, K; y) = ∑_x |Θ_y(x)|/|Aut x|`, the sum running over the
objects `b(κ)` chosen in the classes `κ` of degree `n`; read in `ℚ`. -/
theorem character_eq_finsum_twistedPair [∀ K K' : B, Finite (K ⟶ K')] [∀ x : Y, Finite (x ⟶ x)]
    {n : ℕ} (hn : {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (y : Aut K)
    (b : IsoClasses Y → Y) (hb : ∀ κ, isoClass (b κ) = κ) :
    (X.character n K y : ℚ) = ∑ᶠ (κ : IsoClasses Y)
      (_ : κ ∈ {κ : IsoClasses Y | X.degree κ.out = n}),
      (Nat.card (X.TwistedPair y (b κ)) : ℚ) / Nat.card (b κ ⟶ b κ) := by
  have hbo (κ : IsoClasses Y) : Nonempty (b κ ⟶ κ.out) :=
    isoClass_eq_iff.1 ((hb κ).trans (isoClass_out κ).symm)
  have hframe (κ : X.classesOver n K) : Nonempty (K ⟶ X.proj.obj (b κ.1)) :=
    ⟨κ.2.2.some ≫ X.proj.map (inv (hbo κ.1).some)⟩
  let b' : X.classesOver n K → X.FramedPair n K := fun κ =>
    ⟨b κ.1, (X.degree_eq_of_hom (hbo κ.1).some).symm.trans κ.2.1, (hframe κ).some⟩
  have := (X.finite_classesOver (K := K) hn).to_subtype
  have := Fintype.ofFinite (X.classesOver n K)
  have hsupp : ∀ κ ∈ Function.support fun κ : IsoClasses Y =>
      (Nat.card (X.TwistedPair y (b κ)) : ℚ) / Nat.card (b κ ⟶ b κ),
      κ ∈ {κ : IsoClasses Y | X.degree κ.out = n} ↔ κ ∈ X.classesOver n K := by
    intro κ hκ
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    by_contra hK
    apply hκ
    beta_reduce
    rw [X.natCard_twistedPair_eq_zero ⟨fun ψ => hK ⟨ψ ≫ X.proj.map (hbo κ).some⟩⟩, Nat.cast_zero,
      zero_div]
  rw [X.character_eq_finsum hn b' (fun κ => hb κ.1) y, finsum_eq_sum_of_fintype, Nat.cast_sum,
    finsum_mem_inter_support_eq' _ _ _ hsupp, ← finsum_set_coe_eq_finsum_mem,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [X.natCard_twistedPair y (b' κ).frame, Nat.cast_mul, mul_div_assoc,
    div_self (Nat.cast_ne_zero.2 (natCard_hom_self_pos _).ne'), mul_one]

/-! ### The twisted inertia groupoid -/

/-- An object of the **twisted inertia groupoid** `Λ_{K,y}(X)`: a triple `(x, ψ, g)` of an object
`x`, a frame `ψ : K ⟶ p(x)` of `x` by `K` and an automorphism `g` of `x` with `p(g) ψ = ψ y`, in
diagrammatic order `y ≫ ψ = ψ ≫ p(g)`. -/
structure TwistedInertia (y : Aut K) where
  /-- The object `x`. -/
  obj : Y
  /-- The frame `ψ : K ⟶ p(x)`. -/
  frame : K ⟶ X.proj.obj obj
  /-- The automorphism `g` of `x`. -/
  aut : obj ⟶ obj
  /-- `p(g) ψ = ψ y`, in diagrammatic order `y ≫ ψ = ψ ≫ p(g)`. -/
  comm : y.asIso.hom ≫ frame = frame ≫ X.proj.map aut

namespace TwistedInertia

variable {X} {y : Aut K}

/-- A morphism `h : (x, ψ, g) ⟶ (x', ψ', g')` of `Λ_{K,y}(X)`: a morphism `h : x ⟶ x'` of `Y` with
`p(h) ψ = ψ'` and `h g = g' h`, in diagrammatic order `ψ ≫ p(h) = ψ'` and `g ≫ h = h ≫ g'`. -/
@[ext] structure Hom (a a' : X.TwistedInertia y) where
  /-- The morphism `h : x ⟶ x'`. -/
  hom : a.obj ⟶ a'.obj
  /-- `p(h) ψ = ψ'`. -/
  frame_comp : a.frame ≫ X.proj.map hom = a'.frame
  /-- `h g = g' h`. -/
  aut_comp : a.aut ≫ hom = hom ≫ a'.aut

/-- `Λ_{K,y}(X)` is a groupoid, with the identities, composition and inverses of `Y`. -/
noncomputable instance groupoid : Groupoid (X.TwistedInertia y) where
  Hom := Hom
  id a := Hom.mk (𝟙 a.obj) (by simp) (by simp)
  comp f g := Hom.mk (f.hom ≫ g.hom)
    (by rw [X.proj.map_comp, ← Category.assoc, f.frame_comp, g.frame_comp])
    (by rw [← Category.assoc, f.aut_comp, Category.assoc, g.aut_comp, Category.assoc])
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)
  inv f := Hom.mk (inv f.hom) (by rw [← f.frame_comp]; simp)
    (by rw [IsIso.comp_inv_eq, Category.assoc, f.aut_comp, IsIso.inv_hom_id_assoc])
  inv_comp f := Hom.ext (IsIso.inv_hom_id f.hom)
  comp_inv f := Hom.ext (IsIso.hom_inv_id f.hom)

/-- Morphisms of `Λ_{K,y}(X)` are equal when their morphisms of `Y` are. -/
@[ext] theorem hom_ext {a a' : X.TwistedInertia y} {f f' : a ⟶ a'} (h : f.hom = f'.hom) :
    f = f' :=
  Hom.ext h

/-- The morphism of `Y` of a composite is the composite of their morphisms. -/
@[simp] theorem comp_hom {a a' a'' : X.TwistedInertia y} (f : a ⟶ a') (g : a' ⟶ a'') :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- The morphism of `Y` of an `eqToHom` is an `eqToHom`. -/
@[simp] theorem eqToHom_hom {a a' : X.TwistedInertia y} (h : a = a') :
    (eqToHom h).hom = eqToHom (congrArg obj h) := by
  subst h
  rfl

/-- Two triples `(x, ψ, g)` and `(x, ψ', g')` over one object are equal when `ψ = ψ'` and
`g = g'`. -/
theorem mk_eq_mk {x : Y} {ψ ψ' : K ⟶ X.proj.obj x} {g g' : x ⟶ x} (hψ : ψ = ψ') (hg : g = g')
    (h : y.asIso.hom ≫ ψ = ψ ≫ X.proj.map g) (h' : y.asIso.hom ≫ ψ' = ψ' ≫ X.proj.map g') :
    (⟨x, ψ, g, h⟩ : X.TwistedInertia y) = ⟨x, ψ', g', h'⟩ := by
  subst hψ hg
  rfl

/-- The degree of `(x, ψ, g)` is that of `x`. -/
def degree (a : X.TwistedInertia y) : ℕ :=
  X.degree a.obj

/-- Isomorphic objects of `Λ_{K,y}(X)` have one degree. -/
theorem degree_eq_of_hom {a a' : X.TwistedInertia y} (f : a ⟶ a') : degree a' = degree a :=
  X.degree_eq_of_hom f.hom

variable (X y) in
/-- The functor `(x, ψ, g) ↦ x` from `Λ_{K,y}(X)` to `Y`. -/
@[simps] def forget : X.TwistedInertia y ⥤ Y where
  obj a := a.obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `forget` lifts every morphism `h : x ⟶ x'` to the morphism
`h : (x, ψ, g) ⟶ (x', p(h) ψ, h g h⁻¹)`. -/
instance : LiftsMorphisms (forget X y) where
  exists_lift := fun a {c} γ => by
    change a.obj ⟶ c at γ
    let a' : X.TwistedInertia y :=
      ⟨c, a.frame ≫ X.proj.map γ, inv γ ≫ a.aut ≫ γ, by simp [reassoc_of% a.comm]⟩
    let α : a ⟶ a' := Hom.mk γ rfl (by simp [a'])
    exact ⟨a', α, Functor.IsHomLift.map α⟩

/-- The fibre of `forget` over `x` has at most one morphism from one object to another: a morphism
of the fibre lies over the identity of `x`. -/
instance (x : Y) (a b : (forget X y).Fiber x) : Subsingleton (a ⟶ b) := ⟨fun φ φ' => by
  have h := (overHom_fiberHom φ).trans (overHom_fiberHom φ').symm
  rw [overHom, overHom, cancel_epi, cancel_mono] at h
  exact Functor.Fiber.hom_ext (hom_ext h)⟩

variable (X y) in
/-- The object `(x, ψ, g)` of the fibre of `forget` over `x` of a pair `(ψ, g)` of `Θ_y(x)`. -/
abbrev fiberOfPair (x : Y) (q : X.TwistedPair y x) : (forget X y).Fiber x :=
  ⟨⟨x, q.1.1, q.1.2, q.2⟩, rfl⟩

/-- The classes of the fibre of `forget` over `x` are the pairs of `Θ_y(x)`. -/
noncomputable def fiberClassesEquiv (x : Y) :
    X.TwistedPair y x ≃ IsoClasses ((forget X y).Fiber x) :=
  Equiv.ofBijective (fun q => isoClass (fiberOfPair X y x q)) ⟨fun q q' h => by
    obtain ⟨φ⟩ := isoClass_eq_iff.1 h
    have hφ : φ.1.hom = 𝟙 x := by
      have h0 := overHom_fiberHom φ
      change eqToHom rfl ≫ φ.1.hom ≫ eqToHom rfl = 𝟙 x at h0
      simpa using h0
    have h1 : q.1.1 ≫ X.proj.map (𝟙 x) = q'.1.1 := by
      have h := φ.1.frame_comp
      rw [hφ] at h
      exact h
    have h2 : q.1.2 ≫ 𝟙 x = 𝟙 x ≫ q'.1.2 := by
      have h := φ.1.aut_comp
      rw [hφ] at h
      exact h
    simp only [Category.comp_id, Category.id_comp] at h2
    exact Subtype.ext (Prod.ext (((congrArg (q.1.1 ≫ ·) (X.proj.map_id x)).trans
      (Category.comp_id _)).symm.trans h1) h2), fun κ => by
    obtain ⟨⟨⟨x', ψ, g, hc⟩, hx⟩⟩ := κ
    change x' = x at hx
    subst hx
    exact ⟨⟨(ψ, g), hc⟩, rfl⟩⟩

/-! ### Finiteness and cardinality -/

/-- `Λ_{K,y}(X)` has finite hom-sets when every object of `Y` has finitely many automorphisms. -/
instance instFiniteHom [∀ x : Y, Finite (x ⟶ x)] (a a' : X.TwistedInertia y) :
    Finite (a ⟶ a') :=
  have : Finite (a.obj ⟶ a'.obj) := finite_hom_of_finite_aut a.obj a'.obj
  Finite.of_injective (fun f : a ⟶ a' => f.hom) fun _ _ => hom_ext

/-- The fibre of `forget` over `x` has finitely many classes, as many as `Θ_y(x)` has pairs. -/
instance finite_isoClasses_fiber [∀ K K' : B, Finite (K ⟶ K')] [∀ x : Y, Finite (x ⟶ x)]
    (x : Y) : Finite (IsoClasses ((forget X y).Fiber x)) :=
  Finite.of_equiv _ (fiberClassesEquiv x)

/-- The cardinality of the fibre of `forget` over `x`, with the degrees of `Λ_{K,y}(X)`, is
`|Θ_y(x)| z^{n(x)}`: in degree `d` it is `|Θ_y(x)|` when `x` has degree `d`, and `0` otherwise. -/
theorem coeff_cardinality_fiber [∀ K K' : B, Finite (K ⟶ K')] [∀ x : Y, Finite (x ⟶ x)]
    (x : Y) (d : ℕ) :
    PowerSeries.coeff d (cardinality fun a : (forget X y).Fiber x => degree a.1) =
      if X.degree x = d then (Nat.card (X.TwistedPair y x) : ℚ) else 0 := by
  have hdeg (μ : IsoClasses ((forget X y).Fiber x)) : degree μ.out.1 = X.degree x :=
    congrArg X.degree μ.out.2
  rw [coeff_cardinality]
  by_cases hd : X.degree x = d
  · rw [ite_eq_left hd, Set.eq_univ_of_forall
      (s := {μ : IsoClasses ((forget X y).Fiber x) | degree μ.out.1 = d})
      fun μ => (hdeg μ).trans hd, finsum_mem_univ]
    have := Fintype.ofFinite (IsoClasses ((forget X y).Fiber x))
    have hone (μ : IsoClasses ((forget X y).Fiber x)) : Nat.card (μ.out ⟶ μ.out) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨𝟙 _⟩⟩
    simp only [hone, Nat.cast_one, inv_one]
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, Nat.card_congr (fiberClassesEquiv x).symm]
  · rw [ite_eq_right hd, Set.eq_empty_of_forall_notMem
      (s := {μ : IsoClasses ((forget X y).Fiber x) | degree μ.out.1 = d})
      fun μ hμ => hd ((hdeg μ).symm.trans hμ), finsum_mem_empty]

/-- With finitely many classes of degree `d` in `X`, `Λ_{K,y}(X)` has finitely many classes of
degree `d`. -/
theorem finite_setOf_degree [∀ K K' : B, Finite (K ⟶ K')] [∀ x : Y, Finite (x ⟶ x)] {d : ℕ}
    (hd : {κ : IsoClasses Y | X.degree κ.out = d}.Finite) :
    {κ : IsoClasses (X.TwistedInertia y) | degree κ.out = d}.Finite := by
  refine finite_setOf_degree_of_fiber (forget X y) degree degree_eq_of_hom (fun l => l.out)
    isoClass_out (hd.subset ?_) fun _ => Set.toFinite _
  rintro l ⟨μ, hμ⟩
  rw [← hμ]
  exact congrArg X.degree μ.out.2.symm

/-- **The cardinality of `Λ_{K,y}(X)`** in degree `d`: `|Λ_{K,y}(X)|_d = ∑_x |Θ_y(x)|/|Aut x|`, the
sum running over the objects `b(κ)` chosen in the classes `κ` of degree `d`; read in `ℚ`. It is
Lemma "Fibred cardinality" for `forget`, whose fibres have no morphisms but the identities. -/
theorem coeff_cardinality_eq_finsum [∀ K K' : B, Finite (K ⟶ K')] [∀ x : Y, Finite (x ⟶ x)]
    (hX : ∀ d, {κ : IsoClasses Y | X.degree κ.out = d}.Finite) (b : IsoClasses Y → Y)
    (hb : ∀ κ, isoClass (b κ) = κ) (d : ℕ) :
    PowerSeries.coeff d (cardinality (degree (X := X) (y := y))) =
      ∑ᶠ (κ : IsoClasses Y) (_ : κ ∈ {κ : IsoClasses Y | X.degree κ.out = d}),
        (Nat.card (X.TwistedPair y (b κ)) : ℚ) / Nat.card (b κ ⟶ b κ) := by
  classical
  rw [((fibredCardinality (π := forget X y) degree degree_eq_of_hom
    (fun d => finite_setOf_degree (hX d)) b hb).2 d).2]
  refine finsum_congr fun κ => ?_
  have hκ : X.degree (b κ) = d ↔ κ ∈ {κ : IsoClasses Y | X.degree κ.out = d} := by
    obtain ⟨e⟩ := isoClass_eq_iff.1 ((hb κ).trans (isoClass_out κ).symm)
    rw [← X.degree_eq_of_hom e]
    rfl
  rw [coeff_cardinality_fiber, finsum_eq_if]
  by_cases h : X.degree (b κ) = d
  · rw [ite_eq_left h, ite_eq_left (hκ.1 h)]
  · rw [ite_eq_right h, ite_eq_right (mt hκ.2 h), zero_div]

end TwistedInertia

/-- **Twisted inertia** (Paper I, Lemma `lem:inertia`, STR-189), coefficientwise: when `B` has
finite hom-sets and `X` has finitely many automorphisms of each object and finitely many classes
of each degree, `|Λ_{K,y}(X)|_n = χ_X(n, K; y)` in every degree `n`, read in `ℚ`. -/
theorem coeff_cardinality_twistedInertia [∀ K K' : B, Finite (K ⟶ K')]
    [∀ x : Y, Finite (x ⟶ x)] (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite)
    (y : Aut K) (n : ℕ) :
    PowerSeries.coeff n (cardinality (TwistedInertia.degree (X := X) (y := y))) =
      X.character n K y := by
  rw [TwistedInertia.coeff_cardinality_eq_finsum hX (fun κ => κ.out) isoClass_out,
    X.character_eq_finsum_twistedPair (hX n) y (fun κ => κ.out) isoClass_out]

/-- **Twisted inertia** (Paper I, Lemma `lem:inertia`, STR-189). Let `B` have finite hom-sets, and
`X` finitely many automorphisms of each object, finitely many classes of each degree and degrees at
least `1`. Then `Λ_{K,y}(X)` is finite in each degree (finite hom-sets, finitely many classes of
each degree), `χ_X(n, K; y) = ∑_x |Θ_y(x)|/|Aut x|` for every `n`, the sum running over the
objects `b(κ)` chosen in the classes `κ` of degree `n`, and `|Λ_{K,y}(X)| = χ_X(K; y)`; the
identities are read in `ℚ`. -/
theorem twistedInertia [∀ K K' : B, Finite (K ⟶ K')] [∀ x : Y, Finite (x ⟶ x)]
    (hX : ∀ n, {κ : IsoClasses Y | X.degree κ.out = n}.Finite) (h1 : ∀ x, 1 ≤ X.degree x)
    (y : Aut K) (b : IsoClasses Y → Y) (hb : ∀ κ, isoClass (b κ) = κ) :
    ((∀ a a' : X.TwistedInertia y, Finite (a ⟶ a')) ∧
      ∀ n, {κ : IsoClasses (X.TwistedInertia y) | TwistedInertia.degree κ.out = n}.Finite) ∧
    (∀ n, (X.character n K y : ℚ) = ∑ᶠ (κ : IsoClasses Y)
        (_ : κ ∈ {κ : IsoClasses Y | X.degree κ.out = n}),
        (Nat.card (X.TwistedPair y (b κ)) : ℚ) / Nat.card (b κ ⟶ b κ)) ∧
    cardinality (TwistedInertia.degree (X := X) (y := y)) =
      PowerSeries.map (Nat.castRingHom ℚ) (X.characterSeries K y) := by
  refine ⟨⟨fun _ _ => inferInstance, fun n => TwistedInertia.finite_setOf_degree (hX n)⟩,
    fun n => X.character_eq_finsum_twistedPair (hX n) y b hb, ?_⟩
  ext n
  rw [PowerSeries.coeff_map, coeff_characterSeries, coeff_cardinality_twistedInertia X hX]
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty (X.FramedPair 0 K) := ⟨fun a => by simpa [a.degree_obj] using h1 a.obj⟩
    rw [ite_eq_left rfl, X.character_eq_zero_of_isEmpty, map_zero, Nat.cast_zero]
  · rw [ite_eq_right hn, eq_natCast]

end GroupoidOver

end Contraction
