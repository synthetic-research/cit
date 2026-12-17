import TranscendentalSyntaxMathlib.Connections.RecordedProg

/-!
# The test `⊥^rts` is realised by no functor

Paper III (Logic) at main 1bc4e5e9, Section 3.3, defines Eng and Seiller's third test `⊥^rts`
(Proposition 3.3, LOG-016) and shows, in the paragraph "Transfer is the same as having a focus"
after Lemma 3.5 (LOG-018), that no focus on `Prog` gives it: it separates two points with the same
outcome. The research record of this test adds Theorem D, being placed in Paper III Section 3.3:
no encoding into any other category realises `⊥^rts` at a focus and is a functor, and the
canonical host `Prog^rt` realises it. This module formalises Theorem D in the abstract layer.

**Realising an orthogonality** (`Realisation`). Let `P` be a category with an object `I`, a class
of *genuine* morphisms, and a relation `orth` between the points `I ⟶ R` and the tests `R ⟶ I` of
each object. A realisation of `orth` in a category `C` is a map of objects and of morphisms of `P`
into `C` and a focus, a predicate on the endomorphisms of the image of `I`, such that
* (E2 at `I`) the identity of `I` goes to the identity, and
* (E3) the focus accepts the composite of the images of a genuine point and a genuine test
  exactly when they are related by `orth`.

Nothing else is asked: no tensor, no duals, no symmetry, and not (E1).

* **A functorial realisation reads the outcome alone** (`Realisation.orth_iff_of_map_comp`): if
  the map is functorial on `u` and `x`, then `orth u x` holds exactly when `orth (x ∘ u) ζ` does,
  where `ζ = 𝟙 I`. So two genuine pairs with the same outcome are both related or both not
  (`Realisation.orth_iff_of_comp_eq`). This is Paper III's paragraph "Transfer is the same as
  having a focus" for any host, with the focus read through the realisation.
* **Theorem D(1)** (`Realisation.map_comp_ne`): if `orth (x ∘ u) ζ` holds and `orth u x` does not,
  the realisation is not functorial on `u` and `x`.

**The test `⊥^rts`** (`RootsData`). The roots of genuine morphisms take values in a commutative
monoid `M` of records (the literal-free configurations under the product), and `δ : M → (I ⟶ I)`
sends a record `K` to the scalar `δ_K` with the weight `1` at `K`. By the record's Lemma A, for
genuine series `u ⊥^rts x` holds exactly when `x ∘ u = δ_{ρ(u)ρ(x)}` (`RootsData.Orth`), and this
normal form is taken as the definition here; the three-party test is
`y ∘ f ∘ u = δ_{ρ(u)ρ(f)ρ(y)}` (`RootsData.Orth3`).

* **Theorem D(1) for `⊥^rts`** (`RootsData.map_comp_ne`): when `ρ(ζ) = 1`, a genuine point `u`
  and test `x` whose outcome is a single clause equal to its own roots, `x ∘ u = δ_{ρ(x ∘ u)}`,
  but not `δ_{ρ(u)ρ(x)}`, are a pair on which no realisation of `⊥^rts` is functorial. Paper III's
  own example of Section 3.3, `u = [a⁺(y), r(y)]` and `x = [a⁻(c₀)]`, is such a pair: the outcome
  is `[r(c₀)]` and the roots are `[r(y)]`. That computation is about the series at `1` and is not
  formalised here.
* **Theorem D(3)** (`RootsData.not_realised_by_functor`): in particular, no functor from `P`
  realises `⊥^rts` at any focus; with the identity functor this is Paper III's sentence "no focus
  gives it" (`RootsData.not_realised_by_focus`).
* **Theorem D(4): the canonical host** (`RootsData.canonical`). In `P × BM`, with
  `ι(f) := (f, ρ(f))` and the focus `F_rts(s, K) := (s = δ_K)`, (E3) holds for every pair
  (`RootsData.canonical_realises`); (E2 at `I`) holds exactly when `ρ(ζ) = 1`. (E1) holds exactly
  when the roots of a tensor product are the product of the roots
  (`RootsData.canonical_map_tensorHom_iff`), and a structure map with roots `1` goes to the
  structure map of `P × BM` (`RootsData.canonical_map_of_roots_eq_one`). The encoding is functorial
  on `f` and `g` exactly when `ρ(g ∘ f) = ρ(f)ρ(g)` (`RootsData.canonical_map_comp_iff`), and the
  host decides the three-party test by associativity (`RootsData.canonical_focus_comp_comp_iff`,
  the record's transfer for `Prog^rt`).

Theorem D(2), that every host satisfying (E1) to (E3) decides three-party tests as `Prog^rt` does,
is not formalised here.

It uses `OneObject`, `OneObject.toElem`, `OneObject.ofElem` and the product monoidal structure
(`TranscendentalSyntaxMathlib/Connections/RecordedProg.lean`), and no declaration of the core.
-/

namespace Contraction.Logic

open CategoryTheory MonoidalCategory

universe u₁ v₁ u₂ v₂ w

/-! ### Realising an orthogonality at a focus -/

section Realisation

variable {P : Type u₁} [Category.{v₁} P] {I : P}
variable {Genuine : ∀ {R S : P}, (R ⟶ S) → Prop}
variable {orth : ∀ {R : P}, (I ⟶ R) → (R ⟶ I) → Prop}

variable (I Genuine orth) in
/-- **An encoding that realises an orthogonality at a focus** (Theorem D, being placed in Paper III
(Logic) Section 3.3): objects and morphisms of `P` go to `C`, the identity of `I` goes to the
identity (E2 at `I`), and a focus on the endomorphisms of the image of `I` accepts the composite of
the images of a genuine point and a genuine test exactly when they are related (E3). -/
structure Realisation (C : Type u₂) [Category.{v₂} C] where
  /-- The image of an object. -/
  obj : P → C
  /-- The image of a morphism. -/
  map : ∀ {R S : P}, (R ⟶ S) → (obj R ⟶ obj S)
  /-- The focus of the host. -/
  focus : (obj I ⟶ obj I) → Prop
  /-- (E2) at `I`: the empty series `ζ = 𝟙 I` goes to the identity. -/
  map_id : map (𝟙 I) = 𝟙 (obj I)
  /-- (E3): the focus decides `orth` on genuine points and tests. -/
  realises : ∀ {R : P} (u : I ⟶ R) (x : R ⟶ I), Genuine u → Genuine x →
    (focus (map u ≫ map x) ↔ orth u x)

variable {C : Type u₂} [Category.{v₂} C] (ι : Realisation I Genuine orth C)

/-- **A functorial realisation reads the outcome alone** (Paper III (Logic) at main 1bc4e5e9, the
paragraph "Transfer is the same as having a focus" after Lemma 3.5, LOG-018, for any host): if
`ι(x ∘ u) = ι(x) ∘ ι(u)`, then `u` and `x` are related exactly when the outcome `x ∘ u`, read as a
point of `I`, is related to the test `ζ`. -/
theorem Realisation.orth_iff_of_map_comp {R : P} {u : I ⟶ R} {x : R ⟶ I} (hu : Genuine u)
    (hx : Genuine x) (hux : Genuine (u ≫ x)) (hid : Genuine (𝟙 I))
    (h : ι.map (u ≫ x) = ι.map u ≫ ι.map x) : orth u x ↔ orth (u ≫ x) (𝟙 I) := by
  rw [← ι.realises u x hu hx, ← h, ← ι.realises (u ≫ x) (𝟙 I) hux hid, ι.map_id,
    Category.comp_id]

/-- **Pairs with the same outcome are related alike** under a realisation that is functorial on
both: an orthogonality that separates two genuine pairs with one outcome has no such
realisation. -/
theorem Realisation.orth_iff_of_comp_eq {R R' : P} {u : I ⟶ R} {x : R ⟶ I} {u' : I ⟶ R'}
    {x' : R' ⟶ I} (hu : Genuine u) (hx : Genuine x) (hu' : Genuine u') (hx' : Genuine x')
    (hux : Genuine (u ≫ x)) (hid : Genuine (𝟙 I)) (h : ι.map (u ≫ x) = ι.map u ≫ ι.map x)
    (h' : ι.map (u' ≫ x') = ι.map u' ≫ ι.map x') (heq : u ≫ x = u' ≫ x') :
    orth u x ↔ orth u' x' := by
  rw [ι.orth_iff_of_map_comp hu hx hux hid h,
    ι.orth_iff_of_map_comp hu' hx' (heq ▸ hux) hid h', heq]

/-- **Theorem D(1)** (Theorem D, being placed in Paper III (Logic) Section 3.3): if the outcome
`x ∘ u` of a genuine pair is related to `ζ` but `u` is not related to `x`, then no realisation is
functorial on `u` and `x`. Only (E2) at `I` and (E3) are used. -/
theorem Realisation.map_comp_ne {R : P} {u : I ⟶ R} {x : R ⟶ I} (hu : Genuine u)
    (hx : Genuine x) (hux : Genuine (u ≫ x)) (hid : Genuine (𝟙 I)) (h₁ : orth (u ≫ x) (𝟙 I))
    (h₂ : ¬ orth u x) : ι.map (u ≫ x) ≠ ι.map u ≫ ι.map x := fun h =>
  h₂ ((ι.orth_iff_of_map_comp hu hx hux hid h).2 h₁)

end Realisation

/-! ### The test `⊥^rts` -/

/-- **Roots data** on a category `P` with an object `I` (the record of the test `⊥^rts`,
definition D1, being placed in Paper III (Logic) Section 3.3): the genuine morphisms (finitely many
clauses, integer weights), their roots in a commutative monoid `M` of records (the product of the
plain terms of all clauses, a literal-free configuration), and the scalar `δ_K` of a record. -/
structure RootsData (P : Type u₁) [Category.{v₁} P] (I : P) (M : Type w) [CommMonoid M] where
  /-- The genuine morphisms. -/
  Genuine : ∀ {R S : P}, (R ⟶ S) → Prop
  /-- The roots of a morphism. -/
  roots : ∀ {R S : P}, (R ⟶ S) → M
  /-- The scalar `δ_K` with the weight `1` at the record `K`. -/
  delta : M → (I ⟶ I)

namespace RootsData

variable {P : Type u₁} [Category.{v₁} P] {I : P} {M : Type w} [CommMonoid M]
variable (r : RootsData P I M)

/-- **The test `⊥^rts`** in the normal form of the record's Lemma A, for Paper III (Logic) at main
1bc4e5e9, Proposition 3.3 (LOG-016), third line: `u ⊥^rts x` when `x ∘ u = δ_{ρ(u)ρ(x)}`, the
outcome is the single clause of the roots of `u + x`, with the weight `1`. -/
def Orth {R : P} (u : I ⟶ R) (x : R ⟶ I) : Prop :=
  u ≫ x = r.delta (r.roots u * r.roots x)

/-- **The three-party test** `⊥^rts_3(u, f, y)`: `y ∘ f ∘ u = δ_{ρ(u)ρ(f)ρ(y)}`. -/
def Orth3 {R S : P} (u : I ⟶ R) (f : R ⟶ S) (y : S ⟶ I) : Prop :=
  u ≫ f ≫ y = r.delta (r.roots u * r.roots f * r.roots y)

/-- A point `v` of `I` passes the test `ζ` exactly when it is the single clause of its own roots,
when `ζ` has the roots `1`. -/
theorem orth_id_iff (hid : r.roots (𝟙 I) = 1) (v : I ⟶ I) :
    r.Orth v (𝟙 I) ↔ v = r.delta (r.roots v) := by
  rw [Orth, Category.comp_id, hid, mul_one]

/-- **Theorem D(1) for `⊥^rts`** (Theorem D, being placed in Paper III (Logic) Section 3.3): let
`ζ` have the roots `1`, and let a genuine point `u` and test `x` have an outcome that is the single
clause of its own roots, `x ∘ u = δ_{ρ(x ∘ u)}`, but not that of the roots of `u + x`,
`x ∘ u ≠ δ_{ρ(u)ρ(x)}`. Then no realisation of `⊥^rts` is functorial on `u` and `x`: the encoding
is not a functor. Paper III's example of Section 3.3, `u = [a⁺(y), r(y)]` and `x = [a⁻(c₀)]`, is
such a pair. -/
theorem map_comp_ne {C : Type u₂} [Category.{v₂} C]
    (ι : Realisation I r.Genuine r.Orth C) (hid : r.roots (𝟙 I) = 1) {R : P} {u : I ⟶ R}
    {x : R ⟶ I} (hu : r.Genuine u) (hx : r.Genuine x) (hux : r.Genuine (u ≫ x))
    (hgid : r.Genuine (𝟙 I)) (hself : u ≫ x = r.delta (r.roots (u ≫ x)))
    (hne : u ≫ x ≠ r.delta (r.roots u * r.roots x)) : ι.map (u ≫ x) ≠ ι.map u ≫ ι.map x :=
  ι.map_comp_ne hu hx hux hgid ((r.orth_id_iff hid _).2 hself) hne

/-- **No functor realises `⊥^rts`** (Theorem D, being placed in Paper III (Logic) Section 3.3):
for every functor `G` from `P` and every focus on the endomorphisms of `G(I)`, the focus does not
decide `⊥^rts` on the images of genuine points and tests, given one pair as in
`RootsData.map_comp_ne`. -/
theorem not_realised_by_functor {C : Type u₂} [Category.{v₂} C] (G : P ⥤ C)
    (focus : (G.obj I ⟶ G.obj I) → Prop) (hid : r.roots (𝟙 I) = 1) {R : P} {u : I ⟶ R}
    {x : R ⟶ I} (hu : r.Genuine u) (hx : r.Genuine x) (hux : r.Genuine (u ≫ x))
    (hgid : r.Genuine (𝟙 I)) (hself : u ≫ x = r.delta (r.roots (u ≫ x)))
    (hne : u ≫ x ≠ r.delta (r.roots u * r.roots x)) :
    ¬ ∀ {R : P} (u : I ⟶ R) (x : R ⟶ I), r.Genuine u → r.Genuine x →
      (focus (G.map u ≫ G.map x) ↔ r.Orth u x) := fun h =>
  let ι : Realisation I r.Genuine r.Orth C :=
    { obj := G.obj, map := G.map, focus := focus, map_id := G.map_id I, realises := h }
  r.map_comp_ne ι hid hu hx hux hgid hself hne (G.map_comp u x)

/-- **No focus gives `⊥^rts`** (Paper III (Logic) at main 1bc4e5e9, Section 3.3, the paragraph
"Transfer is the same as having a focus" after Lemma 3.5, LOG-018: "no focus gives it"; the case
of Theorem D with the identity functor): no predicate on the scalars of `P` accepts `x ∘ u`
exactly when `u ⊥^rts x`, given one pair as in `RootsData.map_comp_ne`. -/
theorem not_realised_by_focus (focus : (I ⟶ I) → Prop) (hid : r.roots (𝟙 I) = 1) {R : P}
    {u : I ⟶ R} {x : R ⟶ I} (hu : r.Genuine u) (hx : r.Genuine x) (hux : r.Genuine (u ≫ x))
    (hgid : r.Genuine (𝟙 I)) (hself : u ≫ x = r.delta (r.roots (u ≫ x)))
    (hne : u ≫ x ≠ r.delta (r.roots u * r.roots x)) :
    ¬ ∀ {R : P} (u : I ⟶ R) (x : R ⟶ I), r.Genuine u → r.Genuine x →
      (focus (u ≫ x) ↔ r.Orth u x) := fun h =>
  r.not_realised_by_functor (𝟭 P) focus hid hu hx hux hgid hself hne fun u x hu hx => h u x hu hx

end RootsData

/-! ### The canonical host `P × BM` -/

namespace RootsData

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] {M : Type w} [CommMonoid M]
variable (r : RootsData P (𝟙_ P) M)

/-- **The canonical host** (Theorem D(4) and Theorem B(2), being placed in Paper III (Logic)
Section 3.3): `P × BM`, with `ι(f) := (f, ρ(f))` and the focus `F_rts(s, K) := (s = δ_K)`. For
`P = Prog` this is `Prog^rt` with its encoding of genuine series. It realises `⊥^rts` when `ζ` has
the roots `1`. -/
def canonical (hid : r.roots (𝟙 (𝟙_ P)) = 1) :
    Realisation (𝟙_ P) r.Genuine r.Orth (P × OneObject M) where
  obj R := (R, OneObject.star M)
  map f := (f, OneObject.ofElem (r.roots f))
  focus s := s.1 = r.delta (OneObject.toElem s.2)
  map_id := Prod.hom_ext rfl (OneObject.hom_ext hid)
  realises u x _ _ := by
    show u ≫ x = r.delta (r.roots x * r.roots u) ↔ u ≫ x = r.delta (r.roots u * r.roots x)
    rw [mul_comm]

variable (hid : r.roots (𝟙 (𝟙_ P)) = 1)

theorem canonical_map {X Y : P} (f : X ⟶ Y) :
    (r.canonical hid).map f = (f, OneObject.ofElem (r.roots f)) := rfl

/-- **(E3) for the canonical host** (Theorem B(2), being placed in Paper III (Logic) Section 3.3):
`F_rts(ι(x) ∘ ι(u))` holds exactly when `u ⊥^rts x`, for every point and test. -/
theorem canonical_realises {R : P} (u : 𝟙_ P ⟶ R) (x : R ⟶ 𝟙_ P) :
    (r.canonical hid).focus ((r.canonical hid).map u ≫ (r.canonical hid).map x) ↔ r.Orth u x := by
  show u ≫ x = r.delta (r.roots x * r.roots u) ↔ u ≫ x = r.delta (r.roots u * r.roots x)
  rw [mul_comm]

/-- **(E1) for the canonical host**: `ι(f ⊗ g) = ι(f) ⊗ ι(g)` exactly when the roots of `f ⊗ g`
are the product of those of `f` and `g`. -/
theorem canonical_map_tensorHom_iff {X Y X' Y' : P} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (r.canonical hid).map (f ⊗ₘ g) =
        ((r.canonical hid).map f ⊗ₘ (r.canonical hid).map g :
          ((X, OneObject.star M) ⊗ (X', OneObject.star M) : P × OneObject M) ⟶ _) ↔
      r.roots (f ⊗ₘ g) = r.roots f * r.roots g := by
  constructor
  · intro h
    exact congrArg (fun p => OneObject.toElem (Prod.snd p)) h
  · intro h
    exact Prod.hom_ext rfl (OneObject.hom_ext h)

/-- **(E2) for the canonical host**: a morphism with the roots `1`, such as a structure map, goes
to itself with the record `1`, which is the structure map of `P × BM` with the same name. -/
theorem canonical_map_of_roots_eq_one {X Y : P} (w : X ⟶ Y) (hw : r.roots w = 1) :
    (r.canonical hid).map w = (w, 𝟙 (OneObject.star M)) :=
  Prod.hom_ext rfl (OneObject.hom_ext hw)

/-- **The canonical encoding is functorial on `f` and `g` exactly when the roots of `g ∘ f` are the
product of their roots.** By Theorem D(1) this fails for the pair of Paper III's example. -/
theorem canonical_map_comp_iff {X Y Z : P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (r.canonical hid).map (f ≫ g) = (r.canonical hid).map f ≫ (r.canonical hid).map g ↔
      r.roots (f ≫ g) = r.roots f * r.roots g := by
  constructor
  · intro h
    have h2 := congrArg (fun p => OneObject.toElem (Prod.snd p)) h
    change r.roots (f ≫ g) = r.roots g * r.roots f at h2
    rw [h2, mul_comm]
  · intro h
    refine Prod.hom_ext rfl (OneObject.hom_ext ?_)
    change r.roots (f ≫ g) = r.roots g * r.roots f
    rw [h, mul_comm]

/-- **Transfer in the canonical host** (Theorem B(2), being placed in Paper III (Logic)
Section 3.3): the focus decides the three-party test on the composite of the three images,
whichever way it is bracketed. -/
theorem canonical_focus_comp_comp_iff {R S : P} (u : 𝟙_ P ⟶ R) (f : R ⟶ S) (y : S ⟶ 𝟙_ P) :
    (r.canonical hid).focus
        ((r.canonical hid).map u ≫ (r.canonical hid).map f ≫ (r.canonical hid).map y) ↔
      r.Orth3 u f y := by
  show u ≫ f ≫ y = r.delta (r.roots y * r.roots f * r.roots u) ↔
    u ≫ f ≫ y = r.delta (r.roots u * r.roots f * r.roots y)
  rw [mul_comm (r.roots y * r.roots f), mul_comm (r.roots y), ← mul_assoc]

end RootsData

end Contraction.Logic
