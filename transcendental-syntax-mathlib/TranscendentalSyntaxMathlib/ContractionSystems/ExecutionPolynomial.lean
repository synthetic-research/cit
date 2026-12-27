import TranscendentalSyntaxMathlib.Algebra.PolynomialExtensions
import TranscendentalSyntaxMathlib.ContractionSystems.Multiplicities

/-!
# Execution is a polynomial functor

Paper I (Structure) at main 0e8f3800, Section 5: Definition 5.10 (The polynomial of execution,
`def:polynomial-execution`, STR-094), Theorem 5.11 (Execution is a polynomial functor,
`thm:representation`, STR-095) and Corollary 5.12 (Executions as values, `cor:executions`,
STR-096), in the form of the contraction systems of Section 4: for every contraction system that
satisfies (C2), every selection `σ` and every groupoid `X` over `R_k`.

* **The polynomial of execution** `P_σ = (R_k ← Lf_σ → Sh_σ → R_k)` (Definition 5.10,
  `executionPolynomial`): its shapes are the executions over the generic programme, `R_k` over
  itself (`configurationsOver`); the leaves of a shape are its instances, and the lift `(φ, g)_v`
  of an isomorphism `(φ, g)` moves the leaf `v` to `φ(v)` (`shapeLeaves`); the input of a leaf is
  the configuration at its instance, and that of `(φ, g)_v` the morphism `g_v` (`shapeInput`); the
  output of a shape is its residual. `P_σ(X)` is its extension at `X`, a groupoid over `R_k` with
  the weight `∏_v w(x_v)` and the degree `∑_v n(x_v)` (`polyExt`). `P_{(1_A, R)} = P_{(A, R)}`
  (`executionPolynomial_indicator`).
* **Theorem 5.11.** `Φ_X : P_σ(X) → Int_σ(X)` (`polyExtToInt`) sends `(Γ, (x_v, ω_v)_v)` to
  `ω_*Γ`, with the instances of `Γ`, the objects `x_v`, and the pairs of `Γ` moved by
  `(v, r) ↦ (v, ω_v(r))`, each with the mark of the pair it is moved from (`polyExtToIntObj`,
  `polyExtToIntObj_c`), and a morphism `((φ, g), ξ)` to `(φ, ξ)` (`polyExtToIntHom`). It is a map
  over `R_k` whose bijections on residuals are the restrictions of `(v, r) ↦ (v, ω_v(r))`
  (`polyExtToInt_pos`). It is fully faithful, a morphism `(φ, h)` between images coming from the
  isomorphism of shapes `g_v := ω'^{-1}_{φ v} p(h_v) ω_v` (`polyExtToIntFullyFaithful`), and
  surjective on objects, every execution being the image of its own shape with identity frames
  (`polyExtOf`, `polyExtToInt_surjective`); so it is an equivalence (`polyExtToInt_isEquivalence`).
  It keeps weights and degrees (`polyExtToInt_keeps`). It is natural:
  `Φ_Y ∘ P_σ(G, a) = G_* ∘ Φ_X` as maps over `R_k` (`polyExtToInt_naturality`). At the generic
  programme, `Φ_{R_k} ∘ η = Id`, as functors (`eta_comp_polyExtToInt`) and as maps over `R_k`
  for `η` with the identity natural isomorphism (`etaOver`, `etaOver_comp_polyExtToInt`).
* **Corollary 5.12**, in this form: for a requirement `R` and a set of symbols `A`,
  `Φ_X : P_{(A, R)}(X) → Int_{(A, R)}(X)` is an equivalence over `R_k` that keeps weights and
  degrees (`polyExtToInt_symbolSelection`).

Lean reads the text as for Theorem 4.34, with `R_k` in place of `R_c` and pairs and marks in place
of links and stage marks: the selection of a multiplicity function `m` relative to a requirement
`R` is `multiplicitySelection R m`, and that of a set of symbols `A` is `symbolSelection R A`;
selections give marks to every pair of types, read only on the complementary pairs. The frames
`ω_v` are the morphisms `frame v` of the extension. Lean's groupoids over `R_k` are those of
Section 4, with finite hom-sets, weights and degrees. The naturality is an equality of maps over
`R_k`, and `Φ_{R_k} ∘ η = Id` one of functors and of maps over `R_k`. By hand remain the theorem
for the groupoids of Definition 5.2 whose hom-sets are not all finite; the stellar form of the
theorem and of the corollary, through Lemma 4.12 (The stellar reading), with
`X_A = Int_{(A, Req(X))}(X)` and `X^cp_A = Int_{(A, R_cp)}(X)` for a programme `X`; and `P^cp_A`
of Definition 5.10(6).

The package declarations used are those of `Algebra/GroupoidPolynomials.lean`,
`Algebra/PolynomialExtensions.lean`, `Algebra/GroupoidsOver.lean`, `Algebra/IndexedFamilies.lean`,
`Algebra/FamilyComponents.lean` and `Algebra/Selections.lean`; those of
`ContractionSystems/PartialSystems.lean`, `ContractionSystems/MarkedMatchings.lean`,
`ContractionSystems/Families.lean` and `ContractionSystems/ProductsOfFamilies.lean`;
`Execution.ext` and `MapOver.ext_pos` (`ContractionSystems/MapsAndEquivalences.lean`); and
`configurationsOver`, `multiplicitySelection`, `multiplicitySelection_indicator` and
`symbolSelection` (`ContractionSystems/Multiplicities.lean`). No core declaration is used.
-/

open CategoryTheory

universe u v w w' x x' y y' t t'

namespace Contraction

namespace IndexedFamily

variable {Y : Type*} [Groupoid Y] {F F' : IndexedFamily Y}

/-- Two morphisms of families are equal when their bijections are and their morphisms agree, as
morphisms between equal objects. -/
theorem Hom.ext_heq {f g : F ⟶ F'} (hp : f.perm = g.perm) (hm : ∀ i, HEq (f.map i) (g.map i)) :
    f = g := by
  obtain ⟨p, m⟩ := f
  obtain ⟨q, n⟩ := g
  obtain rfl : p = q := hp
  obtain rfl : m = n := funext fun i => eq_of_heq (hm i)
  rfl

variable {F'' : IndexedFamily Y}

/-- The morphism `g_i : y_i → y'_j` of a morphism `(φ, g)` of families, at `j = φ i`. -/
def Hom.mapTo (f : F ⟶ F') (i : F.Index) (j : F'.Index) (h : f.perm i = j) :
    F.member i ⟶ F'.member j :=
  f.map i ≫ eqToHom (congrArg F'.member h)

theorem Hom.mapTo_id (i : F.Index) (h : (𝟙 F : F ⟶ F).perm i = i) :
    Hom.mapTo (𝟙 F) i i h = 𝟙 _ :=
  (Category.id_comp _).trans (eqToHom_refl _ _)

theorem Hom.mapTo_self (f : F ⟶ F') (i : F.Index) (h : f.perm i = f.perm i) :
    Hom.mapTo f i (f.perm i) h = f.map i :=
  (congrArg (f.map i ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)

theorem Hom.mapTo_comp (f : F ⟶ F') (g : F' ⟶ F'') {i : F.Index} {j : F'.Index}
    {k : F''.Index} (h : (f ≫ g).perm i = k) (h₁ : f.perm i = j) (h₂ : g.perm j = k) :
    Hom.mapTo (f ≫ g) i k h = Hom.mapTo f i j h₁ ≫ Hom.mapTo g j k h₂ := by
  subst h₁
  subst h₂
  simp [Hom.mapTo, comp_map, comp_perm]

end IndexedFamily

namespace GroupoidPolynomial.Extension

variable {I : Type*} [Groupoid I] {J : Type*} [Groupoid J] {F : GroupoidPolynomial I J}
  {Y : Type*} [Groupoid Y] {p : Y ⥤ I}

/-- The extension has finite hom-sets when the shapes and `Y` have. -/
theorem finite_hom (hY : ∀ y y' : Y, Finite (y ⟶ y')) (hS : ∀ b b' : F.Shape, Finite (b ⟶ b'))
    (e e' : F.Extension p) : Finite (e ⟶ e') := by
  have := hS e.shape e'.shape
  have := hY
  exact Finite.of_injective (fun f : Hom e e' =>
      (⟨f.shape, fun s => f.obj s _ rfl⟩ :
        Σ β : e.shape ⟶ e'.shape, ∀ s, e.obj s ⟶ e'.obj (F.leaves.map β s)))
    fun f g h => by
      obtain ⟨β, ξ, c⟩ := f
      obtain ⟨β', ξ', c'⟩ := g
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
      exact Hom.ext rfl fun s => congrFun (eq_of_heq h') s

end GroupoidPolynomial.Extension

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

/-! ## Moving the pairs of a marked object along a morphism of `R_k` -/

section Transport

variable {σ : Selection ℕ Ty} {Y : GroupoidOver.{u, v, w, w', x, x'} K}
  {Y' : GroupoidOver.{u, v, w, w', y, y'} K} (h2 : K.Natural)

/-- The object `(y₁, f N, c ∘ f⁻¹)` of `E_σ(Y')`, for an object `(y, N, c)` of `E_σ(Y)` and a
morphism `f : p(y) → p'(y₁)` of `R_k`: the pairs and marks moved along `f`. -/
def Marked.transport (z : K.Marked σ Y) (y₁ : Y'.Obj)
    (f : Y.over.proj.obj z.y ⟶ Y'.over.proj.obj y₁) : K.Marked σ Y' where
  y := y₁
  N := z.N.map (sym2Equiv f.toEquiv).toEmbedding
  c t := z.c (Sym2.map f.toEquiv.symm t)
  res := K.transport (Unmatched.mapEquiv f.toEquiv z.N) z.res
  isMatching := isMatching_map f z.isMatching
  contract_eq := by
    have h := h2 f.toEquiv z.isMatching
    rw [z.contract_eq, f.transport_eq] at h
    simpa using h
  complete r hr := by
    have hr' : K.typ (Y.over.proj.obj z.y).C (f.toEquiv.symm r) ∈ σ.required := by
      rwa [← typ_toEquiv f, Equiv.apply_symm_apply]
    obtain ⟨t, ht, hrt⟩ := z.complete _ hr'
    exact ⟨Sym2.map f.toEquiv t, Finset.mem_map_of_mem _ ht,
      Sym2.mem_map.2 ⟨_, hrt, Equiv.apply_symm_apply _ _⟩⟩
  one_le t ht := z.one_le _ (Unmatched.mem_map_sym2Equiv.1 ht)
  le_marks t ht := by
    have h := z.le_marks _ (Unmatched.mem_map_sym2Equiv.1 ht)
    have e := pairTypes_toEquiv f (Sym2.map f.toEquiv.symm t)
    rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id] at e
    rwa [← e] at h
  eq_zero t ht := z.eq_zero _ (fun h => ht (Unmatched.mem_map_sym2Equiv.2 h))

/-- `E_σ(G, a)` moves the pairs along `a`. -/
theorem markedMapObj_eq_transport (F : MapOver Y Y') (z : K.Marked σ Y) :
    markedMapObj h2 σ F z = Marked.transport h2 z (F.functor.obj z.y) (F.iso.hom.app z.y) :=
  rfl

/-- Moving along `f` and then along `f'` is moving along `f ≫ f'`. -/
theorem Marked.transport_transport {Y'' : GroupoidOver.{u, v, w, w', t, t'} K}
    (z : K.Marked σ Y) (y₁ : Y'.Obj) (y₂ : Y''.Obj)
    (f : Y.over.proj.obj z.y ⟶ Y'.over.proj.obj y₁)
    (f' : Y'.over.proj.obj y₁ ⟶ Y''.over.proj.obj y₂) :
    Marked.transport h2 (Marked.transport h2 z y₁ f) y₂ f' = Marked.transport h2 z y₂ (f ≫ f') :=
  Marked.ext rfl (heq_of_eq (map_sym2Equiv_trans f.toEquiv f'.toEquiv z.N).symm)
    (heq_of_eq (funext fun t => congrArg z.c (Sym2.map_map t)))

/-- Moving along an identity changes nothing. -/
theorem Marked.transport_id (z : K.Marked σ Y) (f : Y.over.proj.obj z.y ⟶ Y.over.proj.obj z.y)
    (hf : f = 𝟙 _) : Marked.transport h2 z z.y f = z := by
  subst hf
  exact Marked.ext rfl (heq_of_eq (map_sym2Equiv_refl z.N))
    (heq_of_eq (funext fun t => congrArg z.c (congrFun Sym2.map_id t)))

/-- A morphism between objects moved along `f` and `f'`, when the square with a morphism `g` of
`E_σ(Y)` commutes. -/
def Marked.transportHom {z z' : K.Marked σ Y} {y₁ y₁' : Y'.Obj}
    (f : Y.over.proj.obj z.y ⟶ Y'.over.proj.obj y₁)
    (f' : Y.over.proj.obj z'.y ⟶ Y'.over.proj.obj y₁') (g : z ⟶ z') (g' : y₁ ⟶ y₁')
    (hsq : ∀ r, (Y'.over.proj.map g').toEquiv (f.toEquiv r) =
      f'.toEquiv ((Y.over.proj.map g.base).toEquiv r)) :
    Marked.transport h2 z y₁ f ⟶ Marked.transport h2 z' y₁' f' where
  base := g'
  map_N := (map_sym2Equiv_comm _ _ _ _ hsq z.N).trans
    (congrArg (fun N => N.map (sym2Equiv f'.toEquiv).toEmbedding) g.map_N)
  map_c t := (congrArg z'.c (sym2_map_comm _ _ _ _ (fun r => (Equiv.symm_apply_eq _).2
      ((congrArg (⇑(Y'.over.proj.map g').toEquiv) (f.toEquiv.apply_symm_apply r)).symm.trans
        (hsq _))) t)).trans (g.map_c _)

/-- A morphism `b` of `Y` with a morphism `k` between the objects moved along `f` and `f'` in the
square is a morphism of `E_σ(Y)`. -/
def Marked.homOfTransport {z z' : K.Marked σ Y} {y₁ y₁' : Y'.Obj}
    (f : Y.over.proj.obj z.y ⟶ Y'.over.proj.obj y₁)
    (f' : Y.over.proj.obj z'.y ⟶ Y'.over.proj.obj y₁') (b : z.y ⟶ z'.y)
    (k : Marked.transport h2 z y₁ f ⟶ Marked.transport h2 z' y₁' f')
    (hsq : ∀ r, (Y'.over.proj.map (X := y₁) (Y := y₁') k.base).toEquiv (f.toEquiv r) =
      f'.toEquiv ((Y.over.proj.map b).toEquiv r)) : z ⟶ z' where
  base := b
  map_N := (Finset.map_injective (sym2Equiv f'.toEquiv).toEmbedding)
    ((map_sym2Equiv_comm _ _ _ _ hsq z.N).symm.trans k.map_N)
  map_c t := (congrArg z'.c ((congrArg (Sym2.map f'.toEquiv.symm)
      (sym2_map_comm _ _ _ _ hsq t)).trans ((sym2Equiv _).left_inv _)).symm).trans
    ((k.map_c (Sym2.map f.toEquiv t)).trans (congrArg z.c ((sym2Equiv _).left_inv t)))

end Transport

/-! ## The polynomial of execution -/

section Polynomial

variable (h2 : K.Natural) (σ : Selection ℕ Ty)

/-- **The leaves** of the shapes: the instances `V` of a shape, and the bijection `φ` of an
isomorphism `(φ, g)`. -/
abbrev shapeLeaves : Execution σ (configurationsOver K) ⥤ Type u where
  obj e := e.toMarked.y.Index
  map f := ↾(Marked.Hom.base f).perm
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- **The input** of a leaf `(Γ, v)`, the configuration `K_v` at its instance `v`, and of the lift
`(φ, g)_v`, the morphism `g_v`. -/
def shapeInput : (shapeLeaves (K := K) σ).Elements ⥤ K.Configurations where
  obj l := l.obj.toMarked.y.member l.val
  map {l l'} f := IndexedFamily.Hom.mapTo (Marked.Hom.base f.hom) l.val l'.val f.map_val
  map_id _ := IndexedFamily.Hom.mapTo_id _ _
  map_comp f g := IndexedFamily.Hom.mapTo_comp _ _ _ f.map_val g.map_val

/-- **The polynomial of execution** `P_σ = (R_k ← Lf_σ → Sh_σ → R_k)` (Paper I, Definition 5.10):
its shapes are the executions over the generic programme `R_k`, its leaves their instances, the
input of a leaf the configuration at its instance, and the output of a shape its residual. -/
noncomputable abbrev executionPolynomial :
    GroupoidPolynomial.{max (u + 1) v, u, u} K.Configurations K.Configurations where
  Shape := Execution σ (configurationsOver K)
  leaves := shapeLeaves σ
  fintype e := e.toMarked.y.fintype
  input := shapeInput σ
  output := (int h2 σ (configurationsOver K)).over.proj

/-- **`P_σ(X)`**, the extension of the polynomial of execution at a groupoid `X` over `R_k`, as a
groupoid over `R_k`, with the weight `∏_v w(x_v)` and the degree `∑_v n(x_v)` (Paper I,
Definition 5.10(5)). -/
noncomputable abbrev polyExt (X : GroupoidOver.{u, v, w, w', x, x'} K) :
    GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K where
  Obj := (executionPolynomial h2 σ).Extension X.over.proj
  finiteHom := GroupoidPolynomial.Extension.finite_hom (fun _ _ => inferInstance)
    fun b b' => (int h2 σ (configurationsOver K)).finiteHom b b'
  «over» := GroupoidPolynomial.Extension.over (executionPolynomial h2 σ) X.over

variable {h2 σ} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- The family `(x_v)_v` of an object `(Γ, (x_v, ω_v)_v)` of `P_σ(X)`. -/
abbrev polyFamily (e : (polyExt h2 σ X).Obj) : Family X :=
  ⟨e.shape.toMarked.y.Index, e.obj⟩

/-- The frames as one bijection of positions, `(v, r) ↦ (v, ω_v(r))`. -/
def framePos (e : (polyExt h2 σ X).Obj) :
    Family.Pos e.shape.toMarked.y ≃ Family.Pos (polyFamily e) :=
  Equiv.sigmaCongr (Equiv.refl _) fun v => (e.frame v).toEquiv

/-- The frames as one morphism of `R_k`, from the configuration of the family of the shape to
that of `(x_v)_v`. -/
noncomputable def frameHom (e : (polyExt h2 σ X).Obj) :
    (fam (configurationsOver K)).over.proj.obj e.shape.toMarked.y ⟶
      (fam X).over.proj.obj (polyFamily e) :=
  ⟨framePos e, K.transport_prod
    (S := fun v => ((configurationsOver K).over.proj.obj (e.shape.toMarked.y.member v)).S)
    (S' := fun v => (X.over.proj.obj (e.obj v)).S) (Equiv.refl _)
    (fun v => (e.frame v).toEquiv)
    (fun v => ((configurationsOver K).over.proj.obj (e.shape.toMarked.y.member v)).C)
    (fun v => (X.over.proj.obj (e.obj v)).C) fun v => (e.frame v).transport_eq⟩

theorem frameHom_toEquiv (e : (polyExt h2 σ X).Obj) : (frameHom e).toEquiv = framePos e := rfl

variable (h2 σ) in
/-- **The execution `ω_*Γ`** of an object `(Γ, (x_v, ω_v)_v)` of `P_σ(X)`: the instances of `Γ`,
the objects `x_v`, and the pairs of `Γ` moved by `(v, r) ↦ (v, ω_v(r))`, with their marks. -/
noncomputable def polyExtToIntObj (e : (polyExt h2 σ X).Obj) : Execution σ X where
  toMarked := Marked.transport h2 e.shape.toMarked (polyFamily e) (frameHom e)
  connected := ⟨e.shape.connected.1, fun v v' => (e.shape.connected.2 v v').mono fun _ _ hab => by
    obtain ⟨t, ht, r, hr, r', hr', rfl, rfl⟩ := hab
    exact ⟨Sym2.map (framePos e) t, Finset.mem_map_of_mem _ ht, framePos e r,
      Sym2.mem_map.2 ⟨r, hr, rfl⟩, framePos e r', Sym2.mem_map.2 ⟨r', hr', rfl⟩, rfl, rfl⟩⟩

/-- The morphism `(φ, ξ)` of families of a morphism `((φ, g), ξ)` of `P_σ(X)`. -/
noncomputable def polyFamilyHom {e e' : (polyExt h2 σ X).Obj} (f : e ⟶ e') :
    polyFamily e ⟶ polyFamily e' :=
  ⟨(Marked.Hom.base f.shape).perm, fun v => f.obj v _ rfl⟩

/-- Condition (†) on positions: `(φ, ξ)` after the frames is the frames after `(φ, g)`. -/
theorem polyFamilyHom_square {e e' : (polyExt h2 σ X).Obj} (f : e ⟶ e')
    (r : Family.Pos e.shape.toMarked.y) :
    ((fam X).over.proj.map (polyFamilyHom f)).toEquiv ((frameHom e).toEquiv r) =
      (frameHom e').toEquiv
        (((fam (configurationsOver K)).over.proj.map (Marked.Hom.base f.shape)).toEquiv r) := by
  obtain ⟨v, r⟩ := r
  have h := congrArg (fun g => ConfigurationHom.toEquiv g r) (f.frame_comp v _ rfl)
  exact Sigma.ext rfl (heq_of_eq h)

variable (h2 σ) in
/-- The morphism `(φ, ξ)` of `Int_σ(X)`. -/
noncomputable def polyExtToIntHom {e e' : (polyExt h2 σ X).Obj} (f : e ⟶ e') :
    polyExtToIntObj h2 σ e ⟶ polyExtToIntObj h2 σ e' :=
  Marked.transportHom h2 (frameHom e) (frameHom e') f.shape (polyFamilyHom f)
    (polyFamilyHom_square f)

variable (h2 σ X) in
/-- The functor `Φ_X`. -/
noncomputable def polyExtToIntFunctor : (polyExt h2 σ X).Obj ⥤ Execution σ X where
  obj := polyExtToIntObj h2 σ
  map := polyExtToIntHom h2 σ
  map_id e := Marked.hom_ext (IndexedFamily.Hom.ext_heq rfl fun v =>
    (heq_of_eq (GroupoidPolynomial.Extension.id_obj e v _ rfl)).trans
      (eqToHom_heq_id_dom _ _ _))
  map_comp _ _ := Marked.hom_ext rfl

variable (h2 σ X) in
/-- **`Φ_X : P_σ(X) → Int_σ(X)`** (Paper I, Theorem 5.11), a map over `R_k` whose bijections on
residuals are the restrictions of `(v, r) ↦ (v, ω_v(r))`. -/
noncomputable def polyExtToInt : MapOver (polyExt h2 σ X) (int h2 σ X) where
  functor := polyExtToIntFunctor h2 σ X
  iso := NatIso.ofComponents
    (fun e => isoMk (X := (polyExt h2 σ X).over.proj.obj e)
      (Y := (int h2 σ X).over.proj.obj (polyExtToIntObj h2 σ e))
      (Unmatched.mapEquiv (framePos e) e.shape.toMarked.N) rfl)
    fun f => ContractionSystem.hom_ext <| Equiv.ext fun r => Subtype.ext <|
      (polyFamilyHom_square f r.1).symm

/-- `P_{(A, R)} := P_{(1_A, R)}` (Paper I, Definition 5.10(4)): the selection of the multiplicity
`1_A` relative to `R` is that of the set of symbols `A`. -/
theorem executionPolynomial_indicator (R : Set Ty) (A : Set Sym) :
    executionPolynomial h2 (K.multiplicitySelection R (A.indicator 1)) =
      executionPolynomial h2 (K.symbolSelection R A) :=
  congrArg (executionPolynomial h2) (K.multiplicitySelection_indicator R A)

/-- The bijections of `Φ_X` on residuals are the restrictions of `(v, r) ↦ (v, ω_v(r))`. -/
theorem polyExtToInt_pos (e : (polyExt h2 σ X).Obj) (r : Unmatched e.shape.toMarked.N) :
    ((polyExtToInt h2 σ X).pos e r).1 = framePos e r.1 :=
  rfl

/-- `ω_*Γ` gives each moved pair the mark of the pair it is moved from. -/
theorem polyExtToIntObj_c (e : (polyExt h2 σ X).Obj) (t : Sym2 (Family.Pos e.shape.toMarked.y)) :
    (polyExtToIntObj h2 σ e).toMarked.c (Sym2.map (framePos e) t) = e.shape.toMarked.c t :=
  congrArg e.shape.toMarked.c ((sym2Equiv _).left_inv t)

/-- **`Φ_X` keeps weights and degrees** (Paper I, Theorem 5.11). -/
theorem polyExtToInt_keeps : (polyExtToInt h2 σ X).Keeps :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The isomorphism `(φ, g)` of shapes, `g_v := ω'^{-1}_{φ v} p(h_v) ω_v`, of a morphism `(φ, h)`
of the families of two objects of `P_σ(X)`. -/
noncomputable def shapeHomBase {e e' : (polyExt h2 σ X).Obj} (k : polyFamily e ⟶ polyFamily e') :
    e.shape.toMarked.y ⟶ e'.shape.toMarked.y :=
  ⟨k.perm, fun v => e.frame v ≫ X.over.proj.map (k.map v) ≫ Groupoid.inv (e'.frame (k.perm v))⟩

/-- Condition (†) for `shapeHomBase`, on positions. -/
theorem shapeHomBase_square {e e' : (polyExt h2 σ X).Obj} (k : polyFamily e ⟶ polyFamily e')
    (r : Family.Pos e.shape.toMarked.y) :
    ((fam X).over.proj.map k).toEquiv ((frameHom e).toEquiv r) =
      (frameHom e').toEquiv
        (((fam (configurationsOver K)).over.proj.map (shapeHomBase k)).toEquiv r) := by
  obtain ⟨v, r⟩ := r
  exact Sigma.ext rfl (heq_of_eq (congrArg (fun g => ConfigurationHom.toEquiv g
    ((X.over.proj.map (k.map v)).toEquiv ((e.frame v).toEquiv r)))
    (Groupoid.inv_comp (e'.frame (k.perm v)))).symm)

/-- Condition (†) for `shapeHomBase`, at an instance: `ω_v ; p(h_v) = g_v ; ω'_{φ v}`. -/
theorem frame_shapeHomBase {e e' : (polyExt h2 σ X).Obj} (k : polyFamily e ⟶ polyFamily e')
    (v : e.shape.toMarked.y.Index) :
    e.frame v ≫ X.over.proj.map (k.map v) = (shapeHomBase k).map v ≫ e'.frame (k.perm v) := by
  change _ = (e.frame v ≫ X.over.proj.map (k.map v) ≫ Groupoid.inv (e'.frame (k.perm v))) ≫
    e'.frame (k.perm v)
  rw [Category.assoc, Category.assoc, Groupoid.inv_comp, Category.comp_id]

variable (h2 σ) in
/-- The preimage under `Φ_X` of a morphism `(φ, h)` between images: the isomorphism of shapes
`(φ, (ω'^{-1}_{φ v} p(h_v) ω_v)_v)`, with the morphisms `h_v`. -/
noncomputable def polyExtToIntPreimage {e e' : (polyExt h2 σ X).Obj}
    (k : polyExtToIntObj h2 σ e ⟶ polyExtToIntObj h2 σ e') :
    GroupoidPolynomial.Extension.Hom e e' where
  shape := Marked.homOfTransport h2 (frameHom e) (frameHom e')
    (shapeHomBase (Marked.Hom.base k)) k (shapeHomBase_square (Marked.Hom.base k))
  obj v t h := IndexedFamily.Hom.mapTo (Marked.Hom.base k) v t h
  frame_comp v t h := by
    obtain rfl : (Marked.Hom.base k).perm v = t := h
    exact (congrArg (fun g => e.frame v ≫ X.over.proj.map g)
      (IndexedFamily.Hom.mapTo_self (Marked.Hom.base k) v rfl)).trans
      ((frame_shapeHomBase (Marked.Hom.base k) v).trans
        (congrArg (· ≫ e'.frame ((Marked.Hom.base k).perm v))
          (IndexedFamily.Hom.mapTo_self (shapeHomBase (Marked.Hom.base k)) v rfl).symm))

variable (h2 σ X) in
/-- **`Φ_X` is fully faithful** (Paper I, Theorem 5.11): a morphism `(φ, h)` between images comes
from exactly one morphism, with the isomorphism of shapes `g_v := ω'^{-1}_{φ v} p(h_v) ω_v`. -/
noncomputable def polyExtToIntFullyFaithful : (polyExtToIntFunctor h2 σ X).FullyFaithful where
  preimage k := polyExtToIntPreimage h2 σ k
  map_preimage _ := Marked.hom_ext (IndexedFamily.Hom.ext' rfl fun _ => rfl)
  preimage_map {_ e'} f := GroupoidPolynomial.Extension.Hom.ext
    (Marked.hom_ext (IndexedFamily.Hom.ext' rfl fun v => ContractionSystem.hom_ext <|
      Equiv.ext fun r =>
        (congrArg (fun g => (Groupoid.inv
            (e'.frame ((Marked.Hom.base f.shape).perm v))).toEquiv
            (ConfigurationHom.toEquiv g r)) (f.frame_comp v _ rfl)).trans
          (congrArg (fun g => ConfigurationHom.toEquiv g
            (((Marked.Hom.base f.shape).map v).toEquiv r))
            (Groupoid.comp_inv (e'.frame ((Marked.Hom.base f.shape).perm v))))))
    fun _ => (GroupoidPolynomial.Extension.Hom.obj_eq_comp_eqToHom f rfl _).symm

/-- The family `(p(x_v))_v` of configurations of a family `(x_v)_v` of `X`. -/
abbrev configFamily (A : Family X) : Family (configurationsOver K) :=
  ⟨A.Index, fun v => X.over.proj.obj (A.member v)⟩

/-- The identity of positions, from the configuration of a family to that of its
configurations. -/
def toConfigFamily (A : Family X) :
    (fam X).over.proj.obj A ⟶ (fam (configurationsOver K)).over.proj.obj (configFamily A) :=
  ⟨Equiv.refl _, K.transport_refl _⟩

variable (h2 σ) in
/-- **The shape of an execution** `Γ` over `X`: the execution over the generic programme with the
configurations `p(x_v)` at its instances, and the pairs and marks of `Γ`. -/
noncomputable def shapeOf (Γ : Execution σ X) : Execution σ (configurationsOver K) where
  toMarked := Marked.transport h2 Γ.toMarked (configFamily Γ.toMarked.y) (toConfigFamily _)
  connected := ⟨Γ.connected.1, fun v v' => (Γ.connected.2 v v').mono fun _ _ hab => by
    obtain ⟨t, ht, r, hr, r', hr', rfl, rfl⟩ := hab
    exact ⟨Sym2.map (Equiv.refl _) t, Finset.mem_map_of_mem _ ht, r,
      Sym2.mem_map.2 ⟨r, hr, rfl⟩, r', Sym2.mem_map.2 ⟨r', hr', rfl⟩, rfl, rfl⟩⟩

variable (h2 σ) in
/-- The object `(Γ, (x_v, id)_v)` of `P_σ(X)` of an execution `Γ` over `X`: its shape, its
objects and identity frames. -/
noncomputable def polyExtOf (Γ : Execution σ X) : (polyExt h2 σ X).Obj :=
  ⟨shapeOf h2 σ Γ, Γ.toMarked.y.member, fun _ => 𝟙 _⟩

/-- Every execution is the image under `Φ_X` of its own shape, with the configurations `p(x_v)`
and identity frames. -/
theorem polyExtToIntObj_polyExtOf (Γ : Execution σ X) :
    polyExtToIntObj h2 σ (polyExtOf h2 σ Γ) = Γ :=
  Execution.ext <| (Marked.transport_transport (Y := fam X) (Y' := fam (configurationsOver K))
      (Y'' := fam X) h2 Γ.toMarked (configFamily Γ.toMarked.y)
      (polyFamily (polyExtOf h2 σ Γ)) (toConfigFamily _) (frameHom (polyExtOf h2 σ Γ))).trans
    (Marked.transport_id (Y := fam X) h2 Γ.toMarked _
      (ContractionSystem.hom_ext (Equiv.ext fun _ => rfl)))

/-- **`Φ_X` is surjective on objects** (Paper I, Theorem 5.11). -/
theorem polyExtToInt_surjective : Function.Surjective (polyExtToInt h2 σ X).functor.obj :=
  fun Γ => ⟨polyExtOf h2 σ Γ, polyExtToIntObj_polyExtOf Γ⟩

/-- **`Φ_X` is an equivalence** (Paper I, Theorem 5.11). -/
theorem polyExtToInt_isEquivalence : (polyExtToInt h2 σ X).functor.IsEquivalence where
  faithful := (polyExtToIntFullyFaithful h2 σ X).faithful
  full := (polyExtToIntFullyFaithful h2 σ X).full
  essSurj := ⟨fun Γ => ⟨polyExtOf h2 σ Γ, ⟨eqToIso (polyExtToIntObj_polyExtOf Γ)⟩⟩⟩

/-- **Executions as values** (Paper I, Corollary 5.12), in the contraction-system form: for every
requirement `R` and set of symbols `A`, `Φ_X : P_{(A, R)}(X) → Int_{(A, R)}(X)` is an equivalence
over `R_k` that keeps weights and degrees. -/
theorem polyExtToInt_symbolSelection (R : Set Ty) (A : Set Sym) :
    (polyExtToInt h2 (K.symbolSelection R A) X).functor.IsEquivalence ∧
      (polyExtToInt h2 (K.symbolSelection R A) X).Keeps :=
  ⟨polyExtToInt_isEquivalence, polyExtToInt_keeps⟩

section Naturality

variable {Y : GroupoidOver.{u, v, w, w', y, y'} K}

/-- `Φ` on objects is natural. -/
theorem polyExtToIntObj_map (F : MapOver X Y) (e : (polyExt h2 σ X).Obj) :
    polyExtToIntObj h2 σ
        ((GroupoidPolynomial.Extension.map (executionPolynomial h2 σ) F).functor.obj e) =
      intMapObj F h2 σ (polyExtToIntObj h2 σ e) :=
  Execution.ext <| (congrArg (Marked.transport (Y := fam (configurationsOver K)) (Y' := fam Y) h2
      e.shape.toMarked (famMapObj F (polyFamily e)))
      (ContractionSystem.hom_ext (Equiv.ext fun _ => rfl))).trans
    (Marked.transport_transport (Y := fam (configurationsOver K)) (Y' := fam X) (Y'' := fam Y) h2
      e.shape.toMarked (polyFamily e) (famMapObj F (polyFamily e)) (frameHom e)
      ((famMap F).iso.hom.app (polyFamily e))).symm

/-- **`Φ` is natural** (Paper I, Theorem 5.11): `Φ_Y ∘ P_σ(G, a) = G_* ∘ Φ_X` as maps over
`R_k`, for every map `(G, a) : X → Y` over `R_k`. -/
theorem polyExtToInt_naturality (F : MapOver X Y) :
    (GroupoidPolynomial.Extension.map (executionPolynomial h2 σ) F).comp (polyExtToInt h2 σ Y) =
      (polyExtToInt h2 σ X).comp (intMap F h2 σ) :=
  MapOver.ext_pos (CategoryTheory.Functor.hext (polyExtToIntObj_map F) fun e e' _ =>
      Marked.hom_hext (congrArg Execution.toMarked (polyExtToIntObj_map F e))
        (congrArg Execution.toMarked (polyExtToIntObj_map F e')) HEq.rfl)
    fun e _ => (Subtype.heq_iff_coe_eq fun s => Iff.of_eq (congrArg (fun N => ∀ t ∈ N, s ∉ t)
      ((congrArg (fun q => e.shape.toMarked.N.map (sym2Equiv q).toEmbedding)
        (Equiv.ext fun _ => rfl :
          framePos ((GroupoidPolynomial.Extension.map (executionPolynomial h2 σ) F).functor.obj e) =
            (framePos e).trans (famPosEquiv F (polyFamily e)))).trans
        (map_sym2Equiv_trans _ _ _)))).2 rfl

end Naturality

/-- `Φ` at the generic programme sends `η(Γ)` to `Γ`. -/
theorem polyExtToIntObj_eta (b : Execution σ (configurationsOver K)) :
    polyExtToIntObj h2 σ ((GroupoidPolynomial.Extension.eta (executionPolynomial h2 σ)).obj b) =
      b :=
  Execution.ext (Marked.transport_id h2 b.toMarked _
    (ContractionSystem.hom_ext (Equiv.ext fun _ => rfl)))

/-- **`Φ` at the generic programme inverts `η`** (Paper I, Theorem 5.11): `Φ_{R_k} ∘ η = Id`. -/
theorem eta_comp_polyExtToInt :
    GroupoidPolynomial.Extension.eta (executionPolynomial h2 σ) ⋙
      (polyExtToInt h2 σ (configurationsOver K)).functor = 𝟭 _ :=
  CategoryTheory.Functor.hext polyExtToIntObj_eta fun b b' _ =>
    Marked.hom_hext (congrArg Execution.toMarked (polyExtToIntObj_eta b))
      (congrArg Execution.toMarked (polyExtToIntObj_eta b'))
      (heq_of_eq (IndexedFamily.Hom.ext' rfl fun _ => rfl))

variable (h2 σ) in
/-- **`η : Sh_σ → P_σ(R_k)`** of Paper I, Lemma 5.5(2), as a map over `R_k`, with the identity
natural isomorphism. -/
noncomputable def etaOver :
    MapOver (int h2 σ (configurationsOver K)) (polyExt h2 σ (configurationsOver K)) where
  functor := GroupoidPolynomial.Extension.eta (executionPolynomial h2 σ)
  iso := Iso.refl _

/-- **`Φ_{R_k} ∘ η = Id` as maps over `R_k`** (Paper I, Theorem 5.11): the functors are equal,
and the bijections on residuals are identities. -/
theorem etaOver_comp_polyExtToInt :
    (etaOver h2 σ).comp (polyExtToInt h2 σ (configurationsOver K)) =
      MapOver.id (int h2 σ (configurationsOver K)).over :=
  MapOver.ext_pos eta_comp_polyExtToInt fun b _ =>
    (Subtype.heq_iff_coe_eq fun s => Iff.of_eq (congrArg (fun N => ∀ t ∈ N, s ∉ t)
      ((congrArg (fun q => b.toMarked.N.map (sym2Equiv q).toEmbedding)
        (Equiv.ext fun _ => rfl :
          (frameHom ((etaOver h2 σ).functor.obj b)).toEquiv = Equiv.refl _)).trans
        (map_sym2Equiv_refl _)))).2 rfl

end Polynomial

end ContractionSystem

end Contraction
