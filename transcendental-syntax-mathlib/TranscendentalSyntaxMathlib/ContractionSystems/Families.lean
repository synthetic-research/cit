import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import TranscendentalSyntaxMathlib.ContractionSystems.MarkedMatchings
import TranscendentalSyntaxMathlib.ContractionSystems.ProductsOfFamilies

/-!
# Families and executions in a contraction system

Paper I (Structure) at main 0e8f3800, Section 4.3: the groupoid `Fam(X)` of finite families of
objects of a groupoid `X` over `R_k` (Definition 4.10(2), `def:two-groupoids`, STR-053).

* `Family X`: a family `(x_v)_{v ∈ V}` of objects of `X` indexed by a finite type `V`;
  `FamilyHom`: a bijection `φ : V → V'` with morphisms `g_v : x_v → x'_{φ v}`, composed as in
  Definition 4.4.
* `fam X`: `Fam(X)` over `R_k` by the product: the family has the positions `(v, r)`,
  `r ∈ S_{x_v}`, and the configuration `∏_v C_{x_v}` (`prod`); `(φ, g)` has the bijection
  `(v, r) ↦ (φ v, p(g_v) r)`, a morphism of `R_k` because products are natural in bijections
  (`transport_prod`). Its weight is `∏_v w(x_v)` and its degree `∑_v n(x_v)`.

The index sets of families are types in the universe of positions, so the objects of `Fam(X)`
lie one universe up.
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

/-! ## Types and matchings of products -/

section Products

variable {V : Type u} {S : V → Type u}

theorem typ_listProd [∀ v, Finite (S v)] (C : ∀ v, Conf (S v)) :
    ∀ (l : List V) (p : ListPos S l),
      K.typ (K.listProd S C l) p = K.typ (C (ListPos.tag S l p).1) (ListPos.tag S l p).2
  | [], p => PEmpty.elim p
  | v :: l, .inl r => congrFun (K.typ_mul (C v) (K.listProd S C l)) (.inl r)
  | v :: l, .inr p =>
    (congrFun (K.typ_mul (C v) (K.listProd S C l)) (.inr p)).trans (typ_listProd C l p)

/-- The types of a product are those of its factors. -/
theorem typ_prod [Finite V] [∀ v, Finite (S v)] (C : ∀ v, Conf (S v)) (r : Σ v, S v) :
    K.typ (K.prod S C) r = K.typ (C r.1) r.2 := by
  have e := (ListPos.tagEquiv S (enum V) (enum_nodup V) mem_enum).apply_symm_apply r
  rw [prod, K.typ_transport, Function.comp_apply, typ_listProd]
  rw [show ListPos.tag S (enum V)
    ((ListPos.tagEquiv S (enum V) (enum_nodup V) mem_enum).symm r) = r from e]

theorem map_listPairs_enum [Fintype V] (N : ∀ v, Finset (Sym2 (S v))) :
    (listPairs N (enum V)).map
      (sym2Equiv (ListPos.tagEquiv S (enum V) (enum_nodup V) mem_enum)).toEmbedding =
        sigmaPairs N := by
  ext t
  rw [Finset.mem_map]
  constructor
  · rintro ⟨t₀, ht₀, rfl⟩
    exact map_tag_mem_sigmaPairs ht₀
  · intro ht
    obtain ⟨w, t₀, ht₀, rfl⟩ := mem_sigmaPairs.1 ht
    exact exists_listPairs_tag ht₀ (mem_enum w)

/-- The pairs of matchings of the factors form a matching of the product. -/
theorem isMatching_prod [Fintype V] [∀ v, Finite (S v)] {C : ∀ v, Conf (S v)}
    {N : ∀ v, Finset (Sym2 (S v))} (hN : ∀ v, K.IsMatching (C v) (N v)) :
    K.IsMatching (K.prod S C) (sigmaPairs N) := by
  have h := isMatching_map (X := ⟨ListPos S (enum V), K.listProd S C (enum V)⟩)
    (Y := ⟨Σ v, S v, K.prod S C⟩)
    ⟨ListPos.tagEquiv S (enum V) (enum_nodup V) mem_enum, rfl⟩ (isMatching_listPairs hN (enum V))
  rwa [map_listPairs_enum] at h

end Products

/-! ## Families -/

variable (X : GroupoidOver.{u, v, w, w', x, x'} K)

/-- **A family `(x_v)_{v ∈ V}` of objects of `X`**, indexed by a finite type. -/
structure Family where
  /-- The index set. -/
  V : Type u
  [fintype : Fintype V]
  /-- The objects. -/
  x : V → X.Obj

attribute [instance] Family.fintype

variable {X}

namespace Family

/-- The positions of a family, `(v, r)` with `r ∈ S_{x_v}`. -/
abbrev Pos (F : Family X) : Type u := Σ v, (X.p.obj (F.x v)).S

/-- The configuration of a family, `∏_v C_{x_v}`. -/
noncomputable abbrev conf (F : Family X) : Conf F.Pos :=
  K.prod (fun v => (X.p.obj (F.x v)).S) fun v => (X.p.obj (F.x v)).C

/-- A morphism of families `(φ, g)`: a bijection of the indices with morphisms
`g_v : x_v → x'_{φ v}`. -/
structure Hom (F F' : Family X) where
  /-- The bijection of the indices. -/
  φ : F.V ≃ F'.V
  /-- The morphisms. -/
  g : ∀ v, F.x v ⟶ F'.x (φ v)

theorem Hom.ext' {F F' : Family X} {f f' : Hom F F'} (hφ : f.φ = f'.φ)
    (hg : ∀ v, f.g v ≫ eqToHom (by rw [hφ]) = f'.g v) : f = f' := by
  obtain ⟨φ, g⟩ := f
  obtain ⟨φ', g'⟩ := f'
  cases hφ
  have : g = g' := funext fun v => by simpa using hg v
  cases this
  rfl

theorem Hom.hext {F F' : Family X} {f f' : Hom F F'} (hφ : f.φ = f'.φ)
    (hg : ∀ v, HEq (f.g v) (f'.g v)) : f = f' := by
  obtain ⟨φ, g⟩ := f
  obtain ⟨φ', g'⟩ := f'
  cases hφ
  have : g = g' := funext fun v => eq_of_heq (hg v)
  cases this
  rfl

/-- The inverse of `g_{φ⁻¹ v'}`, from `x'_{v'}` to `x_{φ⁻¹ v'}`. -/
def Hom.invG {F F' : Family X} (f : Hom F F') (v' : F'.V) : F'.x v' ⟶ F.x (f.φ.symm v') :=
  eqToHom (by rw [f.φ.apply_symm_apply]) ≫ Groupoid.inv (f.g (f.φ.symm v'))

private theorem inv_comp_aux {Y : Type*} [Groupoid Y] {a b c : Y} (h₁ : a = b) (g : c ⟶ b)
    (h₂ : b = a) : ((eqToHom h₁ ≫ Groupoid.inv g) ≫ g) ≫ eqToHom h₂ = 𝟙 a := by
  subst h₁
  simp

private theorem comp_inv_aux {ι κ Y : Type*} [Groupoid Y] (x : ι → Y) (y : κ → Y) (φ : ι → κ)
    (g : ∀ v, x v ⟶ y (φ v)) (v w : ι) (hw : w = v) (h₁ : y (φ v) = y (φ w)) (h₂ : x w = x v) :
    (g v ≫ eqToHom h₁ ≫ Groupoid.inv (g w)) ≫ eqToHom h₂ = 𝟙 (x v) := by
  subst hw
  simp

/-- **The groupoid of families** `Fam(X)` (Paper I, Definition 4.10(2)). -/
instance instGroupoid : Groupoid (Family X) where
  Hom := Hom
  id F := ⟨Equiv.refl _, fun v => 𝟙 _⟩
  comp f g := ⟨f.φ.trans g.φ, fun v => f.g v ≫ g.g (f.φ v)⟩
  id_comp f := Hom.ext' rfl fun v => by simp
  comp_id f := Hom.ext' rfl fun v => by simp
  assoc f g h := Hom.ext' rfl fun v => by simp
  inv f := ⟨f.φ.symm, f.invG⟩
  inv_comp f := Hom.ext' (Equiv.symm_trans_self f.φ) fun _ => inv_comp_aux _ _ _
  comp_inv {F _} f := Hom.ext' (Equiv.self_trans_symm f.φ) fun v =>
    comp_inv_aux F.x _ f.φ f.g v _ (f.φ.symm_apply_apply v) _ _

@[simp]
theorem id_φ (F : Family X) : (𝟙 F : F ⟶ F).φ = Equiv.refl _ := rfl

@[simp]
theorem id_g (F : Family X) (v : F.V) : (𝟙 F : F ⟶ F).g v = 𝟙 _ := rfl

@[simp]
theorem comp_φ {F F' F'' : Family X} (f : F ⟶ F') (g : F' ⟶ F'') :
    (f ≫ g).φ = f.φ.trans g.φ := rfl

@[simp]
theorem comp_g {F F' F'' : Family X} (f : F ⟶ F') (g : F' ⟶ F'') (v : F.V) :
    (f ≫ g).g v = f.g v ≫ g.g (f.φ v) := rfl

/-- The bijection of positions of a morphism of families, `(v, r) ↦ (φ v, p(g_v) r)`. -/
def posEquiv {F F' : Family X} (f : F ⟶ F') : F.Pos ≃ F'.Pos :=
  Equiv.sigmaCongr f.φ fun v => (X.p.map (f.g v)).toEquiv

@[simp]
theorem posEquiv_apply {F F' : Family X} (f : F ⟶ F') (r : F.Pos) :
    posEquiv f r = ⟨f.φ r.1, (X.p.map (f.g r.1)).toEquiv r.2⟩ := rfl

/-- The configuration of a family over `R_k`. -/
noncomputable def toConfigurations (F : Family X) : K.Configurations := ⟨F.Pos, F.conf⟩

theorem transport_posEquiv {F F' : Family X} (f : F ⟶ F') :
    K.transport (posEquiv f) F.conf = F'.conf :=
  K.transport_prod (S := fun v => (X.p.obj (F.x v)).S) (S' := fun v' => (X.p.obj (F'.x v')).S)
    f.φ (fun v => (X.p.map (f.g v)).toEquiv) (fun v => (X.p.obj (F.x v)).C)
    (fun v' => (X.p.obj (F'.x v')).C) fun v => (X.p.map (f.g v)).transport_eq

/-- **`Fam(X)` lies over `R_k` by the product.** -/
noncomputable def functor : Family X ⥤ K.Configurations where
  obj F := F.toConfigurations
  map f := ⟨posEquiv f, transport_posEquiv f⟩
  map_id F := ContractionSystem.hom_ext <| Equiv.ext fun r => by
    obtain ⟨v, r⟩ := r
    show (⟨v, (X.p.map (𝟙 (F.x v))).toEquiv r⟩ : F.Pos) = ⟨v, r⟩
    rw [X.p.map_id]
    rfl
  map_comp {_ _ F''} f g := ContractionSystem.hom_ext <| Equiv.ext fun r => by
    obtain ⟨v, r⟩ := r
    show (⟨g.φ (f.φ v), (X.p.map (f.g v ≫ g.g (f.φ v))).toEquiv r⟩ : F''.Pos) = _
    rw [X.p.map_comp]
    rfl

@[simp]
theorem functor_map_toEquiv {F F' : Family X} (f : F ⟶ F') :
    (functor.map f).toEquiv = posEquiv f := rfl

instance (F F' : Family X) : Finite (F ⟶ F') :=
  Finite.of_injective
    (fun f : Hom F F' => (⟨f.φ, f.g⟩ : Σ φ : F.V ≃ F'.V, ∀ v, F.x v ⟶ F'.x (φ v)))
    fun f f' h => by
      obtain ⟨φ, g⟩ := f
      obtain ⟨φ', g'⟩ := f'
      cases h
      rfl

end Family

variable (X) in
/-- **`Fam(X)` as a groupoid over `R_k`** (Paper I, Definition 4.10(2)): over `R_k` by the product,
with the weight `∏_v w(x_v)` and the degree `∑_v n(x_v)`. -/
noncomputable def fam : GroupoidOver.{u, v, w, w', max (u + 1) x, max u x'} K where
  Obj := Family X
  p := Family.functor
  weight F := ∏ v, X.weight (F.x v)
  degree F := ∑ v, X.degree (F.x v)
  weight_eq _ _ f := Fintype.prod_equiv f.φ _ _ fun v => X.weight_eq (f.g v)
  degree_eq _ _ f := Fintype.sum_equiv f.φ _ _ fun v => X.degree_eq (f.g v)

/-! ## Executions -/

namespace Family

/-- **The graph of the links** of a set `N` of pairs of positions of a family: two distinct
instances are adjacent when a pair of `N` joins an occurrence of one to an occurrence of the
other. -/
def linkGraph (F : Family X) (N : Finset (Sym2 F.Pos)) : SimpleGraph F.V where
  Adj v v' := v ≠ v' ∧ ∃ t ∈ N, ∃ r r', (⟨v, r⟩ : F.Pos) ∈ t ∧ (⟨v', r'⟩ : F.Pos) ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, r, r', hr, hr'⟩ => ⟨hne.symm, t, ht, r', r, hr', hr⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Family

/-- **An execution** (Paper I, Definition 4.10(3)): an object `((x_v)_{v ∈ V}, N, c)` of
`E_σ(Fam(X))` with `V` nonempty and connected by `N`: every two instances are joined by a path of
pairs of `N`. -/
structure Execution (σ : Selection Ty) (X : GroupoidOver.{u, v, w, w', x, x'} K) where
  /-- The object of `E_σ(Fam(X))`. -/
  toMarked : K.Marked σ (fam X)
  connected : (toMarked.y.linkGraph toMarked.N).Connected

namespace Execution

variable {σ : Selection Ty}

/-- **The groupoid of executions**, the full subgroupoid of `E_σ(Fam(X))` on the executions. -/
noncomputable instance instGroupoid : Groupoid (Execution σ X) where
  Hom e e' := e.toMarked ⟶ e'.toMarked
  id e := 𝟙 e.toMarked
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  inv f := Groupoid.inv f
  inv_comp f := Groupoid.inv_comp f
  comp_inv f := Groupoid.comp_inv f

/-- The inclusion of the executions into `E_σ(Fam(X))`. -/
noncomputable def toMarkedFunctor : Execution σ X ⥤ K.Marked σ (fam X) where
  obj e := e.toMarked
  map f := f

instance : (toMarkedFunctor (X := X) (σ := σ)).Full where
  map_surjective f := ⟨f, rfl⟩

instance : (toMarkedFunctor (X := X) (σ := σ)).Faithful where
  map_injective h := h

end Execution

variable (h2 : K.Natural) (σ : Selection Ty) in
/-- **`Int_σ(X)` as a groupoid over `R_k`** (Paper I, Definition 4.10(3) and Lemma 4.11(1)):
the executions, over `R_k` by their residuals, with the weights and degrees of their families. -/
noncomputable def int (X : GroupoidOver.{u, v, w, w', x, x'} K) :
    GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K where
  Obj := Execution σ X
  finiteHom e e' := inferInstanceAs (Finite (e.toMarked ⟶ e'.toMarked))
  p := Execution.toMarkedFunctor ⋙ (marked h2 σ (fam X)).p
  weight e := (fam X).weight e.toMarked.y
  degree e := (fam X).degree e.toMarked.y
  weight_eq _ _ f := (fam X).weight_eq (Marked.Hom.base f)
  degree_eq _ _ f := (fam X).degree_eq (Marked.Hom.base f)

end ContractionSystem

end Contraction
