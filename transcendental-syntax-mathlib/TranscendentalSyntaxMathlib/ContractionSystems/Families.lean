import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import TranscendentalSyntaxMathlib.Algebra.IndexedFamilies
import TranscendentalSyntaxMathlib.ContractionSystems.MarkedMatchings
import TranscendentalSyntaxMathlib.ContractionSystems.ProductsOfFamilies

/-!
# Families and executions in a contraction system

Paper I (Structure) at main 0e8f3800, Section 4.3: the groupoid `Fam(X)` of finite families of
objects of a groupoid `X` over `R_k`, and the groupoid `Int_σ(X)` of executions
(Definition 4.10(2) and (3), `def:two-groupoids`, STR-053), which are groupoids over `R_k` with
finite hom-sets, and the maps that a map over `R_k` induces on them (Lemma 4.11(1) and (2),
`staging:lem:maps`, STR-054).

* `typ_prod`: the types of a product are those of its factors.
* `Family X`: the shared core's `IndexedFamily` on the objects of `X`, with its groupoid: a family
  `(x_v)_{v ∈ V}` indexed by a finite type `V` (`Index`, `member`); a morphism is a bijection
  `φ : V → V'` with morphisms `g_v : x_v → x'_{φ v}` (`perm`, `map`), composed as in
  Definition 3.11.
* `fam X`: `Fam(X)` over `R_k` by the product: the family has the positions `(v, r)`,
  `r ∈ S_{x_v}`, and the configuration `∏_v C_{x_v}` (`prod`); `(φ, g)` has the bijection
  `(v, r) ↦ (φ v, p(g_v) r)`, a morphism of `R_k` because products are natural in bijections
  (`transport_prod`). Its weight is `∏_v w(x_v)` and its degree `∑_v n(x_v)`.
* `Family.linkGraph`: the graph on the instances of a family whose edges join two distinct
  instances that a pair joins.
* `Execution σ X`: an object of `E_σ(Fam(X))` whose instances are nonempty and connected by its
  pairs; `int h2 σ X`: `Int_σ(X)`, the full subgroupoid of `E_σ(Fam(X))` on the executions, over
  `R_k` by the residual, with the weight and the degree of the family.
* `famMap`: the map `Fam(G, a)` that a map `(G, a)` over `R_k` induces, `(x_v)_v ↦ (G x_v)_v` and
  `(φ, g) ↦ (φ, (G g_v)_v)`, with the bijections `(v, r) ↦ (v, a_{x_v}(r))`; `intMap`: the map
  `Int_σ(G, a)`, the restriction of `E_σ(Fam(G, a))` to the executions, which keeps the links
  (`adj_markedMapObj_famMap`, `intMap_toMarked`, `intMap_pos`). Both keep weights and degrees when
  `(G, a)` does (`famMap_keeps`, `intMap_keeps`).

The index sets of families are types in the universe of positions, so the objects of `Fam(X)`
lie one universe up. The families and their groupoid are those of
`TranscendentalSyntaxMathlib/Algebra/IndexedFamilies.lean`, with the index universe that of the
positions.
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

/-! ## Types of products -/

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
  have e := (ListPos.tagEquiv S (productOrder V) (productOrder_nodup V)
    mem_productOrder).apply_symm_apply r
  rw [prod, K.typ_transport, Function.comp_apply, typ_listProd]
  rw [show ListPos.tag S (productOrder V) ((ListPos.tagEquiv S (productOrder V)
    (productOrder_nodup V) mem_productOrder).symm r) = r from e]

end Products

/-! ## Families -/

variable (X : GroupoidOver.{u, v, w, w', x, x'} K)

/-- **A family `(x_v)_{v ∈ V}` of objects of `X`**, indexed by a finite type in the universe of
positions: the shared core's `IndexedFamily` on the objects of `X`, with its groupoid `Fam(X)`
(Paper I, Definition 4.10(2)), whose morphisms `(φ, g)` are a bijection `φ` of the indices
(`perm`) with morphisms `g_v : x_v → x'_{φ v}` (`map`). -/
abbrev Family := IndexedFamily.{x, u} X.Obj

variable {X}

attribute [local simp] IndexedFamily.id_perm IndexedFamily.id_map IndexedFamily.comp_perm
  IndexedFamily.comp_map

namespace Family

/-- The positions of a family, `(v, r)` with `r ∈ S_{x_v}`. -/
abbrev Pos (F : Family X) : Type u := Σ v, (X.over.proj.obj (F.member v)).S

/-- The configuration of a family, `∏_v C_{x_v}`. -/
noncomputable abbrev conf (F : Family X) : Conf F.Pos :=
  K.prod (fun v => (X.over.proj.obj (F.member v)).S) fun v => (X.over.proj.obj (F.member v)).C

/-- Morphisms of families are equal when their bijections are and their morphisms are
heterogeneously equal. -/
theorem Hom.hext {F F' : Family X} {f f' : F ⟶ F'} (hφ : f.perm = f'.perm)
    (hg : ∀ v, HEq (f.map v) (f'.map v)) : f = f' := by
  obtain ⟨φ, g⟩ := f
  obtain ⟨φ', g'⟩ := f'
  cases hφ
  have : g = g' := funext fun v => eq_of_heq (hg v)
  cases this
  rfl

/-- The bijection of positions of a morphism of families, `(v, r) ↦ (φ v, p(g_v) r)`. -/
def posEquiv {F F' : Family X} (f : F ⟶ F') : F.Pos ≃ F'.Pos :=
  Equiv.sigmaCongr f.perm fun v => (X.over.proj.map (f.map v)).toEquiv

@[simp]
theorem posEquiv_apply {F F' : Family X} (f : F ⟶ F') (r : F.Pos) :
    posEquiv f r = ⟨f.perm r.1, (X.over.proj.map (f.map r.1)).toEquiv r.2⟩ := rfl

/-- The configuration of a family over `R_k`. -/
noncomputable abbrev toConfigurations (F : Family X) : K.Configurations := ⟨F.Pos, F.conf⟩

theorem transport_posEquiv {F F' : Family X} (f : F ⟶ F') :
    K.transport (posEquiv f) F.conf = F'.conf :=
  K.transport_prod (S := fun v => (X.over.proj.obj (F.member v)).S)
    (S' := fun v' => (X.over.proj.obj (F'.member v')).S) f.perm
    (fun v => (X.over.proj.map (f.map v)).toEquiv)
    (fun v => (X.over.proj.obj (F.member v)).C)
    (fun v' => (X.over.proj.obj (F'.member v')).C) fun v => (X.over.proj.map (f.map v)).transport_eq

/-- **`Fam(X)` lies over `R_k` by the product.** -/
noncomputable abbrev functor : Family X ⥤ K.Configurations where
  obj F := F.toConfigurations
  map f := ⟨posEquiv f, transport_posEquiv f⟩
  map_id F := ContractionSystem.hom_ext <| Equiv.ext fun r => by
    obtain ⟨v, r⟩ := r
    show (⟨v, (X.over.proj.map (𝟙 (F.member v))).toEquiv r⟩ : F.Pos) = ⟨v, r⟩
    rw [X.over.proj.map_id]
    rfl
  map_comp {_ _ F''} f g := ContractionSystem.hom_ext <| Equiv.ext fun r => by
    obtain ⟨v, r⟩ := r
    show (⟨g.perm (f.perm v), (X.over.proj.map (f.map v ≫ g.map (f.perm v))).toEquiv r⟩ :
      F''.Pos) = _
    rw [X.over.proj.map_comp]
    rfl

@[simp]
theorem functor_map_toEquiv {F F' : Family X} (f : F ⟶ F') :
    (functor.map f).toEquiv = posEquiv f := rfl

end Family

variable (X) in
/-- **`Fam(X)` as a groupoid over `R_k`** (Paper I, Definition 4.10(2)): over `R_k` by the product,
with the weight `∏_v w(x_v)` and the degree `∑_v n(x_v)`. It is reducible, as are
`Family.functor` and `Family.toConfigurations`, so that an object of `Fam(X)` is a family, and
its positions are those of the family, up to reducible unfolding, which `rw` needs. -/
noncomputable abbrev fam : GroupoidOver.{u, v, w, w', max (u + 1) x, max u x'} K where
  Obj := Family X
  -- `over` is a keyword where Mathlib's command `name_poly_vars _ over _` is imported.
  «over» :=
    { proj := Family.functor
      weight := fun F => ∏ v, X.over.weight (F.member v)
      degree := fun F => ∑ v, X.over.degree (F.member v)
      weight_eq_of_hom := fun f =>
        (Fintype.prod_equiv f.perm _ _ fun v => (X.over.weight_eq_of_hom (f.map v)).symm).symm
      degree_eq_of_hom := fun f =>
        (Fintype.sum_equiv f.perm _ _ fun v => (X.over.degree_eq_of_hom (f.map v)).symm).symm }

/-! ## Executions -/

namespace Family

/-- **The graph of the links** of a set `N` of pairs of positions of a family: two distinct
instances are adjacent when a pair of `N` joins an occurrence of one to an occurrence of the
other. -/
def linkGraph (F : Family X) (N : Finset (Sym2 F.Pos)) : SimpleGraph F.Index where
  Adj v v' := v ≠ v' ∧ ∃ t ∈ N, ∃ r r', (⟨v, r⟩ : F.Pos) ∈ t ∧ (⟨v', r'⟩ : F.Pos) ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, r, r', hr, hr'⟩ => ⟨hne.symm, t, ht, r', r, hr', hr⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Family

/-- **An execution** (Paper I, Definition 4.10(3)): an object `((x_v)_{v ∈ V}, N, c)` of
`E_σ(Fam(X))` with `V` nonempty and connected by `N`: every two instances are joined by a path of
pairs of `N`. -/
structure Execution (σ : Selection ℕ Ty) (X : GroupoidOver.{u, v, w, w', x, x'} K) where
  /-- The object of `E_σ(Fam(X))`. -/
  toMarked : K.Marked σ (fam X)
  connected : (toMarked.y.linkGraph toMarked.N).Connected

namespace Execution

variable {σ : Selection ℕ Ty}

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

variable (h2 : K.Natural) (σ : Selection ℕ Ty) in
/-- **`Int_σ(X)` as a groupoid over `R_k`** (Paper I, Definition 4.10(3) and Lemma 4.11(1)):
the executions, over `R_k` by their residuals, with the weights and degrees of their families. -/
noncomputable def int (X : GroupoidOver.{u, v, w, w', x, x'} K) :
    GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K where
  Obj := Execution σ X
  finiteHom e e' := inferInstanceAs (Finite (e.toMarked ⟶ e'.toMarked))
  «over» :=
    { proj := Execution.toMarkedFunctor ⋙ (marked h2 σ (fam X)).over.proj
      weight := fun e => (fam X).over.weight e.toMarked.y
      degree := fun e => (fam X).over.degree e.toMarked.y
      weight_eq_of_hom := fun f => (fam X).over.weight_eq_of_hom (Marked.Hom.base f)
      degree_eq_of_hom := fun f => (fam X).over.degree_eq_of_hom (Marked.Hom.base f) }

/-! ## Maps of families and executions -/

section Maps

universe y y'

variable {Y : GroupoidOver.{u, v, w, w', y, y'} K} (F : MapOver X Y)

/-- The family `(G x_v)_v`. -/
abbrev famMapObj (A : Family X) : Family Y where
  Index := A.Index
  member v := F.functor.obj (A.member v)

/-- The morphism `(φ, (G g_v)_v)` of families. -/
def famMapHom {A A' : Family X} (f : A ⟶ A') : famMapObj F A ⟶ famMapObj F A' :=
  (⟨f.perm, fun v => F.functor.map (f.map v)⟩ : IndexedFamily.Hom (famMapObj F A) (famMapObj F A'))

/-- The functor of `Fam(G, a)`. -/
def famMapFunctor : Family X ⥤ Family Y where
  obj := famMapObj F
  map := famMapHom F
  map_id A := IndexedFamily.Hom.ext' rfl fun v => by simp [famMapHom]
  map_comp f g := IndexedFamily.Hom.ext' rfl fun v => by simp [famMapHom]

/-- The bijection `(v, r) ↦ (v, a_{x_v}(r))` of positions. -/
def famPosEquiv (A : Family X) : A.Pos ≃ (famMapObj F A).Pos :=
  Equiv.sigmaCongrRight fun v => F.pos (A.member v)

theorem transport_famPosEquiv (A : Family X) :
    K.transport (famPosEquiv F A) A.conf = (famMapObj F A).conf := by
  have h := K.transport_prod (S := fun v => (X.over.proj.obj (A.member v)).S)
    (S' := fun v => (Y.over.proj.obj (F.functor.obj (A.member v))).S) (Equiv.refl A.Index)
    (fun v => F.pos (A.member v)) (fun v => (X.over.proj.obj (A.member v)).C)
    (fun v => (Y.over.proj.obj (F.functor.obj (A.member v))).C)
    fun v => (F.iso.hom.app (A.member v)).transport_eq
  refine Eq.trans ?_ h
  refine K.transport_congr (Equiv.ext fun _ => ?_) _
  rfl

/-- **The map `Fam(G, a)`** (Paper I, Lemma 4.11(2), `staging:lem:maps`, STR-054): it sends
`(x_v)_v` to `(G x_v)_v` and `(φ, g)` to `(φ, (G g_v)_v)`, with the bijections
`(v, r) ↦ (v, a_{x_v}(r))`. -/
noncomputable def famMap : MapOver (fam X) (fam Y) where
  functor := famMapFunctor F
  iso := NatIso.ofComponents
    (fun A => isoMk (X := (fam X).over.proj.obj A)
      (Y := (fam Y).over.proj.obj (famMapObj F A))
      (famPosEquiv F A) (transport_famPosEquiv F A))
    fun {A A'} f => ContractionSystem.hom_ext <| Equiv.ext fun r => by
      obtain ⟨v, r⟩ := r
      show (⟨f.perm v, F.pos (A'.member (f.perm v)) ((X.over.proj.map (f.map v)).toEquiv r)⟩ :
          (famMapObj F A').Pos) =
        ⟨f.perm v, (Y.over.proj.map (F.functor.map (f.map v))).toEquiv (F.pos (A.member v) r)⟩
      rw [F.pos_naturality]

/-- The bijections of `Fam(G, a)` send `(v, r)` to `(v, a_{x_v}(r))`. -/
theorem famMap_pos (A : Family X) (r : A.Pos) :
    (famMap F).pos A r = ⟨r.1, F.pos (A.member r.1) r.2⟩ :=
  rfl

/-- `Fam(G, a)` keeps weights and degrees when `(G, a)` does (Paper I, Lemma 4.11(2)). -/
theorem famMap_keeps (hF : F.Keeps) : (famMap F).Keeps :=
  ⟨fun A => Fintype.prod_congr _ _ fun v => hF.weight (A.member v),
    fun A => Fintype.sum_congr _ _ fun v => hF.degree (A.member v)⟩

variable (h2 : K.Natural) (σ : Selection ℕ Ty)

/-- `E_σ(Fam(G, a))` keeps the links: the bijections `(v, r) ↦ (v, a_{x_v}(r))` keep instances. -/
theorem adj_markedMapObj_famMap {z : K.Marked σ (fam X)} {v v' : z.y.Index}
    (h : (z.y.linkGraph z.N).Adj v v') :
    ((markedMapObj h2 σ (famMap F) z).y.linkGraph (markedMapObj h2 σ (famMap F) z).N).Adj v v' := by
  obtain ⟨hne, t, ht, r, r', hr, hr'⟩ := h
  exact ⟨hne, Sym2.map (famPosEquiv F z.y) t, Finset.mem_map_of_mem _ ht, F.pos (z.y.member v) r,
    F.pos (z.y.member v') r', Sym2.mem_map.2 ⟨⟨v, r⟩, hr, rfl⟩, Sym2.mem_map.2 ⟨⟨v', r'⟩, hr', rfl⟩⟩

/-- The execution `Int_σ(G, a)(e)`: the image of `e` in `E_σ(Fam(Y))`, connected as `e` is. -/
noncomputable def intMapObj (e : Execution σ X) : Execution σ Y where
  toMarked := markedMapObj h2 σ (famMap F) e.toMarked
  connected :=
    e.connected.map ⟨fun v => v, fun h => adj_markedMapObj_famMap F h2 σ h⟩ fun v => ⟨v, rfl⟩

/-- The functor of `Int_σ(G, a)`, the restriction of that of `E_σ(Fam(G, a))`. -/
noncomputable def intMapFunctor : Execution σ X ⥤ Execution σ Y where
  obj := intMapObj F h2 σ
  map g := markedMapHom h2 σ (famMap F) g
  map_id e := (markedMapFunctor h2 σ (famMap F)).map_id e.toMarked
  map_comp f g := (markedMapFunctor h2 σ (famMap F)).map_comp f g

/-- **The map `Int_σ(G, a)`** (Paper I, Lemma 4.11(2)): the restriction of `E_σ(Fam(G, a))` to
the executions. -/
noncomputable def intMap : MapOver (int h2 σ X) (int h2 σ Y) where
  functor := intMapFunctor F h2 σ
  iso := NatIso.ofComponents (fun e => (markedMap h2 σ (famMap F)).iso.app e.toMarked)
    fun g => (markedMap h2 σ (famMap F)).iso.hom.naturality g

/-- `Int_σ(G, a)` is the restriction of `E_σ(Fam(G, a))` to the executions: the two functors agree
on executions read as objects of `E_σ(Fam(X))`. -/
theorem intMap_toMarked :
    (intMap F h2 σ).functor ⋙ Execution.toMarkedFunctor =
      Execution.toMarkedFunctor ⋙ (markedMap h2 σ (famMap F)).functor :=
  rfl

/-- The bijections of `Int_σ(G, a)` on residuals are those of `E_σ(Fam(G, a))`. -/
theorem intMap_pos (e : Execution σ X) :
    (intMap F h2 σ).pos e = (markedMap h2 σ (famMap F)).pos e.toMarked :=
  rfl

/-- `Int_σ(G, a)` keeps weights and degrees when `(G, a)` does (Paper I, Lemma 4.11(2)). -/
theorem intMap_keeps (hF : F.Keeps) : (intMap F h2 σ).Keeps :=
  ⟨fun e => (famMap_keeps F hF).weight e.toMarked.y,
    fun e => (famMap_keeps F hF).degree e.toMarked.y⟩

end Maps

end ContractionSystem

end Contraction
