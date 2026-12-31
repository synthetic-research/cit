import TranscendentalSyntaxMathlib.ContractionSystems.Families

/-!
# Maps and equivalences

Paper I (Structure) at main 0e8f3800, Section 4.3, Lemma 4.11(2) and (3) (Maps and equivalences,
`staging:lem:maps`, STR-054), for a contraction system with (C2): the maps that a map `(G, a)`
over `R_k` induces on marked matchings, families and executions, `E_σ(G, a)`, `Fam(G, a)` and
`Int_σ(G, a)` (`markedMap`, `famMap`, `intMap`), keep identities and composites, an isomorphism
over `R_k` between two maps induces one between the induced maps, and they carry equivalences over
`R_k` to equivalences over `R_k`. Part (1), the maps themselves and the weights and degrees of
part (2) are in `MarkedMatchings.lean` and `Families.lean`.

* `MapOver.ext_pos`: two maps over `R_k` are equal when their functors are equal and their
  bijections agree at every object, the shared core's `Contraction.MapOver.ext` read on positions.
* The map back of an equivalence over `R_k` is the shared core's
  (`Contraction.MapOver.exists_quasiInverse`, `Contraction.MapOver.isEquivalence_of_comp`, in
  `TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`): an equivalence over `R_k` has a map
  over `R_k` back whose composites with it are isomorphic over `R_k` to the identities, and such a
  map back makes a map over `R_k` an equivalence. With a given functor back, the map back is
  `Contraction.MapOver.quasiInverse`, whose composites with the map are isomorphic over `R_k` to
  the identities (`Contraction.MapOver.quasiInverse_comp_isoOverBy` and
  `Contraction.MapOver.comp_quasiInverse_isoOverBy`).
* Identities and composites: `markedMap_id`, `markedMap_comp`, `famMap_id`, `famMap_comp`,
  `intMap_id`, `intMap_comp`, equalities of maps over `R_k`.
* Isomorphisms: an isomorphism `β` over `R_k` between `(G, a)` and `(G', a')` induces the
  isomorphisms over `R_k` with the components `β_y` on marked matchings (`markedMapIso`,
  `markedMapIso_hom_app_base`, `markedMap_isoOverBy`) and `(id, (β_{x_v})_v)` on families and
  executions (`famMapIso`, `famMapIso_hom_app`, `famMap_isoOverBy`, `intMapIso`,
  `intMapIso_hom_app_base`, `intMap_isoOverBy`); on families every natural isomorphism `β`
  induces a natural isomorphism, and it is over `R_k` when `β` is.
* Equivalences: `markedMap_isEquivalence`, `famMap_isEquivalence`, `intMap_isEquivalence`; and
  `intMapEquivalence`, `Int_σ(F)` as an equivalence with the functor back `Int_σ` of a given map
  back of `F`.
* Full and faithful maps, for Paper I (Structure) at main 2d3b8b5d, Corollary 4.23 (STR-065),
  *Sums*: `markedMap_faithful`, `markedMap_full`, `famMap_faithful`, `famMap_full`,
  `intMap_faithful`, `intMap_full`; the induced maps are faithful, or full, when `G` is.

An equivalence over `R_k` is a map over `R_k` whose functor is an equivalence of groupoids, read as
Mathlib's `Functor.IsEquivalence`: full, faithful and essentially surjective.
-/

open CategoryTheory

universe u v w w' x x' y y' t t'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

/-! ## Maps over `R_k` -/

section MapsOver

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
  {Z : GroupoidOver.{u, v, w, w', t, t'} K}

/-- **Two maps over `R_k` are equal** when their functors are equal and their bijections agree at
every object: the shared core's `Contraction.MapOver.ext`, read on positions. -/
theorem MapOver.ext_pos {F F' : MapOver X Y} (hG : F.functor = F'.functor)
    (ha : ∀ z r, HEq (F.pos z r) (F'.pos z r)) : F = F' := by
  obtain ⟨G, a⟩ := F
  obtain ⟨G', a'⟩ := F'
  obtain rfl : G = G' := hG
  refine Contraction.MapOver.ext rfl fun z => ?_
  simpa using ContractionSystem.hom_ext (Equiv.ext fun r => eq_of_heq (ha z r))

/-- Equal maps over `R_k` have the same bijections. -/
theorem MapOver.pos_heq {F F' : MapOver X Y} (h : F = F') (z : X.Obj) (r : (X.over.proj.obj z).S) :
    HEq (F.pos z r) (F'.pos z r) := by
  subst h
  rfl

/-- The condition `p'(β_y) a_y = a'_y` of an isomorphism over `R_k`, on positions. -/
theorem MapOver.IsoOverBy.pos {F F' : MapOver X Y} {β : F.functor ≅ F'.functor}
    (hβ : F.IsoOverBy F' β) (z : X.Obj) (r : (X.over.proj.obj z).S) :
    (Y.over.proj.map (β.hom.app z)).toEquiv (F.pos z r) = F'.pos z r :=
  congrFun (congrArg DFunLike.coe (congrArg ConfigurationHom.toEquiv (hβ z))) r

end MapsOver

/-! ## Marked matchings -/

section Marked

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
  {Z : GroupoidOver.{u, v, w, w', t, t'} K} (h2 : K.Natural) (σ : Selection ℕ Ty)

/-- `E_σ(𝟭, id)` fixes every object. -/
theorem markedMapObj_id (z : K.Marked σ X) : markedMapObj h2 σ (MapOver.id X.over) z = z :=
  Marked.ext rfl (heq_of_eq (map_sym2Equiv_refl z.N))
    (heq_of_eq (funext fun t => congrArg z.c (congrFun Sym2.map_id t)))

/-- `E_σ` of a composite, on objects. -/
theorem markedMapObj_comp (F : MapOver X Y) (F' : MapOver Y Z) (z : K.Marked σ X) :
    markedMapObj h2 σ (F.comp F') z = markedMapObj h2 σ F' (markedMapObj h2 σ F z) :=
  Marked.ext rfl (heq_of_eq (map_sym2Equiv_trans (F.pos z.y) (F'.pos (F.functor.obj z.y)) z.N))
    (heq_of_eq (funext fun t => congrArg z.c
      (Sym2.map_map (g := (F.pos z.y).symm) (f := (F'.pos (F.functor.obj z.y)).symm) t).symm))

/-- The functor of `E_σ(𝟭, id)` is the identity. -/
theorem markedMapFunctor_id : markedMapFunctor h2 σ (MapOver.id X.over) = 𝟭 (K.Marked σ X) :=
  CategoryTheory.Functor.hext (markedMapObj_id h2 σ) fun z z' _ =>
    Marked.hom_hext (markedMapObj_id h2 σ z) (markedMapObj_id h2 σ z') HEq.rfl

/-- The functor of `E_σ` of a composite is the composite of the functors. -/
theorem markedMapFunctor_comp (F : MapOver X Y) (F' : MapOver Y Z) :
    markedMapFunctor h2 σ (F.comp F') = markedMapFunctor h2 σ F ⋙ markedMapFunctor h2 σ F' :=
  CategoryTheory.Functor.hext (markedMapObj_comp h2 σ F F') fun z z' _ =>
    Marked.hom_hext (markedMapObj_comp h2 σ F F' z) (markedMapObj_comp h2 σ F F' z') HEq.rfl

/-- **`E_σ` keeps identities** (Paper I, Lemma 4.11(2)). -/
theorem markedMap_id : markedMap h2 σ (MapOver.id X.over) = MapOver.id (marked h2 σ X).over :=
  MapOver.ext_pos (markedMapFunctor_id h2 σ) fun z _ =>
    (Subtype.heq_iff_coe_eq fun s =>
      Iff.of_eq (congrArg (fun N => ∀ t ∈ N, s ∉ t) (map_sym2Equiv_refl z.N))).2 rfl

/-- **`E_σ` keeps composites** (Paper I, Lemma 4.11(2)). -/
theorem markedMap_comp (F : MapOver X Y) (F' : MapOver Y Z) :
    markedMap h2 σ (F.comp F') = (markedMap h2 σ F).comp (markedMap h2 σ F') :=
  MapOver.ext_pos (markedMapFunctor_comp h2 σ F F') fun z _ =>
    (Subtype.heq_iff_coe_eq fun s => Iff.of_eq (congrArg (fun N => ∀ t ∈ N, s ∉ t)
      (map_sym2Equiv_trans (F.pos z.y) (F'.pos (F.functor.obj z.y)) z.N))).2 rfl

variable {F F' : MapOver X Y} {β : F.functor ≅ F'.functor}

/-- The component `β_y` of an isomorphism over `R_k`, as a morphism between the images of
`(y, N, c)`. -/
def markedMapIsoHom (hβ : F.IsoOverBy F' β) (z : K.Marked σ X) :
    markedMapObj h2 σ F z ⟶ markedMapObj h2 σ F' z where
  base := β.hom.app z.y
  map_N := (map_sym2Equiv_trans _ _ z.N).symm.trans
    (congrArg (fun e => z.N.map (sym2Equiv e).toEmbedding)
      (Equiv.ext (MapOver.IsoOverBy.pos hβ z.y)))
  map_c t := congrArg z.c <|
    (Sym2.map_map (g := (F'.pos z.y).symm) (f := (Y.over.proj.map (β.hom.app z.y)).toEquiv) t).trans
      (congrArg (fun f => Sym2.map f t) (funext fun r => (Equiv.symm_apply_eq _).2 <|
        (congrArg (Y.over.proj.map (β.hom.app z.y)).toEquiv
          (Equiv.apply_symm_apply (F.pos z.y) r)).symm.trans
          (MapOver.IsoOverBy.pos hβ z.y ((F.pos z.y).symm r))))

/-- **An isomorphism `β` over `R_k` between two maps induces one between the maps that `E_σ`
induces**, with the components `β_y` (Paper I, Lemma 4.11(2)). -/
def markedMapIso (hβ : F.IsoOverBy F' β) :
    (markedMap h2 σ F).functor ≅ (markedMap h2 σ F').functor :=
  NatIso.ofComponents (fun z => (Groupoid.isoEquivHom _ _).symm (markedMapIsoHom h2 σ hβ z))
    fun g => Marked.hom_ext (β.hom.naturality g.base)

/-- The components of `markedMapIso` are the `β_y`. -/
theorem markedMapIso_hom_app_base (hβ : F.IsoOverBy F' β) (z : K.Marked σ X) :
    ((markedMapIso h2 σ hβ).hom.app z).base = β.hom.app z.y :=
  rfl

/-- `markedMapIso` is an isomorphism over `R_k`. -/
theorem markedMap_isoOverBy (hβ : F.IsoOverBy F' β) :
    (markedMap h2 σ F).IsoOverBy (markedMap h2 σ F') (markedMapIso h2 σ hβ) := fun z =>
  ContractionSystem.hom_ext <| Equiv.ext fun r => Subtype.ext (MapOver.IsoOverBy.pos hβ z.y r.1)

/-- **`E_σ` carries equivalences over `R_k` to equivalences over `R_k`** (Paper I,
Lemma 4.11(3)). -/
theorem markedMap_isEquivalence (F : MapOver X Y) [F.functor.IsEquivalence] :
    (markedMap h2 σ F).functor.IsEquivalence := by
  obtain ⟨F', β, γ, hβ, hγ⟩ := F.exists_quasiInverse
  exact MapOver.isEquivalence_of_comp (F' := markedMap h2 σ F')
    (eqToIso (congrArg MapOver.functor (markedMap_comp h2 σ F F')).symm ≪≫ markedMapIso h2 σ hβ ≪≫
      eqToIso (congrArg MapOver.functor (markedMap_id h2 σ)))
    (eqToIso (congrArg MapOver.functor (markedMap_comp h2 σ F' F)).symm ≪≫ markedMapIso h2 σ hγ ≪≫
      eqToIso (congrArg MapOver.functor (markedMap_id h2 σ)))

end Marked

/-! ## Families -/

section Families

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
  {Z : GroupoidOver.{u, v, w, w', t, t'} K}

/-- The functor of `Fam(𝟭, id)` is the identity. -/
theorem famMapFunctor_id : famMapFunctor (MapOver.id X.over) = 𝟭 (Family X) :=
  rfl

/-- The functor of `Fam` of a composite is the composite of the functors. -/
theorem famMapFunctor_comp (F : MapOver X Y) (F' : MapOver Y Z) :
    famMapFunctor (F.comp F') = famMapFunctor F ⋙ famMapFunctor F' :=
  rfl

/-- **`Fam` keeps identities** (Paper I, Lemma 4.11(2)). -/
theorem famMap_id : famMap (MapOver.id X.over) = MapOver.id (fam X).over :=
  MapOver.ext_pos famMapFunctor_id fun _ _ => HEq.rfl

/-- **`Fam` keeps composites** (Paper I, Lemma 4.11(2)). -/
theorem famMap_comp (F : MapOver X Y) (F' : MapOver Y Z) :
    famMap (F.comp F') = (famMap F).comp (famMap F') :=
  MapOver.ext_pos (famMapFunctor_comp F F') fun _ _ => HEq.rfl

variable {F F' : MapOver X Y} (β : F.functor ≅ F'.functor)

/-- The component `(id, (β_{x_v})_v)` of the isomorphism that `β` induces. -/
def famMapIsoHom (A : Family X) : famMapObj F A ⟶ famMapObj F' A :=
  (⟨Equiv.refl _, fun v => β.hom.app (A.member v)⟩ :
    IndexedFamily.Hom (famMapObj F A) (famMapObj F' A))

/-- **A natural isomorphism `β` induces one between the maps that `Fam` induces**, with the
components `(id, (β_{x_v})_v)` (Paper I, Lemma 4.11(2)); it is over `R_k` when `β` is
(`famMap_isoOverBy`). -/
noncomputable def famMapIso : (famMap F).functor ≅ (famMap F').functor :=
  NatIso.ofComponents (fun A => (Groupoid.isoEquivHom _ _).symm (famMapIsoHom β A))
    fun f => IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl) fun v =>
      (β.hom.naturality (f.map v)).trans (Category.comp_id _).symm

/-- The components of `famMapIso` are the `(id, (β_{x_v})_v)`. -/
theorem famMapIso_hom_app (A : Family X) : (famMapIso β).hom.app A = famMapIsoHom β A :=
  rfl

/-- `famMapIso` is an isomorphism over `R_k` when `β` is. -/
theorem famMap_isoOverBy (hβ : F.IsoOverBy F' β) :
    (famMap F).IsoOverBy (famMap F') (famMapIso β) := fun A =>
  ContractionSystem.hom_ext <| Equiv.ext fun r =>
    congrArg (Sigma.mk r.1) (MapOver.IsoOverBy.pos hβ (A.member r.1) r.2)

/-- **`Fam` carries equivalences over `R_k` to equivalences over `R_k`** (Paper I,
Lemma 4.11(3)). -/
theorem famMap_isEquivalence (F : MapOver X Y) [F.functor.IsEquivalence] :
    (famMap F).functor.IsEquivalence := by
  obtain ⟨F', β, γ, _, _⟩ := F.exists_quasiInverse
  exact MapOver.isEquivalence_of_comp (F' := famMap F')
    (eqToIso (congrArg MapOver.functor (famMap_comp F F')).symm ≪≫ famMapIso β ≪≫
      eqToIso (congrArg MapOver.functor famMap_id))
    (eqToIso (congrArg MapOver.functor (famMap_comp F' F)).symm ≪≫ famMapIso γ ≪≫
      eqToIso (congrArg MapOver.functor famMap_id))

end Families

/-! ## Executions -/

section Executions

/-- Executions are equal when they are equal as objects of `E_σ(Fam(X))`. -/
theorem Execution.ext {σ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}
    {e e' : Execution σ X} (h : e.toMarked = e'.toMarked) : e = e' := by
  obtain ⟨z, _⟩ := e
  obtain ⟨z', _⟩ := e'
  subst h
  rfl

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
  {Z : GroupoidOver.{u, v, w, w', t, t'} K} (h2 : K.Natural) (σ : Selection ℕ Ty)

/-- `Int_σ(𝟭, id)` fixes every execution. -/
theorem intMapObj_id (e : Execution σ X) : intMapObj (MapOver.id X.over) h2 σ e = e :=
  Execution.ext <| (congrArg (fun F => markedMapObj h2 σ F e.toMarked) famMap_id).trans
    (markedMapObj_id h2 σ e.toMarked)

/-- `Int_σ` of a composite, on executions. -/
theorem intMapObj_comp (F : MapOver X Y) (F' : MapOver Y Z) (e : Execution σ X) :
    intMapObj (F.comp F') h2 σ e = intMapObj F' h2 σ (intMapObj F h2 σ e) :=
  Execution.ext <|
    (congrArg (fun F => markedMapObj h2 σ F e.toMarked) (famMap_comp F F')).trans
      (markedMapObj_comp h2 σ (famMap F) (famMap F') e.toMarked)

/-- The functor of `Int_σ(𝟭, id)` is the identity. -/
theorem intMapFunctor_id : intMapFunctor (MapOver.id X.over) h2 σ = 𝟭 (Execution σ X) :=
  CategoryTheory.Functor.hext (intMapObj_id h2 σ) fun e e' _ =>
    Marked.hom_hext (congrArg Execution.toMarked (intMapObj_id h2 σ e))
      (congrArg Execution.toMarked (intMapObj_id h2 σ e')) HEq.rfl

/-- The functor of `Int_σ` of a composite is the composite of the functors. -/
theorem intMapFunctor_comp (F : MapOver X Y) (F' : MapOver Y Z) :
    intMapFunctor (F.comp F') h2 σ = intMapFunctor F h2 σ ⋙ intMapFunctor F' h2 σ :=
  CategoryTheory.Functor.hext (intMapObj_comp h2 σ F F') fun e e' _ =>
    Marked.hom_hext (congrArg Execution.toMarked (intMapObj_comp h2 σ F F' e))
      (congrArg Execution.toMarked (intMapObj_comp h2 σ F F' e')) HEq.rfl

/-- **`Int_σ` keeps identities** (Paper I, Lemma 4.11(2)). -/
theorem intMap_id : intMap (MapOver.id X.over) h2 σ = MapOver.id (int h2 σ X).over :=
  MapOver.ext_pos (intMapFunctor_id h2 σ) fun e r =>
    (MapOver.pos_heq (congrArg (markedMap h2 σ) famMap_id) e.toMarked r).trans
      (MapOver.pos_heq (markedMap_id h2 σ) e.toMarked r)

/-- **`Int_σ` keeps composites** (Paper I, Lemma 4.11(2)). -/
theorem intMap_comp (F : MapOver X Y) (F' : MapOver Y Z) :
    intMap (F.comp F') h2 σ = (intMap F h2 σ).comp (intMap F' h2 σ) :=
  MapOver.ext_pos (intMapFunctor_comp h2 σ F F') fun e r =>
    (MapOver.pos_heq (congrArg (markedMap h2 σ) (famMap_comp F F')) e.toMarked r).trans
      (MapOver.pos_heq (markedMap_comp h2 σ (famMap F) (famMap F')) e.toMarked r)

variable {F F' : MapOver X Y} {β : F.functor ≅ F'.functor}

/-- **An isomorphism `β` over `R_k` between two maps induces one between the maps that `Int_σ`
induces**, with the components `(id, (β_{x_v})_v)` (Paper I, Lemma 4.11(2)): the restriction of
the one that `E_σ(Fam(-))` induces. -/
noncomputable def intMapIso (hβ : F.IsoOverBy F' β) :
    (intMap F h2 σ).functor ≅ (intMap F' h2 σ).functor :=
  NatIso.ofComponents (fun e => (Groupoid.isoEquivHom _ _).symm
      ((markedMapIso h2 σ (famMap_isoOverBy β hβ)).hom.app e.toMarked))
    fun g => (markedMapIso h2 σ (famMap_isoOverBy β hβ)).hom.naturality g

/-- The components of `intMapIso` are the `(id, (β_{x_v})_v)`. -/
theorem intMapIso_hom_app_base (hβ : F.IsoOverBy F' β) (e : Execution σ X) :
    Marked.Hom.base ((intMapIso h2 σ hβ).hom.app e) = famMapIsoHom β e.toMarked.y :=
  rfl

/-- `intMapIso` is an isomorphism over `R_k`. -/
theorem intMap_isoOverBy (hβ : F.IsoOverBy F' β) :
    (intMap F h2 σ).IsoOverBy (intMap F' h2 σ) (intMapIso h2 σ hβ) := fun e =>
  markedMap_isoOverBy h2 σ (famMap_isoOverBy β hβ) e.toMarked

/-- **`Int_σ` carries equivalences over `R_k` to equivalences over `R_k`** (Paper I,
Lemma 4.11(3)). -/
theorem intMap_isEquivalence (F : MapOver X Y) [F.functor.IsEquivalence] :
    (intMap F h2 σ).functor.IsEquivalence := by
  obtain ⟨F', β, γ, hβ, hγ⟩ := F.exists_quasiInverse
  exact MapOver.isEquivalence_of_comp (F' := intMap F' h2 σ)
    (eqToIso (congrArg MapOver.functor (intMap_comp h2 σ F F')).symm ≪≫ intMapIso h2 σ hβ ≪≫
      eqToIso (congrArg MapOver.functor (intMap_id h2 σ)))
    (eqToIso (congrArg MapOver.functor (intMap_comp h2 σ F' F)).symm ≪≫ intMapIso h2 σ hγ ≪≫
      eqToIso (congrArg MapOver.functor (intMap_id h2 σ)))

/-- **`Int_σ` of an equivalence with a given functor back** (Paper I, Lemma 4.11(3)): for a map
`F` over `R_k`, a functor `H` back, `ε : H F ≅ 𝟭` and `η : F H ≅ 𝟭` with `F(η_x) = ε_{F x}`, the
equivalence with the functor `Int_σ(F)` and the functor back `Int_σ(F')`, for the map back
`F' := MapOver.quasiInverse F H ε`. Up to the equalities `intMap_comp` and `intMap_id`, its counit
is `intMapIso` of `ε`, with the components `(id, (ε_{x_v})_v)`. -/
noncomputable def intMapEquivalence (F : MapOver X Y) (H : Y.Obj ⥤ X.Obj)
    (ε : H ⋙ F.functor ≅ 𝟭 Y.Obj) (η : F.functor ⋙ H ≅ 𝟭 X.Obj)
    (hη : ∀ x, F.functor.map (η.hom.app x) = ε.hom.app (F.functor.obj x)) :
    Execution σ X ≌ Execution σ Y :=
  CategoryTheory.Equivalence.mk (intMap F h2 σ).functor (intMap (F.quasiInverse H ε) h2 σ).functor
    (eqToIso (congrArg MapOver.functor (intMap_comp h2 σ F (F.quasiInverse H ε))).symm ≪≫
      intMapIso h2 σ (F.comp_quasiInverse_isoOverBy H ε η hη) ≪≫
      eqToIso (congrArg MapOver.functor (intMap_id h2 σ))).symm
    (eqToIso (congrArg MapOver.functor (intMap_comp h2 σ (F.quasiInverse H ε) F)).symm ≪≫
      intMapIso h2 σ (F.quasiInverse_comp_isoOverBy H ε) ≪≫
      eqToIso (congrArg MapOver.functor (intMap_id h2 σ)))

/-! ### Full and faithful maps -/

/-- `E_σ(G, a)` is faithful when `G` is: a morphism of `E_σ(X)` is determined by its morphism
of `X`. -/
instance markedMap_faithful (F : MapOver X Y) [F.functor.Faithful] :
    (markedMap h2 σ F).functor.Faithful where
  map_injective {_ _} {g g'} h := Marked.hom_ext (F.functor.map_injective
    (congrArg Marked.Hom.base h : F.functor.map (Marked.Hom.base g) =
      F.functor.map (Marked.Hom.base g')))

/-- `E_σ(G, a)` is full when `G` is: the preimage `b` of the morphism of `Y` of a morphism
`G z → G z'` of `E_σ(Y)` carries the pairs and the marks of `z` to those of `z'`, since
`a_{z'} ∘ p(b) = p(G b) ∘ a_z`. -/
instance markedMap_full (F : MapOver X Y) [F.functor.Full] :
    (markedMap h2 σ F).functor.Full where
  map_surjective {z z'} f := by
    obtain ⟨b, hb⟩ := F.functor.map_surjective (Marked.Hom.base f)
    have hN := Marked.Hom.map_N f
    have hc := Marked.Hom.map_c f
    rw [← hb] at hN hc
    have e : ∀ t, Sym2.map (F.pos z.y).symm (Sym2.map (F.pos z.y) t) = t := fun t => by
      rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id]
    refine ⟨⟨b, Finset.map_inj.1 ((map_sym2Equiv_comm _ _ _ _
      (fun r => F.pos_naturality b r) z.N).symm.trans hN), fun t => ?_⟩, Marked.hom_ext hb⟩
    have h : z'.c (Sym2.map (F.pos z'.y).symm (Sym2.map
        (Y.over.proj.map (F.functor.map b)).toEquiv (Sym2.map (F.pos z.y) t))) =
        z.c (Sym2.map (F.pos z.y).symm (Sym2.map (F.pos z.y) t)) :=
      hc (Sym2.map (F.pos z.y) t)
    rw [sym2_map_comm _ _ _ _ (fun r => F.pos_symm_naturality b r), e] at h
    exact h

/-- `Fam(G, a)` is faithful when `G` is. -/
instance famMap_faithful (F : MapOver X Y) [F.functor.Faithful] :
    (famMap F).functor.Faithful :=
  inferInstanceAs (IndexedFamily.mapFunctor F.functor).Faithful

/-- `Fam(G, a)` is full when `G` is. -/
instance famMap_full (F : MapOver X Y) [F.functor.Full] : (famMap F).functor.Full :=
  inferInstanceAs (IndexedFamily.mapFunctor F.functor).Full

/-- `Int_σ(G, a)` is faithful when `G` is, as the restriction of `E_σ(Fam(G, a))`. -/
instance intMap_faithful (F : MapOver X Y) [F.functor.Faithful] :
    (intMap F h2 σ).functor.Faithful :=
  haveI : (famMap F).functor.Faithful := famMap_faithful F
  haveI : (markedMap h2 σ (famMap F)).functor.Faithful := markedMap_faithful h2 σ (famMap F)
  ⟨fun {_ _} {_ _} h => (markedMap h2 σ (famMap F)).functor.map_injective h⟩

/-- `Int_σ(G, a)` is full when `G` is, as the restriction of `E_σ(Fam(G, a))` to the full
subgroupoids of the executions. -/
instance intMap_full (F : MapOver X Y) [F.functor.Full] : (intMap F h2 σ).functor.Full :=
  haveI : (famMap F).functor.Full := famMap_full F
  haveI : (markedMap h2 σ (famMap F)).functor.Full := markedMap_full h2 σ (famMap F)
  ⟨fun {e e'} f => (markedMap h2 σ (famMap F)).functor.map_surjective
    (f : (markedMap h2 σ (famMap F)).functor.obj e.toMarked ⟶
      (markedMap h2 σ (famMap F)).functor.obj e'.toMarked)⟩

end Executions

end ContractionSystem

end Contraction
