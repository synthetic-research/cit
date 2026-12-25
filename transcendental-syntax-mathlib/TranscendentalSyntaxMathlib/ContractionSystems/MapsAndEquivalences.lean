import TranscendentalSyntaxMathlib.ContractionSystems.FamiliesOfExecutions

/-!
# Maps and equivalences

Paper I (Structure) at main 0e8f3800, Section 4.3, Lemma 4.11(2) and (3) (Maps and equivalences,
`staging:lem:maps`, STR-054), for a contraction system with (C2): the maps that a map `(G, a)`
over `R_k` induces on marked matchings, families and executions, `E_σ(G, a)`, `Fam(G, a)` and
`Int_σ(G, a)` (`markedMap`, `famMap`, `intMap`), keep identities and composites, an isomorphism
over `R_k` between two maps induces one between the induced maps, and they carry equivalences over
`R_k` to equivalences over `R_k`. Part (1), the maps themselves and the weights and degrees of
part (2) are in `MarkedMatchings.lean` and `Families.lean`.

* `MapOver.ext`: two maps over `R_k` are equal when their functors are equal and their bijections
  agree at every object.
* `MapOver.exists_quasiInverse`: an equivalence over `R_k` has a map over `R_k` back whose
  composites with it are isomorphic over `R_k` to the identities (from `MapOver.quasiInverse`);
  `MapOver.isEquivalence_of_comp`: such a map back makes a map over `R_k` an equivalence.
* Identities and composites: `markedMap_id`, `markedMap_comp`, `famMap_id`, `famMap_comp`,
  `intMap_id`, `intMap_comp`, equalities of maps over `R_k`.
* Isomorphisms: an isomorphism `β` over `R_k` between `(G, a)` and `(G', a')` induces the
  isomorphisms over `R_k` with the components `β_y` on marked matchings (`markedMapIso`,
  `markedMapIso_hom_app_base`, `markedMap_isoOverBy`) and `(id, (β_{x_v})_v)` on families and
  executions (`famMapIso`, `famMapIso_hom_app`, `famMap_isoOverBy`, `intMapIso`,
  `intMapIso_hom_app_base`, `intMap_isoOverBy`); on families every natural isomorphism `β`
  induces a natural isomorphism, and it is over `R_k` when `β` is.
* Equivalences: `markedMap_isEquivalence`, `famMap_isEquivalence`, `intMap_isEquivalence`.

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
every object. -/
theorem MapOver.ext {F F' : MapOver X Y} (hG : F.functor = F'.functor)
    (ha : ∀ z r, HEq (F.pos z r) (F'.pos z r)) : F = F' := by
  obtain ⟨G, a⟩ := F
  obtain ⟨G', a'⟩ := F'
  subst hG
  congr
  exact Iso.ext (NatTrans.ext (funext fun z =>
    ContractionSystem.hom_ext (Equiv.ext fun r => eq_of_heq (ha z r))))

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

/-- **An equivalence over `R_k` has a quasi-inverse map over `R_k`**: a map `(H, b)` whose
composites with `(G, a)` are isomorphic over `R_k` to the identities. -/
theorem MapOver.exists_quasiInverse (F : MapOver X Y) [F.functor.IsEquivalence] :
    ∃ (F' : MapOver Y X) (β : (F.comp F').functor ≅ (MapOver.id X.over).functor)
      (γ : (F'.comp F).functor ≅ (MapOver.id Y.over).functor),
      (F.comp F').IsoOverBy (MapOver.id X.over) β ∧
        (F'.comp F).IsoOverBy (MapOver.id Y.over) γ := by
  let e := F.functor.asEquivalence
  exact ⟨F.quasiInverse e.inverse e.counitIso, e.unitIso.symm, e.counitIso,
    F.comp_quasiInverse_isoOverBy _ _ e.unitIso.symm fun x => (e.counit_app_functor x).symm,
    F.quasiInverse_comp_isoOverBy _ _⟩

/-- A map over `R_k` is an equivalence over `R_k` when a map back has both composites isomorphic
to the identities. -/
theorem MapOver.isEquivalence_of_comp {F : MapOver X Y} {F' : MapOver Y X}
    (β : (F.comp F').functor ≅ (MapOver.id X.over).functor)
    (γ : (F'.comp F).functor ≅ (MapOver.id Y.over).functor) :
    F.functor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk F.functor F'.functor β.symm γ).isEquivalence_functor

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
  MapOver.ext (markedMapFunctor_id h2 σ) fun z _ =>
    (Subtype.heq_iff_coe_eq fun s =>
      Iff.of_eq (congrArg (fun N => ∀ t ∈ N, s ∉ t) (map_sym2Equiv_refl z.N))).2 rfl

/-- **`E_σ` keeps composites** (Paper I, Lemma 4.11(2)). -/
theorem markedMap_comp (F : MapOver X Y) (F' : MapOver Y Z) :
    markedMap h2 σ (F.comp F') = (markedMap h2 σ F).comp (markedMap h2 σ F') :=
  MapOver.ext (markedMapFunctor_comp h2 σ F F') fun z _ =>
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
  MapOver.ext famMapFunctor_id fun _ _ => HEq.rfl

/-- **`Fam` keeps composites** (Paper I, Lemma 4.11(2)). -/
theorem famMap_comp (F : MapOver X Y) (F' : MapOver Y Z) :
    famMap (F.comp F') = (famMap F).comp (famMap F') :=
  MapOver.ext (famMapFunctor_comp F F') fun _ _ => HEq.rfl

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
  MapOver.ext (intMapFunctor_id h2 σ) fun e r =>
    (MapOver.pos_heq (congrArg (markedMap h2 σ) famMap_id) e.toMarked r).trans
      (MapOver.pos_heq (markedMap_id h2 σ) e.toMarked r)

/-- **`Int_σ` keeps composites** (Paper I, Lemma 4.11(2)). -/
theorem intMap_comp (F : MapOver X Y) (F' : MapOver Y Z) :
    intMap (F.comp F') h2 σ = (intMap F h2 σ).comp (intMap F' h2 σ) :=
  MapOver.ext (intMapFunctor_comp h2 σ F F') fun e r =>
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

end Executions

end ContractionSystem

end Contraction
