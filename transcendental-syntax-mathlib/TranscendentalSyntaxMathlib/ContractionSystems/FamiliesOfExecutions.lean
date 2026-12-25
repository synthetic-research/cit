import Mathlib.Data.Finset.Preimage
import TranscendentalSyntaxMathlib.ContractionSystems.Families

/-!
# Families of executions

Paper I (Structure) at main 0e8f3800, Section 4.3, Theorem 4.14 (Families, `thm:families`,
STR-057): taking the union of a family of executions is an equivalence over `R_k` from
`Fam(Int_σ(X))` to `E_σ(Fam(X))`, for a contraction system with (C2), (C3) and (C4).

The unions and the components of families with marked pairs, and the union functor, are those of
`TranscendentalSyntaxMathlib/Algebra/FamilyComponents.lean`, for the positions functor of `X` and
marks in `ℕ`: the objects of `E_σ(Fam(X))` are the elements of a local property of marked pairs,
and the executions are its connected elements.

* `IsMarked`, `markedProperty`: the conditions for a family with marked pairs `(N, c)` to be an
  object of `E_σ(Fam(X))`, a property kept by the morphisms of families under (C2)
  (`IsMarked.map`). `Marked.toElements` and `Execution.toElements` read `E_σ(Fam(X))` and
  `Int_σ(X)` as the groupoids of the elements of the property and of its connected part; both are
  full and faithful, and the second is essentially surjective.
* `unionMarked`: the union `((x_{j,v})_{(j, v)}, ⊔_j N_j, ⊔_j c_j)` of a family of objects
  `Γ_j = ((x_{j,v})_{v ∈ V_j}, N_j, c_j)` of `E_σ(Fam(X))`: the shared core's unions of the
  families and of the marked pairs, the pairs of `N_j` read through `(v, r) ↦ ((j, v), r)`
  (`unionN`) and the marks extended by zero (`unionC`); it is solvable, by Lemma 4.3 and (C2), with
  the residual `∏_j res(Γ_j)` transported along `(j, (v, r)) ↦ ((j, v), r)` (`contract_unionN`).
* `isLocal_markedProperty`: a union of families with marked pairs is an object of `E_σ(Fam(X))`
  exactly when each part is; each part of a solvable union is solvable, by Lemma 4.3 read from
  left to right (`isSome_of_unionPairs`).
* `unionFunctor`, `unionMap`: a morphism `(ψ, h)` goes to the bijection
  `(j, v) ↦ (ψ j, φ_j v)` with the morphisms `g^j_v` (`unionHom`, the shared core's union of
  morphisms); with the bijections `(j, (v, r)) ↦ ((j, v), r)` on residuals (`unionIso`,
  `unionMap_pos`) the union is a map over `R_k`, which keeps weights and degrees
  (`unionMap_keeps`). Read in the elements it is the shared core's union functor
  (`unionFunctor_comp_toElements`), which is full, faithful and essentially surjective, so the
  union is an equivalence of groupoids (`unionMap_isEquivalence`).
* `cut`: an object is cut into the executions of the components of its pairs, the shared core's
  `components`, numbered by `component`; renaming each instance `(j, u)` of the union of the cut to
  `u`, with identity morphisms, is an isomorphism onto the object (`cutHom`, `cutIso`,
  `cutHom_renames`, `cutHom_base_g`).
* The identities and composites of maps over `R_k`, maps isomorphic over `R_k`, by a given
  natural isomorphism or by some, and the quasi-inverse map are the shared core's
  (`Contraction.MapOver.id`, `Contraction.MapOver.comp`, `Contraction.MapOver.IsoOverBy`,
  `Contraction.MapOver.IsoOver`, `Contraction.MapOver.quasiInverse`, in
  `TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`): a functor `H` with `ε : G H ≅ 𝟭`
  carries the bijections `a_{H y}⁻¹ p'(ε_y)⁻¹`, and its composites with `(G, a)` are isomorphic
  over `R_k` to the identities.
* `cutFunctor`, `cutMap`: Cut as a functor and a map over `R_k`, a quasi-inverse of the union,
  with the bijections `(u, q) ↦ (j, (u, q))` on residuals, for the number `j` of the component of
  `u` (`cutMap_pos`); its composites with the union are isomorphic over `R_k` to the identities
  (`cutMap_comp_unionMap`, `unionMap_comp_cutMap`), by the renamings `(j, u) ↦ u`
  (`cutMap_comp_unionMap_by`, `cutUnionIso_hom_app`) and by the morphisms whose unions are these
  renamings, with identity morphisms of instances (`unionMap_comp_cutMap_by`,
  `map_unionCutIso_hom`, `unionCutIso_hom_app_g_heq`).
* `nonempty_iso_union_iff_connected`: an object is isomorphic to the union of a family with one
  element exactly when its pairs connect its instances, which includes nonempty.
* `unionMap_naturality`: for a map `(G, a)` over `R_k`, `Union ∘ Fam(Int_σ(G, a))` and
  `E_σ(Fam(G, a)) ∘ Union` are equal as functors, and their bijections agree
  (`unionMap_naturality_obj`, `unionMap_naturality_pos`), with `Fam(G, a)` and `Int_σ(G, a)` from
  `Families.lean` (`famMap`, `intMap`); so they are isomorphic over `R_k` by the identities of
  instances (`unionMap_natural`, `unionMap_natural_by`, `unionNatIso_hom_app_base`).
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace ContractionSystem

open IndexedFamily (union blockPos unionPairs unionMarks)

open IndexedFamily.PairProperty (CompIndex component compPos componentsHom)

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

/-! ## Generalities -/

/-- The image of a finite set under a bijection is the finite set whose preimage it is. -/
theorem map_equiv_eq_of_mem_iff {α β : Type*} (e : α ≃ β) {s : Finset α} {s' : Finset β}
    (h : ∀ a, e a ∈ s' ↔ a ∈ s) : s.map e.toEmbedding = s' := by
  ext b
  rw [Finset.mem_map_equiv, ← h, Equiv.apply_symm_apply]

/-- The product of defined configurations is defined. -/
theorem prodOpt_some {V : Type u} [Finite V] {T : V → Type u} (D : ∀ v, Conf (T v)) :
    K.prodOpt (fun v => some (D v)) = some (K.prod T D) := by
  rw [prodOpt]
  split
  · rfl
  · next hn => exact absurd (fun _ => rfl) hn

theorem isSome_of_prodOpt {V : Type u} [Finite V] {T : V → Type u}
    {D : ∀ v, Option (Conf (T v))} (h : (K.prodOpt D).isSome) (v : V) : (D v).isSome := by
  unfold prodOpt at h
  split at h
  · next hD => exact hD v
  · simp at h

/-- The pairs of a matching whose ends come from an injection that keeps types form a matching. -/
theorem isMatching_preimage {S S' : Type u} [Finite S] [Finite S'] {C : Conf S} {C' : Conf S'}
    (f : S → S') (hf : Function.Injective f) (htyp : ∀ s, K.typ C s = K.typ C' (f s))
    {N' : Finset (Sym2 S')} (hN' : K.IsMatching C' N') :
    K.IsMatching C (N'.preimage (Sym2.map f) (Sym2.map.injective hf).injOn) := by
  constructor
  · intro t ht
    rw [Finset.mem_preimage] at ht
    obtain ⟨a, b, hab, he, hc⟩ := hN'.1 _ ht
    induction t using Sym2.ind with
    | mk a' b' =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he
      refine ⟨a', b', fun h => hab ?_, rfl, ?_⟩
      · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2, h]
        · rw [← h1, ← h2, h]
      · rw [htyp, htyp]
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact hc
        · rw [h1, h2]
          exact K.compl_symm hc
  · intro t ht t' ht' hne a ha ha'
    rw [Finset.mem_preimage] at ht ht'
    exact hN'.2 _ ht _ ht' (fun h => hne (Sym2.map.injective hf h)) (f a)
      (Sym2.mem_map.2 ⟨a, ha, rfl⟩) (Sym2.mem_map.2 ⟨a, ha', rfl⟩)

/-- Classical decidable equality on the positions of the objects of `X`, for the shared core's
images and unions of sets of pairs. -/
@[instance_reducible]
noncomputable def GroupoidOver.decEqPositions (X : GroupoidOver.{u, v, w, w', x, x'} K)
    (y : X.Obj) : DecidableEq (X.positionsFunctor.obj y) :=
  Classical.decEq _

attribute [local instance] GroupoidOver.decEqPositions

/-! ## The objects of `E_σ(Fam(X))` as families with marked pairs -/

section Elements

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}

/-- The marked pairs `(N, c)` of an object of `E_σ(Fam(X))`. -/
abbrev Marked.markedPairs (z : K.Marked σ (fam X)) :
    IndexedFamily.MarkedPairs X.positionsFunctor ℕ z.y :=
  ⟨z.N, z.c⟩

/-- **The conditions for a family with marked pairs `(N, c)` to be an object of `E_σ(Fam(X))`**:
`N` is a matching of the product of the configurations of the members, along which it can be
contracted, and it covers the positions of required types; the marks lie between `1` and those
of the selection on `N`, and vanish off `N`. -/
structure IsMarked (σ : Selection ℕ Ty) (F : Family X)
    (A : IndexedFamily.MarkedPairs X.positionsFunctor ℕ F) : Prop where
  isMatching : K.IsMatching F.conf A.pairs
  isSome : (K.contract F.conf A.pairs).isSome
  complete : ∀ r, K.typ F.conf r ∈ σ.required → ∃ t ∈ A.pairs, r ∈ t
  one_le : ∀ t ∈ A.pairs, 1 ≤ A.marks t
  le_marks : ∀ t ∈ A.pairs, A.marks t ≤ σ.marks (K.pairTypes F.conf t)
  eq_zero : ∀ t ∉ A.pairs, A.marks t = 0

/-- The marked pairs of an object of `E_σ(Fam(X))` satisfy the conditions. -/
theorem Marked.isMarked (z : K.Marked σ (fam X)) : IsMarked σ z.y z.markedPairs where
  isMatching := z.isMatching
  isSome := Option.isSome_iff_exists.2 ⟨_, z.contract_eq⟩
  complete := z.complete
  one_le := z.one_le
  le_marks := z.le_marks
  eq_zero := z.eq_zero

/-- The object of `E_σ(Fam(X))` of a family with marked pairs that satisfy the conditions, with the
residual of its contraction. -/
noncomputable def IsMarked.toMarked {F : Family X}
    {A : IndexedFamily.MarkedPairs X.positionsFunctor ℕ F} (h : IsMarked σ F A) :
    K.Marked σ (fam X) where
  y := F
  N := A.pairs
  c := A.marks
  res := (K.contract F.conf A.pairs).get h.isSome
  isMatching := h.isMatching
  contract_eq := (Option.some_get h.isSome).symm
  complete := h.complete
  one_le := h.one_le
  le_marks := h.le_marks
  eq_zero := h.eq_zero

/-- **The conditions are kept by the morphisms of families** under (C2). -/
theorem IsMarked.map (h2 : K.Natural) {F F' : Family X}
    {A : IndexedFamily.MarkedPairs X.positionsFunctor ℕ F} (h : IsMarked σ F A) (f : F ⟶ F') :
    IsMarked σ F' (A.map f) := by
  have hp : (A.map f).pairs = A.pairs.map (sym2Equiv (Family.posEquiv f)).toEmbedding :=
    (Finset.map_eq_image (sym2Equiv (Family.posEquiv f)).toEmbedding A.pairs).symm
  have hsymm : ∀ t, (A.map f).marks t = A.marks (Sym2.map (Family.posEquiv f).symm t) :=
    fun _ => rfl
  refine ⟨?_, ?_, fun r hr => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hp]
    exact isMatching_map ((fam X).over.proj.map f) h.isMatching
  · have hc := h2 (Family.posEquiv f) h.isMatching
    rw [Family.transport_posEquiv] at hc
    rw [hp, hc, Option.isSome_map]
    exact h.isSome
  · have hr' : K.typ F.conf ((Family.posEquiv f).symm r) ∈ σ.required := by
      rwa [← typ_toEquiv ((fam X).over.proj.map f), Family.functor_map_toEquiv,
        Equiv.apply_symm_apply]
    obtain ⟨t, ht, hrt⟩ := h.complete _ hr'
    refine ⟨Sym2.map (Family.posEquiv f) t, ?_, Sym2.mem_map.2 ⟨_, hrt, Equiv.apply_symm_apply _ _⟩⟩
    rw [hp]
    exact Finset.mem_map_of_mem _ ht
  · rw [hp] at ht
    rw [hsymm]
    exact h.one_le _ (Unmatched.mem_map_sym2Equiv.1 ht)
  · rw [hp] at ht
    have hle := h.le_marks _ (Unmatched.mem_map_sym2Equiv.1 ht)
    have e := pairTypes_toEquiv ((fam X).over.proj.map f) (Sym2.map (Family.posEquiv f).symm t)
    rw [Family.functor_map_toEquiv, Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id] at e
    rw [hsymm, e]
    exact hle
  · rw [hp] at ht
    rw [hsymm]
    exact h.eq_zero _ fun h' => ht (Unmatched.mem_map_sym2Equiv.2 h')

/-- **The objects of `E_σ(Fam(X))` as a property of marked pairs** of the families of `X`, kept by
the morphisms of families under (C2). -/
def markedProperty (h2 : K.Natural) (σ : Selection ℕ Ty) (X : GroupoidOver.{u, v, w, w', x, x'} K) :
    IndexedFamily.PairProperty.{x, x', u, 0, u} X.positionsFunctor ℕ where
  holds F A := IsMarked σ F A
  holds_map f A := ⟨fun h => by
      have h' := IsMarked.map h2 h (Groupoid.inv f)
      rwa [← IndexedFamily.MarkedPairs.map_comp f (Groupoid.inv f) A, Groupoid.comp_inv,
        IndexedFamily.MarkedPairs.map_id A] at h',
    fun h => IsMarked.map h2 h f⟩

/-- A morphism of `E_σ(Fam(X))` carries the marked pairs of its source to those of its target. -/
theorem Marked.map_markedPairs {z z' : K.Marked σ (fam X)} (f : z ⟶ z') :
    z.markedPairs.map f.base = z'.markedPairs :=
  IndexedFamily.MarkedPairs.ext ((Finset.map_eq_image _ _).symm.trans f.map_N)
    (funext fun t => (f.map_c _).symm.trans
      (congrArg z'.c ((sym2Equiv (Family.posEquiv f.base)).apply_symm_apply t)))

/-- A morphism of families that carries the marked pairs of an object of `E_σ(Fam(X))` to those
of another is a morphism of `E_σ(Fam(X))`. -/
def Marked.homOfMap {z z' : K.Marked σ (fam X)} (b : z.y ⟶ z'.y)
    (h : z.markedPairs.map b = z'.markedPairs) : z ⟶ z' where
  base := b
  map_N := (Finset.map_eq_image _ _).trans (congrArg IndexedFamily.MarkedPairs.pairs h)
  map_c t := (congrFun (congrArg IndexedFamily.MarkedPairs.marks h) _).symm.trans
    (IndexedFamily.MarkedPairs.map_marks_map b z.markedPairs t)

/-- **`E_σ(Fam(X))` as the elements of `markedProperty`**: an object `(y, N, c)` goes to the
family `y` with the marked pairs `(N, c)`, a morphism to its morphism of families. -/
noncomputable def Marked.toElements (h2 : K.Natural) (σ : Selection ℕ Ty) :
    (marked h2 σ (fam X)).Obj ⥤ (markedProperty h2 σ X).Elements where
  obj z := Functor.elementsMk _ z.y ⟨z.markedPairs, z.isMarked⟩
  map f := Functor.Elements.homMk f.base (Subtype.ext (Marked.map_markedPairs f))
  map_id _ := rfl
  map_comp _ _ := rfl

instance (h2 : K.Natural) : (Marked.toElements (X := X) h2 σ).Faithful where
  map_injective h := Marked.hom_ext (congrArg Functor.Elements.Hom.hom h)

instance (h2 : K.Natural) : (Marked.toElements (X := X) h2 σ).Full where
  map_surjective φ := ⟨Marked.homOfMap φ.hom (congrArg Subtype.val φ.map_val), rfl⟩

/-- **`Int_σ(X)` as the connected elements of `markedProperty`**: an execution goes to its
family with its marked pairs, which connect its members. -/
noncomputable def Execution.toElements (h2 : K.Natural) (σ : Selection ℕ Ty) :
    (int h2 σ X).Obj ⥤ (markedProperty h2 σ X).connected.Elements where
  obj e := Functor.elementsMk _ e.toMarked.y ⟨e.toMarked.markedPairs, e.toMarked.isMarked,
    e.connected⟩
  map f := Functor.Elements.homMk (Marked.Hom.base f) (Subtype.ext (Marked.map_markedPairs f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The execution of a connected element of `markedProperty`. -/
noncomputable def Execution.ofElements (h2 : K.Natural)
    (e : (markedProperty h2 σ X).connected.Elements) : Execution σ X where
  toMarked := IsMarked.toMarked (F := e.obj) (A := e.val.1) e.val.2.1
  connected := e.val.2.2

instance (h2 : K.Natural) : (Execution.toElements (X := X) h2 σ).Faithful where
  map_injective h := Marked.hom_ext (congrArg Functor.Elements.Hom.hom h)

instance (h2 : K.Natural) : (Execution.toElements (X := X) h2 σ).Full where
  map_surjective φ := ⟨Marked.homOfMap φ.hom (congrArg Subtype.val φ.map_val), rfl⟩

instance (h2 : K.Natural) : (Execution.toElements (X := X) h2 σ).EssSurj where
  mem_essImage e := ⟨Execution.ofElements h2 e, ⟨Iso.refl _⟩⟩

end Elements

/-! ## Unions of families -/

section Unions

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {J : Type u} [Fintype J] [DecidableEq J]

/-- The positions of a union of families are those of the members:
`((j, v), r) ↦ (j, (v, r))`. -/
def unionPosEquiv (G : J → Family X) : Family.Pos (union G) ≃ Σ j, (G j).Pos :=
  Equiv.sigmaAssoc fun j v => (X.over.proj.obj ((G j).member v)).S

variable {G : J → Family X}

theorem unionPosEquiv_symm_apply (j : J) (q : (G j).Pos) :
    (unionPosEquiv G).symm ⟨j, q⟩ = blockPos X.positionsFunctor G j q := rfl

theorem typ_blockPos (j : J) (q : (G j).Pos) :
    K.typ (Family.conf (union G)) (blockPos X.positionsFunctor G j q) = K.typ (G j).conf q :=
  (typ_prod (fun v => (X.over.proj.obj ((union G).member v)).C)
    (blockPos X.positionsFunctor G j q)).trans
    (typ_prod (fun v => (X.over.proj.obj ((G j).member v)).C) q).symm

theorem pairTypes_map_blockPos (j : J) (t : Sym2 (G j).Pos) :
    K.pairTypes (Family.conf (union G)) (Sym2.map (blockPos X.positionsFunctor G j) t) =
      K.pairTypes (G j).conf t := by
  simp only [pairTypes, Sym2.map_map]
  congr 1
  funext q
  exact typ_blockPos j q

variable (G) in
/-- The configuration of a union of families is the product of the configurations of the
members. -/
theorem transport_unionPosEquiv :
    K.transport (unionPosEquiv G) (Family.conf (union G)) =
      K.prod (fun j => (G j).Pos) fun j => (G j).conf :=
  K.prod_sigma (S := fun jv : Σ j, (G j).Index => (X.over.proj.obj ((G jv.1).member jv.2)).S)
    fun jv => (X.over.proj.obj ((G jv.1).member jv.2)).C

/-- The union of sets of pairs, read through `((j, v), r) ↦ (j, (v, r))`, is their tagged
union. -/
theorem map_unionPosEquiv_unionPairs (N : ∀ j, Finset (Sym2 (G j).Pos)) :
    (unionPairs X.positionsFunctor G N).map (sym2Equiv (unionPosEquiv G)).toEmbedding =
      sigmaPairs N := by
  ext t
  rw [Finset.mem_map_equiv, IndexedFamily.mem_unionPairs, mem_sigmaPairs]
  refine exists_congr fun j => exists_congr fun Q => and_congr_right fun _ => ?_
  have e : Sym2.map (blockPos X.positionsFunctor G j) Q =
      (sym2Equiv (unionPosEquiv G)).symm (Sym2.map (Sigma.mk j) Q) := by
    show _ = Sym2.map (unionPosEquiv G).symm (Sym2.map (Sigma.mk j) Q)
    rw [Sym2.map_map]
    rfl
  rw [e, (sym2Equiv (unionPosEquiv G)).symm.injective.eq_iff]

/-- A union of matchings, one of each family, is a matching of the union. -/
theorem isMatching_unionPairs {N : ∀ j, Finset (Sym2 (G j).Pos)}
    (hN : ∀ j, K.IsMatching (G j).conf (N j)) :
    K.IsMatching (Family.conf (union G)) (unionPairs X.positionsFunctor G N) := by
  have h := (isMatching_prod_sigmaPairs hN).transport (unionPosEquiv G).symm
  rwa [← transport_unionPosEquiv, K.transport_symm_transport, ← map_unionPosEquiv_unionPairs N,
    ← map_sym2Equiv_trans, Equiv.self_trans_symm, map_sym2Equiv_refl] at h

/-- Each part of a matching of a union of families is a matching. -/
theorem isMatching_of_unionPairs {N : ∀ j, Finset (Sym2 (G j).Pos)}
    (h : K.IsMatching (Family.conf (union G)) (unionPairs X.positionsFunctor G N)) (j : J) :
    K.IsMatching (G j).conf (N j) := by
  have hinj := IndexedFamily.blockPos_injective (S := X.positionsFunctor) (G := G) j
  have h' := isMatching_preimage (C := (G j).conf) _ hinj (fun q => (typ_blockPos j q).symm) h
  have e : (unionPairs X.positionsFunctor G N).preimage
      (Sym2.map (blockPos X.positionsFunctor G j)) (Sym2.map.injective hinj).injOn = N j := by
    ext t
    rw [Finset.mem_preimage, IndexedFamily.map_blockPos_mem_unionPairs_iff]
  rwa [e] at h'

/-- **Each part of a solvable union is solvable** (Lemma 4.3, read from left to right). -/
theorem isSome_of_unionPairs (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
    {N : ∀ j, Finset (Sym2 (G j).Pos)} (hN : ∀ j, K.IsMatching (G j).conf (N j))
    (h : (K.contract (Family.conf (union G)) (unionPairs X.positionsFunctor G N)).isSome)
    (j : J) : (K.contract (G j).conf (N j)).isSome := by
  have hC := h2 (unionPosEquiv G) (isMatching_unionPairs hN)
  rw [transport_unionPosEquiv, K.contract_congr _ (map_unionPosEquiv_unionPairs N).symm,
    K.contract_prod h2 h3 h4 _ _ hN] at hC
  have h' := congrArg Option.isSome hC
  simp only [Option.isSome_map] at h'
  exact isSome_of_prodOpt (h'.trans h) j

end Unions

/-! ## The union of a family of marked matchings -/

section Union

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}
  {J : Type u} [Fintype J] [DecidableEq J] (Γ : J → K.Marked σ (fam X))

/-- The family `(x_{j,v})_{(j, v)}` of the instances of a family of objects of `E_σ(Fam(X))`, the
shared core's union of their families. -/
abbrev unionFamily : Family X := union fun j => (Γ j).y

/-- The pairs of the union, `⊔_j N_j`, read through `(v, r) ↦ ((j, v), r)`: the shared core's
union of sets of pairs. -/
noncomputable abbrev unionN : Finset (Sym2 (unionFamily Γ).Pos) :=
  unionPairs X.positionsFunctor (fun j => (Γ j).y) fun j => (Γ j).N

/-- The marks of the union, `⊔_j c_j`, with `0` on the pairs that join two members: the shared
core's union of marks. -/
noncomputable abbrev unionC : Sym2 (unionFamily Γ).Pos → ℕ :=
  unionMarks X.positionsFunctor (fun j => (Γ j).y) fun j => (Γ j).c

theorem unionC_eq_zero {t : Sym2 (unionFamily Γ).Pos} (ht : t ∉ unionN Γ) : unionC Γ t = 0 := by
  by_cases hr : ∃ j, ∀ z ∈ t, z.1.1 = j
  · obtain ⟨j, hj⟩ := hr
    obtain ⟨Q, rfl⟩ := IndexedFamily.exists_map_blockPos_iff.2 hj
    rw [unionC, IndexedFamily.unionMarks_map_blockPos]
    exact (Γ j).eq_zero Q fun h => ht (IndexedFamily.map_blockPos_mem_unionPairs_iff.2 h)
  · exact IndexedFamily.unionMarks_of_forall_ne _ fun j hj => hr ⟨j, hj⟩

theorem isMatching_unionN : K.IsMatching (unionFamily Γ).conf (unionN Γ) :=
  isMatching_unionPairs fun j => (Γ j).isMatching

/-- The residual positions of the union are those of the members:
`((j, v), r) ↦ (j, (v, r))`. -/
noncomputable def unionResEquiv : Unmatched (unionN Γ) ≃ Σ j, Unmatched (Γ j).N :=
  (Unmatched.mapEquiv (unionPosEquiv fun j => (Γ j).y) (unionN Γ)).trans
    ((Unmatched.congrEquiv (map_unionPosEquiv_unionPairs (G := fun j => (Γ j).y)
      fun j => (Γ j).N)).trans (sigmaUnmatchedEquiv _))

theorem unionResEquiv_symm_apply_val (j : J) (q : Unmatched (Γ j).N) :
    ((unionResEquiv Γ).symm ⟨j, q⟩).1 = blockPos X.positionsFunctor (fun j => (Γ j).y) j q.1 :=
  rfl

/-- The residual of the union, `∏_j res(Γ_j)` on the positions `((j, v), r)`. -/
noncomputable def unionRes : Conf (Unmatched (unionN Γ)) :=
  K.transport (unionResEquiv Γ).symm (K.prod (fun j => Unmatched (Γ j).N) fun j => (Γ j).res)

variable (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

include h2 h3 h4 in
/-- **The union is solvable** (Lemma 4.3 and (C2)), with the residual `∏_j res(Γ_j)`. -/
theorem contract_unionN : K.contract (unionFamily Γ).conf (unionN Γ) = some (unionRes Γ) := by
  have hC := h2 (unionPosEquiv fun j => (Γ j).y) (isMatching_unionN Γ)
  rw [transport_unionPosEquiv] at hC
  have hP := K.contract_prod h2 h3 h4 (fun j => (Γ j).y.conf) (fun j => (Γ j).N)
    fun j => (Γ j).isMatching
  have hΓ : (fun j => K.contract (Γ j).y.conf (Γ j).N) = fun j => some (Γ j).res :=
    funext fun j => (Γ j).contract_eq
  rw [hΓ, prodOpt_some] at hP
  have hcong := K.contract_congr (K.prod (fun j => (Γ j).y.Pos) fun j => (Γ j).y.conf)
    (map_unionPosEquiv_unionPairs (G := fun j => (Γ j).y) fun j => (Γ j).N)
  rw [hC, hP] at hcong
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 (show
    (K.contract (unionFamily Γ).conf (unionN Γ)).isSome from by
      cases h : K.contract (unionFamily Γ).conf (unionN Γ)
      · rw [h] at hcong
        exact absurd hcong (by simp)
      · rfl)
  rw [hD] at hcong ⊢
  simp only [Option.map_some, Option.some.injEq] at hcong
  congr 1
  rw [unionRes, show (unionResEquiv Γ).symm = ((sigmaUnmatchedEquiv _).symm.trans
      (Unmatched.congrEquiv (map_unionPosEquiv_unionPairs (G := fun j => (Γ j).y)
        fun j => (Γ j).N)).symm).trans
      (Unmatched.mapEquiv (unionPosEquiv fun j => (Γ j).y) (unionN Γ)).symm from
        Equiv.ext fun _ => rfl,
    K.transport_trans, K.transport_trans, hcong, K.transport_symm_transport,
    K.transport_symm_transport]

/-- **The union of a family of objects of `E_σ(Fam(X))`**: the family `(x_{j,v})_{(j, v)}`, the
pairs `⊔_j N_j` and the marks `⊔_j c_j`. -/
noncomputable abbrev unionMarked : K.Marked σ (fam X) where
  y := unionFamily Γ
  N := unionN Γ
  c := unionC Γ
  res := unionRes Γ
  isMatching := isMatching_unionN Γ
  contract_eq := contract_unionN Γ h2 h3 h4
  complete := by
    rintro ⟨⟨j, v⟩, q⟩ hr
    obtain ⟨t₀, ht₀, hq⟩ := (Γ j).complete ⟨v, q⟩ (by
      rw [← typ_blockPos (G := fun j => (Γ j).y) j ⟨v, q⟩]
      exact hr)
    exact ⟨Sym2.map (blockPos X.positionsFunctor (fun j => (Γ j).y) j) t₀,
      IndexedFamily.map_blockPos_mem_unionPairs_iff.2 ht₀, Sym2.mem_map.2 ⟨⟨v, q⟩, hq, rfl⟩⟩
  one_le t ht := by
    obtain ⟨j, t₀, ht₀, rfl⟩ := IndexedFamily.mem_unionPairs.1 ht
    rw [unionC, IndexedFamily.unionMarks_map_blockPos]
    exact (Γ j).one_le t₀ ht₀
  le_marks t ht := by
    obtain ⟨j, t₀, ht₀, rfl⟩ := IndexedFamily.mem_unionPairs.1 ht
    rw [unionC, IndexedFamily.unionMarks_map_blockPos]
    refine ((Γ j).le_marks t₀ ht₀).trans_eq ?_
    rw [← pairTypes_map_blockPos (G := fun j => (Γ j).y) j t₀]
  eq_zero _ ht := unionC_eq_zero Γ ht

/-- The marked pairs of the union are the shared core's union of the marked pairs. -/
theorem markedPairs_unionMarked :
    (unionMarked Γ h2 h3 h4).markedPairs =
      IndexedFamily.unionMarkedPairs X.positionsFunctor (fun j => (Γ j).y)
        fun j => (Γ j).markedPairs :=
  rfl

end Union

/-! ## The objects of `E_σ(Fam(X))` make a local property -/

section Locality

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}

/-- Each part of a union of families with marked pairs that is an object of `E_σ(Fam(X))` is one
too. -/
theorem isMarked_of_union (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
    {J : Type u} [Fintype J] [DecidableEq J] {G : J → Family X}
    {A : ∀ j, IndexedFamily.MarkedPairs X.positionsFunctor ℕ (G j)}
    (h : IsMarked σ (union G) (IndexedFamily.unionMarkedPairs X.positionsFunctor G A)) (j : J) :
    IsMarked σ (G j) (A j) := by
  have hN : ∀ j, K.IsMatching (G j).conf (A j).pairs :=
    isMatching_of_unionPairs (N := fun j => (A j).pairs) h.isMatching
  have hmem : ∀ t, Sym2.map (blockPos X.positionsFunctor G j) t ∈
      unionPairs X.positionsFunctor G (fun j => (A j).pairs) ↔ t ∈ (A j).pairs := fun _ =>
    IndexedFamily.map_blockPos_mem_unionPairs_iff (G := G) (N := fun j => (A j).pairs)
  refine ⟨hN j, isSome_of_unionPairs h2 h3 h4 hN h.isSome j, fun r hr => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht, hrt⟩ := h.complete (blockPos X.positionsFunctor G j r) (by
      rw [typ_blockPos]
      exact hr)
    obtain ⟨j', Q, hQ, rfl⟩ := IndexedFamily.mem_unionPairs.1 ht
    obtain rfl : j = j' := IndexedFamily.fst_fst_of_mem_map_blockPos hrt
    obtain ⟨a, ha, hae⟩ := Sym2.mem_map.1 hrt
    rw [← IndexedFamily.blockPos_injective (S := X.positionsFunctor) (G := G) j hae]
    exact ⟨Q, hQ, ha⟩
  · exact (h.one_le _ ((hmem t).2 ht)).trans_eq
      (IndexedFamily.unionMarks_map_blockPos (fun j => (A j).marks) j t)
  · exact (IndexedFamily.unionMarks_map_blockPos (fun j => (A j).marks) j t).symm.trans_le
      ((h.le_marks _ ((hmem t).2 ht)).trans_eq (congrArg σ.marks (pairTypes_map_blockPos j t)))
  · exact (IndexedFamily.unionMarks_map_blockPos (fun j => (A j).marks) j t).symm.trans
      (h.eq_zero _ fun hm => ht ((hmem t).1 hm))

/-- **The objects of `E_σ(Fam(X))` make a local property** (Paper I, Lemma 4.3 and (C2)): the
marks vanish off the pairs, and a union of families with marked pairs is an object exactly when
each part is. -/
theorem isLocal_markedProperty (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) :
    (markedProperty h2 σ X).IsLocal where
  marks_eq_zero h := IsMarked.eq_zero h
  holds_union_iff _ _ := ⟨fun h j => isMarked_of_union h2 h3 h4 h j,
    fun h => (unionMarked (fun j => IsMarked.toMarked (h j)) h2 h3 h4).isMarked⟩

end Locality

/-! ## The union of a family of morphisms -/

section UnionHom

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}
  {J J' : Type u} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J']
  {Γ : J → K.Marked σ (fam X)}
  {Γ' : J' → K.Marked σ (fam X)}
  (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **The union of a family of morphisms** `(ψ, h)` of `E_σ(Fam(X))`, `h_j = (φ_j, g^j)`: the
bijection `(j, v) ↦ (ψ j, φ_j v)` with the morphisms `g^j_v`, the shared core's union of
morphisms. -/
noncomputable def unionHom (ψ : J ≃ J') (h : ∀ j, Γ j ⟶ Γ' (ψ j)) :
    unionMarked Γ h2 h3 h4 ⟶ unionMarked Γ' h2 h3 h4 :=
  Marked.homOfMap
    (IndexedFamily.unionMap (G := fun j => (Γ j).y) (G' := fun j' => (Γ' j').y) ψ
      fun j => (h j).base)
    ((congrArg (IndexedFamily.MarkedPairs.map
        (IndexedFamily.unionMap (G := fun j => (Γ j).y) (G' := fun j' => (Γ' j').y) ψ
          fun j => (h j).base)) (markedPairs_unionMarked Γ h2 h3 h4)).trans
      ((IndexedFamily.unionMarkedPairs_map (S := X.positionsFunctor) (G := fun j => (Γ j).y)
        (G' := fun j' => (Γ' j').y) (A := fun j => (Γ j).markedPairs)
        (A' := fun j' => (Γ' j').markedPairs) ψ (fun j => (h j).base)
        fun j => Marked.map_markedPairs (h j)).trans (markedPairs_unionMarked Γ' h2 h3 h4).symm))

end UnionHom

/-! ## The union as a map over `R_k` -/

section Map

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}
  (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **The union** as a functor from `Fam(Int_σ(X))` to `E_σ(Fam(X))`. -/
noncomputable def unionFunctor : (fam (int h2 σ X)).Obj ⥤ (marked h2 σ (fam X)).Obj where
  obj F := unionMarked (fun j => (F.member j).toMarked) h2 h3 h4
  map f := unionHom h2 h3 h4 f.perm fun j => f.map j
  map_id _ := Marked.hom_ext (IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl)
    fun _ => (Category.comp_id _).symm)
  map_comp _ _ := Marked.hom_ext (IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl)
    fun _ => (Category.comp_id _).symm)

/-- The bijections `(j, (v, r)) ↦ ((j, v), r)` on residuals, natural in families of executions. -/
noncomputable def unionIso :
    (fam (int h2 σ X)).over.proj ≅ unionFunctor h2 h3 h4 ⋙ (marked h2 σ (fam X)).over.proj :=
  NatIso.ofComponents (fun F => isoMk (unionResEquiv fun j => (F.member j).toMarked).symm rfl)
    fun _ => ContractionSystem.hom_ext (Equiv.ext fun _ => Subtype.ext rfl)

/-- **The union as a map over `R_k`** (Paper I, Theorem 4.14): `Fam(Int_σ(X)) → E_σ(Fam(X))`, with
the bijections `(j, (v, r)) ↦ ((j, v), r)` on residuals. -/
noncomputable def unionMap : MapOver (fam (int h2 σ X)) (marked h2 σ (fam X)) where
  functor := unionFunctor h2 h3 h4
  iso := unionIso h2 h3 h4

/-- The bijections of the union on residuals send `(j, (v, r))` to `((j, v), r)`. -/
theorem unionMap_pos (F : (fam (int h2 σ X)).Obj) (j : F.Index)
    (q : Unmatched (F.member j).toMarked.N) :
    ((unionMap h2 h3 h4).pos F ⟨j, q⟩).1 = ⟨⟨j, q.1.1⟩, q.1.2⟩ :=
  rfl

/-- **The union keeps weights and degrees**: they multiply and add over the same objects. -/
theorem unionMap_keeps : (unionMap (X := X) (σ := σ) h2 h3 h4).Keeps := by
  constructor
  · intro F
    exact Fintype.prod_sigma fun jv : Σ j, (F.member j).toMarked.y.Index =>
      X.over.weight ((F.member jv.1).toMarked.y.member jv.2)
  · intro F
    exact Fintype.sum_sigma fun jv : Σ j, (F.member j).toMarked.y.Index =>
      X.over.degree ((F.member jv.1).toMarked.y.member jv.2)

/-- **Read in the elements, the union is the shared core's union functor**: reading the objects
of `E_σ(Fam(X))` as elements of `markedProperty` after the union is the core's union functor after
reading the executions as connected elements. -/
theorem unionFunctor_comp_toElements :
    unionFunctor (X := X) (σ := σ) h2 h3 h4 ⋙ Marked.toElements h2 σ =
      IndexedFamily.mapFunctor (Execution.toElements h2 σ) ⋙
        (markedProperty h2 σ X).unionFunctor (isLocal_markedProperty h2 h3 h4) :=
  rfl

/-- **The union is faithful**, as the shared core's union functor is. -/
instance : (unionFunctor (X := X) (σ := σ) h2 h3 h4).Faithful :=
  Functor.Faithful.of_comp_eq (unionFunctor_comp_toElements h2 h3 h4)

/-- **The union is full**, as the shared core's union functor is. -/
instance : (unionFunctor (X := X) (σ := σ) h2 h3 h4).Full :=
  Functor.Full.of_comp_faithful_iso (eqToIso (unionFunctor_comp_toElements h2 h3 h4))

/-- **The union is essentially surjective**, as the shared core's union functor is: in the
elements, every object is the union of its components. -/
instance : (unionFunctor (X := X) (σ := σ) h2 h3 h4).EssSurj :=
  have : (unionFunctor (X := X) (σ := σ) h2 h3 h4 ⋙ Marked.toElements h2 σ).EssSurj :=
    Functor.essSurj_of_iso (eqToIso (unionFunctor_comp_toElements h2 h3 h4).symm)
  Functor.essSurj_of_comp_fully_faithful (unionFunctor (X := X) (σ := σ) h2 h3 h4)
    (Marked.toElements h2 σ)

/-- **The union is an equivalence of groupoids.** -/
instance : (unionFunctor (X := X) (σ := σ) h2 h3 h4).IsEquivalence where

/-- **The union is an equivalence over `R_k`** (Paper I, Theorem 4.14), with the bijections
`(j, (v, r)) ↦ ((j, v), r)` on residuals (`unionIso`). It keeps weights and degrees
(`unionMap_keeps`). -/
theorem unionMap_isEquivalence : (unionMap (X := X) (σ := σ) h2 h3 h4).functor.IsEquivalence :=
  inferInstanceAs (unionFunctor h2 h3 h4).IsEquivalence

end Map

/-! ## Cutting an object into the executions of its components -/

section Cut

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty} (z : K.Marked σ (fam X))
  (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **Cut** (Paper I, Theorem 4.14): the family of the executions of the components of an object
of `E_σ(Fam(X))`, numbered by `component`: the shared core's `components`. -/
noncomputable def cut : (fam (int h2 σ X)).Obj where
  Index := CompIndex ((Marked.toElements h2 σ).obj z)
  member j := Execution.ofElements h2
    ((IndexedFamily.PairProperty.components (isLocal_markedProperty h2 h3 h4)
      ((Marked.toElements h2 σ).obj z)).member j)

/-- **The union of the cut is the object**, by the renaming `(j, u) ↦ u` of its instances, with
identity morphisms: the shared core's `componentsHom`. -/
noncomputable def cutHom : (unionFunctor h2 h3 h4).obj (cut z h2 h3 h4) ⟶ z :=
  Marked.homOfMap (componentsHom ((Marked.toElements h2 σ).obj z))
    (IndexedFamily.PairProperty.unionMarkedPairs_components_map (isLocal_markedProperty h2 h3 h4)
      ((Marked.toElements h2 σ).obj z))

/-- The renaming `(j, u) ↦ u`, as an isomorphism of `E_σ(Fam(X))` from the union of the cut onto
the object. -/
noncomputable def cutIso : (unionFunctor h2 h3 h4).obj (cut z h2 h3 h4) ≅ z :=
  (Groupoid.isoEquivHom _ _).symm (cutHom z h2 h3 h4)

@[simp]
theorem cutIso_hom : (cutIso z h2 h3 h4).hom = cutHom z h2 h3 h4 := rfl

/-- The renaming sends the instance `(j, u)` of the union of the cut to `u`. -/
theorem cutHom_renames (j : CompIndex ((Marked.toElements h2 σ).obj z))
    (u : {v // component ((Marked.toElements h2 σ).obj z) v = j}) :
    (cutHom z h2 h3 h4).base.perm ⟨j, u⟩ = u.1 :=
  rfl

/-- The renaming `(j, u) ↦ u` has identity morphisms of instances. -/
theorem cutHom_base_g (u : ((unionFunctor h2 h3 h4).obj (cut z h2 h3 h4)).y.Index) :
    (cutHom z h2 h3 h4).base.map u =
      𝟙 (((unionFunctor h2 h3 h4).obj (cut z h2 h3 h4)).y.member u) :=
  rfl

end Cut

/-! ## The union is an equivalence over `R_k` -/

section Equivalence

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}
  (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **Cut**, as a functor: a morphism `f : z → z'` goes to the morphism of families whose union is
`f` read through the renamings of `z` and `z'`. -/
noncomputable def cutFunctor : (marked h2 σ (fam X)).Obj ⥤ (fam (int h2 σ X)).Obj where
  obj z := cut z h2 h3 h4
  map {z z'} f :=
    (unionFunctor h2 h3 h4).preimage ((cutIso z h2 h3 h4).hom ≫ f ≫ (cutIso z' h2 h3 h4).inv)
  map_id z := by simp
  map_comp f g := (unionFunctor h2 h3 h4).map_injective (by simp)

/-- The union of the cut is the identity, by the renamings `(j, u) ↦ u`. -/
noncomputable def cutUnionIso :
    cutFunctor (X := X) (σ := σ) h2 h3 h4 ⋙ unionFunctor h2 h3 h4 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun z => cutIso z h2 h3 h4) fun f => by simp [cutFunctor]

/-- The components of `cutUnionIso` are the renamings `(j, u) ↦ u` (`cutHom_renames`), whose
morphisms of instances are identities (`cutHom_base_g`). -/
theorem cutUnionIso_hom_app (z : K.Marked σ (fam X)) :
    (cutUnionIso h2 h3 h4).hom.app z = cutHom z h2 h3 h4 :=
  rfl

/-- The cut of the union is the identity, by the morphisms whose unions are the renamings. -/
noncomputable def unionCutIso :
    unionFunctor (X := X) (σ := σ) h2 h3 h4 ⋙ cutFunctor h2 h3 h4 ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun F => (unionFunctor h2 h3 h4).preimageIso (cutIso ((unionFunctor h2 h3 h4).obj F) h2 h3 h4))
    fun g => (unionFunctor h2 h3 h4).map_injective (by simp [cutFunctor])

/-- The union of a component of `unionCutIso` is the renaming `(j, u) ↦ u`. -/
theorem map_unionCutIso_hom (F : (fam (int h2 σ X)).Obj) :
    (unionFunctor h2 h3 h4).map ((unionCutIso h2 h3 h4).hom.app F) =
      (cutUnionIso h2 h3 h4).hom.app ((unionFunctor h2 h3 h4).obj F) :=
  (unionFunctor h2 h3 h4).map_preimage _

/-- **The components of `unionCutIso` are renamings**: their morphisms of instances are
identities. -/
theorem unionCutIso_hom_app_g_heq (F : (fam (int h2 σ X)).Obj)
    (j : CompIndex ((Marked.toElements h2 σ).obj ((unionFunctor h2 h3 h4).obj F)))
    (u : {v // component ((Marked.toElements h2 σ).obj ((unionFunctor h2 h3 h4).obj F)) v = j}) :
    HEq ((((unionCutIso h2 h3 h4).hom.app F).map j).base.map u)
      (𝟙 (((unionFunctor h2 h3 h4).obj F).y.member u.1)) :=
  (heq_of_eq (IndexedFamily.Hom.map_eq_of_eq
    (congrArg Marked.Hom.base (map_unionCutIso_hom h2 h3 h4 F)) ⟨j, u⟩)).trans
    (comp_eqToHom_heq _ _)

/-- **Cut as a map over `R_k`** (Paper I, Theorem 4.14), with the bijections on residuals that
make the renamings morphisms over `R_k`. -/
noncomputable def cutMap : MapOver (marked h2 σ (fam X)) (fam (int h2 σ X)) :=
  (unionMap h2 h3 h4).quasiInverse (cutFunctor h2 h3 h4) (cutUnionIso h2 h3 h4)

/-- The renamings `(j, u) ↦ u`, `cutUnionIso`, make the cut followed by the union isomorphic over
`R_k` to the identity. -/
theorem cutMap_comp_unionMap_by :
    ((cutMap (X := X) (σ := σ) h2 h3 h4).comp (unionMap h2 h3 h4)).IsoOverBy (MapOver.id _)
      (cutUnionIso h2 h3 h4) :=
  MapOver.quasiInverse_comp_isoOverBy _ _ _

/-- **The cut followed by the union is isomorphic over `R_k` to the identity**, by the renamings
`(j, u) ↦ u` (Paper I, Theorem 4.14; `cutMap_comp_unionMap_by`). -/
theorem cutMap_comp_unionMap :
    ((cutMap (X := X) (σ := σ) h2 h3 h4).comp (unionMap h2 h3 h4)).IsoOver (MapOver.id _) :=
  ⟨_, cutMap_comp_unionMap_by h2 h3 h4⟩

/-- The morphisms whose unions are the renamings, `unionCutIso`, make the union followed by the
cut isomorphic over `R_k` to the identity. -/
theorem unionMap_comp_cutMap_by :
    ((unionMap (X := X) (σ := σ) h2 h3 h4).comp (cutMap h2 h3 h4)).IsoOverBy (MapOver.id _)
      (unionCutIso h2 h3 h4) :=
  MapOver.comp_quasiInverse_isoOverBy (unionMap h2 h3 h4) (cutFunctor h2 h3 h4)
    (cutUnionIso h2 h3 h4) (unionCutIso h2 h3 h4) (map_unionCutIso_hom h2 h3 h4)

/-- **The union followed by the cut is isomorphic over `R_k` to the identity**, by the morphisms
whose unions are the renamings (Paper I, Theorem 4.14; `unionMap_comp_cutMap_by`). -/
theorem unionMap_comp_cutMap :
    ((unionMap (X := X) (σ := σ) h2 h3 h4).comp (cutMap h2 h3 h4)).IsoOver (MapOver.id _) :=
  ⟨_, unionMap_comp_cutMap_by h2 h3 h4⟩

/-- **Cut's bijections on residuals are `(u, q) ↦ (j, (u, q))`** (Paper I, Theorem 4.14): Cut
gives an occurrence `(u, q)` of an object, outside its matching, the number `j` of the component
of `u`, and read back in the object the occurrence it gives is `(u, q)`. -/
theorem cutMap_pos (z : K.Marked σ (fam X)) (r : Unmatched z.N) :
    ((cutMap h2 h3 h4).pos z r).1 = component ((Marked.toElements h2 σ).obj z) r.1.1 ∧
      compPos ((Marked.toElements h2 σ).obj z) ((cutMap h2 h3 h4).pos z r).1
        ((cutMap h2 h3 h4).pos z r).2.1 = r.1 := by
  have h : compPos ((Marked.toElements h2 σ).obj z) ((cutMap h2 h3 h4).pos z r).1
      ((cutMap h2 h3 h4).pos z r).2.1 = r.1 :=
    (IndexedFamily.PairProperty.posMap_componentsHom
      ((Marked.toElements h2 σ).obj z) _ _).symm.trans
      (congrArg
        (fun f : (marked h2 σ (fam X)).over.proj.obj z ⟶ (marked h2 σ (fam X)).over.proj.obj z =>
          (f.toEquiv r).1) (cutMap_comp_unionMap_by h2 h3 h4 z))
  refine ⟨?_, h⟩
  rw [← congrArg Sigma.fst h]
  exact ((cutMap h2 h3 h4).pos z r).2.1.1.2.symm

/-- **One member** (Paper I, Theorem 4.14): an object of `E_σ(Fam(X))` is isomorphic to the union
of a family with one element exactly when its pairs connect its instances, that is, when its index
set is nonempty and connected by its matching. -/
theorem nonempty_iso_union_iff_connected (z : K.Marked σ (fam X)) :
    (∃ F : (fam (int h2 σ X)).Obj, Nonempty (Unique F.Index) ∧
        Nonempty ((unionFunctor h2 h3 h4).obj F ≅ z)) ↔
      IndexedFamily.FamConnected X.positionsFunctor z.y z.N := by
  constructor
  · rintro ⟨F, ⟨hF⟩, ⟨e⟩⟩
    have e' : cut z h2 h3 h4 ≅ F :=
      (unionFunctor h2 h3 h4).preimageIso (cutIso z h2 h3 h4 ≪≫ e.symm)
    have : Subsingleton (CompIndex ((Marked.toElements h2 σ).obj z)) := e'.hom.perm.subsingleton
    obtain ⟨v⟩ := (F.member default).connected.1
    exact ⟨⟨e.hom.base.perm ⟨default, v⟩⟩, fun v w =>
      (IndexedFamily.PairProperty.component_eq_iff ((Marked.toElements h2 σ).obj z)).1
        (Subsingleton.elim _ _)⟩
  · intro hc
    have : Subsingleton (CompIndex ((Marked.toElements h2 σ).obj z)) := ⟨fun j j' => by
      obtain ⟨⟨v, hv⟩⟩ := (IndexedFamily.PairProperty.famConnected_compPairs
        ((Marked.toElements h2 σ).obj z) j).1
      obtain ⟨⟨v', hv'⟩⟩ := (IndexedFamily.PairProperty.famConnected_compPairs
        ((Marked.toElements h2 σ).obj z) j').1
      rw [← hv, ← hv']
      exact (IndexedFamily.PairProperty.component_eq_iff ((Marked.toElements h2 σ).obj z)).2
        (hc.2 v v')⟩
    exact ⟨cut z h2 h3 h4,
      ⟨@uniqueOfSubsingleton (CompIndex ((Marked.toElements h2 σ).obj z)) this
        (component ((Marked.toElements h2 σ).obj z) hc.1.some)⟩,
      ⟨cutIso z h2 h3 h4⟩⟩

end Equivalence

/-! ## Naturality in maps over `R_k` -/

section Naturality

universe y y'

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {X' : GroupoidOver.{u, v, w, w', y, y'} K}
  {σ : Selection ℕ Ty} (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) (F : MapOver X X')

variable {J : Type u} [Fintype J] [DecidableEq J] (Γ : J → K.Marked σ (fam X))

/-- The pairs of the image of the union are those of the union of the images. -/
theorem mem_unionN_markedMapObj_iff
    (t : Sym2 (unionFamily fun j => markedMapObj h2 σ (famMap F) (Γ j)).Pos) :
    t ∈ (markedMapObj h2 σ (famMap F) (unionMarked Γ h2 h3 h4)).N ↔
      t ∈ unionN fun j => markedMapObj h2 σ (famMap F) (Γ j) := by
  constructor
  · intro ht
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨j, t₀, ht₀, rfl⟩ := IndexedFamily.mem_unionPairs.1 ht'
    exact IndexedFamily.mem_unionPairs.2 ⟨j, Sym2.map ((famMap F).pos (Γ j).y) t₀,
      Finset.mem_map_of_mem _ ht₀, (Sym2.map_map t₀).trans
        (Sym2.map_map (g := (famMap F).pos (unionFamily Γ))
          (f := blockPos X.positionsFunctor (fun j => (Γ j).y) j) t₀).symm⟩
  · intro ht
    obtain ⟨j, t₀, ht₀, rfl⟩ := IndexedFamily.mem_unionPairs.1 ht
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_map.1 ht₀
    exact Finset.mem_map.2 ⟨Sym2.map (blockPos X.positionsFunctor (fun j => (Γ j).y) j) t₁,
      IndexedFamily.map_blockPos_mem_unionPairs_iff.2 ht₁,
      (Sym2.map_map t₁).trans (Sym2.map_map (f := (famMap F).pos (Γ j).y)
        (g := blockPos X'.positionsFunctor (fun j => (markedMapObj h2 σ (famMap F) (Γ j)).y) j)
          t₁).symm⟩

/-- The marks of the image of the union are those of the union of the images. -/
theorem c_markedMapObj_union
    (t : Sym2 (unionFamily fun j => markedMapObj h2 σ (famMap F) (Γ j)).Pos) :
    (markedMapObj h2 σ (famMap F) (unionMarked Γ h2 h3 h4)).c t =
      unionC (fun j => markedMapObj h2 σ (famMap F) (Γ j)) t := by
  by_cases ht : t ∈ unionN fun j => markedMapObj h2 σ (famMap F) (Γ j)
  · obtain ⟨j, t₀, -, rfl⟩ := IndexedFamily.mem_unionPairs.1 ht
    have e : Sym2.map ((famMap F).pos (unionFamily Γ)).symm
        (Sym2.map (blockPos X'.positionsFunctor
          (fun j => (markedMapObj h2 σ (famMap F) (Γ j)).y) j) t₀) =
          Sym2.map (blockPos X.positionsFunctor (fun j => (Γ j).y) j)
            (Sym2.map ((famMap F).pos (Γ j).y).symm t₀) :=
      (Sym2.map_map t₀).trans
        (Sym2.map_map (g := blockPos X.positionsFunctor (fun j => (Γ j).y) j)
          (f := ((famMap F).pos (Γ j).y).symm) t₀).symm
    exact (congrArg (unionC Γ) e).trans
      ((IndexedFamily.unionMarks_map_blockPos (fun j => (Γ j).c) j _).trans
        (IndexedFamily.unionMarks_map_blockPos
          (fun j => (markedMapObj h2 σ (famMap F) (Γ j)).c) j t₀).symm)
  · have hn : Sym2.map ((famMap F).pos (unionFamily Γ)).symm t ∉ unionN Γ := fun h' =>
      ht ((mem_unionN_markedMapObj_iff h2 h3 h4 F Γ t).1 (Finset.mem_map_equiv.2 h'))
    exact (unionC_eq_zero Γ hn).trans (unionC_eq_zero _ ht).symm

/-- The identity of the instances of the union of the images, as a morphism of families onto the
family of the image of the union. -/
noncomputable def unionNatBase :
    (unionMarked (fun j => markedMapObj h2 σ (famMap F) (Γ j)) h2 h3 h4).y ⟶
      (markedMapObj h2 σ (famMap F) (unionMarked Γ h2 h3 h4)).y :=
  𝟙 (unionFamily fun j => markedMapObj h2 σ (famMap F) (Γ j))

theorem map_posEquiv_unionNatBase
    (t : Sym2 (unionFamily fun j => markedMapObj h2 σ (famMap F) (Γ j)).Pos) :
    Sym2.map (Family.posEquiv (unionNatBase h2 h3 h4 F Γ)) t = t :=
  (congrArg (Sym2.map · t) (funext (IndexedFamily.posMap_id (S := X'.positionsFunctor)
    (F := unionFamily fun j => markedMapObj h2 σ (famMap F) (Γ j))))).trans
    (congrFun Sym2.map_id' t)

/-- **The union of the images is the image of the union**, by the identity of instances. -/
noncomputable def unionNatHom :
    unionMarked (fun j => markedMapObj h2 σ (famMap F) (Γ j)) h2 h3 h4 ⟶
      markedMapObj h2 σ (famMap F) (unionMarked Γ h2 h3 h4) where
  base := unionNatBase h2 h3 h4 F Γ
  map_N := map_equiv_eq_of_mem_iff _ fun t =>
    (congrArg (· ∈ (markedMapObj h2 σ (famMap F) (unionMarked Γ h2 h3 h4)).N)
      (map_posEquiv_unionNatBase h2 h3 h4 F Γ t)).to_iff.trans
      (mem_unionN_markedMapObj_iff h2 h3 h4 F Γ t)
  map_c t := (congrArg (markedMapObj h2 σ (famMap F) (unionMarked Γ h2 h3 h4)).c
    (map_posEquiv_unionNatBase h2 h3 h4 F Γ t)).trans (c_markedMapObj_union h2 h3 h4 F Γ t)

omit [Fintype J] in
/-- The isomorphism between the two composites, by the identity of instances. -/
noncomputable def unionNatIso :
    (famMap (intMap F h2 σ)).functor ⋙ unionFunctor h2 h3 h4 ≅
      unionFunctor h2 h3 h4 ⋙ (markedMap h2 σ (famMap F)).functor :=
  NatIso.ofComponents
    (fun A => (Groupoid.isoEquivHom _ _).symm
      (unionNatHom h2 h3 h4 F fun j => (A.member j).toMarked))
    fun _ => Marked.hom_ext <| IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl) fun _ =>
      (Category.comp_id _).trans ((Category.id_comp _).symm.trans (Category.comp_id _).symm)

omit [Fintype J] in
/-- The components of `unionNatIso` are identities of the instances: as morphisms of families,
each is the identity of the union of the images. -/
theorem unionNatIso_hom_app_base (A : (fam (int h2 σ X)).Obj) :
    ((unionNatIso h2 h3 h4 F).hom.app A).base =
      𝟙 (unionFamily fun j => markedMapObj h2 σ (famMap F) (A.member j).toMarked) :=
  rfl

omit [Fintype J] in
/-- The identities of instances, `unionNatIso`, make `Union ∘ Fam(Int_σ(G, a))` and
`E_σ(Fam(G, a)) ∘ Union` isomorphic over `R_k`. -/
theorem unionMap_natural_by :
    ((famMap (intMap F h2 σ)).comp (unionMap h2 h3 h4)).IsoOverBy
      ((unionMap h2 h3 h4).comp (markedMap h2 σ (famMap F))) (unionNatIso h2 h3 h4 F) :=
  fun A => ContractionSystem.hom_ext <| Equiv.ext fun ⟨j, q⟩ =>
    Subtype.ext <| IndexedFamily.posMap_id (S := X'.positionsFunctor)
      (F := unionFamily fun j => markedMapObj h2 σ (famMap F) (A.member j).toMarked)
      ⟨⟨j, q.1.1⟩, F.pos _ q.1.2⟩

omit [Fintype J] in
/-- **The union is natural in maps over `R_k`** (Paper I, Theorem 4.14): for a map `(G, a)` from
`X` to `X'` over `R_k`, `Union ∘ Fam(Int_σ(G, a))` and `E_σ(Fam(G, a)) ∘ Union` are isomorphic
over `R_k`, by the identities of instances (`unionMap_natural_by`, `unionNatIso_hom_app_base`),
where Paper I has them equal. -/
theorem unionMap_natural :
    ((famMap (intMap F h2 σ)).comp (unionMap h2 h3 h4)).IsoOver
      ((unionMap h2 h3 h4).comp (markedMap h2 σ (famMap F))) :=
  ⟨_, unionMap_natural_by h2 h3 h4 F⟩

omit [Fintype J] in
/-- The two composites of `unionMap_naturality` agree on objects: the union of the images is the
image of the union. -/
theorem unionMap_naturality_obj (A : (fam (int h2 σ X)).Obj) :
    (unionFunctor h2 h3 h4).obj ((famMap (intMap F h2 σ)).functor.obj A) =
      (markedMap h2 σ (famMap F)).functor.obj ((unionFunctor h2 h3 h4).obj A) :=
  Marked.ext rfl
    (heq_of_eq (Finset.ext fun t =>
      (mem_unionN_markedMapObj_iff h2 h3 h4 F (fun j => (A.member j).toMarked) t).symm))
    (heq_of_eq (funext fun t =>
      (c_markedMapObj_union h2 h3 h4 F (fun j => (A.member j).toMarked) t).symm))

omit [Fintype J] in
/-- **The union is natural in maps over `R_k`** (Paper I, Theorem 4.14): for a map `(G, a)` from
`X` to `X'` over `R_k`, `Union ∘ Fam(Int_σ(G, a)) = E_σ(Fam(G, a)) ∘ Union` as functors; their
bijections agree (`unionMap_naturality_pos`). -/
theorem unionMap_naturality :
    (famMap (intMap F h2 σ)).functor ⋙ unionFunctor h2 h3 h4 =
      unionFunctor h2 h3 h4 ⋙ (markedMap h2 σ (famMap F)).functor :=
  CategoryTheory.Functor.hext (unionMap_naturality_obj h2 h3 h4 F) fun A A' _ =>
    Marked.hom_hext (unionMap_naturality_obj h2 h3 h4 F A)
      (unionMap_naturality_obj h2 h3 h4 F A') HEq.rfl

omit [Fintype J] in
/-- The bijections of the two composites of `unionMap_naturality` agree: both send `(j, (v, r))`
to `((j, v), a_{x_{j,v}}(r))`. -/
theorem unionMap_naturality_pos (A : (fam (int h2 σ X)).Obj)
    (r : ((fam (int h2 σ X)).over.proj.obj A).S) :
    (MapOver.pos ((famMap (intMap F h2 σ)).comp (unionMap h2 h3 h4)) A r).1 =
      (MapOver.pos ((unionMap h2 h3 h4).comp (markedMap h2 σ (famMap F))) A r).1 :=
  rfl

end Naturality

end ContractionSystem

end Contraction
