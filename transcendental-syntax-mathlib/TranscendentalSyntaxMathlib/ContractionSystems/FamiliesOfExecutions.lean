import Mathlib.Data.Finset.Preimage
import TranscendentalSyntaxMathlib.ContractionSystems.Families

/-!
# Families of executions

Paper I (Structure) at main 0e8f3800, Section 4.3, Theorem 4.14 (Families, `thm:families`,
STR-057): taking the union of a family of executions is an equivalence over `R_k` from
`Fam(Int_σ(X))` to `E_σ(Fam(X))`, for a contraction system with (C2), (C3) and (C4).

* `unionMarked`: the union `((x_{j,v})_{(j, v)}, ⊔_j N_j, ⊔_j c_j)` of a family of objects
  `Γ_j = ((x_{j,v})_{v ∈ V_j}, N_j, c_j)` of `E_σ(Fam(X))`, with the pairs of `N_j` read through
  `(v, r) ↦ ((j, v), r)` (`unionN`) and the marks extended by zero (`unionC`); it is solvable, by
  Lemma 4.3 and (C2), with the residual `∏_j res(Γ_j)` transported along
  `(j, (v, r)) ↦ ((j, v), r)` (`contract_unionN`).
* `unionFunctor`, `unionMap`: a morphism `(ψ, h)` goes to the bijection
  `(j, v) ↦ (ψ j, φ_j v)` with the morphisms `g^j_v` (`unionHom`); with the bijections
  `(j, (v, r)) ↦ ((j, v), r)` on residuals (`unionIso`, `unionMap_pos`) the union is a map over
  `R_k`, which keeps weights and degrees (`unionMap_keeps`).
* The union is fully faithful: a morphism of unions carries links onto links (`Marked.adj_map`),
  so members onto members, as each member is nonempty and connected (`blockEquiv`), and it
  restricts to a morphism on each member (`blockHom`).
* `cut`: an object is cut into the executions of the connected components `D` of its link graph
  (`Marked.links`), each with the instances `D` and the pairs inside `D` (`cutMarked`, `cutN`);
  each is solvable, by Lemma 4.3 read from left to right (`isSome_contract_cut`), and connected
  (`connected_cut`). Renaming each instance `(D, u)` of the union of the cut to `u`, with identity
  morphisms, is an isomorphism onto the object (`cutHom`, `cutIso`, `cutHom_renames`,
  `cutHom_base_g`). So the union is essentially surjective, and an equivalence of groupoids
  (`unionMap_isEquivalence`).
* `MapOver.id`, `MapOver.comp`, `MapOver.IsoOverBy`, `MapOver.IsoOver`: the identities and
  composites of maps over `R_k`, and maps isomorphic over `R_k`, by a given natural isomorphism or
  by some; `MapOver.quasiInverse`: a functor `H` with `ε : G H ≅ 𝟭` carries the bijections
  `a_{H y}⁻¹ p'(ε_y)⁻¹`, and its composites with `(G, a)` are isomorphic over `R_k` to the
  identities (`MapOver.quasiInverse_comp_isoOverBy`, `MapOver.comp_quasiInverse_isoOverBy`).
* `cutFunctor`, `cutMap`: Cut as a functor and a map over `R_k`, a quasi-inverse of the union,
  with the bijections `(u, q) ↦ (D, (u, q))` on residuals (`cutMap_pos`); its composites with the
  union are isomorphic over `R_k` to the identities (`cutMap_comp_unionMap`,
  `unionMap_comp_cutMap`), by the renamings `(D, u) ↦ u` (`cutMap_comp_unionMap_by`,
  `cutUnionIso_hom_app`) and by the morphisms whose unions are these renamings, with identity
  morphisms of instances (`unionMap_comp_cutMap_by`, `map_unionCutIso_hom`,
  `unionCutIso_hom_app_g_heq`).
* `nonempty_iso_union_iff_connected`: an object is isomorphic to the union of a family with one
  element exactly when its link graph is connected, which includes nonempty.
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

/-! ## The union of a family of marked matchings -/

section Union

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}
  {J : Type u} [Fintype J] [DecidableEq J] (Γ : J → K.Marked σ (fam X))

/-- The family `(x_{j,v})_{(j, v)}` of the instances of a family of objects of `E_σ(Fam(X))`. -/
abbrev unionFamily : Family X where
  Index := Σ j, (Γ j).y.Index
  member jv := (Γ jv.1).y.member jv.2

/-- The positions of the union are those of the members: `((j, v), r) ↦ (j, (v, r))`. -/
def unionPosEquiv : (unionFamily Γ).Pos ≃ Σ j, (Γ j).y.Pos :=
  Equiv.sigmaAssoc fun j v => (X.over.proj.obj ((Γ j).y.member v)).S

/-- The occurrence `(v, r)` of the `j`-th member as the occurrence `((j, v), r)` of the union. -/
def unionInj (j : J) (q : (Γ j).y.Pos) : (unionFamily Γ).Pos := ⟨⟨j, q.1⟩, q.2⟩

theorem unionInj_injective (j : J) : Function.Injective (unionInj Γ j) := by
  intro q q' h
  have h' : (⟨j, q⟩ : Σ j, (Γ j).y.Pos) = ⟨j, q'⟩ := (unionPosEquiv Γ).symm.injective h
  exact eq_of_heq (Sigma.mk.inj h').2

theorem unionPosEquiv_symm_apply (j : J) (q : (Γ j).y.Pos) :
    (unionPosEquiv Γ).symm ⟨j, q⟩ = unionInj Γ j q := rfl

theorem fst_fst_eq_of_map_unionInj {j j' : J} {t : Sym2 (Γ j).y.Pos} {t' : Sym2 (Γ j').y.Pos}
    (he : Sym2.map (unionInj Γ j) t = Sym2.map (unionInj Γ j') t') : j = j' := by
  induction t using Sym2.ind with
  | mk q _ =>
    have hm : unionInj Γ j q ∈ Sym2.map (unionInj Γ j') t' := by
      rw [← he]
      exact Sym2.mem_map.2 ⟨q, Sym2.mem_mk_left _ _, rfl⟩
    obtain ⟨q', _, hq'⟩ := Sym2.mem_map.1 hm
    exact (congrArg (fun r : (unionFamily Γ).Pos => r.1.1) hq').symm

theorem map_unionInj_inj {j : J} {t t' : Sym2 (Γ j).y.Pos}
    (h : Sym2.map (unionInj Γ j) t = Sym2.map (unionInj Γ j) t') : t = t' :=
  Sym2.map.injective (unionInj_injective Γ j) h

/-- The pairs of the union, `⊔_j N_j`, read through `(v, r) ↦ ((j, v), r)`. -/
noncomputable def unionN : Finset (Sym2 (unionFamily Γ).Pos) :=
  (sigmaPairs fun j => (Γ j).N).map (sym2Equiv (unionPosEquiv Γ).symm).toEmbedding

theorem mem_unionN {t : Sym2 (unionFamily Γ).Pos} :
    t ∈ unionN Γ ↔ ∃ j, ∃ t₀ ∈ (Γ j).N, Sym2.map (unionInj Γ j) t₀ = t := by
  rw [unionN, Finset.mem_map]
  constructor
  · rintro ⟨t₁, ht₁, rfl⟩
    obtain ⟨j, t₀, ht₀, rfl⟩ := mem_sigmaPairs.1 ht₁
    exact ⟨j, t₀, ht₀, by simp [Sym2.map_map]; rfl⟩
  · rintro ⟨j, t₀, ht₀, rfl⟩
    refine ⟨Sym2.map (Sigma.mk j) t₀, mem_sigmaPairs.2 ⟨j, t₀, ht₀, rfl⟩, ?_⟩
    simp [Sym2.map_map]
    rfl

theorem map_unionInj_mem_unionN {j : J} {t₀ : Sym2 (Γ j).y.Pos} :
    Sym2.map (unionInj Γ j) t₀ ∈ unionN Γ ↔ t₀ ∈ (Γ j).N := by
  refine ⟨fun h => ?_, fun h => (mem_unionN Γ).2 ⟨j, t₀, h, rfl⟩⟩
  obtain ⟨j', t₁, ht₁, he⟩ := (mem_unionN Γ).1 h
  obtain rfl := fst_fst_eq_of_map_unionInj Γ he
  rwa [← map_unionInj_inj Γ he]

theorem map_unionPosEquiv_unionN :
    (unionN Γ).map (sym2Equiv (unionPosEquiv Γ)).toEmbedding = sigmaPairs fun j => (Γ j).N := by
  rw [unionN, ← map_sym2Equiv_trans, Equiv.symm_trans_self, map_sym2Equiv_refl]

/-- A pair of positions of the `j`-th member as a pair of positions of the union. -/
def unionSym2 (jt : Σ j, Sym2 (Γ j).y.Pos) : Sym2 (unionFamily Γ).Pos :=
  Sym2.map (unionInj Γ jt.1) jt.2

theorem unionSym2_injective : Function.Injective (unionSym2 Γ) := by
  rintro ⟨j, t⟩ ⟨j', t'⟩ h
  obtain rfl : j = j' := fst_fst_eq_of_map_unionInj Γ h
  obtain rfl : t = t' := map_unionInj_inj Γ h
  rfl

/-- The marks of the union, `⊔_j c_j`. -/
noncomputable def unionC : Sym2 (unionFamily Γ).Pos → ℕ :=
  Function.extend (unionSym2 Γ) (fun jt => (Γ jt.1).c jt.2) 0

theorem unionC_map (j : J) (t₀ : Sym2 (Γ j).y.Pos) :
    unionC Γ (Sym2.map (unionInj Γ j) t₀) = (Γ j).c t₀ :=
  (unionSym2_injective Γ).extend_apply _ _ ⟨j, t₀⟩

theorem unionC_eq_zero {t : Sym2 (unionFamily Γ).Pos} (ht : t ∉ unionN Γ) : unionC Γ t = 0 := by
  by_cases hr : ∃ jt, unionSym2 Γ jt = t
  · obtain ⟨⟨j, t₀⟩, rfl⟩ := hr
    refine (unionC_map Γ j t₀).trans ((Γ j).eq_zero t₀ fun h => ht ?_)
    exact (map_unionInj_mem_unionN Γ).2 h
  · exact Function.extend_apply' _ _ _ hr

theorem typ_unionInj (j : J) (q : (Γ j).y.Pos) :
    K.typ (unionFamily Γ).conf (unionInj Γ j q) = K.typ (Γ j).y.conf q :=
  (typ_prod (fun v => (X.over.proj.obj ((unionFamily Γ).member v)).C) (unionInj Γ j q)).trans
    (typ_prod (fun v => (X.over.proj.obj ((Γ j).y.member v)).C) q).symm

theorem pairTypes_map_unionInj (j : J) (t₀ : Sym2 (Γ j).y.Pos) :
    K.pairTypes (unionFamily Γ).conf (Sym2.map (unionInj Γ j) t₀) =
      K.pairTypes (Γ j).y.conf t₀ := by
  simp only [pairTypes, Sym2.map_map]
  congr 1
  funext q
  exact typ_unionInj Γ j q

/-- The configuration of the union is the product of the configurations of the members. -/
theorem transport_unionPosEquiv :
    K.transport (unionPosEquiv Γ) (unionFamily Γ).conf =
      K.prod (fun j => (Γ j).y.Pos) fun j => (Γ j).y.conf :=
  K.prod_sigma (S := fun jv : Σ j, (Γ j).y.Index => (X.over.proj.obj ((Γ jv.1).y.member jv.2)).S)
    fun jv => (X.over.proj.obj ((Γ jv.1).y.member jv.2)).C

theorem isMatching_unionN : K.IsMatching (unionFamily Γ).conf (unionN Γ) := by
  have h := (isMatching_prod_sigmaPairs fun j => (Γ j).isMatching).transport
    (unionPosEquiv Γ).symm
  rwa [← transport_unionPosEquiv, K.transport_symm_transport] at h

/-- The residual positions of the union are those of the members:
`((j, v), r) ↦ (j, (v, r))`. -/
noncomputable def unionResEquiv : Unmatched (unionN Γ) ≃ Σ j, Unmatched (Γ j).N :=
  (Unmatched.mapEquiv (unionPosEquiv Γ) (unionN Γ)).trans
    ((Unmatched.congrEquiv (map_unionPosEquiv_unionN Γ)).trans (sigmaUnmatchedEquiv _))

theorem unionResEquiv_symm_apply_val (j : J) (q : Unmatched (Γ j).N) :
    ((unionResEquiv Γ).symm ⟨j, q⟩).1 = unionInj Γ j q.1 := rfl

/-- The residual of the union, `∏_j res(Γ_j)` on the positions `((j, v), r)`. -/
noncomputable def unionRes : Conf (Unmatched (unionN Γ)) :=
  K.transport (unionResEquiv Γ).symm (K.prod (fun j => Unmatched (Γ j).N) fun j => (Γ j).res)

variable (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

include h2 h3 h4 in
/-- **The union is solvable** (Lemma 4.3 and (C2)), with the residual `∏_j res(Γ_j)`. -/
theorem contract_unionN : K.contract (unionFamily Γ).conf (unionN Γ) = some (unionRes Γ) := by
  have hC := h2 (unionPosEquiv Γ) (isMatching_unionN Γ)
  rw [transport_unionPosEquiv] at hC
  have hP := K.contract_prod h2 h3 h4 (fun j => (Γ j).y.conf) (fun j => (Γ j).N)
    fun j => (Γ j).isMatching
  have hΓ : (fun j => K.contract (Γ j).y.conf (Γ j).N) = fun j => some (Γ j).res :=
    funext fun j => (Γ j).contract_eq
  rw [hΓ, prodOpt_some] at hP
  have hcong := K.contract_congr (K.prod (fun j => (Γ j).y.Pos) fun j => (Γ j).y.conf)
    (map_unionPosEquiv_unionN Γ)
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
      (Unmatched.congrEquiv (map_unionPosEquiv_unionN Γ)).symm).trans
      (Unmatched.mapEquiv (unionPosEquiv Γ) (unionN Γ)).symm from Equiv.ext fun _ => rfl,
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
      rw [← typ_unionInj Γ j ⟨v, q⟩]
      exact hr)
    exact ⟨Sym2.map (unionInj Γ j) t₀, (map_unionInj_mem_unionN Γ).2 ht₀,
      Sym2.mem_map.2 ⟨⟨v, q⟩, hq, rfl⟩⟩
  one_le t ht := by
    obtain ⟨j, t₀, ht₀, rfl⟩ := (mem_unionN Γ).1 ht
    rw [unionC_map]
    exact (Γ j).one_le t₀ ht₀
  le_marks t ht := by
    obtain ⟨j, t₀, ht₀, rfl⟩ := (mem_unionN Γ).1 ht
    rw [unionC_map]
    refine ((Γ j).le_marks t₀ ht₀).trans_eq ?_
    rw [← pairTypes_map_unionInj Γ j t₀]
  eq_zero _ ht := unionC_eq_zero Γ ht

end Union

/-! ## The union of a family of morphisms -/

section UnionHom

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}
  {J J' : Type u} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J']
  {Γ : J → K.Marked σ (fam X)}
  {Γ' : J' → K.Marked σ (fam X)}

/-- The morphism of families of the union of a family of morphisms `h_j = (φ_j, g^j)` over a
bijection `ψ`: `(j, v) ↦ (ψ j, φ_j v)`, with the morphisms `g^j_v`. -/
def unionFamilyHom (ψ : J ≃ J') (h : ∀ j, Γ j ⟶ Γ' (ψ j)) : unionFamily Γ ⟶ unionFamily Γ' where
  perm := Equiv.sigmaCongr ψ fun j => (h j).base.perm
  map jv := (h jv.1).base.map jv.2

theorem map_posEquiv_unionInj (ψ : J ≃ J') (h : ∀ j, Γ j ⟶ Γ' (ψ j)) (j : J)
    (t₀ : Sym2 (Γ j).y.Pos) :
    Sym2.map (Family.posEquiv (unionFamilyHom ψ h)) (Sym2.map (unionInj Γ j) t₀) =
      Sym2.map (unionInj Γ' (ψ j)) (Sym2.map (Family.posEquiv (h j).base) t₀) := by
  rw [Sym2.map_map, Sym2.map_map]
  rfl

theorem map_unionN (ψ : J ≃ J') (h : ∀ j, Γ j ⟶ Γ' (ψ j)) :
    (unionN Γ).map (sym2Equiv (Family.posEquiv (unionFamilyHom ψ h))).toEmbedding =
      unionN Γ' := by
  ext t'
  rw [Finset.mem_map, mem_unionN]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨j, t₀, ht₀, rfl⟩ := (mem_unionN Γ).1 ht
    refine ⟨ψ j, Sym2.map (Family.posEquiv (h j).base) t₀, ?_,
      (map_posEquiv_unionInj ψ h j t₀).symm⟩
    rw [← (h j).map_N]
    exact Finset.mem_map_of_mem _ ht₀
  · rintro ⟨j', t₁, ht₁, rfl⟩
    obtain ⟨j, rfl⟩ := ψ.surjective j'
    rw [← (h j).map_N, Finset.mem_map] at ht₁
    obtain ⟨t₀, ht₀, rfl⟩ := ht₁
    exact ⟨Sym2.map (unionInj Γ j) t₀, (mem_unionN Γ).2 ⟨j, t₀, ht₀, rfl⟩,
      map_posEquiv_unionInj ψ h j t₀⟩

theorem unionC_map_posEquiv (ψ : J ≃ J') (h : ∀ j, Γ j ⟶ Γ' (ψ j))
    (t : Sym2 (unionFamily Γ).Pos) :
    unionC Γ' (Sym2.map (Family.posEquiv (unionFamilyHom ψ h)) t) = unionC Γ t := by
  by_cases ht : t ∈ unionN Γ
  · obtain ⟨j, t₀, _, rfl⟩ := (mem_unionN Γ).1 ht
    rw [map_posEquiv_unionInj, unionC_map, unionC_map]
    exact (h j).map_c t₀
  · rw [unionC_eq_zero Γ ht, unionC_eq_zero Γ']
    rw [← map_unionN ψ h]
    exact fun hm => ht ((Finset.mem_map' (sym2Equiv _).toEmbedding).1 hm)

variable (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **The union of a family of morphisms** `(ψ, h)` of `E_σ(Fam(X))`, `h_j = (φ_j, g^j)`: the
bijection `(j, v) ↦ (ψ j, φ_j v)` with the morphisms `g^j_v`. -/
noncomputable def unionHom (ψ : J ≃ J') (h : ∀ j, Γ j ⟶ Γ' (ψ j)) :
    unionMarked Γ h2 h3 h4 ⟶ unionMarked Γ' h2 h3 h4 where
  base := unionFamilyHom ψ h
  map_N := map_unionN ψ h
  map_c := unionC_map_posEquiv ψ h

end UnionHom

/-! ## The union as a map over `R_k` -/

section Map

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}
  (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **The union** as a functor from `Fam(Int_σ(X))` to `E_σ(Fam(X))`. -/
noncomputable def unionFunctor : (fam (int h2 σ X)).Obj ⥤ (marked h2 σ (fam X)).Obj where
  obj F := unionMarked (fun j => (F.member j).toMarked) h2 h3 h4
  map f := unionHom h2 h3 h4 f.perm fun j => f.map j
  map_id _ := Marked.hom_ext (Family.Hom.hext (Equiv.ext fun _ => rfl) fun _ => HEq.rfl)
  map_comp _ _ := Marked.hom_ext (Family.Hom.hext (Equiv.ext fun _ => rfl) fun _ => HEq.rfl)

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

end Map

/-! ## The links of a union -/

section Links

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}

/-- A function that agrees on the two ends of every edge agrees along every walk. -/
theorem eq_of_reachable {V α : Type*} {G : SimpleGraph V} (f : V → α)
    (hf : ∀ v v', G.Adj v v' → f v = f v') {v v' : V} (h : G.Reachable v v') : f v = f v' := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- A morphism of `E_σ(Fam(X))` carries links onto links. -/
theorem Marked.adj_map {z z' : K.Marked σ (fam X)} (m : z ⟶ z') {u u' : z.y.Index}
    (h : (z.y.linkGraph z.N).Adj u u') :
    (z'.y.linkGraph z'.N).Adj (m.base.perm u) (m.base.perm u') := by
  obtain ⟨hne, t, ht, r, r', hr, hr'⟩ := h
  refine ⟨fun e => hne (m.base.perm.injective e), Sym2.map (Family.posEquiv m.base) t, ?_,
    (X.over.proj.map (m.base.map u)).toEquiv r, (X.over.proj.map (m.base.map u')).toEquiv r',
    Sym2.mem_map.2 ⟨⟨u, r⟩, hr, rfl⟩, Sym2.mem_map.2 ⟨⟨u', r'⟩, hr', rfl⟩⟩
  rw [← m.map_N]
  exact Finset.mem_map_of_mem _ ht

variable {J : Type u} [Fintype J] [DecidableEq J] (Γ : J → K.Marked σ (fam X))

/-- Two instances of a union that a pair links lie in the same member. -/
theorem fst_eq_of_adj_union {u u' : (unionFamily Γ).Index}
    (h : ((unionFamily Γ).linkGraph (unionN Γ)).Adj u u') : u.1 = u'.1 := by
  obtain ⟨_, t, ht, r, r', hr, hr'⟩ := h
  obtain ⟨j, t₀, _, rfl⟩ := (mem_unionN Γ).1 ht
  obtain ⟨q, _, hq⟩ := Sym2.mem_map.1 hr
  obtain ⟨q', _, hq'⟩ := Sym2.mem_map.1 hr'
  exact (congrArg (fun p : (unionFamily Γ).Pos => p.1.1) hq).symm.trans
    (congrArg (fun p : (unionFamily Γ).Pos => p.1.1) hq')

/-- The links of a member are links of the union. -/
theorem adj_union_of_adj {j : J} {v v' : (Γ j).y.Index} (h : ((Γ j).y.linkGraph (Γ j).N).Adj v v') :
    ((unionFamily Γ).linkGraph (unionN Γ)).Adj ⟨j, v⟩ ⟨j, v'⟩ := by
  obtain ⟨hne, t₀, ht₀, r, r', hr, hr'⟩ := h
  exact ⟨fun e => hne (eq_of_heq (Sigma.mk.inj e).2), Sym2.map (unionInj Γ j) t₀,
    (map_unionInj_mem_unionN Γ).2 ht₀, r, r', Sym2.mem_map.2 ⟨⟨v, r⟩, hr, rfl⟩,
    Sym2.mem_map.2 ⟨⟨v', r'⟩, hr', rfl⟩⟩

end Links

/-- Equal morphisms of families have the same morphisms of instances. -/
theorem Family.Hom.g_heq_of_eq {X : GroupoidOver.{u, v, w, w', x, x'} K} {A B : Family X}
    {f f' : A ⟶ B} (h : f = f') (v : A.Index) : HEq (f.map v) (f'.map v) := by
  subst h
  rfl

/-- Renaming an instance along an equality of indices does not move its occurrences. -/
theorem Family.pos_eqToHom {X : GroupoidOver.{u, v, w, w', x, x'} K} (F : Family X) {u u' : F.Index}
    (e : u = u') (r : (X.over.proj.obj (F.member u)).S) :
    (⟨u', (X.over.proj.map (eqToHom (congrArg F.member e))).toEquiv r⟩ : F.Pos) = ⟨u, r⟩ := by
  subst e
  rw [eqToHom_refl, X.over.proj.map_id]
  rfl

/-- An element of a sigma type, read through `Equiv.sigmaSubtype` at its own index, is itself. -/
theorem sigma_mk_sigmaSubtype {α : Type*} {β : α → Type*} {a : α} (p : Sigma β) (h : p.1 = a) :
    (⟨a, Equiv.sigmaSubtype a ⟨p, h⟩⟩ : Sigma β) = p := by
  obtain ⟨a', b⟩ := p
  subst h
  rfl

/-! ## A morphism of unions is the union of its restrictions to the members -/

section Blocks

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}
  {J J' : Type u} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J']
  {Γ : J → K.Marked σ (fam X)}
  {Γ' : J' → K.Marked σ (fam X)}
  (hΓ : ∀ j, ((Γ j).y.linkGraph (Γ j).N).Connected)
  (hΓ' : ∀ j', ((Γ' j').y.linkGraph (Γ' j').N).Connected)
  {h2 : K.Natural} {h3 : K.Local} {h4 : K.Staged}
  (m : unionMarked Γ h2 h3 h4 ⟶ unionMarked Γ' h2 h3 h4)

include hΓ in
/-- A morphism of unions of connected members sends each member into one member. -/
theorem fst_map_eq (j : J) (v v' : (Γ j).y.Index) :
    (m.base.perm ⟨j, v⟩).1 = (m.base.perm ⟨j, v'⟩).1 :=
  eq_of_reachable (fun v => (m.base.perm ⟨j, v⟩).1)
    (fun _ _ h => fst_eq_of_adj_union Γ' (Marked.adj_map m (adj_union_of_adj Γ h)))
    ((hΓ j).preconnected v v')

/-- The member into which a morphism of unions of connected members sends the `j`-th member. -/
noncomputable def blockMap (j : J) : J' := (m.base.perm ⟨j, (hΓ j).nonempty.some⟩).1

theorem blockMap_spec (j : J) (v : (Γ j).y.Index) : (m.base.perm ⟨j, v⟩).1 = blockMap hΓ m j :=
  fst_map_eq hΓ m j v _

/-- The bijection of members of a morphism of unions of connected members. -/
noncomputable def blockEquiv : J ≃ J' where
  toFun := blockMap hΓ m
  invFun := blockMap hΓ' (Groupoid.inv m)
  left_inv j := by
    obtain ⟨v⟩ := (hΓ j).nonempty
    rw [← blockMap_spec hΓ m j v, ← blockMap_spec hΓ' (Groupoid.inv m) _ (m.base.perm ⟨j, v⟩).2]
    exact congrArg Sigma.fst (m.base.perm.symm_apply_apply ⟨j, v⟩)
  right_inv j' := by
    obtain ⟨v'⟩ := (hΓ' j').nonempty
    rw [← blockMap_spec hΓ' (Groupoid.inv m) j' v',
      ← blockMap_spec hΓ m _ ((Groupoid.inv m).base.perm ⟨j', v'⟩).2]
    exact congrArg Sigma.fst (m.base.perm.apply_symm_apply ⟨j', v'⟩)

theorem fst_map_eq_blockEquiv_iff (j : J) (p : (unionFamily Γ).Index) :
    p.1 = j ↔ (m.base.perm p).1 = blockEquiv hΓ hΓ' m j := by
  obtain ⟨j₂, v⟩ := p
  constructor
  · rintro rfl
    exact blockMap_spec hΓ m j₂ v
  · intro h
    have h' : blockEquiv hΓ hΓ' m j₂ = blockEquiv hΓ hΓ' m j :=
      (blockMap_spec hΓ m j₂ v).symm.trans h
    exact (blockEquiv hΓ hΓ' m).injective h'

/-- The bijection of instances that a morphism of unions restricts to on the `j`-th member. -/
noncomputable def blockφ (j : J) : (Γ j).y.Index ≃ (Γ' (blockEquiv hΓ hΓ' m j)).y.Index :=
  (Equiv.sigmaSubtype j).symm.trans
    ((Equiv.subtypeEquiv (p := fun p : (unionFamily Γ).Index => p.1 = j)
      (q := fun p : (unionFamily Γ').Index => p.1 = blockEquiv hΓ hΓ' m j) m.base.perm
      (fst_map_eq_blockEquiv_iff hΓ hΓ' m j)).trans
      (Equiv.sigmaSubtype (blockEquiv hΓ hΓ' m j)))

theorem blockEquiv_blockφ (j : J) (v : (Γ j).y.Index) :
    (⟨blockEquiv hΓ hΓ' m j, blockφ hΓ hΓ' m j v⟩ : (unionFamily Γ').Index) = m.base.perm ⟨j, v⟩ :=
  sigma_mk_sigmaSubtype (m.base.perm ⟨j, v⟩) _

/-- The morphism of families that a morphism of unions restricts to on the `j`-th member. -/
noncomputable def blockBase (j : J) : (Γ j).y ⟶ (Γ' (blockEquiv hΓ hΓ' m j)).y where
  perm := blockφ hΓ hΓ' m j
  map v := m.base.map ⟨j, v⟩ ≫
    eqToHom (congrArg (unionFamily Γ').member (blockEquiv_blockφ hΓ hΓ' m j v).symm)

theorem posEquiv_blockBase (j : J) (q : (Γ j).y.Pos) :
    unionInj Γ' (blockEquiv hΓ hΓ' m j) (Family.posEquiv (blockBase hΓ hΓ' m j) q) =
      Family.posEquiv m.base (unionInj Γ j q) := by
  obtain ⟨v, r⟩ := q
  show (⟨⟨blockEquiv hΓ hΓ' m j, blockφ hΓ hΓ' m j v⟩,
      (X.over.proj.map (m.base.map ⟨j, v⟩ ≫ eqToHom _)).toEquiv r⟩ : (unionFamily Γ').Pos) =
    ⟨m.base.perm ⟨j, v⟩, (X.over.proj.map (m.base.map ⟨j, v⟩)).toEquiv r⟩
  rw [X.over.proj.map_comp, comp_toEquiv, Equiv.trans_apply]
  exact Family.pos_eqToHom (unionFamily Γ') (blockEquiv_blockφ hΓ hΓ' m j v).symm _

theorem map_unionInj_blockBase (j : J) (t₀ : Sym2 (Γ j).y.Pos) :
    Sym2.map (unionInj Γ' (blockEquiv hΓ hΓ' m j))
        (Sym2.map (Family.posEquiv (blockBase hΓ hΓ' m j)) t₀) =
      Sym2.map (Family.posEquiv m.base) (Sym2.map (unionInj Γ j) t₀) := by
  rw [Sym2.map_map, Sym2.map_map]
  exact congrArg (Sym2.map · t₀) (funext (posEquiv_blockBase hΓ hΓ' m j))

theorem mem_N_blockBase_iff (j : J) (t₀ : Sym2 (Γ j).y.Pos) :
    Sym2.map (Family.posEquiv (blockBase hΓ hΓ' m j)) t₀ ∈ (Γ' (blockEquiv hΓ hΓ' m j)).N ↔
      t₀ ∈ (Γ j).N := by
  have hN : (unionN Γ).map (sym2Equiv (Family.posEquiv m.base)).toEmbedding = unionN Γ' :=
    m.map_N
  rw [← map_unionInj_mem_unionN Γ', map_unionInj_blockBase, ← map_unionInj_mem_unionN Γ (t₀ := t₀),
    ← hN]
  exact Finset.mem_map' (sym2Equiv (Family.posEquiv m.base)).toEmbedding

theorem c_blockBase (j : J) (t₀ : Sym2 (Γ j).y.Pos) :
    (Γ' (blockEquiv hΓ hΓ' m j)).c (Sym2.map (Family.posEquiv (blockBase hΓ hΓ' m j)) t₀) =
      (Γ j).c t₀ := by
  rw [← unionC_map Γ', map_unionInj_blockBase, ← unionC_map Γ]
  exact m.map_c _

/-- The morphism of `E_σ(Fam(X))` that a morphism of unions restricts to on the `j`-th member. -/
noncomputable def blockHom (j : J) : Γ j ⟶ Γ' (blockEquiv hΓ hΓ' m j) where
  base := blockBase hΓ hΓ' m j
  map_N := map_equiv_eq_of_mem_iff _ (mem_N_blockBase_iff hΓ hΓ' m j)
  map_c := c_blockBase hΓ hΓ' m j

end Blocks

/-! ## The union is fully faithful -/

section FullyFaithful

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}
  (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **The union is faithful**: the image of `(j, v)` determines `ψ(j)`, since `V_j` is nonempty. -/
instance : (unionFunctor (X := X) (σ := σ) h2 h3 h4).Faithful where
  map_injective {F F'} {f f'} h := by
    obtain ⟨φ, g⟩ := f
    obtain ⟨φ', g'⟩ := f'
    have hb : (unionFunctor h2 h3 h4 |>.map (⟨φ, g⟩ : F ⟶ F')).base =
        (unionFunctor h2 h3 h4 |>.map (⟨φ', g'⟩ : F ⟶ F')).base := congrArg Marked.Hom.base h
    have hφ : φ = φ' := Equiv.ext fun j => by
      obtain ⟨v⟩ := (F.member j).connected.nonempty
      exact congrArg (fun U : unionFamily (fun j => (F.member j).toMarked) ⟶
        unionFamily (fun j => (F'.member j).toMarked) => (U.perm ⟨j, v⟩).1) hb
    subst hφ
    have hg : g = g' := funext fun j => Marked.hom_ext (Family.Hom.hext
      (Equiv.ext fun v => by
        have e : (⟨φ j, (g j).base.perm v⟩ : (unionFamily fun j => (F'.member j).toMarked).Index) =
            ⟨φ j, (g' j).base.perm v⟩ :=
          congrArg (fun U : unionFamily (fun j => (F.member j).toMarked) ⟶
            unionFamily (fun j => (F'.member j).toMarked) => U.perm ⟨j, v⟩) hb
        exact eq_of_heq (Sigma.mk.inj e).2)
      fun v => congr_arg_heq (fun U : unionFamily (fun j => (F.member j).toMarked) ⟶
        unionFamily (fun j => (F'.member j).toMarked) => U.map ⟨j, v⟩) hb)
    subst hg
    rfl

/-- **The union is full**: a morphism of unions carries links onto links, hence members onto
members, and restricts on each member to a morphism of executions. -/
instance : (unionFunctor (X := X) (σ := σ) h2 h3 h4).Full where
  map_surjective {F F'} m := by
    let m' : unionMarked (fun j => (F.member j).toMarked) h2 h3 h4 ⟶
        unionMarked (fun j => (F'.member j).toMarked) h2 h3 h4 := m
    have hΓ : ∀ j, ((F.member j).toMarked.y.linkGraph (F.member j).toMarked.N).Connected :=
      fun j => (F.member j).connected
    have hΓ' : ∀ j', ((F'.member j').toMarked.y.linkGraph (F'.member j').toMarked.N).Connected :=
      fun j' => (F'.member j').connected
    exact ⟨⟨blockEquiv hΓ hΓ' m', fun j => blockHom hΓ hΓ' m' j⟩,
      Marked.hom_ext (Family.Hom.hext
        (Equiv.ext fun jv => blockEquiv_blockφ hΓ hΓ' m' jv.1 jv.2)
        fun jv => comp_eqToHom_heq _ _)⟩

end FullyFaithful

/-! ## Matchings along an injection that keeps types -/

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

theorem isSome_of_prodOpt {V : Type u} [Finite V] {T : V → Type u}
    {D : ∀ v, Option (Conf (T v))} (h : (K.prodOpt D).isSome) (v : V) : (D v).isSome := by
  unfold prodOpt at h
  split at h
  · next hD => exact hD v
  · simp at h

/-! ## Cutting an object into the executions of its components -/

section Cut

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty} (z : K.Marked σ (fam X))

/-- The graph of the links of an object of `E_σ(Fam(X))`, on its instances. -/
abbrev Marked.links : SimpleGraph z.y.Index := z.y.linkGraph z.N

omit z in
/-- The connected components of the links of a family: finitely many, as the instances are. -/
@[instance_reducible]
noncomputable def Family.fintypeComponents (B : Family X) (N : Finset (Sym2 B.Pos)) :
    Fintype (B.linkGraph N).ConnectedComponent :=
  Fintype.ofFinite _

omit z in
/-- Equality of the connected components of the links of a family, decided classically. -/
@[instance_reducible]
noncomputable def Family.decEqComponents (B : Family X) (N : Finset (Sym2 B.Pos)) :
    DecidableEq (B.linkGraph N).ConnectedComponent :=
  Classical.decEq _

attribute [local instance] Family.fintypeComponents Family.decEqComponents

/-- The instances of a connected component `D` of the links, with their objects. -/
noncomputable abbrev cutFamily (D : z.links.ConnectedComponent) : Family X where
  Index := D
  fintype := Fintype.ofFinite _
  member u := z.y.member u.1

/-- An occurrence of the component `D` as an occurrence of the object. -/
def cutInj (D : z.links.ConnectedComponent) (q : (cutFamily z D).Pos) : z.y.Pos := ⟨q.1.1, q.2⟩

theorem cutInj_injective (D : z.links.ConnectedComponent) : Function.Injective (cutInj z D) := by
  rintro ⟨⟨u, hu⟩, r⟩ ⟨⟨u', hu'⟩, r'⟩ h
  obtain ⟨rfl, hr⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq hr
  rfl

/-- The pairs of the object inside the component `D`. -/
noncomputable def cutN (D : z.links.ConnectedComponent) : Finset (Sym2 (cutFamily z D).Pos) :=
  z.N.preimage (Sym2.map (cutInj z D)) (Sym2.map.injective (cutInj_injective z D)).injOn

theorem mem_cutN {D : z.links.ConnectedComponent} {t : Sym2 (cutFamily z D).Pos} :
    t ∈ cutN z D ↔ Sym2.map (cutInj z D) t ∈ z.N :=
  Finset.mem_preimage

/-- The two ends of a pair lie in the same component. -/
theorem mk_eq_of_mem {t : Sym2 z.y.Pos} (ht : t ∈ z.N) {a b : z.y.Pos} (ha : a ∈ t)
    (hb : b ∈ t) : z.links.connectedComponentMk a.1 = z.links.connectedComponentMk b.1 := by
  by_cases hab : a.1 = b.1
  · rw [hab]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ⟨hab, t, ht, a.2, b.2, ha, hb⟩

/-- A pair with an end `q` in the component `D` is a pair of `D`. -/
theorem exists_cutN {t : Sym2 z.y.Pos} (ht : t ∈ z.N) {D : z.links.ConnectedComponent}
    {q : (cutFamily z D).Pos} (hq : cutInj z D q ∈ t) :
    ∃ t₀ ∈ cutN z D, q ∈ t₀ ∧ Sym2.map (cutInj z D) t₀ = t := by
  obtain ⟨⟨u, hu⟩, r⟩ := q
  have h : z.links.connectedComponentMk u = D := hu
  subst h
  induction t using Sym2.ind with
  | mk b b' =>
    have hb : z.links.connectedComponentMk b.1 = z.links.connectedComponentMk u :=
      mk_eq_of_mem z ht (Sym2.mem_mk_left b b') hq
    have hb' : z.links.connectedComponentMk b'.1 = z.links.connectedComponentMk u :=
      mk_eq_of_mem z ht (Sym2.mem_mk_right b b') hq
    refine ⟨s(⟨⟨b.1, hb⟩, b.2⟩, ⟨⟨b'.1, hb'⟩, b'.2⟩), (mem_cutN z).2 ht, ?_, rfl⟩
    obtain ⟨q', hq', he⟩ := Sym2.mem_map.1 (show cutInj z _ ⟨⟨u, hu⟩, r⟩ ∈
      Sym2.map (cutInj z _) s(⟨⟨b.1, hb⟩, b.2⟩, ⟨⟨b'.1, hb'⟩, b'.2⟩) from hq)
    rwa [cutInj_injective z _ he] at hq'

theorem typ_cutInj (D : z.links.ConnectedComponent) (q : (cutFamily z D).Pos) :
    K.typ (cutFamily z D).conf q = K.typ z.y.conf (cutInj z D q) :=
  (typ_prod (fun u : D => (X.over.proj.obj (z.y.member u.1)).C) q).trans
    (typ_prod (fun u => (X.over.proj.obj (z.y.member u)).C) (cutInj z D q)).symm

theorem pairTypes_cutInj (D : z.links.ConnectedComponent) (t : Sym2 (cutFamily z D).Pos) :
    K.pairTypes z.y.conf (Sym2.map (cutInj z D) t) = K.pairTypes (cutFamily z D).conf t := by
  simp only [pairTypes, Sym2.map_map]
  congr 1
  funext q
  exact (typ_cutInj z D q).symm

theorem isMatching_cutN (D : z.links.ConnectedComponent) :
    K.IsMatching (cutFamily z D).conf (cutN z D) :=
  isMatching_preimage (cutInj z D) (cutInj_injective z D) (typ_cutInj z D) z.isMatching

/-- The instances of the object, grouped by components: `u ↦ ([u], u)`. -/
def cutIndexEquiv : z.y.Index ≃ Σ D : z.links.ConnectedComponent, D where
  toFun u := ⟨z.links.connectedComponentMk u, ⟨u, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨D, ⟨u, hu⟩⟩
    have h : z.links.connectedComponentMk u = D := hu
    subst h
    rfl

/-- The occurrences of the object, grouped by components: `(u, r) ↦ ([u], (u, r))`. -/
def cutPosEquiv : z.y.Pos ≃ Σ D, (cutFamily z D).Pos where
  toFun p := ⟨z.links.connectedComponentMk p.1, ⟨⟨p.1, rfl⟩, p.2⟩⟩
  invFun p := ⟨p.2.1.1, p.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨D, ⟨⟨u, hu⟩, r⟩⟩
    have h : z.links.connectedComponentMk u = D := hu
    subst h
    rfl

theorem cutPosEquiv_cutInj (D : z.links.ConnectedComponent) (q : (cutFamily z D).Pos) :
    cutPosEquiv z (cutInj z D q) = ⟨D, q⟩ := by
  obtain ⟨⟨u, hu⟩, r⟩ := q
  have h : z.links.connectedComponentMk u = D := hu
  subst h
  rfl

/-- The configuration of the object is the product of those of its components. -/
theorem transport_cutPosEquiv :
    K.transport (cutPosEquiv z) z.y.conf =
      K.prod (fun D => (cutFamily z D).Pos) fun D => (cutFamily z D).conf := by
  have h1 := K.transport_prod (S := fun u => (X.over.proj.obj (z.y.member u)).S)
    (S' := fun p : Σ D : z.links.ConnectedComponent, D => (X.over.proj.obj (z.y.member p.2.1)).S)
    (cutIndexEquiv z) (fun u => Equiv.refl _) (fun u => (X.over.proj.obj (z.y.member u)).C)
    (fun p => (X.over.proj.obj (z.y.member p.2.1)).C) fun u => K.transport_refl _
  have h2' := K.prod_sigma (V := fun D : z.links.ConnectedComponent => D)
    (S := fun p : Σ D : z.links.ConnectedComponent, D => (X.over.proj.obj (z.y.member p.2.1)).S)
    fun p => (X.over.proj.obj (z.y.member p.2.1)).C
  rw [← h1, ← K.transport_trans] at h2'
  refine Eq.trans ?_ h2'
  refine K.transport_congr (Equiv.ext fun _ => ?_) _
  rfl

theorem map_cutPosEquiv_N :
    z.N.map (sym2Equiv (cutPosEquiv z)).toEmbedding = sigmaPairs fun D => cutN z D := by
  ext t'
  rw [Finset.mem_map, mem_sigmaPairs]
  constructor
  · rintro ⟨t, ht, rfl⟩
    induction t using Sym2.ind with
    | mk a b =>
      obtain ⟨t₀, ht₀, -, he⟩ := exists_cutN z ht (D := z.links.connectedComponentMk a.1)
        (q := ⟨⟨a.1, rfl⟩, a.2⟩) (Sym2.mem_mk_left a b)
      refine ⟨_, t₀, ht₀, ?_⟩
      rw [← he]
      show _ = Sym2.map (cutPosEquiv z) (Sym2.map (cutInj z _) t₀)
      rw [Sym2.map_map]
      exact congrArg (Sym2.map · t₀) (funext fun q => (cutPosEquiv_cutInj z _ q).symm)
  · rintro ⟨D, t₀, ht₀, rfl⟩
    refine ⟨Sym2.map (cutInj z D) t₀, (mem_cutN z).1 ht₀, ?_⟩
    show Sym2.map (cutPosEquiv z) (Sym2.map (cutInj z D) t₀) = _
    rw [Sym2.map_map]
    exact congrArg (Sym2.map · t₀) (funext fun q => cutPosEquiv_cutInj z D q)

variable (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

include h2 h3 h4 in
/-- **Each component is solvable** (Lemma 4.3, read from left to right). -/
theorem isSome_contract_cut (D : z.links.ConnectedComponent) :
    (K.contract (cutFamily z D).conf (cutN z D)).isSome := by
  have hC := h2 (cutPosEquiv z) z.isMatching
  rw [z.contract_eq, transport_cutPosEquiv, K.contract_congr _ (map_cutPosEquiv_N z).symm,
    K.contract_prod h2 h3 h4 _ _ (isMatching_cutN z)] at hC
  have h := congrArg Option.isSome hC
  simp only [Option.isSome_map, Option.isSome_some] at h
  exact isSome_of_prodOpt h D

/-- **The execution of a component `D`**: its instances, the pairs inside it and their marks. -/
noncomputable abbrev cutMarked (D : z.links.ConnectedComponent) : K.Marked σ (fam X) where
  y := cutFamily z D
  N := cutN z D
  c t := z.c (Sym2.map (cutInj z D) t)
  res := (K.contract (cutFamily z D).conf (cutN z D)).get (isSome_contract_cut z h2 h3 h4 D)
  isMatching := isMatching_cutN z D
  contract_eq := (Option.some_get _).symm
  complete q hq := by
    obtain ⟨t, ht, hqt⟩ := z.complete (cutInj z D q) (by rw [← typ_cutInj]; exact hq)
    obtain ⟨t₀, ht₀, hq₀, -⟩ := exists_cutN z ht hqt
    exact ⟨t₀, ht₀, hq₀⟩
  one_le t ht := z.one_le _ ((mem_cutN z).1 ht)
  le_marks t ht := (z.le_marks _ ((mem_cutN z).1 ht)).trans_eq
    (congrArg σ.marks (pairTypes_cutInj z D t))
  eq_zero t ht := z.eq_zero _ fun h => ht ((mem_cutN z).2 h)

/-- The execution of a component is connected. -/
theorem connected_cut (D : z.links.ConnectedComponent) :
    ((cutFamily z D).linkGraph (cutN z D)).Connected := by
  refine D.connected_toSimpleGraph.mono ?_
  intro v v' h
  obtain ⟨hne, t, ht, r, r', hr, hr'⟩ := h
  obtain ⟨t₀, ht₀, hq, rfl⟩ := exists_cutN z ht (q := ⟨v, r⟩) hr
  refine ⟨fun e => hne (congrArg Subtype.val e), t₀, ht₀, r, r', hq, ?_⟩
  obtain ⟨q', hq', he⟩ := Sym2.mem_map.1 hr'
  have he' : cutInj z D q' = cutInj z D ⟨v', r'⟩ := he
  rwa [cutInj_injective z D he'] at hq'

/-- **Cut** (Paper I, Theorem 4.14): the family of the executions of the connected components of
an object of `E_σ(Fam(X))`. -/
noncomputable def cut : (fam (int h2 σ X)).Obj where
  Index := z.links.ConnectedComponent
  fintype := Family.fintypeComponents z.y z.N
  decEq := Family.decEqComponents z.y z.N
  member D := ⟨cutMarked z h2 h3 h4 D, connected_cut z D⟩

/-- The renaming `(D, u) ↦ u` of the instances of the union of the cut. -/
noncomputable def cutBase : unionFamily (fun D => cutMarked z h2 h3 h4 D) ⟶ z.y where
  perm := (cutIndexEquiv z).symm
  map _ := 𝟙 _

theorem posEquiv_cutBase (D : z.links.ConnectedComponent) (q : (cutFamily z D).Pos) :
    Family.posEquiv (cutBase z h2 h3 h4) (unionInj (fun D => cutMarked z h2 h3 h4 D) D q) =
      cutInj z D q := by
  show (⟨q.1.1, (X.over.proj.map (𝟙 (z.y.member q.1.1))).toEquiv q.2⟩ : z.y.Pos) = ⟨q.1.1, q.2⟩
  rw [X.over.proj.map_id]
  rfl

theorem map_posEquiv_cutBase (D : z.links.ConnectedComponent) (t₀ : Sym2 (cutFamily z D).Pos) :
    Sym2.map (Family.posEquiv (cutBase z h2 h3 h4))
        (Sym2.map (unionInj (fun D => cutMarked z h2 h3 h4 D) D) t₀) =
      Sym2.map (cutInj z D) t₀ := by
  rw [Sym2.map_map]
  exact congrArg (Sym2.map · t₀) (funext (posEquiv_cutBase z h2 h3 h4 D))

theorem mem_N_cutBase_iff (t : Sym2 (unionFamily fun D => cutMarked z h2 h3 h4 D).Pos) :
    Sym2.map (Family.posEquiv (cutBase z h2 h3 h4)) t ∈ z.N ↔
      t ∈ unionN fun D => cutMarked z h2 h3 h4 D := by
  constructor
  · intro h
    induction t using Sym2.ind with
    | mk a b =>
      obtain ⟨⟨D, v⟩, r⟩ := a
      have hq : cutInj z D ⟨v, r⟩ ∈
          Sym2.map (Family.posEquiv (cutBase z h2 h3 h4)) s(⟨⟨D, v⟩, r⟩, b) := by
        rw [← posEquiv_cutBase z h2 h3 h4 D]
        exact Sym2.mem_map.2 ⟨_, Sym2.mem_mk_left _ _, rfl⟩
      obtain ⟨t₀, ht₀, -, he⟩ := exists_cutN z h hq
      refine (mem_unionN _).2 ⟨D, t₀, ht₀, ?_⟩
      apply Sym2.map.injective (Family.posEquiv (cutBase z h2 h3 h4)).injective
      rw [← he, map_posEquiv_cutBase]
  · intro h
    obtain ⟨D, t₀, ht₀, rfl⟩ := (mem_unionN _).1 h
    rw [map_posEquiv_cutBase]
    exact (mem_cutN z).1 ht₀

theorem c_cutBase (t : Sym2 (unionFamily fun D => cutMarked z h2 h3 h4 D).Pos) :
    z.c (Sym2.map (Family.posEquiv (cutBase z h2 h3 h4)) t) =
      unionC (fun D => cutMarked z h2 h3 h4 D) t := by
  by_cases ht : t ∈ unionN fun D => cutMarked z h2 h3 h4 D
  · obtain ⟨D, t₀, _, rfl⟩ := (mem_unionN _).1 ht
    rw [unionC_map, map_posEquiv_cutBase]
  · rw [unionC_eq_zero _ ht]
    exact z.eq_zero _ fun h => ht ((mem_N_cutBase_iff z h2 h3 h4 t).1 h)

/-- **The union of the cut is the object**, by the renaming `(D, u) ↦ u` of its instances. -/
noncomputable def cutHom : unionMarked (fun D => cutMarked z h2 h3 h4 D) h2 h3 h4 ⟶ z where
  base := cutBase z h2 h3 h4
  map_N := map_equiv_eq_of_mem_iff _ (mem_N_cutBase_iff z h2 h3 h4)
  map_c := c_cutBase z h2 h3 h4

/-- The renaming `(D, u) ↦ u`, as an isomorphism of `E_σ(Fam(X))` from the union of the cut onto
the object. -/
noncomputable def cutIso : (unionFunctor h2 h3 h4).obj (cut z h2 h3 h4) ≅ z :=
  (Groupoid.isoEquivHom _ _).symm (cutHom z h2 h3 h4)

@[simp]
theorem cutIso_hom : (cutIso z h2 h3 h4).hom = cutHom z h2 h3 h4 := rfl

/-- The renaming sends the instance `(D, u)` of the union of the cut to `u`. -/
theorem cutHom_renames (D : z.links.ConnectedComponent) (u : D) :
    (cutHom z h2 h3 h4).base.perm ⟨D, u⟩ = u.1 :=
  rfl

/-- The renaming `(D, u) ↦ u` has identity morphisms of instances. -/
theorem cutHom_base_g (u : (unionFamily fun D => cutMarked z h2 h3 h4 D).Index) :
    (cutHom z h2 h3 h4).base.map u = 𝟙 ((unionFamily fun D => cutMarked z h2 h3 h4 D).member u) :=
  rfl

end Cut

attribute [local instance] Family.fintypeComponents Family.decEqComponents

/-! ## Maps over `R_k`: identities, composites and isomorphisms -/

section MapsOver

universe y y' t t'

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
  {Z : GroupoidOver.{u, v, w, w', t, t'} K}

/-- The identity map `(𝟭, id)` over `R_k`. -/
def MapOver.id (X : GroupoidOver.{u, v, w, w', x, x'} K) : MapOver X X where
  functor := 𝟭 _
  iso := (Functor.leftUnitor X.over.proj).symm

/-- **Maps over `R_k` compose** by `(G', a')(G, a) := (G'G, (a'_{Gy} a_y)_y)`. -/
def MapOver.comp (F : MapOver X Y) (F' : MapOver Y Z) : MapOver X Z where
  functor := F.functor ⋙ F'.functor
  iso := F.iso ≪≫ Functor.isoWhiskerLeft F.functor F'.iso ≪≫ (Functor.associator _ _ _).symm

/-- A natural isomorphism `β : G ≅ G'` makes two maps `(G, a)` and `(G', a')` over `R_k`
isomorphic over `R_k` when `p'(β_y) a_y = a'_y` for every `y`. -/
def MapOver.IsoOverBy (F F' : MapOver X Y) (β : F.functor ≅ F'.functor) : Prop :=
  ∀ y, F.iso.hom.app y ≫ Y.over.proj.map (β.hom.app y) = F'.iso.hom.app y

/-- Two maps `(G, a)` and `(G', a')` over `R_k` are **isomorphic over `R_k`** when a natural
isomorphism `β : G ≅ G'` has `p'(β_y) a_y = a'_y` for every `y`. -/
def MapOver.IsoOver (F F' : MapOver X Y) : Prop :=
  ∃ β : F.functor ≅ F'.functor, F.IsoOverBy F' β

variable (F : MapOver X Y) (H : Y.Obj ⥤ X.Obj) (ε : H ⋙ F.functor ≅ 𝟭 _)

/-- The map `(H, b)` over `R_k` of a functor `H` with `ε : G H ≅ 𝟭`, where `(G, a)` is a map over
`R_k`: its bijections are `b_y := a_{H y}⁻¹ p'(ε_y)⁻¹`. -/
def MapOver.quasiInverse : MapOver Y X where
  functor := H
  iso := (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight ε.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ F.iso.symm

/-- `ε` makes `(G, a) (H, b)` isomorphic over `R_k` to the identity. -/
theorem MapOver.quasiInverse_comp_isoOverBy :
    ((F.quasiInverse H ε).comp F).IsoOverBy (MapOver.id _) ε := fun y => by
  simp [MapOver.quasiInverse, MapOver.comp, MapOver.id, ← Functor.map_comp]

/-- `(G, a) (H, b)` is isomorphic over `R_k` to the identity, by `ε`. -/
theorem MapOver.quasiInverse_comp_isoOver :
    ((F.quasiInverse H ε).comp F).IsoOver (MapOver.id _) :=
  ⟨ε, F.quasiInverse_comp_isoOverBy H ε⟩

/-- Every `η : H G ≅ 𝟭` with `G(η_x) = ε_{G x}` makes `(H, b) (G, a)` isomorphic over `R_k` to the
identity. -/
theorem MapOver.comp_quasiInverse_isoOverBy (η : F.functor ⋙ H ≅ 𝟭 _)
    (hη : ∀ x, F.functor.map (η.hom.app x) = ε.hom.app (F.functor.obj x)) :
    (F.comp (F.quasiInverse H ε)).IsoOverBy (MapOver.id _) η := by
  intro x
  have h := F.iso.inv.naturality (η.hom.app x)
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj, hη] at h
  simp only [MapOver.quasiInverse, MapOver.comp, MapOver.id, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.leftUnitor_inv_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Category.assoc, Functor.id_obj, Functor.comp_obj]
  rw [← h, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp

/-- `(H, b) (G, a)` is isomorphic over `R_k` to the identity, by any `η : H G ≅ 𝟭` with
`G(η_x) = ε_{G x}`. -/
theorem MapOver.comp_quasiInverse_isoOver (η : F.functor ⋙ H ≅ 𝟭 _)
    (hη : ∀ x, F.functor.map (η.hom.app x) = ε.hom.app (F.functor.obj x)) :
    (F.comp (F.quasiInverse H ε)).IsoOver (MapOver.id _) :=
  ⟨η, F.comp_quasiInverse_isoOverBy H ε η hη⟩

end MapsOver

/-! ## The union is an equivalence over `R_k` -/

section Equivalence

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection ℕ Ty}
  (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **The union is essentially surjective**: every object is the union of its cut. -/
instance : (unionFunctor (X := X) (σ := σ) h2 h3 h4).EssSurj where
  mem_essImage z := ⟨cut z h2 h3 h4, ⟨cutIso z h2 h3 h4⟩⟩

/-- **The union is an equivalence of groupoids.** -/
instance : (unionFunctor (X := X) (σ := σ) h2 h3 h4).IsEquivalence where

/-- **The union is an equivalence over `R_k`** (Paper I, Theorem 4.14), with the bijections
`(j, (v, r)) ↦ ((j, v), r)` on residuals (`unionIso`). It keeps weights and degrees
(`unionMap_keeps`). -/
theorem unionMap_isEquivalence : (unionMap (X := X) (σ := σ) h2 h3 h4).functor.IsEquivalence :=
  inferInstanceAs (unionFunctor h2 h3 h4).IsEquivalence

/-- **Cut**, as a functor: a morphism `f : z → z'` goes to the morphism of families whose union is
`f` read through the renamings of `z` and `z'`. -/
noncomputable def cutFunctor : (marked h2 σ (fam X)).Obj ⥤ (fam (int h2 σ X)).Obj where
  obj z := cut z h2 h3 h4
  map {z z'} f :=
    (unionFunctor h2 h3 h4).preimage ((cutIso z h2 h3 h4).hom ≫ f ≫ (cutIso z' h2 h3 h4).inv)
  map_id z := by simp
  map_comp f g := (unionFunctor h2 h3 h4).map_injective (by simp)

/-- The union of the cut is the identity, by the renamings `(D, u) ↦ u`. -/
noncomputable def cutUnionIso :
    cutFunctor (X := X) (σ := σ) h2 h3 h4 ⋙ unionFunctor h2 h3 h4 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun z => cutIso z h2 h3 h4) fun f => by simp [cutFunctor]

/-- The components of `cutUnionIso` are the renamings `(D, u) ↦ u` (`cutHom_renames`), whose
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

/-- The union of a component of `unionCutIso` is the renaming `(D, u) ↦ u`. -/
theorem map_unionCutIso_hom (F : (fam (int h2 σ X)).Obj) :
    (unionFunctor h2 h3 h4).map ((unionCutIso h2 h3 h4).hom.app F) =
      (cutUnionIso h2 h3 h4).hom.app ((unionFunctor h2 h3 h4).obj F) :=
  (unionFunctor h2 h3 h4).map_preimage _

/-- **The components of `unionCutIso` are renamings**: their morphisms of instances are
identities. -/
theorem unionCutIso_hom_app_g_heq (F : (fam (int h2 σ X)).Obj)
    (D : (unionMarked (fun j => (F.member j).toMarked) h2 h3 h4).links.ConnectedComponent) (u : D) :
    HEq ((((unionCutIso h2 h3 h4).hom.app F).map D).base.map u)
      (𝟙 ((unionMarked (fun j => (F.member j).toMarked) h2 h3 h4).y.member u.1)) :=
  Family.Hom.g_heq_of_eq (congrArg Marked.Hom.base (map_unionCutIso_hom h2 h3 h4 F)) ⟨D, u⟩

/-- **Cut as a map over `R_k`** (Paper I, Theorem 4.14), with the bijections on residuals that
make the renamings morphisms over `R_k`. -/
noncomputable def cutMap : MapOver (marked h2 σ (fam X)) (fam (int h2 σ X)) :=
  (unionMap h2 h3 h4).quasiInverse (cutFunctor h2 h3 h4) (cutUnionIso h2 h3 h4)

/-- The renamings `(D, u) ↦ u`, `cutUnionIso`, make the cut followed by the union isomorphic over
`R_k` to the identity. -/
theorem cutMap_comp_unionMap_by :
    ((cutMap (X := X) (σ := σ) h2 h3 h4).comp (unionMap h2 h3 h4)).IsoOverBy (MapOver.id _)
      (cutUnionIso h2 h3 h4) :=
  MapOver.quasiInverse_comp_isoOverBy _ _ _

/-- **The cut followed by the union is isomorphic over `R_k` to the identity**, by the renamings
`(D, u) ↦ u` (Paper I, Theorem 4.14; `cutMap_comp_unionMap_by`). -/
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

/-- **Cut's bijections on residuals are `(u, q) ↦ (D, (u, q))`** (Paper I, Theorem 4.14): Cut
gives an occurrence `(u, q)` of an object, outside its matching, the component `D` of `u`, and
read back in the object the occurrence it gives is `(u, q)`. -/
theorem cutMap_pos (z : K.Marked σ (fam X)) (r : Unmatched z.N) :
    ((cutMap h2 h3 h4).pos z r).1 = z.links.connectedComponentMk r.1.1 ∧
      cutInj z ((cutMap h2 h3 h4).pos z r).1 ((cutMap h2 h3 h4).pos z r).2.1 = r.1 := by
  have h : cutInj z ((cutMap h2 h3 h4).pos z r).1 ((cutMap h2 h3 h4).pos z r).2.1 = r.1 :=
    (posEquiv_cutBase z h2 h3 h4 _ _).symm.trans
      (congrArg
        (fun f : (marked h2 σ (fam X)).over.proj.obj z ⟶ (marked h2 σ (fam X)).over.proj.obj z =>
          (f.toEquiv r).1) (cutMap_comp_unionMap_by h2 h3 h4 z))
  refine ⟨?_, h⟩
  rw [← congrArg Sigma.fst h]
  exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1
    ((cutMap h2 h3 h4).pos z r).2.1.1.2).symm

/-- **One member** (Paper I, Theorem 4.14): an object of `E_σ(Fam(X))` is isomorphic to the union
of a family with one element exactly when its link graph is connected, that is, when its index
set is nonempty and connected by its matching. -/
theorem nonempty_iso_union_iff_connected (z : K.Marked σ (fam X)) :
    (∃ F : (fam (int h2 σ X)).Obj, Nonempty (Unique F.Index) ∧
        Nonempty ((unionFunctor h2 h3 h4).obj F ≅ z)) ↔ (z.y.linkGraph z.N).Connected := by
  constructor
  · rintro ⟨F, ⟨hF⟩, ⟨e⟩⟩
    let m : unionMarked (fun j => (F.member j).toMarked) h2 h3 h4 ⟶ z := e.hom
    have hc : ((unionFamily fun j => (F.member j).toMarked).linkGraph
        (unionN fun j => (F.member j).toMarked)).Connected := by
      have : Nonempty (unionFamily fun j => (F.member j).toMarked).Index :=
        ⟨⟨default, (F.member default).connected.nonempty.some⟩⟩
      refine ⟨fun u u' => ?_⟩
      obtain ⟨j, v⟩ := u
      obtain ⟨j', v'⟩ := u'
      obtain rfl : j = j' := Subsingleton.elim _ _
      let f : (F.member j).toMarked.y.linkGraph (F.member j).toMarked.N →g
          (unionFamily fun j => (F.member j).toMarked).linkGraph
            (unionN fun j => (F.member j).toMarked) :=
        ⟨fun v => ⟨j, v⟩, fun h => adj_union_of_adj _ h⟩
      exact ((F.member j).connected.preconnected v v').map f
    let f : (unionFamily fun j => (F.member j).toMarked).linkGraph
        (unionN fun j => (F.member j).toMarked) →g z.y.linkGraph z.N :=
      ⟨m.base.perm, fun h => Marked.adj_map m h⟩
    exact hc.map f m.base.perm.surjective
  · intro hc
    have := hc.preconnected.subsingleton_connectedComponent
    exact ⟨cut z h2 h3 h4,
      ⟨uniqueOfSubsingleton (α := z.links.ConnectedComponent)
        (z.links.connectedComponentMk hc.nonempty.some)⟩, ⟨cutIso z h2 h3 h4⟩⟩

end Equivalence

/-! ## Naturality in maps over `R_k` -/

section Naturality

universe y y'

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {X' : GroupoidOver.{u, v, w, w', y, y'} K}
  {σ : Selection ℕ Ty} (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) (F : MapOver X X')

/-- The identity of a family moves no occurrence. -/
theorem Family.posEquiv_id_apply {Y : GroupoidOver.{u, v, w, w', y, y'} K} (B : Family Y)
    (q : B.Pos) : Family.posEquiv (𝟙 B) q = q := by
  obtain ⟨v, r⟩ := q
  show (⟨v, (Y.over.proj.map (𝟙 (B.member v))).toEquiv r⟩ : B.Pos) = ⟨v, r⟩
  rw [Y.over.proj.map_id]
  rfl

variable {J : Type u} [Fintype J] [DecidableEq J] (Γ : J → K.Marked σ (fam X))

/-- The bijections of `Fam(G, a)` on the union act member by member. -/
theorem famMap_pos_unionInj (j : J) (q : (Γ j).y.Pos) :
    (famMap F).pos (unionFamily Γ) (unionInj Γ j q) =
      unionInj (fun j => markedMapObj h2 σ (famMap F) (Γ j)) j ((famMap F).pos (Γ j).y q) :=
  rfl

/-- The pairs of the image of the union are those of the union of the images. -/
theorem mem_unionN_markedMapObj_iff
    (t : Sym2 (unionFamily fun j => markedMapObj h2 σ (famMap F) (Γ j)).Pos) :
    t ∈ (markedMapObj h2 σ (famMap F) (unionMarked Γ h2 h3 h4)).N ↔
      t ∈ unionN fun j => markedMapObj h2 σ (famMap F) (Γ j) := by
  constructor
  · intro ht
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨j, t₀, ht₀, rfl⟩ := (mem_unionN Γ).1 ht'
    exact (mem_unionN _).2 ⟨j, Sym2.map ((famMap F).pos (Γ j).y) t₀,
      Finset.mem_map_of_mem _ ht₀, (Sym2.map_map t₀).trans
        (Sym2.map_map (g := (famMap F).pos (unionFamily Γ)) (f := unionInj Γ j) t₀).symm⟩
  · intro ht
    obtain ⟨j, t₀, ht₀, rfl⟩ := (mem_unionN _).1 ht
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_map.1 ht₀
    exact Finset.mem_map.2 ⟨Sym2.map (unionInj Γ j) t₁, (map_unionInj_mem_unionN Γ).2 ht₁,
      (Sym2.map_map t₁).trans (Sym2.map_map (f := (famMap F).pos (Γ j).y)
        (g := unionInj (fun j => markedMapObj h2 σ (famMap F) (Γ j)) j) t₁).symm⟩

/-- The marks of the image of the union are those of the union of the images. -/
theorem c_markedMapObj_union
    (t : Sym2 (unionFamily fun j => markedMapObj h2 σ (famMap F) (Γ j)).Pos) :
    (markedMapObj h2 σ (famMap F) (unionMarked Γ h2 h3 h4)).c t =
      unionC (fun j => markedMapObj h2 σ (famMap F) (Γ j)) t := by
  by_cases ht : t ∈ unionN fun j => markedMapObj h2 σ (famMap F) (Γ j)
  · obtain ⟨j, t₀, -, rfl⟩ := (mem_unionN _).1 ht
    have e : Sym2.map ((famMap F).pos (unionFamily Γ)).symm
        (Sym2.map (unionInj (fun j => markedMapObj h2 σ (famMap F) (Γ j)) j) t₀) =
          Sym2.map (unionInj Γ j) (Sym2.map ((famMap F).pos (Γ j).y).symm t₀) :=
      (Sym2.map_map t₀).trans
        (Sym2.map_map (g := unionInj Γ j) (f := ((famMap F).pos (Γ j).y).symm) t₀).symm
    exact (congrArg (unionC Γ) e).trans ((unionC_map Γ j _).trans
      (unionC_map (fun j => markedMapObj h2 σ (famMap F) (Γ j)) j t₀).symm)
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
  (congrArg (Sym2.map · t) (funext (Family.posEquiv_id_apply _))).trans (congrFun Sym2.map_id' t)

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
    fun _ => Marked.hom_ext <| Family.Hom.hext (Equiv.ext fun _ => rfl) fun _ =>
      heq_of_eq ((Category.comp_id _).trans (Category.id_comp _).symm)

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
    Subtype.ext <| Family.posEquiv_id_apply
      (unionFamily fun j => markedMapObj h2 σ (famMap F) (A.member j).toMarked)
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
    (((famMap (intMap F h2 σ)).comp (unionMap h2 h3 h4)).pos A r).1 =
      (((unionMap h2 h3 h4).comp (markedMap h2 σ (famMap F))).pos A r).1 :=
  rfl

end Naturality

end ContractionSystem

end Contraction
