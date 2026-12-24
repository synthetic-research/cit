import TranscendentalSyntaxMathlib.ContractionSystems.Families

/-!
# Families of executions

Paper I (Structure) at main 0e8f3800, Section 4.3, Theorem 4.14 (Families, `thm:families`): taking
the union of a family of executions is an equivalence over `R_k` from `Fam(Int_σ(X))` to
`E_σ(Fam(X))`.

* `unionMarked`: the union `((x_{j,v})_{(j, v)}, ⊔_j N_j, ⊔_j c_j)` of a family of objects
  `Γ_j = ((x_{j,v})_{v ∈ V_j}, N_j, c_j)` of `E_σ(Fam(X))`, with the pairs of `N_j` read through
  `(v, r) ↦ ((j, v), r)` (`unionN`) and the marks extended by zero (`unionC`); it is solvable, by
  Lemma 4.3 and (C2), with the residual `∏_j res(Γ_j)` transported along
  `(j, (v, r)) ↦ ((j, v), r)` (`contract_unionN`).
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

/-! ## Generalities -/

theorem map_equiv_eq_of_mem_iff {α β : Type*} (e : α ≃ β) {s : Finset α} {s' : Finset β}
    (h : ∀ a, e a ∈ s' ↔ a ∈ s) : s.map e.toEmbedding = s' := by
  ext b
  rw [Finset.mem_map_equiv, ← h, Equiv.apply_symm_apply]

theorem prodOpt_some {V : Type u} [Finite V] {T : V → Type u} (D : ∀ v, Conf (T v)) :
    K.prodOpt (fun v => some (D v)) = some (K.prod T D) := by
  rw [prodOpt]
  split
  · rfl
  · next hn => exact absurd (fun _ => rfl) hn

/-! ## The union of a family of marked matchings -/

section Union

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection Ty}
  {J : Type u} [Fintype J] (Γ : J → K.Marked σ (fam X))

/-- The family `(x_{j,v})_{(j, v)}` of the instances of a family of objects of `E_σ(Fam(X))`. -/
def unionFamily : Family X where
  V := Σ j, (Γ j).y.V
  x jv := (Γ jv.1).y.x jv.2

/-- The positions of the union are those of the members: `((j, v), r) ↦ (j, (v, r))`. -/
def unionPosEquiv : (unionFamily Γ).Pos ≃ Σ j, (Γ j).y.Pos :=
  Equiv.sigmaAssoc fun j v => (X.p.obj ((Γ j).y.x v)).S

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
  (typ_prod (fun v => (X.p.obj ((unionFamily Γ).x v)).C) (unionInj Γ j q)).trans
    (typ_prod (fun v => (X.p.obj ((Γ j).y.x v)).C) q).symm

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
  K.prod_sigma (S := fun jv : Σ j, (Γ j).y.V => (X.p.obj ((Γ jv.1).y.x jv.2)).S)
    fun jv => (X.p.obj ((Γ jv.1).y.x jv.2)).C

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
noncomputable def unionMarked : K.Marked σ (fam X) where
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

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection Ty}
  {J J' : Type u} [Fintype J] [Fintype J'] {Γ : J → K.Marked σ (fam X)}
  {Γ' : J' → K.Marked σ (fam X)}

/-- The morphism of families of the union of a family of morphisms `h_j = (φ_j, g^j)` over a
bijection `ψ`: `(j, v) ↦ (ψ j, φ_j v)`, with the morphisms `g^j_v`. -/
def unionFamilyHom (ψ : J ≃ J') (h : ∀ j, Γ j ⟶ Γ' (ψ j)) : unionFamily Γ ⟶ unionFamily Γ' where
  φ := Equiv.sigmaCongr ψ fun j => (h j).base.φ
  g jv := (h jv.1).base.g jv.2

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

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {σ : Selection Ty}
  (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **The union** as a functor from `Fam(Int_σ(X))` to `E_σ(Fam(X))`. -/
noncomputable def unionFunctor : (fam (int h2 σ X)).Obj ⥤ (marked h2 σ (fam X)).Obj where
  obj F := unionMarked (fun j => (F.x j).toMarked) h2 h3 h4
  map f := unionHom h2 h3 h4 f.φ fun j => f.g j
  map_id _ := Marked.hom_ext (Family.Hom.hext (Equiv.ext fun _ => rfl) fun _ => HEq.rfl)
  map_comp _ _ := Marked.hom_ext (Family.Hom.hext (Equiv.ext fun _ => rfl) fun _ => HEq.rfl)

/-- The bijections `(j, (v, r)) ↦ ((j, v), r)` on residuals, natural in families of executions. -/
noncomputable def unionIso :
    (fam (int h2 σ X)).p ≅ unionFunctor h2 h3 h4 ⋙ (marked h2 σ (fam X)).p :=
  NatIso.ofComponents (fun F => isoMk (unionResEquiv fun j => (F.x j).toMarked).symm rfl)
    fun _ => ContractionSystem.hom_ext (Equiv.ext fun _ => Subtype.ext rfl)

/-- **The union as a map over `R_k`** (Paper I, Theorem 4.14): `Fam(Int_σ(X)) → E_σ(Fam(X))`, with
the bijections `(j, (v, r)) ↦ ((j, v), r)` on residuals. -/
noncomputable def unionMap : MapOver (fam (int h2 σ X)) (marked h2 σ (fam X)) where
  G := unionFunctor h2 h3 h4
  a := unionIso h2 h3 h4

/-- **The union keeps weights and degrees**: they multiply and add over the same objects. -/
theorem unionMap_keeps : (unionMap (X := X) (σ := σ) h2 h3 h4).Keeps := fun F => by
  constructor
  · exact Fintype.prod_sigma fun jv : Σ j, (F.x j).toMarked.y.V =>
      X.weight ((F.x jv.1).toMarked.y.x jv.2)
  · exact Fintype.sum_sigma fun jv : Σ j, (F.x j).toMarked.y.V =>
      X.degree ((F.x jv.1).toMarked.y.x jv.2)

end Map

end ContractionSystem

end Contraction
