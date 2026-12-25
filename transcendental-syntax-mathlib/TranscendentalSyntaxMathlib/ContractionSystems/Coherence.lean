import TranscendentalSyntaxMathlib.ContractionSystems.Multiplicities

/-!
# Coherence of staging

Paper I (Structure) at main 0e8f3800, Section 4: Proposition 4.27 (Coherence, `prop:coherence`,
STR-069), its isomorphisms over `R_k`, for every contraction system that satisfies (C1)-(C4) and
every groupoid `X` over `R_k`, and Theorem 4.34(3) (`thm:multiplicities`, STR-076) in part, for
multiplicities: that the composites of the equivalences of (1) and (2) are isomorphic over `R_k`.

* **The pairs of an expansion** (Definition 4.17(1)): a pair of `Expand(Γ)` is a pair of an
  instance `Γ_j` at its block, or a pair of `Γ` at the positions `((j, v), r)` of its residual
  positions `(j, (v, r))` (`mem_expandMarked_N_iff`, `expandOuterPos`), with the marks of `Γ_j`
  or `m(λ) + c(λ)` (`expandMarked_c_blockPos`, `expandMarked_c_outer`); the positions keep their
  types (`typ_expandOuterPos`, `pairTypes_expandOuterPos`), and no position of a family of
  executions of `σ` has a type required by `σ` (`isFree_pairTypes_int`).
* **The associator** (`expandAssocIso`): for selections `σ₁`, `σ₂` and `σ₃`, the composites
  `Expand_{σ₁σ₂, σ₃} ∘ Int_{σ₃}(Expand_{σ₁, σ₂})` (`expandAssocLeft`) and
  `Expand_{σ₁, σ₂σ₃} ∘ Expand^{Int_{σ₁}(X)}_{σ₂, σ₃}` (`expandAssocRight`), the second read into
  `Int_{(σ₁σ₂)σ₃}(X)` through `σ₁(σ₂σ₃) = (σ₁σ₂)σ₃` (`expandTo`), are isomorphic over `R_k`
  (`expandAssoc_isoOverBy`, `expandAssoc_isoOver`) by the natural isomorphism that renames each
  instance `(j, (v, u))` of the first image to `((j, v), u)`, with identity morphisms
  (`expandAssocIso_renames`). On residuals the composites send `(j, (v, (u, r)))` to
  `((j, (v, u)), r)` and to `(((j, v), u), r)` (`expandAssocLeft_pos`, `expandAssocRight_pos`).
  The marks agree, as a pair of the last stage has no type required by `σ₁`
  (`expandAssoc_map_c`).
* **The units** (`expandUnitLeftIso`, `expandUnitRightIso`): `Expand_{(0, ∅), σ} ∘ Int_σ(ι_X)`
  and `Expand_{σ, (0, ∅)} ∘ ι_{Int_σ(X)}` (`expandUnitLeft`, `expandUnitRight`), read into
  `Int_σ(X)` through `(0, ∅) σ = σ = σ (0, ∅)`, are isomorphic over `R_k` to the identity of
  `Int_σ(X)` (`expandUnitLeft_isoOverBy`, `expandUnitRight_isoOverBy`) by the renamings
  `(u, 1) ↦ u` and `(1, u) ↦ u`, with identity morphisms (`expandUnitLeftIso_renames`,
  `expandUnitRightIso_renames`), with the bijections `(u, r) ↦ ((u, 1), r)` and
  `(u, r) ↦ ((1, u), r)` on residuals (`expandUnitLeft_pos`, `expandUnitRight_pos`).
  `expand_coherence` collects the three isomorphisms.
* **Through equations of selections**: the composites are isomorphic over `R_k` also for
  expansions read into any selections equal to the products (`expandTo_assoc`,
  `expandTo_unitLeft`, `expandTo_unitRight`), as relabellings compose (`intRelabel_comp`,
  `expandTo_comp_intRelabel`); for the selections `(m, R)` of multiplicities this gives
  Theorem 4.34(3) in part: that the composites are isomorphic over `R_k` (`expandMult_assoc`,
  `expandMult_unitLeft`, `expandMult_unitRight`, `expandMult_coherence`).

Lean reads the text as for Theorems 4.18 and 4.34. The index set `{1}` of a lone instance is
`PUnit`. The products of selections are associative and unital up to equality, not
definitionally, so the second composite and the units are read through those equations by
`intRelabel`, the identity on families, matchings, marks, residuals and morphisms. By hand are
the rest of the proposition: that the executions form a pseudo-action, whose coherence
conditions say that any two composites of these isomorphisms between the same two maps, for four
stages or with the units, are equal, and the form for programmes, through the maps of
Theorem 4.24; and in Theorem 4.34(3) the renamings and the pseudo-action.
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

open IndexedFamily (union blockPos unionPairs unionMarks)

attribute [local instance] GroupoidOver.decEqPositions

/-! ## The pairs of an expansion -/

section ExpandData

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {σ σ' : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- The position `((j, v), r)` of the expansion at the residual position `(j, (v, r))`. -/
abbrev expandOuterPos (z : K.Marked σ' (fam (int h2 σ X)))
    (r : ((fam (int h2 σ X)).over.proj.obj z.y).S) :
    (unionFamily fun j => (z.y.member j).toMarked).Pos :=
  blockPos X.positionsFunctor (fun j => (z.y.member j).toMarked.y) r.1 r.2.1

/-- **Definition 4.17(1)**: the pairs of `Expand(Γ)` are the pairs of the instances `Γ_j`, at
their blocks, and the pairs of `Γ`, at the positions of the expansion. -/
theorem mem_expandMarked_N_iff (z : K.Marked σ' (fam (int h2 σ X)))
    {t : Sym2 ((fam X).over.proj.obj ((expandMarked h1 h2 h3 h4).functor.obj z).y).S} :
    t ∈ ((expandMarked h1 h2 h3 h4).functor.obj z).N ↔
      (∃ j, ∃ t₀ ∈ (z.y.member j).toMarked.N,
        Sym2.map (blockPos X.positionsFunctor (fun j => (z.y.member j).toMarked.y) j) t₀ = t) ∨
      ∃ t₀ ∈ z.N, Sym2.map (expandOuterPos h2 z) t₀ = t :=
  (Iff.of_eq (congrArg (fun N => t ∈ N) (expandMarked_N h1 h2 h3 h4 z))).trans <|
    Finset.mem_union.trans <| or_congr IndexedFamily.mem_unionPairs
      ⟨fun h => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 h
        obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ha
        refine ⟨t₀, ht₀, ?_⟩
        show Sym2.map (expandOuterPos h2 z) t₀ =
          Sym2.map Subtype.val (Sym2.map ((unionMap h2 h3 h4).pos z.y) t₀)
        exact (Sym2.map_map (g := Subtype.val) (f := ⇑((unionMap h2 h3 h4).pos z.y)) t₀).symm,
       fun h => by
        obtain ⟨t₀, ht₀, rfl⟩ := h
        refine Finset.mem_map.2 ⟨_, Finset.mem_map_of_mem _ ht₀, ?_⟩
        show Sym2.map Subtype.val (Sym2.map ((unionMap h2 h3 h4).pos z.y) t₀) =
          Sym2.map (expandOuterPos h2 z) t₀
        exact Sym2.map_map t₀⟩

/-- **Definition 4.17(1)**: a pair of an instance `Γ_j` keeps its marks in `Expand(Γ)`. -/
theorem expandMarked_c_blockPos (z : K.Marked σ' (fam (int h2 σ X))) (j : z.y.Index)
    {t₀ : Sym2 ((fam X).over.proj.obj (z.y.member j).toMarked.y).S}
    (ht₀ : t₀ ∈ (z.y.member j).toMarked.N) :
    ((expandMarked h1 h2 h3 h4).functor.obj z).c
        (Sym2.map (blockPos X.positionsFunctor (fun j => (z.y.member j).toMarked.y) j) t₀) =
      (z.y.member j).toMarked.c t₀ :=
  (expandMarked_c_of_mem h1 h2 h3 h4 z
    ((IndexedFamily.map_blockPos_mem_unionPairs_iff (S := X.positionsFunctor)
      (G := fun j => (z.y.member j).toMarked.y) (N := fun j => (z.y.member j).toMarked.N)).2
        ht₀)).trans
    (IndexedFamily.unionMarks_map_blockPos (S := X.positionsFunctor)
      (G := fun j => (z.y.member j).toMarked.y) (fun j => (z.y.member j).toMarked.c) j t₀)

/-- **Definition 4.17(1)**: a pair `λ` of `Γ` has the marks `m(λ) + c(λ)` in `Expand(Γ)`. -/
theorem expandMarked_c_outer (z : K.Marked σ' (fam (int h2 σ X)))
    {t₀ : Sym2 ((fam (int h2 σ X)).over.proj.obj z.y).S} (ht₀ : t₀ ∈ z.N) :
    ((expandMarked h1 h2 h3 h4).functor.obj z).c (Sym2.map (expandOuterPos h2 z) t₀) =
      σ.marks (K.pairTypes ((fam X).over.proj.obj ((expandMarked h1 h2 h3 h4).functor.obj z).y).C
        (Sym2.map (expandOuterPos h2 z) t₀)) + z.c t₀ := by
  have h := expandMarked_c_map_val h1 h2 h3 h4 z (t' := Sym2.map ((unionMap h2 h3 h4).pos z.y) t₀)
    (Finset.mem_map_of_mem _ ht₀)
  have e : Sym2.map Subtype.val (Sym2.map ((unionMap h2 h3 h4).pos z.y) t₀) =
      Sym2.map (expandOuterPos h2 z) t₀ :=
    Sym2.map_map t₀
  have e' : (markedMapObj h2 σ' (unionMap h2 h3 h4) z).c
      (Sym2.map ((unionMap h2 h3 h4).pos z.y) t₀) = z.c t₀ := by
    show z.c (Sym2.map ((unionMap h2 h3 h4).pos z.y).symm
      (Sym2.map ((unionMap h2 h3 h4).pos z.y) t₀)) = z.c t₀
    rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id]
  exact (congrArg ((expandMarked h1 h2 h3 h4).functor.obj z).c e.symm).trans
    (h.trans (congrArg₂ (· + ·)
      (congrArg (fun t => σ.marks (K.pairTypes
        ((fam X).over.proj.obj ((expandMarked h1 h2 h3 h4).functor.obj z).y).C t)) e) e'))

/-- The position `((j, v), r)` of the expansion has the type of the residual position
`(j, (v, r))`. -/
theorem typ_expandOuterPos (z : K.Marked σ' (fam (int h2 σ X)))
    (r : ((fam (int h2 σ X)).over.proj.obj z.y).S) :
    K.typ ((fam X).over.proj.obj ((expandMarked h1 h2 h3 h4).functor.obj z).y).C
        (expandOuterPos h2 z r) =
      K.typ ((fam (int h2 σ X)).over.proj.obj z.y).C r := by
  have hb : K.typ ((fam X).over.proj.obj ((expandMarked h1 h2 h3 h4).functor.obj z).y).C
      (expandOuterPos h2 z r) =
        K.typ ((fam X).over.proj.obj (z.y.member r.1).toMarked.y).C r.2.1 :=
    typ_blockPos (G := fun j => (z.y.member j).toMarked.y) r.1 r.2.1
  have hr : K.typ (z.y.member r.1).toMarked.res r.2 =
      K.typ ((fam X).over.proj.obj (z.y.member r.1).toMarked.y).C r.2.1 :=
    congrFun (Marked.typ_res h1 (z.y.member r.1).toMarked) r.2
  have hp : K.typ ((fam (int h2 σ X)).over.proj.obj z.y).C r =
      K.typ (z.y.member r.1).toMarked.res r.2 :=
    typ_prod (fun j => ((int h2 σ X).over.proj.obj (z.y.member j)).C) r
  exact hb.trans (hr.symm.trans hp.symm)

/-- The pairs of positions of `Γ` keep their types at the positions of the expansion. -/
theorem pairTypes_expandOuterPos (z : K.Marked σ' (fam (int h2 σ X)))
    (t : Sym2 ((fam (int h2 σ X)).over.proj.obj z.y).S) :
    K.pairTypes ((fam X).over.proj.obj ((expandMarked h1 h2 h3 h4).functor.obj z).y).C
        (Sym2.map (expandOuterPos h2 z) t) =
      K.pairTypes ((fam (int h2 σ X)).over.proj.obj z.y).C t :=
  (Sym2.map_map t).trans
    (congrArg (fun f => Sym2.map f t) (funext fun r => typ_expandOuterPos h1 h2 h3 h4 z r))

include h1 in
/-- A pair of positions of a family of executions of `σ` has no type required by `σ`. -/
theorem isFree_pairTypes_int (A : Family (int h2 σ X))
    (t : Sym2 ((fam (int h2 σ X)).over.proj.obj A).S) :
    IsFree σ.required (K.pairTypes ((fam (int h2 σ X)).over.proj.obj A).C t) := by
  intro a ha hq
  obtain ⟨r, -, rfl⟩ := Sym2.mem_map.1 ha
  have hp : K.typ ((fam (int h2 σ X)).over.proj.obj A).C r =
      K.typ (A.member r.1).toMarked.res r.2 :=
    typ_prod (fun j => ((int h2 σ X).over.proj.obj (A.member j)).C) r
  have hr : K.typ (A.member r.1).toMarked.res r.2 =
      K.typ ((fam X).over.proj.obj (A.member r.1).toMarked.y).C r.2.1 :=
    congrFun (Marked.typ_res h1 (A.member r.1).toMarked) r.2
  obtain ⟨t₀, ht₀, hr₀⟩ := (A.member r.1).toMarked.complete _ ((hp.trans hr) ▸ hq)
  exact r.2.2 t₀ ht₀ hr₀

end ExpandData

/-! ## The associator -/

section Assoc

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {σ₁ σ₂ σ₃ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- The first composite `Expand_{σ₁σ₂, σ₃} ∘ Int_{σ₃}(Expand_{σ₁, σ₂})`. -/
noncomputable def expandAssocLeft :
    MapOver (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))) (int h2 (σ₁ * σ₂ * σ₃) X) :=
  (intMap (expand h1 h2 h3 h4 (σ := σ₁) (σ' := σ₂) (X := X)) h2 σ₃).comp (expand h1 h2 h3 h4)

/-- The second composite `Expand_{σ₁, σ₂σ₃} ∘ Expand^{Int_{σ₁}(X)}_{σ₂, σ₃}`, read into
`Int_{(σ₁σ₂)σ₃}(X)`. -/
noncomputable def expandAssocRight :
    MapOver (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))) (int h2 (σ₁ * σ₂ * σ₃) X) :=
  (expand h1 h2 h3 h4 (σ := σ₂) (σ' := σ₃) (X := int h2 σ₁ X)).comp
    (expandTo h1 h2 h3 h4 (σ := σ₁) (σ' := σ₂ * σ₃) (_root_.mul_assoc σ₁ σ₂ σ₃).symm)

/-- On residuals, the first composite sends `(j, (v, (u, r)))` to `((j, (v, u)), r)`. -/
theorem expandAssocLeft_pos (Γ : (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))).Obj)
    (r : Unmatched Γ.toMarked.N) :
    ((expandAssocLeft h1 h2 h3 h4).pos Γ r).1 =
      ⟨⟨r.1.1, ⟨r.1.2.1.1, r.1.2.1.2.1.1⟩⟩, r.1.2.1.2.1.2⟩ :=
  rfl

/-- On residuals, the second composite sends `(j, (v, (u, r)))` to `(((j, v), u), r)`. -/
theorem expandAssocRight_pos (Γ : (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))).Obj)
    (r : Unmatched Γ.toMarked.N) :
    ((expandAssocRight h1 h2 h3 h4).pos Γ r).1 =
      ⟨⟨⟨r.1.1, r.1.2.1.1⟩, r.1.2.1.2.1.1⟩, r.1.2.1.2.1.2⟩ :=
  rfl

variable (Γ : (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))).Obj)

/-- The first stage of the first composite. -/
noncomputable abbrev expandAssocLeftInner : K.Marked σ₃ (fam (int h2 (σ₁ * σ₂) X)) :=
  markedMapObj h2 σ₃ (famMap (expand h1 h2 h3 h4 (σ := σ₁) (σ' := σ₂) (X := X))) Γ.toMarked

/-- The first stage of the second composite. -/
noncomputable abbrev expandAssocRightInner : K.Marked (σ₂ * σ₃) (fam (int h2 σ₁ X)) :=
  (expandMarked h1 h2 h3 h4 (σ := σ₂) (σ' := σ₃) (X := int h2 σ₁ X)).functor.obj Γ.toMarked

/-- The image of `Γ` under the first composite. -/
noncomputable abbrev expandAssocLeftMarked : K.Marked (σ₁ * σ₂ * σ₃) (fam X) :=
  (expandMarked h1 h2 h3 h4 (σ := σ₁ * σ₂) (σ' := σ₃) (X := X)).functor.obj
    (expandAssocLeftInner h1 h2 h3 h4 Γ)

/-- The image of `Γ` under the second composite, before it is read into `Int_{(σ₁σ₂)σ₃}(X)`. -/
noncomputable abbrev expandAssocRightMarked : K.Marked (σ₁ * (σ₂ * σ₃)) (fam X) :=
  (expandMarked h1 h2 h3 h4 (σ := σ₁) (σ' := σ₂ * σ₃) (X := X)).functor.obj
    (expandAssocRightInner h1 h2 h3 h4 Γ)

/-- The renaming `(j, (v, u)) ↦ ((j, v), u)` of the instances, with identity morphisms. -/
noncomputable def expandAssocBase :
    (expandAssocLeftMarked h1 h2 h3 h4 Γ).y ⟶ (expandAssocRightMarked h1 h2 h3 h4 Γ).y :=
  IndexedFamily.Hom.mk
    (Equiv.sigmaAssoc fun j v =>
      ((Γ.toMarked.y.member j).toMarked.y.member v).toMarked.y.Index).symm
    fun _ => 𝟙 _

/-- The renaming `((j, (v, u)), r) ↦ (((j, v), u), r)` of positions. -/
def expandAssocEquiv : ((fam X).over.proj.obj (expandAssocLeftMarked h1 h2 h3 h4 Γ).y).S ≃
    ((fam X).over.proj.obj (expandAssocRightMarked h1 h2 h3 h4 Γ).y).S where
  toFun r := ⟨⟨⟨r.1.1, r.1.2.1⟩, r.1.2.2⟩, r.2⟩
  invFun r := ⟨⟨r.1.1.1, ⟨r.1.1.2, r.1.2⟩⟩, r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection of positions of the renaming is `((j, (v, u)), r) ↦ (((j, v), u), r)`. -/
theorem posEquiv_expandAssocBase :
    Family.posEquiv (expandAssocBase h1 h2 h3 h4 Γ) = expandAssocEquiv h1 h2 h3 h4 Γ :=
  Equiv.ext fun r => Sigma.ext rfl (heq_of_eq (by
    show X.positionsFunctor.map (𝟙 ((expandAssocLeftMarked h1 h2 h3 h4 Γ).y.member r.1)) r.2 =
      r.2
    exact Functor.map_id_apply X.positionsFunctor _ r.2))

/-- The renaming carries the pairs of the first image onto those of the second. -/
theorem expandAssoc_map_N :
    (expandAssocLeftMarked h1 h2 h3 h4 Γ).N.map
        (sym2Equiv (expandAssocEquiv h1 h2 h3 h4 Γ)).toEmbedding =
      (expandAssocRightMarked h1 h2 h3 h4 Γ).N := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ht
    rcases (mem_expandMarked_N_iff h1 h2 h3 h4 _).1 ha with ⟨j, t₀, ht₀, rfl⟩ | ⟨t₀, ht₀, rfl⟩
    · rcases (mem_expandMarked_N_iff h1 h2 h3 h4 _).1 ht₀ with ⟨v, t₁, ht₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩
      · refine (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inl ⟨⟨j, v⟩, t₁, ht₁, ?_⟩)
        induction t₁ using Sym2.inductionOn
        rfl
      · refine (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inr ⟨_,
          (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inl ⟨j, t₁, ht₁, rfl⟩), ?_⟩)
        induction t₁ using Sym2.inductionOn
        rfl
    · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_map.1 ht₀
      refine (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inr ⟨_,
        (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inr ⟨t₁, ht₁, rfl⟩), ?_⟩)
      induction t₁ using Sym2.inductionOn
      rfl
  · intro ht
    rcases (mem_expandMarked_N_iff h1 h2 h3 h4 _).1 ht with
      ⟨⟨j, v⟩, t₁, ht₁, rfl⟩ | ⟨t₀, ht₀, rfl⟩
    · refine Finset.mem_map.2 ⟨_, (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inl ⟨j, _,
        (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inl ⟨v, t₁, ht₁, rfl⟩), rfl⟩), ?_⟩
      induction t₁ using Sym2.inductionOn
      rfl
    · rcases (mem_expandMarked_N_iff h1 h2 h3 h4 _).1 ht₀ with ⟨j, t₁, ht₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩
      · refine Finset.mem_map.2 ⟨_, (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inl ⟨j, _,
          (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inr ⟨t₁, ht₁, rfl⟩), rfl⟩), ?_⟩
        induction t₁ using Sym2.inductionOn
        rfl
      · refine Finset.mem_map.2 ⟨_, (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inr ⟨_,
          Finset.mem_map_of_mem _ ht₁, rfl⟩), ?_⟩
        induction t₁ using Sym2.inductionOn
        rfl

/-- The renaming keeps the marks: `c₁`, `m₁ + c₂`, and `(m₁ ⊕_{q₁} m₂) + c₃ = m₁ + m₂ + c₃`, as a
pair of the last stage has no type required by `σ₁`. -/
theorem expandAssoc_map_c
    (t : Sym2 ((fam X).over.proj.obj (expandAssocLeftMarked h1 h2 h3 h4 Γ).y).S) :
    (expandAssocRightMarked h1 h2 h3 h4 Γ).c (Sym2.map (expandAssocEquiv h1 h2 h3 h4 Γ) t) =
      (expandAssocLeftMarked h1 h2 h3 h4 Γ).c t := by
  by_cases ht : t ∈ (expandAssocLeftMarked h1 h2 h3 h4 Γ).N
  · rcases (mem_expandMarked_N_iff h1 h2 h3 h4 _).1 ht with ⟨j, t₀, ht₀, rfl⟩ | ⟨t₀, ht₀, rfl⟩
    · rcases (mem_expandMarked_N_iff h1 h2 h3 h4 _).1 ht₀ with ⟨v, t₁, ht₁, rfl⟩ | ⟨t₁, ht₁, rfl⟩
      · refine (congrArg (expandAssocRightMarked h1 h2 h3 h4 Γ).c ?_).trans
          ((expandMarked_c_blockPos h1 h2 h3 h4 (expandAssocRightInner h1 h2 h3 h4 Γ) ⟨j, v⟩
            ht₁).trans ((expandMarked_c_blockPos h1 h2 h3 h4 _ v ht₁).symm.trans
              (expandMarked_c_blockPos h1 h2 h3 h4 (expandAssocLeftInner h1 h2 h3 h4 Γ) j
                ht₀).symm))
        induction t₁ using Sym2.inductionOn
        rfl
      · have hR := (mem_expandMarked_N_iff h1 h2 h3 h4 Γ.toMarked).2 (Or.inl ⟨j, t₁, ht₁, rfl⟩)
        refine (congrArg (expandAssocRightMarked h1 h2 h3 h4 Γ).c ?_).trans
          ((expandMarked_c_outer h1 h2 h3 h4 (expandAssocRightInner h1 h2 h3 h4 Γ) hR).trans ?_)
        · induction t₁ using Sym2.inductionOn
          rfl
        · refine Eq.trans ?_ ((expandMarked_c_outer h1 h2 h3 h4 _ ht₁).symm.trans
            (expandMarked_c_blockPos h1 h2 h3 h4 (expandAssocLeftInner h1 h2 h3 h4 Γ) j
              ht₀).symm)
          exact congrArg₂ (· + ·) (congrArg σ₁.marks
            (((pairTypes_expandOuterPos h1 h2 h3 h4 (expandAssocRightInner h1 h2 h3 h4 Γ)
              _).trans (pairTypes_map_blockPos (X := int h2 σ₁ X)
                (G := fun i => (Γ.toMarked.y.member i).toMarked.y) j t₁)).trans
              (pairTypes_expandOuterPos h1 h2 h3 h4 _ t₁).symm))
            (expandMarked_c_blockPos h1 h2 h3 h4 Γ.toMarked j ht₁)
    · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_map.1 ht₀
      have hR := (mem_expandMarked_N_iff h1 h2 h3 h4 Γ.toMarked).2 (Or.inr ⟨t₁, ht₁, rfl⟩)
      have pM := pairTypes_expandOuterPos h1 h2 h3 h4 Γ.toMarked t₁
      have hfree : IsFree σ₁.required
          (K.pairTypes ((fam (int h2 σ₂ (int h2 σ₁ X))).over.proj.obj Γ.toMarked.y).C t₁) :=
        pM ▸ isFree_pairTypes_int h1 h2 (expandAssocRightInner h1 h2 h3 h4 Γ).y _
      have pL := (pairTypes_expandOuterPos h1 h2 h3 h4 (expandAssocLeftInner h1 h2 h3 h4 Γ)
        _).trans (pairTypes_toEquiv ((famMap (expand h1 h2 h3 h4 (σ := σ₁) (σ' := σ₂)
          (X := X))).iso.hom.app Γ.toMarked.y) t₁)
      refine (congrArg (expandAssocRightMarked h1 h2 h3 h4 Γ).c ?_).trans
        ((expandMarked_c_outer h1 h2 h3 h4 (expandAssocRightInner h1 h2 h3 h4 Γ) hR).trans ?_)
      · induction t₁ using Sym2.inductionOn
        rfl
      · refine Eq.trans ?_
          (expandMarked_c_outer h1 h2 h3 h4 (expandAssocLeftInner h1 h2 h3 h4 Γ) ht₀).symm
        exact (congrArg₂ (· + ·)
            (congrArg σ₁.marks ((pairTypes_expandOuterPos h1 h2 h3 h4 _ _).trans pM))
            ((expandMarked_c_outer h1 h2 h3 h4 Γ.toMarked ht₁).trans
              (congrArg (· + Γ.toMarked.c t₁) (congrArg σ₂.marks pM)))).trans
          ((add_assoc _ _ _).symm.trans
            (congrArg₂ (· + ·)
              ((congrArg (σ₁.marks (K.pairTypes
                  ((fam (int h2 σ₂ (int h2 σ₁ X))).over.proj.obj Γ.toMarked.y).C t₁) + ·)
                  (Selection.freeMarks_of_isFree hfree).symm).trans
                (congrArg (σ₁ * σ₂).marks pL.symm))
              (congrArg Γ.toMarked.c ((sym2Equiv _).symm_apply_apply t₁)).symm))
  · have hR : Sym2.map (expandAssocEquiv h1 h2 h3 h4 Γ) t ∉
        (expandAssocRightMarked h1 h2 h3 h4 Γ).N := fun h => by
      obtain ⟨a, ha, he⟩ := Finset.mem_map.1
        ((Iff.of_eq (congrArg (fun N => Sym2.map (expandAssocEquiv h1 h2 h3 h4 Γ) t ∈ N)
          (expandAssoc_map_N h1 h2 h3 h4 Γ))).2 h)
      exact ht ((sym2Equiv (expandAssocEquiv h1 h2 h3 h4 Γ)).injective he ▸ ha)
    exact ((expandAssocRightMarked h1 h2 h3 h4 Γ).eq_zero _ hR).trans
      ((expandAssocLeftMarked h1 h2 h3 h4 Γ).eq_zero _ ht).symm

/-- The component at `Γ` of the associator, the renaming `(j, (v, u)) ↦ ((j, v), u)` with
identity morphisms of instances. -/
noncomputable def expandAssocHom :
    Marked.Hom ((expandAssocLeft h1 h2 h3 h4).functor.obj Γ).toMarked
      ((expandAssocRight h1 h2 h3 h4).functor.obj Γ).toMarked where
  base := expandAssocBase h1 h2 h3 h4 Γ
  map_N := (congrArg
    (fun e => (expandAssocLeftMarked h1 h2 h3 h4 Γ).N.map (sym2Equiv e).toEmbedding)
    (posEquiv_expandAssocBase h1 h2 h3 h4 Γ)).trans (expandAssoc_map_N h1 h2 h3 h4 Γ)
  map_c t := (congrArg (fun e => (expandAssocRightMarked h1 h2 h3 h4 Γ).c (Sym2.map e t))
    (congrArg DFunLike.coe (posEquiv_expandAssocBase h1 h2 h3 h4 Γ))).trans
      (expandAssoc_map_c h1 h2 h3 h4 Γ t)

variable (σ₁ σ₂ σ₃ X) in
/-- **The associator** (Paper I, Proposition 4.27): the natural isomorphism between the two
composites, by the renamings `(j, (v, u)) ↦ ((j, v), u)` with identity morphisms of
instances. -/
noncomputable def expandAssocIso : (expandAssocLeft h1 h2 h3 h4 (σ₁ := σ₁) (σ₂ := σ₂) (σ₃ := σ₃)
    (X := X)).functor ≅ (expandAssocRight h1 h2 h3 h4).functor :=
  NatIso.ofComponents
    (fun Γ => (Groupoid.isoEquivHom _ _).symm (expandAssocHom h1 h2 h3 h4 Γ))
    fun _ => Marked.hom_ext <| IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl) fun ⟨_, _, _⟩ =>
      (Category.comp_id _).trans ((Category.id_comp _).symm.trans (Category.comp_id _).symm)

/-- **Paper I, Proposition 4.27**: the component of the associator at `Γ` renames each instance
`(j, (v, u))` of the first image to `((j, v), u)`, with the identity morphism. -/
theorem expandAssocIso_renames (x : (expandAssocLeftMarked h1 h2 h3 h4 Γ).y.Index) :
    (Marked.Hom.base ((expandAssocIso h1 h2 h3 h4 σ₁ σ₂ σ₃ X).hom.app Γ)).perm x =
        ⟨⟨x.1, x.2.1⟩, x.2.2⟩ ∧
      (Marked.Hom.base ((expandAssocIso h1 h2 h3 h4 σ₁ σ₂ σ₃ X).hom.app Γ)).map x = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- **Paper I, Proposition 4.27**: the associator is an isomorphism over `R_k`: on residuals it
sends `((j, (v, u)), r)` to `(((j, v), u), r)`, where the second composite sends
`(j, (v, (u, r)))`. -/
theorem expandAssoc_isoOverBy : (expandAssocLeft h1 h2 h3 h4).IsoOverBy
    (expandAssocRight h1 h2 h3 h4) (expandAssocIso h1 h2 h3 h4 σ₁ σ₂ σ₃ X) := fun Γ =>
  ContractionSystem.hom_ext <| Equiv.ext fun ⟨⟨_, ⟨⟨_, ⟨⟨_, _⟩, _⟩⟩, _⟩⟩, _⟩ => Subtype.ext <|
    congrFun (congrArg DFunLike.coe (posEquiv_expandAssocBase h1 h2 h3 h4 Γ)) _

/-- **Paper I, Proposition 4.27**: the two composites are isomorphic over `R_k`. -/
theorem expandAssoc_isoOver :
    (expandAssocLeft h1 h2 h3 h4 (σ₁ := σ₁) (σ₂ := σ₂) (σ₃ := σ₃) (X := X)).IsoOver
      (expandAssocRight h1 h2 h3 h4) :=
  ⟨expandAssocIso h1 h2 h3 h4 σ₁ σ₂ σ₃ X, expandAssoc_isoOverBy h1 h2 h3 h4⟩

end Assoc

/-! ## The units -/

section Units

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {σ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- The composite `Expand_{(0, ∅), σ} ∘ Int_σ(ι_X)`, read into `Int_σ(X)`. -/
noncomputable def expandUnitLeft : MapOver (int h2 σ X) (int h2 σ X) :=
  (intMap (lone h2 h4.1 (inert_one X)) h2 σ).comp (expandTo h1 h2 h3 h4 (_root_.one_mul σ))

/-- The composite `Expand_{σ, (0, ∅)} ∘ ι_{Int_σ(X)}`, read into `Int_σ(X)`. -/
noncomputable def expandUnitRight : MapOver (int h2 σ X) (int h2 σ X) :=
  (lone h2 h4.1 (inert_one (int h2 σ X))).comp (expandTo h1 h2 h3 h4 (_root_.mul_one σ))

/-- On residuals, `Expand_{(0, ∅), σ} ∘ Int_σ(ι_X)` sends `(u, r)` to `((u, 1), r)`. -/
theorem expandUnitLeft_pos (e : (int h2 σ X).Obj) (r : Unmatched e.toMarked.N) :
    ((expandUnitLeft h1 h2 h3 h4).pos e r).1 = ⟨⟨r.1.1, PUnit.unit⟩, r.1.2⟩ :=
  rfl

/-- On residuals, `Expand_{σ, (0, ∅)} ∘ ι_{Int_σ(X)}` sends `(u, r)` to `((1, u), r)`. -/
theorem expandUnitRight_pos (e : (int h2 σ X).Obj) (r : Unmatched e.toMarked.N) :
    ((expandUnitRight h1 h2 h3 h4).pos e r).1 = ⟨⟨PUnit.unit, r.1.1⟩, r.1.2⟩ :=
  rfl

variable (e : (int h2 σ X).Obj)

/-- The first stage of `Expand_{(0, ∅), σ} ∘ Int_σ(ι_X)`: the instances of `e`, each as an
execution of one instance. -/
noncomputable abbrev expandUnitLeftInner : K.Marked σ (fam (int h2 1 X)) :=
  markedMapObj h2 σ (famMap (lone h2 h4.1 (inert_one X))) e.toMarked

/-- The image of `e` under `Expand_{(0, ∅), σ} ∘ Int_σ(ι_X)`, before it is read into
`Int_σ(X)`. -/
noncomputable abbrev expandUnitLeftMarked : K.Marked (1 * σ) (fam X) :=
  (expandMarked h1 h2 h3 h4 (σ := 1) (σ' := σ) (X := X)).functor.obj
    (expandUnitLeftInner h2 h4 e)

/-- The image of `e` under `Expand_{σ, (0, ∅)} ∘ ι_{Int_σ(X)}`, before it is read into
`Int_σ(X)`. -/
noncomputable abbrev expandUnitRightMarked : K.Marked (σ * 1) (fam X) :=
  (expandMarked h1 h2 h3 h4 (σ := σ) (σ' := 1) (X := X)).functor.obj
    ((lone h2 h4.1 (inert_one (int h2 σ X))).functor.obj e).toMarked

/-- The renaming `(u, 1) ↦ u` of the instances, with identity morphisms. -/
noncomputable def expandUnitLeftBase : (expandUnitLeftMarked h1 h2 h3 h4 e).y ⟶ e.toMarked.y :=
  IndexedFamily.Hom.mk ⟨fun x => x.1, fun u => ⟨u, PUnit.unit⟩, fun _ => rfl, fun _ => rfl⟩
    fun _ => 𝟙 _

/-- The renaming `(1, u) ↦ u` of the instances, with identity morphisms. -/
noncomputable def expandUnitRightBase : (expandUnitRightMarked h1 h2 h3 h4 e).y ⟶ e.toMarked.y :=
  IndexedFamily.Hom.mk ⟨fun x => x.2, fun u => ⟨PUnit.unit, u⟩, fun _ => rfl, fun _ => rfl⟩
    fun _ => 𝟙 _

/-- The renaming `((u, 1), r) ↦ (u, r)` of positions. -/
def expandUnitLeftEquiv : ((fam X).over.proj.obj (expandUnitLeftMarked h1 h2 h3 h4 e).y).S ≃
    ((fam X).over.proj.obj e.toMarked.y).S where
  toFun r := ⟨r.1.1, r.2⟩
  invFun r := ⟨⟨r.1, PUnit.unit⟩, r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The renaming `((1, u), r) ↦ (u, r)` of positions. -/
def expandUnitRightEquiv : ((fam X).over.proj.obj (expandUnitRightMarked h1 h2 h3 h4 e).y).S ≃
    ((fam X).over.proj.obj e.toMarked.y).S where
  toFun r := ⟨r.1.2, r.2⟩
  invFun r := ⟨⟨PUnit.unit, r.1⟩, r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection of positions of the renaming `(u, 1) ↦ u` is `((u, 1), r) ↦ (u, r)`. -/
theorem posEquiv_expandUnitLeftBase :
    Family.posEquiv (expandUnitLeftBase h1 h2 h3 h4 e) = expandUnitLeftEquiv h1 h2 h3 h4 e :=
  Equiv.ext fun r => Sigma.ext rfl (heq_of_eq (by
    show X.positionsFunctor.map (𝟙 ((expandUnitLeftMarked h1 h2 h3 h4 e).y.member r.1)) r.2 =
      r.2
    exact Functor.map_id_apply X.positionsFunctor _ r.2))

/-- The bijection of positions of the renaming `(1, u) ↦ u` is `((1, u), r) ↦ (u, r)`. -/
theorem posEquiv_expandUnitRightBase :
    Family.posEquiv (expandUnitRightBase h1 h2 h3 h4 e) = expandUnitRightEquiv h1 h2 h3 h4 e :=
  Equiv.ext fun r => Sigma.ext rfl (heq_of_eq (by
    show X.positionsFunctor.map (𝟙 ((expandUnitRightMarked h1 h2 h3 h4 e).y.member r.1)) r.2 =
      r.2
    exact Functor.map_id_apply X.positionsFunctor _ r.2))

/-- The renaming `(u, 1) ↦ u` carries the pairs of the image onto those of `e`: the lone
instances have no pairs. -/
theorem expandUnitLeft_map_N :
    (expandUnitLeftMarked h1 h2 h3 h4 e).N.map
        (sym2Equiv (expandUnitLeftEquiv h1 h2 h3 h4 e)).toEmbedding =
      e.toMarked.N := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ht
    rcases (mem_expandMarked_N_iff h1 h2 h3 h4 _).1 ha with ⟨_, t₀, ht₀, -⟩ | ⟨t₀, ht₀, rfl⟩
    · exact absurd ht₀ (Finset.notMem_empty t₀)
    · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_map.1 ht₀
      refine (Iff.of_eq (congrArg (· ∈ e.toMarked.N) ?_)).2 ht₁
      induction t₁ using Sym2.inductionOn
      rfl
  · intro ht
    refine Finset.mem_map.2 ⟨_, (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inr ⟨_,
      Finset.mem_map_of_mem _ ht, rfl⟩), ?_⟩
    induction t using Sym2.inductionOn
    rfl

/-- The renaming `(1, u) ↦ u` carries the pairs of the image onto those of `e`: the lone
execution has no pairs. -/
theorem expandUnitRight_map_N :
    (expandUnitRightMarked h1 h2 h3 h4 e).N.map
        (sym2Equiv (expandUnitRightEquiv h1 h2 h3 h4 e)).toEmbedding =
      e.toMarked.N := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ht
    rcases (mem_expandMarked_N_iff h1 h2 h3 h4 _).1 ha with ⟨_, t₀, ht₀, rfl⟩ | ⟨t₀, ht₀, -⟩
    · refine (Iff.of_eq (congrArg (· ∈ e.toMarked.N) ?_)).2 ht₀
      induction t₀ using Sym2.inductionOn
      rfl
    · exact absurd ht₀ (Finset.notMem_empty t₀)
  · intro ht
    refine Finset.mem_map.2 ⟨_, (mem_expandMarked_N_iff h1 h2 h3 h4 _).2 (Or.inl ⟨PUnit.unit, t,
      ht, rfl⟩), ?_⟩
    induction t using Sym2.inductionOn
    rfl

/-- The renaming `(u, 1) ↦ u` keeps the marks: `0 + d = d`. -/
theorem expandUnitLeft_map_c
    (t : Sym2 ((fam X).over.proj.obj (expandUnitLeftMarked h1 h2 h3 h4 e).y).S) :
    e.toMarked.c (Sym2.map (expandUnitLeftEquiv h1 h2 h3 h4 e) t) =
      (expandUnitLeftMarked h1 h2 h3 h4 e).c t := by
  by_cases ht : t ∈ (expandUnitLeftMarked h1 h2 h3 h4 e).N
  · rcases (mem_expandMarked_N_iff h1 h2 h3 h4 _).1 ht with ⟨_, t₀, ht₀, -⟩ | ⟨t₀, ht₀, rfl⟩
    · exact absurd ht₀ (Finset.notMem_empty t₀)
    · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_map.1 ht₀
      refine (congrArg e.toMarked.c (?_ : _ = t₁)).trans (Eq.trans ?_
        (expandMarked_c_outer h1 h2 h3 h4 (expandUnitLeftInner h2 h4 e) ht₀).symm)
      · induction t₁ using Sym2.inductionOn
        rfl
      · exact (congrArg e.toMarked.c ((sym2Equiv ((famMap (lone h2 h4.1 (inert_one X))).pos
          e.toMarked.y)).symm_apply_apply t₁)).symm.trans ((Nat.zero_add _).symm.trans
            (congrArg (· + _) (congrFun Selection.one_marks _).symm))
  · have hR : Sym2.map (expandUnitLeftEquiv h1 h2 h3 h4 e) t ∉ e.toMarked.N := fun h => by
      obtain ⟨a, ha, he⟩ := Finset.mem_map.1
        ((Iff.of_eq (congrArg (fun N => Sym2.map (expandUnitLeftEquiv h1 h2 h3 h4 e) t ∈ N)
          (expandUnitLeft_map_N h1 h2 h3 h4 e))).2 h)
      exact ht ((sym2Equiv (expandUnitLeftEquiv h1 h2 h3 h4 e)).injective he ▸ ha)
    exact (e.toMarked.eq_zero _ hR).trans ((expandUnitLeftMarked h1 h2 h3 h4 e).eq_zero _ ht).symm

/-- The renaming `(1, u) ↦ u` keeps the marks. -/
theorem expandUnitRight_map_c
    (t : Sym2 ((fam X).over.proj.obj (expandUnitRightMarked h1 h2 h3 h4 e).y).S) :
    e.toMarked.c (Sym2.map (expandUnitRightEquiv h1 h2 h3 h4 e) t) =
      (expandUnitRightMarked h1 h2 h3 h4 e).c t := by
  by_cases ht : t ∈ (expandUnitRightMarked h1 h2 h3 h4 e).N
  · rcases (mem_expandMarked_N_iff h1 h2 h3 h4 _).1 ht with ⟨j, t₀, ht₀, rfl⟩ | ⟨t₀, ht₀, -⟩
    · refine (congrArg e.toMarked.c ?_).trans
        (expandMarked_c_blockPos h1 h2 h3 h4 _ j ht₀).symm
      induction t₀ using Sym2.inductionOn
      rfl
    · exact absurd ht₀ (Finset.notMem_empty t₀)
  · have hR : Sym2.map (expandUnitRightEquiv h1 h2 h3 h4 e) t ∉ e.toMarked.N := fun h => by
      obtain ⟨a, ha, he⟩ := Finset.mem_map.1
        ((Iff.of_eq (congrArg (fun N => Sym2.map (expandUnitRightEquiv h1 h2 h3 h4 e) t ∈ N)
          (expandUnitRight_map_N h1 h2 h3 h4 e))).2 h)
      exact ht ((sym2Equiv (expandUnitRightEquiv h1 h2 h3 h4 e)).injective he ▸ ha)
    exact (e.toMarked.eq_zero _ hR).trans
      ((expandUnitRightMarked h1 h2 h3 h4 e).eq_zero _ ht).symm

/-- The component at `e` of the left unit isomorphism, the renaming `(u, 1) ↦ u`. -/
noncomputable def expandUnitLeftHom :
    Marked.Hom ((expandUnitLeft h1 h2 h3 h4).functor.obj e).toMarked e.toMarked where
  base := expandUnitLeftBase h1 h2 h3 h4 e
  map_N := (congrArg
    (fun s => (expandUnitLeftMarked h1 h2 h3 h4 e).N.map (sym2Equiv s).toEmbedding)
    (posEquiv_expandUnitLeftBase h1 h2 h3 h4 e)).trans (expandUnitLeft_map_N h1 h2 h3 h4 e)
  map_c t := (congrArg (fun s => e.toMarked.c (Sym2.map s t))
    (congrArg DFunLike.coe (posEquiv_expandUnitLeftBase h1 h2 h3 h4 e))).trans
      (expandUnitLeft_map_c h1 h2 h3 h4 e t)

/-- The component at `e` of the right unit isomorphism, the renaming `(1, u) ↦ u`. -/
noncomputable def expandUnitRightHom :
    Marked.Hom ((expandUnitRight h1 h2 h3 h4).functor.obj e).toMarked e.toMarked where
  base := expandUnitRightBase h1 h2 h3 h4 e
  map_N := (congrArg
    (fun s => (expandUnitRightMarked h1 h2 h3 h4 e).N.map (sym2Equiv s).toEmbedding)
    (posEquiv_expandUnitRightBase h1 h2 h3 h4 e)).trans (expandUnitRight_map_N h1 h2 h3 h4 e)
  map_c t := (congrArg (fun s => e.toMarked.c (Sym2.map s t))
    (congrArg DFunLike.coe (posEquiv_expandUnitRightBase h1 h2 h3 h4 e))).trans
      (expandUnitRight_map_c h1 h2 h3 h4 e t)

variable (σ X) in
/-- **The left unit isomorphism** (Paper I, Proposition 4.27): from
`Expand_{(0, ∅), σ} ∘ Int_σ(ι_X)` to the identity, by the renamings `(u, 1) ↦ u` with identity
morphisms of instances. -/
noncomputable def expandUnitLeftIso :
    (expandUnitLeft h1 h2 h3 h4 (σ := σ) (X := X)).functor ≅
      (Contraction.MapOver.id (int h2 σ X).over).functor :=
  NatIso.ofComponents
    (fun e => (Groupoid.isoEquivHom _ _).symm (expandUnitLeftHom h1 h2 h3 h4 e))
    fun _ => Marked.hom_ext <| IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl) fun ⟨_, _⟩ =>
      (Category.comp_id _).trans ((Category.id_comp _).symm.trans (Category.comp_id _).symm)

variable (σ X) in
/-- **The right unit isomorphism** (Paper I, Proposition 4.27): from
`Expand_{σ, (0, ∅)} ∘ ι_{Int_σ(X)}` to the identity, by the renamings `(1, u) ↦ u` with identity
morphisms of instances. -/
noncomputable def expandUnitRightIso :
    (expandUnitRight h1 h2 h3 h4 (σ := σ) (X := X)).functor ≅
      (Contraction.MapOver.id (int h2 σ X).over).functor :=
  NatIso.ofComponents
    (fun e => (Groupoid.isoEquivHom _ _).symm (expandUnitRightHom h1 h2 h3 h4 e))
    fun _ => Marked.hom_ext <| IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl) fun ⟨_, _⟩ =>
      (Category.comp_id _).trans ((Category.id_comp _).symm.trans (Category.comp_id _).symm)

/-- **Paper I, Proposition 4.27**: the component at `e` of the left unit isomorphism renames each
instance `(u, 1)` to `u`, with the identity morphism. -/
theorem expandUnitLeftIso_renames (x : (expandUnitLeftMarked h1 h2 h3 h4 e).y.Index) :
    (Marked.Hom.base ((expandUnitLeftIso h1 h2 h3 h4 σ X).hom.app e)).perm x = x.1 ∧
      (Marked.Hom.base ((expandUnitLeftIso h1 h2 h3 h4 σ X).hom.app e)).map x = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- **Paper I, Proposition 4.27**: the component at `e` of the right unit isomorphism renames
each instance `(1, u)` to `u`, with the identity morphism. -/
theorem expandUnitRightIso_renames (x : (expandUnitRightMarked h1 h2 h3 h4 e).y.Index) :
    (Marked.Hom.base ((expandUnitRightIso h1 h2 h3 h4 σ X).hom.app e)).perm x = x.2 ∧
      (Marked.Hom.base ((expandUnitRightIso h1 h2 h3 h4 σ X).hom.app e)).map x = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- **Paper I, Proposition 4.27**: the left unit isomorphism is an isomorphism over `R_k`. -/
theorem expandUnitLeft_isoOverBy : (expandUnitLeft h1 h2 h3 h4).IsoOverBy (MapOver.id _)
    (expandUnitLeftIso h1 h2 h3 h4 σ X) := fun e =>
  ContractionSystem.hom_ext <| Equiv.ext fun ⟨⟨_, _⟩, _⟩ => Subtype.ext <|
    congrFun (congrArg DFunLike.coe (posEquiv_expandUnitLeftBase h1 h2 h3 h4 e)) _

/-- **Paper I, Proposition 4.27**: the right unit isomorphism is an isomorphism over `R_k`. -/
theorem expandUnitRight_isoOverBy : (expandUnitRight h1 h2 h3 h4).IsoOverBy (MapOver.id _)
    (expandUnitRightIso h1 h2 h3 h4 σ X) := fun e =>
  ContractionSystem.hom_ext <| Equiv.ext fun ⟨⟨_, _⟩, _⟩ => Subtype.ext <|
    congrFun (congrArg DFunLike.coe (posEquiv_expandUnitRightBase h1 h2 h3 h4 e)) _

/-- **Paper I, Proposition 4.27**: `Expand_{(0, ∅), σ} ∘ Int_σ(ι_X)` is isomorphic over `R_k` to
the identity. -/
theorem expandUnitLeft_isoOver :
    (expandUnitLeft h1 h2 h3 h4 (σ := σ) (X := X)).IsoOver (MapOver.id _) :=
  ⟨expandUnitLeftIso h1 h2 h3 h4 σ X, expandUnitLeft_isoOverBy h1 h2 h3 h4⟩

/-- **Paper I, Proposition 4.27**: `Expand_{σ, (0, ∅)} ∘ ι_{Int_σ(X)}` is isomorphic over `R_k`
to the identity. -/
theorem expandUnitRight_isoOver :
    (expandUnitRight h1 h2 h3 h4 (σ := σ) (X := X)).IsoOver (MapOver.id _) :=
  ⟨expandUnitRightIso h1 h2 h3 h4 σ X, expandUnitRight_isoOverBy h1 h2 h3 h4⟩

end Units

/-! ## Coherence -/

section Laws

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- **Paper I, Proposition 4.27 (Coherence)**, its isomorphisms: for selections `σ₁`, `σ₂`,
`σ₃` and `σ`, the composites `Expand_{σ₁σ₂, σ₃} ∘ Int_{σ₃}(Expand_{σ₁, σ₂})` and
`Expand_{σ₁, σ₂σ₃} ∘ Expand^{Int_{σ₁}(X)}_{σ₂, σ₃}` are isomorphic over `R_k`, and so are
`Expand_{(0, ∅), σ} ∘ Int_σ(ι_X)` and `Expand_{σ, (0, ∅)} ∘ ι_{Int_σ(X)}` to the identity (the
proof uses the renamings of instances `expandAssocIso`, `expandUnitLeftIso` and
`expandUnitRightIso`; the statement does not name the isomorphisms). -/
theorem expand_coherence (σ₁ σ₂ σ₃ σ : Selection ℕ Ty) :
    (expandAssocLeft h1 h2 h3 h4 (σ₁ := σ₁) (σ₂ := σ₂) (σ₃ := σ₃) (X := X)).IsoOver
        (expandAssocRight h1 h2 h3 h4) ∧
      (expandUnitLeft h1 h2 h3 h4 (σ := σ) (X := X)).IsoOver (MapOver.id _) ∧
      (expandUnitRight h1 h2 h3 h4 (σ := σ) (X := X)).IsoOver (MapOver.id _) :=
  ⟨expandAssoc_isoOver h1 h2 h3 h4, expandUnitLeft_isoOver h1 h2 h3 h4,
    expandUnitRight_isoOver h1 h2 h3 h4⟩

/-- Relabelling twice is relabelling once. -/
theorem intRelabel_comp {σ τ ρ : Selection ℕ Ty} (h : σ = τ) (h' : τ = ρ) :
    (intRelabel h2 h (X := X)).comp (intRelabel h2 h') = intRelabel h2 (h.trans h') := by
  subst h' h
  rw [intRelabel_rfl, MapOver.comp_id]

/-- Expansion read into `Int_τ(X)` and then relabelled is expansion read into the new
selection. -/
theorem expandTo_comp_intRelabel {σ σ' τ ρ : Selection ℕ Ty} (h : σ * σ' = τ) (h' : τ = ρ) :
    (expandTo h1 h2 h3 h4 h (X := X)).comp (intRelabel h2 h') =
      expandTo h1 h2 h3 h4 (h.trans h') := by
  rw [expandTo, expandTo, MapOver.comp_assoc, intRelabel_comp]

/-- The associativity of Proposition 4.27 for expansions read through any equations of
selections. -/
theorem expandTo_assoc {σ₁ σ₂ σ₃ τ₁₂ τ₂₃ τ : Selection ℕ Ty} (h₁₂ : σ₁ * σ₂ = τ₁₂)
    (h₂₃ : σ₂ * σ₃ = τ₂₃) (h : τ₁₂ * σ₃ = τ) (h' : σ₁ * τ₂₃ = τ) :
    ((intMap (expandTo h1 h2 h3 h4 h₁₂ (X := X)) h2 σ₃).comp (expandTo h1 h2 h3 h4 h)).IsoOver
      ((expandTo h1 h2 h3 h4 h₂₃ (X := int h2 σ₁ X)).comp (expandTo h1 h2 h3 h4 h')) := by
  subst h₁₂ h₂₃ h
  rw [expandTo_rfl, expandTo_rfl, expandTo_rfl]
  exact expandAssoc_isoOver h1 h2 h3 h4

/-- The left unit of Proposition 4.27 for `ι_X` and an expansion read through any equations of
selections. -/
theorem expandTo_unitLeft {σ τ₀ : Selection ℕ Ty} (h₀ : 1 = τ₀) (h : τ₀ * σ = σ) :
    ((intMap ((lone h2 h4.1 (inert_one X)).comp (intRelabel h2 h₀)) h2 σ).comp
      (expandTo h1 h2 h3 h4 h)).IsoOver (MapOver.id _) := by
  subst h₀
  rw [intRelabel_rfl, MapOver.comp_id]
  exact expandUnitLeft_isoOver h1 h2 h3 h4

/-- The right unit of Proposition 4.27 for `ι_{Int_σ(X)}` and an expansion read through any
equations of selections. -/
theorem expandTo_unitRight {σ τ₀ : Selection ℕ Ty} (h₀ : 1 = τ₀) (h : σ * τ₀ = σ) :
    (((lone h2 h4.1 (inert_one (int h2 σ X))).comp (intRelabel h2 h₀)).comp
      (expandTo h1 h2 h3 h4 h)).IsoOver (MapOver.id _) := by
  subst h₀
  rw [intRelabel_rfl, MapOver.comp_id]
  exact expandUnitRight_isoOver h1 h2 h3 h4

variable (R : Set Ty) (m m' m'' : Sym → ℕ)

/-- **Paper I, Theorem 4.34(3)**, associativity: for multiplicities `m`, `m'` and `m''`, the
composites `Expand_{m + m', m''} ∘ Int_{(m'', R)}(Expand_{m, m'})` and
`Expand_{m, m' + m''} ∘ Expand^{Int_{(m, R)}(X)}_{m', m''}`, the second read into
`Int_{((m + m') + m'', R)}(X)`, are isomorphic over `R_k` (the proof uses `expandAssocIso`; the
statement does not name the isomorphism). -/
theorem expandMult_assoc :
    ((intMap (expandMult h1 h2 h3 h4 R m m' (X := X)) h2 (K.multiplicitySelection R m'')).comp
        (expandMult h1 h2 h3 h4 R (m + m') m'')).IsoOver
      ((expandMult h1 h2 h3 h4 R m' m'' (X := int h2 (K.multiplicitySelection R m) X)).comp
        ((expandMult h1 h2 h3 h4 R m (m' + m'')).comp
          (intRelabel h2 (congrArg (K.multiplicitySelection R) (add_assoc m m' m'').symm)))) := by
  rw [expandMult, expandMult, expandMult, expandMult, expandTo_comp_intRelabel]
  exact expandTo_assoc h1 h2 h3 h4 _ _ _ _

/-- **Paper I, Theorem 4.34(3)**, the left unit: `Expand_{0, m} ∘ Int_{(m, R)}(ι_X)`, read into
`Int_{(m, R)}(X)`, is isomorphic over `R_k` to the identity (the proof uses
`expandUnitLeftIso`; the statement does not name the isomorphism). -/
theorem expandMult_unitLeft :
    ((intMap (loneMult h2 h4 R (X := X)) h2 (K.multiplicitySelection R m)).comp
      ((expandMult h1 h2 h3 h4 R 0 m).comp
        (intRelabel h2 (congrArg (K.multiplicitySelection R) (zero_add m))))).IsoOver
      (MapOver.id _) := by
  rw [expandMult, expandTo_comp_intRelabel]
  exact expandTo_unitLeft h1 h2 h3 h4 _ _

/-- **Paper I, Theorem 4.34(3)**, the right unit: `Expand_{m, 0} ∘ ι_{Int_{(m, R)}(X)}`, read into
`Int_{(m, R)}(X)`, is isomorphic over `R_k` to the identity (the proof uses
`expandUnitRightIso`; the statement does not name the isomorphism). -/
theorem expandMult_unitRight :
    ((loneMult h2 h4 R (X := int h2 (K.multiplicitySelection R m) X)).comp
      ((expandMult h1 h2 h3 h4 R m 0).comp
        (intRelabel h2 (congrArg (K.multiplicitySelection R) (add_zero m))))).IsoOver
      (MapOver.id _) := by
  rw [expandMult, expandTo_comp_intRelabel]
  exact expandTo_unitRight h1 h2 h3 h4 _ _

/-- **Paper I, Theorem 4.34(3)**, in part: the composites of the equivalences of (1) and (2) are
isomorphic over `R_k` (`expandMult_assoc`, `expandMult_unitLeft` and `expandMult_unitRight`). -/
theorem expandMult_coherence :
    ((intMap (expandMult h1 h2 h3 h4 R m m' (X := X)) h2 (K.multiplicitySelection R m'')).comp
        (expandMult h1 h2 h3 h4 R (m + m') m'')).IsoOver
      ((expandMult h1 h2 h3 h4 R m' m'' (X := int h2 (K.multiplicitySelection R m) X)).comp
        ((expandMult h1 h2 h3 h4 R m (m' + m'')).comp
          (intRelabel h2 (congrArg (K.multiplicitySelection R) (add_assoc m m' m'').symm)))) ∧
      ((intMap (loneMult h2 h4 R (X := X)) h2 (K.multiplicitySelection R m)).comp
        ((expandMult h1 h2 h3 h4 R 0 m).comp
          (intRelabel h2 (congrArg (K.multiplicitySelection R) (zero_add m))))).IsoOver
        (MapOver.id _) ∧
      ((loneMult h2 h4 R (X := int h2 (K.multiplicitySelection R m) X)).comp
        ((expandMult h1 h2 h3 h4 R m 0).comp
          (intRelabel h2 (congrArg (K.multiplicitySelection R) (add_zero m))))).IsoOver
        (MapOver.id _) :=
  ⟨expandMult_assoc h1 h2 h3 h4 R m m' m'', expandMult_unitLeft h1 h2 h3 h4 R m,
    expandMult_unitRight h1 h2 h3 h4 R m⟩

end Laws

end ContractionSystem

end Contraction
