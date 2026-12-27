import TranscendentalSyntaxMathlib.Algebra.PolynomialMorphisms
import TranscendentalSyntaxMathlib.Algebra.PolynomialSubstitution
import TranscendentalSyntaxMathlib.ContractionSystems.ExecutionPolynomial

/-!
# Staging is substitution of polynomials

Paper I (Structure) at main 53df42cb, Section 5: Definition 5.14 (The expansion morphism,
`def:expansion-morphism`, STR-098) and Theorem 5.15 (Staging is substitution of polynomials,
`thm:substitution`, STR-099), in the form of the contraction systems of Section 4: for every
contraction system that satisfies (C1)–(C4), every three selections `σ`, `σ'` and `τ` with
`σ · σ' = τ`, and every groupoid `X` over `R_k`. Theorem 5.15 is the case `σ = (m, R)`,
`σ' = (m', R)` and `τ = (m + m', R)`, through `multiplicitySelection_add`
(`staging_is_substitution`); the statement for every three selections is `substitution_of_mul`.

* **The expansion of shapes** `ε = Expand ∘ Φ^{σ'}_{Sh_σ} : M_{σ,σ'} → Sh_τ`, expansion at the
  generic programme, a map over `R_k` (`expandShapes`). Its source `M_{σ,σ'} = P_{σ'}(Sh_σ)` is
  the groupoid of the shapes `(Γ, δ, ψ)` of the substitution `P_{σ'} ∘ P_σ` (Definition 5.6). It
  is an equivalence, by Theorem 5.11 at `Sh_σ` and Theorem 4.18(1) (Theorem 4.34(1) for
  multiplicities) (`expandShapes_isEquivalence`).
* **The expansion morphism** `ε_{σ,σ'} = (ε, ε̂, a^out) : P_{σ'} ∘ P_σ → P_τ` (Definition 5.14), a
  cartesian morphism of polynomials (Definition 5.8, `expansionMorphism`): `ε̂` sends the leaf
  `(v, u)` of `(Γ, δ, ψ)` to the instance `(v, u)` of `ε(Γ, δ, ψ)`, by the identity
  (`expansionLeaves`); the inputs of the two leaves are the same configuration
  (`expansion_input_eq`); and `a^out` is the natural isomorphism of the map `ε` over `R_k`.
* **`Θ_X : P_{σ'}(P_σ(X)) → P_τ(X)`** (Definition 5.14, `substExpand`): the inverse of the
  isomorphism of Lemma 5.7, followed by `(ε_{σ,σ'})_X` of Lemma 5.9. **Theorem 5.15(2)**: it
  keeps weights and degrees (`substExpand_keeps`); it is natural,
  `Θ_Y ∘ P_{σ'}(P_σ(G, a)) = P_τ(G, a) ∘ Θ_X` as maps over `R_k` for every map `(G, a) : X → Y`
  over `R_k` (`substExpand_naturality`); under the representations it is expansion,
  `Φ^τ_X ∘ Θ_X = Expand ∘ Φ^{σ'}_{Int_σ(X)} ∘ P_{σ'}(Φ^σ_X)` as maps over `R_k`
  (`substExpand_comp_polyExtToInt`); and so it is an equivalence, by two out of three
  (`substExpand_isEquivalence`).

The formula is checked as in the paper's appendix: both sides glue the same instances, objects,
pairs and marks. Merging two stages commutes with moving the pairs along a morphism of `R_k`
(`transport_mergeObj`), and so does the union of a family of marked objects, member by member
(`unionN_map`, `unionC_map`). Not stated in Lean: the links of the explicit description of
`ε(Γ, δ, ψ)` after Definition 5.14, with the marks `m_f + c'(λ)` of the free outer links; its
instances, labelled lists and action on morphisms are `expansionLeaves` and
`expansion_input_eq`. The paper's proof of the formula reads the links; `ε` is
`Expand ∘ Φ^{σ'}_{Sh_σ}` by definition, and the proof here does not need them.

Lean's induced functor of a cartesian morphism (`CartesianMorphism.induced`, Lemma 5.9) reads the
leaves through the inverse `α̂⁻¹` of its maps of fibres, which is built by choice
(`CartesianMorphism.leavesInv`), so it is not the identity by definition when `α̂` is the identity,
as `ε̂` is. The proof of the formula needs it to be: so this module adds the induced functor and
map read through any inverse `g` of `α̂` (`inducedBy`, `inducedMapBy`), proves that map equal to
Lean's (`inducedMap_eq_inducedMapBy`), and reads `Θ_X` through the identity (`substExpand_eq`).
Nothing of Lemma 5.9 changes.

Lean reads the text as for Theorem 5.11, with `R_k` in place of `R_c` and pairs and marks in place
of links and stage marks; in Theorem 5.15, `Expand` is `expandMult`. Lean's groupoids over `R_k`
are those of Section 4, with finite hom-sets, weights and degrees, so `Θ_X` keeps weights and
degrees for each of them. The naturality and the formula are equalities of maps over `R_k`,
functor and natural isomorphism; `ε_{σ,σ'}` is a value of `CartesianMorphism`; and `ε` and `Θ_X`
are equivalences of groupoids, functors that are full, faithful and essentially surjective
(`Functor.IsEquivalence`). The closing sentence of the theorem, `P_{m',R} ∘ P_{m,R} ≃ P_{m+m',R}`
by a cartesian morphism whose functor on shapes is an equivalence, is (1). By hand remain the
theorem for the groupoids of Definition 5.2 whose hom-sets are not all finite, and its stellar
form, through Lemma 4.12 (The stellar reading).

The package declarations used are those of `Algebra/GroupoidPolynomials.lean`,
`Algebra/PolynomialExtensions.lean`, `Algebra/PolynomialSubstitution.lean`,
`Algebra/PolynomialMorphisms.lean`, `Algebra/GroupoidsOver.lean`, `Algebra/IndexedFamilies.lean`,
`Algebra/FamilyComponents.lean` and `Algebra/Selections.lean`; those of
`ContractionSystems/PartialSystems.lean`, `ContractionSystems/MarkedMatchings.lean`,
`ContractionSystems/Families.lean`, `ContractionSystems/FamiliesOfExecutions.lean`,
`ContractionSystems/StagingOneConfiguration.lean` and `ContractionSystems/ExecutionPolynomial.lean`;
`expand` (`ContractionSystems/TwoStages.lean`); `Execution.ext` and `MapOver.ext_pos`
(`ContractionSystems/MapsAndEquivalences.lean`); and `configurationsOver`, `expandTo`,
`expandTo_rfl`, `expandTo_isEquivalence`, `expandMult`, `multiplicitySelection` and
`multiplicitySelection_add` (`ContractionSystems/Multiplicities.lean`). No core declaration is
used.
-/

open CategoryTheory

universe u v w w' x x' y y' uI vI uJ vJ uS' vS' uS vS wL uY vY wW

namespace Contraction

namespace GroupoidPolynomial.CartesianMorphism

section InducedBy

variable {I : Type uI} [Groupoid.{vI} I] {J : Type uJ} [Groupoid.{vJ} J]
  {F' : GroupoidPolynomial.{uS', vS', wL} I J} {F : GroupoidPolynomial.{uS, vS, wL} I J}
  (c : CartesianMorphism F' F)

/-- `α̂⁻¹` is every inverse of `α̂`: an inverse `g` of the maps of fibres is `leavesInv`. -/
theorem leavesInv_eq_of (g : ∀ b, F.leaves.obj (c.shape.obj b) → F'.leaves.obj b)
    (hg : ∀ b u, c.leaves.app b (g b u) = u) : g = fun b => c.leavesInv b :=
  funext fun b => funext fun u =>
    (c.bijective b).1 ((hg b u).trans (c.leaves_leavesInv b u).symm)

variable {Y : Type uY} [Groupoid.{vY} Y]
  (g : ∀ b, F.leaves.obj (c.shape.obj b) → F'.leaves.obj b)
  (hg : ∀ b u, c.leaves.app b (g b u) = u)

/-- The induced functor of Lemma 5.9, read through an inverse `g` of `α̂`. -/
noncomputable def inducedBy (p : Y ⥤ I) : F'.Extension p ⥤ F.Extension p where
  obj e := ⟨c.shape.obj e.shape, fun u => e.obj (g e.shape u),
    fun u => eqToHom (by obtain rfl := c.leavesInv_eq_of g hg; exact c.input_obj_eq e.shape u) ≫
      e.frame (g e.shape u)⟩
  map {e e'} f := ⟨c.shape.map f.shape,
    fun u t h => f.obj (g _ u) (g _ t)
      (by obtain rfl := c.leavesInv_eq_of g hg; exact c.leaves_map_leavesInv f.shape h),
    fun u t h => by
      obtain rfl := c.leavesInv_eq_of g hg
      exact ((c.induced p).map f).frame_comp u t h⟩
  map_id e := by
    obtain rfl := c.leavesInv_eq_of g hg
    exact (c.induced p).map_id e
  map_comp f f' := by
    obtain rfl := c.leavesInv_eq_of g hg
    exact (c.induced p).map_comp f f'

/-- The induced map `α_X` over `J` of Lemma 5.9, read through an inverse `g` of `α̂`. -/
noncomputable def inducedMapBy {W : Type wW} [CommMonoid W] (X : GroupoidOver I W Y) :
    MapOver (Extension.over F' X) (Extension.over F X) where
  functor := c.inducedBy g hg X.proj
  iso := NatIso.ofComponents (fun e => c.output.app e.shape) fun f =>
    c.output.hom.naturality f.shape

/-- Lean's induced map `α_X` is the one read through any inverse `g` of `α̂`. -/
theorem inducedMap_eq_inducedMapBy {W : Type wW} [CommMonoid W] (X : GroupoidOver I W Y) :
    c.inducedMap X = c.inducedMapBy g hg X := by
  obtain rfl := c.leavesInv_eq_of g hg
  rfl

end InducedBy

end GroupoidPolynomial.CartesianMorphism

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

attribute [local instance] GroupoidOver.decEqPositions

/-! ## Moving the pairs of merged stages and of unions -/

section MergeTransport

variable (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged) {σ σ' : Selection ℕ Ty}
  {Y : GroupoidOver.{u, v, w, w', x, x'} K} {Y' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- Merging two stages commutes with moving the pairs along a morphism `f` of `R_k`, when the
second stage moves its pairs along a bijection `e` of the unmatched positions that `f` gives. -/
theorem transport_mergeObj (Z : K.Marked σ' (marked h2 σ Y)) (Z' : K.Marked σ' (marked h2 σ Y'))
    (f : Y.over.proj.obj Z.y.y ⟶ Y'.over.proj.obj Z'.y.y)
    (e : Unmatched Z.y.N ≃ Unmatched Z'.y.N) (he : ∀ r, (e r).1 = f.toEquiv r.1)
    (hN : Z.y.N.map (sym2Equiv f.toEquiv).toEmbedding = Z'.y.N)
    (hc : ∀ t, Z'.y.c (Sym2.map f.toEquiv t) = Z.y.c t)
    (hN₂ : Z.N₂.map (sym2Equiv e).toEmbedding = Z'.N₂)
    (hc₂ : ∀ t', Z'.c₂ (Sym2.map e t') = Z.c₂ t') :
    Marked.transport h2 (mergeObj h1 h2 h4 Z) Z'.y.y f = mergeObj h1 h2 h4 Z' :=
  Marked.ext rfl (heq_of_eq (merge_map_N f.toEquiv Z.N₂ Z'.N₂ e he hN hN₂))
    (heq_of_eq (funext fun t => by
      change K.mergeMarks σ _ Z.y.N Z.y.c Z.N₂ Z.c₂ (Sym2.map f.toEquiv.symm t) =
        K.mergeMarks σ _ Z'.y.N Z'.y.c Z'.N₂ Z'.c₂ t
      exact (K.mergeMarks_map σ _ Z.y.c Z.N₂ Z.c₂ f.toEquiv _ Z'.y.c Z'.N₂ Z'.c₂ e he
        (typ_toEquiv f) hc hN₂.symm hc₂ _).symm.trans
          (congrArg (K.mergeMarks σ _ Z'.y.N Z'.y.c Z'.N₂ Z'.c₂)
            ((sym2Equiv f.toEquiv.symm).left_inv t))))

end MergeTransport

section UnionTransport

variable {σ : Selection ℕ Ty} {Y₁ : GroupoidOver.{u, v, w, w', x, x'} K}
  {Y₂ : GroupoidOver.{u, v, w, w', y, y'} K} {J : Type u} [Fintype J] [DecidableEq J]
  (Γ₁ : J → K.Marked σ (fam Y₁)) (Γ₂ : J → K.Marked σ (fam Y₂))
  (B : (unionFamily Γ₁).Pos ≃ (unionFamily Γ₂).Pos) (f : ∀ j, (Γ₁ j).y.Pos ≃ (Γ₂ j).y.Pos)
  (hB : ∀ j r, B (IndexedFamily.blockPos Y₁.positionsFunctor (fun j => (Γ₁ j).y) j r) =
    IndexedFamily.blockPos Y₂.positionsFunctor (fun j => (Γ₂ j).y) j (f j r))

include hB in
/-- A pair of the member `j`, put into the union and moved along `B`, is the pair moved along
`f j` and then put into the union. -/
theorem map_sym2_blockPos (j : J) (Q : Sym2 (Γ₁ j).y.Pos) :
    Sym2.map B (Sym2.map (IndexedFamily.blockPos Y₁.positionsFunctor (fun j => (Γ₁ j).y) j) Q) =
      Sym2.map (IndexedFamily.blockPos Y₂.positionsFunctor (fun j => (Γ₂ j).y) j)
        (Sym2.map (f j) Q) := by
  rw [Sym2.map_map, Sym2.map_map]
  exact congrArg (Sym2.map · Q) (funext (hB j))

include hB in
/-- The union of a family moves its pairs along `B` when each member moves its pairs along the
bijection `f j` that `B` restricts to. -/
theorem unionN_map (hN : ∀ j, (Γ₁ j).N.map (sym2Equiv (f j)).toEmbedding = (Γ₂ j).N) :
    (unionN Γ₁).map (sym2Equiv B).toEmbedding = unionN Γ₂ := by
  ext P
  rw [Finset.mem_map, IndexedFamily.mem_unionPairs]
  constructor
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨j, Q, hQ, rfl⟩ := IndexedFamily.mem_unionPairs.1 hR
    exact ⟨j, Sym2.map (f j) Q, hN j ▸ Finset.mem_map_of_mem _ hQ,
      (map_sym2_blockPos Γ₁ Γ₂ B f hB j Q).symm⟩
  · rintro ⟨j, Q', hQ', rfl⟩
    rw [← hN j] at hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.1 hQ'
    exact ⟨_, IndexedFamily.mem_unionPairs.2 ⟨j, Q, hQ, rfl⟩, map_sym2_blockPos Γ₁ Γ₂ B f hB j Q⟩

include hB in
/-- The union of a family keeps its marks along `B` when each member keeps its marks along the
bijection `f j` that `B` restricts to. -/
theorem unionC_map (hc : ∀ j t, (Γ₂ j).c (Sym2.map (f j) t) = (Γ₁ j).c t)
    (t : Sym2 (unionFamily Γ₁).Pos) : unionC Γ₂ (Sym2.map B t) = unionC Γ₁ t := by
  by_cases hr : ∃ j, ∀ z ∈ t, z.1.1 = j
  · obtain ⟨j, hj⟩ := hr
    obtain ⟨Q, rfl⟩ := IndexedFamily.exists_map_blockPos_iff.2 hj
    rw [map_sym2_blockPos Γ₁ Γ₂ B f hB j Q, unionC, unionC, IndexedFamily.unionMarks_map_blockPos,
      IndexedFamily.unionMarks_map_blockPos, hc]
  · have hfst : ∀ z, (B z).1.1 = z.1.1 := fun z => by
      obtain ⟨⟨j, v⟩, q⟩ := z
      exact congrArg (fun z => z.1.1) (hB j ⟨v, q⟩)
    have h₁ : ∀ j, ¬ ∀ z ∈ t, z.1.1 = j := fun j hj => hr ⟨j, hj⟩
    have h₂ : ∀ j, ¬ ∀ z ∈ Sym2.map B t, z.1.1 = j := fun j hj =>
      hr ⟨j, fun z hz => (hfst z).symm.trans (hj _ (Sym2.mem_map.2 ⟨z, hz, rfl⟩))⟩
    rw [unionC, unionC, IndexedFamily.unionMarks_of_forall_ne _ h₂,
      IndexedFamily.unionMarks_of_forall_ne _ h₁]

end UnionTransport

/-! ## The expansion morphism -/

section Expansion

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {σ σ' τ : Selection ℕ Ty} (h : σ * σ' = τ)

/-- **The expansion of shapes** `ε = Expand ∘ Φ^{σ'}_{Sh_σ} : M_{σ,σ'} → Sh_τ`, expansion at the
generic programme, a map over `R_k` (Paper I, Definition 5.14). -/
noncomputable def expandShapes :
    MapOver (polyExt h2 σ' (int h2 σ (configurationsOver K))) (int h2 τ (configurationsOver K)) :=
  (polyExtToInt h2 σ' (int h2 σ (configurationsOver K))).comp (expandTo h1 h2 h3 h4 h)

/-- `ε̂` (Paper I, Definition 5.14): the leaf `(v, u)` of a shape `(Γ, δ, ψ)` of `P_{σ'} ∘ P_σ`
goes to the instance `(v, u)` of `ε(Γ, δ, ψ)`, by the identity. -/
noncomputable def expansionLeaves :
    (GroupoidPolynomial.subst (executionPolynomial h2 σ') (executionPolynomial h2 σ)).leaves ⟶
      (expandShapes h1 h2 h3 h4 h).functor ⋙ (executionPolynomial h2 τ).leaves where
  app _ := ↾fun x => x
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- A leaf `(v, u)` of `P_{σ'} ∘ P_σ` and its image under `ε̂` have the same input:
`polin ∘ ε̂ = polin''` (Paper I, Theorem 5.15(1)). -/
theorem expansion_input_eq :
    GroupoidPolynomial.leafMap (expandShapes h1 h2 h3 h4 h).functor
        (expansionLeaves h1 h2 h3 h4 h) ⋙ (executionPolynomial h2 τ).input =
      (GroupoidPolynomial.subst (executionPolynomial h2 σ') (executionPolynomial h2 σ)).input := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro @⟨b, x⟩ @⟨b', x'⟩ ⟨ζ, hζ⟩
  change b ⟶ b' at ζ
  change
    (GroupoidPolynomial.subst (executionPolynomial h2 σ') (executionPolynomial h2 σ)).leaves.map
      ζ x = x' at hζ
  subst hζ
  rfl

/-- **The expansion morphism** `ε_{σ,σ'} = (ε, ε̂, a^out) : P_{σ'} ∘ P_σ → P_τ` (Paper I,
Definition 5.14), a cartesian morphism of polynomials (Theorem 5.15(1)); `a^out` is the natural
isomorphism of the map `ε` over `R_k`. -/
noncomputable def expansionMorphism :
    GroupoidPolynomial.CartesianMorphism
      (GroupoidPolynomial.subst (executionPolynomial h2 σ') (executionPolynomial h2 σ))
      (executionPolynomial h2 τ) where
  shape := (expandShapes h1 h2 h3 h4 h).functor
  leaves := expansionLeaves h1 h2 h3 h4 h
  bijective _ := Function.bijective_id
  input_eq := expansion_input_eq h1 h2 h3 h4 h
  output := (expandShapes h1 h2 h3 h4 h).iso

/-- **The expansion of shapes is an equivalence** (Paper I, Theorem 5.15(1)), by Theorem 5.11 at
`Sh_σ` and Theorem 4.18(1) (Theorem 4.34(1) for multiplicities). -/
theorem expandShapes_isEquivalence : (expandShapes h1 h2 h3 h4 h).functor.IsEquivalence := by
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := σ') (X := int h2 σ (configurationsOver K))
  have := expandTo_isEquivalence h1 h2 h3 h4 h (X := configurationsOver K)
  exact Functor.isEquivalence_trans _ _

variable (X : GroupoidOver.{u, v, w, w', x, x'} K)

/-- `Θ_X : P_{σ'}(P_σ(X)) → P_τ(X)` (Paper I, Definition 5.14): the inverse of the isomorphism of
Lemma 5.7, followed by `(ε_{σ,σ'})_X` of Lemma 5.9. -/
noncomputable def substExpand : MapOver (polyExt h2 σ' (polyExt h2 σ X)) (polyExt h2 τ X) :=
  (GroupoidPolynomial.substMapOverInv (executionPolynomial h2 σ') (executionPolynomial h2 σ)
    X.over).comp ((expansionMorphism h1 h2 h3 h4 h).inducedMap X.over)

/-- **`Θ_X` keeps weights and degrees** (Paper I, Theorem 5.15(2)). -/
theorem substExpand_keeps : (substExpand h1 h2 h3 h4 h X).Keeps :=
  (GroupoidPolynomial.substMapOverInv_keeps _ _ _).comp
    (GroupoidPolynomial.CartesianMorphism.inducedMap_keeps _ _)

/-- `Θ_X`, with `(ε_{σ,σ'})_X` read through the identity, which is an inverse of `ε̂`. -/
theorem substExpand_eq :
    substExpand h1 h2 h3 h4 h X =
      (GroupoidPolynomial.substMapOverInv (executionPolynomial h2 σ') (executionPolynomial h2 σ)
        X.over).comp ((expansionMorphism h1 h2 h3 h4 h).inducedMapBy (fun _ u => u)
          (fun _ _ => rfl) X.over) := by
  rw [substExpand, GroupoidPolynomial.CartesianMorphism.inducedMap_eq_inducedMapBy _
    (fun _ u => u) (fun _ _ => rfl)]

/-- Moving a set of pairs along three bijections is moving it along two whose composite agrees. -/
theorem map_map_map_sym2Equiv {α β γ δ β' : Type u} (N : Finset (Sym2 α)) (s₁ : α ≃ β)
    (s₂ : β ≃ γ) (s₃ : γ ≃ δ) (s₁' : α ≃ β') (s₂' : β' ≃ δ)
    (hs : ∀ a, s₃ (s₂ (s₁ a)) = s₂' (s₁' a)) :
    ((N.map (sym2Equiv s₁).toEmbedding).map (sym2Equiv s₂).toEmbedding).map
        (sym2Equiv s₃).toEmbedding =
      (N.map (sym2Equiv s₁').toEmbedding).map (sym2Equiv s₂').toEmbedding := by
  rw [← map_sym2Equiv_trans]
  exact map_sym2Equiv_comm _ _ _ _ hs N

/-- Marks read back along three bijections are marks read back along two whose composite
agrees. -/
theorem marks_map_map_map {α β γ δ β' : Type u} (c : Sym2 α → ℕ) (s₁ : α ≃ β)
    (s₂ : β ≃ γ) (s₃ : γ ≃ δ) (s₁' : α ≃ β') (s₂' : β' ≃ δ)
    (hs : ∀ a, s₃ (s₂ (s₁ a)) = s₂' (s₁' a)) (t : Sym2 γ) :
    c (Sym2.map s₁'.symm (Sym2.map s₂'.symm (Sym2.map s₃ t))) =
      c (Sym2.map s₁.symm (Sym2.map s₂.symm t)) := by
  refine congrArg c ?_
  rw [Sym2.map_map, Sym2.map_map, Sym2.map_map]
  refine congrArg (Sym2.map · t) (funext fun g => ?_)
  have hg := hs (s₁.symm (s₂.symm g))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hg
  simp only [Function.comp_apply, hg, Equiv.symm_apply_apply]

/-- The object `(ε_{σ,σ'})_X(e)` of `P_{σ·σ'}(X)` for an object `e` of `P_{σ'}(P_σ(X))`, read
through the identity inverse of `ε̂`. -/
noncomputable abbrev substExpandObj (e : (polyExt h2 σ' (polyExt h2 σ X)).Obj) :
    (polyExt h2 (σ * σ') X).Obj :=
  ((expansionMorphism h1 h2 h3 h4 rfl).inducedBy (fun _ u => u) (fun _ _ => rfl)
    X.over.proj).obj
      ((GroupoidPolynomial.substExtInv (executionPolynomial h2 σ') (executionPolynomial h2 σ)
        X.over.proj).obj e)

/-- The formula of Theorem 5.15(2) on objects: `Φ^{σ·σ'}_X(Θ_X(e))` is
`Expand(Φ^{σ'}_{Int_σ(X)}(P_{σ'}(Φ^σ_X)(e)))`. -/
theorem substExpand_obj (e : (polyExt h2 σ' (polyExt h2 σ X)).Obj) :
    polyExtToIntObj h2 (σ * σ') (substExpandObj h1 h2 h3 h4 X e) =
      (expand h1 h2 h3 h4).functor.obj (polyExtToIntObj h2 σ'
        ((GroupoidPolynomial.Extension.map (executionPolynomial h2 σ')
          (polyExtToInt h2 σ X)).functor.obj e)) := by
  have hN := unionN_map (fun j => (e.obj j).shape.toMarked)
    (fun j => (polyExtToIntObj h2 σ (e.obj j)).toMarked)
    (framePos (substExpandObj h1 h2 h3 h4 X e)) (fun j => framePos (e.obj j)) (fun _ _ => rfl)
    fun _ => rfl
  have hc := unionC_map (fun j => (e.obj j).shape.toMarked)
    (fun j => (polyExtToIntObj h2 σ (e.obj j)).toMarked)
    (framePos (substExpandObj h1 h2 h3 h4 X e)) (fun j => framePos (e.obj j)) (fun _ _ => rfl)
    fun j t => congrArg (e.obj j).shape.toMarked.c ((sym2Equiv _).left_inv t)
  exact Execution.ext (transport_mergeObj h1 h2 h4
    (markedMapObj h2 σ' (unionMap h2 h3 h4) (polyExtToIntObj h2 σ'
      (GroupoidPolynomial.substShapeOf (executionPolynomial h2 σ') (executionPolynomial h2 σ)
        X.over.proj e)).toMarked)
    (markedMapObj h2 σ' (unionMap h2 h3 h4) (polyExtToIntObj h2 σ'
      ((GroupoidPolynomial.Extension.map (executionPolynomial h2 σ')
        (polyExtToInt h2 σ X)).functor.obj e)).toMarked)
    (frameHom (substExpandObj h1 h2 h3 h4 X e))
    ((Unmatched.mapEquiv _ _).trans (Unmatched.congrEquiv hN)) (fun _ => rfl) hN hc
    (map_map_map_sym2Equiv _ _ _ _ _ _ fun _ => Subtype.ext rfl)
    (marks_map_map_map e.shape.toMarked.c _ _ _ _ _ fun _ => Subtype.ext rfl))

/-- **Under the representations, `Θ_X` is expansion** (Paper I, Theorem 5.15(2)):
`Φ^τ_X ∘ Θ_X = Expand ∘ Φ^{σ'}_{Int_σ(X)} ∘ P_{σ'}(Φ^σ_X)`, as maps over `R_k`. -/
theorem substExpand_comp_polyExtToInt :
    (substExpand h1 h2 h3 h4 h X).comp (polyExtToInt h2 τ X) =
      (GroupoidPolynomial.Extension.map (executionPolynomial h2 σ') (polyExtToInt h2 σ X)).comp
        ((polyExtToInt h2 σ' (int h2 σ X)).comp (expandTo h1 h2 h3 h4 h)) := by
  subst h
  rw [substExpand_eq, expandTo_rfl]
  refine MapOver.ext_pos (CategoryTheory.Functor.hext (substExpand_obj h1 h2 h3 h4 X)
    fun e e' f => Marked.hom_hext (congrArg Execution.toMarked (substExpand_obj h1 h2 h3 h4 X e))
      (congrArg Execution.toMarked (substExpand_obj h1 h2 h3 h4 X e')) (heq_of_eq ?_))
    fun e r => ?_
  · rfl
  · have hN : (polyExtToIntObj h2 (σ * σ') (substExpandObj h1 h2 h3 h4 X e)).toMarked.N =
        ((expand h1 h2 h3 h4).functor.obj (polyExtToIntObj h2 σ'
          ((GroupoidPolynomial.Extension.map (executionPolynomial h2 σ')
            (polyExtToInt h2 σ X)).functor.obj e))).toMarked.N :=
      eq_of_heq (congr_arg_heq (fun z : K.Marked (σ * σ') (fam X) => z.N)
        (congrArg Execution.toMarked (substExpand_obj h1 h2 h3 h4 X e)))
    exact (Subtype.heq_iff_coe_eq fun s => Iff.of_eq (congrArg (fun N => ∀ t ∈ N, s ∉ t) hN)).2
      rfl

/-- **`Θ_X` is an equivalence** (Paper I, Theorem 5.15(2)): by the formula, by two out of three,
since `P_{σ'}(Φ^σ_X)`, `Φ^{σ'}_{Int_σ(X)}`, `Expand` and `Φ^τ_X` are equivalences. -/
theorem substExpand_isEquivalence : (substExpand h1 h2 h3 h4 h X).functor.IsEquivalence := by
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := σ) (X := X)
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := σ') (X := int h2 σ X)
  have := polyExtToInt_isEquivalence (h2 := h2) (σ := τ) (X := X)
  have := expandTo_isEquivalence h1 h2 h3 h4 h (X := X)
  have := GroupoidPolynomial.Extension.isEquivalence_map (F := executionPolynomial h2 σ')
    (polyExtToInt h2 σ X)
  have hc : ((substExpand h1 h2 h3 h4 h X).comp (polyExtToInt h2 τ X)).functor.IsEquivalence := by
    rw [substExpand_comp_polyExtToInt]
    exact Functor.isEquivalence_trans _ (_ ⋙ _)
  have : ((substExpand h1 h2 h3 h4 h X).functor ⋙ (polyExtToInt h2 τ X).functor).IsEquivalence :=
    hc
  exact Functor.isEquivalence_of_comp_right _ (polyExtToInt h2 τ X).functor

/-- **`Θ` is natural** (Paper I, Theorem 5.15(2)): `Θ_Y ∘ P_{σ'}(P_σ(F)) = P_τ(F) ∘ Θ_X`, as maps
over `R_k`, for every map `F : X → Y` over `R_k`. -/
theorem substExpand_naturality {Y : GroupoidOver.{u, v, w, w', y, y'} K} (F : MapOver X Y) :
    (GroupoidPolynomial.Extension.map (executionPolynomial h2 σ')
        (GroupoidPolynomial.Extension.map (executionPolynomial h2 σ) F)).comp
        (substExpand h1 h2 h3 h4 h Y) =
      (substExpand h1 h2 h3 h4 h X).comp
        (GroupoidPolynomial.Extension.map (executionPolynomial h2 τ) F) := by
  have hs := GroupoidPolynomial.map_comp_substMapOver (executionPolynomial h2 σ')
    (executionPolynomial h2 σ) X.over F
  have hinv : (GroupoidPolynomial.Extension.map (executionPolynomial h2 σ')
      (GroupoidPolynomial.Extension.map (executionPolynomial h2 σ) F)).comp
        (GroupoidPolynomial.substMapOverInv (executionPolynomial h2 σ') (executionPolynomial h2 σ)
          Y.over) =
      (GroupoidPolynomial.substMapOverInv (executionPolynomial h2 σ') (executionPolynomial h2 σ)
          X.over).comp
        (GroupoidPolynomial.Extension.map
          (GroupoidPolynomial.subst (executionPolynomial h2 σ') (executionPolynomial h2 σ)) F) := by
    calc _ = ((GroupoidPolynomial.substMapOverInv (executionPolynomial h2 σ')
            (executionPolynomial h2 σ) X.over).comp
          (GroupoidPolynomial.substMapOver (executionPolynomial h2 σ')
            (executionPolynomial h2 σ) X.over)).comp
          ((GroupoidPolynomial.Extension.map (executionPolynomial h2 σ')
            (GroupoidPolynomial.Extension.map (executionPolynomial h2 σ) F)).comp
            (GroupoidPolynomial.substMapOverInv (executionPolynomial h2 σ')
              (executionPolynomial h2 σ) Y.over)) := by
          rw [GroupoidPolynomial.substMapOverInv_comp, MapOver.id_comp]
      _ = (GroupoidPolynomial.substMapOverInv (executionPolynomial h2 σ')
            (executionPolynomial h2 σ) X.over).comp
          (((GroupoidPolynomial.Extension.map
            (GroupoidPolynomial.subst (executionPolynomial h2 σ') (executionPolynomial h2 σ))
              F).comp (GroupoidPolynomial.substMapOver (executionPolynomial h2 σ')
                (executionPolynomial h2 σ) Y.over)).comp
            (GroupoidPolynomial.substMapOverInv (executionPolynomial h2 σ')
              (executionPolynomial h2 σ) Y.over)) := by
          rw [hs, MapOver.comp_assoc, MapOver.comp_assoc]
      _ = _ := by
          rw [MapOver.comp_assoc, GroupoidPolynomial.substMapOver_comp_inv, MapOver.comp_id]
  rw [substExpand, substExpand, ← MapOver.comp_assoc, hinv, MapOver.comp_assoc,
    GroupoidPolynomial.CartesianMorphism.map_comp_inducedMap, MapOver.comp_assoc]

end Expansion

/-! ## Staging is substitution -/

section Substitution

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-- **Staging is substitution of polynomials** (Paper I, Theorem 5.15) for every three selections
`σ`, `σ'` and `τ` with `σ · σ' = τ`. (1) The expansion morphism `ε_{σ,σ'} : P_{σ'} ∘ P_σ → P_τ`
is a cartesian morphism whose functor on shapes `ε` is an equivalence. (2) For every groupoid `X`
over `R_k`, `Θ_X` is an equivalence over `R_k` that keeps weights and degrees, natural in every map
`F : X → Y` over `R_k`, and under the representations it is expansion:
`Φ^τ_X ∘ Θ_X = Expand ∘ Φ^{σ'}_{Int_σ(X)} ∘ P_{σ'}(Φ^σ_X)` as maps over `R_k`. -/
theorem substitution_of_mul {σ σ' τ : Selection ℕ Ty} (h : σ * σ' = τ) :
    (expansionMorphism h1 h2 h3 h4 h).shape.IsEquivalence ∧
      ∀ X : GroupoidOver.{u, v, w, w', x, x'} K,
        (substExpand h1 h2 h3 h4 h X).functor.IsEquivalence ∧
        (substExpand h1 h2 h3 h4 h X).Keeps ∧
        (∀ (Y : GroupoidOver.{u, v, w, w', y, y'} K) (F : MapOver X Y),
          (GroupoidPolynomial.Extension.map (executionPolynomial h2 σ')
              (GroupoidPolynomial.Extension.map (executionPolynomial h2 σ) F)).comp
              (substExpand h1 h2 h3 h4 h Y) =
            (substExpand h1 h2 h3 h4 h X).comp
              (GroupoidPolynomial.Extension.map (executionPolynomial h2 τ) F)) ∧
        (substExpand h1 h2 h3 h4 h X).comp (polyExtToInt h2 τ X) =
          (GroupoidPolynomial.Extension.map (executionPolynomial h2 σ')
              (polyExtToInt h2 σ X)).comp
            ((polyExtToInt h2 σ' (int h2 σ X)).comp (expandTo h1 h2 h3 h4 h)) :=
  ⟨expandShapes_isEquivalence h1 h2 h3 h4 h, fun X =>
    ⟨substExpand_isEquivalence h1 h2 h3 h4 h X, substExpand_keeps h1 h2 h3 h4 h X,
      fun _ F => substExpand_naturality h1 h2 h3 h4 h X F,
      substExpand_comp_polyExtToInt h1 h2 h3 h4 h X⟩⟩

/-- **Staging is substitution of polynomials** (Paper I, Theorem 5.15), for a requirement `R` and
multiplicity functions `m` and `m'`, with `P_m := P_{(m, R)}` and `Expand` the expansion of
multiplicities. (1) The expansion morphism `ε_{m,m'} : P_{m'} ∘ P_m → P_{m+m'}` is a cartesian
morphism whose functor on shapes `ε` is an equivalence: so `P_{m',R} ∘ P_{m,R} ≃ P_{m+m',R}` by a
cartesian morphism whose functor on shapes is an equivalence. (2) For every groupoid `X` over
`R_k`, `Θ^{m,m'}_X` is an equivalence over `R_k` that keeps weights and degrees, natural in every
map `F : X → Y` over `R_k`, and under the representations it is expansion:
`Φ^{m+m'}_X ∘ Θ^{m,m'}_X = Expand ∘ Φ^{m'}_{Int_{m,R}(X)} ∘ P_{m'}(Φ^m_X)` as maps over `R_k`. -/
theorem staging_is_substitution (R : Set Ty) (m m' : Sym → ℕ) :
    (expansionMorphism h1 h2 h3 h4 (K.multiplicitySelection_add R m m')).shape.IsEquivalence ∧
      ∀ X : GroupoidOver.{u, v, w, w', x, x'} K,
        (substExpand h1 h2 h3 h4 (K.multiplicitySelection_add R m m') X).functor.IsEquivalence ∧
        (substExpand h1 h2 h3 h4 (K.multiplicitySelection_add R m m') X).Keeps ∧
        (∀ (Y : GroupoidOver.{u, v, w, w', y, y'} K) (F : MapOver X Y),
          (GroupoidPolynomial.Extension.map (executionPolynomial h2 (K.multiplicitySelection R m'))
              (GroupoidPolynomial.Extension.map
                (executionPolynomial h2 (K.multiplicitySelection R m)) F)).comp
              (substExpand h1 h2 h3 h4 (K.multiplicitySelection_add R m m') Y) =
            (substExpand h1 h2 h3 h4 (K.multiplicitySelection_add R m m') X).comp
              (GroupoidPolynomial.Extension.map
                (executionPolynomial h2 (K.multiplicitySelection R (m + m'))) F)) ∧
        (substExpand h1 h2 h3 h4 (K.multiplicitySelection_add R m m') X).comp
            (polyExtToInt h2 (K.multiplicitySelection R (m + m')) X) =
          (GroupoidPolynomial.Extension.map (executionPolynomial h2 (K.multiplicitySelection R m'))
              (polyExtToInt h2 (K.multiplicitySelection R m) X)).comp
            ((polyExtToInt h2 (K.multiplicitySelection R m')
                (int h2 (K.multiplicitySelection R m) X)).comp
              (expandMult h1 h2 h3 h4 R m m')) :=
  substitution_of_mul h1 h2 h3 h4 (K.multiplicitySelection_add R m m')

end Substitution

end ContractionSystem

end Contraction
