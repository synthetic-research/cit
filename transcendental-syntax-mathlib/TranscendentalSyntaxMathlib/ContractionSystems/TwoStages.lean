import TranscendentalSyntaxMathlib.ContractionSystems.FamiliesOfExecutions
import TranscendentalSyntaxMathlib.ContractionSystems.MapsAndEquivalences
import TranscendentalSyntaxMathlib.ContractionSystems.StagingOneConfiguration

/-!
# Two stages are one marked stage

Paper I (Structure) at main 0e8f3800, Section 4.3: Theorem 4.18 (Two stages are one marked stage,
`thm:marked-stage`, STR-061), with Definition 4.17 (Expansion and collapse, `def:expand`), for
every contraction system that satisfies (C1)-(C4) and every groupoid `X` over `R_k`.

* **Restrictions** (`intRestrict`): a map over `R_k` between groupoids of marked matchings of
  families that keeps connectedness restricts to the executions; `Int_σ(G, a)` is the restriction
  of `E_σ(Fam(G, a))` (`intMap_eq_intRestrict`). Restrictions compose (`intRestrict_comp`).
* **Expansion** (Definition 4.17(1), Theorem 4.18(1)): `expand` is the restriction of
  `Merge ∘ E_σ'(Union)` (`expandMarked`), as in the paper's proof. Its objects are the gluings
  of the definition: the instances `(j, v)`, the inner pairs `⊔_j N_j` and the outer pairs of
  `N'` (`expandMarked_N`), with the marks `c_j` and `m(λ) + c'(λ)` (`expandMarked_c_of_mem`,
  `expandMarked_c_map_val`); its morphisms are those of the definition
  (`expandMarked_map_base_perm`, `expandMarked_map_base_map`). It has the bijections
  `(j, (v, r)) ↦ ((j, v), r)` on residuals (`expand_pos`), keeps weights and degrees
  (`expand_keeps`), is an equivalence (`expand_isEquivalence`) and is natural in maps over `R_k`
  (`expand_naturality`).
* **The first stage** (Theorem 4.18(2)): the pairs of the first stage of an expansion are its
  inner pairs (`firstN_expandMarked`), its first-stage components are the sets `{j} × V_j`
  (`eqvGen_firstN_expandMarked_iff`), and an object is connected exactly when its expansion is
  (`famConnected_expandMarked_iff`).
* **Collapse** (Definition 4.17(2), Theorem 4.18(3)): `collapseObj` is `E_σ'(Cut)` after the
  inverse of `Merge` on objects (`collapseObj_toMarked`), with the pairs of the second stage
  marked `d(λ) - m(λ)` (`collapseMarkedObj_c`); it is a functor (`collapseFunctor`) that
  restricts a morphism to each first-stage component (`collapseFunctor_map_base_perm`,
  `collapseFunctor_map_base_map_heq`), and a map over `R_k` (`collapse`) with the bijections
  `(u, q) ↦ (D, (u, q))` on residuals (`collapse_pos`); `Expand ∘ Collapse` and
  `Collapse ∘ Expand` are isomorphic over `R_k` to the identities (`collapse_comp_expand`,
  `expand_comp_collapse`), by the renamings of instances (`collapseMarkedHom_renames`,
  `collapseMarkedHom_base_map`, `expandCollapseIso_hom_app_renames`,
  `expandCollapseIso_hom_app_map_heq`).
* **On marked matchings of families** (the proof of Theorem 4.18): before the
  restriction to the executions, `Merge ∘ E_σ'(Union)` is an equivalence over `R_k`
  from `E_σ'(Fam(Int_σ(X)))` to `E_{σ·σ'}(Fam(X))` (`expandMarked_isEquivalence`),
  with the same bijections on residuals (`expandMarked_pos`), and keeps weights and
  degrees (`expandMarked_keeps`); collapse is a functor and a map over `R_k` there
  (`collapseMarkedFunctor`, `collapseMarked`), with the same restriction to components and
  the same bijections (`collapseMarkedFunctor_map_base_perm`,
  `collapseMarkedFunctor_map_base_map_heq`, `collapseMarked_pos`), and the two composites are
  isomorphic over `R_k` to the identities by the same renamings
  (`collapseMarked_comp_expandMarked`, `expandMarked_comp_collapseMarked`,
  `expandCollapseMarkedIso_hom_app_renames`, `expandCollapseMarkedIso_hom_app_map_heq`).

Lean reads the text as for Theorems 4.13 and 4.14. The first-stage components are numbered from
`0`, as Cut's components are. Collapse is defined on morphisms through the full faithfulness of
`Expand`, as the morphism whose expansion is the given one read through the renamings; that
morphism restricts the given one to each first-stage component, as in the text. Collapse is a
map over `R_k` by the shared core's quasi-inverse, whose bijections on residuals make the
renamings isomorphisms over `R_k`; they are the text's `(u, q) ↦ (D, (u, q))`. The
isomorphisms of (3) run towards the identities: they are the inverses of the renamings.
-/

open CategoryTheory

universe u v w w' x x' y y' t t'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

attribute [local instance] GroupoidOver.decEqPositions

open IndexedFamily.PairProperty (CompIndex component compPos compFamily)

/-- A union of finite sets does not depend on the decidable equality that computes it. -/
theorem union_decEq_congr {α : Type*} (i₁ i₂ : DecidableEq α) (s t : Finset α) :
    (haveI := i₁; s ∪ t) = (haveI := i₂; s ∪ t) := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  rfl

/-! ## Maps over `R_k` restricted to the executions -/

section Restrict

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
  {Z : GroupoidOver.{u, v, w, w', t, t'} K} {σ τ υ : Selection ℕ Ty} (h2 : K.Natural)

/-- Two objects of `E_σ(Fam(X))` joined by a morphism are connected by their pairs together. -/
theorem Marked.famConnected_iff_of_hom {z z' : K.Marked σ (fam X)} (f : z ⟶ z') :
    IndexedFamily.FamConnected X.positionsFunctor z'.y z'.N ↔
      IndexedFamily.FamConnected X.positionsFunctor z.y z.N := by
  rw [← f.map_N, Finset.map_eq_image]
  exact IndexedFamily.famConnected_image f.base z.N

/-- **The restriction to the executions** of a map over `R_k` between groupoids of marked
matchings of families that keeps connectedness: a map from `Int_σ(X)` to `Int_τ(Y)`. -/
noncomputable def intRestrict (F : MapOver (marked h2 σ (fam X)) (marked h2 τ (fam Y)))
    (hF : ∀ z : K.Marked σ (fam X), IndexedFamily.FamConnected X.positionsFunctor z.y z.N →
      IndexedFamily.FamConnected Y.positionsFunctor (F.functor.obj z).y (F.functor.obj z).N) :
    MapOver (int h2 σ X) (int h2 τ Y) where
  functor :=
    { obj e := ⟨F.functor.obj e.toMarked, hF _ e.connected⟩
      map g := F.functor.map g
      map_id e := F.functor.map_id e.toMarked
      map_comp f g := F.functor.map_comp f g }
  iso := NatIso.ofComponents (fun e => F.iso.app e.toMarked) fun g => F.iso.hom.naturality g

variable (F : MapOver (marked h2 σ (fam X)) (marked h2 τ (fam Y)))
  (hF : ∀ z : K.Marked σ (fam X), IndexedFamily.FamConnected X.positionsFunctor z.y z.N →
    IndexedFamily.FamConnected Y.positionsFunctor (F.functor.obj z).y (F.functor.obj z).N)

/-- The restriction agrees with the map on executions read as objects of `E_σ(Fam(X))`. -/
theorem intRestrict_toMarked :
    (intRestrict h2 F hF).functor ⋙ Execution.toMarkedFunctor =
      Execution.toMarkedFunctor ⋙ F.functor :=
  rfl

/-- The bijections of the restriction on residuals are those of the map. -/
theorem intRestrict_pos (e : (int h2 σ X).Obj) : (intRestrict h2 F hF).pos e = F.pos e.toMarked :=
  rfl

/-- The restriction keeps weights and degrees when the map does. -/
theorem intRestrict_keeps (h : F.Keeps) : (intRestrict h2 F hF).Keeps :=
  ⟨fun e => h.weight e.toMarked, fun e => h.degree e.toMarked⟩

/-- The restriction of a full map is full. -/
instance [F.functor.Full] : (intRestrict h2 F hF).functor.Full where
  map_surjective g := ⟨F.functor.preimage g, F.functor.map_preimage g⟩

/-- The restriction of a faithful map is faithful. -/
instance [F.functor.Faithful] : (intRestrict h2 F hF).functor.Faithful where
  map_injective h := F.functor.map_injective h

/-- Equal maps have equal restrictions. -/
theorem intRestrict_congr {F F' : MapOver (marked h2 σ (fam X)) (marked h2 τ (fam Y))}
    (h : F = F') (hF) (hF') : intRestrict h2 F hF = intRestrict h2 F' hF' := by
  subst h
  rfl

/-- The restriction of a composite is the composite of the restrictions. -/
theorem intRestrict_comp (F' : MapOver (marked h2 τ (fam Y)) (marked h2 υ (fam Z)))
    (hF' : ∀ z : K.Marked τ (fam Y), IndexedFamily.FamConnected Y.positionsFunctor z.y z.N →
      IndexedFamily.FamConnected Z.positionsFunctor (F'.functor.obj z).y (F'.functor.obj z).N) :
    (intRestrict h2 F hF).comp (intRestrict h2 F' hF') =
      intRestrict h2 (F.comp F') fun z hz => hF' _ (hF z hz) :=
  Contraction.MapOver.ext rfl fun _ => by
    erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl

end Restrict

section IntMap

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
  (h2 : K.Natural)

/-- `Int_σ(G, a)` is the restriction of `E_σ(Fam(G, a))` to the executions. -/
theorem intMap_eq_intRestrict (F : MapOver X Y) (σ : Selection ℕ Ty) :
    intMap F h2 σ = intRestrict h2 (markedMap h2 σ (famMap F)) fun _ hz =>
      ⟨hz.1, fun v v' => (hz.2 v v').mono fun _ _ h => meets_markedMapObj_famMap F h2 σ h⟩ :=
  rfl

end IntMap

/-! ## Composites of induced maps -/

section CompHom

/-- Three bijections whose composite is the identity carry a set of pairs back to itself. -/
theorem map_sym2Equiv_eq_self {α β γ : Type u} (s : α ≃ β) (s' : β ≃ γ) (s'' : γ ≃ α)
    (h : ∀ r, s'' (s' (s r)) = r) (N : Finset (Sym2 α)) :
    ((N.map (sym2Equiv s).toEmbedding).map (sym2Equiv s').toEmbedding).map
      (sym2Equiv s'').toEmbedding = N := by
  rw [← map_sym2Equiv_trans, ← map_sym2Equiv_trans,
    show s.trans (s'.trans s'') = Equiv.refl α from Equiv.ext h, map_sym2Equiv_refl]

/-- Marks read along three bijections whose composite is the identity. -/
theorem marks_sym2Map_eq {α β γ : Type u} {M : Type*} (c : Sym2 α → M) (s : α ≃ β)
    (s' : β ≃ γ) (s'' : γ ≃ α) (h : ∀ r, s'' (s' (s r)) = r) (t : Sym2 γ) :
    c (Sym2.map s'' t) = c (Sym2.map s.symm (Sym2.map s'.symm t)) := by
  rw [Sym2.map_map]
  congr 2
  funext r
  have hr := h (s.symm (s'.symm r))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hr
  exact hr

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
  (h2 : K.Natural) (σ : Selection ℕ Ty)

/-- For maps `(G, a) : X → Y` and `(G', a') : Y → X` over `R_k` whose composite is isomorphic over
`R_k` to the identity by `β`, the morphism `E_σ(G', a')(E_σ(G, a)(z)) → z` of `E_σ(X)` with the
component `β_y`. -/
def markedMapCompHom {F : MapOver X Y} {F' : MapOver Y X}
    {β : (F.comp F').functor ≅ (Contraction.MapOver.id X.over).functor}
    (hβ : (F.comp F').IsoOverBy (Contraction.MapOver.id X.over) β) (z : K.Marked σ X) :
    markedMapObj h2 σ F' (markedMapObj h2 σ F z) ⟶ z where
  base := β.hom.app z.y
  map_N := map_sym2Equiv_eq_self (F.pos z.y) (F'.pos (F.functor.obj z.y))
    (X.over.proj.map (β.hom.app z.y)).toEquiv (fun r => MapOver.IsoOverBy.pos hβ z.y r) z.N
  map_c t := marks_sym2Map_eq z.c (F.pos z.y) (F'.pos (F.functor.obj z.y))
    (X.over.proj.map (β.hom.app z.y)).toEquiv (fun r => MapOver.IsoOverBy.pos hβ z.y r) t

/-- The morphism `markedMapCompHom` has the base `β_y`. -/
theorem markedMapCompHom_base {F : MapOver X Y} {F' : MapOver Y X}
    {β : (F.comp F').functor ≅ (Contraction.MapOver.id X.over).functor}
    (hβ : (F.comp F').IsoOverBy (Contraction.MapOver.id X.over) β) (z : K.Marked σ X) :
    (markedMapCompHom h2 σ hβ z).base = β.hom.app z.y :=
  rfl

end CompHom

/-! ## Expansion -/

section Expansion

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {σ σ' : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- **Expansion on marked matchings** (Paper I, proof of Theorem 4.18): the composite
`Merge ∘ E_σ'(Union)` from `E_σ'(Fam(Int_σ(X)))` to `E_{σ·σ'}(Fam(X))`. -/
noncomputable def expandMarked :
    MapOver (marked h2 σ' (fam (int h2 σ X))) (marked h2 (σ * σ') (fam X)) :=
  (markedMap h2 σ' (unionMap h2 h3 h4)).comp (merge h1 h2 h4)

/-- The expansion of `Γ = ((Γ_j)_j, N', c')` is the merged object of `E_σ'(Union)(Γ)`: the
family `(x_{j,v})_{(j, v)}`, with the inner pairs `⊔_j N_j` and the pairs of `N'` moved along
`(j, (v, r)) ↦ ((j, v), r)`. -/
theorem expandMarked_obj (z : K.Marked σ' (fam (int h2 σ X))) :
    (expandMarked h1 h2 h3 h4).functor.obj z =
      mergeObj h1 h2 h4 (markedMapObj h2 σ' (unionMap h2 h3 h4) z) :=
  rfl

/-- **The marks of the expansion** (Paper I, Definition 4.17(1)): an inner pair keeps its mark in
`Γ_j`, read through the union's marks `⊔_j c_j`. -/
theorem expandMarked_c_of_mem (z : K.Marked σ' (fam (int h2 σ X)))
    {t : Sym2 ((fam X).over.proj.obj ((expandMarked h1 h2 h3 h4).functor.obj z).y).S}
    (ht : t ∈ unionN fun j => (z.y.member j).toMarked) :
    ((expandMarked h1 h2 h3 h4).functor.obj z).c t =
      unionC (fun j => (z.y.member j).toMarked) t :=
  mergeMarks_of_mem σ _ _ _ _ ht

/-- **The marks of the expansion** (Paper I, Definition 4.17(1)): the outer pair that comes from a
pair `λ` of `N'` has the mark `m(λ) + c'(λ)`. -/
theorem expandMarked_c_map_val (z : K.Marked σ' (fam (int h2 σ X)))
    {t' : Sym2 (Unmatched (unionN fun j => (z.y.member j).toMarked))}
    (ht' : t' ∈ (markedMapObj h2 σ' (unionMap h2 h3 h4) z).N) :
    ((expandMarked h1 h2 h3 h4).functor.obj z).c (Sym2.map Subtype.val t') =
      σ.marks (K.pairTypes ((fam X).over.proj.obj
        ((expandMarked h1 h2 h3 h4).functor.obj z).y).C (Sym2.map Subtype.val t')) +
        (markedMapObj h2 σ' (unionMap h2 h3 h4) z).c t' :=
  (mergeMarks_map_val σ _ _ _ _ (markedMapObj h2 σ' (unionMap h2 h3 h4) z).y.eq_zero t').trans
    (ite_eq_left ht')

/-- **Expansion on morphisms** (Paper I, Definition 4.17(1)): for `h_j = (φ_j, g^j)`, the
bijection of `Expand(ψ, h)` is `(j, v) ↦ (ψ(j), φ_j(v))`. -/
theorem expandMarked_map_base_perm {z z' : K.Marked σ' (fam (int h2 σ X))} (f : z ⟶ z')
    (j : z.y.Index) (v : (z.y.member j).toMarked.y.Index) :
    ((expandMarked h1 h2 h3 h4).functor.map f).base.perm ⟨j, v⟩ =
      ⟨f.base.perm j, (f.base.map j).base.perm v⟩ :=
  rfl

/-- **Expansion on morphisms** (Paper I, Definition 4.17(1)): for `h_j = (φ_j, g^j)`, the
morphisms of instances of `Expand(ψ, h)` are the `g^j_v`. -/
theorem expandMarked_map_base_map {z z' : K.Marked σ' (fam (int h2 σ X))} (f : z ⟶ z')
    (j : z.y.Index) (v : (z.y.member j).toMarked.y.Index) :
    ((expandMarked h1 h2 h3 h4).functor.map f).base.map ⟨j, v⟩ = (f.base.map j).base.map v :=
  rfl

/-- **Paper I, Theorem 4.18(2)**: the pairs of the first stage of the expansion, those with at
most `m(λ)` marks, are its inner pairs `⊔_j N_j`. -/
theorem firstN_expandMarked (z : K.Marked σ' (fam (int h2 σ X))) :
    firstN σ ((expandMarked h1 h2 h3 h4).functor.obj z) = unionN fun j => (z.y.member j).toMarked :=
  firstN_mergeObj h1 h2 h4 _

/-- **Paper I, Theorem 4.18(2)**: the first-stage components of the expansion are the sets
`{j} × V_j`: two instances `(j, v)` and `(j', v')` are joined by a path of pairs of the first
stage exactly when `j = j'`. -/
theorem eqvGen_firstN_expandMarked_iff (z : K.Marked σ' (fam (int h2 σ X)))
    {a b : ((expandMarked h1 h2 h3 h4).functor.obj z).y.Index} :
    Relation.EqvGen (IndexedFamily.Meets X.positionsFunctor
      ((expandMarked h1 h2 h3 h4).functor.obj z).y
        (firstN σ ((expandMarked h1 h2 h3 h4).functor.obj z))) a b ↔ a.1 = b.1 := by
  rw [firstN_expandMarked]
  exact IndexedFamily.eqvGen_meets_unionPairs_iff fun j => (z.y.member j).connected

/-- **The pairs of the expansion** (Paper I, Definition 4.17(1)): the inner pairs `⊔_j N_j`, and
the outer pairs, those of `N'` moved along `(j, (v, r)) ↦ ((j, v), r)` by `E_σ'(Union)`. -/
theorem expandMarked_N (z : K.Marked σ' (fam (int h2 σ X))) :
    ((expandMarked h1 h2 h3 h4).functor.obj z).N =
      IndexedFamily.unionPairs X.positionsFunctor (fun j => (z.y.member j).toMarked.y)
          (fun j => (z.y.member j).toMarked.N) ∪
        (markedMapObj h2 σ' (unionMap h2 h3 h4) z).N.map
          (Unmatched.lift (unionN fun j => (z.y.member j).toMarked)) :=
  union_decEq_congr _ _ _ _

/-- **Paper I, Theorem 4.18(2)** (by Lemma 4.16(2)): an object of `E_σ'(Fam(Int_σ(X)))` is
connected by its pairs exactly when its expansion is connected by all its links. -/
theorem famConnected_expandMarked_iff (z : K.Marked σ' (fam (int h2 σ X))) :
    IndexedFamily.FamConnected X.positionsFunctor ((expandMarked h1 h2 h3 h4).functor.obj z).y
        ((expandMarked h1 h2 h3 h4).functor.obj z).N ↔
      IndexedFamily.FamConnected (int h2 σ X).positionsFunctor z.y z.N := by
  let outer := (markedMapObj h2 σ' (unionMap h2 h3 h4) z).N.map
    (Unmatched.lift (unionN fun j => (z.y.member j).toMarked))
  have hN : ((expandMarked h1 h2 h3 h4).functor.obj z).N =
      IndexedFamily.unionPairs X.positionsFunctor (fun j => (z.y.member j).toMarked.y)
        (fun j => (z.y.member j).toMarked.N) ∪ outer :=
    expandMarked_N h1 h2 h3 h4 z
  have hR : (fun k k' => ∃ P ∈ outer, ∃ a ∈ P, ∃ b ∈ P, a.1.1 = k ∧ b.1.1 = k') =
      IndexedFamily.Meets (int h2 σ X).positionsFunctor z.y z.N := by
    funext k k'
    apply propext
    constructor
    · rintro ⟨P, hP, a, ha, b, hb, rfl, rfl⟩
      obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_map.1 hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.1 hP₀
      rw [Unmatched.lift_apply] at ha hb
      obtain ⟨a₀, ha₀, rfl⟩ := Sym2.mem_map.1 ha
      obtain ⟨b₀, hb₀, rfl⟩ := Sym2.mem_map.1 hb
      obtain ⟨q, hq, rfl⟩ := Sym2.mem_map.1 ha₀
      obtain ⟨q', hq', rfl⟩ := Sym2.mem_map.1 hb₀
      exact ⟨Q, hQ, q, hq, q', hq', rfl, rfl⟩
    · rintro ⟨Q, hQ, q, hq, q', hq', rfl, rfl⟩
      refine ⟨_, Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ hQ),
        ((unionMap h2 h3 h4).pos z.y q).1, ?_, ((unionMap h2 h3 h4).pos z.y q').1, ?_, rfl, rfl⟩
      · rw [Unmatched.lift_apply]
        exact Sym2.mem_map.2 ⟨_, Sym2.mem_map.2 ⟨q, hq, rfl⟩, rfl⟩
      · rw [Unmatched.lift_apply]
        exact Sym2.mem_map.2 ⟨_, Sym2.mem_map.2 ⟨q', hq', rfl⟩, rfl⟩
  rw [hN]
  exact (IndexedFamily.famConnected_unionPairs_union_iff (fun j => (z.y.member j).connected)
    outer).trans
      (Iff.of_eq (congrArg (fun R => Nonempty z.y.Index ∧ ∀ i i', Relation.EqvGen R i i') hR))

/-- **Expansion** (Paper I, Definition 4.17(1) and Theorem 4.18(1)): the restriction of
`Merge ∘ E_σ'(Union)` to the executions, from `Int_σ'(Int_σ(X))` to `Int_{σ·σ'}(X)`. -/
noncomputable def expand : MapOver (int h2 σ' (int h2 σ X)) (int h2 (σ * σ') X) :=
  intRestrict h2 (expandMarked h1 h2 h3 h4) fun z hz =>
    (famConnected_expandMarked_iff h1 h2 h3 h4 z).2 hz

/-- **Paper I, Theorem 4.18(1)**: the bijections of `Expand` on residuals are
`(j, (v, r)) ↦ ((j, v), r)`. -/
theorem expand_pos (Γ : (int h2 σ' (int h2 σ X)).Obj) (r : Unmatched Γ.toMarked.N) :
    ((expand h1 h2 h3 h4).pos Γ r).1 = ⟨⟨r.1.1, r.1.2.1.1⟩, r.1.2.1.2⟩ :=
  rfl

/-- **Paper I, Theorem 4.18(1)**: `Expand` keeps weights and degrees. -/
theorem expand_keeps : (expand h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).Keeps :=
  intRestrict_keeps h2 _ _
    ((markedMap_keeps h2 σ' _ (unionMap_keeps h2 h3 h4)).comp (merge_keeps h1 h2 h4))

/-- `Merge ∘ E_σ'(Union)` is full, as a composite of equivalences (Theorems 4.13 and 4.14 and
Lemma 4.11(3)). -/
instance expandMarked_full :
    (expandMarked h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor.Full := by
  have := unionMap_isEquivalence (X := X) (σ := σ) h2 h3 h4
  have := markedMap_isEquivalence h2 σ' (unionMap (X := X) (σ := σ) h2 h3 h4)
  exact inferInstanceAs ((markedMap h2 σ' (unionMap h2 h3 h4)).functor ⋙
    (merge h1 h2 h4).functor).Full

/-- `Merge ∘ E_σ'(Union)` is faithful, as a composite of equivalences. -/
instance expandMarked_faithful :
    (expandMarked h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor.Faithful := by
  have := unionMap_isEquivalence (X := X) (σ := σ) h2 h3 h4
  have := markedMap_isEquivalence h2 σ' (unionMap (X := X) (σ := σ) h2 h3 h4)
  exact inferInstanceAs ((markedMap h2 σ' (unionMap h2 h3 h4)).functor ⋙
    (merge h1 h2 h4).functor).Faithful

/-- `Expand` is full. -/
instance expand_full : (expand h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor.Full :=
  inferInstanceAs (intRestrict h2 _ _).functor.Full

/-- `Expand` is faithful. -/
instance expand_faithful : (expand h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor.Faithful :=
  inferInstanceAs (intRestrict h2 _ _).functor.Faithful

end Expansion

/-! ## Collapse -/

section Collapse

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {σ σ' : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- **Collapse on marked matchings** (Paper I, Definition 4.17(2) and end of the proof of
Theorem 4.18): `E_σ'(Cut)` after the inverse of `Merge`, on objects. -/
noncomputable def collapseMarkedObj (Δ : K.Marked (σ * σ') (fam X)) :
    K.Marked σ' (fam (int h2 σ X)) :=
  markedMapObj h2 σ' (cutMap h2 h3 h4) (split h1 h2 h4 Δ)

/-- **The marks of the collapse** (Paper I, Definition 4.17(2)): a pair `λ` of the second stage,
read through Cut's bijections, has the mark `d(λ) - m(λ)`. -/
theorem collapseMarkedObj_c (Δ : K.Marked (σ * σ') (fam X))
    (t' : Sym2 (Unmatched (firstN σ Δ))) :
    (collapseMarkedObj h1 h2 h3 h4 Δ).c
        (Sym2.map ((cutMap h2 h3 h4).pos (split h1 h2 h4 Δ).y) t') =
      Δ.c (Sym2.map Subtype.val t') -
        σ.marks (K.pairTypes ((fam X).over.proj.obj Δ.y).C (Sym2.map Subtype.val t')) :=
  congrArg (split h1 h2 h4 Δ).c
    ((sym2Equiv ((cutMap h2 h3 h4).pos (split h1 h2 h4 Δ).y)).symm_apply_apply t')

/-- **The expansion of the collapse of `Δ` is `Δ`, by the renaming `(D, u) ↦ u`**: the morphism
of `E_{σ·σ'}(Fam(X))` whose base is the renaming of Theorem 4.14 for the first stage of `Δ`. -/
noncomputable def collapseMarkedHom (Δ : K.Marked (σ * σ') (fam X)) :
    (expandMarked h1 h2 h3 h4).functor.obj (collapseMarkedObj h1 h2 h3 h4 Δ) ⟶ Δ :=
  (merge h1 h2 h4).functor.map
      (markedMapCompHom h2 σ' (cutMap_comp_unionMap_by h2 h3 h4) (split h1 h2 h4 Δ)) ≫
    mergeSplitHom h1 h2 h4 Δ

/-- **Paper I, Theorem 4.18(3)**: the renaming sends the instance `(D, u)` of the expansion of
the collapse of `Δ` to `u`, for each first-stage component `D` of `Δ`. -/
theorem collapseMarkedHom_renames (Δ : K.Marked (σ * σ') (fam X))
    (D : CompIndex ((Marked.toElements h2 σ).obj (firstStage h4 Δ)))
    (u : {v // component ((Marked.toElements h2 σ).obj (firstStage h4 Δ)) v = D}) :
    (collapseMarkedHom h1 h2 h3 h4 Δ).base.perm ⟨D, u⟩ = u.1 :=
  rfl

/-- The renaming has identity morphisms of instances. -/
theorem collapseMarkedHom_base_map (Δ : K.Marked (σ * σ') (fam X))
    (i : ((expandMarked h1 h2 h3 h4).functor.obj (collapseMarkedObj h1 h2 h3 h4 Δ)).y.Index) :
    (collapseMarkedHom h1 h2 h3 h4 Δ).base.map i = 𝟙 _ :=
  Category.comp_id _

/-- The renaming on positions: it sends the position `((D, u), q)` of the expansion of the
collapse of `Δ` to the position `(u, q)` of `Δ`. -/
theorem posMap_collapseMarkedHom (Δ : K.Marked (σ * σ') (fam X))
    (D : CompIndex ((Marked.toElements h2 σ).obj (firstStage h4 Δ)))
    (q : (compFamily ((Marked.toElements h2 σ).obj (firstStage h4 Δ)) D).Pos
      X.positionsFunctor) :
    IndexedFamily.posMap X.positionsFunctor (collapseMarkedHom h1 h2 h3 h4 Δ).base
        (IndexedFamily.blockPos X.positionsFunctor _ D q) =
      compPos ((Marked.toElements h2 σ).obj (firstStage h4 Δ)) D q := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (congrArg (fun g => X.positionsFunctor.map g q.2)
    (collapseMarkedHom_base_map h1 h2 h3 h4 Δ ⟨D, q.1⟩)).trans
    (Functor.map_id_apply X.positionsFunctor _ q.2)

/-- The collapse of an object connected by its pairs is connected by its pairs: by
Theorem 4.18(2), since its expansion is the object, up to the renaming. -/
theorem famConnected_collapseMarkedObj (Δ : K.Marked (σ * σ') (fam X))
    (hΔ : IndexedFamily.FamConnected X.positionsFunctor Δ.y Δ.N) :
    IndexedFamily.FamConnected (int h2 σ X).positionsFunctor
      (collapseMarkedObj h1 h2 h3 h4 Δ).y (collapseMarkedObj h1 h2 h3 h4 Δ).N :=
  (famConnected_expandMarked_iff h1 h2 h3 h4 _).1
    ((Marked.famConnected_iff_of_hom (collapseMarkedHom h1 h2 h3 h4 Δ)).1 hΔ)

/-- **Collapse** on objects (Paper I, Definition 4.17(2)): the family of the executions of the
first-stage components of `Δ`, with the pairs of the second stage, marked `d(λ) - m(λ)`. -/
noncomputable def collapseObj (Δ : (int h2 (σ * σ') X).Obj) : (int h2 σ' (int h2 σ X)).Obj :=
  ⟨collapseMarkedObj h1 h2 h3 h4 Δ.toMarked,
    famConnected_collapseMarkedObj h1 h2 h3 h4 Δ.toMarked Δ.connected⟩

/-- Collapse is `E_σ'(Cut)` after the inverse of `Merge`, on objects. -/
theorem collapseObj_toMarked (Δ : (int h2 (σ * σ') X).Obj) :
    (collapseObj h1 h2 h3 h4 Δ).toMarked =
      markedMapObj h2 σ' (cutMap h2 h3 h4) (split h1 h2 h4 Δ.toMarked) :=
  rfl

/-- The renaming `(D, u) ↦ u`, as an isomorphism from the expansion of the collapse of `Δ` onto
`Δ`. -/
noncomputable def collapseIso (Δ : (int h2 (σ * σ') X).Obj) :
    (expand h1 h2 h3 h4).functor.obj (collapseObj h1 h2 h3 h4 Δ) ≅ Δ :=
  (Groupoid.isoEquivHom _ _).symm (collapseMarkedHom h1 h2 h3 h4 Δ.toMarked)

/-- The isomorphism `collapseIso` is the renaming `collapseMarkedHom`. -/
theorem collapseIso_hom (Δ : (int h2 (σ * σ') X).Obj) :
    (collapseIso h1 h2 h3 h4 Δ).hom = collapseMarkedHom h1 h2 h3 h4 Δ.toMarked :=
  rfl

/-- `Expand` is essentially surjective: every execution is the expansion of its collapse, up to
the renaming `(D, u) ↦ u`. -/
instance expand_essSurj : (expand h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor.EssSurj where
  mem_essImage Δ := ⟨collapseObj h1 h2 h3 h4 Δ, ⟨collapseIso h1 h2 h3 h4 Δ⟩⟩

/-- `Expand` is an equivalence of groupoids: full, faithful and essentially surjective. -/
instance : (expand h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor.IsEquivalence where

/-- **Paper I, Theorem 4.18(1)**: `Expand` is an equivalence over `R_k`. -/
theorem expand_isEquivalence :
    (expand h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor.IsEquivalence :=
  inferInstance

/-- **Collapse**, as a functor (Paper I, Theorem 4.18(3)): a morphism `f : Δ → Δ'` goes to the
morphism whose expansion is `f` read through the renamings of `Δ` and `Δ'`. -/
noncomputable def collapseFunctor : (int h2 (σ * σ') X).Obj ⥤ (int h2 σ' (int h2 σ X)).Obj where
  obj := collapseObj h1 h2 h3 h4
  map {Δ Δ'} f := (expand h1 h2 h3 h4).functor.preimage
    ((collapseIso h1 h2 h3 h4 Δ).hom ≫ f ≫ (collapseIso h1 h2 h3 h4 Δ').inv)
  map_id Δ := by simp
  map_comp f g := (expand h1 h2 h3 h4).functor.map_injective (by simp)

/-- **Paper I, Definition 4.17(2)**: Collapse restricts a morphism to each first-stage component.
For `f : Δ → Δ'` and an instance `u` of `Δ` in the first-stage component `D`, `Collapse(f)` sends
`D` to the component of `f(u)`, and its morphism at `D` sends `u` to `f(u)`. -/
theorem collapseFunctor_map_base_perm {Δ Δ' : (int h2 (σ * σ') X).Obj} (f : Δ ⟶ Δ')
    (D : CompIndex ((Marked.toElements h2 σ).obj (firstStage h4 Δ.toMarked)))
    (u : {v // component ((Marked.toElements h2 σ).obj (firstStage h4 Δ.toMarked)) v = D}) :
    ((collapseFunctor h1 h2 h3 h4).map f).base.perm D =
        component ((Marked.toElements h2 σ).obj (firstStage h4 Δ'.toMarked))
          ((Marked.Hom.base f).perm u.1) ∧
      ((((collapseFunctor h1 h2 h3 h4).map f).base.map D).base.perm u).1 =
        (Marked.Hom.base f).perm u.1 := by
  have h := congrArg (fun g => g.base.perm ⟨D, u⟩)
    ((expand h1 h2 h3 h4).functor.map_preimage
      ((collapseIso h1 h2 h3 h4 Δ).hom ≫ f ≫ (collapseIso h1 h2 h3 h4 Δ').inv))
  exact ⟨congrArg Sigma.fst h, congrArg (fun s => s.2.1) h⟩

/-- **Paper I, Definition 4.17(2)**: the morphism of instances of `Collapse(f)` at an instance `u`
of a first-stage component `D` is that of `f` at `u`. -/
theorem collapseFunctor_map_base_map_heq {Δ Δ' : (int h2 (σ * σ') X).Obj} (f : Δ ⟶ Δ')
    (D : CompIndex ((Marked.toElements h2 σ).obj (firstStage h4 Δ.toMarked)))
    (u : {v // component ((Marked.toElements h2 σ).obj (firstStage h4 Δ.toMarked)) v = D}) :
    HEq ((((collapseFunctor h1 h2 h3 h4).map f).base.map D).base.map u)
      ((Marked.Hom.base f).map u.1) := by
  have hg : (expand h1 h2 h3 h4).functor.map ((collapseFunctor h1 h2 h3 h4).map f) ≫
      (collapseIso h1 h2 h3 h4 Δ').hom = (collapseIso h1 h2 h3 h4 Δ).hom ≫ f := by
    change (expand h1 h2 h3 h4).functor.map ((expand h1 h2 h3 h4).functor.preimage
      ((collapseIso h1 h2 h3 h4 Δ).hom ≫ f ≫ (collapseIso h1 h2 h3 h4 Δ').inv)) ≫ _ = _
    rw [Functor.map_preimage]
    simp
  have h : (((collapseFunctor h1 h2 h3 h4).map f).base.map D).base.map u ≫
      (collapseMarkedHom h1 h2 h3 h4 Δ'.toMarked).base.map
        ⟨((collapseFunctor h1 h2 h3 h4).map f).base.perm D,
          (((collapseFunctor h1 h2 h3 h4).map f).base.map D).base.perm u⟩ =
      ((collapseMarkedHom h1 h2 h3 h4 Δ.toMarked).base.map ⟨D, u⟩ ≫
        (Marked.Hom.base f).map u.1) ≫ eqToHom _ :=
    IndexedFamily.Hom.map_eq_of_eq (congrArg Marked.Hom.base hg) ⟨D, u⟩
  have hB := collapseMarkedHom_base_map h1 h2 h3 h4 Δ'.toMarked
    ⟨((collapseFunctor h1 h2 h3 h4).map f).base.perm D,
      (((collapseFunctor h1 h2 h3 h4).map f).base.map D).base.perm u⟩
  have hC := collapseMarkedHom_base_map h1 h2 h3 h4 Δ.toMarked ⟨D, u⟩
  rw [hB, hC] at h
  exact (heq_of_eq ((Category.comp_id _).symm.trans h)).trans
    ((comp_eqToHom_heq _ _).trans (heq_of_eq (Category.id_comp _)))

/-- `Expand ∘ Collapse` is the identity, by the renamings `(D, u) ↦ u`. -/
noncomputable def collapseExpandIso :
    collapseFunctor h1 h2 h3 h4 ⋙ (expand h1 h2 h3 h4).functor ≅ 𝟭 (int h2 (σ * σ') X).Obj :=
  NatIso.ofComponents (collapseIso h1 h2 h3 h4) fun f => by simp [collapseFunctor]

/-- `Collapse ∘ Expand` is the identity, by the morphisms whose expansions are the renamings. -/
noncomputable def expandCollapseIso :
    (expand h1 h2 h3 h4).functor ⋙ collapseFunctor h1 h2 h3 h4 ≅
      𝟭 (int h2 σ' (int h2 σ X)).Obj :=
  NatIso.ofComponents
    (fun Γ => (expand h1 h2 h3 h4).functor.preimageIso
      (collapseIso h1 h2 h3 h4 ((expand h1 h2 h3 h4).functor.obj Γ)))
    fun g => (expand h1 h2 h3 h4).functor.map_injective (by simp [collapseFunctor])

/-- The expansion of a component of `expandCollapseIso` is the renaming `(D, u) ↦ u`. -/
theorem map_expandCollapseIso_hom (Γ : (int h2 σ' (int h2 σ X)).Obj) :
    (expand h1 h2 h3 h4).functor.map ((expandCollapseIso h1 h2 h3 h4).hom.app Γ) =
      (collapseExpandIso h1 h2 h3 h4).hom.app ((expand h1 h2 h3 h4).functor.obj Γ) :=
  (expand h1 h2 h3 h4).functor.map_preimage _

/-- **Paper I, Theorem 4.18(3)**: `Collapse(Expand(Γ))` is `Γ` with each instance `j` renamed
`{j} × V_j` and each instance `v` of `Γ_j` renamed `(j, v)`: the component of
`expandCollapseIso` at `Γ` sends the first-stage component `D` of an instance `u = (j, v)` of
`Expand(Γ)` to `j`, and its morphism at `D` sends `u` to `v`. -/
theorem expandCollapseIso_hom_app_renames (Γ : (int h2 σ' (int h2 σ X)).Obj)
    (D : CompIndex ((Marked.toElements h2 σ).obj
      (firstStage h4 ((expand h1 h2 h3 h4).functor.obj Γ).toMarked)))
    (u : {v // component ((Marked.toElements h2 σ).obj
      (firstStage h4 ((expand h1 h2 h3 h4).functor.obj Γ).toMarked)) v = D}) :
    ((expandCollapseIso h1 h2 h3 h4).hom.app Γ).base.perm D = u.1.1 ∧
      HEq ((((expandCollapseIso h1 h2 h3 h4).hom.app Γ).base.map D).base.perm u) u.1.2 := by
  have h := congrArg (fun f => f.base.perm ⟨D, u⟩) (map_expandCollapseIso_hom h1 h2 h3 h4 Γ)
  exact Sigma.ext_iff.1 h

/-- **Paper I, Theorem 4.18(3)**: the renamings of `Collapse(Expand(Γ))` have identity morphisms of
instances. -/
theorem expandCollapseIso_hom_app_map_heq (Γ : (int h2 σ' (int h2 σ X)).Obj)
    (D : CompIndex ((Marked.toElements h2 σ).obj
      (firstStage h4 ((expand h1 h2 h3 h4).functor.obj Γ).toMarked)))
    (u : {v // component ((Marked.toElements h2 σ).obj
      (firstStage h4 ((expand h1 h2 h3 h4).functor.obj Γ).toMarked)) v = D}) :
    HEq ((((expandCollapseIso h1 h2 h3 h4).hom.app Γ).base.map D).base.map u)
      (𝟙 (((expand h1 h2 h3 h4).functor.obj Γ).toMarked.y.member u.1)) :=
  (heq_of_eq (IndexedFamily.Hom.map_eq_of_eq
    (congrArg Marked.Hom.base (map_expandCollapseIso_hom h1 h2 h3 h4 Γ)) ⟨D, u⟩)).trans
    ((comp_eqToHom_heq _ _).trans (heq_of_eq (Category.comp_id _)))

/-- **Collapse as a map over `R_k`** (Paper I, Theorem 4.18(3)), by the shared core's
quasi-inverse: its bijections on residuals make the renamings morphisms over `R_k`, and they are
the text's `(u, q) ↦ (D, (u, q))` (`collapse_pos`). -/
noncomputable def collapse : MapOver (int h2 (σ * σ') X) (int h2 σ' (int h2 σ X)) :=
  (expand h1 h2 h3 h4).quasiInverse (collapseFunctor h1 h2 h3 h4) (collapseExpandIso h1 h2 h3 h4)

/-- The renamings `(D, u) ↦ u`, `collapseExpandIso`, make `Expand ∘ Collapse` isomorphic over `R_k`
to the identity. -/
theorem collapse_comp_expand_by :
    ((collapse h1 h2 h3 h4).comp (expand h1 h2 h3 h4)).IsoOverBy
      (Contraction.MapOver.id _) (collapseExpandIso h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)) :=
  Contraction.MapOver.quasiInverse_comp_isoOverBy _ _ _

/-- **Paper I, Theorem 4.18(3)**: `Expand ∘ Collapse` is isomorphic over `R_k` to the identity, by
the renamings `(D, u) ↦ u` (`collapse_comp_expand_by`, `collapseMarkedHom_renames`). -/
theorem collapse_comp_expand :
    ((collapse h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).comp (expand h1 h2 h3 h4)).IsoOver
      (Contraction.MapOver.id _) :=
  ⟨_, collapse_comp_expand_by h1 h2 h3 h4⟩

/-- **Paper I, Definition 4.17(2) and Theorem 4.18(3)**: Collapse's bijections on residuals are
`(u, q) ↦ (D, (u, q))`. Collapse sends a position `(u, q)` of `Δ` outside its matching to a
position of the instance `D` of `Collapse(Δ)`, the first-stage component of `u`, and that
position, read in `Δ`, is `(u, q)`. -/
theorem collapse_pos (Δ : (int h2 (σ * σ') X).Obj) (r : Unmatched Δ.toMarked.N) :
    ((collapse h1 h2 h3 h4).pos Δ r).1.1 =
        component ((Marked.toElements h2 σ).obj (firstStage h4 Δ.toMarked)) r.1.1 ∧
      compPos ((Marked.toElements h2 σ).obj (firstStage h4 Δ.toMarked))
        ((collapse h1 h2 h3 h4).pos Δ r).1.1 ((collapse h1 h2 h3 h4).pos Δ r).1.2.1 = r.1 := by
  have h : compPos ((Marked.toElements h2 σ).obj (firstStage h4 Δ.toMarked))
      ((collapse h1 h2 h3 h4).pos Δ r).1.1 ((collapse h1 h2 h3 h4).pos Δ r).1.2.1 = r.1 :=
    (posMap_collapseMarkedHom h1 h2 h3 h4 Δ.toMarked _ _).symm.trans
      (congrArg
        (fun f : (int h2 (σ * σ') X).over.proj.obj Δ ⟶ (int h2 (σ * σ') X).over.proj.obj Δ =>
          (f.toEquiv r).1)
        (collapse_comp_expand_by h1 h2 h3 h4 Δ))
  refine ⟨?_, h⟩
  rw [← congrArg Sigma.fst h]
  exact ((collapse h1 h2 h3 h4).pos Δ r).1.2.1.1.2.symm

/-- The morphisms whose expansions are the renamings, `expandCollapseIso`, make
`Collapse ∘ Expand` isomorphic over `R_k` to the identity. -/
theorem expand_comp_collapse_by :
    ((expand h1 h2 h3 h4).comp (collapse h1 h2 h3 h4)).IsoOverBy
      (Contraction.MapOver.id _) (expandCollapseIso h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)) :=
  Contraction.MapOver.comp_quasiInverse_isoOverBy _ _ _ _
    (map_expandCollapseIso_hom h1 h2 h3 h4)

/-- **Paper I, Theorem 4.18(3)**: `Collapse ∘ Expand` is isomorphic over `R_k` to the identity, by
the morphisms whose expansions are the renamings (`expand_comp_collapse_by`,
`map_expandCollapseIso_hom`). -/
theorem expand_comp_collapse :
    ((expand h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).comp (collapse h1 h2 h3 h4)).IsoOver
      (Contraction.MapOver.id _) :=
  ⟨_, expand_comp_collapse_by h1 h2 h3 h4⟩

end Collapse

/-! ## Expansion and collapse on marked matchings of families -/

section OnMarked

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {σ σ' : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- The bijections of `Merge ∘ E_σ'(Union)` on residuals are `(j, (v, r)) ↦ ((j, v), r)`. -/
theorem expandMarked_pos (z : K.Marked σ' (fam (int h2 σ X))) (r : Unmatched z.N) :
    ((expandMarked h1 h2 h3 h4).pos z r).1 = ⟨⟨r.1.1, r.1.2.1.1⟩, r.1.2.1.2⟩ :=
  rfl

/-- `Merge ∘ E_σ'(Union)` keeps weights and degrees. -/
theorem expandMarked_keeps : (expandMarked h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).Keeps :=
  (markedMap_keeps h2 σ' _ (unionMap_keeps h2 h3 h4)).comp (merge_keeps h1 h2 h4)

/-- The renaming `(D, u) ↦ u`, as an isomorphism from the expansion of the collapse of `Δ` onto
`Δ`, in `E_{σ·σ'}(Fam(X))`. The collapse is written `E_σ'(Cut)` of the split, the form of
`collapseMarkedObj` read in the groupoids over `R_k`. -/
noncomputable def collapseMarkedIso (Δ : (marked h2 (σ * σ') (fam X)).Obj) :
    (expandMarked h1 h2 h3 h4).functor.obj
        ((markedMap h2 σ' (cutMap h2 h3 h4)).functor.obj (split h1 h2 h4 Δ)) ≅ Δ :=
  (Groupoid.isoEquivHom _ _).symm (collapseMarkedHom h1 h2 h3 h4 Δ)

/-- The isomorphism `collapseMarkedIso` is the renaming `collapseMarkedHom`. -/
theorem collapseMarkedIso_hom (Δ : (marked h2 (σ * σ') (fam X)).Obj) :
    (collapseMarkedIso h1 h2 h3 h4 Δ).hom = collapseMarkedHom h1 h2 h3 h4 Δ :=
  rfl

/-- `Merge ∘ E_σ'(Union)` is essentially surjective: every object of `E_{σ·σ'}(Fam(X))` is the
expansion of its collapse, up to the renaming `(D, u) ↦ u`. -/
instance expandMarked_essSurj :
    (expandMarked h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor.EssSurj where
  mem_essImage Δ := ⟨(markedMap h2 σ' (cutMap h2 h3 h4)).functor.obj (split h1 h2 h4 Δ),
    ⟨collapseMarkedIso h1 h2 h3 h4 Δ⟩⟩

/-- `Merge ∘ E_σ'(Union)` is an equivalence of groupoids: full, faithful and essentially
surjective. -/
instance : (expandMarked h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor.IsEquivalence where

/-- **Expansion on marked matchings is an equivalence over `R_k`** (Paper I, proof of
Theorem 4.18): `Merge ∘ E_σ'(Union)`, from `E_σ'(Fam(Int_σ(X)))` to `E_{σ·σ'}(Fam(X))`. -/
theorem expandMarked_isEquivalence :
    (expandMarked h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).functor.IsEquivalence :=
  inferInstance

/-- **Collapse on marked matchings, as a functor** (Paper I, Definition 4.17(2)): a morphism
`f : Δ → Δ'` of `E_{σ·σ'}(Fam(X))` goes to the morphism whose expansion is `f` read through the
renamings of `Δ` and `Δ'`. -/
noncomputable def collapseMarkedFunctor :
    (marked h2 (σ * σ') (fam X)).Obj ⥤ (marked h2 σ' (fam (int h2 σ X))).Obj where
  obj Δ := (markedMap h2 σ' (cutMap h2 h3 h4)).functor.obj (split h1 h2 h4 Δ)
  map {Δ Δ'} f := (expandMarked h1 h2 h3 h4).functor.preimage
    ((collapseMarkedIso h1 h2 h3 h4 Δ).hom ≫ f ≫ (collapseMarkedIso h1 h2 h3 h4 Δ').inv)
  map_id Δ := by simp
  map_comp f g := (expandMarked h1 h2 h3 h4).functor.map_injective (by simp)

/-- On objects, collapse is `collapseMarkedObj`: `E_σ'(Cut)` after the inverse of `Merge`. -/
theorem collapseMarkedFunctor_obj (Δ : (marked h2 (σ * σ') (fam X)).Obj) :
    (collapseMarkedFunctor h1 h2 h3 h4).obj Δ = collapseMarkedObj h1 h2 h3 h4 Δ :=
  rfl

/-- **Paper I, Definition 4.17(2)**, on marked matchings: collapse restricts a morphism to each
first-stage component. For `f : Δ → Δ'` and an instance `u` of `Δ` in the first-stage component
`D`, the collapse of `f` sends `D` to the component of `f(u)`, and its morphism at `D` sends `u`
to `f(u)`. -/
theorem collapseMarkedFunctor_map_base_perm {Δ Δ' : (marked h2 (σ * σ') (fam X)).Obj}
    (f : Δ ⟶ Δ') (D : CompIndex ((Marked.toElements h2 σ).obj (firstStage h4 Δ)))
    (u : {v // component ((Marked.toElements h2 σ).obj (firstStage h4 Δ)) v = D}) :
    ((collapseMarkedFunctor h1 h2 h3 h4).map f).base.perm D =
        component ((Marked.toElements h2 σ).obj (firstStage h4 Δ'))
          ((Marked.Hom.base f).perm u.1) ∧
      ((((collapseMarkedFunctor h1 h2 h3 h4).map f).base.map D).base.perm u).1 =
        (Marked.Hom.base f).perm u.1 := by
  have h := congrArg (fun g => g.base.perm ⟨D, u⟩)
    ((expandMarked h1 h2 h3 h4).functor.map_preimage
      ((collapseMarkedIso h1 h2 h3 h4 Δ).hom ≫ f ≫ (collapseMarkedIso h1 h2 h3 h4 Δ').inv))
  exact ⟨congrArg Sigma.fst h, congrArg (fun s => s.2.1) h⟩

/-- **Paper I, Definition 4.17(2)**, on marked matchings: the morphism of instances of the
collapse of `f` at an instance `u` of a first-stage component `D` is that of `f` at `u`. -/
theorem collapseMarkedFunctor_map_base_map_heq {Δ Δ' : (marked h2 (σ * σ') (fam X)).Obj}
    (f : Δ ⟶ Δ') (D : CompIndex ((Marked.toElements h2 σ).obj (firstStage h4 Δ)))
    (u : {v // component ((Marked.toElements h2 σ).obj (firstStage h4 Δ)) v = D}) :
    HEq ((((collapseMarkedFunctor h1 h2 h3 h4).map f).base.map D).base.map u)
      ((Marked.Hom.base f).map u.1) := by
  have hg : (expandMarked h1 h2 h3 h4).functor.map ((collapseMarkedFunctor h1 h2 h3 h4).map f) ≫
      (collapseMarkedIso h1 h2 h3 h4 Δ').hom = (collapseMarkedIso h1 h2 h3 h4 Δ).hom ≫ f := by
    change (expandMarked h1 h2 h3 h4).functor.map ((expandMarked h1 h2 h3 h4).functor.preimage
      ((collapseMarkedIso h1 h2 h3 h4 Δ).hom ≫ f ≫ (collapseMarkedIso h1 h2 h3 h4 Δ').inv)) ≫
        _ = _
    rw [Functor.map_preimage]
    simp
  have h : (((collapseMarkedFunctor h1 h2 h3 h4).map f).base.map D).base.map u ≫
      (collapseMarkedHom h1 h2 h3 h4 Δ').base.map
        ⟨((collapseMarkedFunctor h1 h2 h3 h4).map f).base.perm D,
          (((collapseMarkedFunctor h1 h2 h3 h4).map f).base.map D).base.perm u⟩ =
      ((collapseMarkedHom h1 h2 h3 h4 Δ).base.map ⟨D, u⟩ ≫
        (Marked.Hom.base f).map u.1) ≫ eqToHom _ :=
    IndexedFamily.Hom.map_eq_of_eq (congrArg Marked.Hom.base hg) ⟨D, u⟩
  have hB := collapseMarkedHom_base_map h1 h2 h3 h4 Δ'
    ⟨((collapseMarkedFunctor h1 h2 h3 h4).map f).base.perm D,
      (((collapseMarkedFunctor h1 h2 h3 h4).map f).base.map D).base.perm u⟩
  have hC := collapseMarkedHom_base_map h1 h2 h3 h4 Δ ⟨D, u⟩
  rw [hB, hC] at h
  exact (heq_of_eq ((Category.comp_id _).symm.trans h)).trans
    ((comp_eqToHom_heq _ _).trans (heq_of_eq (Category.id_comp _)))

/-- Expansion after collapse, on marked matchings, is the identity, by the renamings
`(D, u) ↦ u`. -/
noncomputable def collapseExpandMarkedIso :
    collapseMarkedFunctor h1 h2 h3 h4 ⋙ (expandMarked h1 h2 h3 h4).functor ≅
      𝟭 (marked h2 (σ * σ') (fam X)).Obj :=
  NatIso.ofComponents (collapseMarkedIso h1 h2 h3 h4) fun f => by simp [collapseMarkedFunctor]

/-- Collapse after expansion, on marked matchings, is the identity, by the morphisms whose
expansions are the renamings. -/
noncomputable def expandCollapseMarkedIso :
    (expandMarked h1 h2 h3 h4).functor ⋙ collapseMarkedFunctor h1 h2 h3 h4 ≅
      𝟭 (marked h2 σ' (fam (int h2 σ X))).Obj :=
  NatIso.ofComponents
    (fun Γ => (expandMarked h1 h2 h3 h4).functor.preimageIso
      (collapseMarkedIso h1 h2 h3 h4 ((expandMarked h1 h2 h3 h4).functor.obj Γ)))
    fun g => (expandMarked h1 h2 h3 h4).functor.map_injective
      (by simp [collapseMarkedFunctor])

/-- The expansion of a component of `expandCollapseMarkedIso` is the renaming `(D, u) ↦ u`. -/
theorem map_expandCollapseMarkedIso_hom (Γ : (marked h2 σ' (fam (int h2 σ X))).Obj) :
    (expandMarked h1 h2 h3 h4).functor.map ((expandCollapseMarkedIso h1 h2 h3 h4).hom.app Γ) =
      (collapseExpandMarkedIso h1 h2 h3 h4).hom.app ((expandMarked h1 h2 h3 h4).functor.obj Γ) :=
  (expandMarked h1 h2 h3 h4).functor.map_preimage _

/-- The component at `Γ` of `expandCollapseMarkedIso` sends the first-stage component `D` of an
instance `u = (j, v)` of the expansion of `Γ` to `j`, and its morphism at `D` sends `u` to `v`. -/
theorem expandCollapseMarkedIso_hom_app_renames (Γ : (marked h2 σ' (fam (int h2 σ X))).Obj)
    (D : CompIndex ((Marked.toElements h2 σ).obj
      (firstStage h4 ((expandMarked h1 h2 h3 h4).functor.obj Γ))))
    (u : {v // component ((Marked.toElements h2 σ).obj
      (firstStage h4 ((expandMarked h1 h2 h3 h4).functor.obj Γ))) v = D}) :
    ((expandCollapseMarkedIso h1 h2 h3 h4).hom.app Γ).base.perm D = u.1.1 ∧
      HEq ((((expandCollapseMarkedIso h1 h2 h3 h4).hom.app Γ).base.map D).base.perm u)
        u.1.2 := by
  have h := congrArg (fun f => f.base.perm ⟨D, u⟩)
    (map_expandCollapseMarkedIso_hom h1 h2 h3 h4 Γ)
  exact Sigma.ext_iff.1 h

/-- The renamings of the collapse of an expansion, on marked matchings, have identity morphisms
of instances. -/
theorem expandCollapseMarkedIso_hom_app_map_heq (Γ : (marked h2 σ' (fam (int h2 σ X))).Obj)
    (D : CompIndex ((Marked.toElements h2 σ).obj
      (firstStage h4 ((expandMarked h1 h2 h3 h4).functor.obj Γ))))
    (u : {v // component ((Marked.toElements h2 σ).obj
      (firstStage h4 ((expandMarked h1 h2 h3 h4).functor.obj Γ))) v = D}) :
    HEq ((((expandCollapseMarkedIso h1 h2 h3 h4).hom.app Γ).base.map D).base.map u)
      (𝟙 (((expandMarked h1 h2 h3 h4).functor.obj Γ).y.member u.1)) :=
  (heq_of_eq (IndexedFamily.Hom.map_eq_of_eq
    (congrArg Marked.Hom.base (map_expandCollapseMarkedIso_hom h1 h2 h3 h4 Γ)) ⟨D, u⟩)).trans
    ((comp_eqToHom_heq _ _).trans (heq_of_eq (Category.comp_id _)))

/-- **Collapse on marked matchings, as a map over `R_k`**, by the shared core's quasi-inverse: its
bijections on residuals make the renamings morphisms over `R_k`, and they are the text's
`(u, q) ↦ (D, (u, q))` (`collapseMarked_pos`). -/
noncomputable def collapseMarked :
    MapOver (marked h2 (σ * σ') (fam X)) (marked h2 σ' (fam (int h2 σ X))) :=
  (expandMarked h1 h2 h3 h4).quasiInverse (collapseMarkedFunctor h1 h2 h3 h4)
    (collapseExpandMarkedIso h1 h2 h3 h4)

/-- The renamings `(D, u) ↦ u` make expansion after collapse, on marked matchings, isomorphic
over `R_k` to the identity. -/
theorem collapseMarked_comp_expandMarked_by :
    ((collapseMarked h1 h2 h3 h4).comp (expandMarked h1 h2 h3 h4)).IsoOverBy
      (Contraction.MapOver.id _)
      (collapseExpandMarkedIso h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)) :=
  Contraction.MapOver.quasiInverse_comp_isoOverBy _ _ _

/-- Expansion after collapse, on marked matchings, is isomorphic over `R_k` to the identity. -/
theorem collapseMarked_comp_expandMarked :
    ((collapseMarked h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).comp
      (expandMarked h1 h2 h3 h4)).IsoOver (Contraction.MapOver.id _) :=
  ⟨_, collapseMarked_comp_expandMarked_by h1 h2 h3 h4⟩

/-- **Paper I, Definition 4.17(2)**, on marked matchings: collapse's bijections on residuals are
`(u, q) ↦ (D, (u, q))`. It sends a position `(u, q)` of `Δ` outside its matching to a position of
the instance `D` of the collapse, the first-stage component of `u`, and that position, read in
`Δ`, is `(u, q)`. -/
theorem collapseMarked_pos (Δ : K.Marked (σ * σ') (fam X)) (r : Unmatched Δ.N) :
    ((collapseMarked h1 h2 h3 h4).pos Δ r).1.1 =
        component ((Marked.toElements h2 σ).obj (firstStage h4 Δ)) r.1.1 ∧
      compPos ((Marked.toElements h2 σ).obj (firstStage h4 Δ))
        ((collapseMarked h1 h2 h3 h4).pos Δ r).1.1
        ((collapseMarked h1 h2 h3 h4).pos Δ r).1.2.1 = r.1 := by
  have h : compPos ((Marked.toElements h2 σ).obj (firstStage h4 Δ))
      ((collapseMarked h1 h2 h3 h4).pos Δ r).1.1 ((collapseMarked h1 h2 h3 h4).pos Δ r).1.2.1 =
      r.1 :=
    (posMap_collapseMarkedHom h1 h2 h3 h4 Δ _ _).symm.trans
      (congrArg
        (fun f : (marked h2 (σ * σ') (fam X)).over.proj.obj Δ ⟶
            (marked h2 (σ * σ') (fam X)).over.proj.obj Δ => (f.toEquiv r).1)
        (collapseMarked_comp_expandMarked_by h1 h2 h3 h4 Δ))
  refine ⟨?_, h⟩
  rw [← congrArg Sigma.fst h]
  exact ((collapseMarked h1 h2 h3 h4).pos Δ r).1.2.1.1.2.symm

/-- The morphisms whose expansions are the renamings make collapse after expansion, on marked
matchings, isomorphic over `R_k` to the identity. -/
theorem expandMarked_comp_collapseMarked_by :
    ((expandMarked h1 h2 h3 h4).comp (collapseMarked h1 h2 h3 h4)).IsoOverBy
      (Contraction.MapOver.id _)
      (expandCollapseMarkedIso h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)) :=
  Contraction.MapOver.comp_quasiInverse_isoOverBy _ _ _ _
    (map_expandCollapseMarkedIso_hom h1 h2 h3 h4)

/-- Collapse after expansion, on marked matchings, is isomorphic over `R_k` to the identity. -/
theorem expandMarked_comp_collapseMarked :
    ((expandMarked h1 h2 h3 h4 (σ := σ) (σ' := σ') (X := X)).comp
      (collapseMarked h1 h2 h3 h4)).IsoOver (Contraction.MapOver.id _) :=
  ⟨_, expandMarked_comp_collapseMarked_by h1 h2 h3 h4⟩

end OnMarked

/-! ## Naturality -/

section Naturality

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {σ σ' : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}
  {X' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- The union is natural in maps over `R_k`, as an equation of maps over `R_k`:
`Union ∘ Fam(Int_σ(G, a)) = E_σ(Fam(G, a)) ∘ Union`. -/
theorem unionMap_naturality_eq (F : MapOver X X') :
    (famMap (intMap F h2 σ)).comp (unionMap h2 h3 h4) =
      (unionMap h2 h3 h4).comp (markedMap h2 σ (famMap F)) :=
  MapOver.ext_pos (unionMap_naturality h2 h3 h4 F) fun A r => by
    have hN := eq_of_heq (congr_arg_heq Marked.N (unionMap_naturality_obj h2 h3 h4 F A) :)
    exact (Subtype.heq_iff_coe_eq fun s => Iff.of_eq (congrArg (fun N => ∀ t ∈ N, s ∉ t) hN)).2
      (unionMap_naturality_pos h2 h3 h4 F A r)

/-- `Merge` is natural in maps over `R_k`, as an equation of maps over `R_k`:
`Merge ∘ E_σ'(E_σ(G, a)) = E_{σ·σ'}(G, a) ∘ Merge`. -/
theorem merge_naturality_eq {Y : GroupoidOver.{u, v, w, w', y, y'} K} (F : MapOver X Y) :
    (markedMap h2 σ' (markedMap h2 σ F)).comp (merge h1 h2 h4) =
      (merge h1 h2 h4).comp (markedMap h2 (σ * σ') F) :=
  MapOver.ext_pos (merge_naturality h1 h2 h4 F) fun z r => by
    have hN := eq_of_heq (congr_arg_heq Marked.N (merge_naturality_obj h1 h2 h4 F z) :)
    exact (Subtype.heq_iff_coe_eq fun s => Iff.of_eq (congrArg (fun N => ∀ t ∈ N, s ∉ t) hN)).2
      (merge_naturality_pos h1 h2 h4 F z r)

/-- `Merge ∘ E_σ'(Union)` is natural in maps over `R_k`. -/
theorem expandMarked_naturality (F : MapOver X X') :
    (markedMap h2 σ' (famMap (intMap F h2 σ))).comp (expandMarked h1 h2 h3 h4) =
      (expandMarked h1 h2 h3 h4).comp (markedMap h2 (σ * σ') (famMap F)) := by
  rw [expandMarked, expandMarked, ← Contraction.MapOver.comp_assoc, ← markedMap_comp,
    unionMap_naturality_eq, markedMap_comp, Contraction.MapOver.comp_assoc, merge_naturality_eq,
    Contraction.MapOver.comp_assoc]

/-- **Paper I, Theorem 4.18(1)**: `Expand` is natural in maps `(G, a) : X → X'` over `R_k`:
`Expand ∘ Int_σ'(Int_σ(G, a)) = Int_{σ·σ'}(G, a) ∘ Expand` as maps over `R_k`. -/
theorem expand_naturality (F : MapOver X X') :
    (intMap (intMap F h2 σ) h2 σ').comp (expand h1 h2 h3 h4) =
      (expand h1 h2 h3 h4).comp (intMap F h2 (σ * σ')) := by
  rw [intMap_eq_intRestrict h2 (intMap F h2 σ) σ', intMap_eq_intRestrict h2 F (σ * σ'), expand,
    expand]
  exact (intRestrict_comp h2 _ _ _ _).trans
    ((intRestrict_congr h2 (expandMarked_naturality h1 h2 h3 h4 F) _ _).trans
      (intRestrict_comp h2 _ _ _ _).symm)

end Naturality

end ContractionSystem

end Contraction
