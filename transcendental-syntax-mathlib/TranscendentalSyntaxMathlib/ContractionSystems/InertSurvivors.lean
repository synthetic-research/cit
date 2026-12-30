import TranscendentalSyntaxMathlib.Algebra.CharacterInvariance
import TranscendentalSyntaxMathlib.Algebra.MapsOfSums
import TranscendentalSyntaxMathlib.ContractionSystems.MapsAndEquivalences
import TranscendentalSyntaxMathlib.ContractionSystems.Multiplicities

/-!
# Inert survivors and sums

Paper I (Structure) at main 2d3b8b5d, Section 4: Lemma 4.22 (Inert survivors, `lem:inert`,
STR-064) and Corollary 4.23 (Sums, `cor:sums`, STR-065), for every contraction system: the lemma
under (C1), the corollary under (C2) and `C/∅ = C`.

* **Lemma 4.22**: no position of the residual of an object of `E_σ(Y)`, or of `Int_σ(Y)`, has
  its type in `q` (`Marked.typ_res_not_mem_required`, `Execution.typ_res_not_mem_required`).
* **Corollary 4.23**: let `X` and `W` be groupoids over `R_k` such that no type of `W` is in `q`,
  and no type of `W` is complementary to a type of `W` (`Inert`) or of `X` (`InertAgainst`) by a
  pair with a mark. Two complementary types of `X + W`, one of them a type of `W`, have no mark
  (`marks_eq_zero_of_isRight`), so no pair of an execution on `X + W` has an end at an instance
  on `W` (`isRight_eq_false_of_mem_N`), and an execution with an instance on `W` is that instance
  alone, with no pair (`eq_of_isRight`). So an execution on `X + W` is the image of one on `X`
  under `Int_σ(inl)` or one instance, on an object of `W`, with no pair (`execution_sum_cases`,
  with `exists_intMapObj_inl_eq`); these steps use the conditions on marks alone,
  `InertAgainst σ W W` and `InertAgainst σ W X`. The inclusion with `ι_W` (`sumLone`), the
  copairing of `Int_σ(inl)` and of `ι_W` followed by `Int_σ(inr)`, is an equivalence over `R_k`
  `Int_σ(X) + W ≃ Int_σ(X + W)` (`sumLone_isEquivalence`) that keeps weights and degrees
  (`sumLone_keeps`); it is full and faithful whenever `W` is inert (`sumLone_full`,
  `sumLone_faithful`), and essentially surjective under the conditions of the corollary
  (`sumLone_essSurj`).
* **The selections `(A, R)`**: a set of two types of which one is not on `A` has no mark in
  `(A, R)` (`symbolSelection_marks_eq_zero`), so a groupoid `W` none of whose types is on `A` is
  inert for `(A, R)` (`inert_symbolSelection`) and inert against every groupoid
  (`inertAgainst_symbolSelection`): the conditions of the corollary for `(A, R)`.

Lean reads the text as for Lemma 4.19 (Lone instances, in `Multiplicities.lean`): selections give
marks to every pair of types, read only on the complementary pairs, and the index set `{1}` of a
lone instance is `PUnit`. `X` and `W` lie in one universe, which `Int_σ` keeps, so that
`Int_σ(X) + W` is defined. The corollary's sentence on stellar resolution is proved in
`Lists/ConfigurationAlgebra/StellarSums.lean`, through the selections `(A, R)` above; the
lemma's sentence on stellar resolution is not proved here.
-/

open CategoryTheory

open Contraction.GroupoidOver (inlOver inrOver)

universe u v w w' x x' y y'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

/-! ## Lemma 4.22 -/

section Survivors

variable {σ : Selection ℕ Ty} {Y : GroupoidOver.{u, v, w, w', x, x'} K}

/-- **Paper I, Lemma 4.22 (Inert survivors)**, for `E_σ(Y)`: under (C1), no position of the
residual of an object of `E_σ(Y)` has its type in `q`. Such a position lies in no pair, keeps its
type by (C1), and by completeness that type is not required. -/
theorem Marked.typ_res_not_mem_required (h1 : K.TypesKept) (z : K.Marked σ Y)
    (r : Unmatched z.N) : K.typ z.res r ∉ σ.required := fun hr => by
  rw [h1 z.isMatching z.res z.contract_eq] at hr
  obtain ⟨t, ht, hrt⟩ := z.complete r.1 hr
  exact r.2 t ht hrt

/-- **Paper I, Lemma 4.22 (Inert survivors)**, for `Int_σ(Y)`: under (C1), no position of the
residual of an execution on `Y` has its type in `q`. -/
theorem Execution.typ_res_not_mem_required (h1 : K.TypesKept) (Γ : Execution σ Y)
    (r : Unmatched Γ.toMarked.N) : K.typ Γ.toMarked.res r ∉ σ.required :=
  Γ.toMarked.typ_res_not_mem_required h1 r

end Survivors

/-! ## Corollary 4.23 -/

section Sums

/-- A groupoid `W` over `R_k` is **inert against** a groupoid `X` over `R_k` for a selection `σ`
(Paper I, Corollary 4.23) when no type of a configuration `C_w` is complementary to a type of a
configuration `C_x` with marks, for objects `w` of `W` and `x` of `X`. -/
def InertAgainst (σ : Selection ℕ Ty) (W : GroupoidOver.{u, v, w, w', x, x'} K)
    (X : GroupoidOver.{u, v, w, w', y, y'} K) : Prop :=
  ∀ (w : W.Obj) (x : X.Obj) (r : (W.over.proj.obj w).S) (r' : (X.over.proj.obj x).S),
    K.Compl (K.typ (W.over.proj.obj w).C r) (K.typ (X.over.proj.obj x).C r') →
      σ.marks s(K.typ (W.over.proj.obj w).C r, K.typ (X.over.proj.obj x).C r') = 0

/-- In every contraction system, a set of two types of which one is not on `A` has **no mark** in
the selection `(A, R)` (Paper I, Definition 4.7, STR-050). -/
theorem symbolSelection_marks_eq_zero (R : Set Ty) {A : Set Sym} {a : Ty}
    (ha : a ∉ K.typesOn A) (b : Ty) : (K.symbolSelection R A).marks s(a, b) = 0 := by
  classical
  by_cases h : K.Compl a b
  · rcases hs : K.sym a with _ | f
    · simp [symbolSelection, K.pairSym_mk_of_compl h, hs]
    · have hf : f ∉ A := fun hf => ha ⟨f, hf, hs⟩
      simp [symbolSelection, K.pairSym_mk_of_compl h, hs, hf]
  · simp [symbolSelection, K.pairSym_mk_of_not_compl h]

/-- A groupoid `W` over `R_k` none of whose types is on `A` is **inert** for the selection
`(A, R)` (Paper I, Corollary 4.23): `(A, R)` requires only types on `A`, and gives no mark to a
pair with a type of `W`. -/
theorem inert_symbolSelection (R : Set Ty) {A : Set Sym} {W : GroupoidOver.{u, v, w, w', x, x'} K}
    (hW : ∀ (w : W.Obj) (r : (W.over.proj.obj w).S),
      K.typ (W.over.proj.obj w).C r ∉ K.typesOn A) :
    Inert (K.symbolSelection R A) W :=
  ⟨fun w r h => hW w r (Set.mem_of_mem_inter_right h),
    fun w _ r _ _ => symbolSelection_marks_eq_zero R (hW w r) _⟩

/-- A groupoid `W` over `R_k` none of whose types is on `A` is **inert against** every groupoid
`X` over `R_k` for the selection `(A, R)` (Paper I, Corollary 4.23). -/
theorem inertAgainst_symbolSelection (R : Set Ty) {A : Set Sym}
    {W : GroupoidOver.{u, v, w, w', x, x'} K} (X : GroupoidOver.{u, v, w, w', y, y'} K)
    (hW : ∀ (w : W.Obj) (r : (W.over.proj.obj w).S),
      K.typ (W.over.proj.obj w).C r ∉ K.typesOn A) :
    InertAgainst (K.symbolSelection R A) W X :=
  fun w _ r _ _ => symbolSelection_marks_eq_zero R (hW w r) _

variable (h2 : K.Natural)
  (h0 : ∀ ⦃S : Type u⦄ [Finite S] (C : Conf S),
    K.contract C ∅ = some (K.transport (Unmatched.emptyEquiv S) C))
  {σ : Selection ℕ Ty} {X W : GroupoidOver.{u, v, w, w', max (u + 1) v x, max u x'} K}

/-- When no type of `W` is complementary to a type of `W` or of `X` by a pair with a mark (the
conditions of Corollary 4.23 on marks), two complementary types of `X + W`, one of them a type of
`W`, have no mark. -/
theorem marks_eq_zero_of_isRight (hWW : InertAgainst σ W W) (hXW : InertAgainst σ W X) :
    ∀ (s s' : X.Obj ⊕ W.Obj) (r : ((X.sum W).over.proj.obj s).S)
      (r' : ((X.sum W).over.proj.obj s').S), (s.isRight ∨ s'.isRight) →
      K.Compl (K.typ ((X.sum W).over.proj.obj s).C r)
        (K.typ ((X.sum W).over.proj.obj s').C r') →
      σ.marks s(K.typ ((X.sum W).over.proj.obj s).C r,
        K.typ ((X.sum W).over.proj.obj s').C r') = 0
  | .inl _, .inl _, _, _, h, _ => by simp at h
  | .inl x, .inr w, r, r', _, hc => by
    rw [Sym2.eq_swap]
    exact hXW w x r' r (K.compl_symm hc)
  | .inr w, .inl x, r, r', _, hc => hXW w x r r' hc
  | .inr w, .inr w', r, r', _, hc => hWW w w' r r' hc

/-- Under the conditions of Corollary 4.23 on marks, no pair of an execution on `X + W` has an end
at an instance on `W`: such a pair would join a type of `W` to a complementary type with a
mark. -/
theorem isRight_eq_false_of_mem_N (hWW : InertAgainst σ W W) (hXW : InertAgainst σ W X)
    (Δ : Execution σ (X.sum W)) {t} (ht : t ∈ Δ.toMarked.N) {a} (ha : a ∈ t) :
    (Δ.toMarked.y.member a.1).isRight = false := by
  obtain ⟨b, b', -, rfl, hc⟩ := Δ.toMarked.isMatching.1 t ht
  have h1 := Δ.toMarked.one_le _ ht
  have h3 := Δ.toMarked.le_marks _ ht
  rw [K.typ_prod, K.typ_prod] at hc
  have h5 : K.pairTypes ((fam (X.sum W)).over.proj.obj Δ.toMarked.y).C s(b, b') =
      s(K.typ ((X.sum W).over.proj.obj (Δ.toMarked.y.member b.1)).C b.2,
        K.typ ((X.sum W).over.proj.obj (Δ.toMarked.y.member b'.1)).C b'.2) :=
    (congrArg₂ (fun p q => s(p, q)) (K.typ_prod _ b) (K.typ_prod _ b') :)
  rw [Bool.eq_false_iff]
  intro hr
  have hor : (Δ.toMarked.y.member b.1).isRight ∨ (Δ.toMarked.y.member b'.1).isRight := by
    rcases Sym2.mem_iff.1 ha with rfl | rfl
    · exact Or.inl hr
    · exact Or.inr hr
  have hz := marks_eq_zero_of_isRight hWW hXW _ _ b.2 b'.2 hor hc
  rw [h5, hz] at h3
  omega

/-- **An execution on `X + W` with an instance on `W` is that instance alone, with no pair** (the
proof of Paper I, Corollary 4.23, under its conditions on marks): no pair has an end at one of
its instances on `W`, so, the execution being connected, every instance is on `W`, there is no
pair, and there is one instance. -/
theorem eq_of_isRight (hWW : InertAgainst σ W W) (hXW : InertAgainst σ W X)
    (Δ : Execution σ (X.sum W))
    {v₀ : Δ.toMarked.y.Index} (hv₀ : (Δ.toMarked.y.member v₀).isRight) :
    (∀ v, v = v₀) ∧ Δ.toMarked.N = ∅ := by
  have hQ : ∀ v v', Relation.EqvGen (IndexedFamily.Meets (GroupoidOver.positionsFunctor (X.sum W))
      Δ.toMarked.y Δ.toMarked.N) v v' →
      (Δ.toMarked.y.member v).isRight = (Δ.toMarked.y.member v').isRight := by
    intro v v' h
    induction h with
    | rel _ _ h =>
      obtain ⟨t, ht, p, hp, p', hp', rfl, rfl⟩ := h
      rw [isRight_eq_false_of_mem_N hWW hXW Δ ht hp, isRight_eq_false_of_mem_N hWW hXW Δ ht hp']
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hall : ∀ v, (Δ.toMarked.y.member v).isRight := fun v =>
    (hQ v₀ v (Δ.connected.2 v₀ v)).symm.trans hv₀
  have hN : Δ.toMarked.N = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
    obtain ⟨b, b', -, rfl, -⟩ := Δ.toMarked.isMatching.1 t ht
    have h := isRight_eq_false_of_mem_N hWW hXW Δ ht (Sym2.mem_mk_left b b')
    rw [hall] at h
    cases h
  refine ⟨fun v => ?_, hN⟩
  have h := Δ.connected.2 v v₀
  rw [hN] at h
  exact IndexedFamily.eq_of_eqvGen_meets_empty h

/-- An execution on `X + W` whose family is the image of a family of `X` under `inl` is the image
of an execution on `X` under `Int_σ(inl)`, with the same pairs, marks and residual. -/
theorem exists_intMapObj_inl_eq (Δ : Execution σ (X.sum W)) (F : Family X)
    (hF : Δ.toMarked.y = famMapObj (Y := X.sum W) (inlOver X.over W.over) F) :
    ∃ Γ : Execution σ X, intMapObj (Y := X.sum W) (inlOver X.over W.over) h2 σ Γ = Δ := by
  obtain ⟨⟨y, N, c, res, hm, hce, hcomp, h1, hle, hz⟩, hconn⟩ := Δ
  dsimp only at hF
  subst hF
  exact ⟨⟨⟨F, N, c, res, hm, hce, hcomp, h1, hle, hz⟩, hconn⟩,
    Execution.ext (Marked.ext rfl (heq_of_eq (map_sym2Equiv_refl N))
      (heq_of_eq (funext fun t => congrArg c (congrFun Sym2.map_id t))))⟩

/-- **`Int_σ(X + W)` is the disjoint union of `Int_σ(X)` and of the lone instances of the objects
of `W`** (Paper I, Corollary 4.23): an execution on `X + W` either has all its instances on `X`,
and is then the image of an execution on `X` under `Int_σ(inl)`, or is one instance, on an object
of `W`, with no pair. Only the conditions on marks are used. -/
theorem execution_sum_cases (hWW : InertAgainst σ W W) (hXW : InertAgainst σ W X)
    (Δ : Execution σ (X.sum W)) :
    (∃ Γ : Execution σ X, intMapObj (Y := X.sum W) (inlOver X.over W.over) h2 σ Γ = Δ) ∨
      ∃ (v₀ : Δ.toMarked.y.Index) (w : W.Obj), Δ.toMarked.y.member v₀ = Sum.inr w ∧
        (∀ v, v = v₀) ∧ Δ.toMarked.N = ∅ := by
  by_cases h : ∃ v, (Δ.toMarked.y.member v).isRight
  · obtain ⟨v₀, hv₀⟩ := h
    obtain ⟨w, hw⟩ := Sum.isRight_iff.1 hv₀
    exact Or.inr ⟨v₀, w, hw, eq_of_isRight hWW hXW Δ hv₀⟩
  · have hB : ∀ v, ∃ x, Δ.toMarked.y.member v = Sum.inl x := fun v => by
      rcases hm : Δ.toMarked.y.member v with x | w
      · exact ⟨x, rfl⟩
      · exact absurd ⟨v, by simp [hm]⟩ h
    choose toX htoX using hB
    exact Or.inl (exists_intMapObj_inl_eq h2 Δ ⟨Δ.toMarked.y.Index, toX⟩
      (congrArg (fun m => (⟨Δ.toMarked.y.Index, m⟩ : Family (X.sum W))) (funext htoX)))

/-- **The inclusion with `ι_W`** (Paper I, Corollary 4.23): the map `Int_σ(X) + W → Int_σ(X + W)`
over `R_k` that is `Int_σ(inl)` on `Int_σ(X)`, and `ι_W` (Lemma 4.19) followed by `Int_σ(inr)` on
`W`. -/
noncomputable def sumLone (hW : Inert σ W) :
    MapOver ((int h2 σ X).sum W) (int h2 σ (X.sum W)) :=
  MapOver.copair (intMap (Y := X.sum W) (inlOver X.over W.over) h2 σ)
    ((lone h2 h0 hW).comp (intMap (Y := X.sum W) (inrOver X.over W.over) h2 σ))

/-- The inclusion with `ι_W` keeps weights and degrees (Paper I, Corollary 4.23). -/
theorem sumLone_keeps (hW : Inert σ W) : (sumLone h2 h0 (X := X) hW).Keeps :=
  MapOver.copair_keeps (intMap_keeps _ h2 σ ⟨fun _ => rfl, fun _ => rfl⟩)
    ((lone_keeps h2 h0 hW).comp (intMap_keeps _ h2 σ ⟨fun _ => rfl, fun _ => rfl⟩))

/-- The inclusion with `ι_W` is faithful: so are `Int_σ(inl)`, `ι_W` and `Int_σ(inr)`, and no
morphism joins the two parts of `Int_σ(X) + W`. -/
instance sumLone_faithful (hW : Inert σ W) : (sumLone h2 h0 (X := X) hW).functor.Faithful := by
  have : (Contraction.MapOver.functor (X := X.over) (X' := (X.sum W).over)
      (inlOver X.over W.over)).Faithful := (fullyFaithfulSumInl X.Obj W.Obj).faithful
  have : (Contraction.MapOver.functor (X := W.over) (X' := (X.sum W).over)
      (inrOver X.over W.over)).Faithful := (fullyFaithfulSumInr X.Obj W.Obj).faithful
  have := lone_faithful h2 h0 hW
  have := intMap_faithful h2 σ (Y := X.sum W) (inlOver X.over W.over)
  have := intMap_faithful h2 σ (Y := X.sum W) (inrOver X.over W.over)
  have : ((lone h2 h0 hW).comp
      (intMap (Y := X.sum W) (inrOver X.over W.over) h2 σ)).functor.Faithful :=
    inferInstanceAs ((lone h2 h0 hW).functor ⋙
      (intMap (Y := X.sum W) (inrOver X.over W.over) h2 σ).functor).Faithful
  exact MapOver.faithful_copair

/-- The inclusion with `ι_W` is full: so are `Int_σ(inl)`, `ι_W` and `Int_σ(inr)`, and no
morphism joins an execution on `X` to the lone instance of an object of `W`, since an execution
has an instance. -/
instance sumLone_full (hW : Inert σ W) : (sumLone h2 h0 (X := X) hW).functor.Full := by
  have : (Contraction.MapOver.functor (X := X.over) (X' := (X.sum W).over)
      (inlOver X.over W.over)).Full := (fullyFaithfulSumInl X.Obj W.Obj).full
  have : (Contraction.MapOver.functor (X := W.over) (X' := (X.sum W).over)
      (inrOver X.over W.over)).Full := (fullyFaithfulSumInr X.Obj W.Obj).full
  have := lone_full h2 h0 hW
  have := intMap_full h2 σ (Y := X.sum W) (inlOver X.over W.over)
  have := intMap_full h2 σ (Y := X.sum W) (inrOver X.over W.over)
  have : ((lone h2 h0 hW).comp
      (intMap (Y := X.sum W) (inrOver X.over W.over) h2 σ)).functor.Full :=
    inferInstanceAs ((lone h2 h0 hW).functor ⋙
      (intMap (Y := X.sum W) (inrOver X.over W.over) h2 σ).functor).Full
  refine MapOver.full_copair fun Γ w => ⟨fun f => ?_⟩
  obtain ⟨v₀⟩ := Γ.connected.1
  exact PEmpty.elim (IndexedFamily.Hom.map (Marked.Hom.base f) v₀)

/-- The inclusion with `ι_W` reaches every execution on `X + W` up to isomorphism, by
`execution_sum_cases`. -/
theorem sumLone_essSurj (hW : Inert σ W) (hXW : InertAgainst σ W X) :
    (sumLone h2 h0 (X := X) hW).functor.EssSurj where
  mem_essImage Δ := by
    rcases execution_sum_cases h2 hW.2 hXW Δ with ⟨Γ, rfl⟩ | ⟨v₀, w, hw, hall, hN⟩
    · exact ⟨Sum.inl Γ, ⟨Iso.refl _⟩⟩
    · let perm : PUnit.{u + 1} ≃ Δ.toMarked.y.Index :=
        ⟨fun _ => v₀, fun _ => PUnit.unit, fun _ => rfl, fun v => (hall v).symm⟩
      let f : Marked.Hom ((sumLone h2 h0 hW).functor.obj (Sum.inr w)).toMarked Δ.toMarked :=
        ⟨IndexedFamily.Hom.mk perm fun _ => eqToHom hw.symm, by rw [hN]; rfl,
          fun _ => Δ.toMarked.eq_zero _ (by rw [hN]; exact Finset.notMem_empty _)⟩
      exact ⟨Sum.inr w, ⟨(Groupoid.isoEquivHom _ _).symm f⟩⟩

/-- **Paper I, Corollary 4.23 (Sums)**: when no type of `W` is in `q`, and no type of `W` is
complementary to a type of `X` or of `W` by a pair with a mark, the inclusion with `ι_W` is an
equivalence over `R_k` `Int_σ(X) + W ≃ Int_σ(X + W)`; it keeps weights and degrees
(`sumLone_keeps`). -/
theorem sumLone_isEquivalence (hW : Inert σ W) (hXW : InertAgainst σ W X) :
    (sumLone h2 h0 (X := X) hW).functor.IsEquivalence where
  faithful := sumLone_faithful h2 h0 hW
  full := sumLone_full h2 h0 hW
  essSurj := sumLone_essSurj h2 h0 hW hXW

end Sums

end ContractionSystem

end Contraction
