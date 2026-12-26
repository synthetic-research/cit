import Mathlib.Data.Finset.Preimage
import TranscendentalSyntaxMathlib.ContractionSystems.MarkedMatchings

/-!
# Staging one configuration

Paper I (Structure) at main 0e8f3800, Section 4.3: Theorem 4.13, *Staging one configuration*
(`thm:one-configuration`, STR-056), for selections `σ = (m, q)` and `σ'` of a contraction system
that satisfies (C1), (C2) and (C4), and a groupoid `Y` over `R_k`.

* (1) `merge`: **Merge** `E_σ'(E_σ(Y)) → E_{σ·σ'}(Y)`,
  `((y, N, c), N', c') ↦ (y, N ⊔ N', c ∪ (m + c'))`, `g ↦ g`, a map over `R_k` whose natural
  isomorphism is the canonical bijection `(S_y \ ⋃ N) \ ⋃ N' = S_y \ ⋃ (N ⊔ N')`
  (`merge_pos`): Paper I's `res(Merge(z)) = res(z)`. It is bijective on objects
  (`merge_bijective`), full and faithful (`merge_full`, `merge_faithful`), so an isomorphism of
  groupoids, and keeps weights and degrees (`merge_keeps`). Its inverse splits a matching by its
  marks: the pairs `λ` with `d(λ) ≤ m(λ)` are the first stage (`mem_N_iff_merge`,
  `firstN_mergeObj`), and `split` sends `(y, M, d)` to `(Δ_1, M_2, d - m)`, with the first stage
  `Δ_1` (`firstStage`) and the pairs `M_2` of the second stage, which `Merge` sends back to
  `(y, M, d)` (`mergeObj_split`), by the identity of `y` (`mergeSplitHom`). It commutes
  with the maps that a map `(G, a)` over `R_k` induces (`merge_naturality`), natural isomorphisms
  included (`merge_naturality_pos`).
* (2) `unit`, in `MarkedMatchings.lean`.
* (3) Merging is strictly associative and unital (`merge_assoc`, `merge_unit_left`,
  `merge_unit_right`). The functors compared there have targets `E_τ(Y)` for selections `τ` that
  are equal by Lemma 4.9(1) but not by definition, so these are heterogeneous equations of
  functors (`HEq`), obtained from the matchings and marks of every object (`Marked.functor_hext`).

Paper I reads `S \ ⋃ N` as a subset, so its equalities of residual positions, such as
`(S \ ⋃ N) \ ⋃ N' = S \ ⋃ (N ⊔ N')`, are literal. Here `S \ ⋃ N` is the subtype
`Unmatched N`, and these equalities are the canonical bijections that fix every position of `S`.

Locality (C3) is not used. The package declarations used are those of
`TranscendentalSyntaxMathlib/Algebra/Selections.lean` (the shared core's selections, here with
marks in `ℕ`), `TranscendentalSyntaxMathlib/ContractionSystems/MarkedMatchings.lean` and
`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`. No core declaration is used.
-/

namespace Contraction

open CategoryTheory

open scoped Classical

universe u v w w' x x' y y'

namespace Unmatched

variable {S : Type u}

theorem map_val_ne_of_mem {N : Finset (Sym2 S)} {t : Sym2 S} (ht : t ∈ N)
    (t' : Sym2 (Unmatched N)) : Sym2.map Subtype.val t' ≠ t := by
  induction t' using Sym2.ind with
  | _ a b =>
    intro h
    exact a.2 t ht (h ▸ Sym2.mem_map.2 ⟨a, Sym2.mem_mk_left _ _, rfl⟩)

theorem map_val_notMem {N : Finset (Sym2 S)} (t' : Sym2 (Unmatched N)) :
    Sym2.map Subtype.val t' ∉ N := fun h => map_val_ne_of_mem h t' rfl

theorem exists_map_val {N : Finset (Sym2 S)} {t : Sym2 S} (h : ∀ a ∈ t, ∀ t₀ ∈ N, a ∉ t₀) :
    ∃ t' : Sym2 (Unmatched N), Sym2.map Subtype.val t' = t := by
  induction t using Sym2.ind with
  | _ a b =>
    exact ⟨s(⟨a, fun t₀ h₀ => h a (Sym2.mem_mk_left _ _) t₀ h₀⟩,
      ⟨b, fun t₀ h₀ => h b (Sym2.mem_mk_right _ _) t₀ h₀⟩), rfl⟩

theorem map_val_injective (N : Finset (Sym2 S)) :
    Function.Injective (Sym2.map (Subtype.val : Unmatched N → S)) :=
  Sym2.map.injective Subtype.val_injective

theorem map_lift_map {S' : Type u} (s : S ≃ S') {N : Finset (Sym2 S)} {N' : Finset (Sym2 S')}
    (e : Unmatched N ≃ Unmatched N') (he : ∀ r, (e r).1 = s r.1)
    (N₂ : Finset (Sym2 (Unmatched N))) :
    (N₂.map (lift N)).map (sym2Equiv s).toEmbedding =
      (N₂.map (sym2Equiv e).toEmbedding).map (lift N') := by
  rw [Finset.map_map, Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun t =>
    ContractionSystem.sym2_map_comm _ _ _ _ (fun r => (he r).symm) t

end Unmatched

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

/-! ## The merged marks -/

section MergeMarks

variable (K) in
/-- The marks `c ∪ (m + c')` of `N ⊔ N'`: `c` on the pairs of `N`, `m(λ) + c'(λ)` on the pairs of
`N'`, read in `S`, and `0` elsewhere. -/
noncomputable def mergeMarks (σ : Selection ℕ Ty) {S : Type u} (C : Conf S) (N : Finset (Sym2 S))
    (c : Sym2 S → ℕ) (N₂ : Finset (Sym2 (Unmatched N))) (c₂ : Sym2 (Unmatched N) → ℕ)
    (t : Sym2 S) : ℕ :=
  c t + Function.extend (Sym2.map Subtype.val)
    (fun t' => if t' ∈ N₂ then σ.marks (K.pairTypes C (Sym2.map Subtype.val t')) + c₂ t' else 0)
    0 t

variable (σ : Selection ℕ Ty) {S : Type u} (C : Conf S) {N : Finset (Sym2 S)} (c : Sym2 S → ℕ)
  (N₂ : Finset (Sym2 (Unmatched N))) (c₂ : Sym2 (Unmatched N) → ℕ)

theorem mergeMarks_of_mem {t : Sym2 S} (ht : t ∈ N) : K.mergeMarks σ C N c N₂ c₂ t = c t := by
  rw [mergeMarks, Function.extend_apply' _ _ _ fun ⟨t', h⟩ => Unmatched.map_val_ne_of_mem ht t' h]
  rfl

theorem mergeMarks_map_val (hc : ∀ t ∉ N, c t = 0) (t' : Sym2 (Unmatched N)) :
    K.mergeMarks σ C N c N₂ c₂ (Sym2.map Subtype.val t') =
      if t' ∈ N₂ then σ.marks (K.pairTypes C (Sym2.map Subtype.val t')) + c₂ t' else 0 := by
  rw [mergeMarks, (Unmatched.map_val_injective N).extend_apply, hc _ (Unmatched.map_val_notMem t'),
    zero_add]

theorem mergeMarks_of_notMem_range {t : Sym2 S} (ht : ∀ t' : Sym2 (Unmatched N),
    Sym2.map Subtype.val t' ≠ t) : K.mergeMarks σ C N c N₂ c₂ t = c t := by
  rw [mergeMarks, Function.extend_apply' _ _ _ fun ⟨t', h⟩ => ht t' h]
  rfl

theorem mergeMarks_map {S' : Type u} (s : S ≃ S') (C' : Conf S') {N' : Finset (Sym2 S')}
    (c' : Sym2 S' → ℕ) (N₂' : Finset (Sym2 (Unmatched N'))) (c₂' : Sym2 (Unmatched N') → ℕ)
    (e : Unmatched N ≃ Unmatched N') (he : ∀ r, (e r).1 = s r.1)
    (hC : ∀ r, K.typ C' (s r) = K.typ C r) (hc : ∀ t, c' (Sym2.map s t) = c t)
    (hN₂ : N₂' = N₂.map (sym2Equiv e).toEmbedding) (hc₂ : ∀ t', c₂' (Sym2.map e t') = c₂ t')
    (t : Sym2 S) :
    K.mergeMarks σ C' N' c' N₂' c₂' (Sym2.map s t) = K.mergeMarks σ C N c N₂ c₂ t := by
  have hlift : ∀ t' : Sym2 (Unmatched N),
      Sym2.map s (Sym2.map Subtype.val t') = Sym2.map Subtype.val (Sym2.map e t') :=
    fun t' => sym2_map_comm _ _ _ _ (fun r => (he r).symm) t'
  have htypes : ∀ t' : Sym2 (Unmatched N), K.pairTypes C' (Sym2.map Subtype.val (Sym2.map e t')) =
      K.pairTypes C (Sym2.map Subtype.val t') := fun t' => by
    rw [← hlift]
    simp only [pairTypes, Sym2.map_map]
    congr 1
    funext r
    exact hC r
  by_cases h : ∃ t' : Sym2 (Unmatched N), Sym2.map Subtype.val t' = t
  · obtain ⟨t', rfl⟩ := h
    have hmem : Sym2.map e t' ∈ N₂.map (sym2Equiv e).toEmbedding ↔ t' ∈ N₂ :=
      Finset.mem_map' (sym2Equiv e).toEmbedding
    rw [mergeMarks, mergeMarks, hc, hlift, (Unmatched.map_val_injective N').extend_apply,
      (Unmatched.map_val_injective N).extend_apply, htypes, hc₂, hN₂]
    simp only [hmem]
  · have h' : ¬∃ t'' : Sym2 (Unmatched N'), Sym2.map Subtype.val t'' = Sym2.map s t := by
      rintro ⟨t'', ht''⟩
      refine h ⟨Sym2.map e.symm t'', ?_⟩
      apply (sym2Equiv s).injective
      rw [sym2Equiv_apply, sym2Equiv_apply, hlift, Sym2.map_map (g := ⇑e) (f := ⇑e.symm),
        Equiv.self_comp_symm, Sym2.map_id, id, ht'']
    rw [mergeMarks, mergeMarks, Function.extend_apply' _ _ _ h', Function.extend_apply' _ _ _ h,
      hc]
    rfl

end MergeMarks

/-! ## Merging two stages -/

theorem merge_map_N {S S' : Type u} (s : S ≃ S') {N : Finset (Sym2 S)} {N' : Finset (Sym2 S')}
    (N₂ : Finset (Sym2 (Unmatched N))) (N₂' : Finset (Sym2 (Unmatched N')))
    (e : Unmatched N ≃ Unmatched N') (he : ∀ r, (e r).1 = s r.1)
    (hN : N.map (sym2Equiv s).toEmbedding = N') (hN₂ : N₂.map (sym2Equiv e).toEmbedding = N₂') :
    (N ∪ N₂.map (Unmatched.lift N)).map (sym2Equiv s).toEmbedding =
      N' ∪ N₂'.map (Unmatched.lift N') := by
  rw [Finset.map_union, hN, Unmatched.map_lift_map s e he, hN₂]

section Merge

variable {σ σ' : Selection ℕ Ty} {Y : GroupoidOver.{u, v, w, w', x, x'} K}

namespace Marked

variable {h2 : K.Natural}

/-- The matching `N'` of the second stage of an object of `E_σ'(E_σ(Y))`, a set of pairs of
`S_y \ ⋃ N`. -/
abbrev N₂ (z : K.Marked σ' (marked h2 σ Y)) : Finset (Sym2 (Unmatched z.y.N)) := z.N

/-- The marks `c'` of the second stage. -/
abbrev c₂ (z : K.Marked σ' (marked h2 σ Y)) : Sym2 (Unmatched z.y.N) → ℕ := z.c

/-- The residual `(C_y/N)/N'` of the two stages. -/
abbrev res₂ (z : K.Marked σ' (marked h2 σ Y)) : Conf (Unmatched z.N₂) := z.res

theorem contract_eq₂ (z : K.Marked σ' (marked h2 σ Y)) : K.contract z.y.res z.N₂ = some z.res₂ :=
  z.contract_eq

theorem typ_res (h1 : K.TypesKept) (z : K.Marked σ Y) :
    K.typ z.res = K.typ (Y.over.proj.obj z.y).C ∘ Subtype.val :=
  h1 z.isMatching _ z.contract_eq

theorem pairTypes_res (h1 : K.TypesKept) (z : K.Marked σ Y) (t : Sym2 (Unmatched z.N)) :
    K.pairTypes z.res t = K.pairTypes (Y.over.proj.obj z.y).C (Sym2.map Subtype.val t) := by
  simp only [pairTypes, Sym2.map_map, typ_res h1 z]

/-- The merged matching `N ⊔ N'`, read in `S_y`. -/
noncomputable abbrev mergeN (z : K.Marked σ' (marked h2 σ Y)) :
    Finset (Sym2 (Y.over.proj.obj z.y.y).S) :=
  z.y.N ∪ z.N₂.map (Unmatched.lift z.y.N)

/-- A pair of the second stage has no end required by the first, by completeness. -/
theorem isFree_map_val (z : K.Marked σ Y) (t' : Sym2 (Unmatched z.N)) :
    IsFree σ.required (K.pairTypes (Y.over.proj.obj z.y).C (Sym2.map Subtype.val t')) := by
  intro a ha hq
  simp only [pairTypes, Sym2.map_map] at ha
  obtain ⟨r, _, rfl⟩ := Sym2.mem_map.1 ha
  obtain ⟨t, ht, hrt⟩ := z.complete r.1 hq
  exact r.2 t ht hrt

theorem mergeN_isMatching (h1 : K.TypesKept) (z : K.Marked σ' (marked h2 σ Y)) :
    K.IsMatching (Y.over.proj.obj z.y.y).C (mergeN z) := by
  have hres := typ_res h1 z.y
  refine ⟨fun t ht => ?_, fun t ht t' ht' hne a ha ha' => ?_⟩
  · rcases Finset.mem_union.1 ht with ht | ht
    · exact z.y.isMatching.1 t ht
    · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
      obtain ⟨a, b, hab, rfl, hc⟩ := z.isMatching.1 t₀ ht₀
      refine ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl, ?_⟩
      have ha := congrFun hres a
      have hb := congrFun hres b
      simp only [Function.comp] at ha hb
      rw [← ha, ← hb]
      exact hc
  · rcases Finset.mem_union.1 ht with ht | ht <;> rcases Finset.mem_union.1 ht' with ht' | ht'
    · exact z.y.isMatching.2 t ht t' ht' hne a ha ha'
    · obtain ⟨t₀, _, rfl⟩ := Finset.mem_map.1 ht'
      obtain ⟨r, _, rfl⟩ := Sym2.mem_map.1 ha'
      exact r.2 t ht ha
    · obtain ⟨t₀, _, rfl⟩ := Finset.mem_map.1 ht
      obtain ⟨r, _, rfl⟩ := Sym2.mem_map.1 ha
      exact r.2 t' ht' ha'
    · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
      obtain ⟨t₀', ht₀', rfl⟩ := Finset.mem_map.1 ht'
      obtain ⟨r, hr, rfl⟩ := Sym2.mem_map.1 ha
      obtain ⟨r', hr', he⟩ := Sym2.mem_map.1 ha'
      have : r' = r := Subtype.ext he
      subst this
      exact z.isMatching.2 t₀ ht₀ t₀' ht₀' (fun h => hne (by rw [h])) r' hr hr'

end Marked

open Marked in
/-- **The merged object** `(y, N ⊔ N', c ∪ (m + c'))` of `E_{σ·σ'}(Y)`, with the residual
`(C_y/N)/N'` read on `S_y \ ⋃ (N ⊔ N')`. -/
noncomputable def mergeObj (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
    (z : K.Marked σ' (marked h2 σ Y)) : K.Marked (σ * σ') Y where
  y := z.y.y
  N := mergeN z
  c := K.mergeMarks σ (Y.over.proj.obj z.y.y).C z.y.N z.y.c z.N₂ z.c₂
  res := K.transport (Unmatched.unionEquiv z.y.N z.N₂) z.res₂
  isMatching := mergeN_isMatching h1 z
  contract_eq := by
    rw [h4.2 (mergeN_isMatching h1 z), z.y.contract_eq, Option.bind_some, contract_eq₂,
      Option.map_some]
  complete r hr := by
    rcases (Set.mem_union _ _ _).1 hr with hr | hr
    · obtain ⟨t, ht, hrt⟩ := z.y.complete r hr
      exact ⟨t, Finset.mem_union_left _ ht, hrt⟩
    · by_cases hN : ∃ t ∈ z.y.N, r ∈ t
      · obtain ⟨t, ht, hrt⟩ := hN
        exact ⟨t, Finset.mem_union_left _ ht, hrt⟩
      · push Not at hN
        have hr' : K.typ z.y.res ⟨r, hN⟩ ∈ σ'.required := by
          rw [typ_res h1 z.y]
          exact hr
        obtain ⟨t', ht', hrt'⟩ := z.complete ⟨r, hN⟩ hr'
        exact ⟨Sym2.map Subtype.val t', Finset.mem_union_right _ (Finset.mem_map_of_mem _ ht'),
          Sym2.mem_map.2 ⟨_, hrt', rfl⟩⟩
  one_le t ht := by
    rcases Finset.mem_union.1 ht with ht | ht
    · rw [mergeMarks_of_mem _ _ _ _ _ ht]
      exact z.y.one_le t ht
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
      rw [Unmatched.lift_apply, mergeMarks_map_val _ _ _ _ _ z.y.eq_zero, ite_eq_left ht']
      exact (z.one_le t' ht').trans (Nat.le_add_left _ _)
  le_marks t ht := by
    rcases Finset.mem_union.1 ht with ht | ht
    · rw [mergeMarks_of_mem _ _ _ _ _ ht, Selection.mul_marks σ σ', Pi.add_apply]
      exact (z.y.le_marks t ht).trans (Nat.le_add_right _ _)
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
      rw [Unmatched.lift_apply, mergeMarks_map_val _ _ _ _ _ z.y.eq_zero, ite_eq_left ht',
        Selection.mul_marks σ σ', Pi.add_apply,
        Selection.freeMarks_of_isFree (isFree_map_val z.y t')]
      have h := z.le_marks t' ht'
      rw [show K.pairTypes ((marked h2 σ Y).over.proj.obj z.y).C t' =
        K.pairTypes (Y.over.proj.obj z.y.y).C (Sym2.map Subtype.val t') from
          pairTypes_res h1 z.y t'] at h
      exact Nat.add_le_add_left h _
  eq_zero t ht := by
    have h₁ : t ∉ z.y.N := fun h => ht (Finset.mem_union_left _ h)
    by_cases hr : ∃ t' : Sym2 (Unmatched z.y.N), Sym2.map Subtype.val t' = t
    · obtain ⟨t', rfl⟩ := hr
      rw [mergeMarks_map_val _ _ _ _ _ z.y.eq_zero]
      exact ite_eq_right fun h => ht (Finset.mem_union_right _ (Finset.mem_map_of_mem _ h))
    · rw [mergeMarks_of_notMem_range _ _ _ _ _ fun t' h => hr ⟨t', h⟩, z.y.eq_zero t h₁]

variable (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)

/-- Merging on morphisms: `g ↦ g`. -/
noncomputable def mergeHom {z z' : K.Marked σ' (marked h2 σ Y)} (f : z ⟶ z') :
    mergeObj h1 h2 h4 z ⟶ mergeObj h1 h2 h4 z' where
  base := f.base.base
  map_N := merge_map_N (Y.over.proj.map f.base.base).toEquiv z.N₂ z'.N₂ (Marked.resEquiv f.base)
    (fun _ => rfl) f.base.map_N f.map_N
  map_c t := mergeMarks_map σ _ _ _ _ (Y.over.proj.map f.base.base).toEquiv _ _ _ _
    (Marked.resEquiv f.base) (fun _ => rfl) (fun r => typ_toEquiv _ r) f.base.map_c
    f.map_N.symm f.map_c t

/-- The functor of `Merge`. -/
noncomputable def mergeFunctor : K.Marked σ' (marked h2 σ Y) ⥤ K.Marked (σ * σ') Y where
  obj := mergeObj h1 h2 h4
  map := mergeHom h1 h2 h4
  map_id _ := Marked.hom_ext rfl
  map_comp _ _ := Marked.hom_ext rfl

/-- **Merge** (Paper I, Theorem 4.13(1), `thm:one-configuration`, STR-056):
`E_σ'(E_σ(Y)) → E_{σ·σ'}(Y)`, `((y, N, c), N', c') ↦ (y, N ⊔ N', c ∪ (m + c'))`, `g ↦ g`, a map over
`R_k` whose natural isomorphism is the canonical bijection `(S_y \ ⋃ N) \ ⋃ N' = S_y \ ⋃ (N ⊔ N')`
(`merge_pos`). -/
noncomputable def merge : MapOver (marked h2 σ' (marked h2 σ Y)) (marked h2 (σ * σ') Y) where
  functor := mergeFunctor h1 h2 h4
  iso := NatIso.ofComponents
    (fun z => isoMk (X := (marked h2 σ' (marked h2 σ Y)).over.proj.obj z)
      (Y := (marked h2 (σ * σ') Y).over.proj.obj (mergeObj h1 h2 h4 z))
      (Unmatched.unionEquiv z.y.N z.N₂) rfl)
    fun _ => ContractionSystem.hom_ext <| Equiv.ext fun _ => Subtype.ext rfl

@[simp]
theorem merge_obj (z : K.Marked σ' (marked h2 σ Y)) :
    (merge h1 h2 h4).functor.obj z = mergeObj h1 h2 h4 z := rfl

@[simp]
theorem merge_map_base {z z' : K.Marked σ' (marked h2 σ Y)} (f : z ⟶ z') :
    ((merge h1 h2 h4).functor.map f).base = f.base.base := rfl

/-- The natural isomorphism of `Merge` is the canonical bijection
`(S_y \ ⋃ N) \ ⋃ N' = S_y \ ⋃ (N ⊔ N')`: Paper I's `res(Merge(z)) = res(z)`. -/
theorem merge_pos (z : K.Marked σ' (marked h2 σ Y)) (r : Unmatched z.N₂) :
    ((merge h1 h2 h4).pos z r).1 = r.1.1 := rfl

/-- `Merge` keeps weights and degrees. -/
theorem merge_keeps : (merge h1 h2 h4 (σ := σ) (σ' := σ') (Y := Y)).Keeps :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end Merge

/-! ## Merge is an isomorphism of groupoids -/

section Split

variable (σ : Selection ℕ Ty) {S : Type u} (C : Conf S) {N : Finset (Sym2 S)} (c : Sym2 S → ℕ)
  (N₂ : Finset (Sym2 (Unmatched N))) (c₂ : Sym2 (Unmatched N) → ℕ)

theorem disjoint_map_lift : Disjoint N (N₂.map (Unmatched.lift N)) :=
  Finset.disjoint_left.2 fun _ ht ht' => by
    obtain ⟨t', _, rfl⟩ := Finset.mem_map.1 ht'
    exact Unmatched.map_val_notMem t' ht

/-- In a merged matching, the pairs of the first stage are those with at most `m(λ)` marks. -/
theorem mem_first_iff (hc0 : ∀ t ∉ N, c t = 0) (hcle : ∀ t ∈ N, c t ≤ σ.marks (K.pairTypes C t))
    (hc₂1 : ∀ t' ∈ N₂, 1 ≤ c₂ t') {t : Sym2 S} (ht : t ∈ N ∪ N₂.map (Unmatched.lift N)) :
    t ∈ N ↔ K.mergeMarks σ C N c N₂ c₂ t ≤ σ.marks (K.pairTypes C t) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mergeMarks_of_mem _ _ _ _ _ h]
    exact hcle t h
  · rcases Finset.mem_union.1 ht with ht | ht
    · exact ht
    · exfalso
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
      rw [Unmatched.lift_apply, mergeMarks_map_val _ _ _ _ _ hc0, ite_eq_left ht'] at h
      have := hc₂1 t' ht'
      omega

theorem first_eq_filter (hc0 : ∀ t ∉ N, c t = 0)
    (hcle : ∀ t ∈ N, c t ≤ σ.marks (K.pairTypes C t)) (hc₂1 : ∀ t' ∈ N₂, 1 ≤ c₂ t') :
    (N ∪ N₂.map (Unmatched.lift N)).filter
      (fun t => K.mergeMarks σ C N c N₂ c₂ t ≤ σ.marks (K.pairTypes C t)) = N := by
  ext t
  rw [Finset.mem_filter]
  exact ⟨fun h => (mem_first_iff σ C c N₂ c₂ hc0 hcle hc₂1 h.1).2 h.2, fun h =>
    ⟨Finset.mem_union_left _ h,
      (mem_first_iff σ C c N₂ c₂ hc0 hcle hc₂1 (Finset.mem_union_left _ h)).1 h⟩⟩

theorem c_eq_ite (hc0 : ∀ t ∉ N, c t = 0) (t : Sym2 S) :
    c t = if t ∈ N then K.mergeMarks σ C N c N₂ c₂ t else 0 := by
  by_cases h : t ∈ N
  · rw [ite_eq_left h, mergeMarks_of_mem _ _ _ _ _ h]
  · rw [ite_eq_right h, hc0 t h]

theorem c₂_eq_ite (hc0 : ∀ t ∉ N, c t = 0) (hc₂0 : ∀ t' ∉ N₂, c₂ t' = 0)
    (t' : Sym2 (Unmatched N)) :
    c₂ t' = if t' ∈ N₂ then K.mergeMarks σ C N c N₂ c₂ (Sym2.map Subtype.val t') -
      σ.marks (K.pairTypes C (Sym2.map Subtype.val t')) else 0 := by
  rw [mergeMarks_map_val _ _ _ _ _ hc0]
  by_cases h : t' ∈ N₂
  · rw [ite_eq_left h, ite_eq_left h]
    omega
  · rw [ite_eq_right h, hc₂0 t' h]

end Split

theorem eq_some_of_map_transport {S S' : Type u} [Finite S] (e : S ≃ S') {o : Option (Conf S)}
    {D' : Conf S'} (h : o.map (K.transport e) = some D') : o = some (K.transport e.symm D') := by
  cases o with
  | none => simp at h
  | some D =>
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h, K.transport_symm_transport]

theorem isPair_map_val_iff {S : Type u} {C : Conf S} {N : Finset (Sym2 S)} {D : Conf (Unmatched N)}
    (hres : K.typ D = K.typ C ∘ Subtype.val) (t' : Sym2 (Unmatched N)) :
    K.IsPair C (Sym2.map Subtype.val t') ↔ K.IsPair D t' := by
  have hD : ∀ r, K.typ D r = K.typ C r.1 := fun r => congrFun hres r
  induction t' using Sym2.ind with
  | _ a b =>
    constructor
    · rintro ⟨a', b', hab, he, hc⟩
      rw [Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨a, b, fun h => hab (by rw [← h₁, ← h₂, h]), rfl, by rw [hD, hD, h₁, h₂]; exact hc⟩
      · exact ⟨a, b, fun h => hab (by rw [← h₁, ← h₂, h]), rfl, by
          rw [hD, hD, h₁, h₂]; exact K.compl_symm hc⟩
    · rintro ⟨a', b', hab, he, hc⟩
      refine ⟨a'.1, b'.1, fun h => hab (Subtype.ext h), by rw [he]; rfl, ?_⟩
      rwa [hD, hD] at hc

theorem merge_data_inj (σ : Selection ℕ Ty) {S : Type u} {C : Conf S} {N N' : Finset (Sym2 S)}
    {c c' : Sym2 S → ℕ} {N₂ : Finset (Sym2 (Unmatched N))} {N₂' : Finset (Sym2 (Unmatched N'))}
    {c₂ : Sym2 (Unmatched N) → ℕ} {c₂' : Sym2 (Unmatched N') → ℕ}
    (hc0 : ∀ t ∉ N, c t = 0) (hcle : ∀ t ∈ N, c t ≤ σ.marks (K.pairTypes C t))
    (hc₂1 : ∀ t' ∈ N₂, 1 ≤ c₂ t') (hc₂0 : ∀ t' ∉ N₂, c₂ t' = 0)
    (hc0' : ∀ t ∉ N', c' t = 0) (hcle' : ∀ t ∈ N', c' t ≤ σ.marks (K.pairTypes C t))
    (hc₂1' : ∀ t' ∈ N₂', 1 ≤ c₂' t') (hc₂0' : ∀ t' ∉ N₂', c₂' t' = 0)
    (hN : N ∪ N₂.map (Unmatched.lift N) = N' ∪ N₂'.map (Unmatched.lift N'))
    (hc : K.mergeMarks σ C N c N₂ c₂ = K.mergeMarks σ C N' c' N₂' c₂') :
    N = N' ∧ c = c' ∧ HEq N₂ N₂' ∧ HEq c₂ c₂' := by
  have hNN : N = N' := by
    rw [← first_eq_filter σ C c N₂ c₂ hc0 hcle hc₂1,
      ← first_eq_filter σ C c' N₂' c₂' hc0' hcle' hc₂1', hN, hc]
  subst hNN
  have hcc : c = c' := funext fun t => by
    rw [c_eq_ite σ C c N₂ c₂ hc0, c_eq_ite σ C c' N₂' c₂' hc0', hc]
  subst hcc
  have hNN₂ : N₂ = N₂' := by
    apply Finset.map_injective (Unmatched.lift N)
    rw [← Finset.union_sdiff_cancel_left (disjoint_map_lift N₂),
      ← Finset.union_sdiff_cancel_left (disjoint_map_lift N₂'), hN]
  subst hNN₂
  have hcc₂ : c₂ = c₂' := funext fun t' => by
    rw [c₂_eq_ite σ C c N₂ c₂ hc0 hc₂0, c₂_eq_ite σ C c N₂ c₂' hc0 hc₂0', hc]
  subst hcc₂
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩

section Bijective

variable (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged) {σ σ' : Selection ℕ Ty}
  {Y : GroupoidOver.{u, v, w, w', x, x'} K}

theorem mergeObj_injective :
    Function.Injective (mergeObj h1 h2 h4 (σ := σ) (σ' := σ') (Y := Y)) := by
  rintro ⟨⟨y, N, c, D, hm, hD, hq, hc1, hcle, hc0⟩, N₂, c₂, D₂, hm₂, hD₂, hq₂, hc₂1, hc₂le, hc₂0⟩
    ⟨⟨y', N', c', D', hm', hD', hq', hc1', hcle', hc0'⟩, N₂', c₂', D₂', hm₂', hD₂', hq₂', hc₂1',
      hc₂le', hc₂0'⟩ h
  simp only [mergeObj, Marked.mergeN, Marked.N₂, Marked.c₂, Marked.res₂, Marked.mk.injEq] at h
  obtain ⟨rfl, hN, hc, -⟩ := h
  obtain ⟨hNN, hcc, hNN₂, hcc₂⟩ := merge_data_inj σ (N := N) (N' := N') (N₂ := N₂) (N₂' := N₂')
    (c₂ := c₂) (c₂' := c₂') hc0 hcle hc₂1 hc₂0 hc0' hcle' hc₂1' hc₂0' (eq_of_heq hN) (eq_of_heq hc)
  exact Marked.ext (Marked.ext rfl (heq_of_eq hNN) (heq_of_eq hcc)) hNN₂ hcc₂

end Bijective

section Split

variable {σ σ' : Selection ℕ Ty} {Y : GroupoidOver.{u, v, w, w', x, x'} K}

/-- The first stage of an object of `E_{σ·σ'}(Y)`: its pairs `λ` with `d(λ) ≤ m(λ)`. -/
noncomputable def firstN (σ : Selection ℕ Ty) (w : K.Marked (σ * σ') Y) :
    Finset (Sym2 (Y.over.proj.obj w.y).S) :=
  w.N.filter fun t => w.c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t)

/-- The second stage of an object of `E_{σ·σ'}(Y)`, read on the positions outside the first. -/
noncomputable def secondN (σ : Selection ℕ Ty) (w : K.Marked (σ * σ') Y) :
    Finset (Sym2 (Unmatched (firstN σ w))) :=
  (w.N.filter fun t => σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t) < w.c t).preimage
    (Sym2.map Subtype.val) (Unmatched.map_val_injective _).injOn

theorem mem_secondN {w : K.Marked (σ * σ') Y} {t' : Sym2 (Unmatched (firstN σ w))} :
    t' ∈ secondN σ w ↔ Sym2.map Subtype.val t' ∈ w.N ∧
      σ.marks (K.pairTypes (Y.over.proj.obj w.y).C (Sym2.map Subtype.val t')) <
        w.c (Sym2.map Subtype.val t') := by
  rw [secondN, Finset.mem_preimage, Finset.mem_filter]

theorem mem_firstN {w : K.Marked (σ * σ') Y} {t : Sym2 (Y.over.proj.obj w.y).S} :
    t ∈ firstN σ w ↔ t ∈ w.N ∧ w.c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t) := by
  rw [firstN, Finset.mem_filter]

theorem disjoint_firstN {w : K.Marked (σ * σ') Y} {t : Sym2 (Y.over.proj.obj w.y).S} (ht : t ∈ w.N)
    (hle : ¬w.c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t)) :
    ∀ a ∈ t, ∀ t₀ ∈ firstN σ w, a ∉ t₀ := fun a ha t₀ ht₀ => by
  have ht₀' := mem_firstN.1 ht₀
  exact w.isMatching.2 t ht t₀ ht₀'.1 (fun h => hle (h ▸ ht₀'.2)) a ha

theorem firstN_union_secondN (w : K.Marked (σ * σ') Y) :
    firstN σ w ∪ (secondN σ w).map (Unmatched.lift (firstN σ w)) = w.N := by
  ext t
  constructor
  · intro ht
    rcases Finset.mem_union.1 ht with ht | ht
    · exact (mem_firstN.1 ht).1
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
      exact (mem_secondN.1 ht').1
  · intro ht
    by_cases hle : w.c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t)
    · exact Finset.mem_union_left _ (mem_firstN.2 ⟨ht, hle⟩)
    · obtain ⟨t', rfl⟩ := Unmatched.exists_map_val (disjoint_firstN ht hle)
      exact Finset.mem_union_right _
        (Finset.mem_map_of_mem _ (mem_secondN.2 ⟨ht, Nat.lt_of_not_le hle⟩))

/-- The pairs of the first stage form a matching, as pairs of the matching `M`. -/
theorem isMatching_firstN (w : K.Marked (σ * σ') Y) :
    K.IsMatching (Y.over.proj.obj w.y).C (firstN σ w) :=
  w.isMatching.subset fun _ ht => (mem_firstN.1 ht).1

/-- The pairs of the first stage with those of the second stage, read back on the positions of
`y`, form a matching: together they are `M`. -/
theorem isMatching_firstN_union_secondN (w : K.Marked (σ * σ') Y) :
    K.IsMatching (Y.over.proj.obj w.y).C
      (firstN σ w ∪ (secondN σ w).map (Unmatched.lift (firstN σ w))) := by
  rw [firstN_union_secondN]
  exact w.isMatching

/-- The pairs of both stages, contracted together, give the residual of `w`, read along their
equality with `M`. -/
theorem contract_firstN_union_secondN (w : K.Marked (σ * σ') Y) :
    K.contract (Y.over.proj.obj w.y).C
      (firstN σ w ∪ (secondN σ w).map (Unmatched.lift (firstN σ w))) =
        some (K.transport (Unmatched.congrEquiv (firstN_union_secondN w)).symm w.res) := by
  have h := K.contract_congr (Y.over.proj.obj w.y).C (firstN_union_secondN (σ := σ) w)
  rw [w.contract_eq] at h
  exact eq_some_of_map_transport _ h.symm

variable (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)

include h4 in
/-- By (C4), the pairs of the first stage of an object of `E_{σ·σ'}(Y)` are solvable. -/
theorem isSome_contract_firstN (w : K.Marked (σ * σ') Y) :
    (K.contract (Y.over.proj.obj w.y).C (firstN σ w)).isSome := by
  have h := (h4.2 (isMatching_firstN_union_secondN w)).symm.trans
    (contract_firstN_union_secondN w)
  cases hc : K.contract (Y.over.proj.obj w.y).C (firstN σ w)
  · rw [hc] at h
    exact absurd h (by simp)
  · rfl

/-- The residual `C_y/M_1` of the first stage, which exists by (C4). -/
noncomputable def firstRes (w : K.Marked (σ * σ') Y) : Conf (Unmatched (firstN σ w)) :=
  (K.contract (Y.over.proj.obj w.y).C (firstN σ w)).get (isSome_contract_firstN h4 w)

/-- The pairs of the first stage, contracted, give the residual `firstRes`. -/
theorem contract_firstN (w : K.Marked (σ * σ') Y) :
    K.contract (Y.over.proj.obj w.y).C (firstN σ w) = some (firstRes h4 w) :=
  (Option.some_get _).symm

include h1 in
/-- By (C1), the residual of the first stage keeps the types of the positions outside its
pairs. -/
theorem typ_firstRes (w : K.Marked (σ * σ') Y) :
    K.typ (firstRes h4 w) = K.typ (Y.over.proj.obj w.y).C ∘ Subtype.val :=
  h1 (isMatching_firstN w) _ (contract_firstN h4 w)

/-- **The first stage** `Δ_1 = (y, M_1, d|_{M_1})` of an object `(y, M, d)` of `E_{σ·σ'}(Y)`:
its pairs `M_1` with at most `m(λ)` marks (`firstN`), with their marks (Paper I, end of the proof
of Theorem 4.18). -/
noncomputable def firstStage (w : K.Marked (σ * σ') Y) : K.Marked σ Y where
  y := w.y
  N := firstN σ w
  c t := if w.c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t) then w.c t else 0
  res := firstRes h4 w
  isMatching := isMatching_firstN w
  contract_eq := contract_firstN h4 w
  complete r hr := by
    obtain ⟨t, ht, hrt⟩ := w.complete r (Set.mem_union_left _ hr)
    refine ⟨t, mem_firstN.2 ⟨ht, ?_⟩, hrt⟩
    have h := w.le_marks t ht
    rwa [Selection.mul_marks σ σ', Pi.add_apply,
      Selection.freeMarks_of_not_isFree (e := K.pairTypes (Y.over.proj.obj w.y).C t)
        (fun h' => h' _ (Sym2.mem_map.2 ⟨r, hrt, rfl⟩) hr), add_zero] at h
  one_le t ht := by
    have h := mem_firstN.1 ht
    rw [ite_eq_left h.2]
    exact w.one_le t h.1
  le_marks t ht := by
    have h := mem_firstN.1 ht
    rw [ite_eq_left h.2]
    exact h.2
  eq_zero t ht := by
    by_cases hle : w.c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t)
    · rw [ite_eq_left hle]
      exact w.eq_zero t fun h => ht (mem_firstN.2 ⟨h, hle⟩)
    · exact ite_eq_right hle

/-- **The inverse of `Merge`, on objects** (Paper I, end of the proof of Theorem 4.18):
`(y, M, d) ↦ (Δ_1, M_2, d - m)`, with the first stage `Δ_1` (`firstStage`) and the pairs
`M_2 = M \ M_1` of the second stage (`secondN`), read on the positions outside `M_1` and marked
`d(λ) - m(λ)`. -/
noncomputable def split (w : K.Marked (σ * σ') Y) : K.Marked σ' (marked h2 σ Y) where
  y := firstStage h4 w
  N := secondN σ w
  c (t' : Sym2 (Unmatched (firstN σ w))) := w.c (Sym2.map Subtype.val t') -
    σ.marks (K.pairTypes (Y.over.proj.obj w.y).C (Sym2.map Subtype.val t'))
  res := K.transport (Unmatched.unionEquiv (firstN σ w) (secondN σ w)).symm
    (K.transport (Unmatched.congrEquiv (firstN_union_secondN w)).symm w.res)
  isMatching := ⟨fun t' ht' => (isPair_map_val_iff (typ_firstRes h1 h4 w) t').1
      (w.isMatching.1 _ (mem_secondN.1 ht').1),
    fun t' ht' t'' ht'' hne a ha ha' => w.isMatching.2 _ (mem_secondN.1 ht').1 _
      (mem_secondN.1 ht'').1 (fun h => hne (Unmatched.map_val_injective _ h)) a.1
      (Sym2.mem_map.2 ⟨a, ha, rfl⟩) (Sym2.mem_map.2 ⟨a, ha', rfl⟩)⟩
  contract_eq := by
    have h := (h4.2 (isMatching_firstN_union_secondN w)).symm.trans
      (contract_firstN_union_secondN w)
    rw [contract_firstN h4 w, Option.bind_some] at h
    exact eq_some_of_map_transport _ h
  complete := fun (r : Unmatched (firstN σ w)) hr => by
    have hr₀ := congrFun (typ_firstRes h1 h4 w) r
    simp only [Function.comp] at hr₀
    have hr' : K.typ (Y.over.proj.obj w.y).C r.1 ∈ (σ * σ').required :=
      Set.mem_union_right _ (by rw [← hr₀]; exact hr)
    obtain ⟨t, ht, hrt⟩ := w.complete r.1 hr'
    have hle : ¬w.c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t) := fun hle =>
      r.2 t (mem_firstN.2 ⟨ht, hle⟩) hrt
    obtain ⟨t', rfl⟩ := Unmatched.exists_map_val (disjoint_firstN ht hle)
    refine ⟨t', mem_secondN.2 ⟨ht, Nat.lt_of_not_le hle⟩, ?_⟩
    obtain ⟨a, ha, hra⟩ := Sym2.mem_map.1 hrt
    rwa [show a = r from Subtype.ext hra] at ha
  one_le := fun (t' : Sym2 (Unmatched (firstN σ w))) ht' => Nat.sub_pos_of_lt (mem_secondN.1 ht').2
  le_marks := fun (t' : Sym2 (Unmatched (firstN σ w))) ht' => by
    have h₁ := w.le_marks _ (mem_secondN.1 ht').1
    rw [Selection.mul_marks σ σ', Pi.add_apply] at h₁
    have h₂ : Selection.freeMarks σ.required σ'.marks
        (K.pairTypes (Y.over.proj.obj w.y).C (Sym2.map Subtype.val t')) ≤
        σ'.marks (K.pairTypes (Y.over.proj.obj w.y).C (Sym2.map Subtype.val t')) := by
      by_cases hf :
          IsFree σ.required (K.pairTypes (Y.over.proj.obj w.y).C (Sym2.map Subtype.val t'))
      · rw [Selection.freeMarks_of_isFree hf]
      · rw [Selection.freeMarks_of_not_isFree hf]
        exact Nat.zero_le _
    have hT : K.pairTypes (firstRes h4 w) t' =
        K.pairTypes (Y.over.proj.obj w.y).C (Sym2.map Subtype.val t') := by
      simp only [pairTypes, Sym2.map_map, typ_firstRes h1 h4 w]
    show w.c (Sym2.map Subtype.val t') -
      σ.marks (K.pairTypes (Y.over.proj.obj w.y).C (Sym2.map Subtype.val t')) ≤
        σ'.marks (K.pairTypes (firstRes h4 w) t')
    rw [hT]
    omega
  eq_zero := fun (t' : Sym2 (Unmatched (firstN σ w))) ht' => by
    show w.c (Sym2.map Subtype.val t') -
      σ.marks (K.pairTypes (Y.over.proj.obj w.y).C (Sym2.map Subtype.val t')) = 0
    by_cases hw : Sym2.map Subtype.val t' ∈ w.N
    · have h : ¬σ.marks (K.pairTypes (Y.over.proj.obj w.y).C (Sym2.map Subtype.val t')) <
          w.c (Sym2.map Subtype.val t') := fun h => ht' (mem_secondN.2 ⟨hw, h⟩)
      omega
    · rw [w.eq_zero _ hw, Nat.zero_sub]

/-- The merged marks of the split are the marks: `d` on `M_1`, `m + (d - m) = d` on `M_2`. -/
theorem mergeMarks_split (w : K.Marked (σ * σ') Y) (t : Sym2 (Y.over.proj.obj w.y).S) :
    (mergeObj h1 h2 h4 (split h1 h2 h4 w)).c t = w.c t := by
  show K.mergeMarks σ (Y.over.proj.obj w.y).C (firstN σ w)
      (fun t => if w.c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t) then w.c t else 0)
      (secondN σ w) (fun t' => w.c (Sym2.map Subtype.val t') -
        σ.marks (K.pairTypes (Y.over.proj.obj w.y).C (Sym2.map Subtype.val t'))) t = w.c t
  have hc₁0 : ∀ t ∉ firstN σ w,
      (if w.c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t) then w.c t else 0) = 0 :=
    (firstStage h4 w).eq_zero
  by_cases ht₁ : t ∈ firstN σ w
  · rw [mergeMarks_of_mem _ _ _ _ _ ht₁, ite_eq_left (mem_firstN.1 ht₁).2]
  · by_cases hr : ∃ t' : Sym2 (Unmatched (firstN σ w)), Sym2.map Subtype.val t' = t
    · obtain ⟨t', rfl⟩ := hr
      rw [mergeMarks_map_val _ _ _ _ _ hc₁0]
      by_cases h₂ : t' ∈ secondN σ w
      · rw [ite_eq_left h₂]
        have := (mem_secondN.1 h₂).2
        omega
      · rw [ite_eq_right h₂]
        by_cases hw : Sym2.map Subtype.val t' ∈ w.N
        · exfalso
          refine h₂ (mem_secondN.2 ⟨hw, Nat.lt_of_not_le fun hle => ?_⟩)
          exact Unmatched.map_val_notMem t' (mem_firstN.2 ⟨hw, hle⟩)
        · exact (w.eq_zero _ hw).symm
    · rw [mergeMarks_of_notMem_range _ _ _ _ _ fun t' h => hr ⟨t', h⟩]
      have hw : t ∉ w.N := fun hw => by
        by_cases hle : w.c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj w.y).C t)
        · exact ht₁ (mem_firstN.2 ⟨hw, hle⟩)
        · obtain ⟨t', ht'⟩ := Unmatched.exists_map_val (disjoint_firstN hw hle)
          exact hr ⟨t', ht'⟩
      simp [w.eq_zero t hw]

/-- **`Merge` sends the split of `w` to `w`.** -/
theorem mergeObj_split (w : K.Marked (σ * σ') Y) : mergeObj h1 h2 h4 (split h1 h2 h4 w) = w :=
  Marked.ext rfl (heq_of_eq (firstN_union_secondN w))
    (heq_of_eq (funext (mergeMarks_split h1 h2 h4 w)))

theorem mergeObj_surjective :
    Function.Surjective (mergeObj h1 h2 h4 (σ := σ) (σ' := σ') (Y := Y)) :=
  fun w => ⟨split h1 h2 h4 w, mergeObj_split h1 h2 h4 w⟩

/-- `Merge` sends the split of `w` to `w` by the identity of `y`. -/
def mergeSplitHom (w : K.Marked (σ * σ') Y) : mergeObj h1 h2 h4 (split h1 h2 h4 w) ⟶ w where
  base := 𝟙 w.y
  map_N := by
    erw [Y.over.proj.map_id, id_toEquiv, map_sym2Equiv_refl]
    exact firstN_union_secondN w
  map_c t := by
    erw [Y.over.proj.map_id, id_toEquiv, Equiv.coe_refl, Sym2.map_id, id]
    exact (mergeMarks_split h1 h2 h4 w t).symm

end Split

section HomData

variable (σ : Selection ℕ Ty) {S S' : Type u} (s : S ≃ S') (C : Conf S) (C' : Conf S')
  {N : Finset (Sym2 S)} {N' : Finset (Sym2 S')} (c : Sym2 S → ℕ) (c' : Sym2 S' → ℕ)
  (N₂ : Finset (Sym2 (Unmatched N))) (N₂' : Finset (Sym2 (Unmatched N')))
  (c₂ : Sym2 (Unmatched N) → ℕ) (c₂' : Sym2 (Unmatched N') → ℕ)

theorem pairTypes_map_of_typ (hC : ∀ r, K.typ C' (s r) = K.typ C r) (t : Sym2 S) :
    K.pairTypes C' (Sym2.map s t) = K.pairTypes C t := by
  simp only [pairTypes, Sym2.map_map]
  congr 1
  funext r
  exact hC r

/-- A bijection that carries a merged matching and its marks onto another carries the first
stages onto each other, with their marks. -/
theorem merge_hom_first (hC : ∀ r, K.typ C' (s r) = K.typ C r)
    (hc0 : ∀ t ∉ N, c t = 0) (hcle : ∀ t ∈ N, c t ≤ σ.marks (K.pairTypes C t))
    (hc₂1 : ∀ t' ∈ N₂, 1 ≤ c₂ t')
    (hc0' : ∀ t ∉ N', c' t = 0) (hcle' : ∀ t ∈ N', c' t ≤ σ.marks (K.pairTypes C' t))
    (hc₂1' : ∀ t' ∈ N₂', 1 ≤ c₂' t')
    (hbN : (N ∪ N₂.map (Unmatched.lift N)).map (sym2Equiv s).toEmbedding =
      N' ∪ N₂'.map (Unmatched.lift N'))
    (hbc : ∀ t, K.mergeMarks σ C' N' c' N₂' c₂' (Sym2.map s t) = K.mergeMarks σ C N c N₂ c₂ t) :
    N.map (sym2Equiv s).toEmbedding = N' ∧ ∀ t, c' (Sym2.map s t) = c t := by
  have hm : ∀ t, σ.marks (K.pairTypes C' (Sym2.map s t)) = σ.marks (K.pairTypes C t) :=
    fun t => by rw [pairTypes_map_of_typ s C C' hC]
  have hunion : ∀ t, Sym2.map s t ∈ N' ∪ N₂'.map (Unmatched.lift N') ↔
      t ∈ N ∪ N₂.map (Unmatched.lift N) := fun t => by
    rw [← hbN]
    exact Finset.mem_map' (sym2Equiv s).toEmbedding
  have hmem : ∀ t, Sym2.map s t ∈ N' ↔ t ∈ N := fun t => by
    constructor
    · intro h
      have hu := (hunion t).1 (Finset.mem_union_left _ h)
      refine (mem_first_iff σ C c N₂ c₂ hc0 hcle hc₂1 hu).2 ?_
      rw [← hbc, ← hm]
      exact (mem_first_iff σ C' c' N₂' c₂' hc0' hcle' hc₂1' ((hunion t).2 hu)).1 h
    · intro h
      have hu := Finset.mem_union_left (N₂.map (Unmatched.lift N)) h
      refine (mem_first_iff σ C' c' N₂' c₂' hc0' hcle' hc₂1' ((hunion t).2 hu)).2 ?_
      rw [hbc, hm]
      exact (mem_first_iff σ C c N₂ c₂ hc0 hcle hc₂1 hu).1 h
  refine ⟨?_, fun t => ?_⟩
  · ext t''
    rw [Finset.mem_map_equiv, ← hmem]
    have h : Sym2.map s ((sym2Equiv s).symm t'') = t'' := (sym2Equiv s).apply_symm_apply t''
    rw [h]
  · rw [c_eq_ite σ C c N₂ c₂ hc0 t, c_eq_ite σ C' c' N₂' c₂' hc0' (Sym2.map s t), hbc]
    by_cases h : t ∈ N
    · rw [ite_eq_left h, ite_eq_left ((hmem t).2 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((hmem t).1 h')]

/-- ... and then the second stages onto each other, with their marks. -/
theorem merge_hom_second (e : Unmatched N ≃ Unmatched N') (he : ∀ r, (e r).1 = s r.1)
    (hC : ∀ r, K.typ C' (s r) = K.typ C r) (hc0 : ∀ t ∉ N, c t = 0) (hc₂0 : ∀ t' ∉ N₂, c₂ t' = 0)
    (hc0' : ∀ t ∉ N', c' t = 0) (hc₂0' : ∀ t' ∉ N₂', c₂' t' = 0)
    (hN : N.map (sym2Equiv s).toEmbedding = N')
    (hbN : (N ∪ N₂.map (Unmatched.lift N)).map (sym2Equiv s).toEmbedding =
      N' ∪ N₂'.map (Unmatched.lift N'))
    (hbc : ∀ t, K.mergeMarks σ C' N' c' N₂' c₂' (Sym2.map s t) = K.mergeMarks σ C N c N₂ c₂ t) :
    N₂.map (sym2Equiv e).toEmbedding = N₂' ∧ ∀ t', c₂' (Sym2.map e t') = c₂ t' := by
  have hN₂ : N₂.map (sym2Equiv e).toEmbedding = N₂' := by
    apply Finset.map_injective (Unmatched.lift N')
    rw [← Unmatched.map_lift_map s e he, ← Finset.union_sdiff_cancel_left (disjoint_map_lift N₂),
      Finset.map_sdiff, hbN, hN, Finset.union_sdiff_cancel_left (disjoint_map_lift N₂')]
  refine ⟨hN₂, fun t' => ?_⟩
  have hlift : Sym2.map Subtype.val (Sym2.map e t') = Sym2.map s (Sym2.map Subtype.val t') :=
    sym2_map_comm _ _ _ _ (fun r => he r) t'
  have hmem : Sym2.map e t' ∈ N₂' ↔ t' ∈ N₂ := by
    rw [← hN₂]
    exact Finset.mem_map' (sym2Equiv e).toEmbedding
  rw [c₂_eq_ite σ C c N₂ c₂ hc0 hc₂0 t', c₂_eq_ite σ C' c' N₂' c₂' hc0' hc₂0' (Sym2.map e t'),
    hlift, hbc, pairTypes_map_of_typ s C C' hC]
  by_cases h : t' ∈ N₂
  · rw [ite_eq_left h, ite_eq_left (hmem.2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hmem.1 h')]

end HomData

section FullyFaithful

variable (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged) {σ σ' : Selection ℕ Ty}
  {Y : GroupoidOver.{u, v, w, w', x, x'} K}

theorem exists_mergeHom {z z' : K.Marked σ' (marked h2 σ Y)}
    (b : mergeObj h1 h2 h4 z ⟶ mergeObj h1 h2 h4 z') :
    ∃ f : z ⟶ z', (mergeHom h1 h2 h4 f).base = b.base := by
  obtain ⟨hN, hc⟩ := merge_hom_first σ (Y.over.proj.map b.base).toEquiv (Y.over.proj.obj z.y.y).C
    (Y.over.proj.obj z'.y.y).C z.y.c z'.y.c z.N₂ z'.N₂ z.c₂ z'.c₂ (fun r => typ_toEquiv _ r)
    z.y.eq_zero z.y.le_marks z.one_le z'.y.eq_zero z'.y.le_marks z'.one_le b.map_N b.map_c
  let fbase : z.y ⟶ z'.y := ⟨b.base, hN, hc⟩
  obtain ⟨hN₂, hc₂⟩ := merge_hom_second σ (Y.over.proj.map b.base).toEquiv (Y.over.proj.obj z.y.y).C
    (Y.over.proj.obj z'.y.y).C z.y.c z'.y.c z.N₂ z'.N₂ z.c₂ z'.c₂ (Marked.resEquiv fbase)
    (fun _ => rfl)
    (fun r => typ_toEquiv _ r) z.y.eq_zero z.eq_zero z'.y.eq_zero z'.eq_zero hN b.map_N b.map_c
  exact ⟨⟨fbase, hN₂, hc₂⟩, rfl⟩

/-- `Merge` is full. -/
instance merge_full : (merge h1 h2 h4 (σ := σ) (σ' := σ') (Y := Y)).functor.Full :=
  ⟨fun b => by
    obtain ⟨f, hf⟩ := exists_mergeHom h1 h2 h4 b
    exact ⟨f, Marked.hom_ext hf⟩⟩

/-- `Merge` is faithful. -/
instance merge_faithful : (merge h1 h2 h4 (σ := σ) (σ' := σ') (Y := Y)).functor.Faithful :=
  ⟨fun h => by
    have hb := congrArg Marked.Hom.base h
    exact Marked.hom_ext (Marked.hom_ext hb)⟩

/-- **Theorem 4.13(1)** (Paper I, `thm:one-configuration`, STR-056): `Merge` is bijective on
objects; with `merge_full` and `merge_faithful` it is an isomorphism of groupoids. -/
theorem merge_bijective :
    Function.Bijective (merge h1 h2 h4 (σ := σ) (σ' := σ') (Y := Y)).functor.obj :=
  ⟨mergeObj_injective h1 h2 h4, mergeObj_surjective h1 h2 h4⟩

/-- In the merged object, the pairs of the first stage are those with at most `m(λ)` marks. -/
theorem mem_N_iff_merge (z : K.Marked σ' (marked h2 σ Y)) (t : Sym2 (Y.over.proj.obj z.y.y).S) :
    t ∈ z.y.N ↔ t ∈ (mergeObj h1 h2 h4 z).N ∧
      (mergeObj h1 h2 h4 z).c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj z.y.y).C t) := by
  have h := first_eq_filter σ (Y.over.proj.obj z.y.y).C z.y.c z.N₂ z.c₂ z.y.eq_zero
    z.y.le_marks z.one_le
  conv_lhs => rw [← h]
  exact Finset.mem_filter

/-- In the merged object, the pairs of the first stage, those with at most `m(λ)` marks, are the
pairs `N` of `z`. -/
theorem firstN_mergeObj (z : K.Marked σ' (marked h2 σ Y)) :
    firstN σ (mergeObj h1 h2 h4 z) = z.y.N :=
  first_eq_filter σ (Y.over.proj.obj z.y.y).C z.y.c z.N₂ z.c₂ z.y.eq_zero z.y.le_marks z.one_le

end FullyFaithful

/-! ## Naturality, associativity and units -/

namespace Marked

/-- Objects of `E_σ(Y)` and of `E_σ'(Y)`, for equal selections `σ = σ'`, are the same when they
have the same `y`, `N` and `c`. -/
theorem heq_of_sel {σ σ' : Selection ℕ Ty} {Y : GroupoidOver.{u, v, w, w', x, x'} K}
    (hσ : σ = σ') {z : K.Marked σ Y} {z' : K.Marked σ' Y} (hy : z.y = z'.y)
    (hN : HEq z.N z'.N) (hc : HEq z.c z'.c) : HEq z z' := by
  subst hσ
  exact heq_of_eq (ext hy hN hc)

/-- Two functors into `E_σ(Y)` and `E_σ'(Y)`, for equal selections `σ = σ'`, are the same when
they agree on objects and on the bases of morphisms. -/
theorem functor_hext {C : Type y} [Category.{y'} C] {σ σ' : Selection ℕ Ty}
    {Y : GroupoidOver.{u, v, w, w', x, x'} K} (hσ : σ = σ') {F : C ⥤ K.Marked σ Y}
    {G : C ⥤ K.Marked σ' Y} (hobj : ∀ c, HEq (F.obj c) (G.obj c))
    (hmap : ∀ {c c' : C} (f : c ⟶ c'), HEq (F.map f).base (G.map f).base) : HEq F G := by
  subst hσ
  exact heq_of_eq (Functor.hext (fun c => eq_of_heq (hobj c)) fun c c' f =>
    hom_hext (eq_of_heq (hobj c)) (eq_of_heq (hobj c')) (hmap f))

end Marked

section MarksAlong

variable (σ : Selection ℕ Ty) {S S' : Type u} (C : Conf S) {N : Finset (Sym2 S)}
  (c : Sym2 S → ℕ) (N₂ : Finset (Sym2 (Unmatched N))) (c₂ : Sym2 (Unmatched N) → ℕ)

/-- Merged marks vanish outside the merged matching. -/
theorem mergeMarks_eq_zero (hc : ∀ t ∉ N, c t = 0) {t : Sym2 S}
    (ht : t ∉ N ∪ N₂.map (Unmatched.lift N)) : K.mergeMarks σ C N c N₂ c₂ t = 0 := by
  by_cases hr : ∃ t' : Sym2 (Unmatched N), Sym2.map Subtype.val t' = t
  · obtain ⟨t', rfl⟩ := hr
    rw [mergeMarks_map_val _ _ _ _ _ hc, ite_eq_right fun h =>
      ht (Finset.mem_union_right _ (Finset.mem_map_of_mem _ h))]
  · rw [mergeMarks_of_notMem_range _ _ _ _ _ fun t' h => hr ⟨t', h⟩]
    exact hc t fun h => ht (Finset.mem_union_left _ h)

/-- The marks of a merged object, moved along a bijection `s` of positions as in `E_σ(G, a)`. -/
theorem mergeMarks_mapEquiv (s : S ≃ S') (C' : Conf S') (hC : ∀ r, K.typ C' (s r) = K.typ C r)
    (t : Sym2 S') :
    K.mergeMarks σ C' (N.map (sym2Equiv s).toEmbedding) (fun t => c (Sym2.map s.symm t))
        (N₂.map (sym2Equiv (Unmatched.mapEquiv s N)).toEmbedding)
        (fun t' => c₂ (Sym2.map (Unmatched.mapEquiv s N).symm t')) t =
      K.mergeMarks σ C N c N₂ c₂ (Sym2.map s.symm t) := by
  have h := mergeMarks_map σ C c N₂ c₂ s C' (fun t => c (Sym2.map s.symm t))
    (N₂.map (sym2Equiv (Unmatched.mapEquiv s N)).toEmbedding)
    (fun t' => c₂ (Sym2.map (Unmatched.mapEquiv s N).symm t')) (Unmatched.mapEquiv s N)
    (fun r => Unmatched.mapEquiv_apply_val s N r) hC
    (fun t => congrArg c ((sym2Equiv s).symm_apply_apply t)) rfl
    (fun t' => congrArg c₂ ((sym2Equiv _).symm_apply_apply t')) (Sym2.map s.symm t)
  rwa [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id] at h

end MarksAlong

section Naturality

variable (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged) {σ σ' : Selection ℕ Ty}
  {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
  (F : MapOver X Y)

/-- **Theorem 4.13(1)**, naturality on objects:
`Merge ∘ E_σ'(E_σ(G, a)) = E_{σ·σ'}(G, a) ∘ Merge`. -/
theorem merge_naturality_obj (z : K.Marked σ' (marked h2 σ X)) :
    (merge h1 h2 h4).functor.obj ((markedMap h2 σ' (markedMap h2 σ F)).functor.obj z) =
      (markedMap h2 (σ * σ') F).functor.obj ((merge h1 h2 h4).functor.obj z) :=
  Marked.ext rfl
    (heq_of_eq (merge_map_N (F.pos z.y.y) z.N₂ _ ((markedMap h2 σ F).pos z.y) (fun _ => rfl) rfl
      rfl).symm)
    (heq_of_eq (funext fun t => mergeMarks_mapEquiv σ (X.over.proj.obj z.y.y).C z.y.c z.N₂ z.c₂
      (F.pos z.y.y) (Y.over.proj.obj (F.functor.obj z.y.y)).C
      (fun r => typ_toEquiv (F.iso.hom.app z.y.y) r) t))

/-- **Theorem 4.13(1)**, naturality (Paper I, `thm:one-configuration`, STR-056):
`Merge ∘ E_σ'(E_σ(G, a)) = E_{σ·σ'}(G, a) ∘ Merge` as functors, for every map `(G, a)` over
`R_k`. -/
theorem merge_naturality :
    (markedMap h2 σ' (markedMap h2 σ F)).functor ⋙ (merge h1 h2 h4).functor =
      (merge h1 h2 h4).functor ⋙ (markedMap h2 (σ * σ') F).functor :=
  Functor.hext (merge_naturality_obj h1 h2 h4 F) fun z z' _ =>
    Marked.hom_hext (merge_naturality_obj h1 h2 h4 F z) (merge_naturality_obj h1 h2 h4 F z')
      HEq.rfl

/-- The natural isomorphisms of the two composites of `merge_naturality` agree: on the positions
of `S_{G y}`, both act as the component `a_y` of `(G, a)`. -/
theorem merge_naturality_pos (z : K.Marked σ' (marked h2 σ X)) (r : Unmatched z.N₂) :
    ((merge h1 h2 h4).pos ((markedMap h2 σ' (markedMap h2 σ F)).functor.obj z)
        ((markedMap h2 σ' (markedMap h2 σ F)).pos z r)).1 =
      ((markedMap h2 (σ * σ') F).pos ((merge h1 h2 h4).functor.obj z)
        ((merge h1 h2 h4).pos z r)).1 :=
  rfl

end Naturality

section AssocData

/-- `N ⊔ N'`, for pairs `N'` of positions outside `⋃ N`, read in `S`. It is stated once for every
`S`, so that its decidable equality on pairs is the one that `mergeN` uses (on a subtype of
positions, instance search would otherwise find another one). -/
noncomputable def unionLift {S : Type u} (N : Finset (Sym2 S)) (N' : Finset (Sym2 (Unmatched N))) :
    Finset (Sym2 S) :=
  N ∪ N'.map (Unmatched.lift N)

theorem mem_unionLift {S : Type u} {N : Finset (Sym2 S)} {N' : Finset (Sym2 (Unmatched N))}
    {t : Sym2 S} : t ∈ unionLift N N' ↔ t ∈ N ∨ t ∈ N'.map (Unmatched.lift N) :=
  Finset.mem_union

theorem map_unionLift {S T : Type u} (N : Finset (Sym2 S)) (N' : Finset (Sym2 (Unmatched N)))
    (f : Sym2 S ↪ Sym2 T) :
    (unionLift N N').map f = N.map f ∪ (N'.map (Unmatched.lift N)).map f := by
  rw [unionLift, Finset.map_union]

variable (σ₁ σ₂ : Selection ℕ Ty) {S : Type u} (C : Conf S) {N₁ : Finset (Sym2 S)}
  (c₁ : Sym2 S → ℕ) (N₂ : Finset (Sym2 (Unmatched N₁))) (c₂ : Sym2 (Unmatched N₁) → ℕ)
  (N₃ : Finset (Sym2 (Unmatched N₂))) (c₃ : Sym2 (Unmatched N₂) → ℕ)
  (e : Unmatched N₂ ≃ Unmatched (N₁ ∪ N₂.map (Unmatched.lift N₁)))

/-- Merging three matchings in either order gives `N₁ ⊔ N₂ ⊔ N₃`. -/
theorem mergeN_assoc (he : ∀ r, (e r).1 = r.1.1) :
    (N₁ ∪ N₂.map (Unmatched.lift N₁)) ∪
        (N₃.map (sym2Equiv e).toEmbedding).map (Unmatched.lift _) =
      N₁ ∪ (unionLift N₂ N₃).map (Unmatched.lift N₁) := by
  have hl : (sym2Equiv e).toEmbedding.trans (Unmatched.lift (N₁ ∪ N₂.map (Unmatched.lift N₁))) =
      (Unmatched.lift N₂).trans (Unmatched.lift N₁) :=
    Function.Embedding.ext fun t => sym2_map_comm (⇑e) Subtype.val Subtype.val Subtype.val he t
  rw [map_unionLift, Finset.union_assoc, Finset.map_map, Finset.map_map, hl]

/-- Merging three stages of marks in either order gives
`c₁ ∪ (m₁ + c₂) ∪ (m₁ + m₂ + c₃)`. -/
theorem mergeMarks_assoc (D : Conf (Unmatched N₁)) (hD : K.typ D = K.typ C ∘ Subtype.val)
    (he : ∀ r, (e r).1 = r.1.1) (hq : ∀ r, K.typ C r ∈ σ₁.required → ∃ t ∈ N₁, r ∈ t)
    (hc₁ : ∀ t ∉ N₁, c₁ t = 0) (hc₂ : ∀ t ∉ N₂, c₂ t = 0) (t : Sym2 S) :
    K.mergeMarks (σ₁ * σ₂) C (N₁ ∪ N₂.map (Unmatched.lift N₁)) (K.mergeMarks σ₁ C N₁ c₁ N₂ c₂)
        (N₃.map (sym2Equiv e).toEmbedding) (fun t' => c₃ (Sym2.map e.symm t')) t =
      K.mergeMarks σ₁ C N₁ c₁ (unionLift N₂ N₃) (K.mergeMarks σ₂ D N₂ c₂ N₃ c₃) t := by
  by_cases ht₁ : t ∈ N₁
  · rw [mergeMarks_of_mem _ _ _ _ _ (Finset.mem_union_left _ ht₁), mergeMarks_of_mem _ _ _ _ _ ht₁,
      mergeMarks_of_mem _ _ _ _ _ ht₁]
  by_cases hr : ∃ t₂ : Sym2 (Unmatched N₁), Sym2.map Subtype.val t₂ = t
  swap
  · have hnr : ∀ t' : Sym2 (Unmatched (N₁ ∪ N₂.map (Unmatched.lift N₁))),
        Sym2.map Subtype.val t' ≠ t := by
      intro t' ht'
      refine hr (Unmatched.exists_map_val fun a ha t₀ ht₀ hat₀ => ?_)
      rw [← ht'] at ha
      obtain ⟨b, -, rfl⟩ := Sym2.mem_map.1 ha
      exact b.2 t₀ (Finset.mem_union_left _ ht₀) hat₀
    have hnr₁ : ∀ t' : Sym2 (Unmatched N₁), Sym2.map Subtype.val t' ≠ t := fun t' h => hr ⟨t', h⟩
    rw [mergeMarks_of_notMem_range _ _ _ _ _ hnr, mergeMarks_of_notMem_range _ _ _ _ _ hnr₁,
      mergeMarks_of_notMem_range _ _ _ _ _ hnr₁]
  obtain ⟨t₂, rfl⟩ := hr
  by_cases h₂ : t₂ ∈ N₂
  · have hM : Sym2.map Subtype.val t₂ ∈ N₁ ∪ N₂.map (Unmatched.lift N₁) :=
      Finset.mem_union_right _ (Finset.mem_map_of_mem _ h₂)
    rw [mergeMarks_of_mem _ _ _ _ _ hM, mergeMarks_map_val _ _ _ _ _ hc₁,
      mergeMarks_map_val _ _ _ _ _ hc₁, ite_eq_left h₂,
      ite_eq_left (mem_unionLift.2 (Or.inl h₂)),
      mergeMarks_of_mem _ _ _ _ _ h₂]
  by_cases hr₂ : ∃ t₃ : Sym2 (Unmatched N₂), Sym2.map Subtype.val t₃ = t₂
  swap
  · have hnr : ∀ t' : Sym2 (Unmatched (N₁ ∪ N₂.map (Unmatched.lift N₁))),
        Sym2.map Subtype.val t' ≠ Sym2.map Subtype.val t₂ := by
      intro t' ht'
      refine hr₂ (Unmatched.exists_map_val fun a ha t₀ ht₀ hat₀ => ?_)
      have hmem : a.1 ∈ Sym2.map Subtype.val t' := ht' ▸ Sym2.mem_map.2 ⟨a, ha, rfl⟩
      obtain ⟨b, -, hba⟩ := Sym2.mem_map.1 hmem
      exact b.2 _ (Finset.mem_union_right _ (Finset.mem_map_of_mem _ ht₀))
        (hba ▸ Sym2.mem_map.2 ⟨a, hat₀, rfl⟩)
    have hM : Sym2.map Subtype.val t₂ ∉ N₁ ∪ N₂.map (Unmatched.lift N₁) := fun h => by
      rcases Finset.mem_union.1 h with h | h
      · exact Unmatched.map_val_notMem t₂ h
      · exact h₂ ((Finset.mem_map' (Unmatched.lift N₁)).1 h)
    have hN₂ : t₂ ∉ unionLift N₂ N₃ := fun h => by
      rcases mem_unionLift.1 h with h | h
      · exact h₂ h
      · obtain ⟨t₃, -, ht₃⟩ := Finset.mem_map.1 h
        exact hr₂ ⟨t₃, ht₃⟩
    rw [mergeMarks_of_notMem_range _ _ _ _ _ hnr, mergeMarks_eq_zero _ _ _ _ _ hc₁ hM,
      mergeMarks_map_val _ _ _ _ _ hc₁, ite_eq_right hN₂]
  obtain ⟨t₃, rfl⟩ := hr₂
  have hlift : Sym2.map Subtype.val (Sym2.map Subtype.val t₃) =
      Sym2.map Subtype.val (Sym2.map e t₃) :=
    (sym2_map_comm (⇑e) Subtype.val Subtype.val Subtype.val he t₃).symm
  have hA := mergeMarks_map_val (K := K) (σ₁ * σ₂) C (K.mergeMarks σ₁ C N₁ c₁ N₂ c₂)
    (N₃.map (sym2Equiv e).toEmbedding) (fun t' => c₃ (Sym2.map e.symm t'))
    (fun _ ht => mergeMarks_eq_zero σ₁ C c₁ N₂ c₂ hc₁ ht) (Sym2.map e t₃)
  rw [← hlift] at hA
  have hB := mergeMarks_map_val (K := K) σ₁ C c₁ (unionLift N₂ N₃)
    (K.mergeMarks σ₂ D N₂ c₂ N₃ c₃) hc₁ (Sym2.map Subtype.val t₃)
  have hB₂ := mergeMarks_map_val (K := K) σ₂ D c₂ N₃ c₃ hc₂ t₃
  rw [hA, hB, hB₂]
  by_cases h₃ : t₃ ∈ N₃
  · have hm₃ : Sym2.map e t₃ ∈ N₃.map (sym2Equiv e).toEmbedding :=
      Finset.mem_map_of_mem (sym2Equiv e).toEmbedding h₃
    have hm₂ : Sym2.map Subtype.val t₃ ∈ unionLift N₂ N₃ :=
      mem_unionLift.2 (Or.inr (Finset.mem_map_of_mem _ h₃))
    have hno : IsFree σ₁.required
        (K.pairTypes C (Sym2.map Subtype.val (Sym2.map Subtype.val t₃))) := by
      intro a ha haq
      obtain ⟨r, hr, rfl⟩ := Sym2.mem_map.1 ha
      obtain ⟨r₂, hr₂, rfl⟩ := Sym2.mem_map.1 hr
      obtain ⟨r₃, -, rfl⟩ := Sym2.mem_map.1 hr₂
      obtain ⟨t₀, ht₀, hrt₀⟩ := hq _ haq
      exact r₃.1.2 t₀ ht₀ hrt₀
    have hpt : K.pairTypes D (Sym2.map Subtype.val t₃) =
        K.pairTypes C (Sym2.map Subtype.val (Sym2.map Subtype.val t₃)) := by
      rw [pairTypes, pairTypes, hD, ← Sym2.map_map]
    have hc₃ : c₃ (Sym2.map e.symm (Sym2.map e t₃)) = c₃ t₃ :=
      congrArg c₃ ((sym2Equiv e).symm_apply_apply t₃)
    rw [ite_eq_left hm₃, ite_eq_left hm₂, ite_eq_left h₃, Selection.mul_marks σ₁ _, Pi.add_apply,
      Selection.freeMarks_of_isFree hno, hpt]
    simp only [hc₃]
    omega
  · have hm₃ : Sym2.map e t₃ ∉ N₃.map (sym2Equiv e).toEmbedding := fun h =>
      h₃ ((Finset.mem_map' (sym2Equiv e).toEmbedding).1 h)
    have hm₂ : Sym2.map Subtype.val t₃ ∉ unionLift N₂ N₃ := fun h => by
      rcases mem_unionLift.1 h with h | h
      · exact h₂ h
      · exact h₃ ((Finset.mem_map' (Unmatched.lift N₂)).1 h)
    rw [ite_eq_right hm₃, ite_eq_right hm₂]

end AssocData

section UnitData

variable {S : Type u}

/-- The pairs of a first stage `E_{(0, ∅)}`, which has none, merged with a second stage `N`. -/
theorem unit_left_N (N : Finset (Sym2 S)) :
    (∅ : Finset (Sym2 S)) ∪ (N.map (sym2Equiv (Unmatched.emptyEquiv S)).toEmbedding).map
      (Unmatched.lift ∅) = N := by
  have h : (sym2Equiv (Unmatched.emptyEquiv S)).toEmbedding.trans (Unmatched.lift ∅) =
      Function.Embedding.refl _ :=
    Function.Embedding.ext fun t => by
      show Sym2.map Subtype.val (Sym2.map (Unmatched.emptyEquiv S) t) = t
      rw [Sym2.map_map]
      exact congrFun Sym2.map_id t
  rw [Finset.empty_union, Finset.map_map, h, Finset.map_refl]

/-- The pairs of a first stage `N` merged with a second stage `E_{(0, ∅)}`, which has none. -/
theorem unit_right_N (N : Finset (Sym2 S)) :
    N ∪ (∅ : Finset (Sym2 (Unmatched N))).map (Unmatched.lift N) = N := by
  rw [Finset.map_empty, Finset.union_empty]

variable (C : Conf S) (N : Finset (Sym2 S)) (c : Sym2 S → ℕ)

theorem mergeMarks_unit_left (hc : ∀ t ∉ N, c t = 0) (t : Sym2 S) :
    K.mergeMarks 1 C ∅ (fun _ => 0) (N.map (sym2Equiv (Unmatched.emptyEquiv S)).toEmbedding)
      (fun t' => c (Sym2.map (Unmatched.emptyEquiv S).symm t')) t = c t := by
  have ht : Sym2.map Subtype.val (Sym2.map (Unmatched.emptyEquiv S) t) = t := by
    rw [Sym2.map_map]
    exact congrFun Sym2.map_id t
  have h := mergeMarks_map_val (K := K) (1 : Selection ℕ Ty) C (fun _ => 0)
    (N.map (sym2Equiv (Unmatched.emptyEquiv S)).toEmbedding)
    (fun t' => c (Sym2.map (Unmatched.emptyEquiv S).symm t')) (fun _ _ => rfl)
    (Sym2.map (Unmatched.emptyEquiv S) t)
  rw [ht] at h
  rw [h]
  by_cases hN : t ∈ N
  · have hm : Sym2.map (Unmatched.emptyEquiv S) t ∈
        N.map (sym2Equiv (Unmatched.emptyEquiv S)).toEmbedding := Finset.mem_map_of_mem _ hN
    rw [ite_eq_left hm, Selection.one_marks, Pi.zero_apply, zero_add]
    exact congrArg c ((sym2Equiv _).symm_apply_apply t)
  · have hm : Sym2.map (Unmatched.emptyEquiv S) t ∉
        N.map (sym2Equiv (Unmatched.emptyEquiv S)).toEmbedding := fun h' =>
      hN ((Finset.mem_map' (sym2Equiv (Unmatched.emptyEquiv S)).toEmbedding).1 h')
    rw [ite_eq_right hm, hc t hN]

theorem mergeMarks_unit_right (σ : Selection ℕ Ty) (t : Sym2 S) :
    K.mergeMarks σ C N c ∅ (fun _ => 0) t = c t := by
  by_cases hr : ∃ t' : Sym2 (Unmatched N), Sym2.map Subtype.val t' = t
  · obtain ⟨t', rfl⟩ := hr
    rw [mergeMarks, (Unmatched.map_val_injective N).extend_apply]
    simp
  · exact mergeMarks_of_notMem_range σ C c ∅ _ fun t' h => hr ⟨t', h⟩

end UnitData

section Laws

variable (h1 : K.TypesKept) (h2 : K.Natural) (h4 : K.Staged)
  {Y : GroupoidOver.{u, v, w, w', x, x'} K}

theorem merge_assoc_obj {σ₁ σ₂ σ₃ : Selection ℕ Ty}
    (z : K.Marked σ₃ (marked h2 σ₂ (marked h2 σ₁ Y))) :
    HEq ((merge h1 h2 h4 (σ := σ₁ * σ₂) (σ' := σ₃) (Y := Y)).functor.obj
        ((markedMap h2 σ₃ (merge h1 h2 h4 (σ := σ₁) (σ' := σ₂) (Y := Y))).functor.obj z))
      ((merge h1 h2 h4 (σ := σ₁) (σ' := σ₂ * σ₃) (Y := Y)).functor.obj
        ((merge h1 h2 h4 (σ := σ₂) (σ' := σ₃) (Y := marked h2 σ₁ Y)).functor.obj z)) :=
  Marked.heq_of_sel (_root_.mul_assoc σ₁ σ₂ σ₃) rfl
    (heq_of_eq (mergeN_assoc z.y.N₂ z.N₂ ((merge h1 h2 h4).pos z.y) fun _ => rfl))
    (heq_of_eq (funext fun t => mergeMarks_assoc σ₁ σ₂ (Y.over.proj.obj z.y.y.y).C z.y.y.c z.y.N₂
      z.y.c₂ z.N₂ z.c₂ ((merge h1 h2 h4).pos z.y) z.y.y.res (Marked.typ_res h1 z.y.y) (fun _ => rfl)
      z.y.y.complete z.y.y.eq_zero z.y.eq_zero t))

/-- **Theorem 4.13(3)**, associativity (Paper I, `thm:one-configuration`, STR-056): the two
functors `Merge ∘ E_{σ₃}(Merge)` and `Merge ∘ Merge` from `E_{σ₃} E_{σ₂} E_{σ₁}(Y)` to
`E_{σ₁·σ₂·σ₃}(Y)` agree. Their targets `E_{(σ₁·σ₂)·σ₃}(Y)` and `E_{σ₁·(σ₂·σ₃)}(Y)` are equal by
`mul_assoc`, so the equation is a heterogeneous one. -/
theorem merge_assoc {σ₁ σ₂ σ₃ : Selection ℕ Ty} :
    HEq ((markedMap h2 σ₃ (merge h1 h2 h4 (σ := σ₁) (σ' := σ₂) (Y := Y))).functor ⋙
        (merge h1 h2 h4 (σ := σ₁ * σ₂) (σ' := σ₃) (Y := Y)).functor)
      ((merge h1 h2 h4 (σ := σ₂) (σ' := σ₃) (Y := marked h2 σ₁ Y)).functor ⋙
        (merge h1 h2 h4 (σ := σ₁) (σ' := σ₂ * σ₃) (Y := Y)).functor) :=
  Marked.functor_hext (_root_.mul_assoc σ₁ σ₂ σ₃) (merge_assoc_obj h1 h2 h4) fun _ => HEq.rfl

theorem merge_unit_left_obj {σ : Selection ℕ Ty} (z : K.Marked σ Y) :
    HEq ((merge h1 h2 h4 (σ := 1) (σ' := σ) (Y := Y)).functor.obj
      ((markedMap h2 σ (unit h2 h4 Y)).functor.obj z)) z :=
  Marked.heq_of_sel (_root_.one_mul σ) rfl (heq_of_eq (unit_left_N z.N))
    (heq_of_eq (funext fun t => mergeMarks_unit_left (Y.over.proj.obj z.y).C z.N z.c z.eq_zero t))

theorem merge_unit_right_obj {σ : Selection ℕ Ty} (z : K.Marked σ Y) :
    HEq ((merge h1 h2 h4 (σ := σ) (σ' := 1) (Y := Y)).functor.obj
      ((unit h2 h4 (marked h2 σ Y)).functor.obj z)) z :=
  Marked.heq_of_sel (_root_.mul_one σ) rfl (heq_of_eq (unit_right_N z.N))
    (heq_of_eq (funext fun t => mergeMarks_unit_right (Y.over.proj.obj z.y).C z.N z.c σ t))

/-- **Theorem 4.13(3)**, left unit: `Merge ∘ E_σ(η_Y) = id`, an equation between functors into
`E_{(0, ∅)·σ}(Y)` and `E_σ(Y)`, equal by `one_mul`. -/
theorem merge_unit_left {σ : Selection ℕ Ty} :
    HEq ((markedMap h2 σ (unit h2 h4 Y)).functor ⋙
        (merge h1 h2 h4 (σ := 1) (σ' := σ) (Y := Y)).functor)
      (𝟭 (K.Marked σ Y)) :=
  Marked.functor_hext (_root_.one_mul σ) (merge_unit_left_obj h1 h2 h4) fun _ => HEq.rfl

/-- **Theorem 4.13(3)**, right unit: `Merge ∘ η_{E_σ(Y)} = id`, an equation between functors into
`E_{σ·(0, ∅)}(Y)` and `E_σ(Y)`, equal by `mul_one`. -/
theorem merge_unit_right {σ : Selection ℕ Ty} :
    HEq ((unit h2 h4 (marked h2 σ Y)).functor ⋙
        (merge h1 h2 h4 (σ := σ) (σ' := 1) (Y := Y)).functor)
      (𝟭 (K.Marked σ Y)) :=
  Marked.functor_hext (_root_.mul_one σ) (merge_unit_right_obj h1 h2 h4) fun _ => HEq.rfl

end Laws

end ContractionSystem

end Contraction
