import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import TranscendentalSyntaxMathlib.ContractionSystems.PartialSystems

/-!
# Products of finite families of configurations

Paper I (Structure) at main 0e8f3800, Section 4.1: the product `∏_v C_v` of a finite family of
configurations (the paragraph after Definition 4.1, `def:contraction-system`, STR-045), and
Lemma 4.3, *Contraction of products* (`staging:lem:products`).

Paper I forms `∏_v C_v` by multiplying the `C_v` in some order and bracketing, and transporting
the result to the positions `(v, r)`, `r ∈ S_v`, along the bijection that keeps each tag `v` and
each position `r`; it does not depend on the order and the bracketing.

* `ListPos S l`, `listProd`: the product along a list of indices `v₁, …, vₙ`, bracketed to the
  right, `C_{v₁} (C_{v₂} (⋯ (C_{vₙ} ∅)))`, on the positions `S_{v₁} ⊔ (S_{v₂} ⊔ (⋯ ⊔ ∅))`;
  `ListPos.tag` gives each of its positions its tag and its position.
* `prod`: Paper I's `∏_v C_v` on `Σ v, S_v`, the product along a chosen list of the indices,
  each once, transported along the tags.
* `prod_eq_listProd`: the order does not matter: the product along any list of the indices, each
  once, transported along the tags, is `prod`. Two orders are related by the bijections that move
  the tags (`exists_tagEquiv_perm`), as Paper I argues. The bracketing is fixed to the right.

No package or core declaration is used beyond
`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`.
-/

open scoped Classical

universe u v w w'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  (K : ContractionSystem Sym Ty Conf)

/-! ## Positions along a list of indices -/

section ListPos

variable {V : Type u} (S : V → Type u)

/-- The positions of a product taken along a list of indices `v₁, …, vₙ`:
`S_{v₁} ⊔ (S_{v₂} ⊔ (⋯ ⊔ ∅))`. -/
def ListPos : List V → Type u
  | [] => PEmpty
  | v :: l => S v ⊕ ListPos l

instance ListPos.instFinite [∀ v, Finite (S v)] : ∀ l : List V, Finite (ListPos S l)
  | [] => inferInstanceAs (Finite PEmpty)
  | v :: l =>
    haveI := ListPos.instFinite l
    inferInstanceAs (Finite (S v ⊕ ListPos S l))

/-- The tag and the position of a position of `ListPos S l`. -/
def ListPos.tag : ∀ l : List V, ListPos S l → Σ v, S v
  | [], p => PEmpty.elim p
  | v :: _, .inl r => ⟨v, r⟩
  | _ :: l, .inr p => ListPos.tag l p

variable {S}

theorem ListPos.tag_fst_mem : ∀ {l : List V} (p : ListPos S l), (ListPos.tag S l p).1 ∈ l
  | [], p => PEmpty.elim p
  | _ :: _, .inl _ => List.mem_cons_self
  | _ :: _, .inr p => List.mem_cons_of_mem _ (ListPos.tag_fst_mem p)

theorem ListPos.tag_injective {l : List V} (hl : l.Nodup) : Function.Injective (ListPos.tag S l) := by
  induction l with
  | nil => intro p; exact PEmpty.elim p
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    rintro (r | p) (r' | p') e
    · have e' : (⟨v, r⟩ : Σ v, S v) = ⟨v, r'⟩ := e
      rw [Sigma.mk.inj_iff] at e'
      rw [eq_of_heq e'.2]
    · have h := ListPos.tag_fst_mem p'
      have e' : (⟨v, r⟩ : Σ v, S v) = ListPos.tag S l p' := e
      rw [← e'] at h
      exact absurd h hl.1
    · have h := ListPos.tag_fst_mem p
      have e' : ListPos.tag S l p = ⟨v, r'⟩ := e
      rw [e'] at h
      exact absurd h hl.1
    · exact congrArg Sum.inr (ih hl.2 e)

theorem ListPos.exists_tag {l : List V} {v : V} (hv : v ∈ l) (r : S v) :
    ∃ p, ListPos.tag S l p = ⟨v, r⟩ := by
  induction l with
  | nil => exact absurd hv List.not_mem_nil
  | cons w l ih =>
    by_cases h : v = w
    · subst h
      exact ⟨.inl r, rfl⟩
    · obtain ⟨p, hp⟩ := ih ((List.mem_cons.1 hv).resolve_left h)
      exact ⟨.inr p, hp⟩

variable (S)

/-- For a list of the indices, each once, the tags are a bijection onto `Σ v, S v`. -/
noncomputable def ListPos.tagEquiv (l : List V) (h₁ : l.Nodup) (h₂ : ∀ v, v ∈ l) :
    ListPos S l ≃ Σ v, S v :=
  Equiv.ofBijective (ListPos.tag S l)
    ⟨ListPos.tag_injective h₁, fun x => ListPos.exists_tag (h₂ x.1) x.2⟩

@[simp]
theorem ListPos.tagEquiv_apply (l : List V) (h₁ : l.Nodup) (h₂ : ∀ v, v ∈ l) (p : ListPos S l) :
    ListPos.tagEquiv S l h₁ h₂ p = ListPos.tag S l p := rfl

end ListPos

/-! ## Products along a list, and Paper I's product -/

section Products

variable {V : Type u} (S : V → Type u)

/-- The product along a list of indices, bracketed to the right:
`C_{v₁} (C_{v₂} (⋯ (C_{vₙ} ∅)))`. -/
def listProd (C : ∀ v, Conf (S v)) : ∀ l : List V, Conf (ListPos S l)
  | [] => K.one
  | v :: l => K.mul (C v) (listProd C l)

/-- A list of the elements of a finite type, each once. -/
noncomputable def enum (V : Type u) [Finite V] : List V :=
  @Finset.toList V (@Finset.univ V (Fintype.ofFinite V))

theorem enum_nodup (V : Type u) [Finite V] : (enum V).Nodup :=
  Finset.nodup_toList _

theorem mem_enum {V : Type u} [Finite V] (v : V) : v ∈ enum V :=
  Finset.mem_toList.2 (@Finset.mem_univ V (Fintype.ofFinite V) v)

/-- **The product of a finite family** `∏_v C_v`, on the positions `Σ v, S v`: the product along
a list of the indices, each once, transported along the bijection that keeps tags and
positions. For no index it is the unit `∅`, transported. -/
noncomputable def prod [Finite V] (C : ∀ v, Conf (S v)) : Conf (Σ v, S v) :=
  K.transport (ListPos.tagEquiv S (enum V) (enum_nodup V) mem_enum) (K.listProd S C (enum V))

variable [∀ v, Finite (S v)]

/-- Two orders of the same indices give products related by a bijection that keeps tags and
positions, a composite of the bijections that move the tags. -/
theorem exists_tagEquiv_perm (C : ∀ v, Conf (S v)) {l l' : List V} (h : l.Perm l') :
    ∃ π : ListPos S l ≃ ListPos S l', (∀ p, ListPos.tag S l' (π p) = ListPos.tag S l p) ∧
      K.transport π (K.listProd S C l) = K.listProd S C l' := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl, K.transport_refl _⟩
  | cons x _ ih =>
    obtain ⟨π, hπ, hC⟩ := ih
    refine ⟨(Equiv.refl (S x)).sumCongr π, ?_, ?_⟩
    · rintro (r | p)
      · rfl
      · exact hπ p
    · change K.transport _ (K.mul (C x) _) = K.mul (C x) _
      rw [K.transport_mul, K.transport_refl, hC]
  | swap x y l =>
    refine ⟨(Equiv.sumAssoc (S y) (S x) (ListPos S l)).symm.trans
      (((Equiv.sumComm (S y) (S x)).sumCongr (Equiv.refl _)).trans
        (Equiv.sumAssoc (S x) (S y) (ListPos S l))), ?_, ?_⟩
    · rintro (r | r | p) <;> rfl
    · have h₁ : K.transport (Equiv.sumAssoc (S y) (S x) (ListPos S l)).symm
          (K.mul (C y) (K.mul (C x) (K.listProd S C l))) =
            K.mul (K.mul (C y) (C x)) (K.listProd S C l) := by
        rw [← K.mul_assoc, K.transport_symm_transport]
      have key : K.transport (Equiv.sumAssoc (S x) (S y) (ListPos S l))
          (K.transport ((Equiv.sumComm (S y) (S x)).sumCongr (Equiv.refl (ListPos S l)))
            (K.transport (Equiv.sumAssoc (S y) (S x) (ListPos S l)).symm
              (K.mul (C y) (K.mul (C x) (K.listProd S C l))))) =
            K.mul (C x) (K.mul (C y) (K.listProd S C l)) := by
        rw [h₁, K.transport_mul, K.mul_comm, K.transport_refl, K.mul_assoc]
      exact (K.transport_trans _ _ _).trans ((K.transport_trans _ _ _).trans key)
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨π₁, h₁, c₁⟩ := ih₁
    obtain ⟨π₂, h₂, c₂⟩ := ih₂
    exact ⟨π₁.trans π₂, fun p => (h₂ _).trans (h₁ p), by rw [K.transport_trans, c₁, c₂]⟩

/-- **The product does not depend on the order** (the paragraph after Paper I's Definition 4.1):
the product along any list of the indices, each once, transported along the tags, is `prod`. -/
theorem prod_eq_listProd [Finite V] (C : ∀ v, Conf (S v)) (l : List V) (h₁ : l.Nodup)
    (h₂ : ∀ v, v ∈ l) :
    K.prod S C = K.transport (ListPos.tagEquiv S l h₁ h₂) (K.listProd S C l) := by
  have hp : (enum V).Perm l :=
    (List.perm_ext_iff_of_nodup (enum_nodup V) h₁).2 fun v => ⟨fun _ => h₂ v, fun _ => mem_enum v⟩
  obtain ⟨π, hπ, hC⟩ := K.exists_tagEquiv_perm S C hp
  rw [prod, ← hC, ← K.transport_trans]
  exact K.transport_congr (Equiv.ext fun p => (hπ p).symm) _

end Products

/-! ## Matchings of a product of two configurations -/

section Matchings

variable {K}

/-- Pairs of `T`, read in `S ⊔ T` through the second tag. -/
def inrEmb (S T : Type u) : Sym2 T ↪ Sym2 (S ⊕ T) :=
  ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩

/-- `N ∪ N'.map (lift N)`, for pairs `N'` of positions outside `⋃ N`. It is stated once for
every `S`, so that its decidable equality on pairs is the one of (C4). -/
noncomputable def stagedUnion {S : Type u} (N : Finset (Sym2 S))
    (N' : Finset (Sym2 (Unmatched N))) : Finset (Sym2 S) :=
  N ∪ N'.map (Unmatched.lift N)

theorem mem_stagedUnion {S : Type u} {N : Finset (Sym2 S)} {N' : Finset (Sym2 (Unmatched N))}
    {t : Sym2 S} : t ∈ stagedUnion N N' ↔ t ∈ N ∨ t ∈ N'.map (Unmatched.lift N) :=
  Finset.mem_union

/-- The pairs `M` of the second factor, read as pairs of the positions outside the pairs `N` of
the first factor. -/
noncomputable abbrev secondPairs {S T : Type u} (N : Finset (Sym2 S)) (M : Finset (Sym2 T)) :
    Finset (Sym2 (Unmatched (Unmatched.inl T N))) :=
  (M.map (inrEmb (Unmatched N) T)).map (sym2Equiv (Unmatched.inlEquiv T N)).toEmbedding

theorem lift_secondPairs {S T : Type u} (N : Finset (Sym2 S)) (M : Finset (Sym2 T)) :
    (secondPairs N M).map (Unmatched.lift (Unmatched.inl T N)) = M.map (inrEmb S T) := by
  rw [secondPairs, Finset.map_map, Finset.map_map]
  congr 1
  refine Function.Embedding.ext fun t => ?_
  simp only [Function.Embedding.trans_apply, sym2Equiv_apply, Unmatched.lift_apply, inrEmb,
    Function.Embedding.coeFn_mk, Sym2.map_map]
  rfl

theorem IsMatching.inl {S T : Type u} [Finite S] [Finite T] {C : Conf S} (P : Conf T)
    {N : Finset (Sym2 S)} (h : K.IsMatching C N) :
    K.IsMatching (K.mul C P) (Unmatched.inl T N) := by
  refine ⟨fun t ht => ?_, fun t ht t' ht' hne a ha ha' => ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨a, b, hab, rfl, hc⟩ := h.1 t₀ ht₀
    refine ⟨.inl a, .inl b, fun e => hab (Sum.inl_injective e), rfl, ?_⟩
    rw [K.typ_mul]
    exact hc
  · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨t₀', ht₀', rfl⟩ := Finset.mem_map.1 ht'
    obtain ⟨a₀, ha₀, rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨a₀', ha₀', e⟩ := Sym2.mem_map.1 ha'
    rw [Sum.inl_injective e] at ha₀'
    exact h.2 t₀ ht₀ t₀' ht₀' (fun e' => hne (by rw [e'])) a₀ ha₀ ha₀'

theorem IsMatching.inr {S T : Type u} [Finite S] [Finite T] (D : Conf S) {P : Conf T}
    {M : Finset (Sym2 T)} (h : K.IsMatching P M) :
    K.IsMatching (K.mul D P) (M.map (inrEmb S T)) := by
  refine ⟨fun t ht => ?_, fun t ht t' ht' hne a ha ha' => ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨a, b, hab, rfl, hc⟩ := h.1 t₀ ht₀
    refine ⟨.inr a, .inr b, fun e => hab (Sum.inr_injective e), rfl, ?_⟩
    rw [K.typ_mul]
    exact hc
  · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨t₀', ht₀', rfl⟩ := Finset.mem_map.1 ht'
    obtain ⟨a₀, ha₀, rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨a₀', ha₀', e⟩ := Sym2.mem_map.1 ha'
    rw [Sum.inr_injective e] at ha₀'
    exact h.2 t₀ ht₀ t₀' ht₀' (fun e' => hne (by rw [e'])) a₀ ha₀ ha₀'

/-- A matching `N`, with pairs of positions outside `⋃ N` that form a matching, gives the
matching `N ⊔ N'`. -/
theorem isMatching_stagedUnion {S : Type u} {C : Conf S} {N : Finset (Sym2 S)}
    {N' : Finset (Sym2 (Unmatched N))} (h : K.IsMatching C N)
    (h' : K.IsMatching C (N'.map (Unmatched.lift N))) : K.IsMatching C (stagedUnion N N') := by
  have hd : ∀ t ∈ N, ∀ t' ∈ N'.map (Unmatched.lift N), ∀ a ∈ t, a ∉ t' := by
    intro t ht t' ht' a ha ha'
    obtain ⟨t'', _, rfl⟩ := Finset.mem_map.1 ht'
    rw [Unmatched.lift_apply] at ha'
    obtain ⟨r, _, rfl⟩ := Sym2.mem_map.1 ha'
    exact r.2 t ht ha
  refine ⟨fun t ht => ?_, fun t ht t' ht' hne a ha ha' => ?_⟩
  · rcases mem_stagedUnion.1 ht with ht | ht
    · exact h.1 t ht
    · exact h'.1 t ht
  · rcases mem_stagedUnion.1 ht with ht | ht <;> rcases mem_stagedUnion.1 ht' with ht' | ht'
    · exact h.2 t ht t' ht' hne a ha ha'
    · exact hd t ht t' ht' a ha ha'
    · exact hd t' ht' t ht a ha' ha
    · exact h'.2 t ht t' ht' hne a ha ha'

variable (K) in
/-- (C4) for `N ⊔ N'`. -/
theorem contract_stagedUnion (h4 : K.Staged) {S : Type u} [Finite S] {C : Conf S}
    {N : Finset (Sym2 S)} {N' : Finset (Sym2 (Unmatched N))} (h : K.IsMatching C (stagedUnion N N')) :
    K.contract C (stagedUnion N N') =
      (K.contract C N).bind fun D => (K.contract D N').map (K.transport (Unmatched.unionEquiv N N')) :=
  h4.2 h

/-- `S ⊔ (T \ ⋃ M) = (S ⊔ T) \ ⋃ M`, with `M` read through the second tag. -/
def inrEquiv (S : Type u) {T : Type u} (M : Finset (Sym2 T)) :
    S ⊕ Unmatched M ≃ Unmatched (M.map (inrEmb S T)) where
  toFun
    | .inl s => ⟨.inl s, fun t ht hs => by
        obtain ⟨t', _, rfl⟩ := Finset.mem_map.1 ht
        obtain ⟨a, _, ha⟩ := Sym2.mem_map.1 hs
        exact Sum.inr_ne_inl ha⟩
    | .inr r => ⟨.inr r.1, fun t ht hr => by
        obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
        obtain ⟨a, ha, hra⟩ := Sym2.mem_map.1 hr
        exact r.2 t' ht' (Sum.inr_injective hra ▸ ha)⟩
  invFun r := match r with
    | ⟨.inl s, _⟩ => .inl s
    | ⟨.inr a, h⟩ => .inr ⟨a, fun t ht ha => h _ (Finset.mem_map_of_mem _ ht)
        (Sym2.mem_map.2 ⟨a, ha, rfl⟩)⟩
  left_inv r := by rcases r with r | r <;> rfl
  right_inv r := by rcases r with ⟨a | a, h⟩ <;> rfl

theorem inl_map_sumComm (S T : Type u) (M : Finset (Sym2 T)) :
    (Unmatched.inl S M).map (sym2Equiv (Equiv.sumComm T S)).toEmbedding = M.map (inrEmb S T) := by
  rw [Unmatched.inl, Finset.map_map]
  congr 1
  refine Function.Embedding.ext fun t => ?_
  simp only [Function.Embedding.trans_apply, sym2Equiv_apply, inrEmb,
    Function.Embedding.coeFn_mk, Sym2.map_map]
  rfl

variable (K) in
/-- **(C3) in the second factor**: `(D P)/M = D (P/M)` for a matching `M` of `P`, read through
the second tag; from (C2), (C3) and commutativity, as Paper I says after the axioms. -/
theorem contract_mul_inr (h2 : K.Natural) (h3 : K.Local) {S T : Type u} [Finite S] [Finite T]
    (D : Conf S) {P : Conf T} {M : Finset (Sym2 T)} (hM : K.IsMatching P M) :
    K.contract (K.mul D P) (M.map (inrEmb S T)) =
      (K.contract P M).map fun E => K.transport (inrEquiv S M) (K.mul D E) := by
  have hN := inl_map_sumComm S T M
  rw [← K.mul_comm P D, K.contract_congr _ hN, h2 (Equiv.sumComm T S) (hM.inl D), h3 D hM]
  cases K.contract P M with
  | none => rfl
  | some E =>
    simp only [Option.map_some]
    congr 1
    rw [← K.mul_comm E D, ← K.transport_trans, ← K.transport_trans, ← K.transport_trans]
    exact K.transport_congr (Equiv.ext fun x => by rcases x with m | s <;> rfl) _

end Matchings

/-! ## Lemma 4.3 along a list -/

section ListContraction

variable {V : Type u} {S : V → Type u}

/-- The pairs of the matchings `N_v`, read in the product along a list. -/
noncomputable def listPairs (N : ∀ v, Finset (Sym2 (S v))) :
    ∀ l : List V, Finset (Sym2 (ListPos S l))
  | [] => ∅
  | v :: l => stagedUnion (Unmatched.inl (ListPos S l) (N v)) (secondPairs (N v) (listPairs N l))

theorem mem_listPairs_cons {N : ∀ v, Finset (Sym2 (S v))} {v : V} {l : List V}
    {t : Sym2 (S v ⊕ ListPos S l)} :
    t ∈ (listPairs N (v :: l) : Finset (Sym2 (S v ⊕ ListPos S l))) ↔
      (∃ t₀ ∈ N v, Sym2.map Sum.inl t₀ = t) ∨ (∃ t₁ ∈ listPairs N l, Sym2.map Sum.inr t₁ = t) := by
  change t ∈ stagedUnion _ _ ↔ _
  rw [mem_stagedUnion, lift_secondPairs]
  simp only [Unmatched.inl, Finset.mem_map, inrEmb, Function.Embedding.coeFn_mk]

/-- The product along a list of configurations that may be undefined: defined when each is. -/
def listProdOpt {T : V → Type u} (D : ∀ v, Option (Conf (T v))) :
    ∀ l : List V, Option (Conf (ListPos T l))
  | [] => some K.one
  | v :: l => (D v).bind fun a => (listProdOpt D l).map fun b => K.mul a b

variable {K}

theorem isMatching_cons {W T : Type u} [Finite W] [Finite T] {Cv : Conf W}
    {Nv : Finset (Sym2 W)} (hNv : K.IsMatching Cv Nv) {P : Conf T} {NL : Finset (Sym2 T)}
    (hNL : K.IsMatching P NL) :
    K.IsMatching (K.mul Cv P) (stagedUnion (Unmatched.inl T Nv) (secondPairs Nv NL)) :=
  isMatching_stagedUnion (hNv.inl P) (by rw [lift_secondPairs]; exact hNL.inr Cv)

theorem isMatching_listPairs [∀ v, Finite (S v)] {C : ∀ v, Conf (S v)}
    {N : ∀ v, Finset (Sym2 (S v))} (hN : ∀ v, K.IsMatching (C v) (N v)) :
    ∀ l : List V, K.IsMatching (K.listProd S C l) (listPairs N l)
  | [] => K.isMatching_empty _
  | v :: l => isMatching_cons (hN v) (isMatching_listPairs hN l)

/-- The bijection of residual positions in one step of `exists_contract_listProd`. -/
noncomputable def consEquiv {W T Q : Type u} (Nv : Finset (Sym2 W)) (NL : Finset (Sym2 T))
    (e₁ : Q ≃ Unmatched NL) :
    Unmatched Nv ⊕ Q ≃ Unmatched (stagedUnion (Unmatched.inl T Nv) (secondPairs Nv NL)) :=
  ((Equiv.refl _).sumCongr e₁).trans ((inrEquiv (Unmatched Nv) NL).trans
    ((Unmatched.mapEquiv (Unmatched.inlEquiv T Nv) (NL.map (inrEmb (Unmatched Nv) T))).trans
      (Unmatched.unionEquiv (Unmatched.inl T Nv) (secondPairs Nv NL))))

variable (K) in
/-- One step of Lemma 4.3 along a list: `(C_v P)/(N_v ⊔ N_P) = (C_v/N_v)(P/N_P)`, by (C4), by
(C3), and by (C3) in the second factor, as in Paper I's proof. -/
theorem contract_cons (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) {W T Q : Type u}
    [Finite W] [Finite T] [Finite Q] {Cv : Conf W} {Nv : Finset (Sym2 W)}
    (hNv : K.IsMatching Cv Nv) {P : Conf T} {NL : Finset (Sym2 T)} (hNL : K.IsMatching P NL)
    (e₁ : Q ≃ Unmatched NL) {B : Option (Conf Q)} (hB : K.contract P NL = B.map (K.transport e₁)) :
    K.contract (K.mul Cv P) (stagedUnion (Unmatched.inl T Nv) (secondPairs Nv NL)) =
      ((K.contract Cv Nv).bind fun a => B.map fun b => K.mul a b).map
        (K.transport (consEquiv Nv NL e₁)) := by
  rw [contract_stagedUnion K h4 (isMatching_cons hNv hNL), h3 P hNv]
  cases K.contract Cv Nv with
  | none => rfl
  | some D =>
    simp only [Option.map_some, Option.bind_some]
    have hC2 : K.contract (K.transport (Unmatched.inlEquiv T Nv) (K.mul D P)) (secondPairs Nv NL) =
        (K.contract (K.mul D P) (NL.map (inrEmb (Unmatched Nv) T))).map
          (K.transport (Unmatched.mapEquiv (Unmatched.inlEquiv T Nv)
            (NL.map (inrEmb (Unmatched Nv) T)))) :=
      h2 _ (hNL.inr D)
    rw [hC2, contract_mul_inr K h2 h3 D hNL, hB]
    cases B with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      have hmul : K.mul D (K.transport e₁ b) =
          K.transport ((Equiv.refl (Unmatched Nv)).sumCongr e₁) (K.mul D b) := by
        rw [K.transport_mul, K.transport_refl]
      rw [hmul, ← K.transport_trans, ← K.transport_trans, ← K.transport_trans]
      rfl

variable (K) in
/-- **Lemma 4.3 along a list.** The contraction of the product along a list, along the pairs of
the `N_v`, is the product of the contractions, up to the bijection of positions that keeps
tags and positions. -/
theorem exists_contract_listProd (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
    [∀ v, Finite (S v)] (C : ∀ v, Conf (S v)) (N : ∀ v, Finset (Sym2 (S v)))
    (hN : ∀ v, K.IsMatching (C v) (N v)) :
    ∀ l : List V, ∃ e : ListPos (fun v => Unmatched (N v)) l ≃ Unmatched (listPairs N l),
      (∀ p, ListPos.tag S l (e p).1 =
        ⟨(ListPos.tag (fun v => Unmatched (N v)) l p).1,
          (ListPos.tag (fun v => Unmatched (N v)) l p).2.1⟩) ∧
      K.contract (K.listProd S C l) (listPairs N l) =
        (K.listProdOpt (fun v => K.contract (C v) (N v)) l).map (K.transport e)
  | [] => ⟨Unmatched.emptyEquiv PEmpty, fun p => PEmpty.elim p, h4.1 K.one⟩
  | v :: l => by
    obtain ⟨e₁, he₁, hc₁⟩ := exists_contract_listProd h2 h3 h4 C N hN l
    refine ⟨consEquiv (N v) (listPairs N l) e₁, ?_,
      contract_cons K h2 h3 h4 (hN v) (isMatching_listPairs hN l) e₁ hc₁⟩
    rintro (a | q)
    · rfl
    · exact he₁ q

end ListContraction

end ContractionSystem

end Contraction
