import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import TranscendentalSyntaxMathlib.ContractionSystems.PartialSystems

/-!
# Products of finite families of configurations

Paper I (Structure) at main 0e8f3800, Section 4.1: the product `∏_v C_v` of a finite family of
configurations (the paragraph before Lemma 4.3, after Definition 4.2, `def:contraction-system`,
STR-045), and Lemma 4.3, *Contraction of products* (`staging:lem:products`, STR-046).

Paper I forms `∏_v C_v` by multiplying the `C_v` in some order and bracketing, and transporting
the result to the positions `(v, r)`, `r ∈ S_v`, along the bijection that keeps each tag `v` and
each position `r`; it does not depend on the order and the bracketing.

* `ListPos S l`, `listProd`: the product along a list of indices `v₁, …, vₙ`, bracketed to the
  right, `C_{v₁} (C_{v₂} (⋯ (C_{vₙ} ∅)))`, on the positions `S_{v₁} ⊔ (S_{v₂} ⊔ (⋯ ⊔ ∅))`;
  `ListPos.tag` gives each of its positions its tag and its position.
* `prod`: Paper I's `∏_v C_v` on `Σ v, S_v`, the product along a chosen list of the indices,
  each once, transported along the tags.
* `transport_mul_one`, `prod_unique`: the unit `∅` that closes the list is removed by the right
  unit law, `C ∅ = C` up to `S ⊔ ∅ = S`, which follows from commutativity and the left unit law;
  so for one index `v` the product is `C_v`, transported along `r ↦ (v, r)`.
* `prod_eq_listProd`: the order does not matter: the product along any list of the indices, each
  once, transported along the tags, is `prod`. Two orders are related by the bijections that move
  the tags (`exists_tagEquiv_perm`), as Paper I argues. The bracketing is fixed to the right,
  which Paper I allows; its independence of the bracketing is not needed here.
* `isMatching_prod_sigmaPairs`: `⊔_v N_v` is a matching of `∏_v C_v` when each `N_v` is a
  matching of `C_v`.
* `transport_prod`: products are natural in bijections: a bijection `φ` of the indices with
  bijections `s_v : S_v → S'_{φ v}` that carry each `C_v` to `C'_{φ v}` carries `∏_v C_v` to
  `∏_{v'} C'_{v'}` along `(v, r) ↦ (φ v, s_v r)`.
* `prod_sigma`: products nest: a product over the pairs `(j, v)` is, along
  `((j, v), r) ↦ (j, (v, r))`, the product over `j` of the products over `v`.
* **Lemma 4.3** (`contract_prod`): in a contraction system with (C2), (C3) and (C4), for a finite
  family of configurations `C_v` with a matching `N_v` of each, `(∏_v C_v) / ⊔_v N_v` is
  `∏_v (C_v / N_v)`, an equality of partial maps. `⊔_v N_v` is `sigmaPairs N`, the pairs of the
  `N_v` read through `r ↦ (v, r)`; the product of contractions that may be undefined, `prodOpt`,
  is undefined when one of them is; and the positions outside `⊔_v N_v` form a subtype, which
  the bijection that keeps tags and positions, `sigmaUnmatchedEquiv`, identifies with
  `Σ v, (S_v \ ⋃ N_v)`.
* The proof is Paper I's induction on the number of factors, along a list of the indices
  (`exists_contract_listProd`): each step is `contract_cons`, which is (C4)
  (`contract_stagedUnion`), then (C3), then (C3) in the second factor (`contract_mul_inr`),
  which follows from (C2), (C3) and commutativity, as Paper I says after the axioms.

Paper II's lemma for two factors, in the linear contraction systems of its Definition 3.1, is
`contract_mul_union` in `TranscendentalSyntaxMathlib/ContractionSystems/ContractionOfProducts.lean`.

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

theorem ListPos.tag_injective {l : List V} (hl : l.Nodup) :
    Function.Injective (ListPos.tag S l) := by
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

/-- **The right unit law** `C ∅ = C`, transported along `S ⊔ ∅ = S`, from commutativity and the
left unit law. It removes the unit that closes `listProd`. -/
theorem transport_mul_one {T : Type u} [Finite T] (C : Conf T) :
    K.transport (Equiv.sumEmpty T PEmpty) (K.mul C K.one) = C := by
  rw [← K.mul_comm K.one C, ← K.transport_trans]
  refine (K.transport_congr (Equiv.ext fun r => ?_) _).trans (K.one_mul C)
  rcases r with r | r
  · exact r.elim
  · rfl

/-- The order of the factors of `prod`: a list of the elements of a finite type, each once. -/
noncomputable def productOrder (V : Type u) [Finite V] : List V :=
  @Finset.toList V (@Finset.univ V (Fintype.ofFinite V))

theorem productOrder_nodup (V : Type u) [Finite V] : (productOrder V).Nodup :=
  Finset.nodup_toList _

theorem mem_productOrder {V : Type u} [Finite V] (v : V) : v ∈ productOrder V :=
  Finset.mem_toList.2 (@Finset.mem_univ V (Fintype.ofFinite V) v)

/-- **The product of a finite family** `∏_v C_v`, on the positions `Σ v, S v`: the product along
a list of the indices, each once, transported along the bijection that keeps tags and
positions. For no index it is the unit `∅`, transported. -/
noncomputable def prod [Finite V] (C : ∀ v, Conf (S v)) : Conf (Σ v, S v) :=
  K.transport (ListPos.tagEquiv S (productOrder V) (productOrder_nodup V) mem_productOrder)
    (K.listProd S C (productOrder V))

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

/-- **The product does not depend on the order** (the paragraph after Paper I's Definition 4.2):
the product along any list of the indices, each once, transported along the tags, is `prod`. -/
theorem prod_eq_listProd [Finite V] (C : ∀ v, Conf (S v)) (l : List V) (h₁ : l.Nodup)
    (h₂ : ∀ v, v ∈ l) :
    K.prod S C = K.transport (ListPos.tagEquiv S l h₁ h₂) (K.listProd S C l) := by
  have hp : (productOrder V).Perm l :=
    (List.perm_ext_iff_of_nodup (productOrder_nodup V) h₁).2 fun v =>
      ⟨fun _ => h₂ v, fun _ => mem_productOrder v⟩
  obtain ⟨π, hπ, hC⟩ := K.exists_tagEquiv_perm S C hp
  rw [prod, ← hC, ← K.transport_trans]
  exact K.transport_congr (Equiv.ext fun p => (hπ p).symm) _

/-- **One factor**: for one index `v`, `∏_v C_v` is `C_v`, transported along `r ↦ (v, r)`; the
unit that closes the list is removed by the right unit law (`transport_mul_one`). -/
theorem prod_unique [Unique V] (C : ∀ v, Conf (S v)) :
    K.prod S C = K.transport (Equiv.uniqueSigma S).symm (C default) := by
  rw [K.prod_eq_listProd S C [default] (List.nodup_singleton _)
    (fun v => List.mem_singleton.2 (Unique.eq_default v)), listProd, listProd]
  conv_rhs => rw [← K.transport_mul_one (C default), ← K.transport_trans]
  refine K.transport_congr (Equiv.ext fun r => ?_) _
  rcases r with r | r
  · rfl
  · exact r.elim

end Products

/-! ## Products are natural in bijections -/

section Naturality

variable {V V' : Type u} {S : V → Type u} {S' : V' → Type u}

/-- The bijection of positions along a list that a map of indices and bijections of the factors
give: `S_{v₁} ⊔ (⋯ ⊔ ∅) ≃ S'_{φ v₁} ⊔ (⋯ ⊔ ∅)`. -/
def ListPos.mapEquiv (φ : V → V') (s : ∀ v, S v ≃ S' (φ v)) :
    ∀ l : List V, ListPos S l ≃ ListPos S' (l.map φ)
  | [] => Equiv.refl _
  | v :: l => (s v).sumCongr (ListPos.mapEquiv φ s l)

theorem ListPos.tag_mapEquiv (φ : V → V') (s : ∀ v, S v ≃ S' (φ v)) :
    ∀ (l : List V) (p : ListPos S l),
      ListPos.tag S' (l.map φ) (ListPos.mapEquiv φ s l p) =
        ⟨φ (ListPos.tag S l p).1, s _ (ListPos.tag S l p).2⟩
  | [], p => PEmpty.elim p
  | _ :: _, .inl _ => rfl
  | _ :: l, .inr p => ListPos.tag_mapEquiv φ s l p

theorem listProd_mapEquiv [∀ v, Finite (S v)] (φ : V → V') (s : ∀ v, S v ≃ S' (φ v))
    (C : ∀ v, Conf (S v)) (C' : ∀ v', Conf (S' v'))
    (hC : ∀ v, K.transport (s v) (C v) = C' (φ v)) :
    ∀ l : List V, K.transport (ListPos.mapEquiv φ s l) (K.listProd S C l) =
      K.listProd S' C' (l.map φ)
  | [] => K.transport_refl _
  | v :: l => by
    have h := listProd_mapEquiv φ s C C' hC l
    have key : K.transport ((s v).sumCongr (ListPos.mapEquiv φ s l))
        (K.mul (C v) (K.listProd S C l)) =
          K.mul (C' (φ v)) (K.listProd S' C' (l.map φ)) := by
      rw [K.transport_mul, hC, h]
    exact key

/-- **Products are natural in bijections** (the paragraph after Paper I's Definition 4.2): for a
bijection `φ : V ≃ V'` of the indices and bijections `s_v : S_v ≃ S'_{φ v}` that carry `C_v` to
`C'_{φ v}`, the bijection `(v, r) ↦ (φ v, s_v r)` carries `∏_v C_v` to `∏_{v'} C'_{v'}`. -/
theorem transport_prod [Finite V] [Finite V'] [∀ v, Finite (S v)] [∀ v', Finite (S' v')]
    (φ : V ≃ V')
    (s : ∀ v, S v ≃ S' (φ v)) (C : ∀ v, Conf (S v)) (C' : ∀ v', Conf (S' v'))
    (hC : ∀ v, K.transport (s v) (C v) = C' (φ v)) :
    K.transport (Equiv.sigmaCongr φ s) (K.prod S C) = K.prod S' C' := by
  have h₁ : ((productOrder V).map φ).Nodup := (productOrder_nodup V).map φ.injective
  have h₂ : ∀ v', v' ∈ (productOrder V).map φ := fun v' =>
    List.mem_map.2 ⟨φ.symm v', mem_productOrder _, φ.apply_symm_apply v'⟩
  rw [K.prod_eq_listProd S' C' ((productOrder V).map φ) h₁ h₂, prod,
    ← K.listProd_mapEquiv φ s C C' hC (productOrder V), ← K.transport_trans, ← K.transport_trans]
  exact K.transport_congr (Equiv.ext fun p => (ListPos.tag_mapEquiv φ s (productOrder V) p).symm) _

end Naturality

/-! ## Nested products -/

section Nesting

variable {V : Type u} {S : V → Type u}

/-- `ListPos S l₁ ⊔ ListPos S l₂ ≃ ListPos S (l₁ ++ l₂)`, by associativity and the unit. -/
def ListPos.appendEquiv : ∀ l₁ l₂ : List V, ListPos S l₁ ⊕ ListPos S l₂ ≃ ListPos S (l₁ ++ l₂)
  | [], l₂ => Equiv.emptySum PEmpty (ListPos S l₂)
  | v :: l₁, l₂ => (Equiv.sumAssoc (S v) (ListPos S l₁) (ListPos S l₂)).trans
      ((Equiv.refl (S v)).sumCongr (ListPos.appendEquiv l₁ l₂))

theorem ListPos.tag_appendEquiv_inl :
    ∀ (l₁ l₂ : List V) (p : ListPos S l₁),
      ListPos.tag S (l₁ ++ l₂) (ListPos.appendEquiv l₁ l₂ (.inl p)) = ListPos.tag S l₁ p
  | [], _, p => PEmpty.elim p
  | _ :: _, _, .inl _ => rfl
  | _ :: l₁, l₂, .inr p => ListPos.tag_appendEquiv_inl l₁ l₂ p

theorem ListPos.tag_appendEquiv_inr :
    ∀ (l₁ l₂ : List V) (q : ListPos S l₂),
      ListPos.tag S (l₁ ++ l₂) (ListPos.appendEquiv l₁ l₂ (.inr q)) = ListPos.tag S l₂ q
  | [], _, _ => rfl
  | _ :: l₁, l₂, q => ListPos.tag_appendEquiv_inr l₁ l₂ q

theorem listProd_append [∀ v, Finite (S v)] (C : ∀ v, Conf (S v)) :
    ∀ l₁ l₂ : List V, K.listProd S C (l₁ ++ l₂) =
      K.transport (ListPos.appendEquiv l₁ l₂) (K.mul (K.listProd S C l₁) (K.listProd S C l₂))
  | [], _ => (K.one_mul _).symm
  | v :: l₁, l₂ => by
    have h := listProd_append C l₁ l₂
    have key : K.mul (C v) (K.listProd S C (l₁ ++ l₂)) =
        K.transport ((Equiv.sumAssoc (S v) (ListPos S l₁) (ListPos S l₂)).trans
          ((Equiv.refl (S v)).sumCongr (ListPos.appendEquiv l₁ l₂)))
          (K.mul (K.mul (C v) (K.listProd S C l₁)) (K.listProd S C l₂)) := by
      rw [K.transport_trans, K.mul_assoc, K.transport_mul, K.transport_refl, ← h]
    exact key

end Nesting

section Sigma

variable {J : Type u} {V : J → Type u} {S : (Σ j, V j) → Type u}

/-- The list of the pairs `(j, v)`: for each `j` of a list, the pairs `(j, v)` along the chosen
list of `V j`. -/
noncomputable def sigmaList [∀ j, Finite (V j)] : List J → List (Σ j, V j)
  | [] => []
  | j :: l => (productOrder (V j)).map (Sigma.mk j) ++ sigmaList l

theorem mem_sigmaList [∀ j, Finite (V j)] {x : Σ j, V j} :
    ∀ {l : List J}, x ∈ sigmaList l ↔ x.1 ∈ l
  | [] => by simp [sigmaList]
  | j :: l => by
    rw [sigmaList, List.mem_append, mem_sigmaList, List.mem_cons, List.mem_map]
    constructor
    · rintro (⟨v, _, rfl⟩ | h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (h | h)
      · obtain ⟨j', v⟩ := x
        obtain rfl : j' = j := h
        exact Or.inl ⟨v, mem_productOrder v, rfl⟩
      · exact Or.inr h

theorem nodup_sigmaList [∀ j, Finite (V j)] :
    ∀ {l : List J}, l.Nodup → (sigmaList (V := V) l).Nodup
  | [], _ => List.nodup_nil
  | j :: l, hl => by
    obtain ⟨hj, hl'⟩ := List.nodup_cons.1 hl
    refine List.nodup_append.2 ⟨(productOrder_nodup (V j)).map sigma_mk_injective,
      nodup_sigmaList hl', fun a ha b hb hab => hj ?_⟩
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 ha
    subst hab
    exact mem_sigmaList.1 hb

variable (S) in
/-- The bijection of positions along a list of `J` and along `sigmaList` of it: the product
along `l` of the products of the `V j` against the product along the pairs `(j, v)`. -/
noncomputable def ListPos.sigmaEquiv [∀ j, Finite (V j)] :
    ∀ l : List J, ListPos (fun j => Σ v, S ⟨j, v⟩) l ≃ ListPos S (sigmaList l)
  | [] => Equiv.refl _
  | j :: l => (((ListPos.tagEquiv (fun v => S ⟨j, v⟩) (productOrder (V j))
      (productOrder_nodup _) mem_productOrder).symm.trans
        (ListPos.mapEquiv (Sigma.mk j) (fun v => Equiv.refl (S ⟨j, v⟩))
          (productOrder (V j)))).sumCongr (ListPos.sigmaEquiv l)).trans
      (ListPos.appendEquiv ((productOrder (V j)).map (Sigma.mk j)) (sigmaList l))

theorem ListPos.tag_sigmaEquiv [∀ j, Finite (V j)] :
    ∀ (l : List J) (p : ListPos (fun j => Σ v, S ⟨j, v⟩) l),
      ListPos.tag S (sigmaList l) (ListPos.sigmaEquiv S l p) =
        ⟨⟨(ListPos.tag _ l p).1, (ListPos.tag _ l p).2.1⟩, (ListPos.tag _ l p).2.2⟩
  | [], p => PEmpty.elim p
  | j :: l, .inl x => by
    set e := ListPos.tagEquiv (fun v => S ⟨j, v⟩) (productOrder (V j))
      (productOrder_nodup _) mem_productOrder
    have e₁ := ListPos.tag_appendEquiv_inl ((productOrder (V j)).map (Sigma.mk j))
      (sigmaList l) (ListPos.mapEquiv (Sigma.mk j) (fun v => Equiv.refl (S ⟨j, v⟩))
        (productOrder (V j)) (e.symm x))
    have e₂ := ListPos.tag_mapEquiv (Sigma.mk j) (fun v => Equiv.refl (S ⟨j, v⟩))
      (productOrder (V j)) (e.symm x)
    have e₃ : ListPos.tag (fun v => S ⟨j, v⟩) (productOrder (V j)) (e.symm x) = x :=
      e.apply_symm_apply x
    refine e₁.trans (e₂.trans ?_)
    rw [e₃]
    rfl
  | _ :: l, .inr p => (ListPos.tag_appendEquiv_inr _ (sigmaList l) _).trans
      (ListPos.tag_sigmaEquiv l p)

theorem listProd_sigmaList [∀ j, Finite (V j)] [∀ x, Finite (S x)] (C : ∀ x, Conf (S x)) :
    ∀ l : List J, K.listProd S C (sigmaList l) =
      K.transport (ListPos.sigmaEquiv S l) (K.listProd (fun j => Σ v, S ⟨j, v⟩)
        (fun j => K.prod (fun v => S ⟨j, v⟩) fun v => C ⟨j, v⟩) l)
  | [] => (K.transport_refl _).symm
  | j :: l => by
    have h := listProd_sigmaList C l
    have h₁ : K.listProd S C ((productOrder (V j)).map (Sigma.mk j)) =
        K.transport ((ListPos.tagEquiv (fun v => S ⟨j, v⟩) (productOrder (V j))
          (productOrder_nodup _) mem_productOrder).symm.trans
            (ListPos.mapEquiv (Sigma.mk j) (fun v => Equiv.refl (S ⟨j, v⟩))
              (productOrder (V j)))) (K.prod (fun v => S ⟨j, v⟩) fun v => C ⟨j, v⟩) := by
      rw [K.transport_trans, prod, K.transport_symm_transport,
        K.listProd_mapEquiv (Sigma.mk j) (fun v => Equiv.refl (S ⟨j, v⟩)) _ C
          (fun v => K.transport_refl _)]
    have key : K.listProd S C ((productOrder (V j)).map (Sigma.mk j) ++ sigmaList l) =
        K.transport ((((ListPos.tagEquiv (fun v => S ⟨j, v⟩) (productOrder (V j))
          (productOrder_nodup _) mem_productOrder).symm.trans
            (ListPos.mapEquiv (Sigma.mk j) (fun v => Equiv.refl (S ⟨j, v⟩))
              (productOrder (V j)))).sumCongr (ListPos.sigmaEquiv S l)).trans
          (ListPos.appendEquiv ((productOrder (V j)).map (Sigma.mk j)) (sigmaList l)))
          (K.mul (K.prod (fun v => S ⟨j, v⟩) fun v => C ⟨j, v⟩)
            (K.listProd (fun j => Σ v, S ⟨j, v⟩)
              (fun j => K.prod (fun v => S ⟨j, v⟩) fun v => C ⟨j, v⟩) l)) := by
      rw [K.listProd_append, h₁, h, ← K.transport_mul, ← K.transport_trans]
    exact key

/-- **Nested products** (the paragraph after Paper I's Definition 4.2): `∏_{(j, v)} C_{j,v}` is
`∏_j ∏_v C_{j,v}` transported along `((j, v), r) ↦ (j, (v, r))`. -/
theorem prod_sigma [Finite J] [∀ j, Finite (V j)] [∀ x, Finite (S x)] (C : ∀ x, Conf (S x)) :
    K.transport (Equiv.sigmaAssoc fun j v => S ⟨j, v⟩) (K.prod S C) =
      K.prod (fun j => Σ v, S ⟨j, v⟩) fun j => K.prod (fun v => S ⟨j, v⟩) fun v => C ⟨j, v⟩ := by
  rw [K.prod_eq_listProd S C (sigmaList (productOrder J)) (nodup_sigmaList (productOrder_nodup J))
    (fun x => mem_sigmaList.2 (mem_productOrder x.1)), K.listProd_sigmaList C (productOrder J),
    ← K.transport_trans, ← K.transport_trans, prod]
  refine K.transport_congr (Equiv.ext fun p => ?_) _
  exact congrArg (Equiv.sigmaAssoc fun j v => S ⟨j, v⟩) (ListPos.tag_sigmaEquiv (productOrder J) p)

end Sigma

/-! ## Matchings of a product of two configurations -/

section Matchings

variable {K}

/-- The pairs of a set `M` of pairs of `T`, read in `S ⊕ T` through the second tag, as
`Unmatched.inl` reads pairs through the first. -/
def _root_.Contraction.Unmatched.inr (S : Type u) {T : Type u} (M : Finset (Sym2 T)) :
    Finset (Sym2 (S ⊕ T)) :=
  M.map ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩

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
  (Unmatched.inr (Unmatched N) M).map (sym2Equiv (Unmatched.inlEquiv T N)).toEmbedding

theorem lift_secondPairs {S T : Type u} (N : Finset (Sym2 S)) (M : Finset (Sym2 T)) :
    (secondPairs N M).map (Unmatched.lift (Unmatched.inl T N)) = Unmatched.inr S M := by
  rw [secondPairs, Unmatched.inr, Unmatched.inr, Finset.map_map, Finset.map_map]
  congr 1
  refine Function.Embedding.ext fun t => ?_
  simp only [Function.Embedding.trans_apply, sym2Equiv_apply, Unmatched.lift_apply,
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
    K.IsMatching (K.mul D P) (Unmatched.inr S M) := by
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

/-- A matching, transported along a bijection, is a matching of the transported configuration. -/
theorem IsMatching.transport {S S' : Type u} [Finite S] {C : Conf S} {N : Finset (Sym2 S)}
    (s : S ≃ S') (h : K.IsMatching C N) :
    K.IsMatching (K.transport s C) (N.map (sym2Equiv s).toEmbedding) := by
  have hs : ∀ a, K.typ (K.transport s C) (s a) = K.typ C a := fun a => by
    rw [K.typ_transport]
    simp
  refine ⟨fun t ht => ?_, fun t ht t' ht' hne a ha ha' => ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨a, b, hab, rfl, hc⟩ := h.1 t₀ ht₀
    refine ⟨s a, s b, fun e => hab (s.injective e), rfl, ?_⟩
    rwa [hs, hs]
  · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨t₀', ht₀', rfl⟩ := Finset.mem_map.1 ht'
    obtain ⟨a₀, ha₀, rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨a₀', ha₀', e⟩ := Sym2.mem_map.1 ha'
    rw [s.injective e] at ha₀'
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
    {N : Finset (Sym2 S)} {N' : Finset (Sym2 (Unmatched N))}
    (h : K.IsMatching C (stagedUnion N N')) :
    K.contract C (stagedUnion N N') =
      (K.contract C N).bind fun D =>
        (K.contract D N').map (K.transport (Unmatched.unionEquiv N N')) :=
  h4.2 h

/-- `S ⊔ (T \ ⋃ M) = (S ⊔ T) \ ⋃ M`, with `M` read through the second tag, as
`Unmatched.inlEquiv` for the first. -/
def _root_.Contraction.Unmatched.inrEquiv (S : Type u) {T : Type u} (M : Finset (Sym2 T)) :
    S ⊕ Unmatched M ≃ Unmatched (Unmatched.inr S M) where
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
    (Unmatched.inl S M).map (sym2Equiv (Equiv.sumComm T S)).toEmbedding = Unmatched.inr S M := by
  rw [Unmatched.inl, Unmatched.inr, Finset.map_map]
  congr 1
  refine Function.Embedding.ext fun t => ?_
  simp only [Function.Embedding.trans_apply, sym2Equiv_apply,
    Function.Embedding.coeFn_mk, Sym2.map_map]
  rfl

variable (K) in
/-- **(C3) in the second factor**: `(D P)/M = D (P/M)` for a matching `M` of `P`, read through
the second tag; from (C2), (C3) and commutativity, as Paper I says after the axioms. -/
theorem contract_mul_inr (h2 : K.Natural) (h3 : K.Local) {S T : Type u} [Finite S] [Finite T]
    (D : Conf S) {P : Conf T} {M : Finset (Sym2 T)} (hM : K.IsMatching P M) :
    K.contract (K.mul D P) (Unmatched.inr S M) =
      (K.contract P M).map fun E => K.transport (Unmatched.inrEquiv S M) (K.mul D E) := by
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
  simp only [Unmatched.inl, Unmatched.inr, Finset.mem_map, Function.Embedding.coeFn_mk]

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
  ((Equiv.refl _).sumCongr e₁).trans ((Unmatched.inrEquiv (Unmatched Nv) NL).trans
    ((Unmatched.mapEquiv (Unmatched.inlEquiv T Nv) (Unmatched.inr (Unmatched Nv) NL)).trans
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
        (K.contract (K.mul D P) (Unmatched.inr (Unmatched Nv) NL)).map
          (K.transport (Unmatched.mapEquiv (Unmatched.inlEquiv T Nv)
            (Unmatched.inr (Unmatched Nv) NL))) :=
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

/-! ## Lemma 4.3 -/

section Contraction

variable {K} {V : Type u} {S : V → Type u}

theorem ListPos.map_tag_inl {v : V} {l : List V} (t : Sym2 (S v)) :
    Sym2.map (ListPos.tag S (v :: l)) (Sym2.map (Sum.inl : S v → S v ⊕ ListPos S l) t) =
      Sym2.map (Sigma.mk v) t :=
  Sym2.map_map t

theorem ListPos.map_tag_inr {v : V} {l : List V} (t : Sym2 (ListPos S l)) :
    Sym2.map (ListPos.tag S (v :: l)) (Sym2.map (Sum.inr : ListPos S l → S v ⊕ ListPos S l) t) =
      Sym2.map (ListPos.tag S l) t :=
  Sym2.map_map t

/-- `⊔_v N_v`: the pairs of the matchings `N_v`, read in `Σ v, S v` through `r ↦ (v, r)`. -/
noncomputable def sigmaPairs [Fintype V] (N : ∀ v, Finset (Sym2 (S v))) :
    Finset (Sym2 (Σ v, S v)) :=
  Finset.univ.biUnion fun v =>
    (N v).map ⟨Sym2.map (Sigma.mk v), Sym2.map.injective sigma_mk_injective⟩

theorem mem_sigmaPairs [Fintype V] {N : ∀ v, Finset (Sym2 (S v))} {t : Sym2 (Σ v, S v)} :
    t ∈ sigmaPairs N ↔ ∃ v, ∃ t₀ ∈ N v, Sym2.map (Sigma.mk v) t₀ = t := by
  simp only [sigmaPairs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk]

/-- `(Σ v, S v) \ ⋃ ⊔_v N_v = Σ v, (S v \ ⋃ N_v)`. -/
def sigmaUnmatchedEquiv [Fintype V] (N : ∀ v, Finset (Sym2 (S v))) :
    Unmatched (sigmaPairs N) ≃ Σ v, Unmatched (N v) where
  toFun r := ⟨r.1.1, r.1.2, fun t ht hr =>
    r.2 _ (mem_sigmaPairs.2 ⟨r.1.1, t, ht, rfl⟩) (Sym2.mem_map.2 ⟨r.1.2, hr, rfl⟩)⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, by
    obtain ⟨v, r⟩ := x
    intro t ht hx
    obtain ⟨w, t₀, ht₀, rfl⟩ := mem_sigmaPairs.1 ht
    obtain ⟨a, ha, hax⟩ := Sym2.mem_map.1 hx
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hax
    rw [eq_of_heq h] at ha
    exact r.2 t₀ ht₀ ha⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem map_tag_mem_sigmaPairs [Fintype V] {N : ∀ v, Finset (Sym2 (S v))} :
    ∀ {l : List V} {t : Sym2 (ListPos S l)}, t ∈ listPairs N l →
      Sym2.map (ListPos.tag S l) t ∈ sigmaPairs N
  | [], _, ht => absurd ht (Finset.notMem_empty _)
  | v :: l, t, ht => by
    rcases mem_listPairs_cons.1 ht with ⟨t₀, ht₀, rfl⟩ | ⟨t₁, ht₁, rfl⟩
    · exact mem_sigmaPairs.2 ⟨v, t₀, ht₀, (ListPos.map_tag_inl t₀).symm⟩
    · exact (congrArg (· ∈ sigmaPairs N) (ListPos.map_tag_inr t₁)).mpr
        (map_tag_mem_sigmaPairs ht₁)

theorem exists_listPairs_tag {N : ∀ v, Finset (Sym2 (S v))} {w : V} {t₀ : Sym2 (S w)}
    (ht₀ : t₀ ∈ N w) :
    ∀ {l : List V}, w ∈ l →
      ∃ t ∈ listPairs N l, Sym2.map (ListPos.tag S l) t = Sym2.map (Sigma.mk w) t₀
  | [], hw => absurd hw List.not_mem_nil
  | v :: l, hw => by
    by_cases h : w = v
    · subst h
      exact ⟨Sym2.map Sum.inl t₀, mem_listPairs_cons.2 (Or.inl ⟨t₀, ht₀, rfl⟩),
        ListPos.map_tag_inl t₀⟩
    · obtain ⟨t₁, ht₁, e⟩ := exists_listPairs_tag ht₀ ((List.mem_cons.1 hw).resolve_left h)
      exact ⟨Sym2.map Sum.inr t₁, mem_listPairs_cons.2 (Or.inr ⟨t₁, ht₁, rfl⟩),
        (ListPos.map_tag_inr t₁).trans e⟩

/-- The pairs of the `N_v` in the product along `productOrder V`, transported along the tags, are
`⊔_v N_v`. -/
theorem map_listPairs_productOrder [Fintype V] (N : ∀ v, Finset (Sym2 (S v))) :
    (listPairs N (productOrder V)).map (sym2Equiv
      (ListPos.tagEquiv S (productOrder V) (productOrder_nodup V) mem_productOrder)).toEmbedding =
        sigmaPairs N := by
  ext t
  rw [Finset.mem_map]
  constructor
  · rintro ⟨t₀, ht₀, rfl⟩
    exact map_tag_mem_sigmaPairs ht₀
  · intro ht
    obtain ⟨w, t₀, ht₀, rfl⟩ := mem_sigmaPairs.1 ht
    exact exists_listPairs_tag ht₀ (mem_productOrder w)

/-- **Matchings of the factors give a matching of the product**: `⊔_v N_v` is a matching of
`∏_v C_v` when each `N_v` is a matching of `C_v`. -/
theorem isMatching_prod_sigmaPairs [Fintype V] [∀ v, Finite (S v)] {C : ∀ v, Conf (S v)}
    {N : ∀ v, Finset (Sym2 (S v))} (hN : ∀ v, K.IsMatching (C v) (N v)) :
    K.IsMatching (K.prod S C) (sigmaPairs N) := by
  rw [← map_listPairs_productOrder N]
  exact (isMatching_listPairs hN (productOrder V)).transport _

variable (K) in
/-- The product of a finite family of configurations that may be undefined: defined when each
is, as Paper I reads an expression with an undefined part. -/
noncomputable def prodOpt [Finite V] {T : V → Type u} (D : ∀ v, Option (Conf (T v))) :
    Option (Conf (Σ v, T v)) :=
  if h : ∀ v, (D v).isSome then some (K.prod T fun v => (D v).get (h v)) else none

theorem listProdOpt_of_isSome {T : V → Type u} {D : ∀ v, Option (Conf (T v))}
    (h : ∀ v, (D v).isSome) :
    ∀ l : List V, K.listProdOpt D l = some (K.listProd T (fun v => (D v).get (h v)) l)
  | [] => rfl
  | v :: l => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h v)
    have hga : (D v).get (h v) = a := Option.some_injective _ ((Option.some_get (h v)).trans ha)
    change (D v).bind (fun a => (K.listProdOpt D l).map fun b => K.mul a b) =
      some (K.mul ((D v).get (h v)) (K.listProd T (fun v => (D v).get (h v)) l))
    rw [listProdOpt_of_isSome h l, hga, ha]
    rfl

theorem listProdOpt_eq_none {T : V → Type u} {D : ∀ v, Option (Conf (T v))} {v : V}
    (hD : D v = none) : ∀ {l : List V}, v ∈ l → K.listProdOpt D l = none
  | [], hv => absurd hv List.not_mem_nil
  | w :: l, hv => by
    change (D w).bind (fun a => (K.listProdOpt D l).map fun b => K.mul a b) = none
    by_cases hw : v = w
    · subst hw
      rw [hD]
      rfl
    · rw [listProdOpt_eq_none hD ((List.mem_cons.1 hv).resolve_left hw)]
      cases D w <;> rfl

theorem prodOpt_eq_listProdOpt [Finite V] {T : V → Type u} [∀ v, Finite (T v)]
    (D : ∀ v, Option (Conf (T v))) (l : List V) (h₁ : l.Nodup) (h₂ : ∀ v, v ∈ l) :
    K.prodOpt D = (K.listProdOpt D l).map (K.transport (ListPos.tagEquiv T l h₁ h₂)) := by
  by_cases h : ∀ v, (D v).isSome
  · rw [prodOpt, dite_eq_left h, listProdOpt_of_isSome h l, K.prod_eq_listProd T _ l h₁ h₂]
    rfl
  · rw [prodOpt, dite_eq_right h]
    obtain ⟨v, hv⟩ := not_forall.1 h
    rw [listProdOpt_eq_none (Option.not_isSome_iff_eq_none.1 hv) (h₂ v)]
    rfl

variable (K) in
/-- **Lemma 4.3, Contraction of products** (Paper I, `staging:lem:products`): in a contraction
system with (C2), (C3) and (C4), for a finite family of configurations `C_v` with a matching
`N_v` of each, `(∏_v C_v) / ⊔_v N_v = ∏_v (C_v / N_v)`, an equality of partial maps, read
through the canonical bijection `(Σ v, S v) \ ⋃ ⊔_v N_v = Σ v, (S v \ ⋃ N_v)`. -/
theorem contract_prod (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged) [Fintype V]
    [∀ v, Finite (S v)] (C : ∀ v, Conf (S v)) (N : ∀ v, Finset (Sym2 (S v)))
    (hN : ∀ v, K.IsMatching (C v) (N v)) :
    K.contract (K.prod S C) (sigmaPairs N) =
      (K.prodOpt fun v => K.contract (C v) (N v)).map
        (K.transport (sigmaUnmatchedEquiv N).symm) := by
  obtain ⟨e, he, hc⟩ := K.exists_contract_listProd h2 h3 h4 C N hN (productOrder V)
  rw [prod, K.contract_congr _ (map_listPairs_productOrder N),
    h2 _ (isMatching_listPairs hN (productOrder V)), hc,
    prodOpt_eq_listProdOpt _ (productOrder V) (productOrder_nodup V) mem_productOrder]
  cases K.listProdOpt (fun v => K.contract (C v) (N v)) (productOrder V) with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    rw [← K.transport_trans, ← K.transport_trans, ← K.transport_trans]
    congr 1
    exact K.transport_congr (Equiv.ext fun p => Subtype.ext (he p)) _

end Contraction

end ContractionSystem

end Contraction
