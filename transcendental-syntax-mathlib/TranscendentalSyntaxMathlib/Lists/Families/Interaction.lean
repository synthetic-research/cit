import TranscendentalSyntaxMathlib.Lists.Families.MatchingOn

/-!
# Families, interactions and weighted execution

The contraction paper at a38b294d, Section 6: Definition 6.1 (families), Definition 6.2
(interactions) and Definition 6.3 (weighted execution).

* **Definition 6.1.** A family (`Family`) has configurations `C_i`, given by representative
  lists `L_i` (`Family.clause`), degrees `n_i ≥ 1` and weights `w_i`, with finitely many indices
  of each degree. It presents the programme `S_P = ∑ wᵢ z^{nᵢ} Cᵢ` (`Family.programme`).
* **Definition 6.2.** An instance is a pair `(i, j)` of an index and a number; the paper numbers
  from `1`, this file from `0`. Instance `v` renames each variable `x` of `L_i` to
  `Nat.pair (code v) x`, for an injective code of the instances in the naturals (`Family.item`), so
  that different instances share no variable. An occurrence is an instance with a position
  (`Family.occurrences`). An interaction (`Interaction`) is a finite set of instances with a
  matching on `A` of their occurrences. It is connected, solvable or closed
  (`Interaction.Connected`, `Interaction.Solvable`, `Interaction.Closed`), and has a residual,
  a degree and a weight. An isomorphism (`Interaction.Iso`) is a bijection of the instances
  that keeps indices and carries links onto links; the automorphisms form a finite group,
  counted by `Nat.card (Iso Γ Γ)`.
* **Definition 6.3.** The weighted execution (`Family.weightedExecution`) sums
  `w(Γ) z^{deg Γ} res(Γ) / |Aut Γ|` over the isomorphism classes of connected, solvable, closed
  interactions; in degree `d` it is a sum over the classes of degree `d`, evaluated at a
  representative of each class. The field has characteristic `0`, so that `|Aut Γ|` is not `0`
  in it.
-/

namespace Contraction

open TranscendentalSyntax Configuration
open MonoidAlgebra (single)

universe u v

/-- **Definition 6.1.** A *family*: configurations, given by representative lists, with degrees
at least `1` and weights, and finitely many indices of each degree. -/
structure Family (k : Type*) (Symbol : Type u) (I : Type v) where
  /-- The representative list `L_i` of the configuration `C_i`. -/
  clause : I → List (Item Symbol)
  /-- The degree `n_i`. -/
  degree : I → ℕ
  /-- The weight `w_i`. -/
  weight : I → k
  one_le_degree : ∀ i, 1 ≤ degree i
  finite_degree : ∀ d, {i | degree i = d}.Finite

namespace Family

variable {k : Type*} {Symbol : Type u} {I : Type v}

/-- **Definition 6.1.** The programme `S_P = ∑ wᵢ z^{nᵢ} Cᵢ` presented by a family. -/
noncomputable def programme [Field k] (P : Family k Symbol I) : PowerSeries (ConfigurationAlgebra k Symbol) :=
  PowerSeries.mk fun d => ∑ i ∈ (P.finite_degree d).toFinset,
    P.weight i • single (Configuration.mk (P.clause i)) 1

/-- A family has countably many indices. -/
theorem countable (P : Family k Symbol I) : Countable I := by
  have h : (Set.univ : Set I) = ⋃ d, {i | P.degree i = d} := by
    ext i
    simp
  exact Set.countable_univ_iff.1 (h ▸ Set.countable_iUnion fun d => (P.finite_degree d).countable)

variable (P : Family k Symbol I)

/-- An injective code of the instances in the naturals. -/
noncomputable def code (P : Family k Symbol I) : I × ℕ → ℕ :=
  haveI := P.countable
  Classical.choose (Countable.exists_injective_nat (I × ℕ))

theorem code_injective (P : Family k Symbol I) : Function.Injective P.code := by
  have := P.countable
  exact Classical.choose_spec (Countable.exists_injective_nat (I × ℕ))

/-- The item at the occurrence `(v, p)`: the item at position `p` of `L_i`, for `v = (i, j)`,
with each variable `x` renamed `Nat.pair (code v) x` (a term past the end of `L_i`). -/
noncomputable def item (o : (I × ℕ) × ℕ) : Item Symbol :=
  ((P.clause o.1.1).getD o.2 (.term (.var 0))).rename (Nat.pair (P.code o.1))

/-- The occurrences of a finite set of instances. -/
def occurrences [DecidableEq I] (V : Finset (I × ℕ)) : Finset ((I × ℕ) × ℕ) :=
  V.biUnion fun v => (Finset.range (P.clause v.1).length).image fun p => (v, p)

theorem mem_occurrences [DecidableEq I] {V : Finset (I × ℕ)} {o : (I × ℕ) × ℕ} :
    o ∈ P.occurrences V ↔ o.1 ∈ V ∧ o.2 < (P.clause o.1.1).length := by
  simp only [occurrences, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨v, hv, p, hp, rfl⟩
    exact ⟨hv, hp⟩
  · intro h
    exact ⟨o.1, h.1, o.2, h.2, rfl⟩

/-- The degree of a finite set of instances: the sum of the degrees of their indices. -/
def degreeOf (V : Finset (I × ℕ)) : ℕ := ∑ v ∈ V, P.degree v.1

/-- The weight of a finite set of instances: the product of the weights of their indices. -/
def weightOf [CommMonoid k] (V : Finset (I × ℕ)) : k := ∏ v ∈ V, P.weight v.1

/-- The item at an occurrence past the end of its list is not a literal. -/
theorem head_item_of_le {o : (I × ℕ) × ℕ} (h : (P.clause o.1.1).length ≤ o.2) :
    Item.head (P.item o) = none := by
  rw [item, List.getD_eq_default _ _ h, Item.head_rename]
  rfl

theorem lt_length_of_isLiteralOn {A : Set Symbol} {o : (I × ℕ) × ℕ}
    (h : IsLiteralOn A (P.item o)) : o.2 < (P.clause o.1.1).length := by
  by_contra h'
  obtain ⟨_, f, hf, -⟩ := isLiteralOn_iff_head.1 h
  rw [P.head_item_of_le (not_lt.1 h')] at hf
  cases hf

end Family

variable {k : Type*} {Symbol : Type u} {I : Type v}

/-- Two instances joined by a link of `M`. -/
def Linked (M : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))) (v v' : I × ℕ) : Prop :=
  ∃ Q ∈ M, (Q.1.1 = v ∧ Q.2.1 = v') ∨ (Q.1.1 = v' ∧ Q.2.1 = v)

theorem Linked.symm {M : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))} {v v' : I × ℕ}
    (h : Linked M v v') : Linked M v' v := by
  obtain ⟨Q, hQ, h⟩ := h
  exact ⟨Q, hQ, h.symm⟩

/-- A set of instances is *connected* by the links `M` when it is nonempty and any two of its
instances are joined by a chain of links. -/
def IsConnected (V : Finset (I × ℕ)) (M : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))) : Prop :=
  V.Nonempty ∧ ∀ v ∈ V, ∀ v' ∈ V, Relation.ReflTransGen (Linked M) v v'

/-- **Definition 6.2.** An *interaction* of a family on `A`: a finite set of instances with a
matching on `A` of their occurrences. -/
structure Interaction (P : Family k Symbol I) (A : Set Symbol) where
  /-- The instances. -/
  instances : Finset (I × ℕ)
  /-- The links: the pairs of the matching. -/
  links : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))
  isMatching : IsMatching A P.item links
  mem_instances : ∀ Q ∈ links, Q.1.1 ∈ instances ∧ Q.2.1 ∈ instances

namespace Interaction

variable {P : Family k Symbol I} {A : Set Symbol} (Γ : Interaction P A)

/-- The links of an interaction join occurrences of its instances. -/
theorem pairsIn [DecidableEq I] : PairsIn (P.occurrences Γ.instances) Γ.links := fun Q hQ =>
  ⟨P.mem_occurrences.2 ⟨(Γ.mem_instances Q hQ).1,
      P.lt_length_of_isLiteralOn (Γ.isMatching.isPair Q hQ).isLiteralOn_fst⟩,
    P.mem_occurrences.2 ⟨(Γ.mem_instances Q hQ).2,
      P.lt_length_of_isLiteralOn (Γ.isMatching.isPair Q hQ).isLiteralOn_snd⟩⟩

/-- An interaction is *connected* when it has an instance and any two of its instances are
joined by a chain of links. -/
def Connected : Prop := IsConnected Γ.instances Γ.links

/-- An interaction is *solvable* when its matching is. -/
def Solvable : Prop := Contraction.Solvable P.item Γ.links

/-- An interaction is *closed* when its matching is: every literal on `A` of its occurrences is
in a link. -/
def Closed [DecidableEq I] : Prop := IsClosedOn A P.item (P.occurrences Γ.instances) Γ.links

/-- The *residual* of an interaction: the contraction of its occurrences along its links. -/
noncomputable def residual [DecidableEq I] : Configuration Symbol :=
  residualOn P.item (P.occurrences Γ.instances) Γ.links

/-- The *degree* of an interaction. -/
def degree : ℕ := P.degreeOf Γ.instances

/-- The *weight* of an interaction. -/
def weight [CommMonoid k] : k := P.weightOf Γ.instances

/-- An *isomorphism* of interactions: a bijection of instances that keeps indices and carries
links onto links, positions included. -/
structure Iso (Γ Γ' : Interaction P A) where
  /-- The bijection of instances. -/
  toEquiv : Γ.instances ≃ Γ'.instances
  index_eq : ∀ v, (toEquiv v : I × ℕ).1 = (v : I × ℕ).1
  links_iff : ∀ (v w : Γ.instances) (p q : ℕ),
    (((v : I × ℕ), p), ((w : I × ℕ), q)) ∈ Γ.links ↔
      (((toEquiv v : I × ℕ), p), ((toEquiv w : I × ℕ), q)) ∈ Γ'.links

namespace Iso

variable {Γ} {Γ' Γ'' : Interaction P A}

theorem ext {α β : Iso Γ Γ'} (h : α.toEquiv = β.toEquiv) : α = β := by
  cases α
  cases β
  cases h
  rfl

/-- The identity isomorphism. -/
def refl (Γ : Interaction P A) : Iso Γ Γ where
  toEquiv := Equiv.refl _
  index_eq _ := rfl
  links_iff _ _ _ _ := Iff.rfl

/-- The inverse isomorphism. -/
def symm (α : Iso Γ Γ') : Iso Γ' Γ where
  toEquiv := α.toEquiv.symm
  index_eq v := by
    have := α.index_eq (α.toEquiv.symm v)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  links_iff v w p q := by
    have := α.links_iff (α.toEquiv.symm v) (α.toEquiv.symm w) p q
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.symm

/-- The composite of two isomorphisms. -/
def trans (α : Iso Γ Γ') (β : Iso Γ' Γ'') : Iso Γ Γ'' where
  toEquiv := α.toEquiv.trans β.toEquiv
  index_eq v := (β.index_eq _).trans (α.index_eq v)
  links_iff v w p q := (α.links_iff v w p q).trans (β.links_iff _ _ p q)

instance : Finite (Iso Γ Γ') := by
  classical
  exact Finite.of_injective Iso.toEquiv fun _ _ h => ext h

end Iso

/-- The number of automorphisms of an interaction, `|Aut Γ|`. -/
noncomputable def autCard : ℕ := Nat.card (Iso Γ Γ)

variable (P A) in
/-- Isomorphism of interactions, as an equivalence relation. -/
def isoSetoid : Setoid (Interaction P A) where
  r Γ Γ' := Nonempty (Iso Γ Γ')
  iseqv := ⟨fun Γ => ⟨Iso.refl Γ⟩, fun ⟨α⟩ => ⟨α.symm⟩, fun ⟨α⟩ ⟨β⟩ => ⟨α.trans β⟩⟩

end Interaction

open Interaction in
open Classical in
/-- **Definition 6.3.** The *weighted execution* of a family on `A`: in degree `d`, the sum over
the isomorphism classes of connected, solvable, closed interactions of degree `d` of
`w(Γ) res(Γ) / |Aut Γ|`, at a representative `Γ` of each class. -/
noncomputable def Family.weightedExecution [Field k] [CharZero k] [DecidableEq I]
    (P : Family k Symbol I)
    (A : Set Symbol) : PowerSeries (ConfigurationAlgebra k Symbol) :=
  PowerSeries.mk fun d => ∑ᶠ q : Quotient (isoSetoid P A),
    if q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧ q.out.degree = d then
      (q.out.weight / (q.out.autCard : k)) • single q.out.residual 1
    else 0

end Contraction
