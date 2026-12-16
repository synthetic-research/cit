import Mathlib.Data.Set.Finite.List
import TranscendentalSyntaxMathlib.Lists.Families.Interaction
import TranscendentalSyntaxMathlib.Lists.Families.Links
import TranscendentalSyntax.Execution.Execution

/-!
# The quantities of the classes of execution

The contraction paper at a38b294d, Definition 6.3 read through the paragraph after
Definition 6.2: the weighted execution of a family `P` on `A` sums over the isomorphism classes of
connected, solvable, closed interactions, and these are the classes of the first paper's execution
of `P` on `A` under closure (the first paper at f4bcd4dd, Definition 2.9: the accepted
interactions up to isomorphism, the core's `TranscendentalSyntax.Execution`, each class with the
resolvent of the representative the execution fixes, `Execution.resolvent`). This module gives
these classes their degree, weight and number of automorphisms, on the core's interactions.

* **The quantities of a class** (`Family.classDegree`, `Family.classWeight`,
  `Family.classAutCard`) are read on the representative the execution fixes, as for the
  resolvent. The number of automorphisms is that of the isomorphisms on the instances
  (`InstanceIso.autCard`, Definition 6.2's isomorphisms read on the first paper's interactions).
* **They do not depend on the representative** (`Family.classDegree_mk`, `Family.classWeight_mk`,
  `Family.classAutCard_mk`). Isomorphic interactions whose links match literals have the same
  indices, each as many times (`indices_eq_of_isomorphic`): an isomorphism on the instances keeps
  the index of each instance.
* **Finitely many classes have degree `d`** (`Family.finite_classesOfDegree`). An accepted
  interaction of degree `d` has at most `d` instances, each of an index of degree at most `d`, and
  its links are distinct pairs of occurrences of these instances. So finitely many accepted
  interactions have degree `d`, and each class has one of them as its representative.

The weighted execution of Definition 6.3 as a sum over these classes is in
`TranscendentalSyntaxMathlib/Lists/Translation/Execution.lean`.
-/

namespace Contraction

open TranscendentalSyntax

universe u v

variable {k : Type*} {Symbol : Type u} {I : Type v}

/-! ## The quantities of a class -/

namespace Family

variable (P : Family k Symbol I) (A : Set Symbol)

/-- The degree of a class of the first paper's execution under closure: the sum of the degrees of
the indices of the representative the execution fixes. -/
noncomputable def classDegree (κ : Execution P.clause (· ∈ A) .closed) : ℕ :=
  ((Execution.rep P.clause (· ∈ A) .closed κ).instances.map P.degree).sum

/-- The weight of a class: the product of the weights of the indices of its representative. -/
noncomputable def classWeight [CommMonoid k] (κ : Execution P.clause (· ∈ A) .closed) : k :=
  ((Execution.rep P.clause (· ∈ A) .closed κ).instances.map P.weight).prod

/-- The number of automorphisms of a class: that of its representative, as isomorphisms on the
instances. -/
noncomputable def classAutCard (κ : Execution P.clause (· ∈ A) .closed) : ℕ :=
  InstanceIso.autCard (Execution.rep P.clause (· ∈ A) .closed κ)

end Family

/-! ## The quantities of a class do not depend on its representative -/

variable {P : Family k Symbol I} {A : Set Symbol}

/-- Isomorphic interactions of the first paper whose links match literals have the same indices. -/
theorem indices_eq_of_isomorphic {δ δ' : TranscendentalSyntax.Interaction I}
    (h : LinksMatch P.clause (· ∈ A) δ) (h' : LinksMatch P.clause (· ∈ A) δ')
    (hi : TranscendentalSyntax.Interaction.Isomorphic δ δ') :
    (δ'.instances : Multiset I) = δ.instances := by
  obtain ⟨f⟩ := (isomorphic_iff_nonempty_instanceIso h.linksAtInstances h'.linksAtInstances).1 hi
  have hl : ∀ l : List I, (l : Multiset I) = Finset.univ.val.map fun t : Fin l.length => l[t] :=
    fun l => by simp
  rw [hl δ'.instances, hl δ.instances, ← Multiset.map_univ_val_equiv f.toEquiv, Multiset.map_map]
  congr 1
  funext t
  exact f.index_eq t

namespace Family

theorem instances_rep_mk {δ : TranscendentalSyntax.Interaction I}
    (h : δ.Accepted P.clause (· ∈ A) .closed) :
    ((Execution.rep P.clause (· ∈ A) .closed
      (Execution.mk P.clause (· ∈ A) .closed δ h)).instances : Multiset I) = δ.instances :=
  open scoped Classical in indices_eq_of_isomorphic (linksMatch_of_admissible h.admissible)
    (linksMatch_of_admissible (Execution.rep_accepted P.clause (· ∈ A) .closed _).admissible)
    (Execution.isomorphic_rep P.clause (· ∈ A) .closed δ h)

theorem classDegree_mk {δ : TranscendentalSyntax.Interaction I}
    (h : δ.Accepted P.clause (· ∈ A) .closed) :
    P.classDegree A (Execution.mk P.clause (· ∈ A) .closed δ h) =
      (δ.instances.map P.degree).sum := by
  rw [classDegree, ← Multiset.sum_coe, ← Multiset.map_coe, instances_rep_mk h, Multiset.map_coe,
    Multiset.sum_coe]

theorem classWeight_mk [CommMonoid k] {δ : TranscendentalSyntax.Interaction I}
    (h : δ.Accepted P.clause (· ∈ A) .closed) :
    P.classWeight A (Execution.mk P.clause (· ∈ A) .closed δ h) =
      (δ.instances.map P.weight).prod := by
  rw [classWeight, ← Multiset.prod_coe, ← Multiset.map_coe, instances_rep_mk h, Multiset.map_coe,
    Multiset.prod_coe]

theorem classAutCard_mk {δ : TranscendentalSyntax.Interaction I}
    (h : δ.Accepted P.clause (· ∈ A) .closed) :
    P.classAutCard A (Execution.mk P.clause (· ∈ A) .closed δ h) = InstanceIso.autCard δ :=
  (InstanceIso.autCard_eq_of_isomorphic (linksMatch_of_admissible h.admissible).linksAtInstances
    (linksMatch_of_admissible
      (Execution.rep_accepted P.clause (· ∈ A) .closed _).admissible).linksAtInstances
    (Execution.isomorphic_rep P.clause (· ∈ A) .closed δ h))

/-! ## Finitely many classes of each degree -/

/-- Finitely many lists of length at most `n` have all their elements in a finite set `s`. -/
private theorem finite_lists_mem {α : Type*} (s : Finset α) (n : ℕ) :
    {l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ s}.Finite := by
  refine ((List.finite_length_le s n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hn, hs⟩
  exact ⟨l.attachWith (· ∈ s) hs, by simpa using hn, List.attachWith_map_subtype_val hs⟩

variable (P A)

/-- Finitely many classes of the first paper's execution under closure have degree `d`. -/
theorem finite_classesOfDegree (d : ℕ) :
    {κ : Execution P.clause (· ∈ A) .closed | P.classDegree A κ = d}.Finite := by
  -- The indices of degree at most `d`, a bound on the lengths of their clauses, and the
  -- occurrences of instances numbered below `d` at positions below that bound.
  obtain ⟨J, hJ⟩ : ∃ J : Finset I, ∀ i, i ∈ J ↔ P.degree i ≤ d := by
    have h : {i | P.degree i ≤ d}.Finite :=
      ((Set.finite_le_nat d).biUnion fun n _ => P.finite_degree n).subset fun i hi =>
        Set.mem_biUnion (x := P.degree i) hi rfl
    exact ⟨h.toFinset, fun i => h.mem_toFinset⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ i ∈ J, (P.clause i).length ≤ B :=
    ⟨J.sup fun i => (P.clause i).length,
      fun _ hi => Finset.le_sup (f := fun i => (P.clause i).length) hi⟩
  obtain ⟨O, hO⟩ : ∃ O : Finset Occurrence, ∀ o : Occurrence, o.inst < d → o.pos < B → o ∈ O :=
    ⟨(Finset.range d ×ˢ Finset.range B).image fun p => ⟨p.1, p.2⟩, fun o h₁ h₂ =>
      Finset.mem_image.2 ⟨(o.inst, o.pos), Finset.mem_product.2
        ⟨Finset.mem_range.2 h₁, Finset.mem_range.2 h₂⟩, rfl⟩⟩
  -- Finitely many accepted interactions have degree `d`.
  have hT : {δ : TranscendentalSyntax.Interaction I |
      δ.Accepted P.clause (· ∈ A) .closed ∧ (δ.instances.map P.degree).sum = d}.Finite := by
    refine (((finite_lists_mem J d).prod (finite_lists_mem (O ×ˢ O) (O ×ˢ O).card)).image
      fun p => (⟨p.1, p.2⟩ : TranscendentalSyntax.Interaction I)).subset ?_
    rintro ⟨is, ls⟩ ⟨hacc, hd⟩
    have hlen : is.length ≤ d := by
      have h := List.length_le_sum_of_one_le (is.map P.degree) fun n hn => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hn
        exact P.one_le_degree i
      rwa [List.length_map, hd] at h
    have hJis : ∀ i ∈ is, i ∈ J := fun i hi =>
      (hJ i).2 ((List.le_sum_of_mem (List.mem_map_of_mem hi)).trans_eq hd)
    have hocc : ∀ (o : Occurrence) (a : Literal Symbol),
        (⟨is, ls⟩ : TranscendentalSyntax.Interaction I).literal P.clause o = some a → o ∈ O := by
      intro o a ho
      obtain ⟨i, hi, hx⟩ := TranscendentalSyntax.Interaction.item_eq_some.1
        (TranscendentalSyntax.Interaction.literal_eq_some.1 ho)
      obtain ⟨hinst, rfl⟩ := List.getElem?_eq_some_iff.1 hi
      exact hO o (hinst.trans_le hlen) ((List.getElem?_eq_some_iff.1 hx).1.trans_le
        (hB _ (hJis _ (List.getElem_mem hinst))))
    have hls : ∀ l ∈ ls, l ∈ O ×ˢ O := fun l hl => by
      obtain ⟨a, b, ha, hb, -⟩ := hacc.admissible.complementary l hl
      exact Finset.mem_product.2 ⟨hocc _ _ ha, hocc _ _ hb⟩
    have hnd : ls.Nodup :=
      (TranscendentalSyntax.Interaction.endpoints_nodup_iff.1 hacc.admissible.disjoint).2.imp
        fun h e => h.1 (congrArg Prod.fst e)
    refine ⟨(is, ls), ⟨⟨hlen, hJis⟩, ?_, hls⟩, rfl⟩
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card fun l hl => hls l (List.mem_toFinset.1 hl)
  -- A class is the class of its representative, which is accepted and of the same degree.
  refine (hT.preimage (f := Execution.rep P.clause (· ∈ A) .closed) fun κ _ κ' _ he => ?_).subset
    fun κ hκ => ⟨Execution.rep_accepted P.clause (· ∈ A) .closed κ, hκ⟩
  rw [← Execution.mk_out P.clause (· ∈ A) .closed κ, ← Execution.mk_out P.clause (· ∈ A) .closed κ']
  exact congrArg _ (Subtype.ext he)

end Family

end Contraction
