import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.Algebra

/-!
# Plain terms: the counts of step (g)

Step (g) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6 (label `proofs:thm:rec-tight`), counts plain terms: "the residual of an
assignment, the product of the plain terms of its instances, is a variant of `K_0` [...] Raising
one `n_J` from `1` to `2` adds the plain terms of one more instance, of any clause with the
leaves `J`; so these are empty. Hence `K_0 = ∅`". This module counts the plain terms, the items
that are terms and not literals, of lists, configurations and resolvents; the module `WireSums`
uses the counts for step (g).

* **Plain terms** (`isPlain`, `countPlain`, `Configuration.plainCount`): renaming and
  substituting keep plain terms plain (`isPlain_rename`, `isPlain_subst`), so variants have as
  many plain terms (`countPlain_of_variant`) and the count is defined on configurations. It adds
  up over products (`Configuration.plainCount_mul`, `Configuration.plainCount_prod`), and a
  configuration without literals and without plain terms is empty
  (`Configuration.eq_one_of_plainCount_eq_zero`).
* **The plain terms of a resolvent** (`countPlain_resolventWith`): for an admissible interaction,
  they are those of its instances, as a link joins two literals, so no plain term is linked.

Core declarations used: `Item`, `Clause`, `Item.rename`, `Item.subst` (from
`Interactions.Literals`); `Term` (from `Terms.Term`); `Variant` (from `Interactions.Variants`);
`Interaction`, `Interaction.Admissible`, `Interaction.item`, `Interaction.endpoints`,
`Interaction.occurrences`, `Interaction.unlinked`, `Occurrence` (from
`Interactions.Interaction`); `Interaction.resolventWith` (from `Interactions.Solvability`);
`Interaction.literal_eq_some` (from `Interactions.Occurrences`);
`Interaction.Admissible.exists_literal` (from `Interactions.Transfer`).
Package declarations used: `Configuration`, `Configuration.mk`, `Configuration.ind`,
`Configuration.one_def`, `Configuration.mk_mul_mk`, `Configuration.mulRep` (from
`ConfigurationAlgebra.Configuration`); `Configuration.Free`, `Configuration.free_mk` (from
`ConfigurationAlgebra.Algebra`).
-/

namespace Contraction

open TranscendentalSyntax

universe u

variable {Sym : Type u}

/-! ## Plain terms of lists and configurations -/

/-- **A plain term**: `true` for a term, `false` for a literal. -/
def isPlain : Item Sym → Bool
  | .term _ => true
  | .literal _ => false

theorem isPlain_rename (f : ℕ → ℕ) (x : Item Sym) : isPlain (x.rename f) = isPlain x := by
  cases x <;> rfl

theorem isPlain_subst (θ : ℕ → Term Sym) (x : Item Sym) : isPlain (x.subst θ) = isPlain x := by
  cases x <;> rfl

/-- **The number of plain terms of a list.** -/
def countPlain (L : Clause Sym) : ℕ :=
  L.countP isPlain

theorem countPlain_map_rename (f : ℕ → ℕ) (L : Clause Sym) :
    countPlain (L.map (Item.rename f)) = countPlain L := by
  rw [countPlain, countPlain, List.countP_map]
  congr 1
  funext x
  exact isPlain_rename f x

/-- **Variants have as many plain terms.** -/
theorem countPlain_of_variant {L L' : Clause Sym} (h : Variant L L') :
    countPlain L = countPlain L' := by
  obtain ⟨σ, hσ⟩ := h
  rw [← countPlain_map_rename σ L]
  exact List.Perm.countP_eq _ hσ

namespace Configuration

/-- **The number of plain terms of a configuration**: that of any of its lists. -/
def plainCount (E : Configuration Sym) : ℕ :=
  Quotient.liftOn E countPlain fun _ _ h => countPlain_of_variant h

@[simp] theorem plainCount_mk (L : Clause Sym) : (mk L).plainCount = countPlain L :=
  rfl

theorem plainCount_one : (1 : Configuration Sym).plainCount = 0 :=
  rfl

/-- **The plain terms of a product are those of its factors.** -/
theorem plainCount_mul (C D : Configuration Sym) :
    (C * D).plainCount = C.plainCount + D.plainCount := by
  induction C using ind with | h L => ?_
  induction D using ind with | h L' => ?_
  rw [mk_mul_mk, plainCount_mk, plainCount_mk, plainCount_mk, mulRep, countPlain,
    List.countP_append, ← countPlain, ← countPlain, countPlain_map_rename]

theorem plainCount_prod {ι : Type*} (b : Finset ι) (f : ι → Configuration Sym) :
    (∏ i ∈ b, f i).plainCount = ∑ i ∈ b, (f i).plainCount := by
  classical
  induction b using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, plainCount_one]
  | insert j b hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, plainCount_mul, ih]

/-- **A configuration without literals and without plain terms is empty.** -/
theorem eq_one_of_plainCount_eq_zero {E : Configuration Sym} (hE : E.Free Set.univ)
    (h : E.plainCount = 0) : E = 1 := by
  induction E using ind with | h L => ?_
  rw [free_mk] at hE
  rw [plainCount_mk, countPlain, List.countP_eq_zero] at h
  have hnil : L = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    cases x with
    | term t => exact absurd rfl (h _ hx)
    | literal a => exact hE _ hx (Set.mem_univ a.symbol)
  rw [hnil, one_def]

end Configuration

/-! ## The plain terms of a resolvent -/

/-- Counting the items of a list that satisfy `p`, through their positions. -/
theorem countP_range_getElem? {α : Type*} (p : α → Bool) : ∀ L : List α,
    (List.range L.length).countP (fun k => (L[k]?.map p).getD false) = L.countP p
  | [] => rfl
  | x :: L => by
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
      List.countP_cons, ← countP_range_getElem? p L]
    rfl

/-- Summing `h` over the items of a list, through their positions. -/
theorem sum_range_getElem? {α : Type*} (h : α → ℕ) : ∀ L : List α,
    ((List.range L.length).map fun k => (L[k]?.map h).getD 0).sum = (L.map h).sum
  | [] => rfl
  | x :: L => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
      List.map_cons, List.sum_cons, ← sum_range_getElem? h L]
    rfl

/-- **The plain terms of a resolvent are those of its instances**: a link joins literals, so
every plain term of an instance is unlinked, and renaming and substituting keep it plain. -/
theorem countPlain_resolventWith {ι : Type*} {P : ι → Clause Sym} {A : Sym → Prop}
    {δ : Interaction ι} (hδ : δ.Admissible P A) (μ : ℕ → Term Sym) :
    countPlain (δ.resolventWith P μ) = (δ.instances.map fun i => countPlain (P i)).sum := by
  classical
  unfold Interaction.resolventWith Interaction.unlinked Interaction.occurrences
  rw [countPlain, List.countP_filterMap, List.countP_filter, List.countP_flatMap,
    ← sum_range_getElem? (fun i => countPlain (P i)) δ.instances]
  congr 1
  refine List.map_congr_left fun n hn => ?_
  obtain ⟨i, hi⟩ : ∃ i, δ.instances[n]? = some i :=
    ⟨_, List.getElem?_eq_getElem (List.mem_range.1 hn)⟩
  simp only [Function.comp_apply, hi, Option.map_some, Option.getD_some, List.countP_map]
  rw [countPlain, ← countP_range_getElem? isPlain (P i)]
  refine List.countP_congr fun k _ => ?_
  have hitem : δ.item P ⟨n, k⟩ = (P i)[k]? := by
    simp [Interaction.item, hi]
  simp only [Function.comp_apply, hitem]
  cases hk : (P i)[k]? with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.getD_some, isPlain_subst, isPlain_rename]
    cases x with
    | literal a => simp [isPlain]
    | term t =>
      have hne : (⟨n, k⟩ : Occurrence) ∉ δ.endpoints := fun he => by
        obtain ⟨a, ha⟩ := hδ.exists_literal he
        rw [Interaction.literal_eq_some, hitem, hk] at ha
        cases ha
      simp [isPlain, hne]

end Contraction
