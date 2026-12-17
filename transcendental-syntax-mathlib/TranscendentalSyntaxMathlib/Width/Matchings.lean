import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Lattice.Fold
import TranscendentalSyntax.Execution.Trees
import TranscendentalSyntax.Interactions.Slots
import TranscendentalSyntax.Interactions.Solvability
import TranscendentalSyntaxMathlib.Width.GradedFlows

/-!
# Matchings

Section 7 of Paper IV (Resources) at main 1bc4e5e9 opens with the matchings of a finite programme
`P` on a set of symbols `R`. A *position* `r` on `R` is an index `j(r)` with a position of its
list whose expression is a literal on `R`, of argument `t_r`. Two positions are *partners* when
their literals have one symbol and opposite signs and `t_r ≐ t_r'`, renamed apart, is solvable.
An instance `γ` of an index renames each variable `y` to `y_γ`. A *matching* is a finite set of
instances with a set of pairwise disjoint pairs of their occurrences on `R`, the *links*, each
joining the occurrences of two partners; it need be neither connected nor complete, and a link
may join two occurrences of one instance. It is *solvable* when the equations of its links have
a unifier, and hypothesis (H) says that every matching is solvable. A *tree matching* is one whose
graph, the instances with an edge for each link, is a tree, and a connected matching has the
cycle rank `|M_Γ| - |V_Γ| + 1`, as in Paper III (Logic) at main 1bc4e5e9, Section 6.1, before
Lemma 6.3 (LOG-077). Paper III's interactions, Definition 2.2 (LOG-002), have the same instances,
occurrences and links, but at least one instance. Definition 7.2 (RES-072) asks for heights: `P`
satisfies `H_d` on `R` when every matching has a ground unifier under which every argument on `R`
of every instance, linked or not, has height at most `d`, and `UH` when it satisfies `H_d` for
some `d`.
Row 14 of Table 5 of Theorem 7.12 (RES-082), being placed in Paper IV Section 7 with Proposition
"Graded clauses", calls `P` *graded* when, within each index, all the places of each variable
among the arguments on `R` have one depth; `hgt(P)` is the largest height of an argument on `R`.

This module states these definitions on the core's interactions, which have exactly this data:
* a matching is an interaction whose links satisfy the two conditions `complementary` and
  `disjoint` of the core's `Interaction.Admissible` (`IsMatching`); its equations and its
  solvability are the core's `Interaction.equations` and `Interaction.Solvable`, and partners are
  the core's complementary literals, whose arguments unify once renamed apart
  (`complementary_iff_solvable`);
* a connected matching (`Connected`) is exactly an admissible interaction on `R`
  (`admissible_iff`), and a tree matching (`IsTreeMatching`) one whose links are all bridges, the
  core's `Interaction.IsTree` (`isTreeMatching_iff`); the cycle rank is `cycleRank`;
* graded programmes (`GradedProgramme`), with one depth map for each index
  (`gradedProgramme_iff`), and exactly those whose arguments on `R` in one index form graded
  flows, the flows of the paper's sentence "We call a flow graded" (`gradedProgramme_iff_graded`);
  the height `hgt(P)` of a finite programme (`hgt`), the least bound of its arguments on `R`
  (`height_le_hgt`, `hgt_le`);
* (H) (`SatisfiesH`), `H_d` and `UH` (`SatisfiesHeight`, `UniformHeight`), with the remarks after
  Definition 7.2: `H_d` implies (H) and `H_{d+1}` (`SatisfiesHeight.satisfiesH`,
  `SatisfiesHeight.mono`).

The nodes, cells and rounds of a matching are in `Width/Rounds.lean`.

Uses, from the core: `Interaction` with `literal`, `endpoints`, `links`, `instances`, `Reaches`,
`Admissible`, `equations`, `Solvable` and `IsTree`; `Literal.Complementary`; `slot`, `unslot`,
`unslot_slot`; `Term.rename`, `Term.subst_rename`; `FiniteUnification.Solves`;
`ProtectedFork.height`; `ResourcePath.depthOK`. From this package: `Width/GradedFlows.lean`
(`PlaceAt`, `Graded`, `depthOK_iff`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ResourcePath ProtectedFork FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Matchings -/

/-- **Matchings** (Paper IV (Resources) at main 1bc4e5e9, Section 7, opening): the instances of an
interaction, each a copy of a clause of `P` with its variables renamed apart, and its links,
pairwise disjoint pairs of occurrences on `R`, each joining the occurrences of two partners. A
matching need be neither connected nor complete, and may have no instance. -/
structure IsMatching (P : ι → Clause Symbol) (R : Symbol → Prop)
    (Γ : TranscendentalSyntax.Interaction ι) : Prop where
  /-- Each link joins the occurrences of two partners on `R`. -/
  partners : ∀ l ∈ Γ.links, ∃ a b, Γ.literal P l.1 = some a ∧ Γ.literal P l.2 = some b ∧
    R a.symbol ∧ a.Complementary b
  /-- No occurrence lies in two links, and no link joins an occurrence to itself. -/
  disjoint : Γ.endpoints.Nodup

/-- **Partners** (Paper IV (Resources) at main 1bc4e5e9, Section 7, opening): two literals are
complementary, the core's `Literal.Complementary`, exactly when they have one symbol and opposite
signs and the equation of their arguments, with the variables of one renamed apart from those of
the other (here by `slot 0` and `slot 1`), is solvable. -/
theorem complementary_iff_solvable (a b : Literal Symbol) :
    a.Complementary b ↔ a.sign ≠ b.sign ∧ a.symbol = b.symbol ∧
      ∃ ρ : Nat → Term Symbol, Solves [(a.arg.rename (slot 0), b.arg.rename (slot 1))] ρ := by
  constructor
  · rintro ⟨hs, hf, ρ, τ, he⟩
    let σ : Nat → Term Symbol := fun v =>
      match unslot v with
      | some (0, x) => ρ x
      | some (_ + 1, x) => τ x
      | none => .var v
    refine ⟨hs, hf, σ, ?_⟩
    intro e he'
    simp only [List.mem_singleton] at he'
    subst he'
    simp only [Term.subst_rename]
    have h0 : (fun x => σ (slot 0 x)) = ρ := by
      funext x
      simp [σ, unslot_slot]
    have h1 : (fun x => σ (slot 1 x)) = τ := by
      funext x
      simp [σ, unslot_slot]
    rw [h0, h1]
    exact he
  · rintro ⟨hs, hf, ρ, hρ⟩
    have h := hρ _ (List.mem_singleton_self _)
    simp only [Term.subst_rename] at h
    exact ⟨hs, hf, _, _, h⟩

/-- A matching is **connected** when it has an instance and every instance is reached from the
first along links, so that any two instances are joined by a path of links (Paper III (Logic) at
main 1bc4e5e9, Definition 2.2, LOG-002, whose interactions have at least one instance). -/
def Connected (Γ : TranscendentalSyntax.Interaction ι) : Prop :=
  Γ.instances ≠ [] ∧ ∀ n < Γ.instances.length, Γ.Reaches 0 n

/-- **A connected matching is an admissible interaction on `R`**, in the core's sense (Paper IV
(Resources) at main 1bc4e5e9, Section 7, opening): the core's admissibility is the definition of a
matching with an instance and connected. -/
theorem admissible_iff {P : ι → Clause Symbol} {R : Symbol → Prop}
    {Γ : TranscendentalSyntax.Interaction ι} :
    Γ.Admissible P R ↔ IsMatching P R Γ ∧ Connected Γ :=
  ⟨fun h => ⟨⟨h.complementary, h.disjoint⟩, h.nonempty, h.connected⟩,
    fun ⟨hm, hn, hc⟩ => ⟨hn, hm.partners, hm.disjoint, hc⟩⟩

/-- A **tree matching** (Paper IV, Section 7, opening): a connected matching whose graph, with the
instances as vertices and an edge for each link, is a tree. In a connected graph this is the
condition that every link is a bridge, the core's `Interaction.IsTree`; it excludes loops and
parallel links (`Interaction.IsTree.not_loop`, `Interaction.IsTree.not_parallel`). -/
def IsTreeMatching (P : ι → Clause Symbol) (R : Symbol → Prop)
    (Γ : TranscendentalSyntax.Interaction ι) : Prop :=
  IsMatching P R Γ ∧ Connected Γ ∧ Γ.IsTree

theorem isTreeMatching_iff {P : ι → Clause Symbol} {R : Symbol → Prop}
    {Γ : TranscendentalSyntax.Interaction ι} :
    IsTreeMatching P R Γ ↔ Γ.Admissible P R ∧ Γ.IsTree := by
  rw [admissible_iff]
  exact ⟨fun ⟨hm, hc, ht⟩ => ⟨⟨hm, hc⟩, ht⟩, fun ⟨⟨hm, hc⟩, ht⟩ => ⟨hm, hc, ht⟩⟩

/-- The **cycle rank** `b(Γ) := |M_Γ| - |V_Γ| + 1` of a connected matching, for its links `M_Γ` and
its instances `V_Γ` (Paper IV, Section 7, opening, as in Paper III at main 1bc4e5e9, Section 6.1,
before Lemma 6.3, LOG-077). That it is at least `0`, and `0` exactly on tree matchings, are the
classical facts that Paper III recalls there; they are not formalised. -/
def cycleRank (Γ : TranscendentalSyntax.Interaction ι) : Int :=
  (Γ.links.length : Int) - Γ.instances.length + 1

/-! ## Graded programmes and their height -/

/-- **Graded programmes** (row 14 of Table 5 of Theorem 7.12, RES-082, of Paper IV at main
1bc4e5e9, being placed in Paper IV Section 7 with Proposition "Graded clauses"): within each index,
all the places of each variable among the arguments on `R` have one depth. -/
def GradedProgramme (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∀ (i : ι) (a b : Literal Symbol), Item.literal a ∈ P i → R a.symbol →
    Item.literal b ∈ P i → R b.symbol →
    ∀ x d e, GradedFlows.PlaceAt x d 0 a.arg → GradedFlows.PlaceAt x e 0 b.arg → d = e

/-- A programme is graded exactly when each index has one depth map that serves all its arguments
on `R` (row 14 of Table 5 of Theorem 7.12, RES-082, of Paper IV at main 1bc4e5e9). -/
theorem gradedProgramme_iff (P : ι → Clause Symbol) (R : Symbol → Prop) :
    GradedProgramme P R ↔
      ∀ i, ∃ δ : Nat → Nat, ∀ a, Item.literal a ∈ P i → R a.symbol → depthOK δ 0 a.arg := by
  constructor
  · intro h i
    classical
    let δ : Nat → Nat := fun x =>
      if hx : ∃ d a, Item.literal a ∈ P i ∧ R a.symbol ∧ GradedFlows.PlaceAt x d 0 a.arg then
        hx.choose else 0
    refine ⟨δ, fun a ha hR => (GradedFlows.depthOK_iff δ 0 a.arg).mpr fun x d hd => ?_⟩
    have hx : ∃ d a, Item.literal a ∈ P i ∧ R a.symbol ∧ GradedFlows.PlaceAt x d 0 a.arg :=
      ⟨d, a, ha, hR, hd⟩
    obtain ⟨a', ha', hR', hd'⟩ := hx.choose_spec
    simp only [δ, dite_eq_left hx]
    exact h i a' a ha' hR' ha hR x _ _ hd' hd
  · intro h i a b ha hRa hb hRb x d e hd he
    obtain ⟨δ, hδ⟩ := h i
    have h1 := (GradedFlows.depthOK_iff δ 0 a.arg).mp (hδ a ha hRa) x d hd
    have h2 := (GradedFlows.depthOK_iff δ 0 b.arg).mp (hδ b hb hRb) x e he
    exact h1.symm.trans h2

/-- **Graded programmes are those of graded flows**: a programme is graded exactly when any two
arguments on `R` of one index form a graded flow (`GradedFlows.Graded`; Proposition "Graded
clauses", being placed in Paper IV Section 7). In particular, a programme each of whose indices
has exactly two positions on `R` is graded exactly when the flow of each index is graded. -/
theorem gradedProgramme_iff_graded (P : ι → Clause Symbol) (R : Symbol → Prop) :
    GradedProgramme P R ↔
      ∀ (i : ι) (a b : Literal Symbol), Item.literal a ∈ P i → R a.symbol →
        Item.literal b ∈ P i → R b.symbol → GradedFlows.Graded a.arg b.arg := by
  constructor
  · intro h i a b ha hRa hb hRb x d e hd he
    rcases hd with hd | hd <;> rcases he with he | he
    · exact h i a a ha hRa ha hRa x d e hd he
    · exact h i a b ha hRa hb hRb x d e hd he
    · exact h i b a hb hRb ha hRa x d e hd he
    · exact h i b b hb hRb hb hRb x d e hd he
  · intro h i a b ha hRa hb hRb x d e hd he
    exact h i a b ha hRa hb hRb x d e (Or.inl hd) (Or.inr he)

/-- Every argument on `R` of `P` has height at most `H`. -/
def HeightsAtMost (P : ι → Clause Symbol) (R : Symbol → Prop) (H : Nat) : Prop :=
  ∀ i (a : Literal Symbol), Item.literal a ∈ P i → R a.symbol → height a.arg ≤ H

open scoped Classical in
/-- The height of an item as an argument on `R`: the height of the argument of a literal on `R`,
and `0` otherwise. -/
noncomputable def itemHeight (R : Symbol → Prop) : Item Symbol → Nat
  | .literal a => if R a.symbol then height a.arg else 0
  | .term _ => 0

/-- The largest height of an argument on `R` of a clause, `0` when there is none. -/
noncomputable def clauseHeight (R : Symbol → Prop) (C : Clause Symbol) : Nat :=
  (C.map (itemHeight R)).foldr max 0

/-- **The height of a finite programme** (Paper IV, Section 7, opening): the largest height
`hgt(P)` of an argument on `R`, `0` when there is none. -/
noncomputable def hgt [Fintype ι] (P : ι → Clause Symbol) (R : Symbol → Prop) : Nat :=
  Finset.univ.sup fun i => clauseHeight R (P i)

theorem le_foldr_max : ∀ {l : List Nat} {n : Nat}, n ∈ l → n ≤ l.foldr max 0
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => Nat.le_trans (le_foldr_max h) (Nat.le_max_right _ _)

theorem foldr_max_le : ∀ {l : List Nat} {H : Nat}, (∀ n ∈ l, n ≤ H) → l.foldr max 0 ≤ H
  | [], _, _ => Nat.zero_le _
  | n :: _, _, h => Nat.max_le.mpr ⟨h n (.head _), foldr_max_le fun m hm => h m (.tail _ hm)⟩

/-- Every argument on `R` of a finite programme has height at most `hgt(P)`. -/
theorem height_le_hgt [Fintype ι] {P : ι → Clause Symbol} {R : Symbol → Prop} :
    HeightsAtMost P R (hgt P R) := by
  intro i a ha hR
  have h1 : height a.arg ≤ clauseHeight R (P i) := by
    have h := le_foldr_max (List.mem_map_of_mem (f := itemHeight R) ha)
    have he : itemHeight R (Item.literal a) = height a.arg := by simp [itemHeight, hR]
    rw [he] at h
    exact h
  exact Nat.le_trans h1 (Finset.le_sup (f := fun i => clauseHeight R (P i)) (Finset.mem_univ i))

/-- `hgt(P)` is the least bound of the heights of the arguments on `R`. -/
theorem hgt_le [Fintype ι] {P : ι → Clause Symbol} {R : Symbol → Prop} {H : Nat}
    (h : HeightsAtMost P R H) : hgt P R ≤ H := by
  refine Finset.sup_le fun i _ => foldr_max_le fun n hn => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
  cases x with
  | term _ => exact Nat.zero_le _
  | literal a =>
    by_cases hR : R a.symbol
    · simpa [itemHeight, hR] using h i a hx hR
    · simp [itemHeight, hR]

/-! ## Hypothesis (H) and the height bounds -/

/-- **Hypothesis (H)** on `R` (Paper IV, Section 7, opening, from Paper III): every matching of `P`
on `R` is solvable. -/
def SatisfiesH (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ → Γ.Solvable P

/-- **The height bound `H_d`** (Definition 7.2, RES-072, of Paper IV at main 1bc4e5e9): every
matching of `P` on `R` has a ground unifier under which every argument on `R` of every instance,
linked or not, has height at most `d`. -/
def SatisfiesHeight (P : ι → Clause Symbol) (R : Symbol → Prop) (d : Nat) : Prop :=
  ∀ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ →
    ∃ σ : Nat → Term Symbol, Solves (Γ.equations P) σ ∧ (∀ x y, Term.Absent y (σ x)) ∧
      ∀ o a, Γ.literal P o = some a → R a.symbol →
        height ((a.arg.rename (slot o.inst)).subst σ) ≤ d

/-- **Uniform height `UH`** (Definition 7.2, RES-072): `H_d` for some `d`. -/
def UniformHeight (P : ι → Clause Symbol) (R : Symbol → Prop) : Prop :=
  ∃ d, SatisfiesHeight P R d

/-- `H_d` implies (H) (the remark after Definition 7.2, RES-072). -/
theorem SatisfiesHeight.satisfiesH {P : ι → Clause Symbol} {R : Symbol → Prop} {d : Nat}
    (h : SatisfiesHeight P R d) : SatisfiesH P R := fun Γ hΓ =>
  let ⟨σ, hσ, _⟩ := h Γ hΓ
  ⟨σ, hσ⟩

/-- `H_d` implies `H_{d'}` for `d ≤ d'` (the remark after Definition 7.2, RES-072). -/
theorem SatisfiesHeight.mono {P : ι → Clause Symbol} {R : Symbol → Prop} {d d' : Nat}
    (h : SatisfiesHeight P R d) (hd : d ≤ d') : SatisfiesHeight P R d' := fun Γ hΓ =>
  let ⟨σ, hσ, hg, hh⟩ := h Γ hΓ
  ⟨σ, hσ, hg, fun o a ho hR => Nat.le_trans (hh o a ho hR) hd⟩

end Matchings
end Contraction
