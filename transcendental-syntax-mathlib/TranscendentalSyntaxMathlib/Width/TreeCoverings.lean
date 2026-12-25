import Mathlib.Data.List.Dedup
import TranscendentalSyntaxMathlib.Width.AddressTrees

/-!
# Tree coverings and fixed heights

Proposition 7.5(1) (RES-075) of Paper IV (Resources), Section 7.2 ("Small witnesses"), for all
programmes: `P` satisfies `H_d` on `R` exactly when every tree matching has a ground unifier under
which every argument on `R` has height at most `d` (`satisfiesHeight_iff_treeMatchings`). The
proof is the printed one (Appendix A.6): a matching with no such unifier has a clash, or a walk of
`d + 1` edges in its cell graph from the cell of an argument (Lemma 7.1(2), `Width/Cells.lean`),
and both are copied into a tree covering of the matching, which is a tree matching.

* **Darts and reduced walks** (`darts`, `IsReducedWalk`, `walksUpTo`): each link gives two darts,
  one in each direction; a reduced walk from an instance `γ₀` is a sequence of darts, each
  beginning where the one before it ends, none followed by its reverse. Walks are listed with
  their last dart first. When links are disjoint, a dart is determined by the occurrence where it
  begins (`dart_eq_of_fst_eq`).
* **The tree covering** (`treeCovering`): the reduced walks from `γ₀` with at most `N` darts, each
  a copy of the instance where it ends, linked to the walk without its last dart along that dart.
  It is a well-formed address tree whose links join partners (`treeCovering_wellFormed`,
  `treeCovering_partners`), so a tree matching. Cutting it at `N` darts keeps it finite; the paper's
  covering is the union over `N`.
* **Copies along walks** (Lemma A.28, RES-113, `Related.lifts`): if two places are related by `∼`,
  then from every copy of the instance of either, some copy of the instance of the other, at most
  `W` darts deeper in the covering, holds a copy of it related to the copy of the first, for one
  `W`, in every tree covering cut deep enough. The printed proof follows a walk; here the end of
  the lift of the walk is replaced by such a copy: its depth is bounded, but no path to it from
  the first copy is given. The statement is made symmetric, which the rule of symmetry needs.
* **Clashes and walks are copied** (`Clash.exists_treeCovering`, `WalkFrom.exists_treeCovering`):
  a clash of a matching gives a clash of a tree covering, and a walk of `n` edges from the cell of
  an argument gives one from the cell of a copy of that argument. So if a matching has a clash,
  some tree matching has a clash (`Clash.exists_treeMatching`, Proposition 7.4, RES-074, its
  sentence on clashes).
* **Proposition 7.5(1)** (`satisfiesHeight_iff_treeMatchings`), with a symbol for the paper's `nil`;
  and the form that the decision of `H_d` uses (`exists_treeCovering_of_not_satisfiesHeight`): when
  `H_d` fails, some tree covering, a well-formed address tree whose links join partners, has no
  family within height `d`.

Uses, from the core: `Interaction` with `literal`, `links`, `endpoints`,
`Interaction.endpoints_nodup_iff`, `Interaction.link_eq_of_mem`,
`Interaction.inst_lt_of_literal_eq_some`; `Occurrence.eq_mk`; `slot`, `slot_inj`; `Term.rename`,
`Term.subst_var`, `Term.subst_symbol`, `Term.subst_pair`. From Mathlib: `List.dedup`,
`List.nodup_dedup`, `List.mem_dedup`. From this package: `Width/AddressTrees.lean`
(`AddressTree`, `AddressTree.WellFormed`, `AddressTree.Partners`, `AddressTree.literal_index`,
`AddressTree.linkOf_mem`, `AddressTree.WellFormed.isTreeMatching`,
`AddressTree.WellFormed.hasGroundUnifier_iff`, `AddressTree.FamilyWithin`), `Width/Cells.lean`
(`HasGroundUnifier`, `Clash`, `WalkFrom`, `hasGroundUnifier_iff`), `Width/Rounds.lean` (`Place`,
`TermAt`, `OnR`, `SameNode`, `Base`, `Related`, `subtermAt`), `Width/RouteFlows.lean`
(`literalAt`, `literal_eq_literalAt`) and `Width/Matchings.lean` (`IsMatching`, `IsTreeMatching`,
`SatisfiesHeight`).
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax ProtectedFork FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Renaming and subterms -/

theorem rename_eq_symbol {f : Nat → Nat} {c : Symbol} :
    ∀ {t : Term Symbol}, t.rename f = .symbol c ↔ t = .symbol c
  | .var _ => by simp [Term.rename]
  | .symbol _ => by simp [Term.rename]
  | .pair _ _ => by simp [Term.rename]

theorem rename_eq_var {f : Nat → Nat} {v : Nat} :
    ∀ {t : Term Symbol}, t.rename f = .var v ↔ ∃ x, t = .var x ∧ v = f x
  | .var _ => by simp [Term.rename, eq_comm]
  | .symbol _ => by simp [Term.rename]
  | .pair _ _ => by simp [Term.rename]

theorem rename_eq_pair {f : Nat → Nat} {l r : Term Symbol} :
    ∀ {t : Term Symbol}, t.rename f = .pair l r ↔
      ∃ l₀ r₀, t = .pair l₀ r₀ ∧ l = l₀.rename f ∧ r = r₀.rename f
  | .var _ => by simp [Term.rename]
  | .symbol _ => by simp [Term.rename]
  | .pair l₀ r₀ => by
    simp only [Term.rename, Term.subst_pair, Term.pair.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨l₀, r₀, ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem child?_rename (f : Nat → Nat) (b : Bool) :
    ∀ s : Term Symbol, child? b (s.rename f) = (child? b s).map (Term.rename f)
  | .var _ => by simp [Term.rename, child?]
  | .symbol _ => by simp [Term.rename, child?]
  | .pair l r => by
    cases b <;> simp [Term.rename, child?]

/-- The subterms of a renamed term are the renamed subterms. -/
theorem subtermAt_rename (f : Nat → Nat) (t : Term Symbol) :
    ∀ α : Address, subtermAt (t.rename f) α = (subtermAt t α).map (Term.rename f)
  | [] => rfl
  | b :: α => by
    simp only [subtermAt, subtermAt_rename f t α]
    cases subtermAt t α with
    | none => rfl
    | some s => exact child?_rename f b s

section Nodes

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (Γ : TranscendentalSyntax.Interaction ι)

/-- The subterm at a place, before the variables are renamed by the instance. -/
def NodeAt (p : Place) (s : Term Symbol) : Prop :=
  ∃ a, Γ.literal P p.occ = some a ∧ R a.symbol ∧ subtermAt a.arg p.addr = some s

variable {P R Γ}

/-- The term at a place is the subterm there, renamed by the instance. -/
theorem termAt_iff {p : Place} {s : Term Symbol} :
    TermAt P R Γ p s ↔ ∃ s₀, NodeAt P R Γ p s₀ ∧ s = s₀.rename (slot p.occ.inst) := by
  constructor
  · rintro ⟨a, ha, hR, hs⟩
    rw [subtermAt_rename, Option.map_eq_some_iff] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    exact ⟨s₀, ⟨a, ha, hR, hs₀⟩, rfl⟩
  · rintro ⟨s₀, ⟨a, ha, hR, hs₀⟩, rfl⟩
    exact ⟨a, ha, hR, by rw [subtermAt_rename, hs₀]; rfl⟩

end Nodes

/-! ## Darts -/

section Darts

variable {Γ : TranscendentalSyntax.Interaction ι}

/-- **The darts** of an interaction (Paper IV, Appendix A.6): each link, read in both directions,
from the occurrence where it begins to the occurrence where it ends. -/
def darts (Γ : TranscendentalSyntax.Interaction ι) : List Link :=
  Γ.links.flatMap fun l => [l, l.swap]

theorem mem_darts {e : Link} : e ∈ darts Γ ↔ e ∈ Γ.links ∨ e.swap ∈ Γ.links := by
  simp only [darts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨l, hl, rfl | rfl⟩
    · exact Or.inl hl
    · exact Or.inr (by rwa [Prod.swap_swap])
  · rintro (h | h)
    · exact ⟨e, h, Or.inl rfl⟩
    · exact ⟨e.swap, h, Or.inr (Prod.swap_swap e).symm⟩

theorem swap_mem_darts {e : Link} (h : e ∈ darts Γ) : e.swap ∈ darts Γ := by
  rw [mem_darts] at h ⊢
  rw [Prod.swap_swap]
  exact h.symm

/-- **A dart is determined by the occurrence where it begins**, when links are disjoint. -/
theorem dart_eq_of_fst_eq (hnd : Γ.endpoints.Nodup) {e e' : Link} (he : e ∈ darts Γ)
    (he' : e' ∈ darts Γ) (h : e.1 = e'.1) : e = e' := by
  have hne := (Interaction.endpoints_nodup_iff.mp hnd).1
  rcases mem_darts.mp he with he | he <;> rcases mem_darts.mp he' with he' | he'
  · exact Interaction.link_eq_of_mem hnd he he' (Or.inl rfl) (Or.inl h)
  · have e₁ : e = e'.swap := Interaction.link_eq_of_mem hnd he he' (Or.inl rfl) (Or.inr h)
    have e₂ : e.1 = e'.2 := by rw [e₁]; rfl
    exact absurd (e₂.symm.trans h) (hne _ he')
  · have e₁ : e.swap = e' := Interaction.link_eq_of_mem hnd he he' (Or.inr rfl) (Or.inl h)
    have e₂ : e'.1 = e.2 := by rw [← e₁]; rfl
    exact absurd (e₂.symm.trans h.symm) (hne _ he)
  · have e₁ : e.swap = e'.swap := Interaction.link_eq_of_mem hnd he he' (Or.inr rfl) (Or.inr h)
    exact Prod.swap_inj.mp e₁

/-- The ends of a dart of a matching are occurrences of its instances. -/
theorem IsMatching.inst_lt_of_mem_darts {P : ι → Clause Symbol} {R : Symbol → Prop}
    (hΓ : IsMatching P R Γ) {e : Link} (he : e ∈ darts Γ) :
    e.1.inst < Γ.instances.length ∧ e.2.inst < Γ.instances.length := by
  rcases mem_darts.mp he with he | he
  · obtain ⟨a, b, ha, hb, -⟩ := hΓ.partners e he
    exact ⟨Interaction.inst_lt_of_literal_eq_some ha, Interaction.inst_lt_of_literal_eq_some hb⟩
  · obtain ⟨a, b, ha, hb, -⟩ := hΓ.partners _ he
    exact ⟨Interaction.inst_lt_of_literal_eq_some hb, Interaction.inst_lt_of_literal_eq_some ha⟩

/-- The two ends of a dart of a matching hold partners on `R`. -/
theorem IsMatching.partners_of_mem_darts {P : ι → Clause Symbol} {R : Symbol → Prop}
    (hΓ : IsMatching P R Γ) {e : Link} (he : e ∈ darts Γ) :
    ∃ a b, Γ.literal P e.1 = some a ∧ Γ.literal P e.2 = some b ∧ R a.symbol ∧
      a.Complementary b := by
  rcases mem_darts.mp he with he | he
  · exact hΓ.partners e he
  · obtain ⟨a, b, ha, hb, hR, hab⟩ := hΓ.partners _ he
    exact ⟨b, a, hb, ha, hab.2.1 ▸ hR, hab.symm⟩

end Darts

/-! ## Reduced walks -/

section Walks

variable (Γ : TranscendentalSyntax.Interaction ι) (γ₀ : Nat)

/-- The instance where a walk from `γ₀` ends; walks are listed with their last dart first. -/
def walkEnd : List Link → Nat
  | [] => γ₀
  | e :: _ => e.2.inst

/-- The dart `e` **follows** the walk `t` from `γ₀`: it begins where `t` ends, and it is not the
reverse of the last dart of `t`. -/
def Follows (t : List Link) (e : Link) : Prop :=
  e.1.inst = walkEnd γ₀ t ∧ t.head? ≠ some e.swap

instance (t : List Link) (e : Link) : Decidable (Follows γ₀ t e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Reduced walks** from `γ₀` (Paper IV, Appendix A.6), listed with their last dart first: each
dart begins where the walk before it ends, and no dart is followed by its reverse. -/
def IsReducedWalk : List Link → Prop
  | [] => True
  | e :: t => e ∈ darts Γ ∧ Follows γ₀ t e ∧ IsReducedWalk t

/-- The reduced walks from `γ₀` with at most `n` darts, perhaps some more than once. -/
def walksUpTo : Nat → List (List Link)
  | 0 => [[]]
  | n + 1 => [] :: (walksUpTo n).flatMap fun t =>
      ((darts Γ).filter fun e => decide (Follows γ₀ t e)).map (· :: t)

variable {Γ γ₀}

theorem mem_walksUpTo : ∀ {n : Nat} {w : List Link},
    w ∈ walksUpTo Γ γ₀ n ↔ IsReducedWalk Γ γ₀ w ∧ w.length ≤ n
  | 0, [] => by simp [walksUpTo, IsReducedWalk]
  | 0, _ :: _ => by simp [walksUpTo]
  | _ + 1, [] => by simp [walksUpTo, IsReducedWalk]
  | n + 1, e :: t => by
    simp only [walksUpTo, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_map,
      List.mem_filter, decide_eq_true_eq, IsReducedWalk, List.length_cons]
    constructor
    · rintro ⟨t', ht', e', ⟨he', hf⟩, he⟩
      injection he with h₁ h₂
      subst h₁ h₂
      obtain ⟨hr, hl⟩ := mem_walksUpTo.mp ht'
      exact ⟨⟨he', hf, hr⟩, by omega⟩
    · rintro ⟨⟨he, hf, hr⟩, hl⟩
      exact ⟨t, mem_walksUpTo.mpr ⟨hr, by omega⟩, e, ⟨he, hf⟩, rfl⟩

/-- The walks in a reduced walk end at instances of a matching. -/
theorem IsMatching.walkEnd_lt {P : ι → Clause Symbol} {R : Symbol → Prop}
    (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) :
    ∀ {w : List Link}, IsReducedWalk Γ γ₀ w → walkEnd γ₀ w < Γ.instances.length
  | [], _ => hγ₀
  | _ :: _, h => (hΓ.inst_lt_of_mem_darts h.1).2

end Walks

/-! ## The tree covering -/

section Covering

variable (Γ : TranscendentalSyntax.Interaction ι) (γ₀ : Nat) (i₀ : ι)

/-- **The tree covering** of `Γ` at `γ₀`, cut at `n` darts (Paper IV, Appendix A.6): the reduced
walks from `γ₀` with at most `n` darts, each a copy of the instance where it ends, linked to the
walk without its last dart along that dart. The index `i₀` is used only away from the instances of
`Γ`. -/
def treeCovering (n : Nat) : AddressTree ι Link where
  addresses := [] :: ((walksUpTo Γ γ₀ n).dedup.filter fun w => decide (w ≠ []))
  label w := Γ.instances.getD (walkEnd γ₀ w) i₀
  down w := match w with
    | e :: _ => e.1.pos
    | [] => 0
  up w := match w with
    | e :: _ => e.2.pos
    | [] => 0

variable {Γ γ₀ i₀}

theorem mem_treeCovering {n : Nat} {w : List Link} :
    w ∈ (treeCovering Γ γ₀ i₀ n).addresses ↔ IsReducedWalk Γ γ₀ w ∧ w.length ≤ n := by
  cases w with
  | nil => simp [treeCovering, IsReducedWalk]
  | cons e t =>
    simp only [treeCovering, List.mem_cons, reduceCtorEq, false_or, List.mem_filter, List.mem_dedup,
      ne_eq, not_false_eq_true, decide_true, and_true]
    exact mem_walksUpTo

/-- **The tree covering is a well-formed address tree**, when links are disjoint. -/
theorem treeCovering_wellFormed (hnd : Γ.endpoints.Nodup) (n : Nat) :
    (treeCovering Γ γ₀ i₀ n).WellFormed where
  nodup := List.nodup_cons.mpr ⟨by simp, (List.nodup_dedup _).filter _⟩
  head := rfl
  tail h := by
    rw [mem_treeCovering] at h ⊢
    exact ⟨h.1.2.2, by have := h.2; simp only [List.length_cons] at this; omega⟩
  siblings {x x' t} h h' e := by
    rw [mem_treeCovering] at h h'
    have hi : x.1.inst = x'.1.inst := h.1.2.1.1.trans h'.1.2.1.1.symm
    exact dart_eq_of_fst_eq hnd h.1.1 h'.1.1 (Occurrence.eq_mk hi e)
  apart {x y t} h e := by
    rw [mem_treeCovering] at h
    obtain ⟨⟨hx, ⟨hxi, hxh⟩, hy, -⟩, -⟩ := h
    have hxy : x.1 = y.swap.1 := Occurrence.eq_mk hxi e
    have := dart_eq_of_fst_eq hnd hx (swap_mem_darts hy) hxy
    apply hxh
    rw [this, Prod.swap_swap]
    rfl

/-- The index of a copy is the index of the instance that it copies. -/
theorem getElem?_label {P : ι → Clause Symbol} {R : Symbol → Prop} (hΓ : IsMatching P R Γ)
    (hγ₀ : γ₀ < Γ.instances.length) {n : Nat} {w : List Link} (hw : IsReducedWalk Γ γ₀ w) :
    Γ.instances[walkEnd γ₀ w]? = some ((treeCovering Γ γ₀ i₀ n).label w) := by
  have hlt := hΓ.walkEnd_lt hγ₀ hw
  simp only [treeCovering, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some]

/-- The literal at a position of a copy is the literal at that position of the instance that it
copies. -/
theorem literalAt_label {P : ι → Clause Symbol} {R : Symbol → Prop} (hΓ : IsMatching P R Γ)
    (hγ₀ : γ₀ < Γ.instances.length) {n : Nat} {w : List Link} (hw : IsReducedWalk Γ γ₀ w)
    (p : Nat) :
    literalAt P ((treeCovering Γ γ₀ i₀ n).label w) p = Γ.literal P ⟨walkEnd γ₀ w, p⟩ :=
  (literal_eq_literalAt (o := ⟨walkEnd γ₀ w, p⟩) (getElem?_label hΓ hγ₀ hw)).symm

/-- **The links of the tree covering of a matching join partners.** -/
theorem treeCovering_partners {P : ι → Clause Symbol} {R : Symbol → Prop}
    (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) (n : Nat) :
    (treeCovering Γ γ₀ i₀ n).Partners P R := by
  intro x t h
  obtain ⟨hr, -⟩ := mem_treeCovering.mp h
  have hx : x ∈ darts Γ := hr.1
  have hxi : x.1.inst = walkEnd γ₀ t := hr.2.1.1
  have ht : IsReducedWalk Γ γ₀ t := hr.2.2
  obtain ⟨a, b, ha, hb, hR, hab⟩ := hΓ.partners_of_mem_darts hx
  refine ⟨a, b, ?_, ?_, hR, hab⟩
  · rw [literalAt_label hΓ hγ₀ ht]
    change Γ.literal P ⟨walkEnd γ₀ t, x.1.pos⟩ = some a
    rw [← hxi]
    exact ha
  · rw [literalAt_label hΓ hγ₀ hr]
    exact hb

end Covering

/-! ## Copies of places -/

section Copies

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}
  {γ₀ : Nat} {i₀ : ι}

/-- The copy of the place `p` in the copy of its instance at the address `w` of an address tree. -/
def copyPlace {α : Type*} [DecidableEq α] (T : AddressTree ι α) (w : List α) (p : Place) : Place :=
  ⟨⟨T.index w, p.occ.pos⟩, p.addr⟩

/-- The literal at a copy of an occurrence is the literal at the occurrence. -/
theorem literal_copy (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) {n : Nat}
    {w : List Link} (hw : w ∈ (treeCovering Γ γ₀ i₀ n).addresses) {o : Occurrence}
    (he : walkEnd γ₀ w = o.inst) :
    (treeCovering Γ γ₀ i₀ n).toInteraction.literal P ⟨(treeCovering Γ γ₀ i₀ n).index w, o.pos⟩ =
      Γ.literal P o := by
  rw [AddressTree.literal_index hw, literalAt_label hΓ hγ₀ (mem_treeCovering.mp hw).1, he]

theorem onR_copy (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) {n : Nat}
    {w : List Link} (hw : w ∈ (treeCovering Γ γ₀ i₀ n).addresses) {o : Occurrence}
    (he : walkEnd γ₀ w = o.inst) :
    OnR P R (treeCovering Γ γ₀ i₀ n).toInteraction ⟨(treeCovering Γ γ₀ i₀ n).index w, o.pos⟩ ↔
      OnR P R Γ o := by
  simp only [OnR, literal_copy hΓ hγ₀ hw he]

theorem nodeAt_copy (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) {n : Nat}
    {w : List Link} (hw : w ∈ (treeCovering Γ γ₀ i₀ n).addresses) {p : Place}
    (he : walkEnd γ₀ w = p.occ.inst) {s : Term Symbol} :
    NodeAt P R (treeCovering Γ γ₀ i₀ n).toInteraction (copyPlace (treeCovering Γ γ₀ i₀ n) w p) s ↔
      NodeAt P R Γ p s := by
  simp only [NodeAt, copyPlace, literal_copy hΓ hγ₀ hw he]

/-- A term at a place has a copy at each copy of the place. -/
theorem termAt_copy (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) {n : Nat}
    {w : List Link} (hw : w ∈ (treeCovering Γ γ₀ i₀ n).addresses) {p : Place}
    (he : walkEnd γ₀ w = p.occ.inst) {s₀ : Term Symbol} (h : NodeAt P R Γ p s₀) :
    TermAt P R (treeCovering Γ γ₀ i₀ n).toInteraction (copyPlace (treeCovering Γ γ₀ i₀ n) w p)
      (s₀.rename (slot ((treeCovering Γ γ₀ i₀ n).index w))) :=
  termAt_iff.mpr ⟨s₀, (nodeAt_copy hΓ hγ₀ hw he).mpr h, rfl⟩

/-- A symbol at a place is at each copy of the place. -/
theorem termAt_copy_symbol (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) {n : Nat}
    {w : List Link} (hw : w ∈ (treeCovering Γ γ₀ i₀ n).addresses) {p : Place}
    (he : walkEnd γ₀ w = p.occ.inst) {c : Symbol} (h : TermAt P R Γ p (.symbol c)) :
    TermAt P R (treeCovering Γ γ₀ i₀ n).toInteraction (copyPlace (treeCovering Γ γ₀ i₀ n) w p)
      (.symbol c) := by
  obtain ⟨s₀, hs₀, e⟩ := termAt_iff.mp h
  have := termAt_copy hΓ hγ₀ hw he hs₀
  obtain rfl := rename_eq_symbol.mp e.symm
  exact this

/-- A pair at a place has a copy, a pair, at each copy of the place. -/
theorem termAt_copy_pair (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) {n : Nat}
    {w : List Link} (hw : w ∈ (treeCovering Γ γ₀ i₀ n).addresses) {p : Place}
    (he : walkEnd γ₀ w = p.occ.inst) {l r : Term Symbol} (h : TermAt P R Γ p (.pair l r)) :
    ∃ l' r', TermAt P R (treeCovering Γ γ₀ i₀ n).toInteraction
      (copyPlace (treeCovering Γ γ₀ i₀ n) w p) (.pair l' r') := by
  obtain ⟨s₀, hs₀, e⟩ := termAt_iff.mp h
  obtain ⟨l₀, r₀, rfl, -, -⟩ := rename_eq_pair.mp e.symm
  exact ⟨_, _, termAt_copy hΓ hγ₀ hw he hs₀⟩

/-- Two places of one variable of an instance have copies of one variable at each copy of the
instance. -/
theorem sameNode_copy (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) {n : Nat}
    {w : List Link} (hw : w ∈ (treeCovering Γ γ₀ i₀ n).addresses) {p q : Place}
    (he : walkEnd γ₀ w = p.occ.inst) {v : Nat} (hp : TermAt P R Γ p (.var v))
    (hq : TermAt P R Γ q (.var v)) :
    p.occ.inst = q.occ.inst ∧ SameNode P R (treeCovering Γ γ₀ i₀ n).toInteraction
      (copyPlace (treeCovering Γ γ₀ i₀ n) w p) (copyPlace (treeCovering Γ γ₀ i₀ n) w q) := by
  obtain ⟨s₀, hs₀, e⟩ := termAt_iff.mp hp
  obtain ⟨t₀, ht₀, e'⟩ := termAt_iff.mp hq
  obtain ⟨x, rfl, hx⟩ := rename_eq_var.mp e.symm
  obtain ⟨y, rfl, hy⟩ := rename_eq_var.mp e'.symm
  obtain ⟨hpq, rfl⟩ := slot_inj.mp (hx.symm.trans hy)
  refine ⟨hpq, Or.inr ⟨_, termAt_copy hΓ hγ₀ hw he hs₀, termAt_copy hΓ hγ₀ hw (he.trans hpq) ht₀⟩⟩

end Copies

/-! ## Copies along walks -/

section Lifts

variable (P : ι → Clause Symbol) (R : Symbol → Prop) (Γ : TranscendentalSyntax.Interaction ι)
  (γ₀ : Nat) (i₀ : ι)

/-- From every copy of the instance of `p` at most `N - W` darts from the root, some copy of the
instance of `q`, at most `W` darts deeper in the covering, holds a copy of `q` related to the copy
of `p`, in the tree covering cut at `N` darts. The bound is on the depth of that copy; no path
from the first copy to it is given. -/
def Lifts (W : Nat) (p q : Place) : Prop :=
  ∀ N w, w ∈ (treeCovering Γ γ₀ i₀ N).addresses → walkEnd γ₀ w = p.occ.inst →
    w.length + W ≤ N → ∃ w', w' ∈ (treeCovering Γ γ₀ i₀ N).addresses ∧
      walkEnd γ₀ w' = q.occ.inst ∧ w'.length ≤ w.length + W ∧
      Related P R (treeCovering Γ γ₀ i₀ N).toInteraction
        (copyPlace (treeCovering Γ γ₀ i₀ N) w p) (copyPlace (treeCovering Γ γ₀ i₀ N) w' q)

variable {P R Γ γ₀ i₀}

theorem Lifts.refl (p : Place) : Lifts P R Γ γ₀ i₀ 0 p p :=
  fun _ w hw he _ => ⟨w, hw, he, Nat.le_add_right _ _, .refl _⟩

theorem Lifts.trans {W₁ W₂ : Nat} {p q r : Place} (h₁ : Lifts P R Γ γ₀ i₀ W₁ p q)
    (h₂ : Lifts P R Γ γ₀ i₀ W₂ q r) : Lifts P R Γ γ₀ i₀ (W₁ + W₂) p r := by
  intro N w hw he hl
  obtain ⟨w₁, hw₁, he₁, hl₁, hr₁⟩ := h₁ N w hw he (by omega)
  obtain ⟨w₂, hw₂, he₂, hl₂, hr₂⟩ := h₂ N w₁ hw₁ he₁ (by omega)
  exact ⟨w₂, hw₂, he₂, by omega, hr₁.trans hr₂⟩

/-- **One dart is copied**: a dart whose two ends are on `R` relates the arguments at its two ends,
in a copy of the instance where it begins and a copy, one dart away, of the instance where it
ends. -/
theorem lifts_dart (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) {e : Link}
    (hd : e ∈ darts Γ) (h₁ : OnR P R Γ e.1) (h₂ : OnR P R Γ e.2) :
    Lifts P R Γ γ₀ i₀ 1 ⟨e.1, []⟩ ⟨e.2, []⟩ := by
  intro N w hw he hl
  by_cases hh : w.head? = some e.swap
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
    have ht := (treeCovering_wellFormed hΓ.disjoint N).tail hw
    obtain ⟨⟨-, ⟨hti, -⟩, -⟩, -⟩ := mem_treeCovering.mp hw
    have hte : walkEnd γ₀ t = e.2.inst := hti.symm
    refine ⟨t, ht, hte, by simp only [List.length_cons]; omega,
      .symm (.base (.link (AddressTree.linkOf_mem hw) ?_ ?_))⟩
    · exact (onR_copy hΓ hγ₀ ht hte).mpr h₂
    · exact (onR_copy hΓ hγ₀ hw he).mpr h₁
  · have hw' : e :: w ∈ (treeCovering Γ γ₀ i₀ N).addresses := by
      obtain ⟨hr, -⟩ := mem_treeCovering.mp hw
      exact mem_treeCovering.mpr ⟨⟨hd, ⟨he.symm, hh⟩, hr⟩, by simp only [List.length_cons]; omega⟩
    refine ⟨e :: w, hw', rfl, by simp only [List.length_cons]; omega,
      .base (.link (AddressTree.linkOf_mem hw') ?_ ?_)⟩
    · exact (onR_copy hΓ hγ₀ hw he).mpr h₁
    · exact (onR_copy hΓ hγ₀ hw' rfl).mpr h₂

/-- **Copies along walks** (Lemma A.28, RES-113, of Paper IV): two related places have related
copies in the tree coverings, from every copy of the instance of either, at a bounded number of
darts deeper. The proof is the printed one, by induction on the derivation of `∼`, with the end of
the lift of the walk replaced by a copy at most `W` darts deeper, and the statement made
symmetric. -/
theorem Related.lifts (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) {p q : Place}
    (h : Related P R Γ p q) : ∃ W, Lifts P R Γ γ₀ i₀ W p q ∧ Lifts P R Γ γ₀ i₀ W q p := by
  induction h with
  | base hb =>
    rcases hb with ⟨hl, h₁, h₂⟩ | (rfl | ⟨v, hp, hq⟩)
    · have hd : _ ∈ darts Γ := mem_darts.mpr (Or.inl hl)
      exact ⟨1, lifts_dart hΓ hγ₀ hd h₁ h₂, lifts_dart hΓ hγ₀ (swap_mem_darts hd) h₂ h₁⟩
    · exact ⟨0, Lifts.refl _, Lifts.refl _⟩
    · refine ⟨0, fun N w hw he _ => ?_, fun N w hw he _ => ?_⟩
      · obtain ⟨hpq, hs⟩ := sameNode_copy hΓ hγ₀ hw he hp hq
        exact ⟨w, hw, he.trans hpq, Nat.le_add_right _ _, .base (.node hs)⟩
      · obtain ⟨hqp, hs⟩ := sameNode_copy hΓ hγ₀ hw he hq hp
        exact ⟨w, hw, he.trans hqp, Nat.le_add_right _ _, .base (.node hs)⟩
  | @child p q l r l' r' b _ hp hq ih =>
    obtain ⟨W, h₁, h₂⟩ := ih
    refine ⟨W, fun N w hw he hl => ?_, fun N w hw he hl => ?_⟩
    · obtain ⟨w', hw', he', hl', hr⟩ := h₁ N w hw he hl
      obtain ⟨l₁, r₁, hp'⟩ := termAt_copy_pair hΓ hγ₀ hw (p := p) he hp
      obtain ⟨l₂, r₂, hq'⟩ := termAt_copy_pair hΓ hγ₀ hw' (p := q) he' hq
      exact ⟨w', hw', he', hl', .child b hr hp' hq'⟩
    · obtain ⟨w', hw', he', hl', hr⟩ := h₂ N w hw he hl
      obtain ⟨l₁, r₁, hq'⟩ := termAt_copy_pair hΓ hγ₀ hw (p := q) he hq
      obtain ⟨l₂, r₂, hp'⟩ := termAt_copy_pair hΓ hγ₀ hw' (p := p) he' hp
      exact ⟨w', hw', he', hl', .child b hr hq' hp'⟩
  | refl p => exact ⟨0, Lifts.refl p, Lifts.refl p⟩
  | symm _ ih =>
    obtain ⟨W, h₁, h₂⟩ := ih
    exact ⟨W, h₂, h₁⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨W₁, h₁, h₁'⟩ := ih₁
    obtain ⟨W₂, h₂, h₂'⟩ := ih₂
    exact ⟨W₁ + W₂, h₁.trans h₂, by rw [Nat.add_comm]; exact h₂'.trans h₁'⟩

/-- **Walks of cells are copied**: a walk of `n` edges from the cell of a place gives one from the
cell of each of its copies far enough from the cut. -/
theorem WalkFrom.lifts (hΓ : IsMatching P R Γ) (hγ₀ : γ₀ < Γ.instances.length) :
    ∀ {n : Nat} {p : Place}, WalkFrom P R Γ p n → ∃ W, ∀ N w,
      w ∈ (treeCovering Γ γ₀ i₀ N).addresses → walkEnd γ₀ w = p.occ.inst → w.length + W ≤ N →
        WalkFrom P R (treeCovering Γ γ₀ i₀ N).toInteraction
          (copyPlace (treeCovering Γ γ₀ i₀ N) w p) n
  | 0, _, _ => ⟨0, fun _ _ _ _ _ => trivial⟩
  | n + 1, p, ⟨q, l, r, b, hpq, hq, hw⟩ => by
    obtain ⟨W₁, h₁, -⟩ := hpq.lifts (i₀ := i₀) hΓ hγ₀
    obtain ⟨W₂, h₂⟩ := WalkFrom.lifts hΓ hγ₀ hw
    refine ⟨W₁ + W₂, fun N w hw he hl => ?_⟩
    obtain ⟨w', hw', he', hl', hr⟩ := h₁ N w hw he (by omega)
    obtain ⟨l', r', hq'⟩ := termAt_copy_pair hΓ hγ₀ hw' (p := q) he' hq
    exact ⟨_, l', r', b, hr, hq', h₂ N w' hw' he' (by omega)⟩

end Lifts

/-! ## Clashes and walks in tree coverings -/

section Witnesses

variable {P : ι → Clause Symbol} {R : Symbol → Prop} {Γ : TranscendentalSyntax.Interaction ι}

/-- **A clash is copied into a tree covering** (the proof of Proposition 7.4, RES-074, used for
Proposition 7.5(1)): a matching with a clash has a tree covering with a clash. -/
theorem Clash.exists_treeCovering (hΓ : IsMatching P R Γ) (h : Clash P R Γ) :
    ∃ γ₀ i₀ N, γ₀ < Γ.instances.length ∧ Clash P R (treeCovering Γ γ₀ i₀ N).toInteraction := by
  obtain ⟨p, q, a, hpq, hp, hq⟩ := h
  have hγ₀ : p.occ.inst < Γ.instances.length := by
    obtain ⟨a', ha', -⟩ := hp
    exact Interaction.inst_lt_of_literal_eq_some ha'
  let i₀ := Γ.instances[p.occ.inst]
  obtain ⟨W, h₁, -⟩ := hpq.lifts (i₀ := i₀) hΓ hγ₀
  have h0 : ([] : List Link) ∈ (treeCovering Γ p.occ.inst i₀ W).addresses :=
    mem_treeCovering.mpr ⟨trivial, Nat.zero_le _⟩
  obtain ⟨w', hw', he', -, hr⟩ := h₁ W [] h0 rfl (by simp)
  refine ⟨p.occ.inst, i₀, W, hγ₀, _, _, a, hr, termAt_copy_symbol hΓ hγ₀ h0 rfl hp, ?_⟩
  rcases hq with ⟨b, hb, hq⟩ | ⟨l, r, hq⟩
  · exact Or.inl ⟨b, hb, termAt_copy_symbol hΓ hγ₀ hw' he' hq⟩
  · exact Or.inr (termAt_copy_pair hΓ hγ₀ hw' he' hq)

/-- **A clash lifts to a tree matching** (Proposition 7.4, RES-074, of Paper IV, its sentence on
clashes): if a matching has a clash, some tree matching has a clash, a tree covering of it. -/
theorem Clash.exists_treeMatching (hΓ : IsMatching P R Γ) (h : Clash P R Γ) :
    ∃ Γ' : TranscendentalSyntax.Interaction ι, IsTreeMatching P R Γ' ∧ Clash P R Γ' := by
  obtain ⟨γ₀, i₀, N, hγ₀, hc⟩ := h.exists_treeCovering hΓ
  exact ⟨_, (treeCovering_wellFormed hΓ.disjoint N).isTreeMatching
    (treeCovering_partners (i₀ := i₀) hΓ hγ₀ N), hc⟩

/-- **A walk from the cell of an argument is copied into a tree covering** (the proof of
Proposition 7.5(1), RES-075): a walk of `n` edges from the cell of an argument on `R` gives one, in
a tree covering, from the cell of a copy of that argument. -/
theorem WalkFrom.exists_treeCovering (hΓ : IsMatching P R Γ) {o : Occurrence} (ho : OnR P R Γ o)
    {n : Nat} (h : WalkFrom P R Γ ⟨o, []⟩ n) :
    ∃ i₀ N o', o.inst < Γ.instances.length ∧
      OnR P R (treeCovering Γ o.inst i₀ N).toInteraction o' ∧
      WalkFrom P R (treeCovering Γ o.inst i₀ N).toInteraction ⟨o', []⟩ n := by
  have hγ₀ : o.inst < Γ.instances.length := by
    obtain ⟨a, ha, -⟩ := ho
    exact Interaction.inst_lt_of_literal_eq_some ha
  let i₀ := Γ.instances[o.inst]
  obtain ⟨W, hW⟩ := h.lifts (i₀ := i₀) hΓ hγ₀
  have h0 : ([] : List Link) ∈ (treeCovering Γ o.inst i₀ W).addresses :=
    mem_treeCovering.mpr ⟨trivial, Nat.zero_le _⟩
  exact ⟨i₀, W, _, hγ₀, (onR_copy hΓ hγ₀ h0 rfl).mpr ho, hW W [] h0 rfl (by simp)⟩

/-- **A matching with no ground unifier within height `d` has a tree covering with none**: its
clash, or its walk of `d + 1` edges from the cell of an argument (Lemma 7.1(2)), is copied into a
tree covering. The symbol `z` plays the paper's `nil`. -/
theorem exists_treeCovering_of_not_hasGroundUnifier (z : Symbol) (hΓ : IsMatching P R Γ)
    {d : Nat} (h : ¬ HasGroundUnifier P R Γ d) :
    ∃ γ₀ i₀ N, γ₀ < Γ.instances.length ∧
      ¬ HasGroundUnifier P R (treeCovering Γ γ₀ i₀ N).toInteraction d := by
  rw [hasGroundUnifier_iff z hΓ] at h
  by_cases hc : Clash P R Γ
  · obtain ⟨γ₀, i₀, N, hγ₀, hc'⟩ := hc.exists_treeCovering hΓ
    have hm := ((treeCovering_wellFormed hΓ.disjoint N).isMatching
      (treeCovering_partners (i₀ := i₀) hΓ hγ₀ N))
    exact ⟨γ₀, i₀, N, hγ₀, fun hu => ((hasGroundUnifier_iff z hm).mp hu).1 hc'⟩
  · have hw : ∃ o, OnR P R Γ o ∧ WalkFrom P R Γ ⟨o, []⟩ (d + 1) := by
      by_contra hn
      exact h ⟨hc, fun o ho hw => hn ⟨o, ho, hw⟩⟩
    obtain ⟨o, ho, hwo⟩ := hw
    obtain ⟨i₀, N, o', hγ₀, ho', hw'⟩ := hwo.exists_treeCovering hΓ ho
    have hm := ((treeCovering_wellFormed hΓ.disjoint N).isMatching
      (treeCovering_partners (i₀ := i₀) hΓ hγ₀ N))
    exact ⟨o.inst, i₀, N, hγ₀, fun hu => ((hasGroundUnifier_iff z hm).mp hu).2 o' ho' hw'⟩

end Witnesses

/-! ## Proposition 7.5(1) -/

section FixedHeight

variable {P : ι → Clause Symbol} {R : Symbol → Prop}

/-- **Proposition 7.5(1)** (RES-075) of Paper IV, for all programmes: `P` satisfies `H_d` on `R`
exactly when every tree matching has a ground unifier under which every argument on `R` has height
at most `d`. A symbol is needed, as it is in the paper, whose set of symbols is infinite: with no
symbol, no substitution is ground, and with no index there is no tree matching. -/
theorem satisfiesHeight_iff_treeMatchings [Nonempty Symbol] {d : Nat} :
    SatisfiesHeight P R d ↔
      ∀ Γ : TranscendentalSyntax.Interaction ι, IsTreeMatching P R Γ →
        HasGroundUnifier P R Γ d := by
  constructor
  · exact fun h Γ hΓ => h Γ hΓ.1
  · intro h Γ hΓ
    by_contra hn
    obtain ⟨γ₀, i₀, N, hγ₀, hN⟩ :=
      exists_treeCovering_of_not_hasGroundUnifier (Classical.arbitrary Symbol) hΓ hn
    exact hN (h _ ((treeCovering_wellFormed hΓ.disjoint N).isTreeMatching
      (treeCovering_partners (i₀ := i₀) hΓ hγ₀ N)))

/-- **When `H_d` fails, some tree covering has no family within height `d`**: the form of
Proposition 7.5(1) that the decision of `H_d` uses. The symbol `z` plays the paper's `nil`. -/
theorem exists_treeCovering_of_not_satisfiesHeight (z : Symbol) {d : Nat}
    (h : ¬ SatisfiesHeight P R d) :
    ∃ T : AddressTree ι Link, T.WellFormed ∧ T.Partners P R ∧
      ¬ ∃ F, AddressTree.FamilyWithin P R T d F := by
  have hn : ∃ Γ : TranscendentalSyntax.Interaction ι, IsMatching P R Γ ∧
      ¬ HasGroundUnifier P R Γ d := by
    by_contra hc
    exact h fun Γ hΓ => Classical.byContradiction fun hu => hc ⟨Γ, hΓ, hu⟩
  obtain ⟨Γ, hΓ, hu⟩ := hn
  obtain ⟨γ₀, i₀, N, hγ₀, hN⟩ := exists_treeCovering_of_not_hasGroundUnifier z hΓ hu
  have hT := treeCovering_wellFormed (γ₀ := γ₀) (i₀ := i₀) hΓ.disjoint N
  exact ⟨_, hT, treeCovering_partners hΓ hγ₀ N, fun hF => hN (hT.hasGroundUnifier_iff.mpr hF)⟩

end FixedHeight

end Matchings
end Contraction
