import TranscendentalSyntax.Audit.PrintedRoots
import TranscendentalSyntax.Sources.Tests.Roots
import TranscendentalSyntax.Examples.Tools.Listing
import TranscendentalSyntax.Execution.Agreement

/-!
# ⊥R is not invariant under staging

ES2022's ⊥R asks that the union of a programme and a test execute to one class whose resolvent is
the clause of all the terms of the union (`Sources/Tests/Roots.lean`). Staging replaces the clauses of the
first stage by the resolvents of its classes, and so changes the terms that ⊥R expects. In the
example below, under closure (`Completion.closed`), staging keeps the one class and its resolvent,
but not the terms, and ⊥R fails. Under structural maximality (`Completion.maximal`) ⊥R fails on
both sides, so the change is closure's. Take

  `Φ = [p, +a, +b] + [−a] + [−a, +d]` against the test `T = [−b]`,

where `p` is a constant and `a` is private to `Φ`.

* **Executed at once**, on all symbols, there is one class (`RootsStaging.Direct.isomorphic_fork`):
  `[p, +a, +b]` linked to `[−a]` and to `[−b]` (`RootsStaging.Direct.F`,
  `RootsStaging.Direct.fork_accepted`), with resolvent `[p]` (`RootsStaging.Direct.fork_resolvent`),
  which is all the terms of the union (`RootsStaging.Direct.roots_eq`). So `T ⊥R Φ`
  (`RootsStaging.direct_roots`). No accepted interaction has an instance of `[−a, +d]`
  (`RootsStaging.Direct.not_z`).
* **Staged**, `Φ` executes first on `a` alone, to two classes, `[p, +a, +b]` linked to `[−a]` or to
  `[−a, +d]`, with resolvents `[p, +b]` and `[p, +b, +d]` (`RootsStaging.First.listing`,
  `RootsStaging.First.resolvent`). The staged programme `T + Ex_a(Φ)` (`Staging.staged`; it is
  `T` next to `Execution.resolvent Φ first .closed`, `RootsStaging.staged_eq`) corresponds to
  `[−b] + [p, +b] + [p, +b, +d]` (`RootsStaging.Staged.staged`). On all symbols this has one class,
  `[−b]` linked to `[p, +b]`, with resolvent `[p]` (`RootsStaging.Staged.listing`,
  `RootsStaging.Staged.resolvent`, `RootsStaging.staged_oneClass`): the clause with `+d` lies in no
  accepted interaction (`RootsStaging.Staged.not_xz`). But both clauses of the first stage carry the
  term `p`, so the roots of the staged programme have at least two items, and ⊥R fails, on sets and
  on counts (`RootsStaging.staged_not_rootsSets`, `RootsStaging.staged_not_roots`).
* **Under structural maximality**, the `+d` of `[−a, +d]` has no partner
  (`RootsStaging.Direct.noPartner_d`), so it is not required, and the class with `+d` is kept on
  both sides.
  * Executed at once, there are two classes, `[p, +a, +b]` linked to `[−b]` and to `[−a]` or to
    `[−a, +d]` (`RootsStaging.Direct.isomorphic_fork_maximal`,
    `RootsStaging.Maximal.directListing`), with resolvents `[p]` and `[p, +d]`
    (`RootsStaging.Maximal.direct_resolvent`).
  * Staged, the first stage has the same two classes as under closure, its literals on `a` having
    partners (`RootsStaging.Maximal.firstListing`), and the staged programme again corresponds to
    `[−b] + [p, +b] + [p, +b, +d]` (`RootsStaging.Maximal.staged`). This has two classes, `[−b]`
    linked to `[p, +b]` or to `[p, +b, +d]` (`RootsStaging.Maximal.stagedListing`), with resolvents
    `[p]` and `[p, +d]` (`RootsStaging.Staged.resolvent`, `RootsStaging.Maximal.Cz_resolvent`).
  * Both sides fail ⊥R, on sets and on counts, since two resolvents of different lengths are not
    variants of one clause (`RootsStaging.Maximal.direct_not_rootsSets`,
    `RootsStaging.Maximal.direct_not_roots`, `RootsStaging.Maximal.staged_not_rootsSets`,
    `RootsStaging.Maximal.staged_not_roots`).
* **With the roots as printed** (`Audit/PrintedRoots.lean`), the same. The test, `Φ` and the
  resolvents of the first stage have ground terms (`RootsStaging.groundTerms_T`,
  `RootsStaging.groundTerms_Φ`, `RootsStaging.groundTerms_first`), so the two readings of the roots
  agree here: ⊥R as printed holds at once under closure (`RootsStaging.direct_printedRoots`) and
  fails in the three other cases, on sets and on counts (`RootsStaging.staged_not_printedRootsSets`,
  `RootsStaging.staged_not_printedRoots`, `RootsStaging.Maximal.direct_not_printedRootsSets`,
  `RootsStaging.Maximal.direct_not_printedRoots`,
  `RootsStaging.Maximal.staged_not_printedRootsSets`,
  `RootsStaging.Maximal.staged_not_printedRoots`).

Tools: `Interaction.fork`, an instance linked to two others, and `Interaction.fork_isomorphic`,
which recognises it (in the union, `RootsStaging.Direct.isomorphic_fork_of`);
`Clause.InstanceOf.length_terms` and `Clause.Variant.length_terms`: a clause and its instances and
variants have as many terms.

Sources. ES2022, Definition 5.1 (⊥R), with the selected symbols, the completion and the two readings
of `Sources/Tests/Roots.lean`; ES2022's own completion is structural maximality (its saturation,
Definition 2.19). The example is `docs/reconstruction.md`, §4.2, item 4, where it is computed by
hand; the design note gives it as the reason why ⊥R stays in `Sources/` and the library's tests are
⊥fin and ⊥1 (§2.8). Its last remark, "Under structural maximality the class with +d is kept, and
both sides fail ⊥R. The failure is closure's", is the `RootsStaging.Maximal` part.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u}

/-! ## Forks -/

/-- An instance of `i`, linked from its position `k₁` to position `k₁'` of an instance of `j₁`,
and from its position `k₂` to position `k₂'` of an instance of `j₂`. -/
def fork (i j₁ j₂ : ι) (k₁ k₁' k₂ k₂' : Nat) : Interaction ι where
  instances := [i, j₁, j₂]
  links := [(⟨0, k₁⟩, ⟨1, k₁'⟩), (⟨0, k₂⟩, ⟨2, k₂'⟩)]

@[simp] theorem fork_instances (i j₁ j₂ : ι) (k₁ k₁' k₂ k₂' : Nat) :
    (fork i j₁ j₂ k₁ k₁' k₂ k₂').instances = [i, j₁, j₂] := rfl

@[simp] theorem fork_links (i j₁ j₂ : ι) (k₁ k₁' k₂ k₂' : Nat) :
    (fork i j₁ j₂ k₁ k₁' k₂ k₂').links = [(⟨0, k₁⟩, ⟨1, k₁'⟩), (⟨0, k₂⟩, ⟨2, k₂'⟩)] := rfl

private theorem lt_of_getElem?_eq_some {α : Type _} {l : List α} {n : Nat} {a : α}
    (h : l[n]? = some a) : n < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-- **Recognising a fork.** An interaction with three instances, of `i`, `j₁` and `j₂`, linked as
in `fork` and by no other link, is isomorphic to `fork`. -/
theorem fork_isomorphic {δ : Interaction ι} {i j₁ j₂ : ι} {k₁ k₁' k₂ k₂' n₀ n₁ n₂ : Nat}
    (hlen : δ.instances.length = 3) (h₀ : δ.instances[n₀]? = some i)
    (h₁ : δ.instances[n₁]? = some j₁) (h₂ : δ.instances[n₂]? = some j₂) (h01 : n₀ ≠ n₁)
    (h02 : n₀ ≠ n₂) (h12 : n₁ ≠ n₂) (hl₁ : δ.Linked ⟨n₀, k₁⟩ ⟨n₁, k₁'⟩)
    (hl₂ : δ.Linked ⟨n₀, k₂⟩ ⟨n₂, k₂'⟩)
    (hlinks : ∀ l ∈ δ.links, (l.1 = ⟨n₀, k₁⟩ ∧ l.2 = ⟨n₁, k₁'⟩) ∨
      (l.1 = ⟨n₁, k₁'⟩ ∧ l.2 = ⟨n₀, k₁⟩) ∨ (l.1 = ⟨n₀, k₂⟩ ∧ l.2 = ⟨n₂, k₂'⟩) ∨
      (l.1 = ⟨n₂, k₂'⟩ ∧ l.2 = ⟨n₀, k₂⟩)) :
    (fork i j₁ j₂ k₁ k₁' k₂ k₂').Isomorphic δ := by
  have b₀ := lt_of_getElem?_eq_some h₀
  have b₁ := lt_of_getElem?_eq_some h₁
  have b₂ := lt_of_getElem?_eq_some h₂
  rw [hlen] at b₀ b₁ b₂
  have h10 : n₁ ≠ n₀ := fun h => h01 h.symm
  have h20 : n₂ ≠ n₀ := fun h => h02 h.symm
  have h21 : n₂ ≠ n₁ := fun h => h12 h.symm
  refine ⟨{
    toFun := fun m => if m = 0 then n₀ else if m = 1 then n₁ else n₂
    invFun := fun n => if n = n₀ then 0 else if n = n₁ then 1 else 2
    toFun_lt := ?_
    invFun_lt := ?_
    left_inv := ?_
    right_inv := ?_
    label := ?_
    links_fwd := ?_
    links_bwd := ?_ }⟩
  · intro m _
    rw [hlen]
    by_cases e₀ : m = 0
    · simp [e₀, b₀]
    · by_cases e₁ : m = 1
      · simp [e₁, b₁]
      · simp [e₀, e₁, b₂]
  · intro n _
    simp only [fork_instances, List.length_cons, List.length_nil]
    by_cases e₀ : n = n₀
    · simp [e₀]
    · by_cases e₁ : n = n₁
      · simp [e₁, h10]
      · simp [e₀, e₁]
  · intro m hm
    simp only [fork_instances, List.length_cons, List.length_nil] at hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp [h10, h20, h21]
  · intro n hn
    rw [hlen] at hn
    by_cases e₀ : n = n₀
    · simp [e₀]
    · by_cases e₁ : n = n₁
      · simp [e₁, h10]
      · simp only [e₀, e₁, ite_false]
        simp only [(by decide : (2 : Nat) ≠ 0), (by decide : (2 : Nat) ≠ 1), ite_false]
        omega
  · intro m hm
    simp only [fork_instances, List.length_cons, List.length_nil] at hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp [h₀, h₁, h₂]
  · intro l hl
    simp only [fork_links, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simpa [Occurrence.relabel] using hl₁
    · simpa [Occurrence.relabel] using hl₂
  · intro l hl
    obtain ⟨o, o'⟩ := l
    rcases hlinks _ hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Linked, Occurrence.relabel, h10, h20, h21]

end Interaction

namespace Clause

variable {Symbol : Type v}

private theorem isTerm_subst (ρ : Nat → Term Symbol) (x : Item Symbol) :
    (x.subst ρ).isTerm = x.isTerm := by
  cases x <;> rfl

/-- An instance of a clause has as many terms. -/
theorem InstanceOf.length_terms {c c' : Clause Symbol} (h : InstanceOf c c') :
    c.terms.length = c'.terms.length := by
  obtain ⟨ρ, hρ⟩ := h
  have h₁ := (hρ.filter Item.isTerm).length_eq
  have h₂ : (c.subst ρ).filter Item.isTerm = (c.filter Item.isTerm).map (Item.subst ρ) := by
    simp only [subst, List.filter_map]
    congr 2
    funext x
    exact isTerm_subst ρ x
  simp only [terms]
  rw [← h₁, h₂, List.length_map]

/-- Variants have as many terms. -/
theorem Variant.length_terms {c c' : Clause Symbol} (h : Variant c c') :
    c.terms.length = c'.terms.length :=
  h.1.length_terms

end Clause


namespace Examples

open Interaction Execution

namespace RootsStaging

/-- The clauses of `Φ`. -/
inductive Idx where
  | x
  | y
  | z
  deriving DecidableEq, Repr

/-- `Φ = [p, +a, +b] + [−a] + [−a, +d]`. -/
def Φ : Idx → Clause Sym
  | .x => [const .p, pos .a, pos .b]
  | .y => [neg .a]
  | .z => [neg .a, pos .d]

/-- The test `T = [−b]`. -/
def T : Unit → Clause Sym :=
  fun _ => [neg .b]

/-- The first stage selects `a` alone. -/
def first : Sym → Prop :=
  fun s => s = .a

private theorem lt_of_getElem?_eq_some {α : Type _} {l : List α} {n : Nat} {a : α}
    (h : l[n]? = some a) : n < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-! ### Executed at once -/

namespace Direct

/-- The union of the test and the programme. -/
abbrev D : Unit ⊕ Idx → Clause Sym :=
  Sum.elim T Φ

theorem ground (i : Unit ⊕ Idx) (ρ : Nat → Term Sym) : (D i).subst ρ = D i := by
  cases i with
  | inl u => rfl
  | inr i => cases i <;> rfl

variable {δ : Interaction (Unit ⊕ Idx)}

/-- **The links of the union.** Every link joins the `+a` of `[p, +a, +b]` to the `−a` of `[−a]` or
of `[−a, +d]`, or its `+b` to the `−b` of the test. -/
theorem link_shape (h : δ.Admissible D all) {l : Link} (hl : l ∈ δ.links) :
    ∃ n m : Nat, δ.instances[n]? = some (.inr .x) ∧
      (((δ.instances[m]? = some (.inr .y) ∨ δ.instances[m]? = some (.inr .z)) ∧
          (l = (⟨n, 1⟩, ⟨m, 0⟩) ∨ l = (⟨m, 0⟩, ⟨n, 1⟩))) ∨
        (δ.instances[m]? = some (.inl ()) ∧ (l = (⟨n, 2⟩, ⟨m, 0⟩) ∨ l = (⟨m, 0⟩, ⟨n, 2⟩)))) := by
  obtain ⟨a, b, ha, hb, -, hab⟩ := h.complementary l hl
  have hab' : a.sign ≠ b.sign ∧ a.symbol = b.symbol := ⟨hab.1, hab.2.1⟩
  obtain ⟨⟨n₁, k₁⟩, ⟨n₂, k₂⟩⟩ := l
  obtain ⟨i₁, hi₁, hk₁⟩ := item_eq_some.1 (literal_eq_some.1 ha)
  obtain ⟨i₂, hi₂, hk₂⟩ := item_eq_some.1 (literal_eq_some.1 hb)
  simp only at hi₁ hi₂ hk₁ hk₂
  rcases i₁ with ⟨⟩ | (_ | _ | _) <;> rcases i₂ with ⟨⟩ | (_ | _ | _) <;>
    rcases k₁ with _ | _ | _ | k₁ <;> rcases k₂ with _ | _ | _ | k₂ <;>
    simp [T, Φ, pos, neg, const] at hk₁ hk₂ <;> subst hk₁ hk₂ <;> simp [lit] at hab' <;>
    first
    | exact ⟨n₁, n₂, hi₁, Or.inl ⟨Or.inl hi₂, Or.inl rfl⟩⟩
    | exact ⟨n₁, n₂, hi₁, Or.inl ⟨Or.inr hi₂, Or.inl rfl⟩⟩
    | exact ⟨n₁, n₂, hi₁, Or.inr ⟨hi₂, Or.inl rfl⟩⟩
    | exact ⟨n₂, n₁, hi₂, Or.inl ⟨Or.inl hi₁, Or.inr rfl⟩⟩
    | exact ⟨n₂, n₁, hi₂, Or.inl ⟨Or.inr hi₁, Or.inr rfl⟩⟩
    | exact ⟨n₂, n₁, hi₂, Or.inr ⟨hi₁, Or.inr rfl⟩⟩

private theorem not_x_of_link {m : Nat}
    (hm : ((δ.instances[m]? = some (.inr .y) ∨ δ.instances[m]? = some (.inr .z))) ∨
      δ.instances[m]? = some (.inl ())) :
    δ.instances[m]? ≠ some (.inr .x) := by
  rcases hm with (hm | hm) | hm <;> rw [hm] <;> simp

/-- Every link joins an instance of `[p, +a, +b]` to an instance of another clause. -/
theorem link_centre (h : δ.Admissible D all) :
    ∀ l ∈ δ.links, (δ.instances[l.1.inst]? = some (.inr .x) ∧
        ¬ δ.instances[l.2.inst]? = some (.inr .x)) ∨
      (δ.instances[l.2.inst]? = some (.inr .x) ∧ ¬ δ.instances[l.1.inst]? = some (.inr .x)) := by
  intro l hl
  obtain ⟨n, m, hn, hm⟩ := link_shape h hl
  rcases hm with ⟨hm, rfl | rfl⟩ | ⟨hm, rfl | rfl⟩
  · exact Or.inl ⟨hn, not_x_of_link (Or.inl hm)⟩
  · exact Or.inr ⟨hn, not_x_of_link (Or.inl hm)⟩
  · exact Or.inl ⟨hn, not_x_of_link (Or.inr hm)⟩
  · exact Or.inr ⟨hn, not_x_of_link (Or.inr hm)⟩

/-- A link end at an instance of a clause other than `[p, +a, +b]` is at position 0. -/
theorem pos_eq_zero (h : δ.Admissible D all) {o : Occurrence} (ho : o ∈ δ.endpoints)
    (hx : δ.instances[o.inst]? ≠ some (.inr .x)) : o.pos = 0 := by
  obtain ⟨l, hl, hol⟩ := mem_endpoints.1 ho
  obtain ⟨n, m, hn, hm⟩ := link_shape h hl
  rcases hm with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;> rcases hol with rfl | rfl <;>
    first
    | rfl
    | exact absurd hn hx

/-- The instances of the other clauses have degree at most one. -/
theorem degree_le_one (h : δ.Admissible D all) {n : Nat}
    (hn : ¬ δ.instances[n]? = some (.inr .x)) : δ.degree n ≤ 1 :=
  degree_le_length (ks := [0]) h.disjoint fun o ho hon => by
    rw [pos_eq_zero h ho (hon ▸ hn)]
    exact List.mem_singleton_self _

/-- Two occurrences linked to one occurrence are equal. -/
theorem linked_unique (hnd : δ.endpoints.Nodup) {o o₁ o₂ : Occurrence} (h₁ : δ.Linked o o₁)
    (h₂ : δ.Linked o o₂) : o₁ = o₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · have := link_eq_of_mem hnd h₁ h₂ (Or.inl rfl) (Or.inl rfl)
    simp only [Prod.mk.injEq] at this
    exact this.2
  · have := link_eq_of_mem hnd h₁ h₂ (Or.inl rfl) (Or.inr rfl)
    simp only [Prod.mk.injEq] at this
    rw [← this.1, this.2]
  · have := link_eq_of_mem hnd h₁ h₂ (Or.inr rfl) (Or.inl rfl)
    simp only [Prod.mk.injEq] at this
    rw [this.1, ← this.2]
  · have := link_eq_of_mem hnd h₁ h₂ (Or.inr rfl) (Or.inr rfl)
    simp only [Prod.mk.injEq] at this
    exact this.1

/-- The other end of the link at the `+a` of `[p, +a, +b]` is the `−a` of `[−a]` or of
`[−a, +d]`. -/
theorem partner_a_of (hadm : δ.Admissible D all) {n₀ : Nat} {o : Occurrence}
    (h : δ.Linked ⟨n₀, 1⟩ o) :
    ∃ m : Nat, o = ⟨m, 0⟩ ∧
      (δ.instances[m]? = some (.inr .y) ∨ δ.instances[m]? = some (.inr .z)) := by
  rcases h with h | h <;> obtain ⟨n, m, -, hm⟩ := link_shape hadm h <;>
    rcases hm with ⟨hm, e | e⟩ | ⟨hm, e | e⟩ <;>
    simp only [Prod.mk.injEq, Occurrence.mk.injEq] at e <;>
    (try omega) <;>
    first
    | exact ⟨m, e.2, hm⟩
    | exact ⟨m, e.1, hm⟩

/-- The other end of the link at the `+b` of `[p, +a, +b]` is the `−b` of the test. -/
theorem partner_b_of (hadm : δ.Admissible D all) {n₀ : Nat} {o : Occurrence}
    (h : δ.Linked ⟨n₀, 2⟩ o) : ∃ m : Nat, o = ⟨m, 0⟩ ∧ δ.instances[m]? = some (.inl ()) := by
  rcases h with h | h <;> obtain ⟨n, m, -, hm⟩ := link_shape hadm h <;>
    rcases hm with ⟨hm, e | e⟩ | ⟨hm, e | e⟩ <;>
    simp only [Prod.mk.injEq, Occurrence.mk.injEq] at e <;>
    (try omega) <;>
    first
    | exact ⟨m, e.2, hm⟩
    | exact ⟨m, e.1, hm⟩

/-- Some instance is `[p, +a, +b]`, in an admissible and complete interaction, under a completion
that requires every literal of the union except `+d`. -/
theorem exists_x_of (hadm : δ.Admissible D all) {c : Completion} (hcomp : δ.Complete D all c)
    (hreq : ∀ i (k : Nat) (a : Literal Sym), (D i)[k]? = some (.literal a) → a.symbol ≠ .d →
      c.Requires D all a) :
    ∃ n₀ : Nat, δ.instances[n₀]? = some (.inr .x) := by
  obtain ⟨i, hi⟩ : ∃ i, δ.instances[0]? = some i := by
    cases hδ' : δ.instances with
    | nil => exact absurd hδ' hadm.nonempty
    | cons i t => exact ⟨i, rfl⟩
  obtain ⟨k, a, hk, hd⟩ : ∃ (k : Nat) (a : Literal Sym), (D i)[k]? = some (.literal a) ∧
      a.symbol ≠ .d := by
    rcases i with ⟨⟩ | (_ | _ | _)
    · exact ⟨0, _, rfl, by decide⟩
    · exact ⟨1, _, rfl, by decide⟩
    · exact ⟨0, _, rfl, by decide⟩
    · exact ⟨0, _, rfl, by decide⟩
  have ho := hcomp ⟨0, k⟩ a (literal_eq_some.2 (item_eq_some.2 ⟨i, hi, hk⟩)) (hreq i k a hk hd)
  obtain ⟨l, hl, -⟩ := mem_endpoints.1 ho
  obtain ⟨n, -, hn, -⟩ := link_shape hadm hl
  exact ⟨n, hn⟩

/-- **Forks.** An admissible interaction of the union in which an instance of `[p, +a, +b]` has its
`+a` linked to the `−a` of an instance of a clause `j` and its `+b` to the `−b` of an instance of
the test is the fork of the three. -/
theorem isomorphic_fork_of (hadm : δ.Admissible D all) {j : Idx} {n₀ n₁ n₂ : Nat}
    (h₀ : δ.instances[n₀]? = some (.inr .x)) (h₁ : δ.instances[n₁]? = some (.inr j))
    (h₂ : δ.instances[n₂]? = some (.inl ())) (hj : j ≠ .x) (hl₁ : δ.Linked ⟨n₀, 1⟩ ⟨n₁, 0⟩)
    (hl₂ : δ.Linked ⟨n₀, 2⟩ ⟨n₂, 0⟩) :
    (fork (.inr .x) (.inr j) (.inl ()) 1 0 2 0).Isomorphic δ := by
  have b₀ := lt_of_getElem?_eq_some h₀
  have huniq : ∀ n, δ.instances[n]? = some (.inr .x) → n = n₀ := fun n hn =>
    eq_of_centre (link_centre hadm) (fun _ => degree_le_one hadm) hadm.connected
      (lt_of_getElem?_eq_some hn) b₀ hn h₀
  have h01 : n₀ ≠ n₁ := fun e => hj (by rw [e, h₁] at h₀; simpa using h₀)
  have h02 : n₀ ≠ n₂ := fun e => by rw [e, h₂] at h₀; simp at h₀
  have h12 : n₁ ≠ n₂ := fun e => by rw [e, h₂] at h₁; simp at h₁
  have hlinks : ∀ l ∈ δ.links, (l.1 = ⟨n₀, 1⟩ ∧ l.2 = ⟨n₁, 0⟩) ∨
      (l.1 = ⟨n₁, 0⟩ ∧ l.2 = ⟨n₀, 1⟩) ∨ (l.1 = ⟨n₀, 2⟩ ∧ l.2 = ⟨n₂, 0⟩) ∨
      (l.1 = ⟨n₂, 0⟩ ∧ l.2 = ⟨n₀, 2⟩) := by
    intro l hl
    obtain ⟨n, m, hn, hm⟩ := link_shape hadm hl
    obtain rfl := huniq n hn
    rcases hm with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩
    · have := linked_unique hadm.disjoint (Or.inl hl) hl₁
      simp only [Occurrence.mk.injEq] at this
      exact Or.inl ⟨rfl, by rw [this.1]⟩
    · have := linked_unique hadm.disjoint (Or.inr hl) hl₁
      simp only [Occurrence.mk.injEq] at this
      exact Or.inr (Or.inl ⟨by rw [this.1], rfl⟩)
    · have := linked_unique hadm.disjoint (Or.inl hl) hl₂
      simp only [Occurrence.mk.injEq] at this
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [this.1]⟩))
    · have := linked_unique hadm.disjoint (Or.inr hl) hl₂
      simp only [Occurrence.mk.injEq] at this
      exact Or.inr (Or.inr (Or.inr ⟨by rw [this.1], rfl⟩))
  have hall : ∀ k < δ.instances.length, k = n₀ ∨ k = n₁ ∨ k = n₂ := by
    intro k hk
    rcases reaches_of_centre (link_centre hadm) (fun _ => degree_le_one hadm) h₀
        ((hadm.connected n₀ b₀).symm.trans (hadm.connected k hk)) with rfl | ⟨-, l, hl, hlk⟩
    · exact Or.inl rfl
    · rcases hlinks l hl with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
        rw [e₁, e₂] at hlk <;> simp only at hlk <;> omega
  have b₁ := lt_of_getElem?_eq_some h₁
  have b₂ := lt_of_getElem?_eq_some h₂
  have hlen : δ.instances.length = 3 := by
    rcases (by omega : δ.instances.length ≤ 3 ∨ 4 ≤ δ.instances.length) with hle | hge
    · omega
    · rcases hall 0 (by omega) with e0 | e0 | e0 <;> rcases hall 1 (by omega) with e1 | e1 | e1 <;>
        rcases hall 2 (by omega) with e2 | e2 | e2 <;>
        rcases hall 3 (by omega) with e3 | e3 | e3 <;> omega
  exact fork_isomorphic hlen h₀ h₁ h₂ h01 h02 h12 hl₁ hl₂ hlinks

variable (hδ : δ.Accepted D all .closed)
include hδ

/-- Under closure on all symbols, no accepted interaction has an instance of `[−a, +d]`: its `+d`
has no partner. -/
theorem not_z {n : Nat} (hn : δ.instances[n]? = some (.inr .z)) : False := by
  have ho : δ.literal D ⟨n, 1⟩ = some (lit .pos .d) :=
    literal_eq_some.2 (item_eq_some.2 ⟨_, hn, rfl⟩)
  have := pos_eq_zero hδ.admissible (hδ.complete _ _ ho trivial) (by
    show δ.instances[n]? ≠ _
    rw [hn]
    simp)
  cases this

/-- The other end of the link at the `+a` of `[p, +a, +b]` is the `−a` of `[−a]`. -/
theorem partner_a {n₀ : Nat} {o : Occurrence} (h : δ.Linked ⟨n₀, 1⟩ o) :
    ∃ m : Nat, o = ⟨m, 0⟩ ∧ δ.instances[m]? = some (.inr .y) := by
  obtain ⟨m, e, hm | hm⟩ := partner_a_of hδ.admissible h
  · exact ⟨m, e, hm⟩
  · exact (not_z hδ hm).elim

/-- The other end of the link at the `+b` of `[p, +a, +b]` is the `−b` of the test. -/
theorem partner_b {n₀ : Nat} {o : Occurrence} (h : δ.Linked ⟨n₀, 2⟩ o) :
    ∃ m : Nat, o = ⟨m, 0⟩ ∧ δ.instances[m]? = some (.inl ()) :=
  partner_b_of hδ.admissible h

/-- Some instance is `[p, +a, +b]`. -/
theorem exists_x : ∃ n₀ : Nat, δ.instances[n₀]? = some (.inr .x) :=
  exists_x_of hδ.admissible hδ.complete fun _ _ _ _ _ => trivial

omit hδ in
/-- `[p, +a, +b]` linked from `+a` to `[−a]` and from `+b` to the test `[−b]`. -/
abbrev F : Interaction (Unit ⊕ Idx) :=
  fork (.inr .x) (.inr .y) (.inl ()) 1 0 2 0

/-- **One class.** Every accepted interaction of the union is `F`. -/
theorem isomorphic_fork : F.Isomorphic δ := by
  obtain ⟨n₀, h₀⟩ := exists_x hδ
  obtain ⟨o₁, hl₁⟩ := hδ.complete.exists_linked (o := ⟨n₀, 1⟩) (a := lit .pos .a)
    (literal_eq_some.2 (item_eq_some.2 ⟨_, h₀, rfl⟩)) trivial
  obtain ⟨n₁, rfl, h₁⟩ := partner_a hδ hl₁
  obtain ⟨o₂, hl₂⟩ := hδ.complete.exists_linked (o := ⟨n₀, 2⟩) (a := lit .pos .b)
    (literal_eq_some.2 (item_eq_some.2 ⟨_, h₀, rfl⟩)) trivial
  obtain ⟨n₂, rfl, h₂⟩ := partner_b hδ hl₂
  exact isomorphic_fork_of hδ.admissible h₀ h₁ h₂ (by decide) hl₁ hl₂

omit hδ

theorem fork_accepted : F.Accepted D all .closed where
  admissible := {
    nonempty := by simp
    complementary := by
      intro l hl
      simp only [fork_links, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨lit .pos .a, lit .neg .a, rfl, rfl, trivial,
          lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
      · exact ⟨lit .pos .b, lit .neg .b, rfl, rfl, trivial,
          lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
    disjoint := by decide
    connected := by
      intro n hn
      simp only [fork_instances, List.length_cons, List.length_nil] at hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
      · exact .refl _
      · exact .single ⟨_, List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩ }
  solvable := ⟨Term.var, by
    intro e he
    simp [equations, argument, literal, item, D, T, Φ, pos, neg, const, lit] at he
    rcases he with rfl | rfl <;> rfl⟩
  complete := by
    rintro ⟨n, k⟩ a ho -
    obtain ⟨i, hi, hk⟩ := item_eq_some.1 (literal_eq_some.1 ho)
    rcases n with _ | _ | _ | n <;> simp at hi <;> subst hi <;>
      rcases k with _ | _ | _ | k <;> simp [T, Φ, pos, neg, const] at hk <;> decide

theorem fork_resolvent : F.resolvent D = [const .p] := by
  rw [resolvent_eq_of_ground ground]
  rfl

/-- `[p, +a, +b]` is the only clause of the union with a term. -/
theorem listsTerms : ListsTerms D [.inr .x] where
  nodup := by simp
  mem := by
    intro i hi
    cases i with
    | inl u =>
      cases u
      exact absurd rfl hi
    | inr i =>
      cases i
      · exact List.mem_singleton_self _
      · exact absurd rfl hi
      · exact absurd rfl hi

/-- The roots of the union are `[p]`. -/
theorem roots_eq : roots D [.inr .x] = [const .p] :=
  rfl

/-! #### Under structural maximality -/

/-- The `+d` of `[−a, +d]` has no partner in the union. -/
theorem noPartner_d : ¬ HasPartner D (lit .pos .d) :=
  not_hasPartner [lit .neg .b, lit .pos .a, lit .pos .b, lit .neg .a, lit .pos .d]
    (fun i => by
      rcases i with u | i
      · cases u
        decide
      · cases i <;> decide)
    (by decide)

/-- Every other literal of the union has a partner. -/
theorem hasPartner_of_ne_d (i : Unit ⊕ Idx) (k : Nat) (a : Literal Sym)
    (hk : (D i)[k]? = some (.literal a)) (hd : a.symbol ≠ .d) : HasPartner D a := by
  rcases i with ⟨⟩ | (_ | _ | _) <;> rcases k with _ | _ | _ | k <;>
    simp [T, Φ, pos, neg, const] at hk <;> subst hk <;>
    first
    | exact absurd rfl hd
    | exact ⟨.inr .x, 2, _, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
    | exact ⟨.inr .x, 1, _, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
    | exact ⟨.inr .y, 0, _, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
    | exact ⟨.inl (), 0, _, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩

/-- `[p, +a, +b]` linked from `+a` to `[−a, +d]` and from `+b` to the test `[−b]`. -/
abbrev Fz : Interaction (Unit ⊕ Idx) :=
  fork (.inr .x) (.inr .z) (.inl ()) 1 0 2 0

theorem fork_accepted_maximal : F.Accepted D all .maximal :=
  accepted_maximal_of_closed fork_accepted

/-- Under structural maximality the fork with `[−a, +d]` is accepted: `+d`, with no partner, is
not required. -/
theorem forkZ_accepted : Fz.Accepted D all .maximal where
  admissible := {
    nonempty := by simp
    complementary := by
      intro l hl
      simp only [fork_links, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨lit .pos .a, lit .neg .a, rfl, rfl, trivial,
          lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
      · exact ⟨lit .pos .b, lit .neg .b, rfl, rfl, trivial,
          lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
    disjoint := by decide
    connected := by
      intro n hn
      simp only [fork_instances, List.length_cons, List.length_nil] at hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
      · exact .refl _
      · exact .single ⟨_, List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩ }
  solvable := ⟨Term.var, by
    intro e he
    simp [equations, argument, literal, item, D, T, Φ, pos, neg, const, lit] at he
    rcases he with rfl | rfl <;> rfl⟩
  complete := by
    rintro ⟨n, k⟩ a ho hreq
    obtain ⟨i, hi, hk⟩ := item_eq_some.1 (literal_eq_some.1 ho)
    rcases n with _ | _ | _ | n <;> simp at hi <;> subst hi <;>
      rcases k with _ | _ | _ | k <;> simp [T, Φ, pos, neg, const] at hk <;>
      first
      | decide
      | (subst hk; exact absurd hreq.2 noPartner_d)

theorem forkZ_resolvent : Fz.resolvent D = [const .p, pos .d] := by
  rw [resolvent_eq_of_ground ground]
  rfl

/-- The two forks are not isomorphic: only the second has an instance of `[−a, +d]`. -/
theorem not_isomorphic_forkZ : ¬ F.Isomorphic Fz := by
  rintro ⟨e⟩
  have h := e.symm.getElem?_toFun (n := 1) (i := .inr .z) rfl
  generalize e.symm.toFun 1 = m at h
  rcases m with _ | _ | _ | m <;> simp at h

/-- **Two classes under structural maximality.** Every accepted interaction of the union is one of
the two forks. -/
theorem isomorphic_fork_maximal (hδ : δ.Accepted D all .maximal) :
    F.Isomorphic δ ∨ Fz.Isomorphic δ := by
  have hreq : ∀ i (k : Nat) (a : Literal Sym), (D i)[k]? = some (.literal a) → a.symbol ≠ .d →
      Completion.maximal.Requires D all a := fun i k a hk hd =>
    ⟨trivial, hasPartner_of_ne_d i k a hk hd⟩
  obtain ⟨n₀, h₀⟩ := exists_x_of hδ.admissible hδ.complete hreq
  obtain ⟨o₁, hl₁⟩ := hδ.complete.exists_linked (o := ⟨n₀, 1⟩) (a := lit .pos .a)
    (literal_eq_some.2 (item_eq_some.2 ⟨_, h₀, rfl⟩)) (hreq (.inr .x) 1 _ rfl (by decide))
  obtain ⟨n₁, rfl, h₁⟩ := partner_a_of hδ.admissible hl₁
  obtain ⟨o₂, hl₂⟩ := hδ.complete.exists_linked (o := ⟨n₀, 2⟩) (a := lit .pos .b)
    (literal_eq_some.2 (item_eq_some.2 ⟨_, h₀, rfl⟩)) (hreq (.inr .x) 2 _ rfl (by decide))
  obtain ⟨n₂, rfl, h₂⟩ := partner_b_of hδ.admissible hl₂
  rcases h₁ with h₁ | h₁
  · exact Or.inl (isomorphic_fork_of hδ.admissible h₀ h₁ h₂ (by decide) hl₁ hl₂)
  · exact Or.inr (isomorphic_fork_of hδ.admissible h₀ h₁ h₂ (by decide) hl₁ hl₂)

end Direct


/-- **⊥R holds when the programme is executed at once**: one class, whose resolvent `[p]` is all
the terms of the union. -/
theorem direct_roots : Orthogonal.Roots T Φ all .closed :=
  ⟨[.inr .x], Direct.listsTerms, Direct.F, Direct.fork_accepted,
    fun _ h => Direct.isomorphic_fork h, by
      rw [Direct.fork_resolvent, Direct.roots_eq]
      exact Clause.Variant.refl _⟩


/-! ### Staged: `Φ` on `a` first -/

namespace First

theorem ground (i : Idx) (ρ : Nat → Term Sym) : (Φ i).subst ρ = Φ i := by
  cases i <;> rfl

/-- The position of the literal on `a` in each clause of `Φ`. -/
def p : Idx → Nat
  | .x => 1
  | .y => 0
  | .z => 0

/-- A literal of `Φ` on the selected symbol `a` is at the position `p`. -/
theorem head (i : Idx) {k : Nat} {a : Literal Sym} (hk : (Φ i)[k]? = some (.literal a))
    (hA : first a.symbol) : k = p i := by
  cases i <;> rcases k with _ | _ | _ | k <;> simp [Φ, pos, neg, const] at hk <;> subst hk <;>
    first
    | rfl
    | simp [first, lit] at hA

theorem linkableAt (δ : Interaction Idx) : LinkableAt p Φ first δ :=
  fun i _ _ _ hk hA _ => head i hk hA

/-- The two classes: `[p, +a, +b]` linked to `[−a]`, or to `[−a, +d]`. -/
inductive Cls where
  | xy
  | xz
  deriving DecidableEq, Repr

/-- The interactions listed. -/
def classes : Cls → Interaction Idx
  | .xy => pair .x .y 1 0
  | .xz => pair .x .z 1 0

/-- Their resolvents. -/
def res : Cls → Clause Sym
  | .xy => [const .p, pos .b]
  | .xz => [const .p, pos .b, pos .d]

theorem accepted (k : Cls) : (classes k).Accepted Φ first .closed := by
  cases k
  · exact ⟨pair_admissible (a := lit .pos .a) (b := lit .neg .a) rfl rfl rfl
        (lit_complementary_iff.2 ⟨by decide, rfl⟩),
      pair_solvable (a := lit .pos .a) (b := lit .neg .a) rfl rfl Term.var rfl,
      pair_complete (fun _ _ hk hA => head _ hk hA) (fun _ _ hk hA => head _ hk hA)⟩
  · exact ⟨pair_admissible (a := lit .pos .a) (b := lit .neg .a) rfl rfl rfl
        (lit_complementary_iff.2 ⟨by decide, rfl⟩),
      pair_solvable (a := lit .pos .a) (b := lit .neg .a) rfl rfl Term.var rfl,
      pair_complete (fun _ _ hk hA => head _ hk hA) (fun _ _ hk hA => head _ hk hA)⟩

theorem exhaustive (δ : Interaction Idx) (h : δ.Accepted Φ first .closed) :
    ∃ k, δ.Isomorphic (classes k) := by
  rcases h.admissible.single_or_pair p (linkableAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · exfalso
    cases i
    · exact single_not_accepted (P := Φ) (A := first) (c := .closed) (k := 1) (a := lit .pos .a)
        rfl rfl h
    · exact single_not_accepted (P := Φ) (A := first) (c := .closed) (k := 0) (a := lit .neg .a)
        rfl rfl h
    · exact single_not_accepted (P := Φ) (A := first) (c := .closed) (k := 0) (a := lit .neg .a)
        rfl rfl h
  · cases i <;> cases j <;> simp [Φ, pos, neg, const, p] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab
    · exact ⟨.xy, hiso⟩
    · exact ⟨.xz, hiso⟩
    · exact ⟨.xy, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩
    · exact ⟨.xz, hiso.trans (pair_isomorphic_swap _ _ _ _)⟩

/-- **Two classes**, with resolvents `[p, +b]` and `[p, +b, +d]` (`First.resolvent`). -/
def listing : Listing Φ first .closed Cls where
  classes := classes
  accepted := accepted
  distinct k k' h := by
    cases k <;> cases k'
    all_goals first
      | rfl
      | (rcases pair_isomorphic_pair h with ⟨-, ⟨⟩⟩ | ⟨⟨⟩, -⟩)
  exhaustive := exhaustive

theorem resolvent (k : Cls) : (classes k).resolvent Φ = res k := by
  rw [resolvent_eq_of_ground ground]
  cases k <;> rfl

end First

namespace Staged

/-- The explicit staged programme `[−b] + [p, +b] + [p, +b, +d]`: the test, then one clause for
each class of the first stage. -/
def Q : Unit ⊕ First.Cls → Clause Sym :=
  Sum.elim T First.res

/-- The staged programme, the test next to the execution of `Φ` on `a`, corresponds to `Q`. -/
noncomputable def staged :
    Correspondence (Staging.staged T Φ (rep Φ first .closed)) Q all .closed :=
  First.listing.stagedCorrespondence T First.res
    (fun k => by
      show Clause.Variant ((First.classes k).resolvent Φ) (First.res k)
      rw [First.resolvent]
      exact Clause.Variant.refl _)
    all .closed

theorem ground (i : Unit ⊕ First.Cls) (ρ : Nat → Term Sym) : (Q i).subst ρ = Q i := by
  cases i with
  | inl u => rfl
  | inr k => cases k <;> rfl

/-- The `+d` of `[p, +b, +d]` has no partner. -/
theorem noPartner : ¬ HasPartner Q (lit .pos .d) :=
  not_hasPartner [lit .neg .b, lit .pos .b, lit .pos .d]
    (fun i => by
      cases i with
      | inl u =>
        cases u
        decide
      | inr k => cases k <;> decide)
    (by decide)

/-- The position of the literal on `b` in each clause of `Q`. -/
def p : Unit ⊕ First.Cls → Nat
  | .inl _ => 0
  | .inr _ => 1

theorem linkableAt (δ : Interaction (Unit ⊕ First.Cls)) : LinkableAt p Q all δ := by
  intro i _ k a hk _ hpart
  cases i with
  | inl u =>
    rcases k with _ | k
    · rfl
    · simp [Q, T] at hk
  | inr k' =>
    cases k' <;> rcases k with _ | _ | _ | k <;> simp [Q, First.res, pos, const] at hk <;>
      first
      | rfl
      | (subst hk; exact absurd hpart noPartner)

/-- No accepted interaction of the staged programme has an instance of `[p, +b, +d]`. -/
theorem not_xz {δ : Interaction (Unit ⊕ First.Cls)} (h : δ.Accepted Q all .closed) {n : Nat}
    (hn : δ.instances[n]? = some (.inr .xz)) : False := by
  have ho : δ.literal Q ⟨n, 2⟩ = some (lit .pos .d) :=
    literal_eq_some.2 (item_eq_some.2 ⟨_, hn, rfl⟩)
  obtain ⟨a, ha, -, hpart⟩ := h.admissible.hasPartner_of_mem_endpoints (h.complete _ _ ho trivial)
  rw [ho] at ha
  cases ha
  exact noPartner hpart

/-- The one class: the test linked to `[p, +b]`. -/
abbrev C : Interaction (Unit ⊕ First.Cls) :=
  pair (.inl ()) (.inr .xy) 0 1

theorem accepted : C.Accepted Q all .closed :=
  ⟨pair_admissible (a := lit .neg .b) (b := lit .pos .b) rfl rfl trivial
      (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    pair_solvable (a := lit .neg .b) (b := lit .pos .b) rfl rfl Term.var rfl,
    pair_complete
      (fun k _ hk _ => by
        rcases k with _ | k
        · rfl
        · simp [Q, T] at hk)
      (fun k _ hk _ => by
        rcases k with _ | _ | k <;> simp [Q, First.res, pos, const] at hk
        rfl)⟩

theorem exhaustive (δ : Interaction (Unit ⊕ First.Cls)) (h : δ.Accepted Q all .closed) :
    δ.Isomorphic C := by
  rcases h.admissible.single_or_pair p (linkableAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · exfalso
    rcases i with ⟨⟩ | (_ | _)
    · exact single_not_accepted (P := Q) (A := all) (c := .closed) (k := 0) (a := lit .neg .b)
        rfl trivial h
    · exact single_not_accepted (P := Q) (A := all) (c := .closed) (k := 1) (a := lit .pos .b)
        rfl trivial h
    · exact single_not_accepted (P := Q) (A := all) (c := .closed) (k := 1) (a := lit .pos .b)
        rfl trivial h
  · rcases i with ⟨⟩ | (_ | _) <;> rcases j with ⟨⟩ | (_ | _) <;>
      simp [Q, T, First.res, pos, neg, const, p] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab
    · exact hiso
    · exact (hiso.elim fun e => not_xz h (e.symm.getElem?_toFun (n := 1) rfl)).elim
    · exact hiso.trans (pair_isomorphic_swap _ _ _ _)
    · exact (hiso.elim fun e => not_xz h (e.symm.getElem?_toFun (n := 0) rfl)).elim

/-- **One class**, with resolvent `[p]` (`Staged.resolvent`). -/
def listing : Listing Q all .closed Unit where
  classes _ := C
  accepted _ := accepted
  distinct _ _ _ := rfl
  exhaustive δ h := ⟨(), exhaustive δ h⟩

theorem resolvent : C.resolvent Q = [const .p] := by
  rw [resolvent_eq_of_ground ground]
  rfl

end Staged

/-- The staged programme is the test next to the resolvents of the classes of `Φ` on `a`. -/
theorem staged_eq :
    Staging.staged T Φ (rep Φ first .closed) = Sum.elim T (Execution.resolvent Φ first .closed) :=
  rfl

/-- **Uniqueness survives staging**: the staged programme has one class. -/
theorem staged_oneClass : OneClass (Staging.staged T Φ (rep Φ first .closed)) all .closed :=
  (Staged.listing.transfer Staged.staged).oneClass () fun _ => rfl

/-- **⊥R fails after staging, on sets.** Both classes of the first stage keep the term `p`, so the
roots of the staged programme have at least two items, while the resolvent of every accepted
interaction of the staged programme is a variant of `[p]`. -/
theorem staged_not_rootsSets :
    ¬ Orthogonal.RootsSets T (Execution.resolvent Φ first .closed) all .closed := by
  rintro ⟨L, hL, ⟨δ, hδ⟩, hres⟩
  have hterms : ∀ k, (Sum.elim T (Execution.resolvent Φ first .closed)
      (.inr (First.listing.mkClass k))).terms.length = 1 := by
    intro k
    have h := First.listing.resolvent_mkClass k
    rw [show First.listing.classes k = First.classes k from rfl, First.resolvent] at h
    show (Execution.resolvent Φ first .closed (First.listing.mkClass k)).terms.length = 1
    rw [h.length_terms]
    cases k <;> rfl
  have hmem : ∀ k, Sum.inr (First.listing.mkClass k) ∈ L := fun k =>
    hL.mem _ fun he => by
      have := hterms k
      rw [he] at this
      cases this
  have hne : (Sum.inr (First.listing.mkClass .xy) : Unit ⊕ Execution Φ first .closed) ≠
      .inr (First.listing.mkClass .xz) := fun he => by
    have := First.listing.mkClass_injective (Sum.inr.inj he)
    cases this
  have h₂ := add_le_length_roots (Sum.elim T (Execution.resolvent Φ first .closed)) (hmem .xy)
    (hmem .xz) hne
  rw [hterms, hterms] at h₂
  have C : Correspondence (Sum.elim T (Execution.resolvent Φ first .closed)) Staged.Q all
      .closed := Staged.staged
  have h₁ := C.resolvent_toFun δ hδ
  have h₃ := Iso.resolvent_variant (Classical.choice
    (Staged.exhaustive _ (C.accepted_toFun δ hδ))) Staged.Q
  rw [Staged.resolvent] at h₃
  have hlen := (h₁.symm.trans h₃).length_eq
  have hlen' := (hres δ hδ).length_eq
  simp only [List.length_cons, List.length_nil] at hlen
  omega

/-- **⊥R fails after staging, on counts.** -/
theorem staged_not_roots :
    ¬ Orthogonal.Roots T (Execution.resolvent Φ first .closed) all .closed :=
  fun h => staged_not_rootsSets h.sets


/-! ### Under structural maximality: both sides fail ⊥R -/

namespace Maximal

/-! #### Executed at once -/

/-- The classes of the union, by the clause linked to `+a`: `[−a]` (`xy`) or `[−a, +d]` (`xz`). -/
def directClasses : First.Cls → Interaction (Unit ⊕ Idx)
  | .xy => Direct.F
  | .xz => Direct.Fz

/-- Their resolvents. -/
def directRes : First.Cls → Clause Sym
  | .xy => [const .p]
  | .xz => [const .p, pos .d]

/-- **Two classes**, the fork with `[−a]` and the fork with `[−a, +d]`. -/
def directListing : Listing Direct.D all .maximal First.Cls where
  classes := directClasses
  accepted k := by
    cases k
    · exact Direct.fork_accepted_maximal
    · exact Direct.forkZ_accepted
  distinct k k' h := by
    cases k <;> cases k'
    · rfl
    · exact (Direct.not_isomorphic_forkZ h).elim
    · exact (Direct.not_isomorphic_forkZ h.symm).elim
    · rfl
  exhaustive δ h := by
    rcases Direct.isomorphic_fork_maximal h with e | e
    · exact ⟨.xy, e.symm⟩
    · exact ⟨.xz, e.symm⟩

theorem direct_resolvent (k : First.Cls) : (directClasses k).resolvent Direct.D = directRes k := by
  cases k
  · exact Direct.fork_resolvent
  · exact Direct.forkZ_resolvent

/-- **⊥R fails at once**, on sets: the resolvents `[p]` and `[p, +d]` of the two classes are not
variants of one clause. -/
theorem direct_not_rootsSets : ¬ Orthogonal.RootsSets T Φ all .maximal := by
  rintro ⟨L, -, -, hres⟩
  have h₁ := (hres _ Direct.fork_accepted_maximal).length_eq
  have h₂ := (hres _ Direct.forkZ_accepted).length_eq
  rw [Direct.fork_resolvent] at h₁
  rw [Direct.forkZ_resolvent] at h₂
  simp only [List.length_cons, List.length_nil] at h₁ h₂
  omega

/-- **⊥R fails at once**, on counts. -/
theorem direct_not_roots : ¬ Orthogonal.Roots T Φ all .maximal :=
  fun h => direct_not_rootsSets h.sets

/-! #### Staged -/

/-- The literals of `Φ` on `a` have partners, so the first stage is the same as under closure. -/
theorem first_hasPartner : EveryLiteralHasPartner Φ first := by
  intro i k a hk ha
  cases i <;> rcases k with _ | _ | _ | k <;> simp [Φ, pos, neg, const] at hk <;> subst hk <;>
    first
    | exact ⟨.y, 0, _, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
    | exact ⟨.x, 1, _, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩
    | simp [first, lit] at ha

/-- **Two classes** in the first stage, with resolvents `[p, +b]` and `[p, +b, +d]`
(`First.resolvent`). -/
def firstListing : Listing Φ first .maximal First.Cls :=
  First.listing.change (EveryLiteralHasPartner.accepted_iff first_hasPartner)

/-- The staged programme corresponds to `[−b] + [p, +b] + [p, +b, +d]`, as under closure. -/
noncomputable def staged :
    Correspondence (Staging.staged T Φ (rep Φ first .maximal)) Staged.Q all .maximal :=
  firstListing.stagedCorrespondence T First.res
    (fun k => by
      show Clause.Variant ((First.classes k).resolvent Φ) (First.res k)
      rw [First.resolvent]
      exact Clause.Variant.refl _)
    all .maximal

/-- The test linked to `[p, +b, +d]`. -/
abbrev Cz : Interaction (Unit ⊕ First.Cls) :=
  pair (.inl ()) (.inr .xz) 0 1

/-- Under structural maximality the test linked to `[p, +b, +d]` is accepted: `+d` is not
required. -/
theorem Cz_accepted : Cz.Accepted Staged.Q all .maximal :=
  ⟨pair_admissible (a := lit .neg .b) (b := lit .pos .b) rfl rfl trivial
      (lit_complementary_iff.2 ⟨by decide, rfl⟩),
    pair_solvable (a := lit .neg .b) (b := lit .pos .b) rfl rfl Term.var rfl,
    pair_complete
      (fun k _ hk _ => by
        rcases k with _ | k
        · rfl
        · simp [Staged.Q, T] at hk)
      (fun k _ hk hreq => by
        rcases k with _ | _ | _ | k <;> simp [Staged.Q, First.res, pos, const] at hk <;>
          first
          | rfl
          | (subst hk; exact absurd hreq.2 Staged.noPartner))⟩

theorem Cz_resolvent : Cz.resolvent Staged.Q = [const .p, pos .d] := by
  rw [resolvent_eq_of_ground Staged.ground]
  rfl

theorem staged_exhaustive (δ : Interaction (Unit ⊕ First.Cls))
    (h : δ.Accepted Staged.Q all .maximal) : δ.Isomorphic Staged.C ∨ δ.Isomorphic Cz := by
  rcases h.admissible.single_or_pair Staged.p (Staged.linkableAt δ) with
    ⟨i, rfl⟩ | ⟨i, j, a, b, hiso, ha, hb, -, hab⟩
  · exfalso
    rcases i with ⟨⟩ | (_ | _)
    · exact single_not_accepted (P := Staged.Q) (A := all) (c := .maximal) (k := 0)
        (a := lit .neg .b) rfl
        ⟨trivial, .inr .xy, 1, _, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩ h
    · exact single_not_accepted (P := Staged.Q) (A := all) (c := .maximal) (k := 1)
        (a := lit .pos .b) rfl
        ⟨trivial, .inl (), 0, _, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩ h
    · exact single_not_accepted (P := Staged.Q) (A := all) (c := .maximal) (k := 1)
        (a := lit .pos .b) rfl
        ⟨trivial, .inl (), 0, _, rfl, lit_complementary_iff.2 ⟨by decide, rfl⟩⟩ h
  · rcases i with ⟨⟩ | (_ | _) <;> rcases j with ⟨⟩ | (_ | _) <;>
      simp [Staged.Q, T, First.res, pos, neg, const, Staged.p] at ha hb <;> subst ha hb <;>
      simp [lit_complementary_iff] at hab
    · exact Or.inl hiso
    · exact Or.inr hiso
    · exact Or.inl (hiso.trans (pair_isomorphic_swap _ _ _ _))
    · exact Or.inr (hiso.trans (pair_isomorphic_swap _ _ _ _))

/-- The classes of the staged programme: the test linked to `[p, +b]` (`xy`) or to `[p, +b, +d]`
(`xz`). -/
def stagedClasses : First.Cls → Interaction (Unit ⊕ First.Cls)
  | .xy => Staged.C
  | .xz => Cz

/-- **Two classes**, with resolvents `[p]` (`Staged.resolvent`) and `[p, +d]` (`Cz_resolvent`). -/
def stagedListing : Listing Staged.Q all .maximal First.Cls where
  classes := stagedClasses
  accepted k := by
    cases k
    · exact accepted_maximal_of_closed Staged.accepted
    · exact Cz_accepted
  distinct k k' h := by
    cases k <;> cases k'
    all_goals first
      | rfl
      | (rcases pair_isomorphic_pair h with ⟨-, ⟨⟩⟩ | ⟨⟨⟩, -⟩)
  exhaustive δ h := by
    rcases staged_exhaustive δ h with e | e
    · exact ⟨.xy, e⟩
    · exact ⟨.xz, e⟩

/-- **⊥R fails after staging**, on sets: the staged programme has accepted interactions with
resolvents of lengths one and two, which are not variants of one clause. -/
theorem staged_not_rootsSets :
    ¬ Orthogonal.RootsSets T (Execution.resolvent Φ first .maximal) all .maximal := by
  rintro ⟨L, -, -, hres⟩
  have C : Correspondence (Sum.elim T (Execution.resolvent Φ first .maximal)) Staged.Q all
      .maximal := staged
  have hC := accepted_maximal_of_closed Staged.accepted
  have h₁ := (C.resolvent_invFun _ hC).length_eq
  have h₂ := (C.resolvent_invFun _ Cz_accepted).length_eq
  have h₁' := (hres _ (C.accepted_invFun _ hC)).length_eq
  have h₂' := (hres _ (C.accepted_invFun _ Cz_accepted)).length_eq
  rw [Staged.resolvent] at h₁
  rw [Cz_resolvent] at h₂
  simp only [List.length_cons, List.length_nil] at h₁ h₂
  omega

/-- **⊥R fails after staging**, on counts. -/
theorem staged_not_roots :
    ¬ Orthogonal.Roots T (Execution.resolvent Φ first .maximal) all .maximal :=
  fun h => staged_not_rootsSets h.sets

end Maximal

/-! ### The roots as printed

The test, `Φ` and the resolvents of the first stage have ground terms, so ⊥R with the roots as
printed (`Audit/PrintedRoots.lean`) holds or fails with ⊥R, on each side and in each reading
(`Orthogonal.printedRoots_iff_roots`, `Orthogonal.printedRootsSets_iff_rootsSets`). -/

theorem groundTerms_T : GroundTerms T :=
  groundTerms_of_subst_eq fun _ _ => rfl

theorem groundTerms_Φ : GroundTerms Φ :=
  groundTerms_of_subst_eq First.ground

/-- The clauses that staging takes from the first stage, the resolvents of its classes, have ground
terms. -/
theorem groundTerms_first (c : Completion) : GroundTerms (Execution.resolvent Φ first c) :=
  Execution.groundTerms_resolvent groundTerms_Φ first c

/-- **⊥R as printed holds when the programme is executed at once.** -/
theorem direct_printedRoots : Orthogonal.PrintedRoots T Φ all .closed :=
  (Orthogonal.printedRoots_iff_roots groundTerms_T groundTerms_Φ).mpr direct_roots

/-- **⊥R as printed fails after staging, on sets.** -/
theorem staged_not_printedRootsSets :
    ¬ Orthogonal.PrintedRootsSets T (Execution.resolvent Φ first .closed) all .closed := fun h =>
  staged_not_rootsSets
    ((Orthogonal.printedRootsSets_iff_rootsSets groundTerms_T (groundTerms_first _)).mp h)

/-- **⊥R as printed fails after staging, on counts.** -/
theorem staged_not_printedRoots :
    ¬ Orthogonal.PrintedRoots T (Execution.resolvent Φ first .closed) all .closed :=
  fun h => staged_not_printedRootsSets h.sets

/-- **⊥R as printed fails at once under structural maximality**, on sets. -/
theorem Maximal.direct_not_printedRootsSets : ¬ Orthogonal.PrintedRootsSets T Φ all .maximal :=
  fun h => Maximal.direct_not_rootsSets
    ((Orthogonal.printedRootsSets_iff_rootsSets groundTerms_T groundTerms_Φ).mp h)

/-- **⊥R as printed fails at once under structural maximality**, on counts. -/
theorem Maximal.direct_not_printedRoots : ¬ Orthogonal.PrintedRoots T Φ all .maximal :=
  fun h => Maximal.direct_not_printedRootsSets h.sets

/-- **⊥R as printed fails after staging under structural maximality**, on sets. -/
theorem Maximal.staged_not_printedRootsSets :
    ¬ Orthogonal.PrintedRootsSets T (Execution.resolvent Φ first .maximal) all .maximal :=
  fun h => Maximal.staged_not_rootsSets
    ((Orthogonal.printedRootsSets_iff_rootsSets groundTerms_T (groundTerms_first _)).mp h)

/-- **⊥R as printed fails after staging under structural maximality**, on counts. -/
theorem Maximal.staged_not_printedRoots :
    ¬ Orthogonal.PrintedRoots T (Execution.resolvent Φ first .maximal) all .maximal :=
  fun h => Maximal.staged_not_printedRootsSets h.sets

end RootsStaging

end Examples

end TranscendentalSyntax
