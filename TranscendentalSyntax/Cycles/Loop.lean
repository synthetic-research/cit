import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntax.Execution.Rigidity

/-!
# The loop

The programme `Φ b` has the one clause `[+b(X), −b(X)]`, with the symbol `b` selected.

* **The loop** (`loop`): one instance of the clause, its `+b(X)` linked to its `−b(X)`. It is
  accepted for every completion (`loop_accepted`), and its link is not a bridge
  (`loop_not_isBridge`).
* **Infinitely many classes** (`not_finiteClasses`): for every completion, no list of interactions
  represents every class, by the covers of the loop (`Execution.not_finiteClasses_of_not_isBridge`).
* **One resolvent.** For closure and for structural maximality every literal of the programme is
  required (`requires`), so every accepted interaction links every occurrence
  (`unlinked_eq_nil`) and has the resolvent `[]` (`resolvent_eq_nil`). So every class has the
  resolvent `[]` (`execution_resolvent_eq_nil`, `execution_resolvent_variant`), and there is a
  class (`nonempty_execution`).
* **The covers are the cycles** (`cover_loop`): the cover of degree `n` of the loop is the cycle
  `cycle n`, in which instance `c`'s `+b(X)` is linked to instance `(c + 1) % n`'s `−b(X)`. For
  `n ≥ 1` the cycles are accepted for every completion (`cycle_accepted`), and cycles of
  different lengths are not isomorphic (`cycle_not_isomorphic`).
* **The automorphisms of a cycle are its rotations.** The rotation by `k` (`rotation n k`) adds
  `k` to every instance modulo `n`. Every automorphism of `cycle n` is, on instances, the rotation
  by the image of instance `0` (`eq_rotation`): an isomorphism keeps positions, so it sends the
  link from `c` to `c + 1` to a link from the image of `c` to the image of `c + 1`, never to one
  in the other direction (`toFun_next`). Composing the rotations by `k` and `k'` gives the
  rotation by `k + k'` (`rotation_trans`), rotations by different `k < n` differ
  (`rotation_inj`), and the rotation by `k` is the rotation by one composed `k` times
  (`rotationPow_toFun`). So the automorphisms of `cycle n`, as maps of instances, are the `n`
  powers of the rotation by one (`aut_cyclic`), added modulo `n`: the cyclic group of order `n`.
* For `n ≥ 2` the rotation by one moves instance `0`, so by rigidity (the paper's Lemma 4.11,
  `Interaction.Iso.toFun_eq_self_of_isTree`) `cycle n` is not a tree (`cycle_not_isTree`).

Under `Completion.all` nothing is required, and nothing is claimed here about resolvents.

Sources. The paper's Remark 2.15 (`rem:finite`, item F9): "the star [+b(X), −b(X)] has infinitely
many classes, its cyclic covers, and the single entry [ ]". Here the classes are infinitely many
for every completion, and the resolvent of every class is `[]` for closure and for structural
maximality; that every class is a cycle is not proved. The paper's Example 3.6 (`ex:symmetry`,
item F13), on `Ψ = [+b, −b, +e]`: "The classes of Ψ are the directed cycles C_k of k ≥ 1 copies,
each +b linked to the next copy's −b; their automorphism groups are the rotation groups ℤ/k".
Item F13 states this for the covers of the loop `[+b(X), −b(X)]`, as here; the literal `+e` and
the counts of the example are not formalised here. The old library proves these as
`CyclicCoversExamples.loop_not_finiteClasses`, `CyclicCoversExamples.loop_singleEntry` and
`WitnessSymmetry.loopCoverAutCyclic_holds`.
-/

namespace TranscendentalSyntax

namespace Examples

namespace Loop

open Interaction

universe v

variable {Symbol : Type v}

/-! ## The programme and the loop -/

/-- The clause `[+b(X), −b(X)]`. -/
def clause (b : Symbol) : Clause Symbol :=
  [.literal ⟨.pos, b, .var 0⟩, .literal ⟨.neg, b, .var 0⟩]

/-- The programme with the one clause `[+b(X), −b(X)]`. -/
def Φ (b : Symbol) : Unit → Clause Symbol :=
  fun _ => clause b

/-- The link from `+b(X)` to `−b(X)` in instance `0`. -/
def loopLink : Link :=
  (⟨0, 0⟩, ⟨0, 1⟩)

/-- **The loop**: one instance of the clause, its `+b(X)` linked to its `−b(X)`. -/
def loop : Interaction Unit :=
  ⟨[()], [loopLink]⟩

variable {b : Symbol} {A : Symbol → Prop}

/-- **The literals of the programme**: `+b(X)` at position `0` and `−b(X)` at position `1`. -/
theorem literal_cases {δ : Interaction Unit} {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal (Φ b) o = some a) :
    o.inst < δ.instances.length ∧
      ((o.pos = 0 ∧ a = ⟨.pos, b, .var 0⟩) ∨ (o.pos = 1 ∧ a = ⟨.neg, b, .var 0⟩)) := by
  refine ⟨inst_lt_of_literal_eq_some h, ?_⟩
  obtain ⟨i, -, hx⟩ := item_eq_some.1 (Interaction.literal_eq_some.1 h)
  rcases o with ⟨n, p⟩
  match p, hx with
  | 0, hx =>
    simp only [Φ, clause, List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at hx
    exact Or.inl ⟨rfl, hx.symm⟩
  | 1, hx =>
    simp only [Φ, clause, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Item.literal.injEq] at hx
    exact Or.inr ⟨rfl, hx.symm⟩
  | p + 2, hx =>
    simp [Φ, clause] at hx

/-- **Every item of the programme is a literal.** -/
theorem literal_of_item {δ : Interaction Unit} {o : Occurrence} {x : Item Symbol}
    (h : δ.item (Φ b) o = some x) : ∃ a, δ.literal (Φ b) o = some a := by
  obtain ⟨i, -, hx⟩ := item_eq_some.1 h
  have hmem := List.mem_of_getElem? hx
  simp only [Φ, clause, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨_, Interaction.literal_eq_some.2 h⟩
  · exact ⟨_, Interaction.literal_eq_some.2 h⟩

/-- `+b(X)` and `−b(X)` are complementary. -/
theorem complementary : (⟨.pos, b, .var 0⟩ : Literal Symbol).Complementary ⟨.neg, b, .var 0⟩ :=
  ⟨(fun h => nomatch h), rfl, Term.var, Term.var, rfl⟩

/-- **Closure and structural maximality require every literal of the programme**: its symbol is
`b`, and each of `+b(X)` and `−b(X)` is complementary to the other. -/
theorem requires (hb : A b) {c : Completion} (hc : c ≠ .all) {a : Literal Symbol}
    (ha : a = ⟨.pos, b, .var 0⟩ ∨ a = ⟨.neg, b, .var 0⟩) : c.Requires (Φ b) A a := by
  have hsym : a.symbol = b := by rcases ha with rfl | rfl <;> rfl
  have hpartner : HasPartner (Φ b) a := by
    rcases ha with rfl | rfl
    · exact ⟨(), 1, _, rfl, complementary⟩
    · exact ⟨(), 0, _, rfl, complementary.symm⟩
  match c, hc with
  | .closed, _ => exact hsym ▸ hb
  | .maximal, _ => exact ⟨hsym ▸ hb, hpartner⟩

theorem loop_connected : ∀ n < loop.instances.length, loop.Reaches 0 n := by
  intro n hn
  have hn0 : n = 0 := by
    simp only [loop, List.length_singleton] at hn
    omega
  subst hn0
  exact .refl 0

theorem loop_admissible (hb : A b) : loop.Admissible (Φ b) A where
  nonempty := List.cons_ne_nil _ _
  complementary := by
    intro l hl
    simp only [loop, List.mem_singleton] at hl
    subst hl
    exact ⟨_, _, rfl, rfl, hb, complementary⟩
  disjoint := by decide
  connected := loop_connected

theorem loop_solvable : loop.Solvable (Φ b) := by
  refine ⟨Term.var, fun e he => ?_⟩
  have h : loop.equations (Φ b) = [(.var (slot 0 0), .var (slot 0 0))] := rfl
  rw [h, List.mem_singleton] at he
  subst he
  rfl

/-- The loop links both occurrences of its instance, so it is complete for every completion. -/
theorem loop_complete (c : Completion) : loop.Complete (Φ b) A c := by
  intro o a ho _
  obtain ⟨hlt, hcases⟩ := literal_cases ho
  rcases o with ⟨n, p⟩
  have hn : n = 0 := by
    simp only [loop, List.length_singleton] at hlt
    omega
  subst hn
  rcases hcases with ⟨hp, -⟩ | ⟨hp, -⟩
  · subst hp
    decide
  · subst hp
    decide

/-- **The loop is accepted**, for every completion. -/
theorem loop_accepted (hb : A b) (c : Completion) : loop.Accepted (Φ b) A c :=
  ⟨loop_admissible hb, loop_solvable, loop_complete c⟩

/-- **The link of the loop is not a bridge**: its two ends are in one instance. -/
theorem loop_not_isBridge : ¬ loop.IsBridge loopLink :=
  not_isBridge_of_loop loop_connected rfl

/-! ## Infinitely many classes, one resolvent -/

/-- **Infinitely many classes** (the paper's Remark 2.15, `rem:finite`): for every completion, no
list of interactions represents every class of the programme. -/
theorem not_finiteClasses (hb : A b) (c : Completion) : ¬ Execution.FiniteClasses (Φ b) A c :=
  Execution.not_finiteClasses_of_not_isBridge (loop_accepted hb c) (List.mem_singleton_self _)
    loop_not_isBridge

/-- **For closure and structural maximality, an accepted interaction links every occurrence.** -/
theorem unlinked_eq_nil (hb : A b) {c : Completion} (hc : c ≠ .all) {δ : Interaction Unit}
    (h : δ.Accepted (Φ b) A c) : δ.unlinked (Φ b) = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun o ho => ?_
  obtain ⟨hocc, hend⟩ := mem_unlinked.1 ho
  obtain ⟨x, hx⟩ := mem_occurrences_iff.1 hocc
  obtain ⟨a, ha⟩ := literal_of_item hx
  have hcases := (literal_cases ha).2
  exact hend (h.complete o a ha (requires hb hc (by
    rcases hcases with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl)))

/-- **For closure and structural maximality, an accepted interaction has the resolvent `[]`.** -/
theorem resolvent_eq_nil [DecidableEq Symbol] (hb : A b) {c : Completion} (hc : c ≠ .all)
    {δ : Interaction Unit} (h : δ.Accepted (Φ b) A c) : δ.resolvent (Φ b) = [] := by
  simp only [resolvent, resolventWith, unlinked_eq_nil hb hc h, List.filterMap_nil]

/-- **Every class has the resolvent `[]`** (the paper's Remark 2.15, `rem:finite`), for closure and
for structural maximality. -/
theorem execution_resolvent_eq_nil [DecidableEq Symbol] (hb : A b) {c : Completion}
    (hc : c ≠ .all) (κ : Execution (Φ b) A c) : Execution.resolvent (Φ b) A c κ = [] :=
  resolvent_eq_nil hb hc (Execution.rep_accepted _ _ _ κ)

/-- **Every class has a resolvent that is a variant of `[]`.** -/
theorem execution_resolvent_variant [DecidableEq Symbol] (hb : A b) {c : Completion}
    (hc : c ≠ .all) (κ : Execution (Φ b) A c) :
    Clause.Variant (Execution.resolvent (Φ b) A c κ) [] := by
  rw [execution_resolvent_eq_nil hb hc κ]
  exact Clause.Variant.refl _

/-- **There is a class**: the class of the loop. -/
theorem nonempty_execution (hb : A b) (c : Completion) : Nonempty (Execution (Φ b) A c) :=
  ⟨Execution.mk _ _ _ loop (loop_accepted hb c)⟩

/-! ## The covers of the loop are the cycles -/

/-- **The cycle of length `n`**: `n` instances, instance `c`'s `+b(X)` linked to instance
`(c + 1) % n`'s `−b(X)`. -/
def cycle (n : Nat) : Interaction Unit :=
  ⟨List.replicate n (), (List.range n).map fun c => (⟨c, 0⟩, ⟨(c + 1) % n, 1⟩)⟩

@[simp] theorem cycle_length (n : Nat) : (cycle n).instances.length = n :=
  List.length_replicate

/-- **The cover of degree `n` of the loop is the cycle of length `n`.** -/
theorem cover_loop (n : Nat) : loop.cover loopLink n = cycle n := by
  have hlinks : (loop.cover loopLink n).links = (cycle n).links := by
    simp only [cover, cycle, loop, loopLink, coverLink, arrival_self, List.length_singleton,
      Occurrence.relabel, Nat.one_mul, Nat.add_zero, List.map_cons, List.map_nil]
    exact List.map_eq_flatMap.symm
  have hinst : (loop.cover loopLink n).instances = (cycle n).instances := by
    refine List.eq_replicate_iff.2 ⟨?_, fun _ _ => rfl⟩
    rw [cover_length]
    simp [loop]
  cases h : loop.cover loopLink n
  rw [h] at hlinks hinst
  simp only [cycle, Interaction.mk.injEq] at hlinks hinst ⊢
  exact ⟨hinst, hlinks⟩

/-- **The cycles are accepted**, for every completion. -/
theorem cycle_accepted (hb : A b) (c : Completion) {n : Nat} (hn : 0 < n) :
    (cycle n).Accepted (Φ b) A c := by
  rw [← cover_loop n]
  exact (loop_accepted hb c).cover (List.mem_singleton_self _) loop_not_isBridge hn

/-- **Cycles of different lengths are not isomorphic.** -/
theorem cycle_not_isomorphic {n n' : Nat} (hne : n ≠ n') : ¬ Isomorphic (cycle n) (cycle n') := by
  rw [← cover_loop n, ← cover_loop n']
  exact cover_not_isomorphic (by simp [loop]) hne

/-! ## The automorphisms of a cycle -/

private theorem add_mod_cancel {n m k : Nat} (hm : m < n) :
    (m + k + (n - k % n)) % n = m := by
  have hn : 0 < n := by omega
  have h1 := Nat.div_add_mod k n
  have h2 := Nat.mod_lt k hn
  rw [show m + k + (n - k % n) = m + n + n * (k / n) by omega, Nat.add_mul_mod_self_left,
    Nat.add_mod_right, Nat.mod_eq_of_lt hm]

/-- Adding `j` modulo `n` to every instance sends each link of the cycle to a link. -/
theorem shift_mem (n j : Nat) {l : Link} (hl : l ∈ (cycle n).links) :
    (l.1.relabel (fun m => (m + j) % n), l.2.relabel (fun m => (m + j) % n)) ∈
      (cycle n).links := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
  have hn : 0 < n := by
    have := List.mem_range.1 hc
    omega
  refine List.mem_map.2 ⟨(c + j) % n, List.mem_range.2 (Nat.mod_lt _ hn), ?_⟩
  simp only [Occurrence.relabel, Nat.mod_add_mod]
  rw [Nat.add_right_comm]

/-- **The rotation by `k`** of the cycle of length `n`: it adds `k` to every instance, modulo
`n`. -/
def rotation (n k : Nat) : Iso (cycle n) (cycle n) where
  toFun m := (m + k) % n
  invFun m := (m + (n - k % n)) % n
  toFun_lt m hm := by
    rw [cycle_length] at hm ⊢
    exact Nat.mod_lt _ (by omega)
  invFun_lt m hm := by
    rw [cycle_length] at hm ⊢
    exact Nat.mod_lt _ (by omega)
  left_inv m hm := by
    rw [cycle_length] at hm
    rw [Nat.mod_add_mod]
    exact add_mod_cancel hm
  right_inv m hm := by
    rw [cycle_length] at hm
    rw [Nat.mod_add_mod, Nat.add_right_comm]
    exact add_mod_cancel hm
  label m hm := by
    rw [cycle_length] at hm
    simp only [cycle, List.getElem?_replicate, hm, Nat.mod_lt _ (show 0 < n by omega),
      ↓reduceIte]
  links_fwd _ hl := Or.inl (shift_mem n k hl)
  links_bwd _ hl := Or.inl (shift_mem n (n - k % n) hl)

theorem rotation_toFun (n k m : Nat) : (rotation n k).toFun m = (m + k) % n := rfl

/-- **An automorphism of a cycle sends the next instance to the next instance**: it keeps
positions, so it sends the link from `c` to `(c + 1) % n` to a link from the image of `c`. -/
theorem toFun_next {n : Nat} (e : Iso (cycle n) (cycle n)) {c : Nat} (hc : c < n) :
    e.toFun ((c + 1) % n) = (e.toFun c + 1) % n := by
  have hl : ((⟨c, 0⟩ : Occurrence), (⟨(c + 1) % n, 1⟩ : Occurrence)) ∈ (cycle n).links :=
    List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩
  rcases e.links_fwd _ hl with h | h
  · obtain ⟨c', -, h'⟩ := List.mem_map.1 h
    simp only [Occurrence.relabel, Prod.mk.injEq, Occurrence.mk.injEq, and_true] at h'
    rw [← h'.2, h'.1]
  · obtain ⟨c', -, h'⟩ := List.mem_map.1 h
    simp only [Occurrence.relabel, Prod.mk.injEq, Occurrence.mk.injEq] at h'
    exact absurd h'.1.2 (by decide)

/-- **Every automorphism of a cycle is a rotation**: on instances, it is the rotation by the image
of instance `0`. -/
theorem eq_rotation {n : Nat} (e : Iso (cycle n) (cycle n)) :
    ∀ m < n, e.toFun m = (rotation n (e.toFun 0)).toFun m := by
  intro m
  induction m with
  | zero =>
    intro hn
    have h0 : e.toFun 0 < n := by simpa using e.toFun_lt 0 (by simpa using hn)
    rw [rotation_toFun, Nat.zero_add, Nat.mod_eq_of_lt h0]
  | succ m ih =>
    intro hm
    have h := toFun_next e (c := m) (by omega)
    rw [Nat.mod_eq_of_lt hm] at h
    rw [h, ih (by omega), rotation_toFun, rotation_toFun, Nat.mod_add_mod, Nat.add_right_comm]

/-- **Composing rotations adds them**: the rotation by `k` followed by the rotation by `k'` is the
rotation by `k + k'`. -/
theorem rotation_trans (n k k' m : Nat) :
    ((rotation n k).trans (rotation n k')).toFun m = (rotation n (k + k')).toFun m := by
  show ((m + k) % n + k') % n = (m + (k + k')) % n
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- **Rotations by different `k < n` are different**: they move instance `0` to different
instances. -/
theorem rotation_inj {n k k' : Nat} (hk : k < n) (hk' : k' < n)
    (h : ∀ m < n, (rotation n k).toFun m = (rotation n k').toFun m) : k = k' := by
  have h0 := h 0 (by omega)
  rwa [rotation_toFun, rotation_toFun, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt hk'] at h0

/-- The rotation by one composed `k` times. -/
def rotationPow (n : Nat) : Nat → Iso (cycle n) (cycle n)
  | 0 => Iso.refl _
  | k + 1 => (rotationPow n k).trans (rotation n 1)

/-- **The rotation by one composed `k` times is the rotation by `k`.** -/
theorem rotationPow_toFun {n m : Nat} (hm : m < n) (k : Nat) :
    (rotationPow n k).toFun m = (rotation n k).toFun m := by
  induction k with
  | zero =>
    show m = (m + 0) % n
    rw [Nat.add_zero, Nat.mod_eq_of_lt hm]
  | succ k ih =>
    show (rotation n 1).toFun ((rotationPow n k).toFun m) = (rotation n (k + 1)).toFun m
    rw [ih, rotation_toFun, rotation_toFun, rotation_toFun, Nat.mod_add_mod, Nat.add_assoc]

/-- **The automorphisms of a cycle are cyclic** (the paper's Example 3.6, `ex:symmetry`): on
instances, every automorphism of the cycle of length `n ≥ 1` is the rotation by one composed `k`
times, for some `k < n`. -/
theorem aut_cyclic {n : Nat} (hn : 0 < n) (e : Iso (cycle n) (cycle n)) :
    ∃ k < n, ∀ m < n, e.toFun m = (rotationPow n k).toFun m := by
  refine ⟨e.toFun 0, by simpa using e.toFun_lt 0 (by simpa using hn), fun m hm => ?_⟩
  rw [eq_rotation e m hm, rotationPow_toFun hm]

/-- **A cycle of length `n ≥ 2` is not a tree**: the rotation by one moves instance `0`, and an
automorphism of an admissible tree moves no instance (the paper's Lemma 4.11, `lem:rigidity`). -/
theorem cycle_not_isTree {n : Nat} (hn : 2 ≤ n) : ¬ (cycle n).IsTree := fun ht => by
  have hδ :=
    (cycle_accepted (b := ()) (A := fun _ => True) (n := n) trivial .all (by omega)).admissible
  have h := Iso.toFun_eq_self_of_isTree hδ ht (rotation n 1) 0 (by simp; omega)
  rw [rotation_toFun, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h
  exact absurd h (by decide)

end Loop

end Examples

end TranscendentalSyntax
