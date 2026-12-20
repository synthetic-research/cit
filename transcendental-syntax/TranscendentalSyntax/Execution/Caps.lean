import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Execution.Trees
import TranscendentalSyntax.Interactions.FreshEnds

/-!
# A clause capped at its literals

Take an instance of a clause `e` and, at each position `q` of a literal of `e`, link that literal
to an instance of a clause `cap q` that is one complementary literal (`capped`: instance `0` is
`e`, instance `k + 1` the cap of its `k`-th literal). When every literal of `e` has a variable as
its argument, which occurs in the argument of no other literal of `e`, this interaction is
accepted, on any symbols that hold the literals of `e` and for every completion
(`capped_accepted`): it is connected through instance `0`, no occurrence is in two links
(`capped_endpoints_nodup`), every literal is linked (`capped_mem_endpoints`), and each equation
binds the variable of a literal of `e` (`Interaction.solvable_of_freshEnds`). Its equations join
the arguments of the literals of `e`, renamed by instance `0`, to those of the caps
(`mem_equations_capped`), and its resolvent is made of the terms of `e`, renamed by instance
`0`, with the unifier applied (`mem_resolvent_capped`).

The partner of a linked literal (`exists_linked_literal`): in an admissible interaction, the
other end of the link at an occurrence of a literal holds a literal at the same symbol with the
other sign.

The capped clause is the interaction of step (e) of the proof of the theorem "Tight types at
F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6: "an instance of `E` with an
instance of `aux^i` at each of its literals is complete, connected and solvable, as the arguments
of `E` are variables". No source states it separately.

Core declarations used: `Interaction.solvable_of_freshEnds` (from `FreshEnds`);
`Interaction.endpoints_nodup_iff` (from `Trees`); `Interaction.Accepted`,
`Interaction.Admissible`, `Interaction.Complete` (from `Completion`); `Interaction.mem_equations`,
`Interaction.argument_eq_some`, `Interaction.literal_eq_some`, `Interaction.item_eq_some`,
`Interaction.mem_endpoints`, `Interaction.mem_unlinked`, `Interaction.Reaches.single`,
`Literal.Complementary`, `Sign.ne_iff_eq_flip`, `Term.subst_id`, `Item.literal?`.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

open FiniteUnification

variable {ι : Type u} {Symbol : Type v}

/-! ## The positions of the literals of a list -/

/-- The positions of the literals of a list, in order. -/
def literalPositions (L : Clause Symbol) : List Nat :=
  (List.range L.length).filter fun q => (L[q]?.bind Item.literal?).isSome

theorem mem_literalPositions {L : Clause Symbol} {q : Nat} :
    q ∈ literalPositions L ↔ ∃ a, L[q]? = some (.literal a) := by
  unfold literalPositions
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨-, h⟩
    cases hq : L[q]? with
    | none => rw [hq] at h; simp at h
    | some x =>
      rw [hq] at h
      cases x with
      | term t => simp [Item.literal?] at h
      | literal a => exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 ha
    refine ⟨hlt, ?_⟩
    rw [ha]
    rfl

theorem literalPositions_nodup (L : Clause Symbol) : (literalPositions L).Nodup :=
  List.nodup_range.filter _

/-! ## The capped clause -/

/-- **A clause capped at its literals**: instance `0` is an instance of `e`; the `k`-th literal of
its clause, at the position `q`, is linked to position `0` of instance `k + 1`, an instance of
`cap q`. -/
def capped (P : ι → Clause Symbol) (e : ι) (cap : Nat → ι) : Interaction ι where
  instances := e :: (literalPositions (P e)).map cap
  links := (List.range (literalPositions (P e)).length).map fun k =>
    (⟨0, (literalPositions (P e)).getD k 0⟩, ⟨k + 1, 0⟩)

variable {P : ι → Clause Symbol} {e : ι} {cap : Nat → ι}

private theorem getD_eq_getElem {L : List Nat} {k : Nat} (hk : k < L.length) :
    L.getD k 0 = L[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem capped_getElem?_zero : (capped P e cap).instances[0]? = some e := rfl

theorem capped_getElem?_succ {k : Nat} {i : ι} :
    (capped P e cap).instances[k + 1]? = some i ↔
      ∃ q, (literalPositions (P e))[k]? = some q ∧ cap q = i := by
  simp [capped, List.getElem?_map]

theorem mem_capped_links {l : Link} :
    l ∈ (capped P e cap).links ↔ ∃ k < (literalPositions (P e)).length,
      l = (⟨0, (literalPositions (P e)).getD k 0⟩, ⟨k + 1, 0⟩) := by
  simp only [capped, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

theorem mem_capped_instances {i : ι} (hi : i ∈ (capped P e cap).instances) :
    i = e ∨ ∃ q ∈ literalPositions (P e), i = cap q := by
  rcases List.mem_cons.1 hi with h | h
  · exact Or.inl h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨q, hq, rfl⟩

/-- **No occurrence of the capped clause is in two links.** -/
theorem capped_endpoints_nodup : (capped P e cap).endpoints.Nodup := by
  rw [endpoints_nodup_iff]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_capped_links.1 hl
    intro h
    have := congrArg Occurrence.inst h
    simp at this
  · simp only [capped]
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range).imp_of_mem fun {k k'} hk hk' hlt => ?_
    rw [List.mem_range] at hk hk'
    have hne : (literalPositions (P e)).getD k 0 ≠ (literalPositions (P e)).getD k' 0 := by
      intro h
      have := (List.Nodup.getD_inj hk hk' (literalPositions_nodup (P e))).1 h
      omega
    refine ⟨fun h => hne (congrArg Occurrence.pos h), fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := congrArg Occurrence.inst h
      simp at this
    · have := congrArg Occurrence.inst h
      simp at this
    · have := congrArg Occurrence.inst h
      simp at this
      omega

/-- The literal at an occurrence of instance `k + 1` is the literal of its cap, at position `0`. -/
theorem capped_literal_succ
    (hcap : ∀ (q : Nat) (a : Literal Symbol), (P e)[q]? = some (.literal a) →
      ∃ b : Literal Symbol, P (cap q) = [.literal b] ∧ a.sign ≠ b.sign ∧ a.symbol = b.symbol)
    {k p : Nat} {a : Literal Symbol}
    (h : (capped P e cap).item P ⟨k + 1, p⟩ = some (.literal a)) :
    p = 0 ∧ ∃ q b, (literalPositions (P e))[k]? = some q ∧ P (cap q) = [.literal b] ∧ a = b := by
  obtain ⟨i, hi, hq⟩ := item_eq_some.1 h
  obtain ⟨q, hkq, rfl⟩ := capped_getElem?_succ.1 hi
  obtain ⟨a', ha'⟩ := mem_literalPositions.1 (List.mem_of_getElem? hkq)
  obtain ⟨b, hb, -, -⟩ := hcap q a' ha'
  rw [hb] at hq
  cases p with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at hq
    exact ⟨rfl, q, b, hkq, hb, hq.symm⟩
  | succ p => simp at hq

/-- **Every literal of the capped clause is linked.** -/
theorem capped_mem_endpoints
    (hcap : ∀ (q : Nat) (a : Literal Symbol), (P e)[q]? = some (.literal a) →
      ∃ b : Literal Symbol, P (cap q) = [.literal b] ∧ a.sign ≠ b.sign ∧ a.symbol = b.symbol)
    {o : Occurrence} {a : Literal Symbol} (ho : (capped P e cap).literal P o = some a) :
    o ∈ (capped P e cap).endpoints := by
  have hitem := literal_eq_some.1 ho
  obtain ⟨i, hi, hq⟩ := item_eq_some.1 hitem
  rcases o with ⟨n, p⟩
  cases n with
  | zero =>
    rw [capped_getElem?_zero, Option.some.injEq] at hi
    subst hi
    obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem (mem_literalPositions.2 ⟨a, hq⟩)
    refine mem_endpoints.2 ⟨_, mem_capped_links.2 ⟨k, hk, rfl⟩, Or.inl ?_⟩
    rw [getD_eq_getElem hk, hkp]
  | succ k =>
    obtain ⟨rfl, q, b, hkq, -, -⟩ := capped_literal_succ hcap hitem
    have hk : k < (literalPositions (P e)).length := (List.getElem?_eq_some_iff.1 hkq).1
    exact mem_endpoints.2 ⟨_, mem_capped_links.2 ⟨k, hk, rfl⟩, Or.inr rfl⟩

/-- **A clause capped at its literals is accepted**, when the arguments of its literals are
variables that each occur at no other literal of it, each cap is one literal complementary to
the literal it caps, and the symbols `A` hold the literals of the clause. -/
theorem capped_accepted {A : Symbol → Prop} (c : Completion)
    (hfresh : ∀ (q : Nat) (a : Literal Symbol), (P e)[q]? = some (.literal a) → ∃ x, a.arg = .var x ∧
      ∀ (q' : Nat) (b : Literal Symbol), (P e)[q']? = some (.literal b) → q' ≠ q →
        Term.Absent x b.arg)
    (hcap : ∀ (q : Nat) (a : Literal Symbol), (P e)[q]? = some (.literal a) →
      ∃ b : Literal Symbol, P (cap q) = [.literal b] ∧ a.sign ≠ b.sign ∧ a.symbol = b.symbol)
    (hA : ∀ (q : Nat) (a : Literal Symbol), (P e)[q]? = some (.literal a) → A a.symbol) :
    (capped P e cap).Accepted P A c where
  admissible :=
    { nonempty := List.cons_ne_nil _ _
      complementary := fun l hl => by
        obtain ⟨k, hk, rfl⟩ := mem_capped_links.1 hl
        have hq : (literalPositions (P e)).getD k 0 ∈ literalPositions (P e) := by
          rw [getD_eq_getElem hk]
          exact List.getElem_mem hk
        obtain ⟨a, ha⟩ := mem_literalPositions.1 hq
        obtain ⟨b, hb, hsign, hsym⟩ := hcap _ a ha
        obtain ⟨x, hx, -⟩ := hfresh _ a ha
        have hkq : (literalPositions (P e))[k]? = some ((literalPositions (P e)).getD k 0) := by
          rw [getD_eq_getElem hk]
          exact List.getElem?_eq_getElem hk
        refine ⟨a, b, ?_, ?_, hA _ a ha, hsign, hsym, fun _ => b.arg, Term.var, ?_⟩
        · exact literal_eq_some.2 (item_eq_some.2 ⟨e, rfl, ha⟩)
        · refine literal_eq_some.2 (item_eq_some.2 ⟨cap ((literalPositions (P e)).getD k 0),
            capped_getElem?_succ.2 ⟨_, hkq, rfl⟩, ?_⟩)
          rw [hb]
          rfl
        · rw [hx, Term.subst_id]
          rfl
      disjoint := capped_endpoints_nodup
      connected := fun n hn => by
        cases n with
        | zero => exact .refl 0
        | succ k =>
          have hk : k < (literalPositions (P e)).length := by
            simp only [capped, List.length_cons, List.length_map] at hn
            omega
          exact Reaches.single ⟨_, mem_capped_links.2 ⟨k, hk, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ }
  solvable := solvable_of_freshEnds (fun n => n = 0) capped_endpoints_nodup
    (fun l hl => by
      obtain ⟨k, -, rfl⟩ := mem_capped_links.1 hl
      exact Or.inl ⟨rfl, Nat.succ_ne_zero k⟩)
    (fun n hn i hi => by
      subst hn
      rw [capped_getElem?_zero, Option.some.injEq] at hi
      subst hi
      exact hfresh)
  complete := fun _ _ ho _ => capped_mem_endpoints hcap ho

/-- **The equations of the capped clause** join the argument of a literal of the clause, renamed
by instance `0`, to the argument of its cap, renamed by its instance. -/
theorem mem_equations_capped
    (hcap : ∀ (q : Nat) (a : Literal Symbol), (P e)[q]? = some (.literal a) →
      ∃ b : Literal Symbol, P (cap q) = [.literal b] ∧ a.sign ≠ b.sign ∧ a.symbol = b.symbol)
    {E : Equation Symbol} (hE : E ∈ (capped P e cap).equations P) :
    ∃ (q k : Nat) (a b : Literal Symbol), (P e)[q]? = some (.literal a) ∧
      P (cap q) = [.literal b] ∧ E = (a.arg.rename (slot 0), b.arg.rename (slot (k + 1))) := by
  obtain ⟨l, hl, h1, h2⟩ := mem_equations.1 hE
  obtain ⟨k, hk, rfl⟩ := mem_capped_links.1 hl
  obtain ⟨a, ha, ha1⟩ := argument_eq_some.1 h1
  obtain ⟨b, hb, hb2⟩ := argument_eq_some.1 h2
  obtain ⟨i, hi, hq⟩ := item_eq_some.1 (literal_eq_some.1 ha)
  rw [capped_getElem?_zero, Option.some.injEq] at hi
  subst hi
  obtain ⟨-, q, b', hkq, hb', rfl⟩ := capped_literal_succ hcap (literal_eq_some.1 hb)
  have hq' : (literalPositions (P e)).getD k 0 = q := by
    rw [getD_eq_getElem hk]
    exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hkq)
  refine ⟨q, k, a, b, ?_, hb', ?_⟩
  · rw [← hq']
    exact hq
  · exact Prod.ext ha1.symm hb2.symm

/-- **The resolvent of the capped clause** is made of its terms, renamed by instance `0`, with
the unifier applied. -/
theorem mem_resolvent_capped [DecidableEq Symbol]
    (hcap : ∀ (q : Nat) (a : Literal Symbol), (P e)[q]? = some (.literal a) →
      ∃ b : Literal Symbol, P (cap q) = [.literal b] ∧ a.sign ≠ b.sign ∧ a.symbol = b.symbol)
    {x : Item Symbol} (hx : x ∈ (capped P e cap).resolvent P) :
    ∃ t, Item.term t ∈ P e ∧
      x = .term ((t.rename (slot 0)).subst (((capped P e cap).unifier P).getD Term.var)) := by
  unfold resolvent resolventWith at hx
  obtain ⟨o, ho, hox⟩ := List.mem_filterMap.1 hx
  obtain ⟨-, hend⟩ := mem_unlinked.1 ho
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hox
  cases y with
  | literal a =>
    exact absurd (capped_mem_endpoints hcap (literal_eq_some.2 hy)) hend
  | term t =>
    obtain ⟨i, hi, hq⟩ := item_eq_some.1 hy
    rcases o with ⟨n, p⟩
    cases n with
    | zero =>
      rw [capped_getElem?_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨t, List.mem_of_getElem? hq, rfl⟩
    | succ k =>
      obtain ⟨q, hkq, rfl⟩ := capped_getElem?_succ.1 hi
      obtain ⟨a', ha'⟩ := mem_literalPositions.1 (List.mem_of_getElem? hkq)
      obtain ⟨b, hb, -, -⟩ := hcap q a' ha'
      rw [hb] at hq
      cases p with
      | zero => simp at hq
      | succ p => simp at hq

/-! ## The partner of a linked literal -/

/-- **The partner of a linked literal**: in an admissible interaction, the other end of the link
at an occurrence of a literal holds a literal at the same symbol with the other sign. -/
theorem exists_linked_literal {A : Symbol → Prop} {δ : Interaction ι} (hδ : δ.Admissible P A)
    {o : Occurrence} (ho : o ∈ δ.endpoints) {x : Literal Symbol} (hx : δ.literal P o = some x) :
    ∃ (o' : Occurrence) (y : Literal Symbol), δ.Linked o o' ∧ δ.literal P o' = some y ∧
      y.symbol = x.symbol ∧ y.sign = x.sign.flip := by
  obtain ⟨l, hl, hol⟩ := mem_endpoints.1 ho
  obtain ⟨a, b, ha, hb, -, hsign, hsym, -⟩ := hδ.complementary l hl
  rcases hol with rfl | rfl
  · rw [hx, Option.some.injEq] at ha
    subst ha
    exact ⟨l.2, b, Or.inl hl, hb, hsym.symm, Sign.ne_iff_eq_flip.1 hsign⟩
  · rw [hx, Option.some.injEq] at hb
    subst hb
    exact ⟨l.1, a, Or.inr hl, ha, hsym, Sign.ne_iff_eq_flip.1 (Ne.symm hsign)⟩

end Interaction

end TranscendentalSyntax
