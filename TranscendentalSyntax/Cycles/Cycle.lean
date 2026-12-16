import TranscendentalSyntax.Execution.Covers

/-!
# Cycles

The cycle of `n` instances of a clause `i₀` (`cycleAt i₀ n`) links position `0` of instance `c` to
position `1` of instance `(c + 1) % n`. For `i₀ = ()` it is, by definition, the cycle
`Examples.Loop.cycle n` of the loop example.

* **The cycles are the covers of the loop** (`cover_loopAt`): the cover of degree `n` of the loop
  `loopAt i₀`, one instance with its position `0` linked to its position `1`, is `cycleAt i₀ n`. So
  when the loop is accepted, every cycle with at least one instance is accepted
  (`cycleAt_accepted`), and cycles of different lengths are not isomorphic
  (`cycleAt_not_isomorphic`).
* **Classification** (`isomorphic_cycleAt`): an interaction whose instances are all instances of
  `i₀`, whose links each join position `0` of an instance to position `1` of an instance, in which
  positions `0` and `1` of every instance are linked, with disjoint links and connected, is
  isomorphic to the cycle with as many instances. The proof follows the links: position `0` of
  instance `m` is linked to position `1` of exactly one instance `next m`, and `next` is injective.
  Starting from instance `0`, the instances `0, next 0, next (next 0), …` come back to `0` after
  some `p ≥ 1` steps (two of the first `n + 1` coincide). The instances met before coming back
  form a set that each link enters exactly when it leaves, so by connectivity they are all the
  instances, and the first return is after exactly `n` steps.

No source statement is proved here; `Examples/Staging/WitnessSymmetry.lean` uses the classification for the
paper's Example 3.6 (`ex:symmetry`).
-/

namespace TranscendentalSyntax

universe u v

namespace Examples

namespace Cycles

open Interaction

variable {ι : Type u}

/-- **The cycle of `n` instances of `i₀`**: position `0` of instance `c` linked to position `1` of
instance `(c + 1) % n`. -/
def cycleAt (i₀ : ι) (n : Nat) : Interaction ι :=
  ⟨List.replicate n i₀, (List.range n).map fun c => (⟨c, 0⟩, ⟨(c + 1) % n, 1⟩)⟩

@[simp] theorem cycleAt_length (i₀ : ι) (n : Nat) : (cycleAt i₀ n).instances.length = n :=
  List.length_replicate

theorem getElem?_cycleAt {i₀ : ι} {n m : Nat} (hm : m < n) :
    (cycleAt i₀ n).instances[m]? = some i₀ := by
  simp [cycleAt, hm]

/-- One instance of `i₀`, its position `0` linked to its position `1`. -/
def loopAt (i₀ : ι) : Interaction ι :=
  ⟨[i₀], [(⟨0, 0⟩, ⟨0, 1⟩)]⟩

/-- **The cover of degree `n` of the loop is the cycle of length `n`.** -/
theorem cover_loopAt (i₀ : ι) (n : Nat) : (loopAt i₀).cover (⟨0, 0⟩, ⟨0, 1⟩) n = cycleAt i₀ n := by
  have hlinks : ((loopAt i₀).cover (⟨0, 0⟩, ⟨0, 1⟩) n).links = (cycleAt i₀ n).links := by
    simp only [cover, cycleAt, loopAt, coverLink, arrival_self, List.length_singleton,
      Occurrence.relabel, Nat.one_mul, Nat.add_zero, List.map_cons, List.map_nil]
    exact List.map_eq_flatMap.symm
  have hinst : ((loopAt i₀).cover (⟨0, 0⟩, ⟨0, 1⟩) n).instances = (cycleAt i₀ n).instances := by
    refine List.eq_replicate_iff.2 ⟨?_, fun x hx => ?_⟩
    · rw [cover_length]
      simp [loopAt]
    · simp only [cover, loopAt, List.mem_flatMap, List.mem_singleton] at hx
      obtain ⟨-, -, hx⟩ := hx
      exact hx
  cases h : (loopAt i₀).cover (⟨0, 0⟩, ⟨0, 1⟩) n
  rw [h] at hlinks hinst
  simp only [cycleAt, Interaction.mk.injEq] at hlinks hinst ⊢
  exact ⟨hinst, hlinks⟩

theorem loopAt_connected (i₀ : ι) : ∀ m < (loopAt i₀).instances.length, (loopAt i₀).Reaches 0 m := by
  intro m hm
  simp only [loopAt, List.length_singleton, Nat.lt_one_iff] at hm
  subst hm
  exact .refl 0

/-- **When the loop is accepted, so is every cycle with an instance.** -/
theorem cycleAt_accepted {Symbol : Type v} {P : ι → Clause Symbol} {A : Symbol → Prop}
    {c : Completion} {i₀ : ι} (h : (loopAt i₀).Accepted P A c) {n : Nat} (hn : 0 < n) :
    (cycleAt i₀ n).Accepted P A c := by
  rw [← cover_loopAt i₀ n]
  exact h.cover (List.mem_singleton_self _) (not_isBridge_of_loop (loopAt_connected i₀) rfl) hn

/-- **Cycles of different lengths are not isomorphic.** -/
theorem cycleAt_not_isomorphic {i₀ : ι} {n n' : Nat} (hne : n ≠ n') :
    ¬ Isomorphic (cycleAt i₀ n) (cycleAt i₀ n') := by
  rw [← cover_loopAt i₀ n, ← cover_loopAt i₀ n']
  exact cover_not_isomorphic (by simp [loopAt]) hne

/-! ## Classification -/

/-- **Classification of cycles.** An interaction whose instances are all instances of `i₀`, whose
links each join position `0` of an instance to position `1` of an instance, in which positions
`0` and `1` of every instance are linked, with disjoint links and connected, is isomorphic to the
cycle with as many instances. -/
theorem isomorphic_cycleAt {δ : Interaction ι} {i₀ : ι}
    (hlabel : ∀ m < δ.instances.length, δ.instances[m]? = some i₀)
    (hlink : ∀ l ∈ δ.links, (l.1.pos = 0 ∧ l.2.pos = 1) ∨ (l.1.pos = 1 ∧ l.2.pos = 0))
    (hin : ∀ l ∈ δ.links, l.1.inst < δ.instances.length ∧ l.2.inst < δ.instances.length)
    (hcov : ∀ m < δ.instances.length,
      (⟨m, 0⟩ : Occurrence) ∈ δ.endpoints ∧ (⟨m, 1⟩ : Occurrence) ∈ δ.endpoints)
    (hnd : δ.endpoints.Nodup) (hc : ∀ m < δ.instances.length, δ.Reaches 0 m)
    (hne : δ.instances ≠ []) :
    Isomorphic (cycleAt i₀ δ.instances.length) δ := by
  generalize hn : δ.instances.length = n at hlabel hin hcov hc
  have hpos : 0 < n := hn ▸ List.length_pos_iff.2 hne
  -- Position `0` of each instance is linked to position `1` of some instance.
  have hex : ∀ m < n, ∃ m', m' < n ∧ δ.Linked ⟨m, 0⟩ ⟨m', 1⟩ := by
    intro m hm
    obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints (hcov m hm).1
    have hlt : o'.inst < n := by
      rcases ho' with h | h
      · exact (hin _ h).2
      · exact (hin _ h).1
    have hp : o'.pos = 1 := by
      rcases ho' with h | h
      · rcases hlink _ h with ⟨-, h₂⟩ | ⟨h₁, -⟩
        · exact h₂
        · exact absurd h₁ (by simp)
      · rcases hlink _ h with ⟨-, h₂⟩ | ⟨h₁, -⟩
        · exact absurd h₂ (by simp)
        · exact h₁
    exact ⟨o'.inst, hlt, Occurrence.eq_mk rfl hp ▸ ho'⟩
  obtain ⟨next, hnext⟩ : ∃ next : Nat → Nat,
      ∀ m < n, next m < n ∧ δ.Linked ⟨m, 0⟩ ⟨next m, 1⟩ :=
    ⟨fun m => if h : m < n then Classical.choose (hex m h) else 0, fun m hm => by
      simp only [hm, ↓reduceDIte]
      exact Classical.choose_spec (hex m hm)⟩
  have next_eq : ∀ m < n, ∀ m', δ.Linked ⟨m, 0⟩ ⟨m', 1⟩ → m' = next m := fun m hm m' h =>
    congrArg Occurrence.inst (Linked.eq_of_linked hnd h (hnext m hm).2)
  have next_inj : ∀ m < n, ∀ m' < n, next m = next m' → m = m' := by
    intro m hm m' hm' h
    have h₁ := (hnext m hm).2
    rw [h] at h₁
    exact congrArg Occurrence.inst (Linked.eq_of_linked hnd h₁.symm (hnext m' hm').2.symm)
  -- The instances met from instance `0`.
  obtain ⟨φ, φ_zero, φ_succ⟩ : ∃ φ : Nat → Nat, φ 0 = 0 ∧ ∀ k, φ (k + 1) = next (φ k) :=
    ⟨fun k => Nat.repeat next k 0, rfl, fun _ => rfl⟩
  have φ_lt : ∀ k, φ k < n := by
    intro k
    induction k with
    | zero => rw [φ_zero]; exact hpos
    | succ k ih => rw [φ_succ]; exact (hnext _ ih).1
  have peel : ∀ i d, φ i = φ (i + d) → φ 0 = φ d := by
    intro i
    induction i with
    | zero => intro d h; simpa using h
    | succ i ih =>
      intro d h
      apply ih d
      rw [show i + 1 + d = (i + d) + 1 by omega, φ_succ, φ_succ] at h
      exact next_inj _ (φ_lt i) _ (φ_lt _) h
  -- After a return to `0` at step `p ≥ 1`, the instances met before cover all instances.
  have cover : ∀ p, 0 < p → φ p = 0 → ∀ m < n, ∃ j < p, φ j = m := by
    intro p hp hφp
    have hlk : ∀ {x y : Nat}, x < n → δ.Linked ⟨x, 0⟩ ⟨y, 1⟩ →
        ((∃ j < p, φ j = x) ↔ (∃ j < p, φ j = y)) := by
      intro x y hx hxy
      have hy : y = next x := next_eq x hx y hxy
      subst hy
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hj' : j + 1 < p
        · exact ⟨j + 1, hj', φ_succ j⟩
        · refine ⟨0, hp, ?_⟩
          rw [φ_zero, ← hφp, show p = j + 1 by omega, φ_succ]
      · rintro ⟨j, hj, hφj⟩
        rcases j with _ | j
        · refine ⟨p - 1, by omega, next_inj _ (φ_lt _) _ hx ?_⟩
          rw [← φ_succ, show p - 1 + 1 = p by omega, hφp, ← hφj, φ_zero]
        · exact ⟨j, by omega, next_inj _ (φ_lt j) _ hx (by rw [← φ_succ]; exact hφj)⟩
    have hS : ∀ l ∈ δ.links, (∃ j < p, φ j = l.1.inst) ↔ (∃ j < p, φ j = l.2.inst) := by
      intro l hl
      rcases hlink l hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · refine hlk (hin l hl).1 ?_
        rw [← Occurrence.eq_mk rfl h₁, ← Occurrence.eq_mk rfl h₂]
        exact Or.inl hl
      · refine (hlk (hin l hl).2 ?_).symm
        rw [← Occurrence.eq_mk rfl h₁, ← Occurrence.eq_mk rfl h₂]
        exact Or.inr hl
    intro m hm
    exact mem_of_closed (S := fun m => ∃ j < p, φ j = m) (hn ▸ hc) hS (hn ▸ hpos)
      ⟨0, hp, φ_zero⟩ (hn ▸ hm)
  -- So the first return to `0` is after at least `n` steps.
  have key : ∀ p, 0 < p → φ p = 0 → n ≤ p := by
    intro p hp hφp
    have hall := cover p hp hφp
    obtain ⟨g, hg⟩ : ∃ g : Nat → Nat, ∀ m < n, g m < p ∧ φ (g m) = m :=
      ⟨fun m => if h : m < n then Classical.choose (hall m h) else 0, fun m hm => by
        simp only [hm, ↓reduceDIte]
        exact Classical.choose_spec (hall m hm)⟩
    refine le_of_injective_below g (fun m hm => (hg m hm).1) fun m hm m' hm' h => ?_
    rw [← (hg m hm).2, ← (hg m' hm').2, h]
  -- Two of the first `n + 1` instances met coincide, so there is a return within `n` steps.
  have hret : ∃ p, 0 < p ∧ p ≤ n ∧ φ p = 0 := by
    have hcol : ∃ i j, i < j ∧ j ≤ n ∧ φ i = φ j := by
      refine Classical.byContradiction fun hno => ?_
      have := le_of_injective_below φ (a := n + 1) (fun i _ => φ_lt i) fun i hi j hj hij => by
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact absurd ⟨i, j, h, by omega, hij⟩ hno
        · exact h
        · exact absurd ⟨j, i, h, by omega, hij.symm⟩ hno
      omega
    obtain ⟨i, j, hij, hjn, he⟩ := hcol
    refine ⟨j - i, by omega, by omega, ?_⟩
    have := peel i (j - i) (by rw [Nat.add_sub_cancel' (Nat.le_of_lt hij)]; exact he)
    rw [← this, φ_zero]
  obtain ⟨p, hp, hpn, hφp⟩ := hret
  have hpn' : p = n := Nat.le_antisymm hpn (key p hp hφp)
  subst hpn'
  have φ_inj : ∀ i < p, ∀ j < p, φ i = φ j → i = j := by
    intro i hi j hj h
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · have h' := peel i (j - i) (by rw [Nat.add_sub_cancel' (Nat.le_of_lt hij)]; exact h)
      have := key (j - i) (by omega) (by rw [← h', φ_zero])
      omega
    · exact hij
    · have h' := peel j (i - j) (by rw [Nat.add_sub_cancel' (Nat.le_of_lt hij)]; exact h.symm)
      have := key (i - j) (by omega) (by rw [← h', φ_zero])
      omega
  have φ_mod : ∀ c < p, φ ((c + 1) % p) = next (φ c) := by
    intro c hc
    rw [← φ_succ]
    by_cases h : c + 1 < p
    · rw [Nat.mod_eq_of_lt h]
    · rw [show c + 1 = p by omega, Nat.mod_self, φ_zero, hφp]
  -- The isomorphism sends instance `c` of the cycle to `φ c`.
  have hxs : ∀ i < p, listMap ((List.range p).map φ) i = φ i := by
    intro i hi
    rw [listMap_of_lt (by simpa using hi)]
    simp
  have hcov' := cover p hp hφp
  refine isomorphic_of_instances ((List.range p).map φ) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun hi hj hij h => hij ?_) List.nodup_range
    exact φ_inj _ (List.mem_range.1 hi) _ (List.mem_range.1 hj) h
  · intro m hm
    obtain ⟨j, hj, rfl⟩ := hcov' m (hn ▸ hm)
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hxs i hi, hlabel _ (φ_lt i), getElem?_cycleAt hi]
  · intro l hl
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hl
    simp only [List.length_map, List.length_range]
    exact ⟨List.mem_range.1 hc', Nat.mod_lt _ hp⟩
  · intro l hl
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hl
    have hc'' := List.mem_range.1 hc'
    simp only [Occurrence.relabel, hxs c hc'', hxs _ (Nat.mod_lt _ hp), φ_mod c hc'']
    exact (hnext _ (φ_lt c)).2
  · intro l hl
    have hlk : ∀ {x y : Nat}, x < p → δ.Linked ⟨x, 0⟩ ⟨y, 1⟩ →
        ∃ l₀ ∈ (cycleAt i₀ p).links,
          (⟨x, 0⟩ : Occurrence) = l₀.1.relabel (listMap ((List.range p).map φ)) ∧
          (⟨y, 1⟩ : Occurrence) = l₀.2.relabel (listMap ((List.range p).map φ)) := by
      intro x y hx hxy
      obtain ⟨c, hc'', rfl⟩ := hcov' x hx
      refine ⟨(⟨c, 0⟩, ⟨(c + 1) % p, 1⟩), List.mem_map.2 ⟨c, List.mem_range.2 hc'', rfl⟩, ?_, ?_⟩
      · simp only [Occurrence.relabel, hxs c hc'']
      · simp only [Occurrence.relabel, hxs _ (Nat.mod_lt _ hp), φ_mod c hc'',
          next_eq _ (φ_lt c) y hxy]
    rcases hlink l hl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨l₀, hl₀, e₁, e₂⟩ := hlk (hin l hl).1
        (by rw [← Occurrence.eq_mk rfl h₁, ← Occurrence.eq_mk rfl h₂]; exact Or.inl hl)
      exact ⟨l₀, hl₀, Or.inl ⟨(Occurrence.eq_mk rfl h₁).trans e₁, (Occurrence.eq_mk rfl h₂).trans e₂⟩⟩
    · obtain ⟨l₀, hl₀, e₁, e₂⟩ := hlk (hin l hl).2
        (by rw [← Occurrence.eq_mk rfl h₁, ← Occurrence.eq_mk rfl h₂]; exact Or.inr hl)
      exact ⟨l₀, hl₀, Or.inr ⟨(Occurrence.eq_mk rfl h₁).trans e₂, (Occurrence.eq_mk rfl h₂).trans e₁⟩⟩

end Cycles

end Examples

end TranscendentalSyntax
