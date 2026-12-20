import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Execution.Trees
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Interactions.Slots

/-!
# Restriction to a set of instances, and the sides of a link

An interaction can be cut down to a set `S` of its instance numbers: keep the instances in `S`,
renumbered in their order, and the links with both ends in `S` (`Interaction.restrict`). Instance
`n` becomes instance `rank S n`, the number of instances of `S` below `n` (`rank`,
`positions`).

* **What the restriction keeps.** The item and the literal at each occurrence of an instance in
  `S` (`item_restrict`, `literal_restrict`), each link with both ends in `S`
  (`mem_restrict_links`), and every instance in `S` (`restrict_getElem?`,
  `exists_rank_eq_of_lt_restrict`).
* **A closed set of instances**, one that each link enters exactly when it leaves
  (`LinkClosed`), keeps the reachability of its instances (`Reaches.restrict`). The restriction
  to it of an interaction whose links join complementary literals, are disjoint and are solvable,
  and whose literals at the instances of `S` are linked when required, is accepted, as soon as
  `S` holds instance `0` and every instance of `S` is reached from it (`accepted_restrict`).
  Solutions are carried over by renaming the slots back (`restrict_solvable`).
* **The sides of a link.** Without the link `l`, the instances reached from any instance form a
  set that every other link enters exactly when it leaves (`reaches_removeLink_iff`); for a
  bridge of a connected interaction, the two ends of `l` lie on different sides
  (`IsBridge.not_reaches_removeLink`).

The restriction of an accepted interaction to the side of a cut link is the part `Γ_i` of the
proof of Theorem 5.7(3) (LOG-052), step (b), in Paper III (Logic) at main 1bc4e5e9, and of the
proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III Section 5.6. No
source states these facts separately.
-/

namespace TranscendentalSyntax

universe u v

/-! ## Positions and ranks -/

section Positions

variable (S : Nat → Prop) [DecidablePred S]

/-- The numbers below `N` that satisfy `S`, in increasing order. -/
def positions (N : Nat) : List Nat :=
  (List.range N).filter fun n => decide (S n)

/-- The rank of `n` among the numbers that satisfy `S`: how many of them lie below `n`. -/
def rank (n : Nat) : Nat :=
  (positions S n).length

variable {S}

theorem positions_succ (N : Nat) :
    positions S (N + 1) = positions S N ++ if S N then [N] else [] := by
  unfold positions
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : S N <;> simp [h]

theorem mem_positions {N n : Nat} : n ∈ positions S N ↔ n < N ∧ S n := by
  simp [positions]

theorem rank_succ (n : Nat) : rank S (n + 1) = rank S n + if S n then 1 else 0 := by
  unfold rank
  rw [positions_succ, List.length_append]
  by_cases h : S n <;> simp [h]

theorem rank_mono {n n' : Nat} (h : n ≤ n') : rank S n ≤ rank S n' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [rank_succ]
    omega

/-- The rank is strictly increasing on the numbers that satisfy `S`. -/
theorem rank_lt_rank {n n' : Nat} (h : n < n') (hn : S n) : rank S n < rank S n' := by
  have h1 : rank S (n + 1) = rank S n + 1 := by
    rw [rank_succ]
    simp [hn]
  have h2 := rank_mono (S := S) (show n + 1 ≤ n' from h)
  omega

/-- **Different numbers that satisfy `S` have different ranks.** -/
theorem rank_injective {n n' : Nat} (hn : S n) (hn' : S n') (h : rank S n = rank S n') :
    n = n' := by
  rcases Nat.lt_trichotomy n n' with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (rank_lt_rank hlt hn))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (rank_lt_rank hgt hn'))

theorem length_positions (N : Nat) : (positions S N).length = rank S N := rfl

theorem rank_lt_length {N n : Nat} (hn : n < N) (hS : S n) : rank S n < (positions S N).length :=
  rank_lt_rank hn hS

/-- **The number of rank `rank S n` is `n`.** -/
theorem getElem?_positions_rank {N n : Nat} (hn : n < N) (hS : S n) :
    (positions S N)[rank S n]? = some n := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [positions_succ]
    by_cases h : n < N
    · rw [List.getElem?_append_left (rank_lt_length h hS), ih h]
    · have hnN : n = N := by omega
      subst hnN
      simp only [hS, ↓reduceIte]
      rw [show rank S n = (positions S n).length from rfl,
        List.getElem?_append_right (Nat.le_refl _)]
      simp

/-- **Every rank is the rank of a number that satisfies `S`.** -/
theorem exists_rank_eq {N k : Nat} (hk : k < (positions S N).length) :
    ∃ n < N, S n ∧ rank S n = k := by
  induction N with
  | zero => simp [positions] at hk
  | succ N ih =>
    rw [positions_succ] at hk
    by_cases h : k < (positions S N).length
    · obtain ⟨n, hn, hS, hr⟩ := ih h
      exact ⟨n, by omega, hS, hr⟩
    · by_cases hSN : S N
      · simp only [hSN, ↓reduceIte, List.length_append, List.length_singleton] at hk
        exact ⟨N, by omega, hSN, by show (positions S N).length = k; omega⟩
      · simp only [hSN, ↓reduceIte, List.length_append, List.length_nil] at hk
        omega

end Positions

/-! ## Lists of which every entry is kept -/

section FilterMap

variable {α : Type u} {β : Type v}

theorem length_filterMap_of_isSome {f : α → Option β} :
    ∀ {L : List α}, (∀ x ∈ L, (f x).isSome) → (L.filterMap f).length = L.length
  | [], _ => rfl
  | x :: L, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x (List.mem_cons_self ..))
    rw [List.filterMap_cons, hy, List.length_cons, List.length_cons,
      length_filterMap_of_isSome fun z hz => h z (List.mem_cons_of_mem _ hz)]

theorem getElem?_filterMap_of_isSome {f : α → Option β} :
    ∀ {L : List α}, (∀ x ∈ L, (f x).isSome) → ∀ k : Nat, (L.filterMap f)[k]? = L[k]?.bind f
  | [], _, k => by simp
  | x :: L, h, k => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x (List.mem_cons_self ..))
    rw [List.filterMap_cons, hy]
    cases k with
    | zero => simp [hy]
    | succ k =>
      simp only [List.getElem?_cons_succ]
      exact getElem?_filterMap_of_isSome (fun z hz => h z (List.mem_cons_of_mem _ hz)) k

end FilterMap

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

/-! ## The restriction -/

/-- **The restriction of an interaction to a set `S` of instance numbers**: the instances in `S`,
in their order, and the links with both ends in `S`; instance `n` becomes instance `rank S n`. -/
def restrict (δ : Interaction ι) (S : Nat → Prop) [DecidablePred S] : Interaction ι where
  instances := (positions S δ.instances.length).filterMap fun n => δ.instances[n]?
  links := (δ.links.filter fun l => decide (S l.1.inst ∧ S l.2.inst)).map fun l =>
    (l.1.relabel (rank S), l.2.relabel (rank S))

section Restrict

variable {δ : Interaction ι} {S : Nat → Prop} [DecidablePred S]

theorem isSome_of_mem_positions :
    ∀ n ∈ positions S δ.instances.length, (δ.instances[n]?).isSome := by
  intro n hn
  rw [List.getElem?_eq_getElem (mem_positions.1 hn).1]
  rfl

theorem restrict_length :
    (δ.restrict S).instances.length = (positions S δ.instances.length).length :=
  length_filterMap_of_isSome isSome_of_mem_positions

/-- **The restriction keeps the instances of `S`**, at their ranks. -/
theorem restrict_getElem? {n : Nat} (hS : S n) :
    (δ.restrict S).instances[rank S n]? = δ.instances[n]? := by
  show ((positions S δ.instances.length).filterMap fun n => δ.instances[n]?)[rank S n]? = _
  rw [getElem?_filterMap_of_isSome isSome_of_mem_positions]
  by_cases hn : n < δ.instances.length
  · rw [getElem?_positions_rank hn hS]
    rfl
  · have hle : δ.instances.length ≤ n := Nat.le_of_not_lt hn
    rw [List.getElem?_eq_none (by rw [length_positions]; exact rank_mono hle),
      List.getElem?_eq_none hle]
    rfl

/-- **Every instance of the restriction is an instance of `S`.** -/
theorem exists_rank_eq_of_lt_restrict {k : Nat} (hk : k < (δ.restrict S).instances.length) :
    ∃ n < δ.instances.length, S n ∧ rank S n = k := by
  rw [restrict_length] at hk
  exact exists_rank_eq hk

theorem item_restrict (P : ι → Clause Symbol) {o : Occurrence} (hS : S o.inst) :
    (δ.restrict S).item P (o.relabel (rank S)) = δ.item P o := by
  simp only [item, Occurrence.relabel_inst, Occurrence.relabel_pos, restrict_getElem? hS]

theorem literal_restrict (P : ι → Clause Symbol) {o : Occurrence} (hS : S o.inst) :
    (δ.restrict S).literal P (o.relabel (rank S)) = δ.literal P o := by
  simp only [literal, item_restrict P hS]

theorem argument_restrict (P : ι → Clause Symbol) {o : Occurrence} (hS : S o.inst) :
    (δ.restrict S).argument P (o.relabel (rank S)) =
      (δ.literal P o).map fun a => a.arg.rename (slot (rank S o.inst)) := by
  simp only [argument, literal_restrict P hS, Occurrence.relabel_inst]

theorem mem_restrict_links {l' : Link} :
    l' ∈ (δ.restrict S).links ↔ ∃ l ∈ δ.links, S l.1.inst ∧ S l.2.inst ∧
      (l.1.relabel (rank S), l.2.relabel (rank S)) = l' := by
  simp only [restrict, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨l, ⟨hl, h1, h2⟩, rfl⟩
    exact ⟨l, hl, h1, h2, rfl⟩
  · rintro ⟨l, hl, h1, h2, rfl⟩
    exact ⟨l, ⟨hl, h1, h2⟩, rfl⟩

theorem relabel_rank_injective {o o' : Occurrence} (hS : S o.inst) (hS' : S o'.inst)
    (h : o.relabel (rank S) = o'.relabel (rank S)) : o = o' := by
  cases o
  cases o'
  simp only [Occurrence.relabel, Occurrence.mk.injEq] at h hS hS' ⊢
  exact ⟨rank_injective hS hS' h.1, h.2⟩

/-- A set of instance numbers is **closed** when each link has both ends in it or neither. -/
def LinkClosed (δ : Interaction ι) (S : Nat → Prop) : Prop :=
  ∀ l ∈ δ.links, S l.1.inst ↔ S l.2.inst

/-- **Reachability from an instance of a closed set stays in the set, and in its restriction.** -/
theorem Reaches.restrict (hS : δ.LinkClosed S) {a b : Nat} (h : δ.Reaches a b) (ha : S a) :
    S b ∧ (δ.restrict S).Reaches (rank S a) (rank S b) := by
  induction h with
  | refl => exact ⟨ha, .refl _⟩
  | @tail m k _ hadj ih =>
    obtain ⟨hm, hr⟩ := ih
    obtain ⟨l, hl, hj⟩ := hadj
    have hk : S k := by
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2]
        exact (hS l hl).1 (h1 ▸ hm)
      · rw [← h1]
        exact (hS l hl).2 (h2 ▸ hm)
    have h12 : S l.1.inst ∧ S l.2.inst := by
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hm, h2 ▸ hk⟩
      · exact ⟨h1 ▸ hk, h2 ▸ hm⟩
    refine ⟨hk, hr.tail ⟨_, mem_restrict_links.2 ⟨l, hl, h12.1, h12.2, rfl⟩, ?_⟩⟩
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simp [h1], by simp [h2]⟩
    · exact Or.inr ⟨by simp [h1], by simp [h2]⟩

/-- **The restriction keeps disjoint links disjoint.** -/
theorem restrict_disjoint (h : δ.endpoints.Nodup) : (δ.restrict S).endpoints.Nodup := by
  rw [endpoints_nodup_iff] at h ⊢
  obtain ⟨hne, hpw⟩ := h
  constructor
  · intro l' hl'
    obtain ⟨l, hl, h1, h2, rfl⟩ := mem_restrict_links.1 hl'
    exact fun e => hne l hl (relabel_rank_injective h1 h2 e)
  · show ((δ.links.filter fun l => decide (S l.1.inst ∧ S l.2.inst)).map fun l =>
      (l.1.relabel (rank S), l.2.relabel (rank S))).Pairwise _
    rw [List.pairwise_map]
    refine (hpw.sublist List.filter_sublist).imp_of_mem fun {l l'} hl hl' hd => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hl hl'
    obtain ⟨-, a1, a2⟩ := hl
    obtain ⟨-, b1, b2⟩ := hl'
    exact ⟨fun e => hd.1 (relabel_rank_injective a1 b1 e),
      fun e => hd.2.1 (relabel_rank_injective a1 b2 e),
      fun e => hd.2.2.1 (relabel_rank_injective a2 b1 e),
      fun e => hd.2.2.2 (relabel_rank_injective a2 b2 e)⟩

/-- **The restriction keeps complementary links.** -/
theorem restrict_complementary {P : ι → Clause Symbol} {A : Symbol → Prop}
    (h : ∀ l ∈ δ.links, ∃ a b, δ.literal P l.1 = some a ∧ δ.literal P l.2 = some b ∧
      A a.symbol ∧ a.Complementary b) :
    ∀ l ∈ (δ.restrict S).links, ∃ a b, (δ.restrict S).literal P l.1 = some a ∧
      (δ.restrict S).literal P l.2 = some b ∧ A a.symbol ∧ a.Complementary b := by
  intro l' hl'
  obtain ⟨l, hl, h1, h2, rfl⟩ := mem_restrict_links.1 hl'
  obtain ⟨a, b, ha, hb, hA, hab⟩ := h l hl
  exact ⟨a, b, by rw [literal_restrict P h1]; exact ha, by rw [literal_restrict P h2]; exact hb,
    hA, hab⟩

/-- **The restriction of a solvable interaction is solvable**: the variable `x` of instance
`rank S n` takes the value that a solution gives the variable `x` of instance `n`. -/
theorem restrict_solvable {P : ι → Clause Symbol} (h : δ.Solvable P) :
    (δ.restrict S).Solvable P := by
  obtain ⟨θ, hθ⟩ := h
  let g : Nat → Nat := fun k => ((positions S δ.instances.length)[k]?).getD 0
  refine ⟨fun v => θ (renameSlots g v), ?_⟩
  have key : ∀ (o : Occurrence) (a : Literal Symbol), S o.inst → δ.literal P o = some a →
      (a.arg.rename (slot (rank S o.inst))).subst (fun v => θ (renameSlots g v)) =
        (a.arg.rename (slot o.inst)).subst θ := by
    intro o a hS ha
    have hg : g (rank S o.inst) = o.inst := by
      simp only [g, getElem?_positions_rank (inst_lt_of_literal_eq_some ha) hS, Option.getD_some]
    rw [Term.subst_rename, Term.subst_rename]
    simp only [renameSlots_slot, hg]
  rintro ⟨s, t⟩ he
  obtain ⟨l', hl', h1, h2⟩ := mem_equations.1 he
  obtain ⟨l, hl, hS1, hS2, rfl⟩ := mem_restrict_links.1 hl'
  rw [argument_restrict P hS1] at h1
  rw [argument_restrict P hS2] at h2
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h2
  show Term.subst _ _ = Term.subst _ _
  rw [key _ _ hS1 ha, key _ _ hS2 hb]
  exact hθ _ (mem_equations_of_mem_links hl (by rw [argument, ha]; rfl)
    (by rw [argument, hb]; rfl))

/-- **The restriction to a closed set is complete** when the literals at the instances of the
set are linked whenever the completion requires it. -/
theorem restrict_complete {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
    (hS : δ.LinkClosed S)
    (h : ∀ o a, δ.literal P o = some a → S o.inst → c.Requires P A a → o ∈ δ.endpoints) :
    (δ.restrict S).Complete P A c := by
  intro o' a ho' hreq
  obtain ⟨n, -, hSn, hn⟩ := exists_rank_eq_of_lt_restrict (inst_lt_of_literal_eq_some ho')
  have hrel : (⟨n, o'.pos⟩ : Occurrence).relabel (rank S) = o' := by
    cases o'
    simp only [Occurrence.relabel, Occurrence.mk.injEq, and_true]
    exact hn
  rw [← hrel, literal_restrict P hSn] at ho'
  obtain ⟨l, hl, hol⟩ := mem_endpoints.1 (h _ a ho' hSn hreq)
  have h12 : S l.1.inst ∧ S l.2.inst := by
    rcases hol with e | e
    · rw [← e]
      exact ⟨hSn, (hS l hl).1 (e ▸ hSn)⟩
    · rw [← e]
      exact ⟨(hS l hl).2 (e ▸ hSn), hSn⟩
  refine mem_endpoints.2 ⟨_, mem_restrict_links.2 ⟨l, hl, h12.1, h12.2, rfl⟩, ?_⟩
  rw [← hrel]
  rcases hol with e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by rw [e])

/-- **The restriction to a closed set is accepted** when the links join complementary literals,
are disjoint and are solvable, the literals at the instances of the set are linked whenever the
completion requires it, and the set holds instance `0` and reaches every one of its instances from
it. The interaction itself need not be connected. -/
theorem accepted_restrict {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
    (hcomp : ∀ l ∈ δ.links, ∃ a b, δ.literal P l.1 = some a ∧ δ.literal P l.2 = some b ∧
      A a.symbol ∧ a.Complementary b)
    (hdisj : δ.endpoints.Nodup) (hsol : δ.Solvable P) (hS : δ.LinkClosed S)
    (h0 : S 0) (hlen : 0 < δ.instances.length)
    (hreach : ∀ n < δ.instances.length, S n → δ.Reaches 0 n)
    (hcompl : ∀ o a, δ.literal P o = some a → S o.inst → c.Requires P A a → o ∈ δ.endpoints) :
    (δ.restrict S).Accepted P A c where
  admissible :=
    { nonempty := by
        rw [← List.length_pos_iff, restrict_length]
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) (rank_lt_length hlen h0)
      complementary := restrict_complementary hcomp
      disjoint := restrict_disjoint hdisj
      connected := by
        intro k hk
        obtain ⟨n, hn, hSn, rfl⟩ := exists_rank_eq_of_lt_restrict hk
        exact ((hreach n hn hSn).restrict hS h0).2 }
  solvable := restrict_solvable hsol
  complete := restrict_complete hS hcompl

end Restrict

/-! ## The sides of a link -/

section Sides

variable {δ : Interaction ι}

/-- **Every other link keeps the sides of `l`**: without `l`, an instance reaches one end of a
link `l' ≠ l` exactly when it reaches the other. -/
theorem reaches_removeLink_iff {l l' : Link} (hl' : l' ∈ δ.links) (hne : l' ≠ l) {n : Nat} :
    (δ.removeLink l).Reaches n l'.1.inst ↔ (δ.removeLink l).Reaches n l'.2.inst := by
  have hadj : (δ.removeLink l).Adjacent l'.1.inst l'.2.inst :=
    adjacent_removeLink.2 ⟨l', hl', hne, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨fun h => h.tail hadj, fun h => h.tail hadj.symm⟩

/-- **The ends of a bridge lie on different sides**: in a connected interaction, the ends of a
bridge are not joined without it. -/
theorem IsBridge.not_reaches_removeLink {l : Link}
    (hc : ∀ n < δ.instances.length, δ.Reaches 0 n) (hb : δ.IsBridge l) :
    ¬ (δ.removeLink l).Reaches l.1.inst l.2.inst :=
  fun h => not_isBridge_of_reaches hc h hb

end Sides

end Interaction

end TranscendentalSyntax
