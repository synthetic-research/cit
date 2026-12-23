import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Solvability

/-!
# Staging: the staged and direct programmes, and expansion

Staging executes part of a programme first and feeds the results back. The
first part `Ψ : ι → Clause Symbol` is executed first, the rest
`Ψ' : ι' → Clause Symbol` is kept. The first stage gives *pieces* `k : K`, each
standing for an interaction `rep k` over `Ψ`; for an execution, `K` is the type of
its classes and `rep` picks the representative of each class
(`Execution.rep`). Keeping `K` and `rep` arbitrary lets other first stages, such
as the classes of `ProgrammeExecution` in hiding, use the same construction.

* The **staged programme** `staged Ψ' Ψ rep : ι' ⊕ K → Clause Symbol` is the rest
  together with the resolvent of each piece.
* The **direct programme** `direct Ψ' Ψ : ι' ⊕ ι → Clause Symbol` is the rest
  together with the first part.
* The **expansion** `expand Ψ rep ε` of an interaction `ε` over the staged
  programme replaces each instance `inr k` by a copy of `rep k`: the instances of
  `rep k`, mapped by `inr`, and its links, shifted to the copy. Instance `n` of `ε`
  becomes the block of instances that starts at `offset rep ε n`. A link of `ε` at
  position `p` of an instance of `k` is attached to the `p`-th unlinked occurrence
  of the copy, in the order of `Interaction.unlinked`, which is the order of the
  items of the resolvent of `rep k` (`image`).

The paper's star bracketing (`def:expansion`, items F36–F37 of its appendix on
Lean declarations) is the case where the pieces are the classes of the first
stage's execution on all symbols. This module has the definitions and the
bookkeeping: where each instance, occurrence and link goes. The lemmas of
`Staging/Expansion.lean` prove what expansion preserves.
-/

namespace TranscendentalSyntax

universe u u' w v

/-- Instance `d + m` renames its variables as instance `m` does, then multiplies by
`2 ^ d`. -/
theorem slot_add (d m x : Nat) : slot (d + m) x = 2 ^ d * slot m x := by
  simp only [slot, Nat.pow_add, Nat.mul_assoc]

namespace Staging

section Lists

/-! ### Blocks of a flattened list -/

variable {α β : Type _}

/-- The element at position `m` of block `n` of a flattened list of blocks. -/
theorem getElem?_flatMap_sum (f : α → List β) :
    ∀ (L : List α) {n m : Nat} {a : α}, L[n]? = some a → m < (f a).length →
      (L.flatMap f)[((L.map fun a => (f a).length).take n).sum + m]? = (f a)[m]?
  | [], _, _, _, h, _ => by simp at h
  | b :: L, 0, m, a, h, hm => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [List.getElem?_append_left hm]
  | b :: L, n + 1, m, a, h, hm => by
      simp only [List.getElem?_cons_succ] at h
      have ih := getElem?_flatMap_sum f L h hm
      simp only [List.flatMap_cons, List.map_cons, List.take_succ_cons, List.sum_cons]
      rw [Nat.add_assoc, List.getElem?_append_right (by omega)]
      simpa using ih

/-- Every position of a flattened list of blocks lies in some block. -/
theorem exists_of_lt_length_flatMap (f : α → List β) :
    ∀ (L : List α) {N : Nat}, N < (L.flatMap f).length →
      ∃ n a, L[n]? = some a ∧ ∃ m, m < (f a).length ∧
        N = ((L.map fun a => (f a).length).take n).sum + m
  | [], N, h => by simp at h
  | b :: L, N, h => by
      by_cases hN : N < (f b).length
      · exact ⟨0, b, rfl, N, hN, by simp⟩
      · have h' : N - (f b).length < (L.flatMap f).length := by
          simp only [List.flatMap_cons, List.length_append] at h
          omega
        obtain ⟨n, a, ha, m, hm, hNm⟩ := exists_of_lt_length_flatMap f L h'
        refine ⟨n + 1, a, by simpa using ha, m, hm, ?_⟩
        simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
        omega

/-- The length of a flattened list of blocks is the sum of the blocks' lengths. -/
theorem length_flatMap_eq_sum (f : α → List β) (L : List α) :
    (L.flatMap f).length = (L.map fun a => (f a).length).sum := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [ih]

end Lists

section Sums

/-! ### Sums of prefixes -/

theorem sum_take_succ (W : List Nat) {n w : Nat} (h : W[n]? = some w) :
    (W.take (n + 1)).sum = (W.take n).sum + w := by
  rw [List.take_add_one, h]
  simp

theorem sum_take_mono (W : List Nat) {n n' : Nat} (h : n ≤ n') :
    (W.take n).sum ≤ (W.take n').sum := by
  have hsplit := congrArg List.sum (List.take_append_drop n (W.take n'))
  rw [List.sum_append_nat, List.take_take, Nat.min_eq_left h] at hsplit
  omega

theorem sum_take_add_lt (W : List Nat) {n n' w m : Nat} (hw : W[n]? = some w)
    (hm : m < w) (hn : n < n') : (W.take n).sum + m < (W.take n').sum := by
  have h1 := sum_take_succ W hw
  have h2 := sum_take_mono W (show n + 1 ≤ n' by omega)
  omega

/-- Distinct places in distinct blocks are distinct positions. -/
theorem sum_take_add_inj (W : List Nat) {n n' w w' m m' : Nat} (hw : W[n]? = some w)
    (hm : m < w) (hw' : W[n']? = some w') (hm' : m' < w')
    (h : (W.take n).sum + m = (W.take n').sum + m') : n = n' ∧ m = m' := by
  rcases Nat.lt_trichotomy n n' with hlt | heq | hgt
  · have := sum_take_add_lt W hw hm hlt
    omega
  · subst heq
    exact ⟨rfl, by omega⟩
  · have := sum_take_add_lt W hw' hm' hgt
    omega

/-- The block, and the place in it, of a position in a list of blocks with the given
lengths. -/
def locate : List Nat → Nat → Nat × Nat
  | [], N => (0, N)
  | w :: W, N => if N < w then (0, N) else ((locate W (N - w)).1 + 1, (locate W (N - w)).2)

theorem locate_sum_take :
    ∀ (W : List Nat) {n w m : Nat}, W[n]? = some w → m < w →
      locate W ((W.take n).sum + m) = (n, m)
  | [], _, _, _, h, _ => by simp at h
  | w :: W, 0, w', m, h, hm => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [locate, hm]
  | w :: W, n + 1, w', m, h, hm => by
      simp only [List.getElem?_cons_succ] at h
      have ih := locate_sum_take W h hm
      have hsum : ((w :: W).take (n + 1)).sum + m = w + ((W.take n).sum + m) := by
        simp only [List.take_succ_cons, List.sum_cons]
        omega
      rw [hsum, locate, ite_eq_right (by omega), Nat.add_sub_cancel_left, ih]

end Sums

/-! ### The staged and direct programmes -/

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-- The staged programme: the rest `Ψ'`, and for each first-stage piece `k` the
resolvent of its interaction `rep k`. -/
def staged [DecidableEq Symbol] (Ψ' : ι' → Clause Symbol) (Ψ : ι → Clause Symbol)
    (rep : K → Interaction ι) : ι' ⊕ K → Clause Symbol :=
  Sum.elim Ψ' fun k => (rep k).resolvent Ψ

/-- The direct programme: the rest and the first part, executed together. -/
def direct (Ψ' : ι' → Clause Symbol) (Ψ : ι → Clause Symbol) : ι' ⊕ ι → Clause Symbol :=
  Sum.elim Ψ' Ψ

/-! ### Blocks and offsets -/

section Blocks

variable (rep : K → Interaction ι)

/-- The instances that an instance of a staged interaction becomes in the expansion:
an instance of the rest stays itself; an instance of a piece `k` becomes the
instances of `rep k`. -/
def block : ι' ⊕ K → List (ι' ⊕ ι)
  | .inl j => [.inl j]
  | .inr k => (rep k).instances.map .inr

/-- The number of instances a block has. -/
def width (s : ι' ⊕ K) : Nat := (block rep s).length

@[simp] theorem width_inl (j : ι') : width (K := K) rep (.inl j) = 1 := rfl

@[simp] theorem width_inr (k : K) :
    width (ι' := ι') rep (.inr k) = (rep k).instances.length := by
  simp [width, block]

/-- The widths of the blocks of a staged interaction, in order. -/
def widths (ε : Interaction (ι' ⊕ K)) : List Nat := ε.instances.map (width rep)

/-- The instance number of the expansion at which the block of instance `n` starts. -/
def offset (ε : Interaction (ι' ⊕ K)) (n : Nat) : Nat := ((widths rep ε).take n).sum

theorem getElem?_widths {ε : Interaction (ι' ⊕ K)} {n : Nat} {s : ι' ⊕ K}
    (h : ε.instances[n]? = some s) : (widths rep ε)[n]? = some (width rep s) := by
  simp [widths, h]

theorem offset_zero (ε : Interaction (ι' ⊕ K)) : offset rep ε 0 = 0 := by
  simp [offset]

/-- Distinct places in distinct blocks are distinct instances of the expansion. -/
theorem offset_add_inj {ε : Interaction (ι' ⊕ K)} {n n' m m' : Nat} {s s' : ι' ⊕ K}
    (hs : ε.instances[n]? = some s) (hm : m < width rep s)
    (hs' : ε.instances[n']? = some s') (hm' : m' < width rep s')
    (h : offset rep ε n + m = offset rep ε n' + m') : n = n' ∧ m = m' :=
  sum_take_add_inj _ (getElem?_widths rep hs) hm (getElem?_widths rep hs') hm' h

theorem offset_add_lt {ε : Interaction (ι' ⊕ K)} {n n' m : Nat} {s : ι' ⊕ K}
    (hs : ε.instances[n]? = some s) (hm : m < width rep s) (hn : n < n') :
    offset rep ε n + m < offset rep ε n' :=
  sum_take_add_lt _ (getElem?_widths rep hs) hm hn

theorem locate_offset {ε : Interaction (ι' ⊕ K)} {n m : Nat} {s : ι' ⊕ K}
    (hs : ε.instances[n]? = some s) (hm : m < width rep s) :
    locate (widths rep ε) (offset rep ε n + m) = (n, m) :=
  locate_sum_take _ (getElem?_widths rep hs) hm

end Blocks

/-! ### Expansion -/

section Expansion

variable (Ψ : ι → Clause Symbol) (rep : K → Interaction ι)

/-- Shift both ends of a link by `d` instances. -/
def shiftLink (d : Nat) (l : Link) : Link :=
  (l.1.relabel (d + ·), l.2.relabel (d + ·))

/-- Where an occurrence of a staged interaction goes in the expansion: an occurrence
of an instance of the rest keeps its position in that instance's block; position
`p` of an instance of a piece `k` goes to the `p`-th unlinked occurrence of the copy
of `rep k`. Occurrences that do not exist go to the start of their block. -/
def image (ε : Interaction (ι' ⊕ K)) (o : Occurrence) : Occurrence :=
  match ε.instances[o.inst]? with
  | some (.inr k) =>
      match ((rep k).unlinked Ψ)[o.pos]? with
      | some u => ⟨offset rep ε o.inst + u.inst, u.pos⟩
      | none => ⟨offset rep ε o.inst, o.pos⟩
  | _ => ⟨offset rep ε o.inst, o.pos⟩

/-- The links of the copies: each link of `rep k`, shifted to the block of each
instance of `k`. -/
def copyLinks (ε : Interaction (ι' ⊕ K)) : List Link :=
  (List.range ε.instances.length).flatMap fun (n : Nat) =>
    match ε.instances[n]? with
    | some (.inr k) => (rep k).links.map (shiftLink (offset rep ε n))
    | _ => []

/-- The expansion of a staged interaction: each instance of a piece `k` is replaced
by a copy of `rep k`, and each link at position `p` of such an instance is attached
to the `p`-th unlinked occurrence of the copy. -/
def expand (ε : Interaction (ι' ⊕ K)) : Interaction (ι' ⊕ ι) where
  instances := ε.instances.flatMap (block rep)
  links := copyLinks rep ε ++ ε.links.map fun l => (image Ψ rep ε l.1, image Ψ rep ε l.2)

variable {Ψ rep}

@[simp] theorem expand_instances (ε : Interaction (ι' ⊕ K)) :
    (expand Ψ rep ε).instances = ε.instances.flatMap (block rep) := rfl

@[simp] theorem expand_links (ε : Interaction (ι' ⊕ K)) :
    (expand Ψ rep ε).links =
      copyLinks rep ε ++ ε.links.map fun l => (image Ψ rep ε l.1, image Ψ rep ε l.2) := rfl

theorem length_expand (ε : Interaction (ι' ⊕ K)) :
    (expand Ψ rep ε).instances.length = offset rep ε ε.instances.length := by
  rw [expand_instances, length_flatMap_eq_sum, offset, widths,
    List.take_of_length_le (by simp)]
  rfl

theorem getElem?_expand {ε : Interaction (ι' ⊕ K)} {n m : Nat} {s : ι' ⊕ K}
    (hs : ε.instances[n]? = some s) (hm : m < width rep s) :
    (expand Ψ rep ε).instances[offset rep ε n + m]? = (block rep s)[m]? :=
  getElem?_flatMap_sum (block rep) ε.instances hs hm

theorem getElem?_expand_inl {ε : Interaction (ι' ⊕ K)} {n : Nat} {j : ι'}
    (hs : ε.instances[n]? = some (.inl j)) :
    (expand Ψ rep ε).instances[offset rep ε n]? = some (.inl j) := by
  have := getElem?_expand (Ψ := Ψ) (rep := rep) hs (m := 0) (by simp)
  simpa [block] using this

theorem getElem?_expand_inr {ε : Interaction (ι' ⊕ K)} {n m : Nat} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) (hm : m < (rep k).instances.length) :
    (expand Ψ rep ε).instances[offset rep ε n + m]? = (rep k).instances[m]?.map .inr := by
  have := getElem?_expand (Ψ := Ψ) (rep := rep) hs (m := m) (by simpa using hm)
  simpa [block] using this

/-- Every instance of the expansion lies in the block of some instance. -/
theorem exists_block {ε : Interaction (ι' ⊕ K)} {N : Nat}
    (hN : N < (expand Ψ rep ε).instances.length) :
    ∃ n s, ε.instances[n]? = some s ∧ ∃ m, m < width rep s ∧ N = offset rep ε n + m :=
  exists_of_lt_length_flatMap (block rep) ε.instances hN

/-- The block of an instance of the staged interaction lies in the expansion. -/
theorem offset_add_lt_length {ε : Interaction (ι' ⊕ K)} {n m : Nat} {s : ι' ⊕ K}
    (hs : ε.instances[n]? = some s) (hm : m < width rep s) :
    offset rep ε n + m < (expand Ψ rep ε).instances.length := by
  rw [length_expand]
  exact offset_add_lt rep hs hm (List.getElem?_eq_some_iff.1 hs).1

variable {Ψ' : ι' → Clause Symbol}

theorem item_expand_inl {ε : Interaction (ι' ⊕ K)} {n : Nat} {j : ι'}
    (hs : ε.instances[n]? = some (.inl j)) (p : Nat) :
    (expand Ψ rep ε).item (direct Ψ' Ψ) ⟨offset rep ε n, p⟩ = (Ψ' j)[p]? := by
  show ((expand Ψ rep ε).instances[offset rep ε n]?).bind (fun i => (direct Ψ' Ψ i)[p]?) = _
  rw [getElem?_expand_inl hs]
  rfl

theorem item_expand_inr {ε : Interaction (ι' ⊕ K)} {n : Nat} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) {u : Occurrence}
    (hu : u.inst < (rep k).instances.length) :
    (expand Ψ rep ε).item (direct Ψ' Ψ) (u.relabel (offset rep ε n + ·)) =
      (rep k).item Ψ u := by
  simp only [Interaction.item, Occurrence.relabel_inst, Occurrence.relabel_pos,
    getElem?_expand_inr hs hu]
  cases (rep k).instances[u.inst]? <;> rfl

theorem image_inl {ε : Interaction (ι' ⊕ K)} {n : Nat} {j : ι'}
    (hs : ε.instances[n]? = some (.inl j)) (p : Nat) :
    image Ψ rep ε ⟨n, p⟩ = ⟨offset rep ε n, p⟩ := by
  simp [image, hs]

theorem image_inr {ε : Interaction (ι' ⊕ K)} {n p : Nat} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) {u : Occurrence}
    (hu : ((rep k).unlinked Ψ)[p]? = some u) :
    image Ψ rep ε ⟨n, p⟩ = u.relabel (offset rep ε n + ·) := by
  simp [image, hs, hu, Occurrence.relabel]

theorem mem_copyLinks {ε : Interaction (ι' ⊕ K)} {l : Link} :
    l ∈ copyLinks rep ε ↔ ∃ n k, ε.instances[n]? = some (.inr k) ∧
      ∃ l' ∈ (rep k).links, l = shiftLink (offset rep ε n) l' := by
  unfold copyLinks
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨n, -, hl⟩
    split at hl
    · rename_i k hk
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      exact ⟨n, k, hk, l', hl', rfl⟩
    · simp at hl
  · rintro ⟨n, k, hk, l', hl', rfl⟩
    refine ⟨n, (List.getElem?_eq_some_iff.1 hk).1, ?_⟩
    simp only [hk]
    exact List.mem_map.2 ⟨l', hl', rfl⟩

/-- The endpoints of an expansion: endpoints of the copies, shifted to their blocks,
and images of endpoints of the staged interaction. -/
theorem mem_endpoints_expand {ε : Interaction (ι' ⊕ K)} {o : Occurrence} :
    o ∈ (expand Ψ rep ε).endpoints ↔
      (∃ n k, ε.instances[n]? = some (.inr k) ∧
        ∃ u ∈ (rep k).endpoints, o = u.relabel (offset rep ε n + ·)) ∨
      ∃ o' ∈ ε.endpoints, o = image Ψ rep ε o' := by
  rw [Interaction.mem_endpoints]
  constructor
  · rintro ⟨l, hl, ho⟩
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨n, k, hk, l', hl', rfl⟩ := mem_copyLinks.1 hl
      refine Or.inl ⟨n, k, hk, ?_⟩
      rcases ho with rfl | rfl
      · exact ⟨l'.1, Interaction.mem_endpoints.2 ⟨l', hl', Or.inl rfl⟩, rfl⟩
      · exact ⟨l'.2, Interaction.mem_endpoints.2 ⟨l', hl', Or.inr rfl⟩, rfl⟩
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      refine Or.inr ?_
      rcases ho with rfl | rfl
      · exact ⟨l'.1, Interaction.mem_endpoints.2 ⟨l', hl', Or.inl rfl⟩, rfl⟩
      · exact ⟨l'.2, Interaction.mem_endpoints.2 ⟨l', hl', Or.inr rfl⟩, rfl⟩
  · rintro (⟨n, k, hk, u, hu, rfl⟩ | ⟨o', ho', rfl⟩)
    · obtain ⟨l', hl', hu⟩ := Interaction.mem_endpoints.1 hu
      refine ⟨shiftLink (offset rep ε n) l',
        List.mem_append_left _ (mem_copyLinks.2 ⟨n, k, hk, l', hl', rfl⟩), ?_⟩
      rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨l', hl', ho'⟩ := Interaction.mem_endpoints.1 ho'
      refine ⟨(image Ψ rep ε l'.1, image Ψ rep ε l'.2),
        List.mem_append_right _ (List.mem_map.2 ⟨l', hl', rfl⟩), ?_⟩
      rcases ho' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

variable [DecidableEq Symbol]

theorem item_staged_inl {ε : Interaction (ι' ⊕ K)} {n : Nat} {j : ι'}
    (hs : ε.instances[n]? = some (.inl j)) (p : Nat) :
    ε.item (staged Ψ' Ψ rep) ⟨n, p⟩ = (Ψ' j)[p]? := by
  simp [Interaction.item, hs, staged]

theorem item_staged_inr {ε : Interaction (ι' ⊕ K)} {n : Nat} {k : K}
    (hs : ε.instances[n]? = some (.inr k)) (p : Nat) :
    ε.item (staged Ψ' Ψ rep) ⟨n, p⟩ = ((rep k).resolvent Ψ)[p]? := by
  simp [Interaction.item, hs, staged]

end Expansion

end Staging

end TranscendentalSyntax
