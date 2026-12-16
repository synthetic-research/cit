import TranscendentalSyntax.Interactions.Variants

/-!
# Variants are renamings

Two clauses are variants (`Clause.Variant`) when each is, up to the order of its items, an instance
of the other. This module proves that variants differ only by a permutation of their items and an
injective renaming of their variables, and records the witness position by position
(`Clause.Renaming`, `Clause.Variant.renaming`).

The proof is a size argument. If `c'` is a permutation of an instance `c.subst ρ` and `c` a
permutation of an instance `c'.subst σ`, then `c` is a permutation of its own instance under
`θ = σ ∘ ρ`. Substitution never decreases the weight of a clause (`Clause.weight`: a variable
weighs one, a symbol two, a pair the sum of its parts), and keeps it only when it maps every
variable of the clause to a variable. A permutation keeps the weight, so `θ`, and hence `ρ`, maps
the variables of `c` to variables. It maps them onto the variables of `c`, which are finitely
many, so it is injective on them (`injective_of_onto`), and `ρ` can be undone on `c`.

Also: a permutation of a list is given by a bijection of positions
(`exists_positions_of_perm`); variants have the same length (`Clause.Variant.length_eq`); and a
clause that no substitution changes, such as a clause without variables, is a variant of exactly
its permutations (`Clause.variant_iff_perm`).

Source: ES2022 takes stars up to renaming of their variables (Section 2.1). The results are
standard facts of first-order terms.
-/

namespace TranscendentalSyntax

universe u v

/-! ## Finite sets of numbers -/

private theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

/-- The members of a list of numbers, without repetition. -/
def dedupNat (l : List Nat) : List Nat :=
  (List.range (l.sum + 1)).filter fun x => decide (x ∈ l)

theorem nodup_dedupNat (l : List Nat) : (dedupNat l).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem mem_dedupNat {l : List Nat} {x : Nat} : x ∈ dedupNat l ↔ x ∈ l := by
  simp only [dedupNat, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (le_sum_of_mem h), h⟩⟩

/-- **Pigeonhole.** A map that sends the members of a finite set of numbers onto that set is
injective on it. -/
theorem injective_of_onto {l : List Nat} {g : Nat → Nat}
    (onto : ∀ z ∈ l, ∃ w ∈ l, g w = z) {x x' : Nat} (hx : x ∈ l) (hx' : x' ∈ l)
    (h : g x = g x') : x = x' := by
  have hW : ∀ y, y ∈ dedupNat l ↔ y ∈ l := fun y => mem_dedupNat
  refine Classical.byContradiction fun hne => ?_
  have hsub : dedupNat l ⊆ ((dedupNat l).erase x').map g := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := onto z ((hW z).1 hz)
    by_cases hwx : w = x'
    · subst hwx
      rw [← h]
      exact List.mem_map_of_mem ((List.mem_erase_of_ne hne).2 ((hW x).2 hx))
    · exact List.mem_map_of_mem ((List.mem_erase_of_ne hwx).2 ((hW w).2 hw))
  have hlen := (nodup_dedupNat l).length_le_of_subset hsub
  rw [List.length_map, List.length_erase_of_mem ((hW x').2 hx')] at hlen
  have hpos : 0 < (dedupNat l).length := List.length_pos_of_mem ((hW x').2 hx')
  omega

/-! ## Positions of a permutation -/

/-- A permutation of a list is given by a bijection of positions, defined on all numbers, that
carries each position of the first list to a position of the second holding the same element,
and positions outside the first list outside the second. -/
theorem exists_positions_of_perm {α : Type u} {l l' : List α} (h : l.Perm l') :
    ∃ f g : Nat → Nat, (∀ k, g (f k) = k) ∧ (∀ k, f (g k) = k) ∧ ∀ k, l'[f k]? = l[k]? := by
  induction h with
  | nil => exact ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons x _ ih =>
    obtain ⟨f, g, hgf, hfg, hget⟩ := ih
    refine ⟨fun k => match k with | 0 => 0 | k + 1 => f k + 1,
      fun k => match k with | 0 => 0 | k + 1 => g k + 1, ?_, ?_, ?_⟩
    · intro k
      cases k <;> simp [hgf]
    · intro k
      cases k <;> simp [hfg]
    · intro k
      cases k <;> simp [hget]
  | swap x y l =>
    refine ⟨fun k => match k with | 0 => 1 | 1 => 0 | k + 2 => k + 2,
      fun k => match k with | 0 => 1 | 1 => 0 | k + 2 => k + 2, ?_, ?_, ?_⟩
    · intro k
      rcases k with _ | _ | k <;> rfl
    · intro k
      rcases k with _ | _ | k <;> rfl
    · intro k
      rcases k with _ | _ | k <;> rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨f₁, g₁, hgf₁, hfg₁, hget₁⟩ := ih₁
    obtain ⟨f₂, g₂, hgf₂, hfg₂, hget₂⟩ := ih₂
    exact ⟨fun k => f₂ (f₁ k), fun k => g₁ (g₂ k), fun k => by simp [hgf₂, hgf₁],
      fun k => by simp [hfg₁, hfg₂], fun k => by rw [hget₂, hget₁]⟩

variable {Symbol : Type v}

/-! ## Variables and weight -/

namespace Term

/-- The variables of a term, in order, with repetitions. -/
def vars : Term Symbol → List Nat
  | .var x => [x]
  | .symbol _ => []
  | .pair a b => a.vars ++ b.vars

/-- A size of terms: a variable weighs one, a symbol two, and a pair the sum of its parts. -/
def weight : Term Symbol → Nat
  | .var _ => 1
  | .symbol _ => 2
  | .pair a b => a.weight + b.weight

/-- A substitution acts on a term through the term's variables only. -/
theorem subst_congr {ρ σ : Nat → Term Symbol} :
    ∀ {t : Term Symbol}, (∀ x ∈ t.vars, ρ x = σ x) → t.subst ρ = t.subst σ
  | .var x, h => h x (by simp [vars])
  | .symbol _, _ => rfl
  | .pair a b, h => by
    simp only [subst_pair]
    rw [subst_congr (fun x hx => h x (by simp [vars, hx])),
      subst_congr (fun x hx => h x (by simp [vars, hx]))]

theorem mem_vars_subst {ρ : Nat → Term Symbol} {y : Nat} :
    ∀ {t : Term Symbol}, y ∈ (t.subst ρ).vars ↔ ∃ x ∈ t.vars, y ∈ (ρ x).vars
  | .var x => by simp [vars]
  | .symbol _ => by simp [vars]
  | .pair a b => by
    simp only [subst_pair, vars, List.mem_append, mem_vars_subst]
    constructor
    · rintro (⟨x, hx, hy⟩ | ⟨x, hx, hy⟩)
      · exact ⟨x, Or.inl hx, hy⟩
      · exact ⟨x, Or.inr hx, hy⟩
    · rintro ⟨x, hx | hx, hy⟩
      · exact Or.inl ⟨x, hx, hy⟩
      · exact Or.inr ⟨x, hx, hy⟩

theorem one_le_weight : ∀ t : Term Symbol, 1 ≤ t.weight
  | .var _ => by simp [weight]
  | .symbol _ => by simp [weight]
  | .pair a _ => by
    have := one_le_weight a
    simp only [weight]
    omega

theorem eq_var_of_weight_eq_one : ∀ {t : Term Symbol}, t.weight = 1 → ∃ y, t = .var y
  | .var y, _ => ⟨y, rfl⟩
  | .symbol _, h => by simp [weight] at h
  | .pair a b, h => by
    have := one_le_weight a
    have := one_le_weight b
    simp only [weight] at h
    omega

theorem weight_le_weight_subst (ρ : Nat → Term Symbol) :
    ∀ t : Term Symbol, t.weight ≤ (t.subst ρ).weight
  | .var x => by simpa [weight] using one_le_weight (ρ x)
  | .symbol _ => Nat.le_refl _
  | .pair a b => by
    have := weight_le_weight_subst ρ a
    have := weight_le_weight_subst ρ b
    simp only [subst_pair, weight]
    omega

theorem weight_lt_weight_subst (ρ : Nat → Term Symbol) {x : Nat} (hx : ∀ y, ρ x ≠ .var y) :
    ∀ {t : Term Symbol}, x ∈ t.vars → t.weight < (t.subst ρ).weight
  | .var z, h => by
    simp only [vars, List.mem_singleton] at h
    subst h
    have h1 := one_le_weight (ρ x)
    have h2 : (ρ x).weight ≠ 1 := fun e => by
      obtain ⟨y, hy⟩ := eq_var_of_weight_eq_one e
      exact hx y hy
    simp only [weight, subst_var]
    omega
  | .symbol _, h => by simp [vars] at h
  | .pair a b, h => by
    simp only [vars, List.mem_append] at h
    have ha := weight_le_weight_subst ρ a
    have hb := weight_le_weight_subst ρ b
    simp only [subst_pair, weight]
    rcases h with h | h
    · have := weight_lt_weight_subst ρ hx h
      omega
    · have := weight_lt_weight_subst ρ hx h
      omega

end Term

namespace Item

/-- The variables of an item. -/
def vars : Item Symbol → List Nat
  | .term t => t.vars
  | .literal a => a.arg.vars

/-- The weight of an item: that of its term, or of its literal's argument. -/
def weight : Item Symbol → Nat
  | .term t => t.weight
  | .literal a => a.arg.weight

theorem subst_congr {ρ σ : Nat → Term Symbol} {x : Item Symbol}
    (h : ∀ y ∈ x.vars, ρ y = σ y) : x.subst ρ = x.subst σ := by
  cases x with
  | term t => simp [subst, Term.subst_congr (t := t) h]
  | literal a => simp [subst, Literal.subst, Term.subst_congr (t := a.arg) h]

theorem mem_vars_subst {ρ : Nat → Term Symbol} {y : Nat} {x : Item Symbol} :
    y ∈ (x.subst ρ).vars ↔ ∃ z ∈ x.vars, y ∈ (ρ z).vars := by
  cases x <;> simp [subst, vars, Literal.subst, Term.mem_vars_subst]

theorem weight_le_weight_subst (ρ : Nat → Term Symbol) (x : Item Symbol) :
    x.weight ≤ (x.subst ρ).weight := by
  cases x <;> simp [subst, weight, Literal.subst, Term.weight_le_weight_subst]

theorem weight_lt_weight_subst (ρ : Nat → Term Symbol) {z : Nat} (hz : ∀ y, ρ z ≠ .var y)
    {x : Item Symbol} (h : z ∈ x.vars) : x.weight < (x.subst ρ).weight := by
  cases x with
  | term t => exact Term.weight_lt_weight_subst ρ hz (t := t) h
  | literal a => exact Term.weight_lt_weight_subst ρ hz (t := a.arg) h

end Item

namespace Clause

/-- The variables of a clause, in order, with repetitions. -/
def vars (c : Clause Symbol) : List Nat :=
  c.flatMap Item.vars

/-- The weight of a clause: the sum of the weights of its items. -/
def weight (c : Clause Symbol) : Nat :=
  (c.map Item.weight).sum

theorem mem_vars {c : Clause Symbol} {y : Nat} : y ∈ c.vars ↔ ∃ x ∈ c, y ∈ x.vars := by
  simp [vars]

theorem Perm.weight_eq {c c' : Clause Symbol} (h : c.Perm c') : c.weight = c'.weight :=
  List.Perm.sum_nat (h.map _)

theorem weight_le_weight_subst (ρ : Nat → Term Symbol) (c : Clause Symbol) :
    c.weight ≤ (c.subst ρ).weight := by
  induction c with
  | nil => simp [weight, subst]
  | cons x c ih =>
    have := Item.weight_le_weight_subst ρ x
    simp only [weight, subst, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem weight_lt_weight_subst (ρ : Nat → Term Symbol) {z : Nat} (hz : ∀ y, ρ z ≠ .var y)
    {c : Clause Symbol} (h : z ∈ c.vars) : c.weight < (c.subst ρ).weight := by
  induction c with
  | nil => simp [vars] at h
  | cons x c ih =>
    simp only [vars, List.flatMap_cons, List.mem_append] at h
    have hx := Item.weight_le_weight_subst ρ x
    have hc := weight_le_weight_subst ρ c
    simp only [weight, subst, List.map_cons, List.sum_cons] at hc ⊢
    rcases h with h | h
    · have := Item.weight_lt_weight_subst ρ hz h
      omega
    · have := ih h
      simp only [weight, subst] at this
      omega

/-- **A clause instantiated to a permutation of itself is renamed.** The substitution maps every
variable of the clause to a variable, injectively on the variables of the clause. -/
theorem renamed_of_perm {c : Clause Symbol} {θ : Nat → Term Symbol}
    (h : (c.subst θ).Perm c) :
    (∀ x ∈ c.vars, ∃ y, θ x = .var y) ∧
      ∀ x ∈ c.vars, ∀ x' ∈ c.vars, θ x = θ x' → x = x' := by
  have hvar : ∀ x ∈ c.vars, ∃ y, θ x = .var y := by
    intro x hx
    refine Classical.byContradiction fun hne => ?_
    have hlt := weight_lt_weight_subst θ (fun y hy => hne ⟨y, hy⟩) hx
    have heq := Perm.weight_eq h
    omega
  refine ⟨hvar, ?_⟩
  let g : Nat → Nat := fun x => match θ x with
    | .var y => y
    | _ => 0
  have hg : ∀ x ∈ c.vars, θ x = .var (g x) := by
    intro x hx
    obtain ⟨y, hy⟩ := hvar x hx
    simp [g, hy]
  have onto : ∀ z ∈ c.vars, ∃ w ∈ c.vars, g w = z := by
    intro z hz
    have hz' : z ∈ (c.subst θ).vars := by
      obtain ⟨x, hx, hzx⟩ := mem_vars.1 hz
      exact mem_vars.2 ⟨x, h.symm.mem_iff.1 hx, hzx⟩
    obtain ⟨x, hx, hzx⟩ := mem_vars.1 hz'
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 (by simpa [subst] using hx)
    obtain ⟨w, hw, hzw⟩ := Item.mem_vars_subst.1 hzx
    have hwc : w ∈ c.vars := mem_vars.2 ⟨x₀, hx₀, hw⟩
    rw [hg w hwc] at hzw
    simp only [Term.vars, List.mem_singleton] at hzw
    exact ⟨w, hwc, hzw.symm⟩
  intro x hx x' hx' hθ
  have : g x = g x' := by
    have := (hg x hx).symm.trans (hθ.trans (hg x' hx'))
    injection this
  exact injective_of_onto onto hx hx' this

end Clause

/-! ## Renamings of clauses -/

/-- A renaming of a clause `c` into `c'`: a bijection of positions, defined on all numbers, that
carries each item of `c` to its image under the substitution `forward`, and a substitution
`backward` that undoes `forward` on the items of `c`. -/
structure Clause.Renaming (c c' : Clause Symbol) where
  /-- Where each position of `c` goes. -/
  pos : Nat → Nat
  /-- The inverse bijection of positions. -/
  posInv : Nat → Nat
  posInv_pos : ∀ k, posInv (pos k) = k
  pos_posInv : ∀ k, pos (posInv k) = k
  /-- The renaming of variables. -/
  forward : Nat → Term Symbol
  /-- Its inverse on the variables of `c`. -/
  backward : Nat → Term Symbol
  getElem?_pos : ∀ k, c'[pos k]? = c[k]?.map (Item.subst forward)
  backward_forward : ∀ x ∈ c, (x.subst forward).subst backward = x

namespace Clause.Renaming

variable {c c' : Clause Symbol}

theorem getElem?_posInv (R : Clause.Renaming c c') (k : Nat) :
    c[R.posInv k]? = c'[k]?.map (Item.subst R.backward) := by
  have h := R.getElem?_pos (R.posInv k)
  rw [R.pos_posInv] at h
  rw [h]
  cases hk : c[R.posInv k]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.some.injEq]
    exact (R.backward_forward x (List.mem_of_getElem? hk)).symm

/-- The inverse renaming. -/
def symm (R : Clause.Renaming c c') : Clause.Renaming c' c where
  pos := R.posInv
  posInv := R.pos
  posInv_pos := R.pos_posInv
  pos_posInv := R.posInv_pos
  forward := R.backward
  backward := R.forward
  getElem?_pos := R.getElem?_posInv
  backward_forward y hy := by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
    have h := R.getElem?_posInv k
    rw [hk] at h
    obtain ⟨x, hx, hxy⟩ := Option.map_eq_some_iff.1 (R.getElem?_pos (R.posInv k) ▸
      (by rw [R.pos_posInv, hk]) : (c[R.posInv k]?).map (Item.subst R.forward) = some y)
    rw [← hxy, R.backward_forward x (List.mem_of_getElem? hx)]

end Clause.Renaming

/-- **Variants are renamings**: two variants differ by a permutation of their items and a renaming
of their variables that is injective on the variables of the first. -/
theorem Clause.Variant.renaming {c c' : Clause Symbol} (h : Clause.Variant c c') :
    Nonempty (Clause.Renaming c c') := by
  classical
  obtain ⟨⟨ρ, hρ⟩, ⟨σ, hσ⟩⟩ := h
  let θ : Nat → Term Symbol := fun x => (ρ x).subst σ
  have hθ : (c.subst θ).Perm c := by
    have : c.subst θ = (c.subst ρ).subst σ := (Clause.subst_subst ρ σ c).symm
    rw [this]
    exact (hρ.map (Item.subst σ)).trans hσ
  obtain ⟨hvar, hinj⟩ := Clause.renamed_of_perm hθ
  -- `ρ` maps the variables of `c` to variables, injectively.
  have hρvar : ∀ x ∈ c.vars, ∃ y, ρ x = .var y := by
    intro x hx
    obtain ⟨y, hy⟩ := hvar x hx
    cases hρx : ρ x with
    | var z => exact ⟨z, rfl⟩
    | symbol s => simp [θ, hρx] at hy
    | pair a b => simp [θ, hρx] at hy
  have hρinj : ∀ x ∈ c.vars, ∀ x' ∈ c.vars, ρ x = ρ x' → x = x' := by
    intro x hx x' hx' h
    exact hinj x hx x' hx' (by simp [θ, h])
  -- Undo `ρ` on the variables of `c`.
  let back : Nat → Term Symbol := fun z =>
    if hz : ∃ x ∈ c.vars, ρ x = .var z then .var (Classical.choose hz) else .var z
  have hback : ∀ x ∈ c.vars, (ρ x).subst back = .var x := by
    intro x hx
    obtain ⟨z, hz⟩ := hρvar x hx
    have hex : ∃ x ∈ c.vars, ρ x = .var z := ⟨x, hx, hz⟩
    rw [hz, Term.subst_var]
    simp only [back]
    split
    · rename_i hex'
      obtain ⟨hm, hc⟩ := Classical.choose_spec hex'
      rw [hρinj _ hm x hx (hc.trans hz.symm)]
    · contradiction
  obtain ⟨f, g, hgf, hfg, hget⟩ := exists_positions_of_perm hρ
  refine ⟨{
      pos := f
      posInv := g
      posInv_pos := hgf
      pos_posInv := hfg
      forward := ρ
      backward := back
      getElem?_pos := ?_
      backward_forward := ?_ }⟩
  · intro k
    rw [hget]
    simp [Clause.subst]
  · intro x hx
    rw [Item.subst_comp]
    refine (Item.subst_congr fun y hy => ?_).trans (Item.subst_var x)
    exact hback y (Clause.mem_vars.2 ⟨x, hx, hy⟩)

/-! ## Lengths and clauses without variables -/

namespace Clause

variable {Symbol : Type v}

theorem InstanceOf.length_eq {c c' : Clause Symbol} (h : InstanceOf c c') :
    c.length = c'.length := by
  obtain ⟨ρ, hρ⟩ := h
  rw [← hρ.length_eq]
  simp [Clause.subst]

/-- Variants have the same length. -/
theorem Variant.length_eq {c c' : Clause Symbol} (h : Variant c c') : c.length = c'.length :=
  h.1.length_eq

/-- A clause that no substitution changes, such as a clause without variables, has as instances
only its permutations. -/
theorem InstanceOf.perm_of_subst_eq {c c' : Clause Symbol} (hc : ∀ ρ, c.subst ρ = c)
    (h : InstanceOf c c') : c.Perm c' := by
  obtain ⟨ρ, hρ⟩ := h
  rwa [hc ρ] at hρ

/-- Two clauses that no substitution changes are variants exactly when they are permutations of
each other. -/
theorem variant_iff_perm {c c' : Clause Symbol} (hc : ∀ ρ, c.subst ρ = c) :
    Variant c c' ↔ c.Perm c' :=
  ⟨fun h => h.1.perm_of_subst_eq hc, Variant.of_perm⟩

end Clause

end TranscendentalSyntax
