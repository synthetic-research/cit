import TranscendentalSyntax.Interactions.Literals

/-!
# Interactions

An *interaction* over a family of clauses `P : ι → Clause Symbol` is finite data:

* its *instances*, a list of indices `i₀, …, iₖ` into the family: instance `n`
  is a copy of the clause `P iₙ`;
* its *links*, a list of pairs of occurrences, where an *occurrence* is an
  instance number and a position in that instance's clause.

Instance `n` renames its variable `x` to `slot n x`. Since `slot` is
injective, distinct instances share no variable.

An interaction is *admissible on the symbols `A`* when it has an instance,
each link joins two complementary literals whose symbol is in `A`, no
occurrence is in two links and no link joins an occurrence to itself, and the
multigraph on the instances with one edge per link is connected. Loops and
parallel links are allowed. In ES2022 these are the ray-injective diagrams on
`A` (Definitions 2.14 and 2.16).
-/

namespace TranscendentalSyntax

universe u v

/-- Instance `n` of an interaction renames its variable `x` to `slot n x`. -/
def slot (n x : Nat) : Nat := 2 ^ n * (2 * x + 1)

private theorem two_pow_succ_mul (m y : Nat) :
    2 ^ (m + 1) * (2 * y + 1) = 2 * (2 ^ m * (2 * y + 1)) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]

/-- Distinct instances, or distinct variables, give distinct slots. -/
theorem slot_injective : ∀ {n m x y : Nat}, slot n x = slot m y → n = m ∧ x = y
  | 0, 0, x, y, h => by
      simp only [slot, Nat.pow_zero, Nat.one_mul] at h
      exact ⟨rfl, by omega⟩
  | 0, m + 1, x, y, h => by
      simp only [slot, Nat.pow_zero, Nat.one_mul, two_pow_succ_mul] at h
      generalize 2 ^ m * (2 * y + 1) = z at h
      omega
  | n + 1, 0, x, y, h => by
      simp only [slot, Nat.pow_zero, Nat.one_mul, two_pow_succ_mul] at h
      generalize 2 ^ n * (2 * x + 1) = z at h
      omega
  | n + 1, m + 1, x, y, h => by
      simp only [slot, two_pow_succ_mul] at h
      have h' : slot n x = slot m y := by
        simp only [slot]
        omega
      obtain ⟨hn, hx⟩ := slot_injective h'
      exact ⟨by rw [hn], hx⟩

theorem slot_inj {n m x y : Nat} : slot n x = slot m y ↔ n = m ∧ x = y :=
  ⟨slot_injective, fun ⟨hn, hx⟩ => by rw [hn, hx]⟩

/-- An occurrence: an instance number and a position in that instance's clause. -/
structure Occurrence where
  inst : Nat
  pos : Nat
  deriving DecidableEq, Repr

/-- Move an occurrence to another instance number. -/
def Occurrence.relabel (f : Nat → Nat) (o : Occurrence) : Occurrence :=
  ⟨f o.inst, o.pos⟩

@[simp] theorem Occurrence.relabel_inst (f : Nat → Nat) (o : Occurrence) :
    (o.relabel f).inst = f o.inst := rfl

@[simp] theorem Occurrence.relabel_pos (f : Nat → Nat) (o : Occurrence) :
    (o.relabel f).pos = o.pos := rfl

theorem Occurrence.eq_mk {o : Occurrence} {n p : Nat} (h₁ : o.inst = n) (h₂ : o.pos = p) :
    o = ⟨n, p⟩ := by
  cases o
  cases h₁
  cases h₂
  rfl

/-- A link joins two occurrences. -/
abbrev Link := Occurrence × Occurrence

/-- An interaction: a list of instances, indices into a family of clauses, and a
list of links between their occurrences. -/
structure Interaction (ι : Type u) where
  instances : List ι
  links : List Link

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

/-- The item at an occurrence, if the occurrence exists. -/
def item (P : ι → Clause Symbol) (δ : Interaction ι) (o : Occurrence) :
    Option (Item Symbol) :=
  δ.instances[o.inst]?.bind fun i => (P i)[o.pos]?

/-- The literal at an occurrence, if the occurrence exists and holds a literal. -/
def literal (P : ι → Clause Symbol) (δ : Interaction ι) (o : Occurrence) :
    Option (Literal Symbol) :=
  (δ.item P o).bind Item.literal?

/-- The occurrences that links join, each link contributing both ends. -/
def endpoints (δ : Interaction ι) : List Occurrence :=
  δ.links.flatMap fun l => [l.1, l.2]

/-- Two occurrences are linked when a link joins them, in either order. -/
def Linked (δ : Interaction ι) (o o' : Occurrence) : Prop :=
  (o, o') ∈ δ.links ∨ (o', o) ∈ δ.links

theorem Linked.symm {δ : Interaction ι} {o o' : Occurrence} (h : δ.Linked o o') :
    δ.Linked o' o :=
  Or.symm h

/-- Two instances are adjacent when a link joins them. -/
def Adjacent (δ : Interaction ι) (n m : Nat) : Prop :=
  ∃ l ∈ δ.links, (l.1.inst = n ∧ l.2.inst = m) ∨ (l.1.inst = m ∧ l.2.inst = n)

/-- Reachability along links between instances. -/
inductive Reaches (δ : Interaction ι) : Nat → Nat → Prop
  | refl (n : Nat) : Reaches δ n n
  | tail {n m k : Nat} : Reaches δ n m → δ.Adjacent m k → Reaches δ n k

/-- Admissibility on the symbols `A`: at least one instance; each link joins two
complementary literals whose symbol is in `A`; no occurrence is in two links and no
link joins an occurrence to itself; and every instance is reachable from the first. -/
structure Admissible (P : ι → Clause Symbol) (A : Symbol → Prop) (δ : Interaction ι) :
    Prop where
  nonempty : δ.instances ≠ []
  complementary : ∀ l ∈ δ.links, ∃ a b, δ.literal P l.1 = some a ∧
    δ.literal P l.2 = some b ∧ A a.symbol ∧ a.Complementary b
  disjoint : δ.endpoints.Nodup
  connected : ∀ n < δ.instances.length, δ.Reaches 0 n

/-- All occurrences of an interaction, by instance and then by position. -/
def occurrences (P : ι → Clause Symbol) (δ : Interaction ι) : List Occurrence :=
  (List.range δ.instances.length).flatMap fun n =>
    match δ.instances[n]? with
    | some i => (List.range (P i).length).map fun k => ⟨n, k⟩
    | none => []

/-- The occurrences no link joins, by instance and then by position. -/
def unlinked (P : ι → Clause Symbol) (δ : Interaction ι) : List Occurrence :=
  (δ.occurrences P).filter fun o => !(δ.endpoints.contains o)

end Interaction

end TranscendentalSyntax
