import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Sources.ES2022
import TranscendentalSyntax.Terms.Unification.Obstructions

/-!
# Shared variables and shared rays: the premises of the compositional statements

ES2022 restricts its compositional statements by the variables that two or three constellations
share (Definition 3.15), and Eng's thesis by the rays they share (§64.7). The paper checks these
premises by hand (Section `sec:audit`, *Premises read by hand*). This module states both
definitions as printed, under the readings below, and proves the facts the audit uses.

**Shared variables** (ES2022, Definition 3.15, p. 28): "Variables are written `X^i_j` where `i`
is an index of star and `j` an index of ray within that star. We write `acc^A_{Φω}(X^i_j, Φ)` for
a constellation `Φ ⊆ Φω` and a set of colours `A ⊆ C` when there is an edge path `e₁, ..., eₙ` in
`D[Φω; A]` from some `φ ∈ Φ` to `Φω[i]` such that `ℓ(eₙ) = r ⋈ r′` with `r′ ∈ Φω[i]` and
`X ∈ vars(r′)`. We define the set of variables shared by two constellations `Φ₁` and `Φ₂` w.r.t. a
set of colours `A ⊆ C` as the set `Φ₁ ⋒_A Φ₂` such that we have `X^i_j ∈ Φ₁ ⋒_A Φ₂` when
`acc^A_{Φ₁⊎Φ₂}(X^i_j, Φ₁)` and `acc^A_{Φ₁⊎Φ₂}(X^i_j, Φ₂)`. We generalise the notation to the set
of variables shared by `n` constellations with the associative notation
`Φ₁ ⋒_A ⋯ ⋒_A Φₙ := ⋂_{1≤i,j≤n} Φᵢ ⋒_A Φⱼ`." Read as follows.

* A variable `X^i_j` of a constellation is a variable of the ray at position `j` of star `i`
  (`Variable`, `Variable.Of`); `vars(r)` are the variables of the underlying term of `r`
  (`Ray.HasVariable`).
* An edge path is a walk with at least one edge in the dependency graph (`Walk`), and the ray
  `r′` of `Φω[i]` is the ray at the end of its last edge. Other readings (paths that repeat no
  vertex; `r′` the ray at position `j`) are not stated here.
* A sub-constellation `Φ ⊆ Φω` is a set of indices of `Φω` (`Accessible`); for `Φ₁ ⊎ Φ₂` these
  are the left and the right indices.
* The `n`-ary set is computed inside the union of the `n` constellations: `X ∈ Φᵢ ⋒_A Φⱼ` when
  `X` is accessible from `Φᵢ` and from `Φⱼ` in `D[Φ₁ ⊎ ⋯ ⊎ Φₙ; A]` (`SharedVariableIn`,
  `SharedVariable₃`). As printed, `Φᵢ ⋒_A Φⱼ` is a set of variables of `Φᵢ ⊎ Φⱼ`, and the
  intersection of sets of variables of different unions identifies nothing; read with
  variables identified by their star, it would be empty for three constellations whatever they
  are. ES2022's proof of Theorem 5.20 reads it in the union of the three ("the set of paths
  reaching `x_ij` in `D[Φ₁ ⊎ Φ₂ ⊎ Φ₃; A]`").

**Shared rays** (thesis, §64.4 and §64.7, p. 301). The interaction map `IM_C(Φ)` has as vertices
the positions `(i, j)` of the coloured rays whose colours are in `C`, and an edge
`{(i, j), (i′, j′)}` "when `Φ[i][j]` and `Φ[i][j′]` are linked in `D[Φ; C]`; or `i = i′` (in order
to travel from one star to another)" (`MapEdge`). The printed `Φ[i][j′]` is read as `Φ[i′][j′]`,
and an edge joins two different positions. The rays shared by `Φ₁, …, Φₙ` are
"`{(ΣΦᵢ)[i][j] | (ΣΦᵢ)[i][j]` is reachable from some `Φᵢ[k][l]` for all `1 ≤ i ≤ n` in `IM_C(Φ)`
with a non-empty path`}`", with `Φ` read as `ΣΦᵢ` (`SharedRayIn`, `NoSharedRays`,
`NoSharedRays₃`), as the paper does (Section `sec:audit`); a path is a walk.

What is proved:

* nothing is shared with the empty constellation (`noSharedVariables_empty`,
  `noSharedRays_empty`): ES2022's proof of Theorem 3.18 takes `Φ′ := ∅`, "in this case we
  trivially have `Φ ⋒_{A∪B} ∅ = ∅`", and so does the thesis's proof of its Theorem 64.10;
* constellations without variables share no variable (`noSharedVariables_of_ground`,
  `noSharedVariables₃_of_ground`): the paper's reading that every ground witness meets ES2022's
  premises;
* nothing is shared across a part that links nothing outside itself (`Separated`): two
  constellations with no link across share no variable and no ray
  (`NoLinkAcross.noSharedVariables`, `NoLinkAcross.noSharedRays`), and three constellations of
  which one links nothing outside itself share no variable and no ray
  (`noSharedVariables₃_of_separated`, `noSharedRays₃_of_separated`). These are the paper's
  surrogates (an inert third party; no ray of `Φ_a` dual to a ray of `Φ_b`, its F26 and F27), now
  proved to meet the premises as read here.
-/

namespace TranscendentalSyntax

namespace ES2022

universe u v v₁ v₂ v₃

variable {Symbol : Type u}

/-! ## Variables of rays and of constellations -/

/-- `X ∈ vars(r)`: the variable `x` occurs in the underlying term of the ray. -/
def Ray.HasVariable (r : Ray Symbol) (x : Nat) : Prop :=
  UnificationObstructions.Occurs x r.underlying

/-- A constellation without variables: no ray of any star has a variable. -/
def Ground {ι : Type v} (Φ : ι → Star Symbol) : Prop :=
  ∀ (i : ι) (j : Nat) (r : Ray Symbol), (Φ i)[j]? = some r → ∀ x, ¬ r.HasVariable x

/-- A variable `X^i_j` (ES2022, Definition 3.15): the variable `name` of the ray at position
`position` of star `star`. -/
structure Variable (ι : Type v) where
  star : ι
  position : Nat
  name : Nat

/-- `X^i_j` is a variable of the constellation: the ray at position `j` of star `i` has it. -/
def Variable.Of {ι : Type v} (Φ : ι → Star Symbol) (x : Variable ι) : Prop :=
  ∃ r, (Φ x.star)[x.position]? = some r ∧ r.HasVariable x.name

theorem Ground.not_of {ι : Type v} {Φ : ι → Star Symbol} (h : Ground Φ) (x : Variable ι) :
    ¬ x.Of Φ := by
  rintro ⟨r, hr, hx⟩
  exact h _ _ r hr _ hx

/-! ## Walks in the dependency graph -/

section Walks

variable {ι : Type v} (Φ : ι → Star Symbol) (A : Colour Symbol → Prop)

/-- A walk with at least one edge in the dependency graph `D[Φ; A]` from star `k`, whose last edge
ends at the ray at position `j` of star `i`. -/
inductive Walk (k : ι) : ι → Nat → Prop
  | edge {j : Nat} {i : ι} {j' : Nat} : DependencyEdge Φ A k j i j' → Walk k i j'
  | step {i₀ : ι} {j₀ j₁ : Nat} {i : ι} {j' : Nat} : Walk k i₀ j₀ →
      DependencyEdge Φ A i₀ j₁ i j' → Walk k i j'

/-- `acc^A_{Φω}(X^i_j, Φ)` (ES2022, Definition 3.15), with `Φω` the constellation `Φ` here and the
sub-constellation given by the set `P` of its indices: a walk in `D[Φ; A]` from a star in `P` to
star `i`, whose last edge ends at a ray of star `i` that has the variable. -/
def Accessible (P : ι → Prop) (x : Variable ι) : Prop :=
  ∃ k, P k ∧ ∃ j', Walk Φ A k x.star j' ∧
    ∃ r, (Φ x.star)[j']? = some r ∧ r.HasVariable x.name

/-- The variables shared by the sub-constellations `P` and `Q` of `Φ`, inside `Φ`: those accessible
from both. -/
def SharedVariableIn (P Q : ι → Prop) (x : Variable ι) : Prop :=
  x.Of Φ ∧ Accessible Φ A P x ∧ Accessible Φ A Q x

/-- A set of indices is separated in `D[Φ; A]`: no ray of a star in it is dual for `A` to a ray
of a star outside it. -/
def Separated (P : ι → Prop) : Prop :=
  ∀ i j i' j', DependencyEdge Φ A i j i' j' → (P i ↔ P i')

variable {Φ A}

theorem DependencyEdge.symm {i : ι} {j : Nat} {i' : ι} {j' : Nat}
    (h : DependencyEdge Φ A i j i' j') : DependencyEdge Φ A i' j' i j := by
  obtain ⟨r, r', hr, hr', hd⟩ := h
  exact ⟨r', r, hr', hr, hd.symm⟩

/-- A walk from a separated set stays in it, and one from outside stays outside. -/
theorem Walk.mem_iff {P : ι → Prop} (hP : Separated Φ A P) {k i : ι} {j : Nat}
    (h : Walk Φ A k i j) : P k ↔ P i := by
  induction h with
  | edge he => exact hP _ _ _ _ he
  | step _ he ih => exact ih.trans (hP _ _ _ _ he)

/-- A variable accessible from a separated set is in a star of it. -/
theorem Accessible.mem {P Q : ι → Prop} (hP : Separated Φ A P) {x : Variable ι}
    (h : Accessible Φ A Q x) (hQ : ∀ k, Q k → P k) : P x.star := by
  obtain ⟨k, hk, j', hw, -⟩ := h
  exact (hw.mem_iff hP).mp (hQ k hk)

/-- A variable accessible from outside a separated set is outside it. -/
theorem Accessible.not_mem {P Q : ι → Prop} (hP : Separated Φ A P) {x : Variable ι}
    (h : Accessible Φ A Q x) (hQ : ∀ k, Q k → ¬ P k) : ¬ P x.star := by
  obtain ⟨k, hk, j', hw, -⟩ := h
  exact fun hx => hQ k hk ((hw.mem_iff hP).mpr hx)

/-- Nothing is accessible from an empty sub-constellation. -/
theorem not_accessible_of_empty {P : ι → Prop} (hP : ∀ k, ¬ P k) (x : Variable ι) :
    ¬ Accessible Φ A P x := by
  rintro ⟨k, hk, -⟩
  exact hP k hk

/-- No variable is shared by a separated set and a set outside it. -/
theorem not_sharedVariableIn_of_separated {P Q R : ι → Prop} (hP : Separated Φ A P)
    (hQ : ∀ k, Q k → P k) (hR : ∀ k, R k → ¬ P k) (x : Variable ι) :
    ¬ SharedVariableIn Φ A Q R x := by
  rintro ⟨-, hq, hr⟩
  exact hr.not_mem hP hR (hq.mem hP hQ)

end Walks

/-! ## The parts of a union -/

/-- The indices of the left constellation in `Φ ⊎ Φ′`. -/
def Left {ι : Type v₁} {ι' : Type v₂} : ι ⊕ ι' → Prop
  | .inl _ => True
  | .inr _ => False

/-- The indices of the right constellation in `Φ ⊎ Φ′`. -/
def Right {ι : Type v₁} {ι' : Type v₂} : ι ⊕ ι' → Prop
  | .inl _ => False
  | .inr _ => True

/-- The indices of each of the three constellations in `Φ₁ ⊎ (Φ₂ ⊎ Φ₃)`. -/
def Third {ι₁ : Type v₁} {ι₂ : Type v₂} {ι₃ : Type v₃} :
    Fin 3 → ι₁ ⊕ ι₂ ⊕ ι₃ → Prop
  | 0, i => Left i
  | 1, i => ∃ b, i = .inr (.inl b)
  | 2, i => ∃ c, i = .inr (.inr c)

theorem Third.disjoint {ι₁ : Type v₁} {ι₂ : Type v₂} {ι₃ : Type v₃} {a b : Fin 3} (hab : a ≠ b)
    (i : ι₁ ⊕ ι₂ ⊕ ι₃) (ha : Third a i) (hb : Third b i) : False := by
  match a, b, i, ha, hb with
  | 0, 0, _, _, _ => exact hab rfl
  | 1, 1, _, _, _ => exact hab rfl
  | 2, 2, _, _, _ => exact hab rfl
  | 0, 1, .inl _, _, ⟨_, h⟩ => cases h
  | 0, 2, .inl _, _, ⟨_, h⟩ => cases h
  | 1, 0, .inl _, ⟨_, h⟩, _ => cases h
  | 2, 0, .inl _, ⟨_, h⟩, _ => cases h
  | 0, 1, .inr _, h, _ => exact h
  | 0, 2, .inr _, h, _ => exact h
  | 1, 0, .inr _, _, h => exact h
  | 2, 0, .inr _, _, h => exact h
  | 1, 2, _, ⟨_, h⟩, ⟨_, h'⟩ => subst h; cases h'
  | 2, 1, _, ⟨_, h⟩, ⟨_, h'⟩ => subst h; cases h'

/-! ## Shared variables (ES2022, Definition 3.15) -/

section SharedVariables

/-- `X^i_j ∈ Φ₁ ⋒_A Φ₂` (ES2022, Definition 3.15): a variable of `Φ₁ ⊎ Φ₂` accessible in
`D[Φ₁ ⊎ Φ₂; A]` from `Φ₁` and from `Φ₂`. -/
def SharedVariable {ι₁ : Type v₁} {ι₂ : Type v₂} (Φ₁ : ι₁ → Star Symbol) (Φ₂ : ι₂ → Star Symbol)
    (A : Colour Symbol → Prop) (x : Variable (ι₁ ⊕ ι₂)) : Prop :=
  SharedVariableIn (union Φ₁ Φ₂) A Left Right x

/-- The premise `Φ₁ ⋒_A Φ₂ = ∅`. -/
def NoSharedVariables {ι₁ : Type v₁} {ι₂ : Type v₂} (Φ₁ : ι₁ → Star Symbol)
    (Φ₂ : ι₂ → Star Symbol) (A : Colour Symbol → Prop) : Prop :=
  ∀ x, ¬ SharedVariable Φ₁ Φ₂ A x

/-- `X^i_j ∈ Φ₁ ⋒_A Φ₂ ⋒_A Φ₃ = ⋂_{1≤a,b≤3} Φₐ ⋒_A Φ_b` (ES2022, Definition 3.15), each
`Φₐ ⋒_A Φ_b` computed inside `Φ₁ ⊎ Φ₂ ⊎ Φ₃`. -/
def SharedVariable₃ {ι₁ : Type v₁} {ι₂ : Type v₂} {ι₃ : Type v₃} (Φ₁ : ι₁ → Star Symbol)
    (Φ₂ : ι₂ → Star Symbol) (Φ₃ : ι₃ → Star Symbol) (A : Colour Symbol → Prop)
    (x : Variable (ι₁ ⊕ ι₂ ⊕ ι₃)) : Prop :=
  ∀ a b : Fin 3, SharedVariableIn (union Φ₁ (union Φ₂ Φ₃)) A (Third a) (Third b) x

/-- The premise `Φ₁ ⋒_A Φ₂ ⋒_A Φ₃ = ∅`. -/
def NoSharedVariables₃ {ι₁ : Type v₁} {ι₂ : Type v₂} {ι₃ : Type v₃} (Φ₁ : ι₁ → Star Symbol)
    (Φ₂ : ι₂ → Star Symbol) (Φ₃ : ι₃ → Star Symbol) (A : Colour Symbol → Prop) : Prop :=
  ∀ x, ¬ SharedVariable₃ Φ₁ Φ₂ Φ₃ A x

variable {ι₁ : Type v₁} {ι₂ : Type v₂} {ι₃ : Type v₃}

/-- The intersection over all pairs is accessibility from each of the three. -/
theorem sharedVariable₃_iff {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol}
    {Φ₃ : ι₃ → Star Symbol} {A : Colour Symbol → Prop} {x : Variable (ι₁ ⊕ ι₂ ⊕ ι₃)} :
    SharedVariable₃ Φ₁ Φ₂ Φ₃ A x ↔
      x.Of (union Φ₁ (union Φ₂ Φ₃)) ∧
        ∀ a : Fin 3, Accessible (union Φ₁ (union Φ₂ Φ₃)) A (Third a) x := by
  constructor
  · intro h
    exact ⟨(h 0 0).1, fun a => (h a a).2.1⟩
  · rintro ⟨hx, h⟩ a b
    exact ⟨hx, h a, h b⟩

/-- **Nothing is shared with the empty constellation**: `Φ ⋒_A ∅ = ∅`, as ES2022's proof of
Theorem 3.18 says. -/
theorem noSharedVariables_empty (Φ : ι₁ → Star Symbol) (A : Colour Symbol → Prop) :
    NoSharedVariables Φ empty A := by
  rintro x ⟨-, -, k, hk, -⟩
  cases k with
  | inl _ => exact hk
  | inr e => exact e.elim

/-- **Constellations without variables share no variable.** -/
theorem noSharedVariables_of_ground {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol}
    (h : Ground (union Φ₁ Φ₂)) (A : Colour Symbol → Prop) : NoSharedVariables Φ₁ Φ₂ A :=
  fun x hx => h.not_of x hx.1

/-- **Three constellations without variables share no variable.** -/
theorem noSharedVariables₃_of_ground {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol}
    {Φ₃ : ι₃ → Star Symbol} (h : Ground (union Φ₁ (union Φ₂ Φ₃))) (A : Colour Symbol → Prop) :
    NoSharedVariables₃ Φ₁ Φ₂ Φ₃ A :=
  fun x hx => h.not_of x (hx 0 0).1

/-- No link across: no ray of `Φ₁` is dual for `A` to a ray of `Φ₂`. -/
def NoLinkAcross (Φ₁ : ι₁ → Star Symbol) (Φ₂ : ι₂ → Star Symbol) (A : Colour Symbol → Prop) :
    Prop :=
  ∀ i j i' j', ¬ DependencyEdge (union Φ₁ Φ₂) A (.inl i) j (.inr i') j'

/-- With no link across, the left constellation is separated in the union. -/
theorem NoLinkAcross.separated {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol}
    {A : Colour Symbol → Prop} (h : NoLinkAcross Φ₁ Φ₂ A) : Separated (union Φ₁ Φ₂) A Left := by
  intro i j i' j' he
  cases i with
  | inl a =>
      cases i' with
      | inl _ => exact Iff.rfl
      | inr b => exact absurd he (h a j b j')
  | inr a =>
      cases i' with
      | inl b => exact absurd he.symm (h b j' a j)
      | inr _ => exact Iff.rfl

/-- **Two constellations with no link across share no variable.** -/
theorem NoLinkAcross.noSharedVariables {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol}
    {A : Colour Symbol → Prop} (h : NoLinkAcross Φ₁ Φ₂ A) : NoSharedVariables Φ₁ Φ₂ A :=
  not_sharedVariableIn_of_separated h.separated (fun _ hk => hk)
    (fun k hk => by cases k <;> simp_all [Left, Right])

/-- **Three constellations share no variable when one of them is separated in their union**: when
it links nothing outside itself. -/
theorem noSharedVariables₃_of_separated {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol}
    {Φ₃ : ι₃ → Star Symbol} {A : Colour Symbol → Prop} (a : Fin 3)
    (h : Separated (union Φ₁ (union Φ₂ Φ₃)) A (Third a)) : NoSharedVariables₃ Φ₁ Φ₂ Φ₃ A := by
  intro x hx
  obtain ⟨b, hab⟩ : ∃ b : Fin 3, a ≠ b := by
    match a with
    | 0 => exact ⟨1, by decide⟩
    | 1 => exact ⟨0, by decide⟩
    | 2 => exact ⟨0, by decide⟩
  exact not_sharedVariableIn_of_separated h (fun _ hk => hk)
    (fun k hk hk' => Third.disjoint hab k hk' hk) x (hx a b)

end SharedVariables

/-! ## Shared rays (thesis, §§64.4 and 64.7) -/

section SharedRays

variable {ι : Type v} (Φ : ι → Star Symbol) (C : Colour Symbol → Prop)

/-- A vertex of the interaction map `IM_C(Φ)` (thesis, §64.4): the position of a coloured ray
whose colour is in `C`. -/
def MapVertex (p : ι × Nat) : Prop :=
  ∃ c t, (Φ p.1)[p.2]? = some (.coloured c t) ∧ C c

/-- An edge of `IM_C(Φ)` (thesis, §64.4): two vertices whose rays are linked in `D[Φ; C]`, or two
different vertices of the same star. -/
def MapEdge (p q : ι × Nat) : Prop :=
  MapVertex Φ C p ∧ MapVertex Φ C q ∧
    (DependencyEdge Φ C p.1 p.2 q.1 q.2 ∨ (p.1 = q.1 ∧ p.2 ≠ q.2))

/-- The ray at `p` is shared by the parts (thesis, §64.7): for each part, it is reachable in
`IM_C(Φ)` with a non-empty path from some ray of a star of that part. -/
def SharedRayIn {n : Nat} (parts : Fin n → ι → Prop) (p : ι × Nat) : Prop :=
  ∀ m, ∃ q : ι × Nat, parts m q.1 ∧ Relation.TransGen (MapEdge Φ C) q p

variable {Φ C}

/-- A path in the interaction map from a separated set stays in it, and one from outside stays
outside. -/
theorem mapReaches_mem_iff {P : ι → Prop} (hP : Separated Φ C P) {q p : ι × Nat}
    (h : Relation.TransGen (MapEdge Φ C) q p) : P q.1 ↔ P p.1 := by
  have hedge : ∀ {a b : ι × Nat}, MapEdge Φ C a b → (P a.1 ↔ P b.1) := by
    rintro a b ⟨-, -, he | ⟨hab, -⟩⟩
    · exact hP _ _ _ _ he
    · rw [hab]
  induction h with
  | single he => exact hedge he
  | tail _ he ih => exact ih.trans (hedge he)

/-- No ray is shared when one part is separated and another part is disjoint from it. -/
theorem not_sharedRayIn_of_separated {n : Nat} {parts : Fin n → ι → Prop} {a b : Fin n}
    (hP : Separated Φ C (parts a)) (hab : ∀ k, parts b k → ¬ parts a k) (p : ι × Nat) :
    ¬ SharedRayIn Φ C parts p := by
  intro h
  obtain ⟨q, hq, hqp⟩ := h a
  obtain ⟨q', hq', hq'p⟩ := h b
  exact hab _ hq' ((mapReaches_mem_iff hP hq'p).mpr ((mapReaches_mem_iff hP hqp).mp hq))

/-- No ray is shared when one part is empty. -/
theorem not_sharedRayIn_of_empty {n : Nat} {parts : Fin n → ι → Prop} {a : Fin n}
    (ha : ∀ k, ¬ parts a k) (p : ι × Nat) : ¬ SharedRayIn Φ C parts p := by
  intro h
  obtain ⟨q, hq, -⟩ := h a
  exact ha _ hq

end SharedRays

/-- The two parts of `Φ ⊎ Φ′`. -/
def Two {ι : Type v₁} {ι' : Type v₂} : Fin 2 → ι ⊕ ι' → Prop
  | 0, i => Left i
  | 1, i => Right i

/-- The premise `⋒_C(Φ, Φ′) = ∅` (thesis, §64.7), read over `IM_C(Φ ⊎ Φ′)`. -/
def NoSharedRays {ι₁ : Type v₁} {ι₂ : Type v₂} (Φ₁ : ι₁ → Star Symbol) (Φ₂ : ι₂ → Star Symbol)
    (C : Colour Symbol → Prop) : Prop :=
  ∀ p, ¬ SharedRayIn (union Φ₁ Φ₂) C Two p

/-- The premise `⋒_C(Φ₁, Φ₂, Φ₃) = ∅` (thesis, §64.7), read over `IM_C(Φ₁ ⊎ Φ₂ ⊎ Φ₃)`. -/
def NoSharedRays₃ {ι₁ : Type v₁} {ι₂ : Type v₂} {ι₃ : Type v₃} (Φ₁ : ι₁ → Star Symbol)
    (Φ₂ : ι₂ → Star Symbol) (Φ₃ : ι₃ → Star Symbol) (C : Colour Symbol → Prop) : Prop :=
  ∀ p, ¬ SharedRayIn (union Φ₁ (union Φ₂ Φ₃)) C Third p

section SharedRayFacts

variable {ι₁ : Type v₁} {ι₂ : Type v₂} {ι₃ : Type v₃}

/-- **No ray is shared with the empty constellation**: `⋒_{C∪D}(Φ, ∅) = ∅`, as the thesis's proof
of its Theorem 64.10 says. -/
theorem noSharedRays_empty (Φ : ι₁ → Star Symbol) (C : Colour Symbol → Prop) :
    NoSharedRays Φ empty C :=
  not_sharedRayIn_of_empty (a := 1) fun k => by
    cases k with
    | inl _ => exact id
    | inr e => exact e.elim

/-- **Two constellations with no link across share no ray.** -/
theorem NoLinkAcross.noSharedRays {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol}
    {C : Colour Symbol → Prop} (h : NoLinkAcross Φ₁ Φ₂ C) : NoSharedRays Φ₁ Φ₂ C :=
  not_sharedRayIn_of_separated (a := 0) (b := 1) h.separated
    (fun k hk => by cases k <;> simp_all [Two, Left, Right])

/-- **Three constellations share no ray when one of them is separated in their union**: when it
links nothing outside itself, as an inert third party does (the paper's Remark `rem:inert`). -/
theorem noSharedRays₃_of_separated {Φ₁ : ι₁ → Star Symbol} {Φ₂ : ι₂ → Star Symbol}
    {Φ₃ : ι₃ → Star Symbol} {C : Colour Symbol → Prop} (a : Fin 3)
    (h : Separated (union Φ₁ (union Φ₂ Φ₃)) C (Third a)) : NoSharedRays₃ Φ₁ Φ₂ Φ₃ C := by
  obtain ⟨b, hab⟩ : ∃ b : Fin 3, a ≠ b := by
    match a with
    | 0 => exact ⟨1, by decide⟩
    | 1 => exact ⟨0, by decide⟩
    | 2 => exact ⟨0, by decide⟩
  exact not_sharedRayIn_of_separated (b := b) h fun k hk hk' => Third.disjoint hab k hk' hk

end SharedRayFacts

end ES2022

end TranscendentalSyntax
