import Mathlib.Data.Nat.Notation

/-!
# Positive sequents with units and their cut-free proofs

Paper III (Logic) at main c21fa109, Section 8.4: the positive formulas with units and the calculus
printed before Lemma 8.22 (LOG-530), `s8-configurations.tex`, lines 1243 to 1261, without cut; and
Section 8.6: the first sentence of the proof of Lemma 8.35 (LOG-471),
`app-proofs-configurations.tex`, lines 2657 to 2663, the fragment lemma.

* **Formulas** (`PositiveFormula`). A positive formula with units is built from atoms and the
  unit `1` by `⊗` and `!`. `PositiveFormula.bangs j A` is `!^j A`, and
  `PositiveFormula.IsAtomTensor a C k` says that `C` is a tensor of `k` occurrences of the atom
  `a`, in any bracketing: `α^{⊗k}`.
* **Cut-free proofs** (`CutFreeProof Γ C`), for a list `Γ` of formulas and a formula `C`, with
  the reading:

  cut-free proofs in the calculus of Lemma 8.22 without cut (intuitionistic MELL with the rules of
  the unit, on positive formulas with units), with contexts as lists, exchange of neighbours, and
  the left rules of ⊗ and ! at any position

  The rules: the axioms `X ⊢ X`; exchange of two neighbours; the left rule of `⊗` and
  dereliction, weakening and contraction, at any position `Γ ++ X :: Δ` of the context, as the
  paper prints no position and Lemma 8.22(2) composes "at this hypothesis"; the right rule of
  `⊗`, on the concatenated contexts; the right rule of the unit, `⊢ 1`; its left rule, from
  `Γ ⊢ C` to `Γ, 1 ⊢ C`, with the unit added at the end, as printed; and promotion, from
  `!Γ ⊢ A` to `!Γ ⊢ !A`.
* **The fragment lemma** (`CutFreeProof.inFragment`): a cut-free proof of
  `!^{j_1}α, …, !^{j_n}α ⊢ α^{⊗k}` uses only axioms on `α`, the right rule of the tensor, exchange,
  and dereliction, weakening and contraction (`CutFreeProof.InFragment`): no rule introduces a
  connective on the left other than `!`, and no rule promotes, as no right formula is an
  exponential.

Lemma 8.35 speaks of cut-free proofs in intuitionistic MELL: for its sequents a cut-free proof has
only subformulas of the sequent, so no `⊸` can occur, and its cut-free proofs are those of the
calculus of Lemma 8.22. This is a reading; it is not proved here.

No core or package declarations are used.
-/

namespace TranscendentalSyntax.ProofNets

universe u

/-- A positive formula with units (Paper III, before Lemma 8.22): an atom, the unit `1`, a tensor
`A ⊗ B`, or `!A`. -/
inductive PositiveFormula (Atom : Type u) : Type u where
  /-- An atom. -/
  | atom (a : Atom)
  /-- The unit `1`. -/
  | one
  /-- The tensor `A ⊗ B`. -/
  | tensor (A B : PositiveFormula Atom)
  /-- The exponential `!A`. -/
  | bang (A : PositiveFormula Atom)

namespace PositiveFormula

variable {Atom : Type u}

/-- `!^j A`. -/
def bangs : ℕ → PositiveFormula Atom → PositiveFormula Atom
  | 0, A => A
  | j + 1, A => bang (bangs j A)

/-- `C` is a tensor of `k` occurrences of the atom `a`, in some bracketing: `α^{⊗k}`. -/
inductive IsAtomTensor (a : Atom) : PositiveFormula Atom → ℕ → Prop
  /-- The atom itself, one occurrence. -/
  | atom : IsAtomTensor a (atom a) 1
  /-- The tensor of two such tensors. -/
  | tensor {A B : PositiveFormula Atom} {k l : ℕ} :
      IsAtomTensor a A k → IsAtomTensor a B l → IsAtomTensor a (tensor A B) (k + l)

/-- A tensor of occurrences of an atom has at least one. -/
theorem IsAtomTensor.pos {a : Atom} {C : PositiveFormula Atom} {k : ℕ}
    (h : C.IsAtomTensor a k) : 0 < k := by
  induction h with
  | atom => exact Nat.one_pos
  | tensor _ _ ihA _ => exact Nat.lt_of_lt_of_le ihA (Nat.le_add_right _ _)

/-- `!^j α` is `α` or an exponential. -/
theorem bangs_atom_eq_or (a : Atom) (j : ℕ) :
    bangs j (atom a) = atom a ∨ ∃ A, bangs j (atom a) = bang A := by
  cases j with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr ⟨_, rfl⟩

/-- An exponential `!A` of the form `!^j α` is `!(!^{j-1} α)`. -/
theorem eq_bangs_of_bang_eq {a : Atom} {A : PositiveFormula Atom} {j : ℕ}
    (h : bang A = bangs j (atom a)) : ∃ i, A = bangs i (atom a) := by
  cases j with
  | zero => cases h
  | succ i => exact ⟨i, bang.inj h⟩

/-- The unit is not of the form `!^j α`. -/
theorem one_ne_bangs (a : Atom) (j : ℕ) : (one : PositiveFormula Atom) ≠ bangs j (atom a) := by
  intro h
  rcases bangs_atom_eq_or a j with h' | ⟨B, h'⟩ <;> rw [h'] at h <;> cases h

/-- A tensor is not of the form `!^j α`. -/
theorem tensor_ne_bangs (a : Atom) (A B : PositiveFormula Atom) (j : ℕ) :
    tensor A B ≠ bangs j (atom a) := by
  intro h
  rcases bangs_atom_eq_or a j with h' | ⟨D, h'⟩ <;> rw [h'] at h <;> cases h

end PositiveFormula

open PositiveFormula

/-- A cut-free proof of the positive sequent with units `Γ ⊢ C`, `Γ` a list: the rules of the
calculus of Lemma 8.22 (Paper III, before the lemma) without cut, with exchange of neighbours,
the left rules of `⊗` and `!` at any position of the context, and the left rule of the unit adding
the unit at the end, as printed. -/
inductive CutFreeProof {Atom : Type u} :
    List (PositiveFormula Atom) → PositiveFormula Atom → Type u where
  /-- The axiom `X ⊢ X`. -/
  | ax (X : PositiveFormula Atom) : CutFreeProof [X] X
  /-- Exchange: from `Γ, A, B, Δ ⊢ C`, `Γ, B, A, Δ ⊢ C`. -/
  | exch (Γ Δ : List (PositiveFormula Atom)) {A B C : PositiveFormula Atom} :
      CutFreeProof (Γ ++ A :: B :: Δ) C → CutFreeProof (Γ ++ B :: A :: Δ) C
  /-- The right rule of the unit: `⊢ 1`. -/
  | oneR : CutFreeProof [] one
  /-- The left rule of the unit: from `Γ ⊢ C`, `Γ, 1 ⊢ C`. -/
  | oneL {Γ : List (PositiveFormula Atom)} {C : PositiveFormula Atom} :
      CutFreeProof Γ C → CutFreeProof (Γ ++ [one]) C
  /-- The right rule of the tensor: from `Γ ⊢ A` and `Δ ⊢ B`, `Γ, Δ ⊢ A ⊗ B`. -/
  | tensorR {Γ Δ : List (PositiveFormula Atom)} {A B : PositiveFormula Atom} :
      CutFreeProof Γ A → CutFreeProof Δ B → CutFreeProof (Γ ++ Δ) (tensor A B)
  /-- The left rule of the tensor: from `Γ, A, B, Δ ⊢ C`, `Γ, A ⊗ B, Δ ⊢ C`. -/
  | tensorL (Γ Δ : List (PositiveFormula Atom)) {A B C : PositiveFormula Atom} :
      CutFreeProof (Γ ++ A :: B :: Δ) C → CutFreeProof (Γ ++ tensor A B :: Δ) C
  /-- Dereliction: from `Γ, A, Δ ⊢ C`, `Γ, !A, Δ ⊢ C`. -/
  | der (Γ Δ : List (PositiveFormula Atom)) {A C : PositiveFormula Atom} :
      CutFreeProof (Γ ++ A :: Δ) C → CutFreeProof (Γ ++ bang A :: Δ) C
  /-- Weakening: from `Γ, Δ ⊢ C`, `Γ, !A, Δ ⊢ C`. -/
  | weak (Γ Δ : List (PositiveFormula Atom)) {A C : PositiveFormula Atom} :
      CutFreeProof (Γ ++ Δ) C → CutFreeProof (Γ ++ bang A :: Δ) C
  /-- Contraction: from `Γ, !A, !A, Δ ⊢ C`, `Γ, !A, Δ ⊢ C`. -/
  | contr (Γ Δ : List (PositiveFormula Atom)) {A C : PositiveFormula Atom} :
      CutFreeProof (Γ ++ bang A :: bang A :: Δ) C → CutFreeProof (Γ ++ bang A :: Δ) C
  /-- Promotion: from `!Γ ⊢ A`, `!Γ ⊢ !A`. -/
  | prom {Γ : List (PositiveFormula Atom)} {A : PositiveFormula Atom} :
      CutFreeProof (Γ.map bang) A → CutFreeProof (Γ.map bang) (bang A)

namespace CutFreeProof

variable {Atom : Type u}

/-- The proof uses only the rules of the first sentence of the proof of Lemma 8.35: axioms on the
atom `a`, exchange, the right rule of the tensor, and dereliction, weakening and contraction. -/
def InFragment (a : Atom) :
    {Γ : List (PositiveFormula Atom)} → {C : PositiveFormula Atom} → CutFreeProof Γ C → Prop
  | _, _, ax X => X = atom a
  | _, _, exch _ _ d => d.InFragment a
  | _, _, oneR => False
  | _, _, oneL _ => False
  | _, _, tensorR d e => d.InFragment a ∧ e.InFragment a
  | _, _, tensorL _ _ _ => False
  | _, _, der _ _ d => d.InFragment a
  | _, _, weak _ _ d => d.InFragment a
  | _, _, contr _ _ d => d.InFragment a
  | _, _, prom _ => False

/-- **The fragment lemma** (Paper III, the first sentence of the proof of Lemma 8.35): a cut-free
proof of `!^{j_1}α, …, !^{j_n}α ⊢ α^{⊗k}` uses only axioms on `α`, the right rule of the tensor,
exchange, and dereliction, weakening and contraction. -/
theorem inFragment {a : Atom} {Γ : List (PositiveFormula Atom)} {C : PositiveFormula Atom} {k : ℕ}
    (d : CutFreeProof Γ C) (hΓ : ∀ X ∈ Γ, ∃ j, X = bangs j (atom a))
    (hC : C.IsAtomTensor a k) : d.InFragment a := by
  induction d generalizing k with
  | ax X =>
    obtain ⟨j, rfl⟩ := hΓ X (List.mem_singleton_self X)
    rcases bangs_atom_eq_or a j with h | ⟨B, h⟩
    · exact h
    · rw [h] at hC
      cases hC
  | exch Γ Δ d ih =>
    exact ih (fun X hX => hΓ X (((List.Perm.swap _ _ Δ).append_left Γ).mem_iff.1 hX)) hC
  | oneR => cases hC
  | oneL d ih =>
    obtain ⟨j, hj⟩ := hΓ one (List.mem_append_right _ (List.mem_singleton_self _))
    exact one_ne_bangs a j hj
  | tensorR d e ihd ihe =>
    cases hC with
    | tensor hA hB =>
      exact ⟨ihd (fun X hX => hΓ X (List.mem_append_left _ hX)) hA,
        ihe (fun X hX => hΓ X (List.mem_append_right _ hX)) hB⟩
  | tensorL Γ Δ d ih =>
    obtain ⟨j, hj⟩ := hΓ _ (List.mem_append_right _ List.mem_cons_self)
    exact tensor_ne_bangs a _ _ j hj
  | der Γ Δ d ih =>
    obtain ⟨j, hj⟩ := hΓ _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨i, hi⟩ := eq_bangs_of_bang_eq hj
    refine ih (fun X hX => ?_) hC
    rcases List.mem_append.1 hX with hX | hX
    · exact hΓ X (List.mem_append_left _ hX)
    · rcases List.mem_cons.1 hX with rfl | hX
      · exact ⟨i, hi⟩
      · exact hΓ X (List.mem_append_right _ (List.mem_cons_of_mem _ hX))
  | weak Γ Δ d ih =>
    refine ih (fun X hX => ?_) hC
    rcases List.mem_append.1 hX with hX | hX
    · exact hΓ X (List.mem_append_left _ hX)
    · exact hΓ X (List.mem_append_right _ (List.mem_cons_of_mem _ hX))
  | contr Γ Δ d ih =>
    refine ih (fun X hX => ?_) hC
    rcases List.mem_append.1 hX with hX | hX
    · exact hΓ X (List.mem_append_left _ hX)
    · rcases List.mem_cons.1 hX with rfl | hX
      · exact hΓ _ (List.mem_append_right _ List.mem_cons_self)
      · exact hΓ X (List.mem_append_right _ hX)
  | prom d ih => cases hC

end CutFreeProof

end TranscendentalSyntax.ProofNets
