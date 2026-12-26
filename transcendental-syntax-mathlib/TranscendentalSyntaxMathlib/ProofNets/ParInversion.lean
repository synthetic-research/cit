import TranscendentalSyntaxMathlib.ProofNets.Linkings

/-!
# The par of a sequent, and par inversion

Paper III (Logic) at main 5b57eef5, Section 5, the paragraph "Formulas and proofs" (before
Section 5.1): a *sequent*, "a nonempty list of formulas taken up to order, is the par of its
formulas". This module gives that formula and shows that its proofs and the proofs of the sequent
have the same linkings, so that results on the proofs of a formula hold for the proofs of every
sequent.

* **The par of a sequent** (`Sequent.par`, `Sequent.par_nil`, `Sequent.par_cons`): the sequent
  `G :: Γ` stands for its formulas joined by pars nested to the right, `G ⅋ (H ⅋ ⋯)`. Its leaves
  are those of the sequent, and they are distinct exactly when those of the sequent are
  (`Sequent.leaves_par`, `Sequent.distinctLeaves_par`, `Sequent.distinctLeaves_par_cons`).
* **Par inversion** (`ProofLinking.of_perm_par`, `ProofLinking.par_iff`): a proof of
  `⊢ G ⅋ H, Γ`, with or without mix, gives a proof of `⊢ G, H, Γ` with the same linking. The
  proof is by induction on the proof. If the last rule is the par rule of `G ⅋ H`, its premise
  is the proof sought; otherwise `G ⅋ H` lies in a premise of the last rule, is inverted there,
  and the last rule applies again.
* **Proofs of the par of a sequent** (`ProofLinking.sequentPar_iff`,
  `ProofLinking.sequentPar_cons_iff`): the linkings of the proofs of `⊢ Sequent.par G Γ` are
  those of the proofs of `⊢ G, Γ`; by exchange (`ProofLinking.exchange_iff`) they do not depend
  on the order of the formulas.

Core declarations used: `Sign` (from `Interactions.Sign`). Package declarations used: `Formula`,
`Formula.leaves`, `Formula.DistinctLeaves` (from `Switchings`); `Sequent.leaves`,
`Sequent.DistinctLeaves`, `Sequent.distinctLeaves_cons`, `Sequent.distinctLeaves_append`,
`ProofLinking`, `ProofLinking.par`,
`ProofLinking.tensor`, `ProofLinking.exchange`, `ProofLinking.mix` (from `Linkings`).
-/

namespace TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u} [DecidableEq Sym] {Atom : Type v}

/-! ## The par of a sequent -/

namespace Sequent

omit [DecidableEq Sym] in
/-- **The par of a sequent** (Paper III (Logic) at main 5b57eef5, Section 5, the paragraph
"Formulas and proofs"): the formula that the sequent `G :: Γ` stands for, its formulas joined by
pars nested to the right. -/
def par (G : Formula Sym) : List (Formula Sym) → Formula Sym
  | [] => G
  | H :: Γ => .par G (par H Γ)

omit [DecidableEq Sym] in
@[simp] theorem par_nil (G : Formula Sym) : par G [] = G := rfl

omit [DecidableEq Sym] in
@[simp] theorem par_cons (G H : Formula Sym) (Γ : List (Formula Sym)) :
    par G (H :: Γ) = .par G (par H Γ) := rfl

/-- The leaves of the par of a sequent are those of the sequent. -/
theorem leaves_par : ∀ (G : Formula Sym) (Γ : List (Formula Sym)),
    (par G Γ).leaves = leaves (G :: Γ)
  | G, [] => by simp
  | G, H :: Γ => by rw [par_cons, Formula.leaves, leaves_par H Γ]; rfl

/-- The par of a sequent has distinct leaves exactly when the sequent has. -/
theorem distinctLeaves_par : ∀ (G : Formula Sym) (Γ : List (Formula Sym)),
    (par G Γ).DistinctLeaves ↔ DistinctLeaves (G :: Γ)
  | G, [] => by simp [DistinctLeaves]
  | G, H :: Γ => by
    rw [par_cons, Formula.DistinctLeaves, distinctLeaves_par H Γ, leaves_par,
      distinctLeaves_cons (G := G)]
    exact and_congr_right fun _ => and_comm

/-- The par of the first formulas of a sequent, beside the others, has distinct leaves when the
sequent has. -/
theorem distinctLeaves_par_cons {G : Formula Sym} {Γ Ξ : List (Formula Sym)}
    (h : DistinctLeaves (G :: (Γ ++ Ξ))) : DistinctLeaves (par G Γ :: Ξ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (distinctLeaves_append (Γ := G :: Γ) (Δ := Ξ)).1 h
  exact distinctLeaves_cons.2 ⟨(distinctLeaves_par G Γ).2 h₁, by rw [leaves_par]; exact h₃, h₂⟩

end Sequent

/-! ## Par inversion -/

namespace ProofLinking

variable {atom : Sym → Atom} {s : Sym → Sign} {mix : Bool}

/-- A member of a list moves to its front. -/
private theorem exists_perm_cons {α : Type*} {a : α} {l : List α} (h : a ∈ l) :
    ∃ l', l.Perm (a :: l') := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
  exact ⟨l₁ ++ l₂, List.perm_middle⟩

/-- Two members of a list move to its front. -/
private theorem perm_two {α : Type*} (a b : α) (l₁ l₂ : List α) :
    (l₁ ++ a :: b :: l₂).Perm (a :: b :: (l₁ ++ l₂)) :=
  List.perm_middle.trans (List.perm_middle.cons a)

/-- Proofs of two sequents that differ in order have the same linkings. -/
theorem exchange_iff {Γ Δ : List (Formula Sym)} {L : Finset (Sym × Sym)} (h : Γ.Perm Δ) :
    ProofLinking atom s mix Γ L ↔ ProofLinking atom s mix Δ L :=
  ⟨.exchange h, .exchange h.symm⟩

/-- **Par inversion**, in the form the induction needs: a proof of a sequent that is, up to
order, `G ⅋ H, Γ` gives a proof of `G, H, Γ` with the same linking. Where `G ⅋ H` is not the
formula of the last rule, it lies in a premise, is inverted there, and the last rule applies
again. -/
theorem of_perm_par {Δ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix Δ L) :
    ∀ {G H : Formula Sym} {Γ : List (Formula Sym)}, Δ.Perm (.par G H :: Γ) →
      ProofLinking atom s mix (G :: H :: Γ) L := by
  induction h with
  | axiomRule =>
    intro G H Γ hp
    have hm := hp.symm.subset (List.mem_cons_self ..)
    simp at hm
  | @par G' H' Γ' L h₀ ih =>
    intro G H Γ hp
    by_cases e : Formula.par G' H' = .par G H
    · obtain ⟨rfl, rfl⟩ := Formula.par.inj e
      exact .exchange ((hp.cons_inv.cons H').cons G') h₀
    · have hm : Formula.par G H ∈ Γ' := by
        rcases List.mem_cons.1 (hp.symm.subset (List.mem_cons_self ..)) with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨Γ'', hΓ'⟩ := exists_perm_cons hm
      have hΓ : Γ.Perm (.par G' H' :: Γ'') :=
        ((hp.symm.trans (hΓ'.cons _)).trans (List.Perm.swap _ _ _)).cons_inv
      have k := ih (((hΓ'.cons H').cons G').trans (List.perm_middle (l₁ := [G', H'])))
      have k' := ProofLinking.par (.exchange (perm_two G' H' [G, H] Γ'') k)
      exact .exchange (List.perm_middle.symm.trans ((hΓ.symm.cons H).cons G)) k'
  | @tensor G' H' Γ₁ Γ₂ L₁ L₂ h₁ h₂ ih₁ ih₂ =>
    intro G H Γ hp
    have hm : Formula.par G H ∈ Γ₁ ++ Γ₂ := by
      rcases List.mem_cons.1 (hp.symm.subset (List.mem_cons_self ..)) with h | h
      · cases h
      · exact h
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨Γ₁', hΓ₁⟩ := exists_perm_cons hm
      have hΓ : Γ.Perm (.tensor G' H' :: (Γ₁' ++ Γ₂)) :=
        ((hp.symm.trans ((hΓ₁.append_right Γ₂).cons _)).trans (List.Perm.swap _ _ _)).cons_inv
      have k := ih₁ ((hΓ₁.cons G').trans (List.Perm.swap _ _ _))
      have k' := ProofLinking.tensor (.exchange (List.perm_middle (l₁ := [G, H])) k) h₂
      exact .exchange ((List.perm_middle (a := Formula.tensor G' H') (l₁ := [G, H])
        (l₂ := Γ₁' ++ Γ₂)).symm.trans ((hΓ.symm.cons H).cons G)) k'
    · obtain ⟨Γ₂', hΓ₂⟩ := exists_perm_cons hm
      have hΓ : Γ.Perm (.tensor G' H' :: (Γ₁ ++ Γ₂')) :=
        ((hp.symm.trans (((hΓ₂.append_left Γ₁).trans List.perm_middle).cons _)).trans
          (List.Perm.swap _ _ _)).cons_inv
      have k := ih₂ ((hΓ₂.cons H').trans (List.Perm.swap _ _ _))
      have k' := ProofLinking.tensor h₁ (.exchange (List.perm_middle (l₁ := [G, H])) k)
      exact .exchange (((perm_two G H Γ₁ Γ₂').cons _).trans
        ((List.perm_middle (a := Formula.tensor G' H') (l₁ := [G, H])
          (l₂ := Γ₁ ++ Γ₂')).symm.trans ((hΓ.symm.cons H).cons G))) k'
  | exchange hp₀ _ ih =>
    intro G H Γ hp
    exact ih (hp₀.trans hp)
  | @mix Γ₁ Γ₂ L₁ L₂ hmix h₁ h₂ ih₁ ih₂ =>
    intro G H Γ hp
    rcases List.mem_append.1 (hp.symm.subset (List.mem_cons_self ..)) with hm | hm
    · obtain ⟨Γ₁', hΓ₁⟩ := exists_perm_cons hm
      have hΓ : Γ.Perm (Γ₁' ++ Γ₂) := (hp.symm.trans (hΓ₁.append_right Γ₂)).cons_inv
      exact .exchange ((hΓ.symm.cons H).cons G) (ProofLinking.mix hmix (ih₁ hΓ₁) h₂)
    · obtain ⟨Γ₂', hΓ₂⟩ := exists_perm_cons hm
      have hΓ : Γ.Perm (Γ₁ ++ Γ₂') :=
        (hp.symm.trans ((hΓ₂.append_left Γ₁).trans List.perm_middle)).cons_inv
      exact .exchange ((perm_two G H Γ₁ Γ₂').trans ((hΓ.symm.cons H).cons G))
        (ProofLinking.mix hmix h₁ (ih₂ hΓ₂))

/-- **Par inversion**, for the rules of the paragraph "Formulas and proofs" of Paper III (Logic)
at main 5b57eef5, Section 5: the proofs of `⊢ G ⅋ H, Γ` and of `⊢ G, H, Γ` have the same
linkings, with or without mix. -/
theorem par_iff {G H : Formula Sym} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)} :
    ProofLinking atom s mix (.par G H :: Γ) L ↔ ProofLinking atom s mix (G :: H :: Γ) L :=
  ⟨fun h => h.of_perm_par (List.Perm.refl _), .par⟩

/-! ## Proofs of the par of a sequent -/

/-- The proofs of the par of a sequent next to other formulas `Δ`: the linkings of the proofs of
`⊢ Sequent.par G Γ, Δ` are those of the proofs of `⊢ G, Γ, Δ`. -/
theorem sequentPar_cons_iff {L : Finset (Sym × Sym)} :
    ∀ {G : Formula Sym} {Γ Δ : List (Formula Sym)},
      ProofLinking atom s mix (Sequent.par G Γ :: Δ) L ↔
        ProofLinking atom s mix (G :: (Γ ++ Δ)) L
  | _, [], _ => Iff.rfl
  | _, H :: _, _ =>
    par_iff.trans ((exchange_iff (List.Perm.swap _ _ _)).trans (sequentPar_cons_iff.trans
      (exchange_iff ((List.perm_middle.cons H).trans (List.Perm.swap _ _ _)))))

/-- **The proofs of the par of a sequent** (Paper III (Logic) at main 5b57eef5, Section 5, where a
sequent is the par of its formulas): the linkings of the proofs of `⊢ Sequent.par G Γ` are those
of the proofs of `⊢ G, Γ`, with or without mix. -/
theorem sequentPar_iff {G : Formula Sym} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)} :
    ProofLinking atom s mix [Sequent.par G Γ] L ↔ ProofLinking atom s mix (G :: Γ) L := by
  have h := sequentPar_cons_iff (atom := atom) (s := s) (mix := mix) (L := L) (G := G) (Γ := Γ)
    (Δ := [])
  rwa [List.append_nil] at h

end ProofLinking

end TranscendentalSyntax.ProofNets
