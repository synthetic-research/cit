import TranscendentalSyntax.Interactions.Sign
import TranscendentalSyntaxMathlib.ProofNets.Switchings

/-!
# Linkings and proof nets

Paper III (Logic) at main 1bc4e5e9, Section 5, the paragraph "Formulas and proofs" (before
Section 5.1): the linkings of the leaves of a formula, the correctness criterion of proof nets and
mix nets, and the linkings given by proofs, on the switchings and blocks of `Switchings.lean`.
These are the combinatorial parts of the proof of Lemma 5.3 (LOG-048, proof nets are uniform):
they mention no interpretation and no series. `UniformPoints/Soundness.lean` proves the lemma
over every model of the rules of execution in one set of symbols;
`Lists/AtOne/Logic/OneSetModel.lean` gives the series of a linking at 1, and
`Lists/AtOne/Logic/UniformProofs.lean` reads the lemma there.

* **Linkings** (`IsLinking`): a linking pairs each leaf `α`, of the sign `+`, with a leaf `α*`, of
  the sign `-`, of the same atom.
* **The correctness criterion** (`Switching.PairJoins`, `Switching.Joined`,
  `Switching.LinksConnect`, `Switching.LinksAcyclic`, `IsProofNet`, `IsMixNet`). A switching graph
  is the syntax tree without one premise edge at each par, with an edge for each pair. Each
  component of the switched syntax tree is a tree whose leaves form a block, so contracting it to
  its block keeps trees and forests: the switching graph is a tree exactly when the multigraph on
  the blocks, with an edge for each pair, is connected and every pair is a bridge, the reading of
  trees in the core's `Execution/Trees.lean`; and a forest exactly when every pair is a bridge.
  Both ask for distinct leaf occurrences (`not_isProofNet_repeatedLeaf`,
  `not_isMixNet_repeatedLeaf`).
* **Sequents** (`Sequent.leaves`, `Sequent.DistinctLeaves`): a sequent is a list of formulas; its
  leaves are those of its formulas, and they are distinct when they are within each formula and
  across formulas.
* **Proofs** (`ProofLinking`): the linkings given by the axioms of proofs of a sequent, with the
  rules axiom, par, tensor, exchange and, where allowed, mix; with distinct leaves they are
  linkings of the leaves of the conclusion (`ProofLinking.isLinking`). `NetsOfProofs.lean` proves,
  by induction on the proof, that the linking of a proof without mix is a proof net and that of a
  proof with mix a mix net (`ProofLinking.isProofNet`, `ProofLinking.isMixNet`);
  `Lists/AtOne/Logic/UniformNets.lean` also proves the first from the semantics
  (`isProofNet_of_proofLinking`).
  Conversely, `Sequentialization.lean` constructs a proof with the given linking
  (`IsProofNet.proofLinking`). Fleury and Retoré's theorem for mix nets is
  `IsMixNet.proofLinking` in `MixNets.lean`, proved there from the cherry lemma (`cherryLemma` in
  `Graphs/FlippableCherries.lean`). `NetsOfProofs.lean` states both theorems as equivalences
  (`isProofNet_iff_proofLinking`, `isMixNet_iff_proofLinking`).

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Switching`, `Switching.blocks` (from `Switchings`).
-/

namespace TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u} [DecidableEq Sym]

variable {Atom : Type v}

/-! ## Linkings -/

/-- **A linking** of the leaves `X` (Paper III at main 1bc4e5e9, Section 5, the paragraph
"Formulas and proofs"): pairs `(i, j)` of a leaf `i` of the sign `+`, a leaf `α`, and a leaf `j`
of the sign `-`, a leaf `α*`, of the same atom, with each leaf of `X` in exactly one pair. -/
structure IsLinking (atom : Sym → Atom) (s : Sym → Sign) (X : Finset Sym)
    (L : Finset (Sym × Sym)) : Prop where
  fst_mem : ∀ p ∈ L, p.1 ∈ X
  snd_mem : ∀ p ∈ L, p.2 ∈ X
  sign_fst : ∀ p ∈ L, s p.1 = .pos
  sign_snd : ∀ p ∈ L, s p.2 = .neg
  atom_eq : ∀ p ∈ L, atom p.1 = atom p.2
  existsUnique : ∀ a ∈ X, ∃! p, p ∈ L ∧ (p.1 = a ∨ p.2 = a)

/-! ## The correctness criterion -/

namespace Switching

variable {F : Formula Sym}

/-- A pair joins two blocks when it has one end in each. -/
def PairJoins (p : Sym × Sym) (b b' : Finset Sym) : Prop :=
  (p.1 ∈ b ∧ p.2 ∈ b') ∨ (p.2 ∈ b ∧ p.1 ∈ b')

/-- Two blocks of `w` are *joined* by the pairs of `L`: a path of blocks of `w`, each step along
a pair of `L`. -/
def Joined (w : Switching F) (L : Finset (Sym × Sym)) : Finset Sym → Finset Sym → Prop :=
  Relation.ReflTransGen fun b b' => b ∈ w.blocks ∧ b' ∈ w.blocks ∧ ∃ p ∈ L, PairJoins p b b'

/-- The switching graph of `L` at `w` is connected: the pairs join every two blocks. -/
def LinksConnect (w : Switching F) (L : Finset (Sym × Sym)) : Prop :=
  ∀ b ∈ w.blocks, ∀ b' ∈ w.blocks, w.Joined L b b'

/-- The switching graph of `L` at `w` has no cycle: every pair is a bridge, its ends lying in
blocks that the other pairs do not join. A pair with both ends in one block, and either of two
pairs joining the same two blocks, are not bridges. -/
def LinksAcyclic (w : Switching F) (L : Finset (Sym × Sym)) : Prop :=
  ∀ p ∈ L, ∀ b ∈ w.blocks, ∀ b' ∈ w.blocks, p.1 ∈ b → p.2 ∈ b' → ¬ w.Joined (L.erase p) b b'

end Switching

/-- **A proof net** (Paper III at main 1bc4e5e9, Section 5, the paragraph "Formulas and
proofs"): a linking of the distinct leaf occurrences of `F` whose switching graphs are trees, read
on the blocks of the switchings. -/
def IsProofNet (atom : Sym → Atom) (s : Sym → Sign) (F : Formula Sym)
    (L : Finset (Sym × Sym)) : Prop :=
  F.DistinctLeaves ∧ IsLinking atom s F.leaves L ∧
    ∀ w : Switching F, w.LinksConnect L ∧ w.LinksAcyclic L

/-- **A mix net** (Paper III at main 1bc4e5e9, Section 5, the paragraph "Formulas and proofs"):
a linking of the distinct leaf occurrences of `F` whose switching graphs are forests. -/
def IsMixNet (atom : Sym → Atom) (s : Sym → Sign) (F : Formula Sym)
    (L : Finset (Sym × Sym)) : Prop :=
  F.DistinctLeaves ∧ IsLinking atom s F.leaves L ∧ ∀ w : Switching F, w.LinksAcyclic L

/-- A repeated leaf label is not a proof net, even if taking a set of leaves would collapse
the repetitions to one label. -/
theorem not_isProofNet_repeatedLeaf (atom : Sym → Atom) (s : Sym → Sign) (i j : Sym)
    (L : Finset (Sym × Sym)) :
    ¬ IsProofNet atom s (.par (.par (.leaf i) (.leaf i)) (.leaf j)) L := by
  intro h
  have hd : Disjoint ({i} : Finset Sym) {i} := h.1.1.2.2
  have hi : i ∈ ({i} : Finset Sym) := Finset.mem_singleton_self i
  exact (Finset.disjoint_left.mp hd) hi hi

/-- Mix also requires distinct leaf occurrences. -/
theorem not_isMixNet_repeatedLeaf (atom : Sym → Atom) (s : Sym → Sign) (i j : Sym)
    (L : Finset (Sym × Sym)) :
    ¬ IsMixNet atom s (.par (.par (.leaf i) (.leaf i)) (.leaf j)) L := by
  intro h
  have hd : Disjoint ({i} : Finset Sym) {i} := h.1.1.2.2
  have hi : i ∈ ({i} : Finset Sym) := Finset.mem_singleton_self i
  exact (Finset.disjoint_left.mp hd) hi hi

/-! ## Sequents -/

namespace Sequent

/-- The leaves of a sequent: those of its formulas. -/
def leaves : List (Formula Sym) → Finset Sym
  | [] => ∅
  | G :: Γ => G.leaves ∪ leaves Γ

@[simp] theorem leaves_nil : leaves ([] : List (Formula Sym)) = ∅ := rfl

@[simp] theorem leaves_cons (G : Formula Sym) (Γ : List (Formula Sym)) :
    leaves (G :: Γ) = G.leaves ∪ leaves Γ := rfl

theorem mem_leaves {a : Sym} : ∀ {Γ : List (Formula Sym)}, a ∈ leaves Γ ↔ ∃ G ∈ Γ, a ∈ G.leaves
  | [] => by simp
  | G :: Γ => by simp [mem_leaves]

theorem leaves_append : ∀ (Γ Δ : List (Formula Sym)), leaves (Γ ++ Δ) = leaves Γ ∪ leaves Δ
  | [], Δ => by simp
  | G :: Γ, Δ => by simp [leaves_append Γ Δ, Finset.union_assoc]

theorem leaves_perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) : leaves Γ = leaves Δ := by
  ext a
  simp only [mem_leaves]
  exact ⟨fun ⟨G, hG, ha⟩ => ⟨G, h.subset hG, ha⟩, fun ⟨G, hG, ha⟩ => ⟨G, h.symm.subset hG, ha⟩⟩

theorem disjoint_leaves_iff {X : Finset Sym} :
    ∀ {Γ : List (Formula Sym)}, Disjoint X (leaves Γ) ↔ ∀ H ∈ Γ, Disjoint X H.leaves
  | [] => by simp
  | H :: Γ => by simp [disjoint_leaves_iff]

/-- The leaves of a sequent are distinct: within each formula and across formulas. -/
def DistinctLeaves (Γ : List (Formula Sym)) : Prop :=
  (∀ G ∈ Γ, G.DistinctLeaves) ∧ Γ.Pairwise fun G H => Disjoint G.leaves H.leaves

theorem distinctLeaves_cons {G : Formula Sym} {Γ : List (Formula Sym)} :
    DistinctLeaves (G :: Γ) ↔
      G.DistinctLeaves ∧ Disjoint G.leaves (leaves Γ) ∧ DistinctLeaves Γ := by
  simp only [DistinctLeaves, List.forall_mem_cons, List.pairwise_cons, disjoint_leaves_iff]
  tauto

theorem distinctLeaves_append {Γ Δ : List (Formula Sym)} :
    DistinctLeaves (Γ ++ Δ) ↔
      DistinctLeaves Γ ∧ DistinctLeaves Δ ∧ Disjoint (leaves Γ) (leaves Δ) := by
  have h : Disjoint (leaves Γ) (leaves Δ) ↔ ∀ G ∈ Γ, ∀ H ∈ Δ, Disjoint G.leaves H.leaves := by
    rw [disjoint_comm, disjoint_leaves_iff]
    exact ⟨fun h G hG H hH => disjoint_leaves_iff.1 (h G hG).symm H hH,
      fun h G hG => (disjoint_leaves_iff.2 fun H hH => h G hG H hH).symm⟩
  simp only [DistinctLeaves, List.forall_mem_append, List.pairwise_append, h]
  tauto

theorem DistinctLeaves.perm {Γ Δ : List (Formula Sym)} (h : Γ.Perm Δ) (hΓ : DistinctLeaves Γ) :
    DistinctLeaves Δ :=
  ⟨fun G hG => hΓ.1 G (h.symm.subset hG),
    hΓ.2.perm h fun hGH => hGH.symm⟩

end Sequent

/-! ## Proofs and their linkings -/

/-- **The linking of a proof** (Paper III at main 1bc4e5e9, Section 5, the paragraph "Formulas
and proofs"): `ProofLinking atom s mix Γ L` says that `L` is the linking given by the axioms of a
proof of the sequent `Γ`, built by the rules axiom, par, tensor, exchange and, if `mix` holds,
mix. An axiom `⊢ α*, α` pairs a leaf `i` of the sign `+` with a leaf `j` of the sign `-` of the
same atom. -/
inductive ProofLinking (atom : Sym → Atom) (s : Sym → Sign) (mix : Bool) :
    List (Formula Sym) → Finset (Sym × Sym) → Prop
  | axiomRule {i j : Sym} : s i = .pos → s j = .neg → atom i = atom j →
      ProofLinking atom s mix [.leaf j, .leaf i] {(i, j)}
  | par {G H : Formula Sym} {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)} :
      ProofLinking atom s mix (G :: H :: Γ) L → ProofLinking atom s mix (.par G H :: Γ) L
  | tensor {G H : Formula Sym} {Γ Δ : List (Formula Sym)} {L L' : Finset (Sym × Sym)} :
      ProofLinking atom s mix (G :: Γ) L → ProofLinking atom s mix (H :: Δ) L' →
      ProofLinking atom s mix (.tensor G H :: (Γ ++ Δ)) (L ∪ L')
  | exchange {Γ Δ : List (Formula Sym)} {L : Finset (Sym × Sym)} :
      Γ.Perm Δ → ProofLinking atom s mix Γ L → ProofLinking atom s mix Δ L
  | mix {Γ Δ : List (Formula Sym)} {L L' : Finset (Sym × Sym)} : mix = true →
      ProofLinking atom s mix Γ L → ProofLinking atom s mix Δ L' →
      ProofLinking atom s mix (Γ ++ Δ) (L ∪ L')

namespace ProofLinking

variable {atom : Sym → Atom} {s : Sym → Sign} {mix : Bool}

/-- The pairs of the linking of a proof are leaves of its conclusion, with the signs `+` and
`-`, and of the same atom. -/
theorem mem_leaves {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix Γ L) :
    ∀ p ∈ L, p.1 ∈ Sequent.leaves Γ ∧ p.2 ∈ Sequent.leaves Γ ∧ s p.1 = .pos ∧ s p.2 = .neg ∧
      atom p.1 = atom p.2 := by
  induction h with
  | axiomRule hi hj hij =>
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    simp [Formula.leaves, hi, hj, hij]
  | par _ ih =>
    intro p hp
    obtain ⟨h1, h2, h3⟩ := ih p hp
    simp only [Sequent.leaves_cons, Formula.leaves, Finset.mem_union] at h1 h2 ⊢
    exact ⟨by tauto, by tauto, h3⟩
  | tensor _ _ ih ih' =>
    intro p hp
    simp only [Sequent.leaves_cons, Sequent.leaves_append, Formula.leaves,
      Finset.mem_union] at ih ih' ⊢
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨h1, h2, h3⟩ := ih p hp
      exact ⟨by tauto, by tauto, h3⟩
    · obtain ⟨h1, h2, h3⟩ := ih' p hp
      exact ⟨by tauto, by tauto, h3⟩
  | exchange hp _ ih =>
    rw [← Sequent.leaves_perm hp]
    exact ih
  | mix _ _ _ ih ih' =>
    intro p hp
    simp only [Sequent.leaves_append, Finset.mem_union] at ih ih' ⊢
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨h1, h2, h3⟩ := ih p hp
      exact ⟨Or.inl h1, Or.inl h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := ih' p hp
      exact ⟨Or.inr h1, Or.inr h2, h3⟩

/-- The linkings of a proof with disjoint conclusions are disjoint. -/
theorem disjoint_of_disjoint_leaves {Γ Δ : List (Formula Sym)} {L L' : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix Γ L) (h' : ProofLinking atom s mix Δ L')
    (hd : Disjoint (Sequent.leaves Γ) (Sequent.leaves Δ)) : Disjoint L L' :=
  Finset.disjoint_left.2 fun p hp hp' =>
    Finset.disjoint_left.1 hd (h.mem_leaves p hp).1 (h'.mem_leaves p hp').1

/-- The linking of a proof is a linking of the leaves of its conclusion. -/
theorem isLinking {Γ : List (Formula Sym)} {L : Finset (Sym × Sym)}
    (h : ProofLinking atom s mix Γ L) (hΓ : Sequent.DistinctLeaves Γ) :
    IsLinking atom s (Sequent.leaves Γ) L := by
  refine ⟨fun p hp => (h.mem_leaves p hp).1, fun p hp => (h.mem_leaves p hp).2.1,
    fun p hp => (h.mem_leaves p hp).2.2.1, fun p hp => (h.mem_leaves p hp).2.2.2.1,
    fun p hp => (h.mem_leaves p hp).2.2.2.2, ?_⟩
  -- each leaf is in exactly one pair
  induction h with
  | @axiomRule i j hi hj hij =>
    intro a ha
    refine ⟨(i, j), ⟨Finset.mem_singleton_self _, ?_⟩, fun p hp => Finset.mem_singleton.1 hp.1⟩
    simp only [Sequent.leaves_cons, Sequent.leaves_nil, Formula.leaves, Finset.union_empty,
      Finset.mem_union, Finset.mem_singleton] at ha
    exact ha.elim (fun h => Or.inr h.symm) fun h => Or.inl h.symm
  | @par G H Γ L h₀ ih =>
    intro a ha
    have hΓ' : Sequent.DistinctLeaves (G :: H :: Γ) := by
      obtain ⟨⟨hG, hH, hGH⟩, hd, hΓ⟩ := Sequent.distinctLeaves_cons.1 hΓ
      simp only [Formula.leaves, Finset.disjoint_union_left] at hd
      exact Sequent.distinctLeaves_cons.2 ⟨hG, by
        rw [Sequent.leaves_cons, Finset.disjoint_union_right]; exact ⟨hGH, hd.1⟩,
        Sequent.distinctLeaves_cons.2 ⟨hH, hd.2, hΓ⟩⟩
    refine ih hΓ' a ?_
    simp only [Sequent.leaves_cons, Formula.leaves, Finset.mem_union] at ha ⊢
    tauto
  | @tensor G H Γ Δ L L' h₁ h₂ ih ih' =>
    intro a ha
    obtain ⟨⟨hG, hH, hGH⟩, hd, hΓΔ⟩ := Sequent.distinctLeaves_cons.1 hΓ
    obtain ⟨hΓ', hΔ', hd'⟩ := Sequent.distinctLeaves_append.1 hΓΔ
    simp only [Formula.leaves, Sequent.leaves_append, Finset.disjoint_union_left,
      Finset.disjoint_union_right] at hd
    have hD₁ : Sequent.DistinctLeaves (G :: Γ) := Sequent.distinctLeaves_cons.2 ⟨hG, hd.1.1, hΓ'⟩
    have hD₂ : Sequent.DistinctLeaves (H :: Δ) := Sequent.distinctLeaves_cons.2 ⟨hH, hd.2.2, hΔ'⟩
    have hdisj : Disjoint (Sequent.leaves (G :: Γ)) (Sequent.leaves (H :: Δ)) := by
      simp only [Sequent.leaves_cons, Finset.disjoint_union_left, Finset.disjoint_union_right]
      exact ⟨⟨hGH, hd.1.2.symm⟩, ⟨hd.2.1, hd'⟩⟩
    have ha' : a ∈ Sequent.leaves (G :: Γ) ∨ a ∈ Sequent.leaves (H :: Δ) := by
      simp only [Sequent.leaves_cons, Sequent.leaves_append, Formula.leaves,
        Finset.mem_union] at ha ⊢
      tauto
    rcases ha' with ha' | ha'
    · obtain ⟨p, ⟨hp, hpa⟩, huniq⟩ := ih hD₁ a ha'
      refine ⟨p, ⟨Finset.mem_union_left _ hp, hpa⟩, fun p' ⟨hp', hpa'⟩ => ?_⟩
      rcases Finset.mem_union.1 hp' with hp' | hp'
      · exact huniq p' ⟨hp', hpa'⟩
      · exfalso
        have hm := h₂.mem_leaves p' hp'
        refine Finset.disjoint_left.1 hdisj ha' ?_
        rcases hpa' with rfl | rfl
        · exact hm.1
        · exact hm.2.1
    · obtain ⟨p, ⟨hp, hpa⟩, huniq⟩ := ih' hD₂ a ha'
      refine ⟨p, ⟨Finset.mem_union_right _ hp, hpa⟩, fun p' ⟨hp', hpa'⟩ => ?_⟩
      rcases Finset.mem_union.1 hp' with hp' | hp'
      · exfalso
        have hm := h₁.mem_leaves p' hp'
        refine Finset.disjoint_left.1 hdisj ?_ ha'
        rcases hpa' with rfl | rfl
        · exact hm.1
        · exact hm.2.1
      · exact huniq p' ⟨hp', hpa'⟩
  | @exchange Γ Δ L hp h₀ ih =>
    intro a ha
    exact ih (hΓ.perm hp.symm) a (by rwa [Sequent.leaves_perm hp])
  | @mix Γ Δ L L' _ h₁ h₂ ih ih' =>
    intro a ha
    obtain ⟨hΓ', hΔ', hd⟩ := Sequent.distinctLeaves_append.1 hΓ
    rw [Sequent.leaves_append, Finset.mem_union] at ha
    rcases ha with ha | ha
    · obtain ⟨p, ⟨hp, hpa⟩, huniq⟩ := ih hΓ' a ha
      refine ⟨p, ⟨Finset.mem_union_left _ hp, hpa⟩, fun p' ⟨hp', hpa'⟩ => ?_⟩
      rcases Finset.mem_union.1 hp' with hp' | hp'
      · exact huniq p' ⟨hp', hpa'⟩
      · exfalso
        have hm := h₂.mem_leaves p' hp'
        refine Finset.disjoint_left.1 hd ha ?_
        rcases hpa' with rfl | rfl
        · exact hm.1
        · exact hm.2.1
    · obtain ⟨p, ⟨hp, hpa⟩, huniq⟩ := ih' hΔ' a ha
      refine ⟨p, ⟨Finset.mem_union_right _ hp, hpa⟩, fun p' ⟨hp', hpa'⟩ => ?_⟩
      rcases Finset.mem_union.1 hp' with hp' | hp'
      · exfalso
        have hm := h₁.mem_leaves p' hp'
        refine Finset.disjoint_left.1 hd ?_ ha
        rcases hpa' with rfl | rfl
        · exact hm.1
        · exact hm.2.1
      · exact huniq p' ⟨hp', hpa'⟩

end ProofLinking

end TranscendentalSyntax.ProofNets
