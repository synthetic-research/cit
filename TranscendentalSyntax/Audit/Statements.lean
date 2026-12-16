import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Audit.Orthogonality
import TranscendentalSyntax.Audit.Sharing
import TranscendentalSyntax.Sources.ES2022

/-!
# The compositional statements of ES2022 and of Eng's thesis

Each statement is a `Prop`, over a type of symbols `Symbol` and index types in one universe, in
each reading of an equality (`Reading`, the paper's Definition 2.13, `def:readings`): on sets of
entries or on counts. A statement that chooses sets of colours does so among the selections
`Selections.Admits s` allows: every set of colours, as printed (`Selections.all`), or the sets
closed under `op`, the paper's Choice 2 (`Selections.opClosed`). A statement over all selections
implies the one over selections closed under `op` (`Lemma317.opClosed` and its companions), so a
failure for the latter is a failure as printed. A statement with an orthogonality is stated for
each test of `Test`: ES2022's three, for all of which it is claimed, and ⊥R with the roots as
printed (`Test.printedRoots`), the old library's reading, kept for comparison.

ES2022 (Eng and Seiller 2022), quoted with page:

* **Lemma 3.17** (Partial pre-execution, p. 28): "Let `Φ` and `Φ′` be constellations and
  `A, B ⊆ C` be sets of colours such that `Φ ⋒_{A∪B} Φ′ = ∅`. We have
  `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′) = Ex_{A∪B}(Φ ⊎ Φ′)`." (`Lemma317`)
* **Theorem 3.18** (Confluence, p. 29): "For any constellation `Φ`, and `A, B ⊆ C` two disjoint sets
  of colours such that `Φ ⋒_{A∪B} Φ′ = ∅`, we have `Ex_B(Ex_A(Φ)) = Ex_{A∪B}(Φ) = Ex_A(Ex_B(Φ))`."
  `Φ′` is not bound; it is read as the proof's `Φ′ := ∅` ("in this case we trivially have
  `Φ ⋒_{A∪B} ∅ = ∅`"), so the premise always holds (`noSharedVariables_empty`). (`Theorem318`)
* **Lemma 5.2** (Invariance of orthogonality under execution, p. 45): "Let `Φ` and `Φ′` be
  constellations such that `Φ ⋒_{A∪B} Φ′ = ∅`. We have `Φ ⊥ Φ′` if and only if `Ex(Φ) ⊥ Φ′` for
  `⊥ ∈ {⊥1, ⊥fin, ⊥R}`." `A` and `B` are not bound; the conclusion and the proof (through Lemma 3.17
  with `Ex`) use all colours, so `A ∪ B` is read as all colours. (`Lemma52`)
* **Lemma 5.12** (Invariance of typing under execution, p. 48): "Let `Φ` be a constellation and `A` a
  behaviour. We have `Φ ∈ A` if and only if `Ex(Φ) ∈ A`." (`Lemma512`)
* **Theorem 5.20** (Associativity of execution, p. 50): "Choose a set of colours `A ⊆ C`. For
  constellations `Φ₁`, `Φ₂` and `Φ₃` such that `Φ₁ ⋒_A Φ₂ ⋒_A Φ₃ = ∅`, we have:
  `Ex_A(Φ₁ ⊎ Ex_A(Φ₂ ⊎ Φ₃)) = Ex_A(Ex_A(Φ₁ ⊎ Φ₂) ⊎ Φ₃)`." (`Theorem520`)
* **Theorem 5.21** (Trefoil Property for execution-based orthogonality, p. 50): "Choose a set of
  colours `A ⊆ C`. For constellations `Φ₁, Φ₂, Φ₃` and for `i, j, k ∈ {1, 2, 3}` such that
  `Φ₁ ⋒_A Φ₂ ⋒_A Φ₃ = ∅`, we have: `Φ₁ ⊥_A Ex_A(Φ₂ ⊎ Φ₃)` if and only if `Ex_A(Φ₁ ⊎ Φ₂) ⊥_A Φ₃`."
  The indices `i, j, k` are unused. (`Theorem521`)
* **Corollary 5.22** (Adjunction, p. 51): "Choose a set of colours `A ⊆ C`. For all constellations
  `Φ_f`, `Φ_a` and `Φ_b` such that `Φ_a ⋒_A Φ_b = ∅`, we have: `Φ_f ⊥_A Φ_a ⊎ Φ_b` if and only if
  `Ex_A(Φ_f ⊎ Φ_a) ⊥_A Φ_b`." (`Corollary522`)

Eng's thesis (version 2), quoted with page; its executions count classes (§69.3: "we write `Ex` for
`AEx`"):

* **Lemma 64.9** (Partial pre-execution, p. 302): "Let `Φ` and `Φ′` be constellations and
  `C, D ⊆ F⁺ ⊎ F⁻` be sets of colours such that `⋒_{C∪D}(Φ, Φ′) = ∅`. We have
  `Ex_{C∪D}(Ex_D(Φ) ⊎ Φ′) = Ex_{C∪D}(Φ ⊎ Φ′)`." (`Lemma649`)
* **Theorem 64.10** (Confluence, p. 304): "For any constellation `Φ`, and `C, D ⊆ F⁺ ⊎ F⁻` two
  disjoint sets of colours, we have `Ex_D(Ex_C(Φ)) = Ex_{C∪D}(Φ) = Ex_C(Ex_D(Φ))`." It is
  ES2022's Theorem 3.18 (`theorem6410_iff_theorem318`). (`Theorem6410`)
* **§69.43** (Associativity of (pairwise) execution, p. 330): "Choose a set of colours
  `C ⊆ F⁺ ⊎ F⁻`. For constellations `Φ₁`, `Φ₂` and `Φ₃` such that `⋒_C(Φ₁, Φ₂, Φ₃) = ∅`, we have:
  `Ex_C(Φ₁ ⊎ Ex_C(Φ₂ ⊎ Φ₃)) = Ex_C(Ex_C(Φ₁ ⊎ Φ₂) ⊎ Φ₃)`." (`Theorem6943`)
* **§69.44** (Trefoil Property for execution-based orthogonality, p. 331): "Let `C ⊆ F⁺ ⊎ F⁻` be a
  set of colours. For constellations `Φ₁, Φ₂, Φ₃` and for `i, j, k ∈ {1, 2, 3}` such that
  `⋒_C(Φ₁, Φ₂, Φ₃) = ∅`, we have: `Φ₁ ⊥_C Ex_C(Φ₂ ⊎ Φ₃)` if and only if `Ex_C(Φ₁ ⊎ Φ₂) ⊥_C Φ₃`."
  (`Theorem6944`)
* **§69.46** (Adjunction, p. 331): "Choose a set of colours `C ⊆ F⁺ ⊎ F⁻`. For all constellations
  `Φ_f`, `Φ_a` and `Φ_b` such that `⋒_C(Φ_a, Φ_b) = ∅`, we have: `Φ_f ⊥_C Φ_a ⊎ Φ_b` if and only
  if `Ex_C(Φ_f ⊎ Φ_a) ⊥_C Φ_b`." The premise is read over `Φ_a ⊎ Φ_b`, as its notation suggests
  (the paper's Section `sec:audit`). (`Corollary6946`)

The premises are those of `Audit/Sharing`: ES2022's shared variables (Definition 3.15) and
the thesis's shared rays (§64.7), under the readings stated there. The equalities are
`Same r`, the orthogonalities `Orthogonal r t` (`Audit/Orthogonality`).

What is proved here, besides the statements: the statements over all selections imply those over
selections closed under `op`; Lemma 5.12 implies the conclusion of Lemma 5.2 for every two
constellations, without its premise, through the behaviour `{Φ′}^⊥` (`Lemma512.orthogonal_iff`),
so a pair where that conclusion fails refutes Lemma 5.12 (`not_lemma512`); and the thesis's
Theorem 64.10 is ES2022's Theorem 3.18 (`theorem6410_iff_theorem318`).
-/

namespace TranscendentalSyntax

namespace ES2022

universe u v

/-- The selections a statement ranges over: every set of colours, as printed, or the sets closed
under `op`, the paper's Choice 2. -/
inductive Selections where
  /-- Every set of colours. -/
  | all
  /-- The sets of colours closed under `op`. -/
  | opClosed
  deriving DecidableEq, Repr

/-- The selection is one the statement ranges over. -/
def Selections.Admits {Symbol : Type u} : Selections → (Colour Symbol → Prop) → Prop
  | .all, _ => True
  | .opClosed, A => OpClosed A

/-- The partial pre-execution `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′)` of ES2022's Lemma 3.17. -/
noncomputable def preExecution {Symbol : Type u} [DecidableEq Symbol] {ι ι' : Type v}
    (Φ : ι → Star Symbol) (Φ' : ι' → Star Symbol) (A B : Colour Symbol → Prop) :
    Execution (union (ex Φ B) Φ') (Colour.union A B) → Star Symbol :=
  ex (union (ex Φ B) Φ') (Colour.union A B)

variable (Symbol : Type u) [DecidableEq Symbol]

/-! ## ES2022 -/

/-- ES2022, Lemma 3.17 (Partial pre-execution, p. 28). -/
def Lemma317 (s : Selections) (r : Reading) : Prop :=
  ∀ (ι ι' : Type v) (Φ : ι → Star Symbol) (Φ' : ι' → Star Symbol) (A B : Colour Symbol → Prop),
    s.Admits A → s.Admits B → NoSharedVariables Φ Φ' (Colour.union A B) →
      Same r (preExecution Φ Φ' A B) (ex (union Φ Φ') (Colour.union A B))

/-- ES2022, Theorem 3.18 (Confluence, p. 29), with the unbound `Φ′` read as `∅`. -/
def Theorem318 (s : Selections) (r : Reading) : Prop :=
  ∀ (ι : Type v) (Φ : ι → Star Symbol) (A B : Colour Symbol → Prop),
    s.Admits A → s.Admits B → Colour.Disjoint A B →
      NoSharedVariables Φ empty (Colour.union A B) →
        Same r (ex (ex Φ A) B) (ex Φ (Colour.union A B)) ∧
          Same r (ex Φ (Colour.union A B)) (ex (ex Φ B) A)

/-- ES2022, Lemma 5.2 (Invariance of orthogonality under execution, p. 45), for one test, with the
unbound `A ∪ B` read as all colours. -/
def Lemma52 (r : Reading) (t : Test) : Prop :=
  ∀ (ι ι' : Type v) (Φ : ι → Star Symbol) (Φ' : ι' → Star Symbol),
    NoSharedVariables Φ Φ' allColours →
      (Orthogonal r t allColours Φ Φ' ↔ Orthogonal r t allColours (ex Φ allColours) Φ')

/-- ES2022, Lemma 5.12 (Invariance of typing under execution, p. 48), for one test. -/
def Lemma512 (r : Reading) (t : Test) : Prop :=
  ∀ X : PreBehaviour.{u, v} Symbol, PreBehaviour.IsBehaviour r t allColours X →
    ∀ (ι : Type v) (Φ : ι → Star Symbol), X ι Φ ↔ X _ (ex Φ allColours)

/-- ES2022, Theorem 5.20 (Associativity of execution, p. 50). -/
def Theorem520 (s : Selections) (r : Reading) : Prop :=
  ∀ (ι₁ ι₂ ι₃ : Type v) (Φ₁ : ι₁ → Star Symbol) (Φ₂ : ι₂ → Star Symbol)
    (Φ₃ : ι₃ → Star Symbol) (A : Colour Symbol → Prop),
    s.Admits A → NoSharedVariables₃ Φ₁ Φ₂ Φ₃ A →
      Same r (ex (union Φ₁ (ex (union Φ₂ Φ₃) A)) A) (ex (union (ex (union Φ₁ Φ₂) A) Φ₃) A)

/-- ES2022, Theorem 5.21 (Trefoil Property for execution-based orthogonality, p. 50), for one
test. -/
def Theorem521 (s : Selections) (r : Reading) (t : Test) : Prop :=
  ∀ (ι₁ ι₂ ι₃ : Type v) (Φ₁ : ι₁ → Star Symbol) (Φ₂ : ι₂ → Star Symbol)
    (Φ₃ : ι₃ → Star Symbol) (A : Colour Symbol → Prop),
    s.Admits A → NoSharedVariables₃ Φ₁ Φ₂ Φ₃ A →
      (Orthogonal r t A Φ₁ (ex (union Φ₂ Φ₃) A) ↔ Orthogonal r t A (ex (union Φ₁ Φ₂) A) Φ₃)

/-- ES2022, Corollary 5.22 (Adjunction, p. 51), for one test. -/
def Corollary522 (s : Selections) (r : Reading) (t : Test) : Prop :=
  ∀ (ι_f ι_a ι_b : Type v) (Φ_f : ι_f → Star Symbol) (Φ_a : ι_a → Star Symbol)
    (Φ_b : ι_b → Star Symbol) (A : Colour Symbol → Prop),
    s.Admits A → NoSharedVariables Φ_a Φ_b A →
      (Orthogonal r t A Φ_f (union Φ_a Φ_b) ↔ Orthogonal r t A (ex (union Φ_f Φ_a) A) Φ_b)

/-! ## Eng's thesis -/

/-- Thesis, Lemma 64.9 (Partial pre-execution, p. 302). -/
def Lemma649 (s : Selections) (r : Reading) : Prop :=
  ∀ (ι ι' : Type v) (Φ : ι → Star Symbol) (Φ' : ι' → Star Symbol) (C D : Colour Symbol → Prop),
    s.Admits C → s.Admits D → NoSharedRays Φ Φ' (Colour.union C D) →
      Same r (preExecution Φ Φ' C D) (ex (union Φ Φ') (Colour.union C D))

/-- Thesis, Theorem 64.10 (Confluence, p. 304). -/
def Theorem6410 (s : Selections) (r : Reading) : Prop :=
  ∀ (ι : Type v) (Φ : ι → Star Symbol) (C D : Colour Symbol → Prop),
    s.Admits C → s.Admits D → Colour.Disjoint C D →
      Same r (ex (ex Φ C) D) (ex Φ (Colour.union C D)) ∧
        Same r (ex Φ (Colour.union C D)) (ex (ex Φ D) C)

/-- Thesis, §69.43 (Associativity of (pairwise) execution, p. 330). -/
def Theorem6943 (s : Selections) (r : Reading) : Prop :=
  ∀ (ι₁ ι₂ ι₃ : Type v) (Φ₁ : ι₁ → Star Symbol) (Φ₂ : ι₂ → Star Symbol)
    (Φ₃ : ι₃ → Star Symbol) (C : Colour Symbol → Prop),
    s.Admits C → NoSharedRays₃ Φ₁ Φ₂ Φ₃ C →
      Same r (ex (union Φ₁ (ex (union Φ₂ Φ₃) C)) C) (ex (union (ex (union Φ₁ Φ₂) C) Φ₃) C)

/-- Thesis, §69.44 (Trefoil Property for execution-based orthogonality, p. 331), for one test. -/
def Theorem6944 (s : Selections) (r : Reading) (t : Test) : Prop :=
  ∀ (ι₁ ι₂ ι₃ : Type v) (Φ₁ : ι₁ → Star Symbol) (Φ₂ : ι₂ → Star Symbol)
    (Φ₃ : ι₃ → Star Symbol) (C : Colour Symbol → Prop),
    s.Admits C → NoSharedRays₃ Φ₁ Φ₂ Φ₃ C →
      (Orthogonal r t C Φ₁ (ex (union Φ₂ Φ₃) C) ↔ Orthogonal r t C (ex (union Φ₁ Φ₂) C) Φ₃)

/-- Thesis, §69.46 (Adjunction, p. 331), for one test, with the premise read over `Φ_a ⊎ Φ_b`. -/
def Corollary6946 (s : Selections) (r : Reading) (t : Test) : Prop :=
  ∀ (ι_f ι_a ι_b : Type v) (Φ_f : ι_f → Star Symbol) (Φ_a : ι_a → Star Symbol)
    (Φ_b : ι_b → Star Symbol) (C : Colour Symbol → Prop),
    s.Admits C → NoSharedRays Φ_a Φ_b C →
      (Orthogonal r t C Φ_f (union Φ_a Φ_b) ↔ Orthogonal r t C (ex (union Φ_f Φ_a) C) Φ_b)

/-! ## As printed, then closed under `op` -/

variable {Symbol}

theorem Lemma317.opClosed {r : Reading} (h : Lemma317.{u, v} Symbol .all r) :
    Lemma317.{u, v} Symbol .opClosed r :=
  fun ι ι' Φ Φ' A B _ _ hs => h ι ι' Φ Φ' A B trivial trivial hs

theorem Theorem318.opClosed {r : Reading} (h : Theorem318.{u, v} Symbol .all r) :
    Theorem318.{u, v} Symbol .opClosed r :=
  fun ι Φ A B _ _ hd hs => h ι Φ A B trivial trivial hd hs

theorem Theorem520.opClosed {r : Reading} (h : Theorem520.{u, v} Symbol .all r) :
    Theorem520.{u, v} Symbol .opClosed r :=
  fun ι₁ ι₂ ι₃ Φ₁ Φ₂ Φ₃ A _ hs => h ι₁ ι₂ ι₃ Φ₁ Φ₂ Φ₃ A trivial hs

theorem Theorem521.opClosed {r : Reading} {t : Test} (h : Theorem521.{u, v} Symbol .all r t) :
    Theorem521.{u, v} Symbol .opClosed r t :=
  fun ι₁ ι₂ ι₃ Φ₁ Φ₂ Φ₃ A _ hs => h ι₁ ι₂ ι₃ Φ₁ Φ₂ Φ₃ A trivial hs

theorem Corollary522.opClosed {r : Reading} {t : Test}
    (h : Corollary522.{u, v} Symbol .all r t) : Corollary522.{u, v} Symbol .opClosed r t :=
  fun ι_f ι_a ι_b Φ_f Φ_a Φ_b A _ hs => h ι_f ι_a ι_b Φ_f Φ_a Φ_b A trivial hs

theorem Lemma649.opClosed {r : Reading} (h : Lemma649.{u, v} Symbol .all r) :
    Lemma649.{u, v} Symbol .opClosed r :=
  fun ι ι' Φ Φ' C D _ _ hs => h ι ι' Φ Φ' C D trivial trivial hs

theorem Theorem6410.opClosed {r : Reading} (h : Theorem6410.{u, v} Symbol .all r) :
    Theorem6410.{u, v} Symbol .opClosed r :=
  fun ι Φ C D _ _ hd => h ι Φ C D trivial trivial hd

theorem Theorem6943.opClosed {r : Reading} (h : Theorem6943.{u, v} Symbol .all r) :
    Theorem6943.{u, v} Symbol .opClosed r :=
  fun ι₁ ι₂ ι₃ Φ₁ Φ₂ Φ₃ C _ hs => h ι₁ ι₂ ι₃ Φ₁ Φ₂ Φ₃ C trivial hs

theorem Theorem6944.opClosed {r : Reading} {t : Test} (h : Theorem6944.{u, v} Symbol .all r t) :
    Theorem6944.{u, v} Symbol .opClosed r t :=
  fun ι₁ ι₂ ι₃ Φ₁ Φ₂ Φ₃ C _ hs => h ι₁ ι₂ ι₃ Φ₁ Φ₂ Φ₃ C trivial hs

theorem Corollary6946.opClosed {r : Reading} {t : Test}
    (h : Corollary6946.{u, v} Symbol .all r t) : Corollary6946.{u, v} Symbol .opClosed r t :=
  fun ι_f ι_a ι_b Φ_f Φ_a Φ_b C _ hs => h ι_f ι_a ι_b Φ_f Φ_a Φ_b C trivial hs

/-! ## Relations between the statements -/

/-- **The thesis's Theorem 64.10 is ES2022's Theorem 3.18**: the premise ES2022 adds,
`Φ ⋒_{A∪B} ∅ = ∅`, always holds. -/
theorem theorem6410_iff_theorem318 {s : Selections} {r : Reading} :
    Theorem6410.{u, v} Symbol s r ↔ Theorem318.{u, v} Symbol s r :=
  ⟨fun h ι Φ A B hA hB hd _ => h ι Φ A B hA hB hd,
    fun h ι Φ C D hC hD hd => h ι Φ C D hC hD hd (noSharedVariables_empty Φ _)⟩

/-- **Lemma 5.12 gives the conclusion of Lemma 5.2 for every two constellations**, without its
premise: apply it to the behaviour `{Φ′}^⊥`, whose members are the constellations orthogonal to
`Φ′`. -/
theorem Lemma512.orthogonal_iff {r : Reading} {t : Test} (h : Lemma512.{u, v} Symbol r t)
    {ι ι' : Type v} (Φ : ι → Star Symbol) (Φ' : ι' → Star Symbol) :
    Orthogonal r t allColours Φ Φ' ↔ Orthogonal r t allColours (ex Φ allColours) Φ' := by
  have h' := h ((PreBehaviour.singleton Φ').orthogonal r t allColours)
    (PreBehaviour.isBehaviour_orthogonal r t allColours _) ι Φ
  rwa [PreBehaviour.mem_orthogonal_singleton, PreBehaviour.mem_orthogonal_singleton] at h'

/-- A pair for which the conclusion of Lemma 5.2 fails, whatever its premise, refutes
Lemma 5.12. -/
theorem not_lemma512 {r : Reading} {t : Test} {ι ι' : Type v} {Φ : ι → Star Symbol}
    {Φ' : ι' → Star Symbol}
    (h : ¬ (Orthogonal r t allColours Φ Φ' ↔ Orthogonal r t allColours (ex Φ allColours) Φ')) :
    ¬ Lemma512.{u, v} Symbol r t :=
  fun h' => h (h'.orthogonal_iff Φ Φ')

end ES2022

end TranscendentalSyntax
