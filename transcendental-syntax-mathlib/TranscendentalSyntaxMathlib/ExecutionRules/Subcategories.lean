import Mathlib.CategoryTheory.Monoidal.Widesubcategory
import TranscendentalSyntaxMathlib.ExecutionRules.Duality

/-!
# Compact closed subcategories of Prog

Paper IV (Resources), Theorem 3.2 (RES-012), "Two compact closed subcategories", the part of its
proof that holds over any family of series with the rules of `ExecutionRules`
(`TranscendentalSyntaxMathlib/ExecutionRules/Rules.lean`): a property of series that holds for
`0` and for the wires and is closed under sums, relabelling in both directions and execution
(`ClosedSeries`) picks out a compact closed subcategory of `Prog`, with the structure of `Prog`.

**The subcategory.** Its morphisms are those of `Prog` whose series has the property
(`ClosedSeries.homs`), on the same objects: Mathlib's `WideSubcategory`. It contains the
identities, which are wires, and the composites, which are executions of relabelled sums
restricted along an injection (`ClosedSeries.restrict_mem`); so it is a wide subcategory
(`IsMultiplicative`). It contains the tensor products, which are relabelled sums, and the
associativity, unit and symmetry isomorphisms, which are wires (`IsMonoidalStable`,
`IsStableUnderBraiding`); with Mathlib's instances for wide subcategories
(`Mathlib/CategoryTheory/Monoidal/Widesubcategory.lean`) it is a symmetric monoidal category
whose tensor product, unit, associativity, unit and symmetry isomorphisms are those of `Prog`.
The units and counits of the duality of `Prog` are wires: they are morphisms of the subcategory,
and the zigzag identities hold there because they hold in `Prog` (`exactPairingOfMem`). So every
object has its dual `R*` on both sides, with the units and counits of `Prog`
(`ClosedSeries.rigidCategory`): the subcategory is compact closed.

Paper IV's proof says the same: it suffices that the subcategory contain the structure morphisms,
which are sums of wires, and be closed under composition and tensor products. For the series at 1
and the clauses that are `[ ]` or balanced flows of rank at most `k ≤ 2`,
`TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Ranks/Subcategories.lean` checks the closure
properties.

Uses, from this folder: `Prog`, its `Hom`, `comp`, `wires`, `wireSeries`, `tensorHom`,
`Relabelling`, `wiresIso`, `dual`, `Pairing`, `coevaluation`, `evaluation`,
`exactPairingDual`, `exactPairingOfDual`, and the rules `relabel`, `execute`, `restrict`,
`relabel_restrict`, `signedWire`.
-/

namespace Contraction.Logic

open TranscendentalSyntax (Sign)
open Function (Embedding)
open CategoryTheory ExecutionRules
open scoped MonoidalCategory

universe u v

/-! ### Exact pairings in a wide subcategory -/

section WideSubcategory

variable {C : Type*} [Category C] [MonoidalCategory C] {P : MorphismProperty C}
  [P.IsMonoidalStable]

/-- **An exact pairing of the ambient category whose unit and counit lie in `P` is an exact
pairing of the wide subcategory**, with the same unit and counit: the zigzag identities hold in
the subcategory because they hold in the ambient category. -/
@[instance_reducible]
def exactPairingOfMem (X Y : WideSubcategory P) [ExactPairing X.obj Y.obj]
    (hη : P (η_ X.obj Y.obj)) (hε : P (ε_ X.obj Y.obj)) : ExactPairing X Y where
  coevaluation' := ⟨η_ X.obj Y.obj, hη⟩
  evaluation' := ⟨ε_ X.obj Y.obj, hε⟩
  coevaluation_evaluation' := by
    ext
    simp
  evaluation_coevaluation' := by
    ext
    simp

end WideSubcategory

/-! ### Closed properties of series -/

variable (Series : Type u → Type v) [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]

/-- **A property of series closed under the operations that build `Prog`**: it holds for `0`
and for the wires, and is closed under sums, relabelling along injections, in both directions,
and execution. -/
structure ClosedSeries where
  /-- The property, for each type of symbols. -/
  Mem : ∀ {α : Type u}, Series α → Prop
  zero_mem : ∀ {α : Type u}, Mem (0 : Series α)
  add_mem : ∀ {α : Type u} {σ τ : Series α}, Mem σ → Mem τ → Mem (σ + τ)
  wire_mem : ∀ {α : Type u} (a b : α), Mem (wire a b : Series α)
  relabel_mem : ∀ {α β : Type u} (e : α ↪ β) {σ : Series α}, Mem σ → Mem (relabel e σ)
  of_relabel_mem : ∀ {α β : Type u} (e : α ↪ β) {σ : Series α}, Mem (relabel e σ) → Mem σ
  execute_mem : ∀ {α : Type u} (R : Set α) {σ : Series α}, Mem σ → Mem (execute R σ)

namespace ClosedSeries

variable {Series} (C : ClosedSeries Series)

theorem sum_mem {α : Type u} {ι : Type*} (t : Finset ι) {f : ι → Series α}
    (h : ∀ i ∈ t, C.Mem (f i)) : C.Mem (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.zero_mem
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact C.add_mem (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem signedWire_mem {α : Type u} (s : Sign) (a b : α) :
    C.Mem (signedWire wire s a b : Series α) := by
  cases s
  · exact C.wire_mem a b
  · exact C.wire_mem b a

/-- The restriction along an injection keeps the property: it is a series whose relabelling has
it, or `0`. -/
theorem restrict_mem {α β : Type u} (e : α ↪ β) {σ : Series β} (h : C.Mem σ) :
    C.Mem (restrict e σ) := by
  by_cases hσ : ∀ b s, HasLiteral σ b s → b ∈ Set.range e
  · refine C.of_relabel_mem e ?_
    rw [relabel_restrict e hσ]
    exact h
  · unfold restrict
    split_ifs
    exact C.zero_mem

/-- **The morphisms of the subcategory**: those of `Prog` whose series has the property. -/
def homs : MorphismProperty (Prog Series) := fun _ _ f => C.Mem f.series

theorem wires_mem {R S : Prog Series} (e : Prog.Relabelling R S) :
    C.homs (Prog.wires e : R ⟶ S) :=
  C.sum_mem _ fun _ _ => C.signedWire_mem _ _ _

instance : C.homs.IsMultiplicative where
  id_mem R := C.wires_mem (Prog.Relabelling.refl R)
  comp_mem _ _ hf hg :=
    C.restrict_mem _ (C.execute_mem _ (C.add_mem (C.relabel_mem _ hf) (C.relabel_mem _ hg)))

theorem tensorHom_mem {R S R' S' : Prog Series} {f : R ⟶ S} {g : R' ⟶ S'} (hf : C.homs f)
    (hg : C.homs g) : C.homs (f ⊗ₘ g) :=
  C.add_mem (C.relabel_mem _ hf) (C.relabel_mem _ hg)

instance : C.homs.IsMonoidal :=
  .mk' _ fun _ _ hf hg => C.tensorHom_mem hf hg

instance : C.homs.IsMonoidalStable where
  associator_hom_mem _ _ _ := C.wires_mem _
  associator_inv_mem _ _ _ := C.wires_mem _
  leftUnitor_hom_mem _ := C.wires_mem _
  leftUnitor_inv_mem _ := C.wires_mem _
  rightUnitor_hom_mem _ := C.wires_mem _
  rightUnitor_inv_mem _ := C.wires_mem _

instance : C.homs.IsStableUnderBraiding where
  braiding_hom_mem _ _ := C.wires_mem _
  braiding_inv_mem _ _ := C.wires_mem _

/-- The units and counits of the pairings of `Prog` are wires, so morphisms of the subcategory. -/
theorem coevaluation_mem {X Y : Prog Series} (p : Prog.Pairing X Y) :
    C.homs (Prog.coevaluation p) :=
  C.sum_mem _ fun _ _ => C.signedWire_mem _ _ _

theorem evaluation_mem {X Y : Prog Series} (p : Prog.Pairing X Y) :
    C.homs (Prog.evaluation p) :=
  C.sum_mem _ fun _ _ => C.signedWire_mem _ _ _

/-- The dual of an object of the subcategory: the dual of the interface. -/
abbrev dual (X : WideSubcategory C.homs) : WideSubcategory C.homs := ⟨Prog.dual X.obj⟩

/-- `R*` is a right dual of `R` in the subcategory, with the unit and counit of `Prog`. -/
noncomputable instance exactPairingDual (X : WideSubcategory C.homs) :
    ExactPairing X (C.dual X) :=
  exactPairingOfMem X (C.dual X) (C.coevaluation_mem (Prog.Pairing.toDual X.obj))
    (C.evaluation_mem (Prog.Pairing.toDual X.obj))

/-- `R*` is a left dual of `R` in the subcategory, with the unit and counit of `Prog`. -/
noncomputable instance exactPairingOfDual (X : WideSubcategory C.homs) :
    ExactPairing (C.dual X) X :=
  exactPairingOfMem (C.dual X) X (C.coevaluation_mem (Prog.Pairing.ofDual X.obj))
    (C.evaluation_mem (Prog.Pairing.ofDual X.obj))

noncomputable instance (X : WideSubcategory C.homs) : HasRightDual X := ⟨C.dual X⟩

noncomputable instance (X : WideSubcategory C.homs) : HasLeftDual X := ⟨C.dual X⟩

/-- **The subcategory is compact closed**: symmetric monoidal (Mathlib's instance for wide
subcategories) and rigid, every object having its dual on both sides. -/
noncomputable instance rigidCategory : RigidCategory (WideSubcategory C.homs) := {}

/-- The units of the duality of the subcategory are those of `Prog`. -/
theorem coevaluation_hom (X : WideSubcategory C.homs) :
    (η_ X (C.dual X)).hom = η_ X.obj (Prog.dual X.obj) := rfl

/-- The counits of the duality of the subcategory are those of `Prog`. -/
theorem evaluation_hom (X : WideSubcategory C.homs) :
    (ε_ X (C.dual X)).hom = ε_ X.obj (Prog.dual X.obj) := rfl

end ClosedSeries

end Contraction.Logic
