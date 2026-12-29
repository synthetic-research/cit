import Mathlib.CategoryTheory.Sums.Associator
import TranscendentalSyntaxMathlib.Algebra.GroupoidSums

/-!
# Maps of sums over a groupoid

Maps over a groupoid `B` between sums of groupoids over `B`, for Corollary "The Gassmann
obstruction" of Paper I (Structure) at main c21fa109 (STR-130), whose proof writes a programme as
the sum `U + V` of the presentation of one index and that of the other indices, and executes it
beside the context `V + W`.

* `MapOver.sum`: the sum `G ⊕ G'` of two maps over `B`, with their natural isomorphisms; it keeps
  weights and degrees when both maps do (`MapOver.sum_keeps`), and its functor reaches every object
  up to isomorphism when both functors do (`MapOver.essImage_sum`).
* `MapOver.isEquivalence_sum`: **sums respect equivalence over `B`**, as the paragraph after
  Definition "Equivalence over `R_c`" says: the functor of the sum of two maps over `B` whose
  functors are equivalences is an equivalence, through the sums of faithful and of full functors
  (`faithful_sum`, `full_sum`) and `MapOver.essImage_sum`; the functor of the identity map over
  `B` is an equivalence (`MapOver.isEquivalence_id`).
* `MapOver.copair`: the copairing `[G, G']` of two maps over `B` with one target, for Paper I
  (Structure) at main 2d3b8b5d, Corollary 4.23 (STR-065), *Sums*; it keeps weights and degrees
  when both maps do (`MapOver.copair_keeps`), its functor is faithful when both functors are
  (`MapOver.faithful_copair`), and full when both are and no morphism joins an image of the
  first to an image of the second (`MapOver.full_copair`).
* `MapOver.sumAssoc`: the associativity `(X + Y) + Z → X + (Y + Z)` over the identity of `B`, an
  equivalence that keeps weights and degrees (`MapOver.sumAssoc_keeps`);
  `GroupoidOver.Bundled.sumAssoc`, the same for bundled groupoids over `B`.

The package declarations used are `GroupoidOver`, `MapOver` with its fields `functor` and `iso`,
`MapOver.id`, `MapOver.Keeps` with its fields `weight` and `degree`, and `GroupoidOver.Bundled`
with its field `over` (`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); and
`faithful_sum`, `full_sum`, `GroupoidOver.sum` and `GroupoidOver.Bundled.sum`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidSums.lean`). No core declaration is used.
-/

open CategoryTheory

universe u v u' v' u'' v'' u''' v''' u'''' v'''' w

namespace Contraction

namespace MapOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w} {Y : Type u'} [Groupoid.{v'} Y]
  {Y' : Type u''} [Groupoid.{v''} Y'] {Z : Type u'''} [Groupoid.{v'''} Z] {Z' : Type u''''}
  [Groupoid.{v''''} Z'] {X : GroupoidOver B W Y} {X' : GroupoidOver B W Y'}
  {V : GroupoidOver B W Z} {V' : GroupoidOver B W Z'}

/-! ## Sums of maps -/

/-- **The sum of two maps over `B`**: the functor `G ⊕ G'`, with the natural isomorphisms of the
two maps on the two parts. -/
noncomputable def sum (φ : MapOver X X') (ψ : MapOver V V') : MapOver (X.sum V) (X'.sum V') where
  functor := φ.functor.sum ψ.functor
  iso := Functor.sumIsoExt φ.iso ψ.iso

/-- The sum of two maps that keep weights and degrees keeps them. -/
theorem sum_keeps {φ : MapOver X X'} {ψ : MapOver V V'} (h : φ.Keeps) (h' : ψ.Keeps) :
    (φ.sum ψ).Keeps where
  weight a := by rcases a with a | a; exacts [h.weight a, h'.weight a]
  degree a := by rcases a with a | a; exacts [h.degree a, h'.degree a]

/-- When the functors of two maps reach every object up to isomorphism, so does the functor of
their sum. -/
theorem essImage_sum {φ : MapOver X X'} {ψ : MapOver V V'} (h : ∀ y, φ.functor.essImage y)
    (h' : ∀ z, ψ.functor.essImage z) (a : Y' ⊕ Z') : (φ.sum ψ).functor.essImage a := by
  rcases a with y | z
  · obtain ⟨y₀, ⟨i⟩⟩ := h y
    exact ⟨Sum.inl y₀, ⟨(Sum.inl_ Y' Z').mapIso i⟩⟩
  · obtain ⟨z₀, ⟨i⟩⟩ := h' z
    exact ⟨Sum.inr z₀, ⟨(Sum.inr_ Y' Z').mapIso i⟩⟩

/-- The functor of the identity map over `B` is an equivalence. -/
instance isEquivalence_id : (MapOver.id X).functor.IsEquivalence :=
  inferInstanceAs (𝟭 Y).IsEquivalence

/-- **Sums of equivalences**: the functor of the sum of two maps over `B` whose functors are
equivalences is an equivalence. -/
instance isEquivalence_sum {φ : MapOver X X'} {ψ : MapOver V V'} [φ.functor.IsEquivalence]
    [ψ.functor.IsEquivalence] : (φ.sum ψ).functor.IsEquivalence where
  faithful := faithful_sum φ.functor ψ.functor
  full := full_sum φ.functor ψ.functor
  essSurj := ⟨essImage_sum (fun y => Functor.EssSurj.mem_essImage φ.functor y)
    fun z => Functor.EssSurj.mem_essImage ψ.functor z⟩

/-! ## Copairing -/

/-- **The copairing of two maps over `B` with one target**: the functor `[G, G']` on `Y ⊕ Z`,
with the natural isomorphisms of the two maps on the two parts. -/
noncomputable def copair (φ : MapOver X X') (ψ : MapOver V X') : MapOver (X.sum V) X' where
  functor := φ.functor.sum' ψ.functor
  iso := Functor.sumIsoExt φ.iso ψ.iso

/-- The copairing of two maps that keep weights and degrees keeps them. -/
theorem copair_keeps {φ : MapOver X X'} {ψ : MapOver V X'} (h : φ.Keeps) (h' : ψ.Keeps) :
    (φ.copair ψ).Keeps where
  weight a := by rcases a with a | a; exacts [h.weight a, h'.weight a]
  degree a := by rcases a with a | a; exacts [h.degree a, h'.degree a]

/-- The functor of the copairing of two maps with faithful functors is faithful: no morphism
joins the two parts of `Y ⊕ Z`. -/
instance faithful_copair {φ : MapOver X X'} {ψ : MapOver V X'} [φ.functor.Faithful]
    [ψ.functor.Faithful] : (φ.copair ψ).functor.Faithful where
  map_injective {a b} {f g} h := by
    rcases a with a | a <;> rcases b with b | b
    · cases f; cases g
      exact congrArg ULift.up (φ.functor.map_injective h)
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · cases f; cases g
      exact congrArg ULift.up (ψ.functor.map_injective h)

/-- The functor of the copairing of two maps with full functors is full when no morphism joins
an image of the first functor to an image of the second. -/
theorem full_copair {φ : MapOver X X'} {ψ : MapOver V X'} [φ.functor.Full] [ψ.functor.Full]
    (h : ∀ y z, IsEmpty (φ.functor.obj y ⟶ ψ.functor.obj z)) : (φ.copair ψ).functor.Full where
  map_surjective {a b} f := by
    rcases a with a | a <;> rcases b with b | b
    · exact ⟨ULift.up (φ.functor.preimage f), φ.functor.map_preimage f⟩
    · exact (h a b).elim f
    · exact (h b a).elim (Groupoid.inv f)
    · exact ⟨ULift.up (ψ.functor.preimage f), ψ.functor.map_preimage f⟩

/-! ## Associativity -/

variable (X X' V) in
/-- **The associativity of sums over `B`**: the map `(X + X') + V → X + (X' + V)` of Mathlib's
associator, over the identity of `B`. -/
noncomputable def sumAssoc : MapOver ((X.sum X').sum V) (X.sum (X'.sum V)) where
  functor := CategoryTheory.sum.associator Y Y' Z
  iso := Functor.sumIsoExt (Functor.sumIsoExt (Iso.refl _) (Iso.refl _)) (Iso.refl _)

variable (X X' V) in
/-- The associativity map keeps weights and degrees. -/
theorem sumAssoc_keeps : (sumAssoc X X' V).Keeps where
  weight a := by rcases a with (a | a) | a <;> rfl
  degree a := by rcases a with (a | a) | a <;> rfl

/-- The associativity map is an equivalence. -/
instance isEquivalence_sumAssoc : (sumAssoc X X' V).functor.IsEquivalence :=
  inferInstanceAs (CategoryTheory.sum.associator Y Y' Z).IsEquivalence

end MapOver

namespace GroupoidOver

variable {B : Type u} [Groupoid.{v} B] {W : Type w}

/-- **The associativity of sums of bundled groupoids over `B`**: the map
`(X + Y) + Z → X + (Y + Z)` over the identity of `B`. -/
noncomputable def Bundled.sumAssoc (X Y Z : Bundled.{u, v, u', v', w} B W) :
    MapOver ((X.sum Y).sum Z).over (X.sum (Y.sum Z)).over :=
  MapOver.sumAssoc X.over Y.over Z.over

/-- The associativity map of bundled groupoids keeps weights and degrees. -/
theorem Bundled.sumAssoc_keeps (X Y Z : Bundled.{u, v, u', v', w} B W) :
    (Bundled.sumAssoc X Y Z).Keeps :=
  MapOver.sumAssoc_keeps X.over Y.over Z.over

/-- The associativity map of bundled groupoids is an equivalence. -/
instance Bundled.isEquivalence_sumAssoc (X Y Z : Bundled.{u, v, u', v', w} B W) :
    (Bundled.sumAssoc X Y Z).functor.IsEquivalence :=
  inferInstanceAs (MapOver.sumAssoc X.over Y.over Z.over).functor.IsEquivalence

end GroupoidOver

end Contraction
