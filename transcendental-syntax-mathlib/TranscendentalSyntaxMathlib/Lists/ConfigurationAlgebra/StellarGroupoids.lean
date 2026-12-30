import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.StellarSystemAxioms

/-!
# Groupoids over `R_c` and programmes in stellar resolution

Paper I (Structure) at main 34894def, Sections 3.2 and 3.3, for the groupoid `R_c` on finite types
of positions of `Lists/ConfigurationAlgebra/StellarSystemAxioms.lean` (`StellarList`,
Definition 3.3, STR-020).

* `StellarList.GroupoidOver`: a groupoid over `R_c`, the papers' bundled form
  `GroupoidOver.Bundled` over `R_c` with weights in `[0, ∞]`: a groupoid with finite hom-sets, a
  functor `p` to `R_c`, and a weight and a degree at each object, equal on isomorphic objects.
* `StellarList.GroupoidOver.overConfigurations`: a groupoid over `R_c` read over `R_k` of stellar
  resolution through `E` (the paragraph after Lemma 4.5, STR-048), the base change along
  `E = StellarList.toConfigurations` with the same weights and degrees. Its families and their
  positions (`ContractionSystem.Family`, `ContractionSystem.Family.Pos`) carry the interactions
  of `Lists/ConfigurationAlgebra/StellarInteractions.lean`.
* `StellarList.labels`, `StellarList.presented`: the labels `labels(K)` of a labelled list
  (Definition 3.1, STR-018), and the requirement `Req(O)` that a set of labels presents, the
  labels complementary to one of them (Definition 3.2, STR-019).
* `StellarList.Programme`: **a programme** (Definition 3.4, STR-021): a groupoid over `R_c` with
  degrees at least `1` and a requirement `Req(X)` that contains what the labels of every `p(x)`
  require, the representation invariant.

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`:
`GroupoidOver.Bundled`, `GroupoidOver.Bundled.Obj`, `GroupoidOver.Bundled.baseChange`,
`GroupoidOver.Bundled.groupoid`, `GroupoidOver.Bundled.over`, `GroupoidOver.degree`,
`GroupoidOver.proj` and `GroupoidOver.weight` (`GroupoidsOver.lean`). From
`TranscendentalSyntaxMathlib/ContractionSystems/`: `ContractionSystem.Configurations`,
`ContractionSystem.GroupoidOver` and `ContractionSystem.instGroupoidConfigurations`
(`PartialSystems.lean`). From `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`: `Label`,
`Label.Complementary`, `Label.mk` and `PlacedLabelledList.label`
(`PlacedLabelledConfiguration.lean`); `StellarConfiguration` and `stellarSystem`
(`StellarSystem.lean`); and `StellarList`, `StellarList.S`, `StellarList.instGroupoid`,
`StellarList.list` and `StellarList.toConfigurations` (`StellarSystemAxioms.lean`). No core
declaration is used.
-/

namespace Contraction

open CategoryTheory

universe u v x x'

namespace StellarList

variable (Symbol : Type u)

/- The universes `x` and `x'` of the objects and of their morphisms occur only in the universe of
the type below, with that `v` of the positions, as for Mathlib's bundled categories, so the
universe linter is off for it. -/
set_option linter.checkUnivs false in
/-- **A groupoid over `R_c`** (Paper I at main 34894def, Definition 3.4 and Lemma 4.12), on
finite types of positions: a groupoid with finite hom-sets, a functor `p` to `R_c`, and a weight
`w(x) ∈ [0, ∞]` and a degree `n(x) ∈ ℕ` at each object, equal on isomorphic objects. -/
abbrev GroupoidOver : Type _ :=
  Contraction.GroupoidOver.Bundled.{_, _, x, x', 0} (StellarList.{u, v} Symbol) ENNReal

variable {Symbol}

/-- The labels `labels(K)` of a labelled list (Paper I at main 34894def, Definition 3.1,
STR-018): its labels, each up to renaming. -/
def labels (K : StellarList.{u, v} Symbol) : Set (Label Symbol) :=
  Set.range fun r => Label.mk (K.list.label r)

/-- The requirement `Req(O)` that a set of labels presents (Paper I at main 34894def,
Definition 3.2, STR-019): the labels complementary to one of `O`. -/
def presented (O : Set (Label Symbol)) : Set (Label Symbol) :=
  {a | ∃ b ∈ O, a.Complementary b}

namespace GroupoidOver

variable (X : StellarList.GroupoidOver.{u, v, x, x'} Symbol)

/-- The labelled list `p(x)` of an object. -/
abbrev list (y : X.Obj) : StellarList.{u, v} Symbol :=
  X.over.proj.obj y

/-- **A groupoid over `R_c` read over `R_k`** of stellar resolution (Paper I at main 34894def,
the paragraph after Lemma 4.5, STR-048): the functor `p` followed by `E`, with the same weights and
degrees, the base change along `E`. -/
noncomputable def overConfigurations :
    ContractionSystem.GroupoidOver.{v, max u v, u, u, x, x'} (stellarSystem.{u, v} Symbol) :=
  Contraction.GroupoidOver.Bundled.baseChange toConfigurations id X

/-- Read over `R_k`, the configuration of an object is the class of its labelled list. -/
theorem overConfigurations_proj_obj (y : X.Obj) :
    X.overConfigurations.over.proj.obj y = toConfigurations.obj (X.list y) :=
  rfl

/-- Read over `R_k`, a groupoid over `R_c` keeps its weights. -/
theorem overConfigurations_weight (y : X.Obj) :
    X.overConfigurations.over.weight y = X.over.weight y :=
  rfl

/-- Read over `R_k`, a groupoid over `R_c` keeps its degrees. -/
theorem overConfigurations_degree (y : X.Obj) :
    X.overConfigurations.over.degree y = X.over.degree y :=
  rfl

end GroupoidOver

variable (Symbol) in
/-- **A programme** (Paper I at main 34894def, Definition 3.4, STR-021), on finite types of
positions: a groupoid over `R_c` with finite hom-sets, with degrees at least `1`, and a
requirement `Req(X)` that contains what the labels of every `p(x)` require,
`Req(labels(p(x))) ⊆ Req(X)`, the representation invariant. -/
structure Programme where
  /-- The groupoid over `R_c`: the functor `p`, the weights and the degrees. -/
  toGroupoidOver : StellarList.GroupoidOver.{u, v, x, x'} Symbol
  /-- The requirement `Req(X)`. -/
  requirement : Set (Label Symbol)
  /-- The degrees are at least `1`. -/
  one_le_degree (y : toGroupoidOver.Obj) : 1 ≤ toGroupoidOver.over.degree y
  /-- The representation invariant `Req(labels(p(x))) ⊆ Req(X)`. -/
  presented_labels_subset (y : toGroupoidOver.Obj) :
    presented (toGroupoidOver.list y).labels ⊆ requirement

end StellarList

end Contraction
