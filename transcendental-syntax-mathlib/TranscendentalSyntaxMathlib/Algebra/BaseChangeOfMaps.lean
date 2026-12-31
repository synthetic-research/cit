import TranscendentalSyntaxMathlib.Algebra.GroupoidsOver

/-!
# Base change of maps over a groupoid

Maps over a groupoid `B` carried along a functor `F : B ⥤ B'` and a map of weights `φ`, and back
along a full and faithful `F`, for the groupoids over `R_c` of Paper I (Structure) at main
e351704d, read over `R_k` through the functor `E : R_c → R_k` of its Lemma 4.5 (STR-048), which is
full and faithful.

* `MapOver.baseChange`: a map `(G, a) : X → X'` over `B` gives the map `(G, F a)` from
  `X.baseChange F φ` to `X'.baseChange F φ` over `B'`; it keeps weights and degrees when `(G, a)`
  does (`MapOver.baseChange_keeps`).
* `MapOver.ofBaseChange`: when `F` is full and faithful, a map `(G, b)` over `B'` between the base
  changes gives the map `(G, a)` over `B` whose components `a_y` are the morphisms of `B` that `F`
  carries to the `b_y`; its base change is `(G, b)` again (`MapOver.baseChange_ofBaseChange`), and
  it keeps weights and degrees when `(G, b)` does and `φ` is injective
  (`MapOver.ofBaseChange_keeps`).

The package declarations used are, from `TranscendentalSyntaxMathlib/Algebra/`: `GroupoidOver`,
`GroupoidOver.baseChange`, `GroupoidOver.proj`, `GroupoidOver.weight`, `MapOver`, `MapOver.Keeps`,
`MapOver.Keeps.degree`, `MapOver.Keeps.mk`, `MapOver.Keeps.weight`, `MapOver.casesOn`,
`MapOver.functor`, `MapOver.iso` and `MapOver.mk` (`GroupoidsOver.lean`). No core declaration is
used.
-/

open CategoryTheory

universe u v u' v' u'' v'' u''' v''' w w'

namespace Contraction

namespace MapOver

variable {B : Type u} [Groupoid.{v} B] {B' : Type u'} [Groupoid.{v'} B'] {W : Type w}
  {W' : Type w'} {Y : Type u''} [Groupoid.{v''} Y] {Y' : Type u'''} [Groupoid.{v'''} Y']
  {X : GroupoidOver B W Y} {X' : GroupoidOver B W Y'}

/-- **The base change of a map over `B`** along a functor `F : B ⥤ B'` and a map of weights
`φ : W → W'`: the map `(G, a) : X → X'` over `B` gives the map `(G, F a)` from `X.baseChange F φ`
to `X'.baseChange F φ` over `B'`, with the same functor `G` and the natural isomorphism `a`
whiskered by `F`. -/
def baseChange (F : B ⥤ B') (φ : W → W') (G : MapOver X X') :
    MapOver (X.baseChange F φ) (X'.baseChange F φ) where
  functor := G.functor
  iso := Functor.isoWhiskerRight G.iso F ≪≫ Functor.associator _ _ _

/-- The base change of a map over `B` that keeps weights and degrees keeps them. -/
theorem baseChange_keeps (F : B ⥤ B') (φ : W → W') {G : MapOver X X'} (h : G.Keeps) :
    (G.baseChange F φ).Keeps :=
  ⟨fun y => congrArg φ (h.weight y), h.degree⟩

/-- **A map between base changes along a full and faithful functor comes from a map over `B`**:
when `F : B ⥤ B'` is full and faithful, a map `(G, b)` over `B'` from `X.baseChange F φ` to
`X'.baseChange F φ` gives the map `(G, a)` over `B`, with the same functor `G` and, at each object
`y`, the morphism `a_y` of `B` that `F` carries to `b_y`. -/
noncomputable def ofBaseChange {F : B ⥤ B'} (hF : F.FullyFaithful) {φ : W → W'}
    (G : MapOver (X.baseChange F φ) (X'.baseChange F φ)) : MapOver X X' where
  functor := G.functor
  iso := (hF.whiskeringRight Y).preimageIso (G.iso ≪≫ (Functor.associator _ _ _).symm)

/-- The base change of the map over `B` that `MapOver.ofBaseChange` gives is the map over `B'` it
started from. -/
theorem baseChange_ofBaseChange {F : B ⥤ B'} (hF : F.FullyFaithful) {φ : W → W'}
    (G : MapOver (X.baseChange F φ) (X'.baseChange F φ)) :
    (ofBaseChange hF G).baseChange F φ = G := by
  obtain ⟨G₀, a⟩ := G
  refine congrArg (MapOver.mk G₀) (Iso.ext (NatTrans.ext (funext fun y => ?_)))
  show F.map (hF.preimage (a.hom.app y ≫ 𝟙 _)) ≫ 𝟙 _ = a.hom.app y
  exact (Category.comp_id _).trans ((hF.map_preimage _).trans (Category.comp_id _))

/-- **A map read back from the base changes keeps weights and degrees** when the map over `B'`
keeps them and the map of weights `φ` is injective: the weights of the base changes are those of
`X` and `X'` through `φ`, and their degrees are those of `X` and `X'`. -/
theorem ofBaseChange_keeps {F : B ⥤ B'} (hF : F.FullyFaithful) {φ : W → W'}
    {G : MapOver (X.baseChange F φ) (X'.baseChange F φ)} (hφ : Function.Injective φ)
    (hG : G.Keeps) : (ofBaseChange hF G).Keeps :=
  ⟨fun y => hφ (hG.weight y), fun y => hG.degree y⟩

end MapOver

end Contraction
