import TranscendentalSyntaxMathlib.ContractionSystems.CoherenceLaws

/-!
# The pseudo-action of executions

Paper I (Structure) at main 0e8f3800, Section 4: the rest of the pseudo-action of Proposition 4.27
(Coherence, `prop:coherence`, STR-069), for every contraction system that satisfies (C1)-(C4),
and its instance for multiplicities in Theorem 4.34(3) (`thm:multiplicities`, STR-076). With the
laws of `CoherenceLaws.lean` and the facts on maps of `MapsAndEquivalences.lean` and
`Multiplicities.lean`, the executions satisfy every condition of a pseudo-action, its coherence
conditions read as the laws (P) and (T1)-(T3), at every groupoid `X` over `R_k`, for selections
whose products are given by equations.

* **Isomorphisms of maps over `R_k`**: the identity isomorphism of a map is over `R_k`
  (`Contraction.MapOver.IsoOverBy.refl`), so are composites `β' • β` of isomorphisms over `R_k`
  (`Contraction.MapOver.IsoOverBy.trans`), and so is `H ∘ β ∘ L`, with the components
  `H(β_{L z})` (`Contraction.MapOver.whiskerIso`, `Contraction.MapOver.whiskerIso_hom_app`,
  `Contraction.MapOver.IsoOverBy.whisker`). The paper's `K` is `L` here, as `K` names the
  contraction system.
* **`Int_σ` on isomorphisms of maps** (`intMapIso`, Lemma 4.11(2)) keeps identities
  (`intMapIso_refl`), the composites `β' • β` (`intMapIso_trans`) and the composites `H ∘ β ∘ L`
  (`intMapIso_whisker`). On maps it keeps identities and composites by `intMap_id` and
  `intMap_comp`.
* **The expansions and `ι` are natural in isomorphisms of maps** `γ : F ≅ F'` over `R_k`:
  `Int_{σσ'}(γ) ∘ Expand = Expand ∘ Int_{σ'}Int_σ(γ)` and `Int_1(γ) ∘ ι = ι ∘ γ`
  (`ExpandIsoNatural`, `LoneIsoNatural`, `expandTo_isoNatural`, `loneTo_isoNatural`). In maps they
  are natural by `expandTo_naturality` and `loneTo_naturality`.
* **`α`, `λ` and `ρ` are natural in maps** `F : X → X'` over `R_k`:
  `Int_{σ₁σ₂σ₃}(F) ∘ α^X = α^{X'} ∘ Int_{σ₃}Int_{σ₂}Int_{σ₁}(F)`, and the same for `λ` and `ρ`
  with `Int_σ(F)` (`AssocNatural`, `UnitLeftNatural`, `UnitRightNatural`,
  `expandToAssocIso_natural`, `expandToUnitLeftIso_natural`, `expandToUnitRightIso_natural`).
* **Multiplicities** (Theorem 4.34(3)): the same for the selections `(m, R)`, with `expandMult`
  and `loneMult` (`expandMult_isoNatural`, `loneMult_isoNatural`, `expandMult_assocNatural`,
  `expandMult_unitLeftNatural`, `expandMult_unitRightNatural`), their products read as in
  `CoherenceLaws.lean`.

Lean reads each equation between isomorphisms of maps at each object, as `CoherenceLaws.lean`
reads the laws. The maps on its two sides are equal, but not by definition: `Int_σ` keeps
composites of maps up to equality (`intMapObj_comp`), and the expansions and `ι` are natural in
maps up to equality. These equations are read at each object as `eqToHom`. The components of
`Int_σ(γ)`, and the expansions of their images, have the identity bijections and the morphisms
`γ_x` at the members, so each equation for `γ` holds by computation
(`int_hom_eq_eqToHom_comp`). `α`, `λ` and `ρ` and their images under `Int_σ(F)` rename
(`renames_intMap_map_base`), so their naturality holds as the laws do. The equality of the other
composites of `α`, `λ` and `ρ`, with more stages or more units, and the form of the proposition
for programmes are by hand.
-/

open CategoryTheory

universe u v w w' x x' y y' t t' s s'

namespace Contraction

namespace MapOver

section IsoOver

universe ub vb uw u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

variable {B : Type ub} [Groupoid.{vb} B] {W : Type uw}
  {Y₁ : Type u₁} [Groupoid.{v₁} Y₁] {Y₂ : Type u₂} [Groupoid.{v₂} Y₂]
  {Y₃ : Type u₃} [Groupoid.{v₃} Y₃] {Y₄ : Type u₄} [Groupoid.{v₄} Y₄]
  {X₁ : GroupoidOver B W Y₁} {X₂ : GroupoidOver B W Y₂} {X₃ : GroupoidOver B W Y₃}
  {X₄ : GroupoidOver B W Y₄}

/-- The identity isomorphism of a map over `B` is an isomorphism over `B`. -/
theorem IsoOverBy.refl (F : MapOver X₂ X₃) : F.IsoOverBy F (Iso.refl F.functor) := fun y => by
  rw [Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The composite `β' • β` of isomorphisms over `B` is an isomorphism over `B`. -/
theorem IsoOverBy.trans {F F' F'' : MapOver X₂ X₃} {β : F.functor ≅ F'.functor}
    {β' : F'.functor ≅ F''.functor} (hβ : F.IsoOverBy F' β) (hβ' : F'.IsoOverBy F'' β') :
    F.IsoOverBy F'' (β ≪≫ β') := fun y => by
  rw [Iso.trans_hom, NatTrans.comp_app, CategoryTheory.Functor.map_comp, ← Category.assoc, hβ y,
    hβ' y]

/-- The isomorphism `H ∘ β ∘ L : H ∘ F ∘ L ≅ H ∘ F' ∘ L` of maps over `B`, with the components
`H(β_{L z})`. -/
def whiskerIso (L : MapOver X₁ X₂) {F F' : MapOver X₂ X₃} (β : F.functor ≅ F'.functor)
    (H : MapOver X₃ X₄) : (L.comp (F.comp H)).functor ≅ (L.comp (F'.comp H)).functor :=
  Functor.isoWhiskerLeft L.functor (Functor.isoWhiskerRight β H.functor)

/-- The components of `H ∘ β ∘ L` are the `H(β_{L z})`. -/
theorem whiskerIso_hom_app (L : MapOver X₁ X₂) {F F' : MapOver X₂ X₃}
    (β : F.functor ≅ F'.functor) (H : MapOver X₃ X₄) (z : Y₁) :
    (whiskerIso L β H).hom.app z = H.functor.map (β.hom.app (L.functor.obj z)) :=
  rfl

/-- `H ∘ β ∘ L` is an isomorphism over `B` when `β` is, by the naturality of the isomorphism of
`H`. -/
theorem IsoOverBy.whisker (L : MapOver X₁ X₂) {F F' : MapOver X₂ X₃}
    {β : F.functor ≅ F'.functor} (hβ : F.IsoOverBy F' β) (H : MapOver X₃ X₄) :
    (L.comp (F.comp H)).IsoOverBy (L.comp (F'.comp H)) (whiskerIso L β H) := fun z => by
  have hn := H.iso.hom.naturality (β.hom.app (L.functor.obj z))
  have hb := hβ (L.functor.obj z)
  simp only [Functor.comp_map] at hn
  simp only [comp, whiskerIso_hom_app, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
    Functor.associator_inv_app, Category.comp_id, Category.assoc]
  rw [← hn, ← Category.assoc (F.iso.hom.app _), hb]

end IsoOver

end MapOver

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

attribute [local instance] GroupoidOver.decEqPositions

/-! ## `Int_σ` on isomorphisms of maps -/

section IntIso

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
  {Z : GroupoidOver.{u, v, w, w', t, t'} K} {Y' : GroupoidOver.{u, v, w, w', s, s'} K}
  (h2 : K.Natural) (σ : Selection ℕ Ty)

/-- A morphism `f` between executions is `eqToHom ≫ g ≫ eqToHom` for a morphism `g` between equal
executions whose morphism of families is that of `f`, read heterogeneously. -/
theorem int_hom_eq_eqToHom_comp {e₁ e₂ e₁' e₂' : (int h2 σ X).Obj}
    (f : e₁ ⟶ e₂) (g : e₁' ⟶ e₂') (p : e₁ = e₁') (q : e₂' = e₂)
    (hb : HEq (Marked.Hom.base f) (Marked.Hom.base g)) : f = eqToHom p ≫ g ≫ eqToHom q := by
  subst p q
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Marked.hom_ext (eq_of_heq hb)

/-- The image of a renaming under `Int_σ(F)` renames. -/
theorem renames_intMap_map_base (F : MapOver X Y) {e e' : (int h2 σ X).Obj} {f : e ⟶ e'}
    (hf : (Marked.Hom.base f).Renames) :
    (Marked.Hom.base ((intMap F h2 σ).functor.map f)).Renames := fun i => by
  obtain ⟨q, hq⟩ := hf i
  exact ⟨congrArg F.functor.obj q, (congrArg F.functor.map hq).trans (eqToHom_map _ _)⟩

/-- **`Int_σ` keeps identity isomorphisms of maps** (Paper I, Proposition 4.27): `Int_σ(id_F)` is
the identity of `Int_σ(F)`. -/
theorem intMapIso_refl (F : MapOver X Y) :
    intMapIso h2 σ (Contraction.MapOver.IsoOverBy.refl F) = Iso.refl _ :=
  Iso.ext <| NatTrans.ext <| funext fun _ => Marked.hom_ext rfl

/-- **`Int_σ` keeps composites `β' • β`** of isomorphisms of maps (Paper I, Proposition 4.27). -/
theorem intMapIso_trans {F F' F'' : MapOver X Y} {β : F.functor ≅ F'.functor}
    {β' : F'.functor ≅ F''.functor} (hβ : F.IsoOverBy F' β) (hβ' : F'.IsoOverBy F'' β') :
    intMapIso h2 σ (hβ.trans hβ') = intMapIso h2 σ hβ ≪≫ intMapIso h2 σ hβ' :=
  Iso.ext <| NatTrans.ext <| funext fun _ => Marked.hom_ext rfl

/-- `Int_σ(H ∘ F ∘ L)` is `Int_σ(H) ∘ Int_σ(F) ∘ Int_σ(L)` on executions. -/
theorem intMapObj_comp₃ (L : MapOver X Y) (F : MapOver Y Z) (H : MapOver Z Y')
    (e : (int h2 σ X).Obj) :
    (intMap (L.comp (F.comp H)) h2 σ).functor.obj e =
      (intMap H h2 σ).functor.obj ((intMap F h2 σ).functor.obj ((intMap L h2 σ).functor.obj e)) :=
  (intMapObj_comp h2 σ L (F.comp H) e).trans (intMapObj_comp h2 σ F H _)

/-- **`Int_σ` keeps composites `H ∘ β ∘ L`** (Paper I, Proposition 4.27):
`Int_σ(H ∘ β ∘ L) = Int_σ(H) ∘ Int_σ(β) ∘ Int_σ(L)`, at each execution `e`, with
`Int_σ(H ∘ F ∘ L) = Int_σ(H) ∘ Int_σ(F) ∘ Int_σ(L)` read as `eqToHom`. -/
theorem intMapIso_whisker (L : MapOver X Y) {F F' : MapOver Y Z} {β : F.functor ≅ F'.functor}
    (hβ : F.IsoOverBy F' β) (H : MapOver Z Y') (e : (int h2 σ X).Obj) :
    (intMapIso h2 σ (hβ.whisker L H)).hom.app e =
      eqToHom (intMapObj_comp₃ h2 σ L F H e) ≫
        (intMap H h2 σ).functor.map
          ((intMapIso h2 σ hβ).hom.app ((intMap L h2 σ).functor.obj e)) ≫
        eqToHom (intMapObj_comp₃ h2 σ L F' H e).symm :=
  int_hom_eq_eqToHom_comp h2 σ _ _ _ _ HEq.rfl

end IntIso

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-! ## The expansions and `ι` in isomorphisms of maps -/

section IsoNatural

variable {σ σ' τ τ₀ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}
  {X' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- **`Expand` is natural in isomorphisms of maps** (Paper I, Proposition 4.27), for selections
whose product is given by an equation: for an isomorphism `γ : F ≅ F'` over `R_k` of maps
`X → X'`, `Int_{σσ'}(γ) ∘ Expand_{σ, σ'} = Expand_{σ, σ'} ∘ Int_{σ'}Int_σ(γ)` at each object `Γ`,
with the naturality of `Expand` in `F` and in `F'` read as `eqToHom`. -/
def ExpandIsoNatural (h : σ * σ' = τ) {F F' : MapOver X X'} {γ : F.functor ≅ F'.functor}
    (hγ : F.IsoOverBy F' γ) : Prop :=
  ∀ Γ : (int h2 σ' (int h2 σ X)).Obj,
    (intMapIso h2 τ hγ).hom.app ((expandTo h1 h2 h3 h4 h).functor.obj Γ) =
      eqToHom (expandTo_naturality_app h1 h2 h3 h4 h F Γ).symm ≫
        (expandTo h1 h2 h3 h4 h).functor.map
          ((intMapIso h2 σ' (intMap_isoOverBy h2 σ hγ)).hom.app Γ) ≫
        eqToHom (expandTo_naturality_app h1 h2 h3 h4 h F' Γ)

/-- **`ι` is natural in isomorphisms of maps** (Paper I, Proposition 4.27), for `ι_X` read through
`1 = τ₀`: for an isomorphism `γ : F ≅ F'` over `R_k` of maps `X → X'`,
`Int_{τ₀}(γ) ∘ ι = ι ∘ γ` at each object `x`, with the naturality of `ι` in `F` and in `F'` read
as `eqToHom`. -/
def LoneIsoNatural (h₀ : 1 = τ₀) {F F' : MapOver X X'} {γ : F.functor ≅ F'.functor}
    (hγ : F.IsoOverBy F' γ) : Prop :=
  ∀ x : X.Obj,
    (intMapIso h2 τ₀ hγ).hom.app ((loneTo h2 h4 h₀ X).functor.obj x) =
      eqToHom (loneTo_naturality_app h2 h4 h₀ F x).symm ≫
        (loneTo h2 h4 h₀ X').functor.map (γ.hom.app x) ≫
        eqToHom (loneTo_naturality_app h2 h4 h₀ F' x)

/-- **Paper I, Proposition 4.27**: `Expand` is natural in isomorphisms of maps over `R_k`. -/
theorem expandTo_isoNatural (h : σ * σ' = τ) {F F' : MapOver X X'}
    {γ : F.functor ≅ F'.functor} (hγ : F.IsoOverBy F' γ) :
    ExpandIsoNatural h1 h2 h3 h4 h hγ := fun _ =>
  int_hom_eq_eqToHom_comp h2 τ _ _ _ _ HEq.rfl

/-- **Paper I, Proposition 4.27**: `ι` is natural in isomorphisms of maps over `R_k`. -/
theorem loneTo_isoNatural (h₀ : 1 = τ₀) {F F' : MapOver X X'} {γ : F.functor ≅ F'.functor}
    (hγ : F.IsoOverBy F' γ) : LoneIsoNatural h2 h4 h₀ hγ := fun _ =>
  int_hom_eq_eqToHom_comp h2 τ₀ _ _ _ _ HEq.rfl

end IsoNatural

/-! ## `α`, `λ` and `ρ` in maps -/

section AssocNatural

variable {σ₁ σ₂ σ₃ τ₁₂ τ₂₃ τ : Selection ℕ Ty}
  (h₁₂ : σ₁ * σ₂ = τ₁₂) (h₂₃ : σ₂ * σ₃ = τ₂₃) (h : τ₁₂ * σ₃ = τ) (h' : σ₁ * τ₂₃ = τ)
  {X : GroupoidOver.{u, v, w, w', x, x'} K} {X' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- The first composite `Expand_{σ₁σ₂, σ₃} ∘ Int_{σ₃}(Expand_{σ₁, σ₂})` is natural in `F`, at
`Γ`. -/
theorem expandToAssocLeft_naturality_app (F : MapOver X X')
    (Γ : (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))).Obj) :
    (intMap F h2 τ).functor.obj ((expandToAssocLeft h1 h2 h3 h4 h₁₂ h (X := X)).functor.obj Γ) =
      (expandToAssocLeft h1 h2 h3 h4 h₁₂ h (X := X')).functor.obj
        ((intMap (intMap (intMap F h2 σ₁) h2 σ₂) h2 σ₃).functor.obj Γ) :=
  (expandTo_naturality_app h1 h2 h3 h4 h F _).symm.trans <|
    congrArg (expandTo h1 h2 h3 h4 h (X := X')).functor.obj <|
      (intMapObj_comp h2 σ₃ (expandTo h1 h2 h3 h4 h₁₂) (intMap F h2 τ₁₂) Γ).symm.trans <|
        (congrArg (fun G => (intMap G h2 σ₃).functor.obj Γ)
          (expandTo_naturality h1 h2 h3 h4 h₁₂ F).symm).trans
          (intMapObj_comp h2 σ₃ _ _ Γ)

/-- The second composite `Expand_{σ₁, σ₂σ₃} ∘ Expand_{σ₂, σ₃}` is natural in `F`, at `Γ`. -/
theorem expandToAssocRight_naturality_app (F : MapOver X X')
    (Γ : (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))).Obj) :
    (intMap F h2 τ).functor.obj ((expandToAssocRight h1 h2 h3 h4 h₂₃ h' (X := X)).functor.obj Γ) =
      (expandToAssocRight h1 h2 h3 h4 h₂₃ h' (X := X')).functor.obj
        ((intMap (intMap (intMap F h2 σ₁) h2 σ₂) h2 σ₃).functor.obj Γ) :=
  (expandTo_naturality_app h1 h2 h3 h4 h' F _).symm.trans <|
    congrArg (expandTo h1 h2 h3 h4 h' (X := X')).functor.obj
      (expandTo_naturality_app h1 h2 h3 h4 h₂₃ (intMap F h2 σ₁) Γ).symm

/-- **`α` is natural in maps** (Paper I, Proposition 4.27), for selections whose products are
given by equations: for a map `F : X → X'` over `R_k`,
`Int_{σ₁σ₂σ₃}(F) ∘ α^X = α^{X'} ∘ Int_{σ₃}Int_{σ₂}Int_{σ₁}(F)` at each object `Γ`, with the
naturality of the two composites in `F` read as `eqToHom`. -/
def AssocNatural (F : MapOver X X') : Prop :=
  ∀ Γ : (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))).Obj,
    (intMap F h2 τ).functor.map ((expandToAssocIso h1 h2 h3 h4 h₁₂ h₂₃ h h' X).hom.app Γ) =
      eqToHom (expandToAssocLeft_naturality_app h1 h2 h3 h4 h₁₂ h F Γ) ≫
        (expandToAssocIso h1 h2 h3 h4 h₁₂ h₂₃ h h' X').hom.app
          ((intMap (intMap (intMap F h2 σ₁) h2 σ₂) h2 σ₃).functor.obj Γ) ≫
        eqToHom (expandToAssocRight_naturality_app h1 h2 h3 h4 h₂₃ h' F Γ).symm

/-- **Paper I, Proposition 4.27**: `α` is natural in maps over `R_k`. -/
theorem expandToAssocIso_natural (F : MapOver X X') :
    AssocNatural h1 h2 h3 h4 h₁₂ h₂₃ h h' F := by
  intro Γ
  rw [int_eqToHom_eq h2, int_eqToHom_eq h2]
  apply Marked.hom_ext
  refine IndexedFamily.Hom.Renames.ext ?_ ?_ (Equiv.ext fun ⟨_, _, _⟩ => rfl)
  · exact renames_intMap_map_base h2 τ F (fun _ => ⟨rfl, rfl⟩)
  · exact renames_int_comp_base h2 (renames_intEqHom_base h2 _)
      (renames_int_comp_base h2 (fun _ => ⟨rfl, rfl⟩) (renames_intEqHom_base h2 _))

end AssocNatural

section UnitNatural

variable {σ τ₀ : Selection ℕ Ty} (h₀ : 1 = τ₀) {X : GroupoidOver.{u, v, w, w', x, x'} K}
  {X' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- `Expand_{τ₀, σ} ∘ Int_σ(ι)` is natural in `F`, at `e`. -/
theorem expandToUnitLeft_naturality_app (h : τ₀ * σ = σ) (F : MapOver X X')
    (e : (int h2 σ X).Obj) :
    (intMap F h2 σ).functor.obj ((expandToUnitLeft h1 h2 h3 h4 h₀ h (X := X)).functor.obj e) =
      (expandToUnitLeft h1 h2 h3 h4 h₀ h (X := X')).functor.obj
        ((intMap F h2 σ).functor.obj e) :=
  (expandTo_naturality_app h1 h2 h3 h4 h F _).symm.trans <|
    congrArg (expandTo h1 h2 h3 h4 h (X := X')).functor.obj <|
      (intMapObj_comp h2 σ (loneTo h2 h4 h₀ X) (intMap F h2 τ₀) e).symm.trans <|
        (congrArg (fun G => (intMap G h2 σ).functor.obj e)
          (loneTo_naturality h2 h4 h₀ F).symm).trans
          (intMapObj_comp h2 σ F (loneTo h2 h4 h₀ X') e)

/-- `Expand_{σ, τ₀} ∘ ι` is natural in `F`, at `e`. -/
theorem expandToUnitRight_naturality_app (h : σ * τ₀ = σ) (F : MapOver X X')
    (e : (int h2 σ X).Obj) :
    (intMap F h2 σ).functor.obj ((expandToUnitRight h1 h2 h3 h4 h₀ h (X := X)).functor.obj e) =
      (expandToUnitRight h1 h2 h3 h4 h₀ h (X := X')).functor.obj
        ((intMap F h2 σ).functor.obj e) :=
  (expandTo_naturality_app h1 h2 h3 h4 h F _).symm.trans <|
    congrArg (expandTo h1 h2 h3 h4 h (X := X')).functor.obj
      (loneTo_naturality_app h2 h4 h₀ (intMap F h2 σ) e).symm

/-- **`λ` is natural in maps** (Paper I, Proposition 4.27), through equations of selections: for a
map `F : X → X'` over `R_k`, `Int_σ(F) ∘ λ^X = λ^{X'} ∘ Int_σ(F)` at each object `e`, with the
naturality of `Expand_{τ₀, σ} ∘ Int_σ(ι)` in `F` read as `eqToHom`. -/
def UnitLeftNatural (h : τ₀ * σ = σ) (F : MapOver X X') : Prop :=
  ∀ e : (int h2 σ X).Obj,
    (intMap F h2 σ).functor.map ((expandToUnitLeftIso h1 h2 h3 h4 h₀ X h).hom.app e) =
      eqToHom (expandToUnitLeft_naturality_app h1 h2 h3 h4 h₀ h F e) ≫
        (expandToUnitLeftIso h1 h2 h3 h4 h₀ X' h).hom.app ((intMap F h2 σ).functor.obj e)

/-- **`ρ` is natural in maps** (Paper I, Proposition 4.27), through equations of selections: for a
map `F : X → X'` over `R_k`, `Int_σ(F) ∘ ρ^X = ρ^{X'} ∘ Int_σ(F)` at each object `e`, with the
naturality of `Expand_{σ, τ₀} ∘ ι` in `F` read as `eqToHom`. -/
def UnitRightNatural (h : σ * τ₀ = σ) (F : MapOver X X') : Prop :=
  ∀ e : (int h2 σ X).Obj,
    (intMap F h2 σ).functor.map ((expandToUnitRightIso h1 h2 h3 h4 h₀ X h).hom.app e) =
      eqToHom (expandToUnitRight_naturality_app h1 h2 h3 h4 h₀ h F e) ≫
        (expandToUnitRightIso h1 h2 h3 h4 h₀ X' h).hom.app ((intMap F h2 σ).functor.obj e)

/-- **Paper I, Proposition 4.27**: `λ` is natural in maps over `R_k`. -/
theorem expandToUnitLeftIso_natural (h : τ₀ * σ = σ) (F : MapOver X X') :
    UnitLeftNatural h1 h2 h3 h4 h₀ h F := by
  intro e
  rw [int_eqToHom_eq h2]
  apply Marked.hom_ext
  refine IndexedFamily.Hom.Renames.ext ?_ ?_ (Equiv.ext fun ⟨_, _⟩ => rfl)
  · exact renames_intMap_map_base h2 σ F (fun _ => ⟨rfl, rfl⟩)
  · exact renames_int_comp_base h2 (renames_intEqHom_base h2 _) (fun _ => ⟨rfl, rfl⟩)

/-- **Paper I, Proposition 4.27**: `ρ` is natural in maps over `R_k`. -/
theorem expandToUnitRightIso_natural (h : σ * τ₀ = σ) (F : MapOver X X') :
    UnitRightNatural h1 h2 h3 h4 h₀ h F := by
  intro e
  rw [int_eqToHom_eq h2]
  apply Marked.hom_ext
  refine IndexedFamily.Hom.Renames.ext ?_ ?_ (Equiv.ext fun ⟨_, _⟩ => rfl)
  · exact renames_intMap_map_base h2 σ F (fun _ => ⟨rfl, rfl⟩)
  · exact renames_int_comp_base h2 (renames_intEqHom_base h2 _) (fun _ => ⟨rfl, rfl⟩)

end UnitNatural

/-! ## Multiplicities -/

section Multiplicities

variable (R : Set Ty) {X : GroupoidOver.{u, v, w, w', x, x'} K}
  {X' : GroupoidOver.{u, v, w, w', y, y'} K}

/-- **Paper I, Theorem 4.34(3)**: the expansion of multiplicities `m` and `m'` is natural in
isomorphisms of maps over `R_k`. -/
theorem expandMult_isoNatural (m m' : Sym → ℕ) {F F' : MapOver X X'}
    {γ : F.functor ≅ F'.functor} (hγ : F.IsoOverBy F' γ) :
    ExpandIsoNatural h1 h2 h3 h4 (K.multiplicitySelection_add R m m') hγ :=
  expandTo_isoNatural h1 h2 h3 h4 _ hγ

/-- **Paper I, Theorem 4.34(3)**: `ι` of multiplicities is natural in isomorphisms of maps over
`R_k`. -/
theorem loneMult_isoNatural {F F' : MapOver X X'} {γ : F.functor ≅ F'.functor}
    (hγ : F.IsoOverBy F' γ) : LoneIsoNatural h2 h4 (K.multiplicitySelection_zero R).symm hγ :=
  loneTo_isoNatural h2 h4 _ hγ

/-- **Paper I, Theorem 4.34(3)**: `α` of multiplicities `m₁`, `m₂` and `m₃` is natural in maps
over `R_k`, with the products `m₁ + m₂`, `m₂ + m₃` and `m₁ + m₂ + m₃`. -/
theorem expandMult_assocNatural (m₁ m₂ m₃ : Sym → ℕ) (F : MapOver X X') :
    AssocNatural h1 h2 h3 h4 (K.multiplicitySelection_add R m₁ m₂)
      (K.multiplicitySelection_add R m₂ m₃) (K.multiplicitySelection_add R (m₁ + m₂) m₃)
      (multiplicitySelection_mul_eq R (add_assoc m₁ m₂ m₃).symm) F :=
  expandToAssocIso_natural h1 h2 h3 h4 _ _ _ _ F

/-- **Paper I, Theorem 4.34(3)**: `λ` of a multiplicity `m` is natural in maps over `R_k`. -/
theorem expandMult_unitLeftNatural (m : Sym → ℕ) (F : MapOver X X') :
    UnitLeftNatural h1 h2 h3 h4 (K.multiplicitySelection_zero R).symm
      (multiplicitySelection_mul_eq R (zero_add m)) F :=
  expandToUnitLeftIso_natural h1 h2 h3 h4 _ _ F

/-- **Paper I, Theorem 4.34(3)**: `ρ` of a multiplicity `m` is natural in maps over `R_k`. -/
theorem expandMult_unitRightNatural (m : Sym → ℕ) (F : MapOver X X') :
    UnitRightNatural h1 h2 h3 h4 (K.multiplicitySelection_zero R).symm
      (multiplicitySelection_mul_eq R (add_zero m)) F :=
  expandToUnitRightIso_natural h1 h2 h3 h4 _ _ F

end Multiplicities

end ContractionSystem

end Contraction
