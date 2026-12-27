import TranscendentalSyntaxMathlib.ContractionSystems.Coherence

/-!
# The laws of the pseudo-action of executions

Paper I (Structure) at main 0e8f3800, Section 4: the coherence conditions of the pseudo-action of
Proposition 4.27 (Coherence, `prop:coherence`, STR-069), for every contraction system that
satisfies (C1)-(C4) and every groupoid `X` over `R_k`, and their instances for multiplicities in
Theorem 4.34(3) (`thm:multiplicities`, STR-076): the composites of the isomorphisms `α`, `λ` and
`ρ` between the same two maps agree, for four stages, the law (P), and for three stages one of
which is the unit, the laws (T1)-(T3).

* **Renamings** (`IndexedFamily.Hom.Renames`): a morphism of families renames when its morphism
  at each member is an `eqToHom`; renamings with the same bijection are equal
  (`IndexedFamily.Hom.Renames.ext`), and they compose (`IndexedFamily.Hom.Renames.comp`,
  `IndexedFamily.Hom.renames_eqToHom`).
* **The isomorphisms through equations of selections**: the associator `α` and the unit
  isomorphisms `λ` and `ρ` of Proposition 4.27, for expansions read through any equations of
  selections (`expandTo`) and for `ι_X` read through `(0, ∅) = τ₀` (`loneTo`, natural in maps,
  `loneTo_naturality`), given by their components, the renamings `(j, (v, u)) ↦ ((j, v), u)`,
  `(u, 1) ↦ u` and `(1, u) ↦ u` with identity morphisms (`expandToAssocIso`,
  `expandToUnitLeftIso`, `expandToUnitRightIso`, `expandToAssocIso_renames`,
  `expandToUnitLeftIso_renames`, `expandToUnitRightIso_renames`); they are isomorphisms over
  `R_k` (`expandToAssocIso_isoOverBy`, `expandToUnitLeftIso_isoOverBy`,
  `expandToUnitRightIso_isoOverBy`).
* **The laws** (`PentagonLaw`, `MiddleUnitLaw`, `LeftUnitLaw`, `RightUnitLaw`): (P) the two ways
  of re-bracketing four stages by `α` agree (`pentagonLaw`); (T1), (T2) and (T3) the same for
  three stages with the unit in the middle, first or last, with `λ` and `ρ` (`middleUnitLaw`,
  `leftUnitLaw`, `rightUnitLaw`); in particular for the monoid's own products of selections, each
  bracketed to the left, and its unit (`pentagonLaw_mul`, `middleUnitLaw_mul`, `leftUnitLaw_mul`,
  `rightUnitLaw_mul`).
* **Multiplicities** (Theorem 4.34(3)): the four laws for the selections `(m, R)`
  (`expandMult_pentagonLaw`, `expandMult_middleUnitLaw`, `expandMult_leftUnitLaw`,
  `expandMult_rightUnitLaw`), their products read through `(m, R) (m', R) = (m + m', R)` and
  `(0, R) = (0, ∅)` (Lemma 4.9(3)) and the equations of addition
  (`multiplicitySelection_mul_eq`); there `expandTo` is `expandMult` and `loneTo` is `loneMult`
  (`expandTo_multiplicitySelection_add`, `loneTo_multiplicitySelection_zero`).

Lean reads each law at each object `Γ`, as an equation of components: two isomorphisms of maps
are equal when their components are. Each side composes the components in the order of the
paper's `•`, and `H ∘ β ∘ K` has the components `H(β_{K z})`. The two sides of a law are
isomorphisms between maps that are equal, not definitionally: `Int_σ` keeps composites and
identities of maps up to equality (`intMapObj_comp`, `intMapObj_id`), and the naturality of
`Expand` and `ι` in maps is an equation of maps (`expandTo_naturality`, `loneTo_naturality`). The
laws read these equations at each object as `eqToHom`, as the paper reads them as equalities; in
(P) and (T2) the naturality of `Expand` is whiskered by an expansion, `Expand(eqToHom _)`, and in
(T3) that of `ι`. The products of selections are read through equations, as in
`Coherence.lean`: each law takes the equations of its products as hypotheses, which for the
monoid's own products, bracketed to the left, are those of associativity and of the unit. The rest
of the pseudo-action, that `Int_σ` keeps identities and composites of isomorphisms of maps, that
the expansions and `ι` are natural in isomorphisms of maps, and that `α`, `λ` and `ρ` are natural
in maps, is in `PseudoAction.lean`; the equality of the other composites, with more stages or more
units, and the form of the proposition for programmes are by hand.
-/

open CategoryTheory

universe u v w w' x x' y y'

namespace Contraction

namespace IndexedFamily

namespace Hom

variable {Y : Type*} [Groupoid Y] {F F' F'' : IndexedFamily Y}

/-- A morphism of families **renames** when its morphism at each member is an `eqToHom`. -/
def Renames (f : F ⟶ F') : Prop :=
  ∀ i, ∃ h : F.member i = F'.member (f.perm i), f.map i = eqToHom h

/-- Two renamings with the same bijection are equal. -/
theorem Renames.ext {f g : F ⟶ F'} (hf : f.Renames) (hg : g.Renames) (hp : f.perm = g.perm) :
    f = g :=
  ext' hp fun i => by
    obtain ⟨_, e⟩ := hf i
    obtain ⟨_, e'⟩ := hg i
    rw [e, e', eqToHom_trans]

/-- Renamings compose. -/
theorem Renames.comp {f : F ⟶ F'} {g : F' ⟶ F''} (hf : f.Renames) (hg : g.Renames) :
    (f ≫ g).Renames := fun i => by
  obtain ⟨h, e⟩ := hf i
  obtain ⟨h', e'⟩ := hg (f.perm i)
  exact ⟨h.trans h', by rw [comp_map, e, e', eqToHom_trans]; rfl⟩

/-- `eqToHom` between families renames. -/
theorem renames_eqToHom (q : F = F') : (eqToHom q).Renames := by
  subst q
  exact fun _ => ⟨rfl, rfl⟩

end Hom

end IndexedFamily

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

attribute [local instance] GroupoidOver.decEqPositions

variable (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)

/-! ## The isomorphisms through equations of selections -/

section AssocTo

variable {σ₁ σ₂ σ₃ τ₁₂ τ₂₃ τ : Selection ℕ Ty}
  (h₁₂ : σ₁ * σ₂ = τ₁₂) (h₂₃ : σ₂ * σ₃ = τ₂₃) (h : τ₁₂ * σ₃ = τ) (h' : σ₁ * τ₂₃ = τ)
  {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- The first composite `Expand_{σ₁σ₂, σ₃} ∘ Int_{σ₃}(Expand_{σ₁, σ₂})`, through equations. -/
noncomputable abbrev expandToAssocLeft :
    MapOver (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))) (int h2 τ X) :=
  (intMap (expandTo h1 h2 h3 h4 h₁₂ (X := X)) h2 σ₃).comp (expandTo h1 h2 h3 h4 h)

/-- The second composite `Expand_{σ₁, σ₂σ₃} ∘ Expand^{Int_{σ₁}(X)}_{σ₂, σ₃}`, through
equations. -/
noncomputable abbrev expandToAssocRight :
    MapOver (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))) (int h2 τ X) :=
  (expandTo h1 h2 h3 h4 h₂₃ (X := int h2 σ₁ X)).comp (expandTo h1 h2 h3 h4 h')

/-- The component of the associator through equations at `Γ`: the renaming
`(j, (v, u)) ↦ ((j, v), u)` with identity morphisms. -/
noncomputable def expandToAssocHom (Γ : (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))).Obj) :
    Marked.Hom ((expandToAssocLeft h1 h2 h3 h4 h₁₂ h).functor.obj Γ).toMarked
      ((expandToAssocRight h1 h2 h3 h4 h₂₃ h').functor.obj Γ).toMarked where
  base := IndexedFamily.Hom.mk
    (Equiv.sigmaAssoc fun j v =>
      ((Γ.toMarked.y.member j).toMarked.y.member v).toMarked.y.Index).symm
    fun _ => 𝟙 _
  map_N := by
    subst h₁₂ h₂₃ h
    exact (expandAssocHom h1 h2 h3 h4 Γ).map_N
  map_c := by
    subst h₁₂ h₂₃ h
    exact (expandAssocHom h1 h2 h3 h4 Γ).map_c

variable (X) in
/-- **The associator `α` through equations** (Paper I, Proposition 4.27), by its components. -/
noncomputable def expandToAssocIso :
    (expandToAssocLeft h1 h2 h3 h4 h₁₂ h (X := X)).functor ≅
      (expandToAssocRight h1 h2 h3 h4 h₂₃ h').functor :=
  NatIso.ofComponents
    (fun Γ => (Groupoid.isoEquivHom _ _).symm (expandToAssocHom h1 h2 h3 h4 h₁₂ h₂₃ h h' Γ))
    fun _ => Marked.hom_ext <| IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl) fun ⟨_, _, _⟩ =>
      (Category.comp_id _).trans ((Category.id_comp _).symm.trans (Category.comp_id _).symm)

/-- **Paper I, Proposition 4.27**: the component of `α` at `Γ` renames each instance
`(j, (v, u))` of the first image to `((j, v), u)`, with the identity morphism. -/
theorem expandToAssocIso_renames (Γ : (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X))).Obj)
    (z : ((expandToAssocLeft h1 h2 h3 h4 h₁₂ h).functor.obj Γ).toMarked.y.Index) :
    (Marked.Hom.base ((expandToAssocIso h1 h2 h3 h4 h₁₂ h₂₃ h h' X).hom.app Γ)).perm z =
        ⟨⟨z.1, z.2.1⟩, z.2.2⟩ ∧
      (Marked.Hom.base ((expandToAssocIso h1 h2 h3 h4 h₁₂ h₂₃ h h' X).hom.app Γ)).map z =
        𝟙 _ :=
  ⟨rfl, rfl⟩

/-- **Paper I, Proposition 4.27**: `α` through equations is an isomorphism over `R_k`. -/
theorem expandToAssocIso_isoOverBy :
    (expandToAssocLeft h1 h2 h3 h4 h₁₂ h (X := X)).IsoOverBy
      (expandToAssocRight h1 h2 h3 h4 h₂₃ h') (expandToAssocIso h1 h2 h3 h4 h₁₂ h₂₃ h h' X) := by
  subst h₁₂ h₂₃ h
  exact expandAssoc_isoOverBy h1 h2 h3 h4

end AssocTo

section UnitsTo

variable {σ τ₀ : Selection ℕ Ty} (h₀ : 1 = τ₀)

variable (X : GroupoidOver.{u, v, w, w', x, x'} K) in
/-- `ι_X` read into `Int_{τ₀}(X)` through `(0, ∅) = τ₀`. -/
noncomputable def loneTo : MapOver X (int h2 τ₀ X) :=
  (lone h2 h4.1 (inert_one X)).comp (intRelabel h2 h₀)

variable {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- `Expand_{τ₀, σ} ∘ Int_σ(ι_X)`, through equations. -/
noncomputable abbrev expandToUnitLeft (h : τ₀ * σ = σ) : MapOver (int h2 σ X) (int h2 σ X) :=
  (intMap (loneTo h2 h4 h₀ X) h2 σ).comp (expandTo h1 h2 h3 h4 h)

/-- `Expand_{σ, τ₀} ∘ ι_{Int_σ(X)}`, through equations. -/
noncomputable abbrev expandToUnitRight (h : σ * τ₀ = σ) : MapOver (int h2 σ X) (int h2 σ X) :=
  (loneTo h2 h4 h₀ (int h2 σ X)).comp (expandTo h1 h2 h3 h4 h)

/-- The component of the left unit isomorphism through equations: the renaming `(u, 1) ↦ u`. -/
noncomputable def expandToUnitLeftHom (h : τ₀ * σ = σ) (e : (int h2 σ X).Obj) :
    Marked.Hom ((expandToUnitLeft h1 h2 h3 h4 h₀ h).functor.obj e).toMarked e.toMarked where
  base := IndexedFamily.Hom.mk ⟨fun z => z.1, fun u => ⟨u, PUnit.unit⟩, fun _ => rfl, fun _ => rfl⟩
    fun _ => 𝟙 _
  map_N := by
    subst h₀
    exact (expandUnitLeftHom h1 h2 h3 h4 e).map_N
  map_c := by
    subst h₀
    exact (expandUnitLeftHom h1 h2 h3 h4 e).map_c

/-- The component of the right unit isomorphism through equations: the renaming `(1, u) ↦ u`. -/
noncomputable def expandToUnitRightHom (h : σ * τ₀ = σ) (e : (int h2 σ X).Obj) :
    Marked.Hom ((expandToUnitRight h1 h2 h3 h4 h₀ h).functor.obj e).toMarked e.toMarked where
  base := IndexedFamily.Hom.mk ⟨fun z => z.2, fun u => ⟨PUnit.unit, u⟩, fun _ => rfl, fun _ => rfl⟩
    fun _ => 𝟙 _
  map_N := by
    subst h₀
    exact (expandUnitRightHom h1 h2 h3 h4 e).map_N
  map_c := by
    subst h₀
    exact (expandUnitRightHom h1 h2 h3 h4 e).map_c

variable (X) in
/-- **The left unit isomorphism `λ` through equations** (Paper I, Proposition 4.27), by its
components. -/
noncomputable def expandToUnitLeftIso (h : τ₀ * σ = σ) :
    (expandToUnitLeft h1 h2 h3 h4 h₀ h (X := X)).functor ≅
      (Contraction.MapOver.id (int h2 σ X).over).functor :=
  NatIso.ofComponents
    (fun e => (Groupoid.isoEquivHom _ _).symm (expandToUnitLeftHom h1 h2 h3 h4 h₀ h e))
    fun _ => Marked.hom_ext <| IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl) fun ⟨_, _⟩ =>
      (Category.comp_id _).trans ((Category.id_comp _).symm.trans (Category.comp_id _).symm)

variable (X) in
/-- **The right unit isomorphism `ρ` through equations** (Paper I, Proposition 4.27), by its
components. -/
noncomputable def expandToUnitRightIso (h : σ * τ₀ = σ) :
    (expandToUnitRight h1 h2 h3 h4 h₀ h (X := X)).functor ≅
      (Contraction.MapOver.id (int h2 σ X).over).functor :=
  NatIso.ofComponents
    (fun e => (Groupoid.isoEquivHom _ _).symm (expandToUnitRightHom h1 h2 h3 h4 h₀ h e))
    fun _ => Marked.hom_ext <| IndexedFamily.Hom.ext' (Equiv.ext fun _ => rfl) fun ⟨_, _⟩ =>
      (Category.comp_id _).trans ((Category.id_comp _).symm.trans (Category.comp_id _).symm)

/-- **Paper I, Proposition 4.27**: the component of `λ` at `e` renames each instance `(u, 1)` to
`u`, with the identity morphism. -/
theorem expandToUnitLeftIso_renames (h : τ₀ * σ = σ) (e : (int h2 σ X).Obj)
    (z : ((expandToUnitLeft h1 h2 h3 h4 h₀ h).functor.obj e).toMarked.y.Index) :
    (Marked.Hom.base ((expandToUnitLeftIso h1 h2 h3 h4 h₀ X h).hom.app e)).perm z = z.1 ∧
      (Marked.Hom.base ((expandToUnitLeftIso h1 h2 h3 h4 h₀ X h).hom.app e)).map z = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- **Paper I, Proposition 4.27**: the component of `ρ` at `e` renames each instance `(1, u)` to
`u`, with the identity morphism. -/
theorem expandToUnitRightIso_renames (h : σ * τ₀ = σ) (e : (int h2 σ X).Obj)
    (z : ((expandToUnitRight h1 h2 h3 h4 h₀ h).functor.obj e).toMarked.y.Index) :
    (Marked.Hom.base ((expandToUnitRightIso h1 h2 h3 h4 h₀ X h).hom.app e)).perm z = z.2 ∧
      (Marked.Hom.base ((expandToUnitRightIso h1 h2 h3 h4 h₀ X h).hom.app e)).map z = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- **Paper I, Proposition 4.27**: `λ` through equations is an isomorphism over `R_k`. -/
theorem expandToUnitLeftIso_isoOverBy (h : τ₀ * σ = σ) :
    (expandToUnitLeft h1 h2 h3 h4 h₀ h (X := X)).IsoOverBy (MapOver.id _)
      (expandToUnitLeftIso h1 h2 h3 h4 h₀ X h) := by
  subst h₀
  exact expandUnitLeft_isoOverBy h1 h2 h3 h4

/-- **Paper I, Proposition 4.27**: `ρ` through equations is an isomorphism over `R_k`. -/
theorem expandToUnitRightIso_isoOverBy (h : σ * τ₀ = σ) :
    (expandToUnitRight h1 h2 h3 h4 h₀ h (X := X)).IsoOverBy (MapOver.id _)
      (expandToUnitRightIso h1 h2 h3 h4 h₀ X h) := by
  subst h₀
  exact expandUnitRight_isoOverBy h1 h2 h3 h4

/-- **Paper I, Theorem 4.34(2)** through equations: `ι` read through `(0, ∅) = τ₀` is natural in
maps `F : X → X'` over `R_k`, `ι_{X'} ∘ F = Int_{τ₀}(F) ∘ ι_X`. -/
theorem loneTo_naturality {X' : GroupoidOver.{u, v, w, w', y, y'} K} (F : MapOver X X') :
    F.comp (loneTo h2 h4 h₀ X') = (loneTo h2 h4 h₀ X).comp (intMap F h2 τ₀) := by
  subst h₀
  rw [loneTo, loneTo, intRelabel_rfl, intRelabel_rfl, MapOver.comp_id, MapOver.comp_id]
  exact lone_naturality h2 h4.1 (inert_one X) (inert_one X') F

end UnitsTo

/-! ## The laws -/

section Laws

variable {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- The morphism between equal executions whose morphism of families is the `eqToHom` between
their families. -/
noncomputable def intEqHom {τ : Selection ℕ Ty} {e e' : (int h2 τ X).Obj} (p : e = e') :
    e ⟶ e' where
  base := eqToHom (congrArg (fun e : Execution τ X => e.toMarked.y) p)
  map_N := by
    subst p
    exact (𝟙 e.toMarked : e.toMarked ⟶ e.toMarked).map_N
  map_c := by
    subst p
    exact (𝟙 e.toMarked : e.toMarked ⟶ e.toMarked).map_c

/-- `eqToHom` between executions is `intEqHom`. -/
theorem int_eqToHom_eq {τ : Selection ℕ Ty} {e e' : (int h2 τ X).Obj} (p : e = e') :
    eqToHom p = intEqHom h2 p := by
  subst p
  exact Marked.hom_ext rfl

/-- `intEqHom` renames. -/
theorem renames_intEqHom_base {τ : Selection ℕ Ty} {e e' : (int h2 τ X).Obj} (p : e = e') :
    (Marked.Hom.base (intEqHom h2 p)).Renames :=
  IndexedFamily.Hom.renames_eqToHom (congrArg (fun e : Execution τ X => e.toMarked.y) p)

/-- Renamings of executions compose. -/
theorem renames_int_comp_base {τ : Selection ℕ Ty} {e e' e'' : (int h2 τ X).Obj} {f : e ⟶ e'}
    {g : e' ⟶ e''} (hf : (Marked.Hom.base f).Renames) (hg : (Marked.Hom.base g).Renames) :
    (Marked.Hom.base (f ≫ g)).Renames :=
  IndexedFamily.Hom.Renames.comp hf hg

/-- The image of an `intEqHom` under a map renames. -/
theorem renames_map_intEqHom {σ τ : Selection ℕ Ty} {Y : GroupoidOver.{u, v, w, w', y, y'} K}
    (G : MapOver (int h2 σ Y) (int h2 τ X)) {e e' : (int h2 σ Y).Obj} (p : e = e') :
    (Marked.Hom.base (G.functor.map (intEqHom h2 p))).Renames := by
  subst p
  rw [show intEqHom h2 (rfl : e = e) = 𝟙 e from Marked.hom_ext rfl,
    CategoryTheory.Functor.map_id]
  exact fun _ => ⟨rfl, rfl⟩

/-- The naturality of `Expand` in `F` (`expandTo_naturality`), at `Γ`. -/
theorem expandTo_naturality_app {σ σ' τ : Selection ℕ Ty} (h : σ * σ' = τ)
    {X' : GroupoidOver.{u, v, w, w', y, y'} K} (F : MapOver X X')
    (Γ : (int h2 σ' (int h2 σ X)).Obj) :
    (expandTo h1 h2 h3 h4 h).functor.obj ((intMap (intMap F h2 σ) h2 σ').functor.obj Γ) =
      (intMap F h2 τ).functor.obj ((expandTo h1 h2 h3 h4 h).functor.obj Γ) :=
  congrArg (fun H : MapOver (int h2 σ' (int h2 σ X)) (int h2 τ X') => H.functor.obj Γ)
    (expandTo_naturality h1 h2 h3 h4 h F)

/-- The naturality of `ι` in `F` (`loneTo_naturality`), at `x`. -/
theorem loneTo_naturality_app {τ₀ : Selection ℕ Ty} (h₀ : 1 = τ₀)
    {X' : GroupoidOver.{u, v, w, w', y, y'} K} (F : MapOver X X') (x : X.Obj) :
    (loneTo h2 h4 h₀ X').functor.obj (F.functor.obj x) =
      (intMap F h2 τ₀).functor.obj ((loneTo h2 h4 h₀ X).functor.obj x) :=
  congrArg (fun H : MapOver X (int h2 τ₀ X') => H.functor.obj x) (loneTo_naturality h2 h4 h₀ F)

variable (X) in
/-- **The law (P)** of a pseudo-action (Paper I, Proposition 4.27), for selections
`σ₁, …, σ₄` whose products are given by equations, at `X`:
`(Expand_{σ₁, σ₂σ₃σ₄} ∘ α_{σ₂, σ₃, σ₄}) • (α_{σ₁, σ₂σ₃, σ₄} ∘ Int_{σ₄}(Expand_{σ₂, σ₃})) •
(Expand_{σ₁σ₂σ₃, σ₄} ∘ Int_{σ₄}(α_{σ₁, σ₂, σ₃}))` equals
`(α_{σ₁, σ₂, σ₃σ₄} ∘ Expand_{σ₃, σ₄}) • (α_{σ₁σ₂, σ₃, σ₄} ∘ Int_{σ₄}Int_{σ₃}(Expand_{σ₁, σ₂}))`
at each object `Γ`, with `α_{σ₂, σ₃, σ₄}` and `Expand_{σ₂, σ₃}` at `Int_{σ₁}(X)` and
`Expand_{σ₃, σ₄}` at `Int_{σ₂}Int_{σ₁}(X)`. `Int_{σ₄}` keeps the composite
`Expand_{σ₁, σ₂σ₃} ∘ Expand_{σ₂, σ₃}` and the composite of the first two maps on the right,
and `Expand_{σ₃, σ₄}` is natural in `Expand_{σ₁, σ₂}`; these equations are read as `eqToHom`. -/
def PentagonLaw {σ₁ σ₂ σ₃ σ₄ τ₁₂ τ₂₃ τ₃₄ τ₁₂₃ τ₂₃₄ τ : Selection ℕ Ty}
    (h₁₂ : σ₁ * σ₂ = τ₁₂) (h₂₃ : σ₂ * σ₃ = τ₂₃) (h₃₄ : σ₃ * σ₄ = τ₃₄)
    (h₁₂_₃ : τ₁₂ * σ₃ = τ₁₂₃) (h₁_₂₃ : σ₁ * τ₂₃ = τ₁₂₃) (h₂₃_₄ : τ₂₃ * σ₄ = τ₂₃₄)
    (h₂_₃₄ : σ₂ * τ₃₄ = τ₂₃₄) (h₁₂₃_₄ : τ₁₂₃ * σ₄ = τ) (h₁_₂₃₄ : σ₁ * τ₂₃₄ = τ)
    (h₁₂_₃₄ : τ₁₂ * τ₃₄ = τ) : Prop :=
  ∀ Γ : (int h2 σ₄ (int h2 σ₃ (int h2 σ₂ (int h2 σ₁ X)))).Obj,
    (expandTo h1 h2 h3 h4 h₁₂₃_₄).functor.map
        ((intMapIso h2 σ₄ (expandToAssocIso_isoOverBy h1 h2 h3 h4 h₁₂ h₂₃ h₁₂_₃ h₁_₂₃
          (X := X))).hom.app Γ) ≫
      eqToHom (congrArg (expandTo h1 h2 h3 h4 h₁₂₃_₄).functor.obj
        (intMapObj_comp h2 σ₄ (expandTo h1 h2 h3 h4 h₂₃ (X := int h2 σ₁ X))
          (expandTo h1 h2 h3 h4 h₁_₂₃) Γ)) ≫
      (expandToAssocIso h1 h2 h3 h4 h₁_₂₃ h₂₃_₄ h₁₂₃_₄ h₁_₂₃₄ X).hom.app
        ((intMap (expandTo h1 h2 h3 h4 h₂₃ (X := int h2 σ₁ X)) h2 σ₄).functor.obj Γ) ≫
      (expandTo h1 h2 h3 h4 h₁_₂₃₄).functor.map
        ((expandToAssocIso h1 h2 h3 h4 h₂₃ h₃₄ h₂₃_₄ h₂_₃₄ (int h2 σ₁ X)).hom.app Γ) =
    eqToHom (congrArg (expandTo h1 h2 h3 h4 h₁₂₃_₄).functor.obj
        (intMapObj_comp h2 σ₄ (intMap (expandTo h1 h2 h3 h4 h₁₂ (X := X)) h2 σ₃)
          (expandTo h1 h2 h3 h4 h₁₂_₃) Γ)) ≫
      (expandToAssocIso h1 h2 h3 h4 h₁₂_₃ h₃₄ h₁₂₃_₄ h₁₂_₃₄ X).hom.app
        ((intMap (intMap (expandTo h1 h2 h3 h4 h₁₂ (X := X)) h2 σ₃) h2 σ₄).functor.obj Γ) ≫
      (expandTo h1 h2 h3 h4 h₁₂_₃₄).functor.map
        (eqToHom (expandTo_naturality_app h1 h2 h3 h4 h₃₄ (expandTo h1 h2 h3 h4 h₁₂ (X := X))
          Γ)) ≫
      (expandToAssocIso h1 h2 h3 h4 h₁₂ h₂_₃₄ h₁₂_₃₄ h₁_₂₃₄ X).hom.app
        ((expandTo h1 h2 h3 h4 h₃₄ (X := int h2 σ₂ (int h2 σ₁ X))).functor.obj Γ)

variable (X) in
/-- **The law (T1)** of a pseudo-action (Paper I, Proposition 4.27), the unit in the middle, for
selections whose products are given by equations, at `X`:
`(Expand_{σ, σ'} ∘ λ_{σ'}) • (α_{σ, 1, σ'} ∘ Int_{σ'}(ι)) = Expand_{σ, σ'} ∘ Int_{σ'}(ρ_σ)` at
each object `Γ`, with `λ_{σ'}` and `ι` at `Int_σ(X)`. `Int_{σ'}` keeps the composite
`Expand_{σ, 1} ∘ ι` and the identity; these equations are read as `eqToHom`. -/
def MiddleUnitLaw {σ σ' τ₀ τ : Selection ℕ Ty} (h₀ : 1 = τ₀) (hr : σ * τ₀ = σ)
    (hl : τ₀ * σ' = σ') (h : σ * σ' = τ) : Prop :=
  ∀ Γ : (int h2 σ' (int h2 σ X)).Obj,
    (expandToAssocIso h1 h2 h3 h4 hr hl h h X).hom.app
        ((intMap (loneTo h2 h4 h₀ (int h2 σ X)) h2 σ').functor.obj Γ) ≫
      (expandTo h1 h2 h3 h4 h).functor.map
        ((expandToUnitLeftIso h1 h2 h3 h4 h₀ (int h2 σ X) hl).hom.app Γ) =
    eqToHom (congrArg (expandTo h1 h2 h3 h4 h).functor.obj
        (intMapObj_comp h2 σ' (loneTo h2 h4 h₀ (int h2 σ X)) (expandTo h1 h2 h3 h4 hr) Γ).symm) ≫
      (expandTo h1 h2 h3 h4 h).functor.map
        ((intMapIso h2 σ' (expandToUnitRightIso_isoOverBy h1 h2 h3 h4 h₀ hr (X := X))).hom.app
          Γ) ≫
      eqToHom (congrArg (expandTo h1 h2 h3 h4 h).functor.obj (intMapObj_id h2 σ' Γ))

variable (X) in
/-- **The law (T2)** of a pseudo-action (Paper I, Proposition 4.27), the unit first, for
selections whose products are given by equations, at `X`:
`(λ_{σσ'} ∘ Expand_{σ, σ'}) • (α_{1, σ, σ'} ∘ Int_{σ'}Int_σ(ι)) = Expand_{σ, σ'} ∘ Int_{σ'}(λ_σ)`
at each object `Γ`. `Expand_{σ, σ'}` is natural in `ι`, and `Int_{σ'}` keeps the composite
`Expand_{1, σ} ∘ Int_σ(ι)` and the identity; these equations are read as `eqToHom`. -/
def LeftUnitLaw {σ σ' τ₀ τ : Selection ℕ Ty} (h₀ : 1 = τ₀) (hl : τ₀ * σ = σ) (h : σ * σ' = τ)
    (hl' : τ₀ * τ = τ) : Prop :=
  ∀ Γ : (int h2 σ' (int h2 σ X)).Obj,
    (expandToAssocIso h1 h2 h3 h4 hl h h hl' X).hom.app
        ((intMap (intMap (loneTo h2 h4 h₀ X) h2 σ) h2 σ').functor.obj Γ) ≫
      (expandTo h1 h2 h3 h4 hl').functor.map
        (eqToHom (expandTo_naturality_app h1 h2 h3 h4 h (loneTo h2 h4 h₀ X) Γ)) ≫
      (expandToUnitLeftIso h1 h2 h3 h4 h₀ X hl').hom.app
        ((expandTo h1 h2 h3 h4 h).functor.obj Γ) =
    eqToHom (congrArg (expandTo h1 h2 h3 h4 h).functor.obj
        (intMapObj_comp h2 σ' (intMap (loneTo h2 h4 h₀ X) h2 σ) (expandTo h1 h2 h3 h4 hl)
          Γ).symm) ≫
      (expandTo h1 h2 h3 h4 h).functor.map
        ((intMapIso h2 σ' (expandToUnitLeftIso_isoOverBy h1 h2 h3 h4 h₀ hl (X := X))).hom.app
          Γ) ≫
      eqToHom (congrArg (expandTo h1 h2 h3 h4 h).functor.obj (intMapObj_id h2 σ' Γ))

variable (X) in
/-- **The law (T3)** of a pseudo-action (Paper I, Proposition 4.27), the unit last, for
selections whose products are given by equations, at `X`:
`(Expand_{σ, σ'} ∘ ρ_{σ'}) • (α_{σ, σ', 1} ∘ ι) = ρ_{σσ'} ∘ Expand_{σ, σ'}` at each object `Γ`,
with `ρ_{σ'}` at `Int_σ(X)` and `ι` at `Int_{σ'}Int_σ(X)`. `ι` is natural in
`Expand_{σ, σ'}`; this equation is read as `eqToHom`. -/
def RightUnitLaw {σ σ' τ₀ τ : Selection ℕ Ty} (h₀ : 1 = τ₀) (hr : σ' * τ₀ = σ')
    (h : σ * σ' = τ) (hr' : τ * τ₀ = τ) : Prop :=
  ∀ Γ : (int h2 σ' (int h2 σ X)).Obj,
    (expandToAssocIso h1 h2 h3 h4 h hr hr' h X).hom.app
        ((loneTo h2 h4 h₀ (int h2 σ' (int h2 σ X))).functor.obj Γ) ≫
      (expandTo h1 h2 h3 h4 h).functor.map
        ((expandToUnitRightIso h1 h2 h3 h4 h₀ (int h2 σ X) hr).hom.app Γ) =
    (expandTo h1 h2 h3 h4 hr').functor.map
        (eqToHom (loneTo_naturality_app h2 h4 h₀ (expandTo h1 h2 h3 h4 h (X := X)) Γ).symm) ≫
      (expandToUnitRightIso h1 h2 h3 h4 h₀ X hr').hom.app
        ((expandTo h1 h2 h3 h4 h).functor.obj Γ)

/-- **Paper I, Proposition 4.27**, the law (P): the two ways of re-bracketing four stages by `α`
agree. -/
theorem pentagonLaw {σ₁ σ₂ σ₃ σ₄ τ₁₂ τ₂₃ τ₃₄ τ₁₂₃ τ₂₃₄ τ : Selection ℕ Ty}
    (h₁₂ : σ₁ * σ₂ = τ₁₂) (h₂₃ : σ₂ * σ₃ = τ₂₃) (h₃₄ : σ₃ * σ₄ = τ₃₄)
    (h₁₂_₃ : τ₁₂ * σ₃ = τ₁₂₃) (h₁_₂₃ : σ₁ * τ₂₃ = τ₁₂₃) (h₂₃_₄ : τ₂₃ * σ₄ = τ₂₃₄)
    (h₂_₃₄ : σ₂ * τ₃₄ = τ₂₃₄) (h₁₂₃_₄ : τ₁₂₃ * σ₄ = τ) (h₁_₂₃₄ : σ₁ * τ₂₃₄ = τ)
    (h₁₂_₃₄ : τ₁₂ * τ₃₄ = τ) :
    PentagonLaw h1 h2 h3 h4 X h₁₂ h₂₃ h₃₄ h₁₂_₃ h₁_₂₃ h₂₃_₄ h₂_₃₄ h₁₂₃_₄ h₁_₂₃₄ h₁₂_₃₄ := by
  intro Γ
  rw [int_eqToHom_eq h2, int_eqToHom_eq h2, int_eqToHom_eq h2]
  apply Marked.hom_ext
  refine IndexedFamily.Hom.Renames.ext ?_ ?_ (Equiv.ext fun ⟨_, _, _, _⟩ => rfl)
  · exact renames_int_comp_base h2 (fun ⟨_, _⟩ => ⟨rfl, rfl⟩)
      (renames_int_comp_base h2 (renames_intEqHom_base h2 _)
        (renames_int_comp_base h2 (fun _ => ⟨rfl, rfl⟩) (fun ⟨_, _⟩ => ⟨rfl, rfl⟩)))
  · exact renames_int_comp_base h2 (renames_intEqHom_base h2 _)
      (renames_int_comp_base h2 (fun _ => ⟨rfl, rfl⟩)
        (renames_int_comp_base h2 (renames_map_intEqHom h2 _ _) (fun _ => ⟨rfl, rfl⟩)))

/-- **Paper I, Proposition 4.27**, the law (T1): `α` with the unit in the middle, `λ` and `ρ`
agree. -/
theorem middleUnitLaw {σ σ' τ₀ τ : Selection ℕ Ty} (h₀ : 1 = τ₀) (hr : σ * τ₀ = σ)
    (hl : τ₀ * σ' = σ') (h : σ * σ' = τ) : MiddleUnitLaw h1 h2 h3 h4 X h₀ hr hl h := by
  intro Γ
  rw [int_eqToHom_eq h2, int_eqToHom_eq h2]
  apply Marked.hom_ext
  refine IndexedFamily.Hom.Renames.ext ?_ ?_ (Equiv.ext fun ⟨_, _, _⟩ => rfl)
  · exact renames_int_comp_base h2 (fun _ => ⟨rfl, rfl⟩) (fun ⟨_, _⟩ => ⟨rfl, rfl⟩)
  · exact renames_int_comp_base h2 (renames_intEqHom_base h2 _)
      (renames_int_comp_base h2 (fun ⟨_, _⟩ => ⟨rfl, rfl⟩) (renames_intEqHom_base h2 _))

/-- **Paper I, Proposition 4.27**, the law (T2): `α` with the unit first and `λ` agree. -/
theorem leftUnitLaw {σ σ' τ₀ τ : Selection ℕ Ty} (h₀ : 1 = τ₀) (hl : τ₀ * σ = σ)
    (h : σ * σ' = τ) (hl' : τ₀ * τ = τ) : LeftUnitLaw h1 h2 h3 h4 X h₀ hl h hl' := by
  intro Γ
  rw [int_eqToHom_eq h2, int_eqToHom_eq h2, int_eqToHom_eq h2]
  apply Marked.hom_ext
  refine IndexedFamily.Hom.Renames.ext ?_ ?_ (Equiv.ext fun ⟨_, _, _⟩ => rfl)
  · exact renames_int_comp_base h2 (fun _ => ⟨rfl, rfl⟩)
      (renames_int_comp_base h2 (renames_map_intEqHom h2 _ _) (fun _ => ⟨rfl, rfl⟩))
  · exact renames_int_comp_base h2 (renames_intEqHom_base h2 _)
      (renames_int_comp_base h2 (fun ⟨_, _⟩ => ⟨rfl, rfl⟩) (renames_intEqHom_base h2 _))

/-- **Paper I, Proposition 4.27**, the law (T3): `α` with the unit last and `ρ` agree. -/
theorem rightUnitLaw {σ σ' τ₀ τ : Selection ℕ Ty} (h₀ : 1 = τ₀) (hr : σ' * τ₀ = σ')
    (h : σ * σ' = τ) (hr' : τ * τ₀ = τ) : RightUnitLaw h1 h2 h3 h4 X h₀ hr h hr' := by
  intro Γ
  rw [int_eqToHom_eq h2]
  apply Marked.hom_ext
  refine IndexedFamily.Hom.Renames.ext ?_ ?_ (Equiv.ext fun ⟨_, _, _⟩ => rfl)
  · exact renames_int_comp_base h2 (fun _ => ⟨rfl, rfl⟩) (fun ⟨_, _⟩ => ⟨rfl, rfl⟩)
  · exact renames_int_comp_base h2 (renames_map_intEqHom h2 _ _) (fun _ => ⟨rfl, rfl⟩)

/-- **Paper I, Proposition 4.27**, the law (P) for the monoid's own products of selections
`σ₁, …, σ₄`, each bracketed to the left, through the equations of associativity. -/
theorem pentagonLaw_mul (σ₁ σ₂ σ₃ σ₄ : Selection ℕ Ty) :
    PentagonLaw h1 h2 h3 h4 X (rfl : σ₁ * σ₂ = σ₁ * σ₂) (rfl : σ₂ * σ₃ = σ₂ * σ₃)
      (rfl : σ₃ * σ₄ = σ₃ * σ₄) (rfl : σ₁ * σ₂ * σ₃ = σ₁ * σ₂ * σ₃)
      (_root_.mul_assoc σ₁ σ₂ σ₃).symm (rfl : σ₂ * σ₃ * σ₄ = σ₂ * σ₃ * σ₄)
      (_root_.mul_assoc σ₂ σ₃ σ₄).symm (rfl : σ₁ * σ₂ * σ₃ * σ₄ = σ₁ * σ₂ * σ₃ * σ₄)
      (by rw [← _root_.mul_assoc, ← _root_.mul_assoc])
      (_root_.mul_assoc (σ₁ * σ₂) σ₃ σ₄).symm :=
  pentagonLaw h1 h2 h3 h4 _ _ _ _ _ _ _ _ _ _

/-- **Paper I, Proposition 4.27**, the law (T1) for the monoid's own unit and the product of
selections `σ` and `σ'`, through `σ 1 = σ` and `1 σ' = σ'`. -/
theorem middleUnitLaw_mul (σ σ' : Selection ℕ Ty) :
    MiddleUnitLaw h1 h2 h3 h4 X rfl (_root_.mul_one σ) (_root_.one_mul σ')
      (rfl : σ * σ' = σ * σ') :=
  middleUnitLaw h1 h2 h3 h4 _ _ _ _

/-- **Paper I, Proposition 4.27**, the law (T2) for the monoid's own unit and the product of
selections `σ` and `σ'`, through `1 σ = σ` and `1 (σ σ') = σ σ'`. -/
theorem leftUnitLaw_mul (σ σ' : Selection ℕ Ty) :
    LeftUnitLaw h1 h2 h3 h4 X rfl (_root_.one_mul σ) (rfl : σ * σ' = σ * σ')
      (_root_.one_mul (σ * σ')) :=
  leftUnitLaw h1 h2 h3 h4 _ _ _ _

/-- **Paper I, Proposition 4.27**, the law (T3) for the monoid's own unit and the product of
selections `σ` and `σ'`, through `σ' 1 = σ'` and `(σ σ') 1 = σ σ'`. -/
theorem rightUnitLaw_mul (σ σ' : Selection ℕ Ty) :
    RightUnitLaw h1 h2 h3 h4 X rfl (_root_.mul_one σ') (rfl : σ * σ' = σ * σ')
      (_root_.mul_one (σ * σ')) :=
  rightUnitLaw h1 h2 h3 h4 _ _ _ _

end Laws

/-! ## Multiplicities -/

section Multiplicities

variable (R : Set Ty) {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- `(m, R) (m', R) = (n, R)` when `m + m' = n`, by Lemma 4.9(3). -/
theorem multiplicitySelection_mul_eq {m m' n : Sym → ℕ} (h : m + m' = n) :
    K.multiplicitySelection R m * K.multiplicitySelection R m' = K.multiplicitySelection R n :=
  (K.multiplicitySelection_add R m m').trans (congrArg (K.multiplicitySelection R) h)

/-- `Expand` read through `(m, R) (m', R) = (m + m', R)` is the expansion of multiplicities. -/
theorem expandTo_multiplicitySelection_add (m m' : Sym → ℕ) :
    expandTo h1 h2 h3 h4 (K.multiplicitySelection_add R m m') (X := X) =
      expandMult h1 h2 h3 h4 R m m' :=
  rfl

/-- `ι_X` read through `(0, ∅) = (0, R)` is that of Theorem 4.34(2). -/
theorem loneTo_multiplicitySelection_zero :
    loneTo h2 h4 (K.multiplicitySelection_zero R).symm X = loneMult h2 h4 R :=
  rfl

/-- **Paper I, Theorem 4.34(3)**, the law (P) for multiplicities `m₁`, `m₂`, `m₃` and `m₄`, with
the products `m₁ + m₂`, `m₂ + m₃`, `m₃ + m₄`, `m₁ + m₂ + m₃`, `m₂ + m₃ + m₄` and
`m₁ + m₂ + m₃ + m₄`. -/
theorem expandMult_pentagonLaw (m₁ m₂ m₃ m₄ : Sym → ℕ) :
    PentagonLaw h1 h2 h3 h4 X (K.multiplicitySelection_add R m₁ m₂)
      (K.multiplicitySelection_add R m₂ m₃) (K.multiplicitySelection_add R m₃ m₄)
      (K.multiplicitySelection_add R (m₁ + m₂) m₃)
      (multiplicitySelection_mul_eq R (add_assoc m₁ m₂ m₃).symm)
      (K.multiplicitySelection_add R (m₂ + m₃) m₄)
      (multiplicitySelection_mul_eq R (add_assoc m₂ m₃ m₄).symm)
      (K.multiplicitySelection_add R (m₁ + m₂ + m₃) m₄)
      (multiplicitySelection_mul_eq R (by rw [← add_assoc, ← add_assoc]))
      (multiplicitySelection_mul_eq R (add_assoc (m₁ + m₂) m₃ m₄).symm) :=
  pentagonLaw h1 h2 h3 h4 _ _ _ _ _ _ _ _ _ _

/-- **Paper I, Theorem 4.34(3)**, the law (T1) for multiplicities `m` and `m'`, with the unit `0`
in the middle. -/
theorem expandMult_middleUnitLaw (m m' : Sym → ℕ) :
    MiddleUnitLaw h1 h2 h3 h4 X (K.multiplicitySelection_zero R).symm
      (multiplicitySelection_mul_eq R (add_zero m))
      (multiplicitySelection_mul_eq R (zero_add m')) (K.multiplicitySelection_add R m m') :=
  middleUnitLaw h1 h2 h3 h4 _ _ _ _

/-- **Paper I, Theorem 4.34(3)**, the law (T2) for multiplicities `m` and `m'`, with the unit `0`
first. -/
theorem expandMult_leftUnitLaw (m m' : Sym → ℕ) :
    LeftUnitLaw h1 h2 h3 h4 X (K.multiplicitySelection_zero R).symm
      (multiplicitySelection_mul_eq R (zero_add m)) (K.multiplicitySelection_add R m m')
      (multiplicitySelection_mul_eq R (zero_add (m + m'))) :=
  leftUnitLaw h1 h2 h3 h4 _ _ _ _

/-- **Paper I, Theorem 4.34(3)**, the law (T3) for multiplicities `m` and `m'`, with the unit `0`
last. -/
theorem expandMult_rightUnitLaw (m m' : Sym → ℕ) :
    RightUnitLaw h1 h2 h3 h4 X (K.multiplicitySelection_zero R).symm
      (multiplicitySelection_mul_eq R (add_zero m')) (K.multiplicitySelection_add R m m')
      (multiplicitySelection_mul_eq R (add_zero (m + m'))) :=
  rightUnitLaw h1 h2 h3 h4 _ _ _ _

end Multiplicities

end ContractionSystem

end Contraction
