import TranscendentalSyntaxMathlib.Algebra.Selections
import TranscendentalSyntaxMathlib.ContractionSystems.PartialSystems

/-!
# The groupoid `E_σ(Y)` of marked matchings

Paper I (Structure) at main 0e8f3800, Section 4.3: the groupoid `E_σ(Y)` of Definition 4.10(1)
(`def:two-groupoids`, STR-053), the parts of Lemma 4.11 (`staging:lem:maps`, STR-054) that speak
of it, and the unit `η_Y` of Theorem 4.13(2) (`thm:one-configuration`, STR-056).

For a selection `σ = (m, q)` and a groupoid `Y` over `R_k`, an object `(y, N, c)` of `E_σ(Y)` is
an object `y` of `Y`, a solvable matching `N` of `C_y`, complete for `q`, and marks
`c(λ) ∈ {1, …, m(λ)}` for its pairs `λ`. Here the marks are a function on all pairs of positions,
`0` outside `N` (`Marked.eq_zero`), and the residual `C_y/N` is kept with the object
(`Marked.res`, `Marked.contract_eq`); both are determined by `(y, N, c)` as in Paper I
(`Marked.ext`). A morphism is a morphism `g` of `Y` with `p(g) N = N'` and `c' ∘ p(g) = c`.

* `Marked`, `Marked.Hom`, `Marked.instGroupoid`: the groupoid `E_σ(Y)`.
* `Marked.resFunctor`: the residual `res(y, N, c) = (S_y \ ⋃ N, C_y/N)`, a functor to `R_k` under
  (C2), with `res(g) = p(g)|`; `marked`: `E_σ(Y)` as a groupoid over `R_k`, with the weight and the
  degree of `y` (Lemma 4.11(1) for `E_σ`).
* `markedMap`: the map `E_σ(G, a)` that a map `(G, a)` over `R_k` induces, sending `(y, N, c)` to
  `(G y, a_y N, c ∘ a_y⁻¹)` and `g` to `G g`, with the restrictions of the `a_y` on residuals; it
  keeps weights and degrees when `(G, a)` does (Lemma 4.11(2) for `E_σ`).
* `unit`: `η_Y : Y → E_{(0, ∅)}(Y)`, `y ↦ (y, ∅, ∅)`, a map over `R_k` whose natural isomorphism
  is the canonical bijection `S_y = S_y \ ⋃ ∅`, Paper I's `res ∘ η_Y = p`; it is bijective on
  objects and fully faithful, so an isomorphism of groupoids, and keeps weights and degrees
  (Theorem 4.13(2)).

Paper I's selections are the shared core's `Selection ℕ Ty`, with marks in `ℕ`. The package
declarations used are those of `TranscendentalSyntaxMathlib/Algebra/Selections.lean`,
`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean` and
`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`. No core declaration is used.
-/

namespace Contraction

open CategoryTheory

open scoped Classical

universe u v w w' x x' y y'

theorem sym2Equiv_refl (α : Type u) : sym2Equiv (Equiv.refl α) = Equiv.refl _ :=
  Equiv.ext fun t => by simp

theorem sym2Equiv_trans {α β γ : Type u} (s : α ≃ β) (s' : β ≃ γ) :
    sym2Equiv (s.trans s') = (sym2Equiv s).trans (sym2Equiv s') :=
  Equiv.ext fun t => by simp [Sym2.map_map]

theorem map_sym2Equiv_refl {α : Type u} (N : Finset (Sym2 α)) :
    N.map (sym2Equiv (Equiv.refl α)).toEmbedding = N := by
  rw [sym2Equiv_refl, Equiv.refl_toEmbedding, Finset.map_refl]

theorem map_sym2Equiv_trans {α β γ : Type u} (s : α ≃ β) (s' : β ≃ γ) (N : Finset (Sym2 α)) :
    N.map (sym2Equiv (s.trans s')).toEmbedding =
      (N.map (sym2Equiv s).toEmbedding).map (sym2Equiv s').toEmbedding := by
  rw [Finset.map_map, sym2Equiv_trans, Equiv.trans_toEmbedding]

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  {K : ContractionSystem Sym Ty Conf}

/-- Morphisms of `R_k` keep types. -/
theorem typ_toEquiv {X Y : K.Configurations} (f : X ⟶ Y) (r : X.S) :
    K.typ Y.C (f.toEquiv r) = K.typ X.C r := by
  rw [← f.transport_eq, K.typ_transport]
  simp

theorem map_inv_toEquiv (Y : GroupoidOver.{u, v, w, w', x, x'} K) {y y' : Y.Obj} (g : y ⟶ y') :
    (Y.over.proj.map (Groupoid.inv g)).toEquiv = (Y.over.proj.map g).toEquiv.symm := by
  have h : Y.over.proj.map (Groupoid.inv g) ≫ Y.over.proj.map g = 𝟙 _ := by
    rw [← Y.over.proj.map_comp, Groupoid.inv_comp, Y.over.proj.map_id]
  have h' := congrArg ConfigurationHom.toEquiv h
  rw [comp_toEquiv, id_toEquiv] at h'
  refine Equiv.ext fun r => (Equiv.eq_symm_apply _).2 ?_
  exact congrArg (fun e : _ ≃ _ => e r) h'

/-- The types of a pair of positions of `C`, an unordered pair of types. -/
def pairTypes (K : ContractionSystem Sym Ty Conf) {S : Type u} (C : Conf S) (t : Sym2 S) :
    Sym2 Ty :=
  t.map (K.typ C)

theorem pairTypes_toEquiv {X Y : K.Configurations} (f : X ⟶ Y) (t : Sym2 X.S) :
    K.pairTypes Y.C (Sym2.map f.toEquiv t) = K.pairTypes X.C t := by
  simp only [pairTypes, Sym2.map_map]
  congr 1
  funext r
  exact typ_toEquiv f r

variable (K) in
/-- **An object `(y, N, c)` of `E_σ(Y)`** (Paper I, Definition 4.10(1), `def:two-groupoids`,
STR-053): an object `y` of `Y`, a matching `N` of `C_y`, solvable with residual `res = C_y/N` and
complete for the required types, and marks `c(λ) ∈ {1, …, m(λ)}` on its pairs, `0` elsewhere. -/
structure Marked (σ : Selection ℕ Ty) (Y : GroupoidOver.{u, v, w, w', x, x'} K) where
  /-- The object of `Y`. -/
  y : Y.Obj
  /-- The matching. -/
  N : Finset (Sym2 (Y.over.proj.obj y).S)
  /-- The marks, `0` outside `N`. -/
  c : Sym2 (Y.over.proj.obj y).S → ℕ
  /-- The residual configuration `C_y/N`. -/
  res : Conf (Unmatched N)
  isMatching : K.IsMatching (Y.over.proj.obj y).C N
  contract_eq : K.contract (Y.over.proj.obj y).C N = some res
  complete : ∀ r, K.typ (Y.over.proj.obj y).C r ∈ σ.required → ∃ t ∈ N, r ∈ t
  one_le : ∀ t ∈ N, 1 ≤ c t
  le_marks : ∀ t ∈ N, c t ≤ σ.marks (K.pairTypes (Y.over.proj.obj y).C t)
  eq_zero : ∀ t ∉ N, c t = 0

namespace Marked

variable {σ : Selection ℕ Ty} {Y : GroupoidOver.{u, v, w, w', x, x'} K}

/-- An object of `E_σ(Y)` is determined by `(y, N, c)`. -/
theorem ext {z z' : K.Marked σ Y} (hy : z.y = z'.y) (hN : HEq z.N z'.N) (hc : HEq z.c z'.c) :
    z = z' := by
  obtain ⟨y, N, c, D, _, hD, _, _, _, _⟩ := z
  obtain ⟨y', N', c', D', _, hD', _, _, _, _⟩ := z'
  cases hy
  cases hN
  cases hc
  have : D = D' := Option.some.inj (hD.symm.trans hD')
  cases this
  rfl

theorem mem_N_iff (z : K.Marked σ Y) (t : Sym2 (Y.over.proj.obj z.y).S) : t ∈ z.N ↔ z.c t ≠ 0 :=
  ⟨fun h => Nat.one_le_iff_ne_zero.1 (z.one_le t h), fun h => by
    by_contra h'
    exact h (z.eq_zero t h')⟩

/-- A morphism `g : (y, N, c) → (y', N', c')` of `E_σ(Y)`: a morphism `g : y → y'` of `Y` with
`p(g) N = N'` and `c'(p(g) λ) = c(λ)`. -/
@[ext]
structure Hom (z z' : K.Marked σ Y) where
  /-- The morphism of `Y`. -/
  base : z.y ⟶ z'.y
  map_N : z.N.map (sym2Equiv (Y.over.proj.map base).toEquiv).toEmbedding = z'.N
  map_c : ∀ t, z'.c (Sym2.map (Y.over.proj.map base).toEquiv t) = z.c t

/-- **The groupoid `E_σ(Y)`**. -/
instance instGroupoid : Groupoid (K.Marked σ Y) where
  Hom := Hom
  id z := ⟨𝟙 z.y, by rw [Y.over.proj.map_id, id_toEquiv, map_sym2Equiv_refl], fun t => by
    rw [Y.over.proj.map_id, id_toEquiv, Equiv.coe_refl, Sym2.map_id, id]⟩
  comp f g := ⟨f.base ≫ g.base, by
    rw [Y.over.proj.map_comp, comp_toEquiv, map_sym2Equiv_trans, f.map_N, g.map_N], fun t => by
    rw [Y.over.proj.map_comp, comp_toEquiv, Equiv.coe_trans, ← Sym2.map_map, g.map_c, f.map_c]⟩
  id_comp f := Hom.ext (Category.id_comp f.base)
  comp_id f := Hom.ext (Category.comp_id f.base)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base)
  inv {z z'} f := ⟨Groupoid.inv f.base, by
    rw [map_inv_toEquiv, ← f.map_N, ← map_sym2Equiv_trans, Equiv.self_trans_symm,
      map_sym2Equiv_refl], fun t => by
    rw [map_inv_toEquiv, ← f.map_c, Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]⟩
  inv_comp f := Hom.ext (Groupoid.inv_comp f.base)
  comp_inv f := Hom.ext (Groupoid.comp_inv f.base)

@[simp]
theorem id_base (z : K.Marked σ Y) : (𝟙 z : z ⟶ z).base = 𝟙 z.y := rfl

@[simp]
theorem comp_base {z z' z'' : K.Marked σ Y} (f : z ⟶ z') (g : z' ⟶ z'') :
    (f ≫ g).base = f.base ≫ g.base := rfl

theorem hom_ext {z z' : K.Marked σ Y} {f g : z ⟶ z'} (h : f.base = g.base) : f = g :=
  Hom.ext h

/-- Morphisms of `E_σ(Y)` between equal objects with the same base are the same. -/
theorem hom_hext {z₁ z₁' z₂ z₂' : K.Marked σ Y} (h₁ : z₁ = z₁') (h₂ : z₂ = z₂') {f : z₁ ⟶ z₂}
    {g : z₁' ⟶ z₂'} (hb : HEq f.base g.base) : HEq f g := by
  subst h₁ h₂
  exact heq_of_eq (hom_ext (eq_of_heq hb))

instance (z z' : K.Marked σ Y) : Finite (z ⟶ z') :=
  Finite.of_injective (fun f : z ⟶ z' => f.base) fun _ _ h => Hom.ext h

/-- The bijection of residual positions of a morphism, the restriction `p(g)|`. -/
def resEquiv {z z' : K.Marked σ Y} (f : z ⟶ z') : Unmatched z.N ≃ Unmatched z'.N :=
  (Unmatched.mapEquiv (Y.over.proj.map f.base).toEquiv z.N).trans (Unmatched.congrEquiv f.map_N)

@[simp]
theorem resEquiv_apply_val {z z' : K.Marked σ Y} (f : z ⟶ z') (r : Unmatched z.N) :
    (resEquiv f r).1 = (Y.over.proj.map f.base).toEquiv r.1 := rfl

theorem transport_resEquiv (h2 : K.Natural) {z z' : K.Marked σ Y} (f : z ⟶ z') :
    K.transport (resEquiv f) z.res = z'.res := by
  have h := h2 (Y.over.proj.map f.base).toEquiv z.isMatching
  rw [z.contract_eq, (Y.over.proj.map f.base).transport_eq] at h
  have h' := K.contract_congr (Y.over.proj.obj z'.y).C f.map_N
  rw [h, z'.contract_eq] at h'
  rw [resEquiv, K.transport_trans]
  simpa using h'.symm

/-- **The residual** `res(y, N, c) = (S_y \ ⋃ N, C_y/N)`, `res(g) = p(g)|`, a functor to `R_k`
under (C2) (Paper I, Lemma 4.11(1), `staging:lem:maps`, STR-054). -/
def resFunctor (h2 : K.Natural) : K.Marked σ Y ⥤ K.Configurations where
  obj z := ⟨Unmatched z.N, z.res⟩
  map f := ⟨resEquiv f, transport_resEquiv h2 f⟩
  map_id z := ContractionSystem.hom_ext <| Equiv.ext fun r => Subtype.ext <| by
    show (Y.over.proj.map (𝟙 z.y)).toEquiv r.1 = r.1
    rw [Y.over.proj.map_id]
    rfl
  map_comp f g := ContractionSystem.hom_ext <| Equiv.ext fun r => Subtype.ext <| by
    show (Y.over.proj.map (f.base ≫ g.base)).toEquiv r.1 = _
    rw [Y.over.proj.map_comp]
    rfl

@[simp]
theorem resFunctor_obj_S (h2 : K.Natural) (z : K.Marked σ Y) :
    ((resFunctor h2).obj z).S = Unmatched z.N := rfl

@[simp]
theorem resFunctor_obj_C (h2 : K.Natural) (z : K.Marked σ Y) :
    ((resFunctor h2).obj z).C = z.res := rfl

@[simp]
theorem resFunctor_map_toEquiv (h2 : K.Natural) {z z' : K.Marked σ Y} (f : z ⟶ z') :
    ((resFunctor h2).map f).toEquiv = resEquiv f := rfl

end Marked

/-- **`E_σ(Y)` as a groupoid over `R_k`** (Paper I, Definition 4.10(1) and Lemma 4.11(1),
STR-053, STR-054): over `R_k` by its residual, with the weight and the degree of `y`. -/
def marked (h2 : K.Natural) (σ : Selection ℕ Ty) (Y : GroupoidOver.{u, v, w, w', x, x'} K) :
    GroupoidOver.{u, v, w, w', max u v x, x'} K where
  Obj := K.Marked σ Y
  over :=
    { proj := Marked.resFunctor h2
      weight := fun z => Y.over.weight z.y
      degree := fun z => Y.over.degree z.y
      weight_eq_of_hom := fun f => Y.over.weight_eq_of_hom f.base
      degree_eq_of_hom := fun f => Y.over.degree_eq_of_hom f.base }

theorem map_sym2Equiv_comm {α β γ δ : Type u} (s : α ≃ β) (s' : β ≃ δ) (r : α ≃ γ) (r' : γ ≃ δ)
    (h : ∀ a, s' (s a) = r' (r a)) (N : Finset (Sym2 α)) :
    (N.map (sym2Equiv s).toEmbedding).map (sym2Equiv s').toEmbedding =
      (N.map (sym2Equiv r).toEmbedding).map (sym2Equiv r').toEmbedding := by
  rw [← map_sym2Equiv_trans, ← map_sym2Equiv_trans, show s.trans s' = r.trans r' from Equiv.ext h]

theorem sym2_map_comm {α β γ δ : Type*} (f : α → β) (f' : β → δ) (g : α → γ) (g' : γ → δ)
    (h : ∀ a, f' (f a) = g' (g a)) (t : Sym2 α) :
    Sym2.map f' (Sym2.map f t) = Sym2.map g' (Sym2.map g t) := by
  rw [Sym2.map_map, Sym2.map_map]
  congr 1
  funext a
  exact h a

theorem isMatching_map {X Y : K.Configurations} (f : X ⟶ Y) {N : Finset (Sym2 X.S)}
    (h : K.IsMatching X.C N) : K.IsMatching Y.C (N.map (sym2Equiv f.toEquiv).toEmbedding) := by
  refine ⟨fun t ht => ?_, fun t ht t' ht' hne a ha ha' => ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨a, b, hab, rfl, hc⟩ := h.1 t₀ ht₀
    refine ⟨f.toEquiv a, f.toEquiv b, fun h' => hab (f.toEquiv.injective h'), rfl, ?_⟩
    rwa [typ_toEquiv, typ_toEquiv]
  · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
    obtain ⟨t₀', ht₀', rfl⟩ := Finset.mem_map.1 ht'
    obtain ⟨a₀, ha₀, rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨a₀', ha₀', he⟩ := Sym2.mem_map.1 ha'
    have : a₀' = a₀ := f.toEquiv.injective he
    subst this
    exact h.2 t₀ ht₀ t₀' ht₀' (fun h' => hne (by rw [h'])) a₀' ha₀ ha₀'

section Maps

variable {X : GroupoidOver.{u, v, w, w', x, x'} K} {Y : GroupoidOver.{u, v, w, w', y, y'} K}

/-- The bijection `a_x : S_x → S_{G x}` of a map `(G, a)` over `R_k`. -/
abbrev MapOver.pos (F : MapOver X Y) (z : X.Obj) :
    (X.over.proj.obj z).S ≃ (Y.over.proj.obj (F.functor.obj z)).S :=
  (F.iso.hom.app z).toEquiv

theorem MapOver.pos_naturality (F : MapOver X Y) {z z' : X.Obj} (g : z ⟶ z')
    (r : (X.over.proj.obj z).S) :
    (Y.over.proj.map (F.functor.map g)).toEquiv (F.pos z r) =
      F.pos z' ((X.over.proj.map g).toEquiv r) := by
  have h := congrArg (fun f => ConfigurationHom.toEquiv f r) (F.iso.hom.naturality g)
  simp only [comp_toEquiv, Equiv.coe_trans, Function.comp] at h
  exact h.symm

theorem MapOver.pos_symm_naturality (F : MapOver X Y) {z z' : X.Obj} (g : z ⟶ z')
    (r : (Y.over.proj.obj (F.functor.obj z)).S) :
    (F.pos z').symm ((Y.over.proj.map (F.functor.map g)).toEquiv r) =
      (X.over.proj.map g).toEquiv ((F.pos z).symm r) := by
  rw [Equiv.symm_apply_eq, ← F.pos_naturality, Equiv.apply_symm_apply]

variable (h2 : K.Natural) (σ : Selection ℕ Ty) (F : MapOver X Y)

/-- The object `(G y, a_y N, c ∘ a_y⁻¹)` of `E_σ(Y)`. -/
def markedMapObj (z : K.Marked σ X) : K.Marked σ Y where
  y := F.functor.obj z.y
  N := z.N.map (sym2Equiv (F.pos z.y)).toEmbedding
  c t := z.c (Sym2.map (F.pos z.y).symm t)
  res := K.transport (Unmatched.mapEquiv (F.pos z.y) z.N) z.res
  isMatching := isMatching_map (F.iso.hom.app z.y) z.isMatching
  contract_eq := by
    have h := h2 (F.pos z.y) z.isMatching
    rw [z.contract_eq, (F.iso.hom.app z.y).transport_eq] at h
    simpa using h
  complete r hr := by
    have hr' : K.typ (X.over.proj.obj z.y).C ((F.pos z.y).symm r) ∈ σ.required := by
      rwa [← typ_toEquiv (F.iso.hom.app z.y), Equiv.apply_symm_apply]
    obtain ⟨t, ht, hrt⟩ := z.complete _ hr'
    exact ⟨Sym2.map (F.pos z.y) t, Finset.mem_map_of_mem _ ht,
      Sym2.mem_map.2 ⟨_, hrt, Equiv.apply_symm_apply _ _⟩⟩
  one_le t ht := z.one_le _ (Unmatched.mem_map_sym2Equiv.1 ht)
  le_marks t ht := by
    have h := z.le_marks _ (Unmatched.mem_map_sym2Equiv.1 ht)
    have e := pairTypes_toEquiv (F.iso.hom.app z.y) (Sym2.map (F.pos z.y).symm t)
    rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id] at e
    rwa [← e] at h
  eq_zero t ht := z.eq_zero _ (fun h => ht (Unmatched.mem_map_sym2Equiv.2 h))

/-- The morphism `G g` of `E_σ(Y)`. -/
def markedMapHom {z z' : K.Marked σ X} (g : z ⟶ z') :
    markedMapObj h2 σ F z ⟶ markedMapObj h2 σ F z' where
  base := F.functor.map g.base
  map_N := (map_sym2Equiv_comm _ _ _ _ (fun r => F.pos_naturality g.base r) z.N).trans
    (congrArg (fun N => N.map (sym2Equiv (F.pos z'.y)).toEmbedding) g.map_N)
  map_c t := (congrArg z'.c (sym2_map_comm _ _ _ _
    (fun r => F.pos_symm_naturality g.base r) t)).trans (g.map_c _)

/-- The functor of `E_σ(G, a)`. -/
def markedMapFunctor : K.Marked σ X ⥤ K.Marked σ Y where
  obj := markedMapObj h2 σ F
  map := markedMapHom h2 σ F
  map_id z := Marked.hom_ext (F.functor.map_id z.y)
  map_comp f g := Marked.hom_ext (F.functor.map_comp f.base g.base)

/-- **The map `E_σ(G, a)`** (Paper I, Lemma 4.11(2), `staging:lem:maps`, STR-054): it sends
`(y, N, c)` to `(G y, a_y N, c ∘ a_y⁻¹)` and `g` to `G g`, with the restrictions of the `a_y` on
residuals. -/
def markedMap : MapOver (marked h2 σ X) (marked h2 σ Y) where
  functor := markedMapFunctor h2 σ F
  iso := NatIso.ofComponents
    (fun z => isoMk (X := (marked h2 σ X).over.proj.obj z)
      (Y := (marked h2 σ Y).over.proj.obj (markedMapObj h2 σ F z))
      (Unmatched.mapEquiv (F.pos z.y) z.N)
      rfl)
    fun {z z'} g => ContractionSystem.hom_ext <| Equiv.ext fun r => Subtype.ext <| by
      show F.pos z'.y ((X.over.proj.map g.base).toEquiv r.1) =
        (Y.over.proj.map (F.functor.map g.base)).toEquiv (F.pos z.y r.1)
      rw [F.pos_naturality]

/-- `E_σ(G, a)` keeps weights and degrees when `(G, a)` does (Paper I, Lemma 4.11(2)). -/
theorem markedMap_keeps (hF : F.Keeps) : (markedMap h2 σ F).Keeps :=
  ⟨fun z => hF.weight z.y, fun z => hF.degree z.y⟩

/-- The natural isomorphism of `E_σ(G, a)` at `(y, N, c)` is the restriction of `a_y` to
`S_y \ ⋃ N`. -/
theorem markedMap_pos (z : K.Marked σ X) (r : Unmatched z.N) :
    ((markedMap h2 σ F).pos z r).1 = F.pos z.y r.1 := rfl

end Maps

section Unit

variable (h2 : K.Natural) (h4 : K.Staged) (Y : GroupoidOver.{u, v, w, w', x, x'} K)

include h4 in
/-- The object `(y, ∅, ∅)` of `E_{(0, ∅)}(Y)`. -/
def unitObj (z : Y.Obj) : K.Marked 1 Y where
  y := z
  N := ∅
  c _ := 0
  res := K.transport (Unmatched.emptyEquiv _) (Y.over.proj.obj z).C
  isMatching := K.isMatching_empty _
  contract_eq := h4.1 _
  complete _ h := absurd h (Set.notMem_empty _)
  one_le _ h := absurd h (Finset.notMem_empty _)
  le_marks _ h := absurd h (Finset.notMem_empty _)
  eq_zero _ _ := rfl

/-- The functor `η_Y`. -/
def unitFunctor : Y.Obj ⥤ K.Marked 1 Y where
  obj := unitObj h4 Y
  map g := ⟨g, Finset.map_empty _, fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The unit `η_Y : Y → E_{(0, ∅)}(Y)`** (Paper I, Theorem 4.13(2), `thm:one-configuration`,
STR-056): `y ↦ (y, ∅, ∅)` and `g ↦ g`, with the canonical bijections `S_y = S_y \ ⋃ ∅` as its
natural isomorphism, Paper I's `res ∘ η_Y = p`. -/
noncomputable def unit : MapOver Y (marked h2 1 Y) where
  functor := unitFunctor h4 Y
  iso := NatIso.ofComponents
    (fun z => isoMk (X := Y.over.proj.obj z) (Y := (marked h2 1 Y).over.proj.obj (unitObj h4 Y z))
      (Unmatched.emptyEquiv _) rfl)
    fun _ => ContractionSystem.hom_ext <| Equiv.ext fun _ => rfl

/-- `η_Y` keeps weights and degrees. -/
theorem unit_keeps : (unit h2 h4 Y).Keeps := ⟨fun _ => rfl, fun _ => rfl⟩

/-- The natural isomorphism of `η_Y` is the canonical bijection `S_y = S_y \ ⋃ ∅`: Paper I's
`res ∘ η_Y = p`. -/
theorem unit_pos (z : Y.Obj) (r : (Y.over.proj.obj z).S) : ((unit h2 h4 Y).pos z r).1 = r := rfl

/-- `η_Y` is bijective on objects: an object of `E_{(0, ∅)}(Y)` has no pair, since no pair has a
mark. -/
theorem unit_bijective : Function.Bijective (unit h2 h4 Y).functor.obj := by
  refine ⟨fun z z' h => congrArg Marked.y h, fun w => ⟨w.y, ?_⟩⟩
  have hN : w.N = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
    have h₁ := w.one_le t ht
    have h₂ := w.le_marks t ht
    simp only [Selection.one_marks, Pi.zero_apply] at h₂
    omega
  refine Marked.ext rfl (heq_of_eq hN.symm) (heq_of_eq (funext fun t => ?_))
  exact (w.eq_zero t (by rw [hN]; exact Finset.notMem_empty _)).symm

/-- `η_Y` is full. -/
instance unit_full : (unit h2 h4 Y).functor.Full :=
  ⟨fun {_ _} f => ⟨f.base, Marked.hom_ext rfl⟩⟩

/-- `η_Y` is faithful. -/
instance unit_faithful : (unit h2 h4 Y).functor.Faithful :=
  ⟨fun h => congrArg Marked.Hom.base h⟩

end Unit

end ContractionSystem

end Contraction
