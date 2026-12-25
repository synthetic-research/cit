import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.NatIso
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sym.Sym2
import TranscendentalSyntaxMathlib.Algebra.GroupoidsOver

/-!
# Contraction systems with partial contraction

Paper I (Structure) at main 0e8f3800, Section 4.1: contraction systems (Definition 4.2,
`def:contraction-system`, STR-045), the groupoid `R_k` of configurations, and the groupoids and
maps over it (the paragraph "The groupoid of configurations" after Definition 4.4). The
identities, composites and isomorphisms of maps over `R_k` that the paragraph defines, and the
quasi-inverse map of an equivalence, are the shared core's too (`Contraction.MapOver.id`,
`Contraction.MapOver.comp`, `Contraction.MapOver.IsoOverBy`, `Contraction.MapOver.IsoOver`,
`Contraction.MapOver.quasiInverse`).

A set of positions is a type, and a set of positions `S \ ⋃ N` outside the pairs of a set `N` of
pairs is the subtype `Unmatched N`. Where Paper I writes an equality between configurations on two
sets that are equal as subsets, such as `S \ ⋃ (N ∪ N')` and `(S \ ⋃ N) \ ⋃ N'`, Lean has two
types and transports along the canonical bijection between them (`Unmatched.unionEquiv` and its
companions below).

* `ContractionSystem`: the data of Definition 4.2. `Conf S` is the set of configurations on the
  positions `S`, with its types `typ`, transports along bijections, a product on the tagged union
  `S ⊕ S'` with its unit `one`, natural, associative, commutative and unital up to the bijections
  that move the tags, and a contraction `contract C N`, which may be undefined (`none`). Paper I
  gives configurations on finite sets; `Conf S` is given for every type `S`, its laws are asked
  only for finite ones, and only finite ones are objects of `R_k`, so the values on infinite types
  play no part.
* `IsPair`, `IsMatching`: pairs and matchings of a configuration.
* `TypesKept`, `Natural`, `Local`, `Staged`: the axioms (C1)–(C4).
* `Configurations`, `ConfigurationHom`: the groupoid `R_k`, whose objects are the finite sets of
  positions with a configuration on them, and whose morphisms are the bijections that transport
  one configuration to the other.
* `GroupoidOver`: a groupoid with finite hom-sets and a functor `p` to `R_k`, with a weight in
  `[0, ∞]` and a degree at each object, equal on isomorphic objects. `MapOver`: a map `(G, a)`
  over `R_k`, a functor `G` with a natural isomorphism `a : p ≅ G ⋙ p'`. Both are the shared
  core's, of `TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`, over `R_k` with weights in
  `[0, ∞]`; `Contraction.MapOver.Keeps` says that a map keeps weights and degrees.

Paper II (Algebra) takes contraction systems up with contraction valued in formal combinations,
on positions in one fixed type (`LinearContractionSystem`,
`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); the systems here are
Paper I's, with positions on arbitrary finite sets and partial contraction. The package
declarations used are `GroupoidOver.Bundled` and `MapOver`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`). No core declaration is used.
-/

namespace Contraction

open CategoryTheory

open scoped Classical

universe u v w w' x x' y y'

/-! ## Positions outside a set of pairs -/

/-- The positions outside the pairs of `N`: Paper I's `S \ ⋃ N`. -/
abbrev Unmatched {S : Type u} (N : Finset (Sym2 S)) : Type u := {r : S // ∀ t ∈ N, r ∉ t}

/-- The bijection of unordered pairs that a bijection gives. -/
def sym2Equiv {α : Type u} {β : Type v} (s : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map s
  invFun := Sym2.map s.symm
  left_inv t := by rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id]
  right_inv t := by rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]

@[simp]
theorem sym2Equiv_apply {α : Type u} {β : Type v} (s : α ≃ β) (t : Sym2 α) :
    sym2Equiv s t = Sym2.map s t := rfl

namespace Unmatched

variable {S S' : Type u}

/-- Pairs of positions outside `N`, read as pairs of `S`. -/
def lift (N : Finset (Sym2 S)) : Sym2 (Unmatched N) ↪ Sym2 S :=
  ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

@[simp]
theorem lift_apply (N : Finset (Sym2 S)) (t : Sym2 (Unmatched N)) :
    lift N t = Sym2.map Subtype.val t := rfl

/-- `S \ ⋃ ∅ = S`. -/
def emptyEquiv (S : Type u) : S ≃ Unmatched (∅ : Finset (Sym2 S)) where
  toFun r := ⟨r, fun _ h => absurd h (Finset.notMem_empty _)⟩
  invFun r := r.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equal sets of pairs leave the same positions. -/
def congrEquiv {N M : Finset (Sym2 S)} (h : N = M) : Unmatched N ≃ Unmatched M :=
  Equiv.subtypeEquivRight fun r => by rw [h]

@[simp]
theorem congrEquiv_apply_val {N M : Finset (Sym2 S)} (h : N = M) (r : Unmatched N) :
    (congrEquiv h r).1 = r.1 := rfl

theorem mem_map_sym2Equiv {s : S ≃ S'} {N : Finset (Sym2 S)} {t : Sym2 S'} :
    t ∈ N.map (sym2Equiv s).toEmbedding ↔ Sym2.map s.symm t ∈ N := by
  rw [Finset.mem_map_equiv]
  rfl

/-- A bijection `s` restricts to `S \ ⋃ N → S' \ ⋃ sN`: Paper I's `s|`. -/
def mapEquiv (s : S ≃ S') (N : Finset (Sym2 S)) :
    Unmatched N ≃ Unmatched (N.map (sym2Equiv s).toEmbedding) :=
  s.subtypeEquiv fun r => by
    constructor
    · intro h t ht hr
      rw [mem_map_sym2Equiv] at ht
      refine h _ ht ?_
      rw [Sym2.mem_map]
      exact ⟨s r, hr, s.symm_apply_apply r⟩
    · intro h t ht hr
      refine h (Sym2.map s t) ?_ (Sym2.mem_map.2 ⟨r, hr, rfl⟩)
      rw [mem_map_sym2Equiv, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id]
      exact ht

@[simp]
theorem mapEquiv_apply_val (s : S ≃ S') (N : Finset (Sym2 S)) (r : Unmatched N) :
    (mapEquiv s N r).1 = s r.1 := rfl

/-- `(S \ ⋃ N) \ ⋃ N' = S \ ⋃ (N ∪ N')`, for pairs `N'` of positions outside `N`. -/
def unionEquiv (N : Finset (Sym2 S)) (N' : Finset (Sym2 (Unmatched N))) :
    Unmatched N' ≃ Unmatched (N ∪ N'.map (lift N)) where
  toFun r := ⟨r.1.1, fun t ht hr => by
    rcases Finset.mem_union.1 ht with ht | ht
    · exact r.1.2 t ht hr
    · obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
      obtain ⟨a, ha, hra⟩ := Sym2.mem_map.1 hr
      have : a = r.1 := Subtype.ext hra
      exact r.2 t' ht' (this ▸ ha)⟩
  invFun r := ⟨⟨r.1, fun t ht => r.2 t (Finset.mem_union_left _ ht)⟩, fun t' ht' hr =>
    r.2 _ (Finset.mem_union_right _ (Finset.mem_map_of_mem _ ht'))
      (Sym2.mem_map.2 ⟨_, hr, rfl⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem unionEquiv_apply_val (N : Finset (Sym2 S)) (N' : Finset (Sym2 (Unmatched N)))
    (r : Unmatched N') : (unionEquiv N N' r).1 = r.1.1 := rfl

/-- The pairs of a set `N` of pairs of `S`, read in `S ⊕ S'` through the first tag. -/
def inl (S' : Type u) (N : Finset (Sym2 S)) : Finset (Sym2 (S ⊕ S')) :=
  N.map ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩

/-- `(S \ ⋃ N) ⊔ S' = (S ⊔ S') \ ⋃ N`, with `N` read through the first tag. -/
def inlEquiv (S' : Type u) (N : Finset (Sym2 S)) : Unmatched N ⊕ S' ≃ Unmatched (inl S' N) where
  toFun
    | .inl r => ⟨.inl r.1, fun t ht hr => by
        obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
        obtain ⟨a, ha, hra⟩ := Sym2.mem_map.1 hr
        exact r.2 t' ht' (Sum.inl_injective hra ▸ ha)⟩
    | .inr r => ⟨.inr r, fun t ht hr => by
        obtain ⟨t', _, rfl⟩ := Finset.mem_map.1 ht
        obtain ⟨a, _, hra⟩ := Sym2.mem_map.1 hr
        exact Sum.inl_ne_inr hra⟩
  invFun r := match r with
    | ⟨.inl a, h⟩ => .inl ⟨a, fun t ht ha => h _ (Finset.mem_map_of_mem _ ht)
        (Sym2.mem_map.2 ⟨a, ha, rfl⟩)⟩
    | ⟨.inr a, _⟩ => .inr a
  left_inv r := by rcases r with r | r <;> rfl
  right_inv r := by rcases r with ⟨a | a, h⟩ <;> rfl

end Unmatched

/-! ## Contraction systems -/

/-- **Contraction systems** (Paper I, Definition 4.2, `def:contraction-system`, STR-045): types with
a complementarity and a partial symbol map; configurations on sets of positions, with their types
and their transports along bijections; a product on the tagged union, natural, associative,
commutative and unital up to the bijections that move the tags; and a contraction along a set of
pairs, which may be undefined. The laws are asked for finite sets of positions. -/
structure ContractionSystem (Sym : Type w) (Ty : Type w') (Conf : Type u → Type v) where
  /-- Complementarity, a symmetric relation on types. -/
  Compl : Ty → Ty → Prop
  compl_symm : ∀ ⦃a b : Ty⦄, Compl a b → Compl b a
  /-- The symbol of a type, a partial map. -/
  sym : Ty → Option Sym
  isSome_sym : ∀ ⦃a b : Ty⦄, Compl a b → (sym a).isSome
  sym_eq : ∀ ⦃a b : Ty⦄, Compl a b → sym a = sym b
  /-- The types of a configuration. -/
  typ : ∀ {S : Type u}, Conf S → S → Ty
  /-- The transport `s_*` along a bijection `s`. -/
  transport : ∀ {S S' : Type u}, S ≃ S' → Conf S → Conf S'
  transport_refl : ∀ {S : Type u} [Finite S] (C : Conf S), transport (Equiv.refl S) C = C
  transport_trans : ∀ {S S' S'' : Type u} [Finite S] (s : S ≃ S') (s' : S' ≃ S'') (C : Conf S),
    transport (s.trans s') C = transport s' (transport s C)
  typ_transport : ∀ {S S' : Type u} [Finite S] (s : S ≃ S') (C : Conf S),
    typ (transport s C) = typ C ∘ s.symm
  /-- The product on the tagged union `S ⊕ S'`. -/
  mul : ∀ {S S' : Type u}, Conf S → Conf S' → Conf (S ⊕ S')
  typ_mul : ∀ {S S' : Type u} [Finite S] [Finite S'] (C : Conf S) (C' : Conf S'),
    typ (mul C C') = Sum.elim (typ C) (typ C')
  transport_mul : ∀ {S S' T T' : Type u} [Finite S] [Finite S'] (s : S ≃ T) (s' : S' ≃ T')
    (C : Conf S) (C' : Conf S'), transport (s.sumCongr s') (mul C C') =
      mul (transport s C) (transport s' C')
  /-- The unit, a configuration on no positions. -/
  one : Conf PEmpty
  mul_assoc : ∀ {S S' S'' : Type u} [Finite S] [Finite S'] [Finite S''] (C : Conf S)
    (C' : Conf S') (C'' : Conf S''),
    transport (Equiv.sumAssoc S S' S'') (mul (mul C C') C'') = mul C (mul C' C'')
  mul_comm : ∀ {S S' : Type u} [Finite S] [Finite S'] (C : Conf S) (C' : Conf S'),
    transport (Equiv.sumComm S S') (mul C C') = mul C' C
  one_mul : ∀ {S : Type u} [Finite S] (C : Conf S),
    transport (Equiv.emptySum PEmpty S) (mul one C) = C
  /-- The contraction `C/N` along a set of pairs `N`, which may be undefined. -/
  contract : ∀ {S : Type u}, Conf S → (N : Finset (Sym2 S)) → Option (Conf (Unmatched N))

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  (K : ContractionSystem Sym Ty Conf)

/-! ## Pairs and matchings -/

/-- A pair of positions of `C`: two distinct positions with complementary types. -/
def IsPair {S : Type u} (C : Conf S) (t : Sym2 S) : Prop :=
  ∃ a b, a ≠ b ∧ t = s(a, b) ∧ K.Compl (K.typ C a) (K.typ C b)

/-- A matching of `C`: a set of pairwise disjoint pairs of `C`. -/
def IsMatching {S : Type u} (C : Conf S) (N : Finset (Sym2 S)) : Prop :=
  (∀ t ∈ N, K.IsPair C t) ∧ ∀ t ∈ N, ∀ t' ∈ N, t ≠ t' → ∀ a ∈ t, a ∉ t'

/-! ## The axioms -/

/-- **(C1) Types are kept**: when `C/N` is defined, its types are those of `C` outside `⋃ N`. -/
def TypesKept : Prop :=
  ∀ ⦃S : Type u⦄ [Finite S] ⦃C : Conf S⦄ ⦃N : Finset (Sym2 S)⦄, K.IsMatching C N →
    ∀ D, K.contract C N = some D → K.typ D = K.typ C ∘ Subtype.val

/-- **(C2) Naturality**: `(s_* C)/(sN) = (s|)_*(C/N)` for every bijection `s`. -/
def Natural : Prop :=
  ∀ ⦃S S' : Type u⦄ [Finite S] (s : S ≃ S') ⦃C : Conf S⦄ ⦃N : Finset (Sym2 S)⦄,
    K.IsMatching C N →
      K.contract (K.transport s C) (N.map (sym2Equiv s).toEmbedding) =
        (K.contract C N).map (K.transport (Unmatched.mapEquiv s N))

/-- **(C3) Locality**: `(C C')/N = (C/N) C'` for every matching `N` of `C`, read in `S ⊔ S'`
through the first tag. -/
def Local : Prop :=
  ∀ ⦃S S' : Type u⦄ [Finite S] [Finite S'] ⦃C : Conf S⦄ (C' : Conf S') ⦃N : Finset (Sym2 S)⦄,
    K.IsMatching C N →
      K.contract (K.mul C C') (Unmatched.inl S' N) =
        (K.contract C N).map fun D => K.transport (Unmatched.inlEquiv S' N) (K.mul D C')

/-- **(C4) Staging**: `C/∅ = C`, and `C/(N ∪ N') = (C/N)/N'` for every matching `N ∪ N'` of `C`
whose part `N'` lies outside `⋃ N`, read as pairs of `S \ ⋃ N`. -/
def Staged : Prop :=
  (∀ ⦃S : Type u⦄ [Finite S] (C : Conf S),
      K.contract C ∅ = some (K.transport (Unmatched.emptyEquiv S) C)) ∧
    ∀ ⦃S : Type u⦄ [Finite S] ⦃C : Conf S⦄ ⦃N : Finset (Sym2 S)⦄
      ⦃N' : Finset (Sym2 (Unmatched N))⦄, K.IsMatching C (N ∪ N'.map (Unmatched.lift N)) →
        K.contract C (N ∪ N'.map (Unmatched.lift N)) =
          (K.contract C N).bind fun D =>
            (K.contract D N').map (K.transport (Unmatched.unionEquiv N N'))

/-! ## Transport lemmas -/

theorem transport_symm_transport {S S' : Type u} [Finite S] (s : S ≃ S') (C : Conf S) :
    K.transport s.symm (K.transport s C) = C := by
  have : Finite S' := Finite.of_equiv S s
  rw [← K.transport_trans, Equiv.self_trans_symm, K.transport_refl]

theorem transport_congr {S S' : Type u} {s s' : S ≃ S'} (h : s = s') (C : Conf S) :
    K.transport s C = K.transport s' C := by rw [h]

/-- Contraction along equal sets of pairs, up to the canonical bijection. -/
theorem contract_congr {S : Type u} [Finite S] (C : Conf S) {N M : Finset (Sym2 S)}
    (h : N = M) : K.contract C M = (K.contract C N).map (K.transport (Unmatched.congrEquiv h)) := by
  subst h
  have : Unmatched.congrEquiv (rfl : N = N) = Equiv.refl _ := Equiv.ext fun _ => rfl
  rw [this]
  cases K.contract C N <;> simp [K.transport_refl]

theorem isMatching_empty {S : Type u} (C : Conf S) : K.IsMatching C ∅ :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

theorem IsMatching.subset {K : ContractionSystem Sym Ty Conf} {S : Type u} {C : Conf S}
    {N M : Finset (Sym2 S)} (h : K.IsMatching C N) (hM : M ⊆ N) : K.IsMatching C M :=
  ⟨fun t ht => h.1 t (hM ht), fun t ht t' ht' => h.2 t (hM ht) t' (hM ht')⟩

/-! ## The groupoid of configurations -/

/-- An object of `R_k`: a finite set of positions `S` with a configuration on it. -/
structure Configurations (_ : ContractionSystem Sym Ty Conf) where
  /-- The positions. -/
  S : Type u
  [finite : Finite S]
  /-- The configuration. -/
  C : Conf S

attribute [instance] Configurations.finite

/-- A morphism `(S, C) → (S', C')` of `R_k`: a bijection `s : S → S'` with `s_* C = C'`. -/
@[ext]
structure ConfigurationHom (X Y : K.Configurations) where
  /-- The bijection of positions. -/
  toEquiv : X.S ≃ Y.S
  transport_eq : K.transport toEquiv X.C = Y.C

/-- **The groupoid of configurations** `R_k`. -/
instance : Groupoid K.Configurations where
  Hom X Y := K.ConfigurationHom X Y
  id X := ⟨Equiv.refl _, K.transport_refl _⟩
  comp f g := ⟨f.toEquiv.trans g.toEquiv, by rw [K.transport_trans, f.transport_eq, g.transport_eq]⟩
  id_comp _ := ConfigurationHom.ext (Equiv.refl_trans _)
  comp_id _ := ConfigurationHom.ext (Equiv.trans_refl _)
  assoc _ _ _ := ConfigurationHom.ext (Equiv.trans_assoc _ _ _)
  inv f := ⟨f.toEquiv.symm, by rw [← f.transport_eq, K.transport_symm_transport]⟩
  inv_comp f := ConfigurationHom.ext (Equiv.symm_trans_self _)
  comp_inv f := ConfigurationHom.ext (Equiv.self_trans_symm _)

variable {K}

@[simp]
theorem id_toEquiv (X : K.Configurations) : (𝟙 X : X ⟶ X).toEquiv = Equiv.refl _ := rfl

@[simp]
theorem comp_toEquiv {X Y Z : K.Configurations} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toEquiv = f.toEquiv.trans g.toEquiv := rfl

@[simp]
theorem inv_toEquiv {X Y : K.Configurations} (f : X ⟶ Y) :
    (Groupoid.inv f).toEquiv = f.toEquiv.symm := rfl

theorem hom_ext {X Y : K.Configurations} {f g : X ⟶ Y} (h : f.toEquiv = g.toEquiv) : f = g :=
  ConfigurationHom.ext h

/-- The isomorphism of `R_k` that a bijection transporting one configuration to the other gives. -/
def isoMk {X Y : K.Configurations} (e : X.S ≃ Y.S) (h : K.transport e X.C = Y.C) : X ≅ Y where
  hom := ⟨e, h⟩
  inv := ⟨e.symm, by rw [← h, K.transport_symm_transport]⟩
  hom_inv_id := ConfigurationHom.ext (Equiv.self_trans_symm e)
  inv_hom_id := ConfigurationHom.ext (Equiv.symm_trans_self e)

@[simp]
theorem isoMk_hom_toEquiv {X Y : K.Configurations} (e : X.S ≃ Y.S) (h : K.transport e X.C = Y.C) :
    (isoMk e h).hom.toEquiv = e := rfl

/-- `R_k` has finite hom-sets. -/
instance (X Y : K.Configurations) : Finite (X ⟶ Y) :=
  Finite.of_injective (fun f : K.ConfigurationHom X Y => (f.toEquiv : X.S → Y.S)) fun _ _ h =>
    ConfigurationHom.ext (Equiv.coe_fn_injective h)

/-! ## Groupoids and maps over `R_k` -/

/- The universes `x` and `x'` of the objects and of their morphisms occur only in the universe of
the type below, as for Mathlib's bundled categories, so the universe linter is off for it. -/
set_option linter.checkUnivs false in
variable (K) in
/-- **A groupoid over `R_k`**: a groupoid with finite hom-sets and a functor `p` to `R_k`, with a
weight in `[0, ∞]` and a degree at each object, equal on isomorphic objects; the shared core's
groupoid over a groupoid (`Contraction.GroupoidOver.Bundled`) over `R_k`, with weights in
`[0, ∞]`. Its objects are `Obj`, and its functor `p`, weights and degrees are `over.proj`,
`over.weight` and `over.degree`. -/
abbrev GroupoidOver : Type _ :=
  Contraction.GroupoidOver.Bundled.{_, _, x, x', 0} K.Configurations ENNReal

/-- **A map `(G, a)` over `R_k`**: a functor `G` with a natural isomorphism `a : p ≅ G ⋙ p'`, the
shared core's `Contraction.MapOver` (fields `functor` and `iso`); `Contraction.MapOver.Keeps`
says that it keeps weights and degrees. -/
abbrev MapOver (X : GroupoidOver.{u, v, w, w', x, x'} K)
    (Y : GroupoidOver.{u, v, w, w', y, y'} K) : Type _ :=
  Contraction.MapOver X.over Y.over

end ContractionSystem

end Contraction
