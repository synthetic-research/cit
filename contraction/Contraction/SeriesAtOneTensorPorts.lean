import Contraction.SeriesAtOneCategory
import Contraction.SeriesAtOnePorts

/-!
# Disjoint port encodings for tensor

A tensor needs two disjoint copies inside the object alphabet.
We do not assume that an arbitrary alphabet has this property.
The concrete infinite alphabet Nat × Base admits even/odd copies.
All relabelling below concerns literal heads, not term symbols.
-/

namespace Contraction
open TranscendentalSyntax

namespace SeriesAtOne

universe v
variable {B : Type v}

/-- Rename finite signed ports along an embedding. -/
noncomputable def SignedInterface.mapPorts (e : B ↪ B) (X : SignedInterface B) :
    SignedInterface B where
  ports := X.ports.map e
  sign := fun s =>
    X.sign ⟨Classical.choose (Finset.mem_map.1 s.2),
      (Classical.choose_spec (Finset.mem_map.1 s.2)).1⟩

theorem SignedInterface.mapPorts_sign (e : B ↪ B) (X : SignedInterface B)
    (b : B) (hb : b ∈ X.ports) (he : e b ∈ (X.mapPorts e).ports) :
    (X.mapPorts e).sign ⟨e b, he⟩ = X.sign ⟨b, hb⟩ := by
  change X.sign ⟨Classical.choose (Finset.mem_map.1 he), _⟩ = _
  apply congrArg X.sign
  apply Subtype.ext
  exact e.injective (Classical.choose_spec (Finset.mem_map.1 he)).2

theorem SignedInterface.mapPorts_allows (e : B ↪ B) (X : SignedInterface B)
    (s : B) (t : Sign) :
    (X.mapPorts e).Allows s t ↔ ∃ b, e b = s ∧ X.Allows b t := by
  constructor
  · rintro ⟨hs, hsign⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hs
    exact ⟨b, rfl, hb, (X.mapPorts_sign e b hb hs).symm.trans hsign⟩
  · rintro ⟨b, rfl, hb, hsign⟩
    have hs : e b ∈ (X.mapPorts e).ports := Finset.mem_map.2 ⟨b, hb, rfl⟩
    exact ⟨hs, (X.mapPorts_sign e b hb hs).trans hsign⟩

/-- Disjoint union, with no identification of overlapping ports.
The proof of disjointness is needed for its semantic laws. -/
def SignedInterface.disjointUnion [DecidableEq B] (X Y : SignedInterface B) :
    SignedInterface B where
  ports := X.ports ∪ Y.ports
  sign := fun s => if h : s.1 ∈ X.ports then X.sign ⟨s.1, h⟩ else
    Y.sign ⟨s.1, (Finset.mem_union.1 s.2).resolve_left h⟩

theorem SignedInterface.disjointUnion_allows [DecidableEq B] (X Y : SignedInterface B)
    (hXY : Disjoint X.ports Y.ports) (s : B) (t : Sign) :
    (X.disjointUnion Y).Allows s t ↔ X.Allows s t ∨ Y.Allows s t := by
  constructor
  · rintro ⟨hs, ht⟩
    by_cases hx : s ∈ X.ports
    · exact Or.inl ⟨hx, by simpa [disjointUnion, hx] using ht⟩
    · have hy : s ∈ Y.ports := (Finset.mem_union.1 hs).resolve_left hx
      exact Or.inr ⟨hy, by simpa [disjointUnion, hx] using ht⟩
  · rintro (⟨hx, ht⟩ | ⟨hy, ht⟩)
    · exact ⟨Finset.mem_union.2 (Or.inl hx), by simpa [disjointUnion, hx] using ht⟩
    · have hx : s ∉ X.ports := fun h => Finset.disjoint_left.1 hXY h hy
      exact ⟨Finset.mem_union.2 (Or.inr hy), by simpa [disjointUnion, hx] using ht⟩

/-- A base equipped with a choice of two disjoint copies. This is
explicit extra structure, not an axiom about arbitrary types. -/
structure TensorPorts (B : Type v) where
  left : B ↪ B
  right : B ↪ B
  separate : ∀ a b, left a ≠ right b

namespace TensorPorts

theorem disjoint (T : TensorPorts B) (X Y : SignedInterface B) :
    Disjoint (X.mapPorts T.left).ports (Y.mapPorts T.right).ports := by
  apply Finset.disjoint_left.2
  intro s hs ht
  obtain ⟨a, _, ha⟩ := Finset.mem_map.1 hs
  obtain ⟨b, _, hb⟩ := Finset.mem_map.1 ht
  exact T.separate a b (ha.trans hb.symm)

/-- Tensor object on the same base. Its two source copies are
disjoint even when X = Y. -/
noncomputable def tensorObj [DecidableEq B] (T : TensorPorts B)
    (X Y : Prog B) : Prog B :=
  (X.mapPorts T.left).disjointUnion (Y.mapPorts T.right)

theorem tensorObj_allows [DecidableEq B] (T : TensorPorts B)
    (X Y : SignedInterface B) (s : B) (t : Sign) :
    (T.tensorObj X Y).Allows s t ↔
      (∃ b, T.left b = s ∧ X.Allows b t) ∨
      (∃ b, T.right b = s ∧ Y.Allows b t) := by
  unfold tensorObj
  rw [SignedInterface.disjointUnion_allows _ _ (T.disjoint X Y),
    SignedInterface.mapPorts_allows, SignedInterface.mapPorts_allows]

/-- A concrete stable alphabet supporting arbitrarily nested tensor.
The object alphabet is Nat × B, and the ambient term alphabet of
Prog (Nat × B) stays Nat × (Nat × B). -/
def evenOdd : TensorPorts (ℕ × B) where
  left := ⟨fun s => (2 * s.1, s.2), by
    intro a b h
    apply Prod.ext
    · have he := congrArg (fun x : ℕ × B => x.1) h
      change 2 * a.1 = 2 * b.1 at he
      omega
    · have he := congrArg (fun x : ℕ × B => x.2) h
      exact he⟩
  right := ⟨fun s => (2 * s.1 + 1, s.2), by
    intro a b h
    apply Prod.ext
    · have he := congrArg (fun x : ℕ × B => x.1) h
      change 2 * a.1 + 1 = 2 * b.1 + 1 at he
      omega
    · have he := congrArg (fun x : ℕ × B => x.2) h
      exact he⟩
  separate := by
    intro a b h
    have he := congrArg (fun x : ℕ × B => x.1) h
    change 2 * a.1 = 2 * b.1 + 1 at he
    omega

end TensorPorts

/-- For a finite supported family, literal-only transport along an
embedding agrees with transport along some ambient permutation.
No extension of the embedding on the whole alphabet is required. -/
noncomputable def embeddedSeries (e : B ↪ B) (S : SeriesAtOne B) : SeriesAtOne B :=
  present (portClause e ∘ representative) S

theorem embeddedSeries_eq_portSeries (e : B ↪ B) (S : SeriesAtOne B)
    (U : Finset B)
    (hS : SignedSupport S (fun s _ => s ∈ U)) :
    ∃ p : Equiv.Perm B, (∀ s ∈ U, p s = e s) ∧ embeddedSeries e S = portSeries p S := by
  classical
  let V := U ∪ U.image e
  obtain ⟨p, hp, _⟩ := exists_portPerm_extend
    (S := U) (V := V) (f := e) Finset.subset_union_left
    (fun s hs => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
    (fun _ _ _ _ he => e.injective he)
  refine ⟨p, hp, ?_⟩
  unfold embeddedSeries
  calc
    _ = present (portClause p ∘ representative) S := by
      apply present_congr_of_ne_zero
      intro C hC
      exact congrArg Configuration.mk (portClause_congr e p _
        (fun a ha => (hp a.symbol (hS C hC a ha)).symm))
    _ = _ := by rw [present_port, present_representative]

/-- Transport signed support along an embedding on a finite port
set. The resulting predicate retains the original literal signs. -/
theorem embeddedSeries_signedSupport (e : B ↪ B) (S : SeriesAtOne B)
    (U : Finset B) (D : B → Sign → Prop)
    (hD : ∀ s t, D s t → s ∈ U)
    (hS : SignedSupport S D) :
    SignedSupport (embeddedSeries e S) (fun s t => ∃ b, e b = s ∧ D b t) := by
  obtain ⟨p, hp, he⟩ := embeddedSeries_eq_portSeries e S U
    (fun C hC a ha => hD a.symbol a.sign (hS C hC a ha))
  rw [he]
  intro C hC a ha
  have h := portSeries_signedSupport p S D hS C hC a ha
  exact ⟨p.symm a.symbol,
    (hp _ (hD _ _ h)).symm.trans (p.apply_symm_apply _), h⟩

/-- Act on the object-coordinate of a tagged head, leaving the
source/target tag and all symbols inside terms unchanged. -/
def liftPortEmbedding (e : B ↪ B) : (ℕ × B) ↪ (ℕ × B) :=
  ⟨fun s => (s.1, e s.2), fun a b h =>
    by
      have h1 := congrArg (fun x : ℕ × B => x.1) h
      have h2 := congrArg (fun x : ℕ × B => x.2) h
      exact Prod.ext h1 (e.injective h2)⟩

theorem SignedInterface.mapPorts_dual_allows (e : B ↪ B)
    (X : SignedInterface B) (s : B) (t : Sign) :
    (X.mapPorts e).dual.Allows s t ↔ ∃ b, e b = s ∧ X.dual.Allows b t := by
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hs
    exact ⟨b, rfl, hb, by
      change (X.sign ⟨b, hb⟩).flip = t
      exact (congrArg Sign.flip (X.mapPorts_sign e b hb hs)).symm.trans ht⟩
  · rintro ⟨b, rfl, hb, ht⟩
    have hs : e b ∈ (X.mapPorts e).ports := Finset.mem_map.2 ⟨b, hb, rfl⟩
    exact ⟨hs, (congrArg Sign.flip (X.mapPorts_sign e b hb hs)).trans ht⟩

/-- Transport an arrow into the corresponding embedded interfaces. -/
noncomputable def embedArrow (e : B ↪ B) {X Y : SignedInterface B}
    (F : Tagged.Arrow X Y) : Tagged.Arrow (X.mapPorts e) (Y.mapPorts e) := by
  refine ⟨embeddedSeries (liftPortEmbedding e) F.1, ?_⟩
  classical
  let U := (X.tagged 0).ports ∪ (Y.tagged 1).ports
  have hD : ∀ s t, SignedInterface.HomBound (X.tagged 0) (Y.tagged 1) s t → s ∈ U := by
    intro s t h
    rcases h with hx | hy
    · exact Finset.mem_union.2 (Or.inl (SignedInterface.dual_allows_mem hx))
    · exact Finset.mem_union.2 (Or.inr (SignedInterface.allows_mem hy))
  have hS := embeddedSeries_signedSupport (liftPortEmbedding e) F.1 U _ hD F.2
  intro C hC a ha
  obtain ⟨b, hb, hs⟩ := hS C hC a ha
  have htag := congrArg (fun x : ℕ × B => x.1) hb
  change b.1 = a.symbol.1 at htag
  have hbase := congrArg (fun x : ℕ × B => x.2) hb
  change e b.2 = a.symbol.2 at hbase
  apply (SignedInterface.tagged_homBound_iff (X.mapPorts e) (Y.mapPorts e)
    0 1 a.symbol a.sign).2
  rcases (SignedInterface.tagged_homBound_iff X Y 0 1 b a.sign).1 hs with
    ⟨ht, hx⟩ | ⟨ht, hy⟩
  · exact Or.inl ⟨htag.symm.trans ht,
      (X.mapPorts_dual_allows e _ _).2 ⟨b.2, hbase, hx⟩⟩
  · exact Or.inr ⟨htag.symm.trans ht,
      (Y.mapPorts_allows e _ _).2 ⟨b.2, hbase, hy⟩⟩



namespace TensorPorts

/-- Dual signs also distribute over the disjoint union. -/
theorem tensorObj_dual_allows [DecidableEq B] (T : TensorPorts B)
    (X Y : SignedInterface B) (s : B) (t : Sign) :
    (T.tensorObj X Y).dual.Allows s t ↔
      (∃ b, T.left b = s ∧ X.dual.Allows b t) ∨
      (∃ b, T.right b = s ∧ Y.dual.Allows b t) := by
  have hd (Z : SignedInterface B) (s : B) (t : Sign) :
      Z.dual.Allows s t ↔ Z.Allows s t.flip := by
    constructor
    · rintro ⟨h, ht⟩
      exact ⟨h, by
        change (Z.sign ⟨s, h⟩).flip = t at ht
        have hh := congrArg Sign.flip ht
        simpa only [Sign.flip_flip] using hh⟩
    · rintro ⟨h, ht⟩
      exact ⟨h, by
        change (Z.sign ⟨s, h⟩).flip = t
        have hh := congrArg Sign.flip ht
        simpa only [Sign.flip_flip] using hh⟩
  calc
    _ ↔ (T.tensorObj X Y).Allows s t.flip := hd (T.tensorObj X Y) s t
    _ ↔ _ := by
      rw [tensorObj_allows]
      constructor
      · rintro (⟨b, hb, ht⟩ | ⟨b, hb, ht⟩)
        · exact Or.inl ⟨b, hb, (hd X b t).2 ht⟩
        · exact Or.inr ⟨b, hb, (hd Y b t).2 ht⟩
      · rintro (⟨b, hb, ht⟩ | ⟨b, hb, ht⟩)
        · exact Or.inl ⟨b, hb, (hd X b t).1 ht⟩
        · exact Or.inr ⟨b, hb, (hd Y b t).1 ht⟩

/-- Tensor arrows are the sum of the two independently embedded
series, on disjoint sets of literal heads. No multiplication of
clauses or additional interactions is introduced here. -/
noncomputable def tensorArrow [DecidableEq B] (T : TensorPorts B)
    {X Y Z W : SignedInterface B}
    (F : Tagged.Arrow X Y) (G : Tagged.Arrow Z W) :
    Tagged.Arrow (T.tensorObj X Z) (T.tensorObj Y W) := by
  let L := embedArrow T.left F
  let R := embedArrow T.right G
  refine ⟨L.1 + R.1, ?_⟩
  intro C hC a ha
  have hh := signedSupport_add L.1 R.1 _ _ L.2 R.2 C hC a ha
  rcases hh with hl | hr
  · rcases (SignedInterface.tagged_homBound_iff _ _ 0 1 a.symbol a.sign).1 hl with
      ⟨ht, hx⟩ | ⟨ht, hy⟩
    · exact (SignedInterface.tagged_homBound_iff _ _ 0 1 a.symbol a.sign).2
        (Or.inl ⟨ht, (T.tensorObj_dual_allows X Z _ _).2
          (Or.inl ((X.mapPorts_dual_allows T.left _ _).1 hx))⟩)
    · exact (SignedInterface.tagged_homBound_iff _ _ 0 1 a.symbol a.sign).2
        (Or.inr ⟨ht, (T.tensorObj_allows Y W _ _).2
          (Or.inl ((Y.mapPorts_allows T.left _ _).1 hy))⟩)
  · rcases (SignedInterface.tagged_homBound_iff _ _ 0 1 a.symbol a.sign).1 hr with
      ⟨ht, hx⟩ | ⟨ht, hy⟩
    · exact (SignedInterface.tagged_homBound_iff _ _ 0 1 a.symbol a.sign).2
        (Or.inl ⟨ht, (T.tensorObj_dual_allows X Z _ _).2
          (Or.inr ((Z.mapPorts_dual_allows T.right _ _).1 hx))⟩)
    · exact (SignedInterface.tagged_homBound_iff _ _ 0 1 a.symbol a.sign).2
        (Or.inr ⟨ht, (T.tensorObj_allows Y W _ _).2
          (Or.inr ((W.mapPorts_allows T.right _ _).1 hy))⟩)

end TensorPorts


/-- The same finite permutation can be used on any series whose
heads lie in the domain of agreement. -/
theorem embeddedSeries_of_agreement (e : B ↪ B) (p : Equiv.Perm B)
    (S : SeriesAtOne B) (U : Finset B)
    (hS : SignedSupport S (fun s _ => s ∈ U))
    (hp : ∀ s ∈ U, p s = e s) :
    embeddedSeries e S = portSeries p S := by
  unfold embeddedSeries
  calc
    _ = present (portClause p ∘ representative) S := by
      apply present_congr_of_ne_zero
      intro C hC
      exact congrArg Configuration.mk (portClause_congr e p _
        (fun a ha => (hp a.symbol (hS C hC a ha)).symm))
    _ = _ := by rw [present_port, present_representative]

/-- The pushforward commutes with weighted execution on a finite
set of heads containing the cut. This is an exact equivariance
law even though the embedding is not surjective. -/
theorem embeddedSeries_execute [DecidableEq B] (e : B ↪ B)
    (S : SeriesAtOne B) (U K : Finset B) (hK : K ⊆ U)
    (hS : SignedSupport S (fun s _ => s ∈ U)) :
    embeddedSeries e (execute S (fun s => s ∈ K)) =
      execute (embeddedSeries e S) (fun s => s ∈ K.map e) := by
  obtain ⟨p, hp, h⟩ := embeddedSeries_eq_portSeries e S U hS
  have hout : SignedSupport (execute S (fun s => s ∈ K)) (fun s _ => s ∈ U) :=
    fun C hC a ha => (execute_signedSupport S (fun s => s ∈ K) _ hS C hC a ha).1
  have hsel : (fun s => p.symm s ∈ K) = (fun s => s ∈ K.map e) := by
    funext s
    apply propext
    constructor
    · intro hs
      exact Finset.mem_map.2 ⟨p.symm s, hs,
        (hp _ (hK hs)).symm.trans (p.apply_symm_apply s)⟩
    · intro hs
      obtain ⟨b, hb, he⟩ := Finset.mem_map.1 hs
      have hpb : p b = s := (hp b (hK hb)).trans he
      have hh : p.symm s = b := by rw [← hpb, p.symm_apply_apply]
      rw [hh]
      exact hb
  rw [embeddedSeries_of_agreement e p _ U hout hp, h, ← hsel, execute_port]

/-- Additivity of finite-head embedding transport. Use one common
permutation on the union of the two support bounds. -/
theorem embeddedSeries_add (e : B ↪ B) (S T : SeriesAtOne B)
    (U : Finset B)
    (hS : SignedSupport S (fun s _ => s ∈ U))
    (hT : SignedSupport T (fun s _ => s ∈ U)) :
    embeddedSeries e (S + T) = embeddedSeries e S + embeddedSeries e T := by
  obtain ⟨p, hp, he⟩ := embeddedSeries_eq_portSeries e S U hS
  have hsum : SignedSupport (S + T) (fun s _ => s ∈ U) :=
    fun C hC a ha => (signedSupport_add S T _ _ hS hT C hC a ha).elim id id
  rw [embeddedSeries_of_agreement e p _ U hsum hp, he,
    embeddedSeries_of_agreement e p T U hT hp, portSeries_add]



/-- An embedding and a commuting permutation act in either order
on a finite-supported series. The permutation extending the
embedding on the transported bound is a conjugate of the original
finite extension. -/
theorem embeddedSeries_commute [DecidableEq B] (e : B ↪ B) (p : Equiv.Perm B)
    (S : SeriesAtOne B) (U : Finset B)
    (hS : SignedSupport S (fun s _ => s ∈ U))
    (hcomm : ∀ s, e (p s) = p (e s)) :
    embeddedSeries e (portSeries p S) = portSeries p (embeddedSeries e S) := by
  obtain ⟨q, hq, he⟩ := embeddedSeries_eq_portSeries e S U hS
  let q' := (p.symm.trans q).trans p
  have hS' : SignedSupport (portSeries p S) (fun s _ => s ∈ U.map p.toEmbedding) := by
    intro C hC a ha
    have hh := portSeries_signedSupport p S _ hS C hC a ha
    exact Finset.mem_map.2 ⟨p.symm a.symbol, hh, p.apply_symm_apply _⟩
  have hq' : ∀ s ∈ U.map p.toEmbedding, q' s = e s := by
    intro s hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hs
    change p (q (p.symm (p b))) = e (p b)
    rw [p.symm_apply_apply, hq b hb, hcomm]
  rw [embeddedSeries_of_agreement e q' _ _ hS' hq', he,
    portSeries_comp, portSeries_comp]
  have hperm : p.trans q' = q.trans p := by
    ext s
    change p (q (p.symm (p s))) = p (q s)
    rw [p.symm_apply_apply]
  rw [hperm]

/-- Tensor embeddings affect only the base coordinate; composition's
fresh-copy transport affects only the outer source/target tag. -/
theorem embeddedSeries_tag [DecidableEq B] (e : B ↪ B) (p : Equiv.Perm ℕ)
    (S : SeriesAtOne (ℕ × B)) (U : Finset (ℕ × B))
    (hS : SignedSupport S (fun s _ => s ∈ U)) :
    embeddedSeries (liftPortEmbedding e) (portSeries (Tagged.tagPerm p) S) =
      portSeries (Tagged.tagPerm p) (embeddedSeries (liftPortEmbedding e) S) :=
  embeddedSeries_commute (liftPortEmbedding e) (Tagged.tagPerm p) S U hS (fun _ => rfl)

/-- Mapping an interface and tagging it commute at the level of
its cut set. -/
theorem mapped_tagged_ports (e : B ↪ B) (X : SignedInterface B) (i : ℕ) :
    (X.tagged i).ports.map (liftPortEmbedding e) = ((X.mapPorts e).tagged i).ports := by
  ext s
  constructor
  · intro hs
    obtain ⟨b, hb, he⟩ := Finset.mem_map.1 hs
    have hm := (SignedInterface.mem_tagged_ports X i b).1 hb
    have ht := congrArg (fun x : ℕ × B => x.1) he
    have hbase := congrArg (fun x : ℕ × B => x.2) he
    change b.1 = s.1 at ht
    change e b.2 = s.2 at hbase
    exact (SignedInterface.mem_tagged_ports (X.mapPorts e) i s).2
      ⟨ht.symm.trans hm.1, Finset.mem_map.2 ⟨b.2, hm.2, hbase⟩⟩
  · intro hs
    obtain ⟨ht, hb⟩ := (SignedInterface.mem_tagged_ports (X.mapPorts e) i s).1 hs
    obtain ⟨b, hb, he⟩ := Finset.mem_map.1 hb
    exact Finset.mem_map.2 ⟨(i, b),
      (SignedInterface.mem_tagged_ports X i (i,b)).2 ⟨rfl, hb⟩,
      Prod.ext ht.symm he⟩

/-- All heads of an arrow are in its two finite interface copies. -/
theorem arrow_finite_heads {X Y : SignedInterface B} {i j : ℕ}
    (F : SignedInterface.Program (X.tagged i) (Y.tagged j))
    (U : Finset (ℕ × B))
    (hX : (X.tagged i).ports ⊆ U) (hY : (Y.tagged j).ports ⊆ U) :
    SignedSupport F.1 (fun s _ => s ∈ U) := by
  intro C hC a ha
  rcases F.2 C hC a ha with hx | hy
  · exact hX (SignedInterface.dual_allows_mem hx)
  · exact hY (SignedInterface.allows_mem hy)



/-- The embedded sum of two composable local programmes executes
to the embedding of their composite. The cut is the actual mapped
interface, not a freely chosen fresh copy. -/
theorem embeddedSeries_local_comp [DecidableEq B] (e : B ↪ B)
    {X Y Z : SignedInterface B} {i j k : ℕ}
    (F : SignedInterface.Program (X.tagged i) (Y.tagged j))
    (G : SignedInterface.Program (Y.tagged j) (Z.tagged k)) :
    embeddedSeries (liftPortEmbedding e) (SignedInterface.comp F G).1 =
      execute (embeddedSeries (liftPortEmbedding e) F.1 +
        embeddedSeries (liftPortEmbedding e) G.1)
        (fun s => s ∈ ((Y.mapPorts e).tagged j).ports) := by
  let U := ((X.tagged i).ports ∪ (Y.tagged j).ports) ∪ (Z.tagged k).ports
  have hx : (X.tagged i).ports ⊆ U :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hy : (Y.tagged j).ports ⊆ U :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hz : (Z.tagged k).ports ⊆ U := Finset.subset_union_right
  have hF := arrow_finite_heads F U hx hy
  have hG := arrow_finite_heads G U hy hz
  have hsum : SignedSupport (F.1 + G.1) (fun s _ => s ∈ U) :=
    fun C hC a ha => (signedSupport_add F.1 G.1 _ _ hF hG C hC a ha).elim id id
  change embeddedSeries (liftPortEmbedding e)
    (execute (F.1 + G.1) (fun s => s ∈ (Y.tagged j).ports)) = _
  rw [embeddedSeries_execute _ _ U _ hy hsum,
    embeddedSeries_add _ _ _ U hF hG, mapped_tagged_ports]

/-- Embedded arrows preserve composition in the fixed-copy category.
All three local copies use a single base embedding. -/
theorem embedArrow_compose [DecidableEq B] (e : B ↪ B)
    {X Y Z : SignedInterface B} (F : Tagged.Arrow X Y) (G : Tagged.Arrow Y Z) :
    embedArrow e (Tagged.compose F G) =
      Tagged.compose (embedArrow e F) (embedArrow e G) := by
  apply Subtype.ext
  let H := SignedInterface.comp F (Tagged.shiftRight G)
  change embeddedSeries (liftPortEmbedding e)
    (portSeries (Tagged.tagPerm Tagged.returnPerm) H.1) =
      portSeries (Tagged.tagPerm Tagged.returnPerm)
        (execute (embeddedSeries (liftPortEmbedding e) F.1 +
          portSeries (Tagged.tagPerm Tagged.stepPerm)
            (embeddedSeries (liftPortEmbedding e) G.1))
          (fun s => s ∈ ((Y.mapPorts e).tagged 1).ports))
  rw [embeddedSeries_tag e Tagged.returnPerm H.1
    ((X.tagged 0).ports ∪ (Z.tagged 2).ports)
    (arrow_finite_heads H _ Finset.subset_union_left Finset.subset_union_right)]
  rw [embeddedSeries_local_comp e F (Tagged.shiftRight G)]
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute (embeddedSeries (liftPortEmbedding e) F.1 +
      embeddedSeries (liftPortEmbedding e) (portSeries (Tagged.tagPerm Tagged.stepPerm) G.1))
      (fun s => s ∈ ((Y.mapPorts e).tagged 1).ports)) = _
  rw [embeddedSeries_tag e Tagged.stepPerm G.1
    ((Y.tagged 0).ports ∪ (Z.tagged 1).ports)
    (arrow_finite_heads G _ Finset.subset_union_left Finset.subset_union_right)]


end SeriesAtOne
end Contraction
