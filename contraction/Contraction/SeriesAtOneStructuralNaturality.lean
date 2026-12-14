import Contraction.SeriesAtOneStructuralTensor

/-!
# Fixed-copy structural transport

For naturality it suffices to compare literal-head maps on each
original component. The two transport lemmas expose their actions
in the fixed source/target tags rather than in a local three-tag cut.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe v
variable {B : Type v}

namespace PortIso

/-- Postcomposition in the fixed-copy category acts on output heads
by the structural port map, fixing all input heads. -/
theorem compose_right_transport [DecidableEq B]
    {X Y Z : SignedInterface B} (F : Tagged.Arrow X Y) (e : PortIso Y Z) :
    ∃ p : Equiv.Perm (ℕ × B),
      (∀ b : {b // b ∈ Y.ports}, p (1,b.1) = (1,(e.equiv b).1)) ∧
      (∀ b : B, p (0,b) = (0,b)) ∧
      (Tagged.compose F e.arrow).1 = portSeries p F.1 := by
  obtain ⟨p,hout,hfix,h⟩ := e.execute_right (X := X)
    (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) F
  let q : Equiv.Perm (ℕ × B) := Tagged.tagPerm (Equiv.swap 1 2)
  let r := (q.trans p).trans (Tagged.tagPerm Tagged.returnPerm)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro b
    change Tagged.tagPerm Tagged.returnPerm (p (q (1,b.1))) = _
    have hq : q (1,b.1) = (2,b.1) := by
      change (Equiv.swap 1 2 1,b.1) = _
      rw [Equiv.swap_apply_left]
    rw [hq, hout]
    change (Tagged.returnPerm 2,(e.equiv b).1) = _
    rw [Tagged.returnPerm_two]
  · intro b
    change Tagged.tagPerm Tagged.returnPerm (p (q (0,b))) = _
    have hq : q (0,b) = (0,b) := by
      change (Equiv.swap 1 2 0,b) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rw [hq, hfix 0 b (by decide)]
    change (Tagged.returnPerm 0,b) = _
    rw [Tagged.returnPerm_zero]
  · change portSeries (Tagged.tagPerm Tagged.returnPerm)
      (execute (F.1 + portSeries (Tagged.tagPerm Tagged.stepPerm) (e.series 0 1))
        (fun s => s ∈ (Y.tagged 1).ports)) = _
    rw [e.series_tag, Tagged.stepPerm_zero, Tagged.stepPerm_one]
    change execute (F.1 + e.series 1 2) _ = portSeries p (portSeries q F.1) at h
    rw [h, portSeries_comp, portSeries_comp] <;> rfl

/-- Precomposition in the fixed-copy category acts on input heads
by the inverse structural port map, fixing all output heads. -/
theorem compose_left_transport [DecidableEq B]
    {X Y Z : SignedInterface B} (e : PortIso X Y) (F : Tagged.Arrow Y Z) :
    ∃ p : Equiv.Perm (ℕ × B),
      (∀ b : {b // b ∈ Y.ports}, p (0,b.1) = (0,(e.equiv.symm b).1)) ∧
      (∀ b : B, p (1,b) = (1,b)) ∧
      (Tagged.compose e.arrow F).1 = portSeries p F.1 := by
  obtain ⟨p,hin,hfix,h⟩ := e.execute_left (Z := Z)
    (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    (Tagged.shiftRight F)
  let q : Equiv.Perm (ℕ × B) := Tagged.tagPerm (Equiv.swap 0 1)
  let r := (((Tagged.tagPerm (Base := B) Tagged.stepPerm).trans q).trans p).trans
    (Tagged.tagPerm Tagged.returnPerm)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro b
    change Tagged.tagPerm Tagged.returnPerm (p (q (Tagged.tagPerm Tagged.stepPerm (0,b.1)))) = _
    have hq : q (Tagged.tagPerm Tagged.stepPerm (0,b.1)) = (0,b.1) := by
      change (Equiv.swap 0 1 (Tagged.stepPerm 0),b.1) = _
      rw [Tagged.stepPerm_zero, Equiv.swap_apply_right]
    rw [hq, hin]
    change (Tagged.returnPerm 0,(e.equiv.symm b).1) = _
    rw [Tagged.returnPerm_zero]
  · intro b
    change Tagged.tagPerm Tagged.returnPerm (p (q (Tagged.tagPerm Tagged.stepPerm (1,b)))) = _
    have hq : q (Tagged.tagPerm Tagged.stepPerm (1,b)) = (2,b) := by
      change (Equiv.swap 0 1 (Tagged.stepPerm 1),b) = _
      rw [Tagged.stepPerm_one, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rw [hq, hfix 2 b (by decide)]
    change (Tagged.returnPerm 2,b) = _
    rw [Tagged.returnPerm_two]
  · change portSeries (Tagged.tagPerm Tagged.returnPerm)
      (execute (e.series 0 1 + (Tagged.shiftRight F).1)
        (fun s => s ∈ (Y.tagged 1).ports)) = _
    change execute (e.series 0 1 + (Tagged.shiftRight F).1) _ =
      portSeries p (portSeries q (portSeries (Tagged.tagPerm Tagged.stepPerm) F.1)) at h
    rw [h, portSeries_comp, portSeries_comp, portSeries_comp] <;> rfl

end PortIso

/-- Compare two permutation transports of an embedded component
by testing only its original finite head bound. -/
theorem transport_embedded_compare (e f : B ↪ B) (p q : Equiv.Perm B)
    (S : SeriesAtOne B) (U : Finset B)
    (hS : SignedSupport S (fun s _ => s ∈ U))
    (h : ∀ s ∈ U, p (e s) = q (f s)) :
    portSeries p (embeddedSeries e S) = portSeries q (embeddedSeries f S) := by
  obtain ⟨a,ha,he⟩ := embeddedSeries_eq_portSeries e S U hS
  obtain ⟨b,hb,hf⟩ := embeddedSeries_eq_portSeries f S U hS
  rw [he, hf, portSeries_comp, portSeries_comp]
  apply portSeries_congr_of_signedSupport (a.trans p) (b.trans q) S _ hS
  intro s t hs
  change p (a s) = q (b s)
  rw [ha s hs, hb s hs]
  exact h s hs



/-- Consecutive embeddings of finitely bounded heads are exactly
transport along their composite, regardless of the choice of
finite permutation extensions. -/
theorem embeddedSeries_comp (e f : B ↪ B) (S : SeriesAtOne B)
    (U : Finset B) (hS : SignedSupport S (fun s _ => s ∈ U)) :
    embeddedSeries f (embeddedSeries e S) = embeddedSeries (e.trans f) S := by
  obtain ⟨p,hp,he⟩ := embeddedSeries_eq_portSeries e S U hS
  have hout : SignedSupport (embeddedSeries e S) (fun s _ => s ∈ U.map e) := by
    intro C hC a ha
    obtain ⟨b,hb,hm⟩ := embeddedSeries_signedSupport e S U
      (fun s _ => s ∈ U) (fun _ _ h => h) hS C hC a ha
    exact Finset.mem_map.2 ⟨b,hm,hb⟩
  obtain ⟨q,hq,hf⟩ := embeddedSeries_eq_portSeries f (embeddedSeries e S) (U.map e) hout
  rw [hf,he,portSeries_comp]
  symm
  apply embeddedSeries_of_agreement (e.trans f) (p.trans q) S U hS
  intro s hs
  change q (p s) = f (e s)
  rw [hp s hs, hq _ (Finset.mem_map.2 ⟨s,hs,rfl⟩)]

/-- Compare transported component series using just their two
original port types. This form is independent of tensor arity. -/
theorem transport_arrow_component {X Y : SignedInterface B}
    (F : Tagged.Arrow X Y) (e f : (ℕ × B) ↪ (ℕ × B))
    (p q : Equiv.Perm (ℕ × B))
    (hin : ∀ b : X.Port, p (e (0,b.1)) = q (f (0,b.1)))
    (hout : ∀ b : Y.Port, p (e (1,b.1)) = q (f (1,b.1))) :
    portSeries p (embeddedSeries e F.1) = portSeries q (embeddedSeries f F.1) := by
  classical
  apply transport_embedded_compare e f p q F.1
    ((X.tagged 0).ports ∪ (Y.tagged 1).ports)
    (arrow_finite_heads F _ Finset.subset_union_left Finset.subset_union_right)
  intro s hs
  rcases Finset.mem_union.1 hs with hs | hs
  · obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports X 0 s).1 hs
    have he : s = (0,s.2) := Prod.ext ht rfl
    rw [he]
    exact hin ⟨s.2,hb⟩
  · obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports Y 1 s).1 hs
    have he : s = (1,s.2) := Prod.ext ht rfl
    rw [he]
    exact hout ⟨s.2,hb⟩

/-- A structural map between two tensor layouts induces equality
of the corresponding component transports in the naturality
square, provided the component inclusions commute on ports. -/
theorem transport_component_square
    {X Y A A' C C' : SignedInterface B}
    (F : Tagged.Arrow X Y) (a : PortIso A A') (c : PortIso C C')
    (e f : B ↪ B) (p q : Equiv.Perm (ℕ × B))
    (hin : ∀ b : B, p (0,b) = (0,b))
    (hout : ∀ b : B, q (1,b) = (1,b))
    (hp : ∀ b : C.Port, p (1,b.1) = (1,(c.equiv b).1))
    (hq : ∀ b : A'.Port, q (0,b.1) = (0,(a.equiv.symm b).1))
    (i : X.Port → A.Port) (o : Y.Port → C.Port)
    (hi : ∀ b, (i b).1 = e b.1)
    (hj : ∀ b, (a.equiv (i b)).1 = f b.1)
    (ho : ∀ b, (o b).1 = e b.1)
    (hk : ∀ b, (c.equiv (o b)).1 = f b.1) :
    portSeries p (embeddedSeries (liftPortEmbedding e) F.1) =
      portSeries q (embeddedSeries (liftPortEmbedding f) F.1) := by
  apply transport_arrow_component F _ _ p q
  · intro b
    have h := hq (a.equiv (i b))
    rw [Equiv.symm_apply_apply, hi, hj] at h
    change p (0,e b.1) = q (0,f b.1)
    rw [hin]
    exact h.symm
  · intro b
    have h := hp (o b)
    rw [ho, hk] at h
    change p (1,e b.1) = q (1,f b.1)
    rw [hout]
    exact h


namespace TensorPorts

variable [DecidableEq B] (T : TensorPorts B)

/-- Symmetry is natural for arbitrary weighted programmes. On each
original component, the two paths agree on every permitted head.
This compares exact series, not only their wire or scalar parts. -/
theorem symmetry_naturality {X Y U V : SignedInterface B}
    (F : Tagged.Arrow X Y) (G : Tagged.Arrow U V) :
    Tagged.compose (T.tensorArrow F G) (T.symmetryPorts Y V).arrow =
      Tagged.compose (T.symmetryPorts X U).arrow (T.tensorArrow G F) := by
  obtain ⟨p,hpout,hpin,hp⟩ :=
    PortIso.compose_right_transport (T.tensorArrow F G) (T.symmetryPorts Y V)
  obtain ⟨q,hqin,hqout,hq⟩ :=
    PortIso.compose_left_transport (T.symmetryPorts X U) (T.tensorArrow G F)
  apply Subtype.ext
  rw [hp,hq]
  change portSeries p (embeddedSeries (liftPortEmbedding T.left) F.1 +
      embeddedSeries (liftPortEmbedding T.right) G.1) =
    portSeries q (embeddedSeries (liftPortEmbedding T.left) G.1 +
      embeddedSeries (liftPortEmbedding T.right) F.1)
  rw [portSeries_add, portSeries_add]
  have hF : portSeries p (embeddedSeries (liftPortEmbedding T.left) F.1) =
      portSeries q (embeddedSeries (liftPortEmbedding T.right) F.1) := by
    apply transport_embedded_compare _ _ p q F.1
      ((X.tagged 0).ports ∪ (Y.tagged 1).ports)
      (arrow_finite_heads F _ Finset.subset_union_left Finset.subset_union_right)
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports X 0 s).1 hs
      let b : X.Port := ⟨s.2,hb⟩
      let c := T.tensorPortEquiv X U (.inl b)
      have h := hqin ((T.symmetryPorts X U).equiv c)
      dsimp only [c] at h
      rw [Equiv.symm_apply_apply, T.symmetryPorts_inl] at h
      change q (0,T.right b.1) = (0,T.left b.1) at h
      change p (s.1,T.left s.2) = q (s.1,T.right s.2)
      rw [ht,hpin]
      exact h.symm
    · obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports Y 1 s).1 hs
      let b : Y.Port := ⟨s.2,hb⟩
      have h := hpout (T.tensorPortEquiv Y V (.inl b))
      rw [T.symmetryPorts_inl] at h
      change p (1,T.left b.1) = (1,T.right b.1) at h
      change p (s.1,T.left s.2) = q (s.1,T.right s.2)
      rw [ht,hqout]
      exact h
  have hG : portSeries p (embeddedSeries (liftPortEmbedding T.right) G.1) =
      portSeries q (embeddedSeries (liftPortEmbedding T.left) G.1) := by
    apply transport_embedded_compare _ _ p q G.1
      ((U.tagged 0).ports ∪ (V.tagged 1).ports)
      (arrow_finite_heads G _ Finset.subset_union_left Finset.subset_union_right)
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports U 0 s).1 hs
      let b : U.Port := ⟨s.2,hb⟩
      let c := T.tensorPortEquiv X U (.inr b)
      have h := hqin ((T.symmetryPorts X U).equiv c)
      dsimp only [c] at h
      rw [Equiv.symm_apply_apply, T.symmetryPorts_inr] at h
      change q (0,T.left b.1) = (0,T.right b.1) at h
      change p (s.1,T.right s.2) = q (s.1,T.left s.2)
      rw [ht,hpin]
      exact h.symm
    · obtain ⟨ht,hb⟩ := (SignedInterface.mem_tagged_ports V 1 s).1 hs
      let b : V.Port := ⟨s.2,hb⟩
      have h := hpout (T.tensorPortEquiv Y V (.inr b))
      rw [T.symmetryPorts_inr] at h
      change p (1,T.right b.1) = (1,T.left b.1) at h
      change p (s.1,T.right s.2) = q (s.1,T.left s.2)
      rw [ht,hqout]
      exact h
  rw [hF,hG,add_comm]

end TensorPorts


/-- Additivity on arbitrary pairs of typed arrows follows from the
finite union of their four interface bounds. -/
theorem embeddedSeries_add_arrows (e : (ℕ × B) ↪ (ℕ × B))
    {X Y Z W : SignedInterface B} (F : Tagged.Arrow X Y) (G : Tagged.Arrow Z W) :
    embeddedSeries e (F.1 + G.1) = embeddedSeries e F.1 + embeddedSeries e G.1 := by
  classical
  let U := ((X.tagged 0).ports ∪ (Y.tagged 1).ports) ∪
    ((Z.tagged 0).ports ∪ (W.tagged 1).ports)
  exact embeddedSeries_add e F.1 G.1 U
    (arrow_finite_heads F U
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left))
    (arrow_finite_heads G U
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right))

theorem embeddedSeries_comp_arrow (e f : (ℕ × B) ↪ (ℕ × B))
    {X Y : SignedInterface B} (F : Tagged.Arrow X Y) :
    embeddedSeries f (embeddedSeries e F.1) = embeddedSeries (e.trans f) F.1 := by
  classical
  exact embeddedSeries_comp e f F.1 ((X.tagged 0).ports ∪ (Y.tagged 1).ports)
    (arrow_finite_heads F _ Finset.subset_union_left Finset.subset_union_right)

namespace TensorPorts

variable [DecidableEq B] (T : TensorPorts B)

theorem leftTriple_series {X Y U V R S : SignedInterface B}
    (F : Tagged.Arrow X Y) (G : Tagged.Arrow U V) (H : Tagged.Arrow R S) :
    (T.tensorArrow (T.tensorArrow F G) H).1 =
      (embeddedSeries (liftPortEmbedding (T.left.trans T.left)) F.1 +
       embeddedSeries (liftPortEmbedding (T.right.trans T.left)) G.1) +
       embeddedSeries (liftPortEmbedding T.right) H.1 := by
  change embeddedSeries (liftPortEmbedding T.left)
    ((embedArrow T.left F).1 + (embedArrow T.right G).1) +
    embeddedSeries (liftPortEmbedding T.right) H.1 = _
  rw [embeddedSeries_add_arrows _ (embedArrow T.left F) (embedArrow T.right G)]
  change embeddedSeries (liftPortEmbedding T.left)
    (embeddedSeries (liftPortEmbedding T.left) F.1) +
    embeddedSeries (liftPortEmbedding T.left)
    (embeddedSeries (liftPortEmbedding T.right) G.1) + _ = _
  rw [embeddedSeries_comp_arrow _ _ F, embeddedSeries_comp_arrow _ _ G] <;> rfl

theorem rightTriple_series {X Y U V R S : SignedInterface B}
    (F : Tagged.Arrow X Y) (G : Tagged.Arrow U V) (H : Tagged.Arrow R S) :
    (T.tensorArrow F (T.tensorArrow G H)).1 =
      embeddedSeries (liftPortEmbedding T.left) F.1 +
      (embeddedSeries (liftPortEmbedding (T.left.trans T.right)) G.1 +
       embeddedSeries (liftPortEmbedding (T.right.trans T.right)) H.1) := by
  change embeddedSeries (liftPortEmbedding T.left) F.1 +
    embeddedSeries (liftPortEmbedding T.right)
      ((embedArrow T.left G).1 + (embedArrow T.right H).1) = _
  rw [embeddedSeries_add_arrows _ (embedArrow T.left G) (embedArrow T.right H)]
  change _ + (embeddedSeries (liftPortEmbedding T.right)
    (embeddedSeries (liftPortEmbedding T.left) G.1) +
    embeddedSeries (liftPortEmbedding T.right)
    (embeddedSeries (liftPortEmbedding T.right) H.1)) = _
  rw [embeddedSeries_comp_arrow _ _ G, embeddedSeries_comp_arrow _ _ H] <;> rfl

/-- Naturality of reassociation for all weighted programmes:
each of the three original families follows its own inclusion. -/
theorem associator_naturality {X Y U V R S : SignedInterface B}
    (F : Tagged.Arrow X Y) (G : Tagged.Arrow U V) (H : Tagged.Arrow R S) :
    Tagged.compose (T.tensorArrow (T.tensorArrow F G) H) (T.associatorPorts Y V S).arrow =
      Tagged.compose (T.associatorPorts X U R).arrow (T.tensorArrow F (T.tensorArrow G H)) := by
  obtain ⟨p,hpout,hpin,hp⟩ :=
    PortIso.compose_right_transport (T.tensorArrow (T.tensorArrow F G) H) (T.associatorPorts Y V S)
  obtain ⟨q,hqin,hqout,hq⟩ :=
    PortIso.compose_left_transport (T.associatorPorts X U R) (T.tensorArrow F (T.tensorArrow G H))
  apply Subtype.ext
  rw [hp,hq,T.leftTriple_series,T.rightTriple_series]
  simp only [portSeries_add]
  have hF : portSeries p (embeddedSeries (liftPortEmbedding (T.left.trans T.left)) F.1) =
      portSeries q (embeddedSeries (liftPortEmbedding (T.left)) F.1) := by
    apply transport_component_square F (T.associatorPorts X U R) (T.associatorPorts Y V S)
      (T.left.trans T.left) (T.left) p q hpin hqout hpout hqin
      (fun b => T.tensorPortEquiv (T.tensorObj X U) R (.inl (T.tensorPortEquiv X U (.inl b))))
      (fun b => T.tensorPortEquiv (T.tensorObj Y V) S (.inl (T.tensorPortEquiv Y V (.inl b))))
    · intro b
      rfl
    · intro b
      exact congrArg Subtype.val (T.associatorPorts_inll X U R b)
    · intro b
      rfl
    · intro b
      exact congrArg Subtype.val (T.associatorPorts_inll Y V S b)
  have hG : portSeries p (embeddedSeries (liftPortEmbedding (T.right.trans T.left)) G.1) =
      portSeries q (embeddedSeries (liftPortEmbedding (T.left.trans T.right)) G.1) := by
    apply transport_component_square G (T.associatorPorts X U R) (T.associatorPorts Y V S)
      (T.right.trans T.left) (T.left.trans T.right) p q hpin hqout hpout hqin
      (fun b => T.tensorPortEquiv (T.tensorObj X U) R (.inl (T.tensorPortEquiv X U (.inr b))))
      (fun b => T.tensorPortEquiv (T.tensorObj Y V) S (.inl (T.tensorPortEquiv Y V (.inr b))))
    · intro b
      rfl
    · intro b
      exact congrArg Subtype.val (T.associatorPorts_inlr X U R b)
    · intro b
      rfl
    · intro b
      exact congrArg Subtype.val (T.associatorPorts_inlr Y V S b)
  have hH : portSeries p (embeddedSeries (liftPortEmbedding (T.right)) H.1) =
      portSeries q (embeddedSeries (liftPortEmbedding (T.right.trans T.right)) H.1) := by
    apply transport_component_square H (T.associatorPorts X U R) (T.associatorPorts Y V S)
      (T.right) (T.right.trans T.right) p q hpin hqout hpout hqin
      (fun b => T.tensorPortEquiv (T.tensorObj X U) R (.inr b))
      (fun b => T.tensorPortEquiv (T.tensorObj Y V) S (.inr b))
    · intro b
      rfl
    · intro b
      exact congrArg Subtype.val (T.associatorPorts_inr X U R b)
    · intro b
      rfl
    · intro b
      exact congrArg Subtype.val (T.associatorPorts_inr Y V S b)
  rw [hF,hG,hH,add_assoc]

end TensorPorts


/-- The empty-interface identity has no source wires. -/
theorem empty_identity_series : (Tagged.identity (SignedInterface.empty : SignedInterface B)).1 = 0 := by
  funext C
  change present (Tagged.wireClause (SignedInterface.empty : SignedInterface B) 0 1)
    (fun _ => 1) C = 0
  unfold present
  exact ENNReal.tsum_eq_zero.2 (fun b => False.elim (Finset.notMem_empty _ b.1.2))

theorem embeddedSeries_zero (e : B ↪ B) : embeddedSeries e 0 = 0 := by
  funext C
  unfold embeddedSeries present
  exact ENNReal.tsum_eq_zero.2 (fun _ => rfl)

theorem embeddedSeries_identity_arrow {X Y : SignedInterface B} (F : Tagged.Arrow X Y) :
    embeddedSeries (liftPortEmbedding (Function.Embedding.refl B)) F.1 = F.1 := by
  classical
  rw [embeddedSeries_of_agreement _ (Equiv.refl _) F.1
    ((X.tagged 0).ports ∪ (Y.tagged 1).ports)
    (arrow_finite_heads F _ Finset.subset_union_left Finset.subset_union_right)
    (fun s _ => by cases s; rfl), portSeries_refl]

namespace TensorPorts

variable [DecidableEq B] (T : TensorPorts B)

theorem leftUnitor_series {X Y : SignedInterface B} (F : Tagged.Arrow X Y) :
    (T.tensorArrow (Tagged.identity (SignedInterface.empty : SignedInterface B)) F).1 =
      embeddedSeries (liftPortEmbedding T.right) F.1 := by
  change embeddedSeries (liftPortEmbedding T.left)
    (Tagged.identity (SignedInterface.empty : SignedInterface B)).1 +
      embeddedSeries (liftPortEmbedding T.right) F.1 = _
  rw [empty_identity_series, embeddedSeries_zero, zero_add]

theorem rightUnitor_series {X Y : SignedInterface B} (F : Tagged.Arrow X Y) :
    (T.tensorArrow F (Tagged.identity (SignedInterface.empty : SignedInterface B))).1 =
      embeddedSeries (liftPortEmbedding T.left) F.1 := by
  change embeddedSeries (liftPortEmbedding T.left) F.1 +
    embeddedSeries (liftPortEmbedding T.right)
      (Tagged.identity (SignedInterface.empty : SignedInterface B)).1 = _
  rw [empty_identity_series, embeddedSeries_zero, add_zero]


/-- Unitor naturality uses the one surviving original component. -/
theorem leftUnitor_naturality {X Y : SignedInterface B} (F : Tagged.Arrow X Y) :
    Tagged.compose (T.tensorArrow (Tagged.identity (SignedInterface.empty : SignedInterface B)) F) (T.leftUnitorPorts Y).arrow =
      Tagged.compose (T.leftUnitorPorts X).arrow F := by
  obtain ⟨p,hpout,hpin,hp⟩ := PortIso.compose_right_transport
    (T.tensorArrow (Tagged.identity (SignedInterface.empty : SignedInterface B)) F) (T.leftUnitorPorts Y)
  obtain ⟨q,hqin,hqout,hq⟩ := PortIso.compose_left_transport (T.leftUnitorPorts X) F
  apply Subtype.ext
  rw [hp,hq,T.leftUnitor_series]
  refine Eq.trans ?_ (congrArg (portSeries q) (embeddedSeries_identity_arrow F))
  apply transport_component_square F (T.leftUnitorPorts X) (T.leftUnitorPorts Y)
    T.right (Function.Embedding.refl B) p q hpin hqout hpout hqin
    (fun b => T.tensorPortEquiv SignedInterface.empty X (.inr b))
    (fun b => T.tensorPortEquiv SignedInterface.empty Y (.inr b))
  · intro b
    rfl
  · intro b
    exact congrArg Subtype.val (T.leftUnitorPorts_inr X b)
  · intro b
    rfl
  · intro b
    exact congrArg Subtype.val (T.leftUnitorPorts_inr Y b)

/-- Unitor naturality uses the one surviving original component. -/
theorem rightUnitor_naturality {X Y : SignedInterface B} (F : Tagged.Arrow X Y) :
    Tagged.compose (T.tensorArrow F (Tagged.identity (SignedInterface.empty : SignedInterface B))) (T.rightUnitorPorts Y).arrow =
      Tagged.compose (T.rightUnitorPorts X).arrow F := by
  obtain ⟨p,hpout,hpin,hp⟩ := PortIso.compose_right_transport
    (T.tensorArrow F (Tagged.identity (SignedInterface.empty : SignedInterface B))) (T.rightUnitorPorts Y)
  obtain ⟨q,hqin,hqout,hq⟩ := PortIso.compose_left_transport (T.rightUnitorPorts X) F
  apply Subtype.ext
  rw [hp,hq,T.rightUnitor_series]
  refine Eq.trans ?_ (congrArg (portSeries q) (embeddedSeries_identity_arrow F))
  apply transport_component_square F (T.rightUnitorPorts X) (T.rightUnitorPorts Y)
    T.left (Function.Embedding.refl B) p q hpin hqout hpout hqin
    (fun b => T.tensorPortEquiv X SignedInterface.empty (.inl b))
    (fun b => T.tensorPortEquiv Y SignedInterface.empty (.inl b))
  · intro b
    rfl
  · intro b
    exact congrArg Subtype.val (T.rightUnitorPorts_inl X b)
  · intro b
    rfl
  · intro b
    exact congrArg Subtype.val (T.rightUnitorPorts_inl Y b)

end TensorPorts

end SeriesAtOne
end Contraction
