import Contraction.SeriesAtOneStructuralIso
import Contraction.SeriesAtOneTensorInterchange

/-!
# Structural maps of the tensor

Use the actual disjoint port equivalence of tensorObj, rather than
assuming the chosen embeddings are strictly associative or unital.
These constructions give the candidate structural isomorphisms.
Naturality and coherence are separate theorems.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe v
variable {B : Type v}

namespace SignedInterface

/-- The finite port subtype, used in structural bijections. -/
abbrev Port (X : SignedInterface B) := {b // b ∈ X.ports}

end SignedInterface

namespace TensorPorts

variable [DecidableEq B] (T : TensorPorts B)

/-- The two inclusions into a tensor preserve the corresponding
sign, regardless of whether the original port names coincide. -/
theorem tensorPort_sign (X Y : SignedInterface B) (b : X.Port ⊕ Y.Port) :
    (T.tensorObj X Y).sign (T.tensorPortEquiv X Y b) =
      Sum.elim X.sign Y.sign b := by
  cases b with
  | inl b =>
    obtain ⟨h, hs⟩ := (T.tensorObj_allows X Y (T.left b.1) (X.sign b)).2
      (Or.inl ⟨b.1, rfl, b.2, rfl⟩)
    exact hs
  | inr b =>
    obtain ⟨h, hs⟩ := (T.tensorObj_allows X Y (T.right b.1) (Y.sign b)).2
      (Or.inr ⟨b.1, rfl, b.2, rfl⟩)
    exact hs

/-- Tensor two structural bijections by conjugating the sum of
their port maps with the actual tensor port equivalences. -/
noncomputable def tensorPortIso {X Y Z W : SignedInterface B}
    (e : PortIso X Y) (f : PortIso Z W) :
    PortIso (T.tensorObj X Z) (T.tensorObj Y W) where
  equiv := (T.tensorPortEquiv X Z).symm.trans
    ((Equiv.sumCongr e.equiv f.equiv).trans (T.tensorPortEquiv Y W))
  sign_eq := by
    intro b
    obtain ⟨c, rfl⟩ := (T.tensorPortEquiv X Z).surjective b
    change (T.tensorObj Y W).sign
      (T.tensorPortEquiv Y W (Equiv.sumCongr e.equiv f.equiv
        ((T.tensorPortEquiv X Z).symm (T.tensorPortEquiv X Z c)))) =
      (T.tensorObj X Z).sign (T.tensorPortEquiv X Z c)
    rw [Equiv.symm_apply_apply, T.tensorPort_sign, T.tensorPort_sign]
    cases c with
    | inl c => exact e.sign_eq c
    | inr c => exact f.sign_eq c

/-- A structural map acts independently on the left and right
inclusions. These are the basic equations for coherence. -/
theorem tensorPortIso_inl {X Y Z W : SignedInterface B}
    (e : PortIso X Y) (f : PortIso Z W) (b : X.Port) :
    (T.tensorPortIso e f).equiv (T.tensorPortEquiv X Z (.inl b)) =
      T.tensorPortEquiv Y W (.inl (e.equiv b)) := by
  change T.tensorPortEquiv Y W (Equiv.sumCongr e.equiv f.equiv
    ((T.tensorPortEquiv X Z).symm (T.tensorPortEquiv X Z (.inl b)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem tensorPortIso_inr {X Y Z W : SignedInterface B}
    (e : PortIso X Y) (f : PortIso Z W) (b : Z.Port) :
    (T.tensorPortIso e f).equiv (T.tensorPortEquiv X Z (.inr b)) =
      T.tensorPortEquiv Y W (.inr (f.equiv b)) := by
  change T.tensorPortEquiv Y W (Equiv.sumCongr e.equiv f.equiv
    ((T.tensorPortEquiv X Z).symm (T.tensorPortEquiv X Z (.inr b)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Flatten the left-associated and right-associated port sets. -/
noncomputable def leftTriple (X Y Z : SignedInterface B) :
    (X.Port ⊕ Y.Port) ⊕ Z.Port ≃ (T.tensorObj (T.tensorObj X Y) Z).Port :=
  (Equiv.sumCongr (T.tensorPortEquiv X Y) (Equiv.refl _)).trans
    (T.tensorPortEquiv (T.tensorObj X Y) Z)

noncomputable def rightTriple (X Y Z : SignedInterface B) :
    X.Port ⊕ (Y.Port ⊕ Z.Port) ≃ (T.tensorObj X (T.tensorObj Y Z)).Port :=
  (Equiv.sumCongr (Equiv.refl _) (T.tensorPortEquiv Y Z)).trans
    (T.tensorPortEquiv X (T.tensorObj Y Z))

theorem leftTriple_sign (X Y Z : SignedInterface B)
    (b : (X.Port ⊕ Y.Port) ⊕ Z.Port) :
    (T.tensorObj (T.tensorObj X Y) Z).sign (T.leftTriple X Y Z b) =
      Sum.elim (Sum.elim X.sign Y.sign) Z.sign b := by
  cases b with
  | inl b =>
    change (T.tensorObj (T.tensorObj X Y) Z).sign
      (T.tensorPortEquiv (T.tensorObj X Y) Z (.inl (T.tensorPortEquiv X Y b))) = _
    rw [T.tensorPort_sign]
    exact T.tensorPort_sign X Y b
  | inr b =>
    exact T.tensorPort_sign (T.tensorObj X Y) Z (.inr b)

theorem rightTriple_sign (X Y Z : SignedInterface B)
    (b : X.Port ⊕ (Y.Port ⊕ Z.Port)) :
    (T.tensorObj X (T.tensorObj Y Z)).sign (T.rightTriple X Y Z b) =
      Sum.elim X.sign (Sum.elim Y.sign Z.sign) b := by
  cases b with
  | inl b => exact T.tensorPort_sign X (T.tensorObj Y Z) (.inl b)
  | inr b =>
    change (T.tensorObj X (T.tensorObj Y Z)).sign
      (T.tensorPortEquiv X (T.tensorObj Y Z) (.inr (T.tensorPortEquiv Y Z b))) = _
    rw [T.tensorPort_sign]
    exact T.tensorPort_sign Y Z b

/-- The associator is induced by the ordinary reassociation of a
three-way disjoint sum. No strict equality of encoded objects is
required. -/
noncomputable def associatorPorts (X Y Z : SignedInterface B) :
    PortIso (T.tensorObj (T.tensorObj X Y) Z) (T.tensorObj X (T.tensorObj Y Z)) where
  equiv := (T.leftTriple X Y Z).symm.trans
    ((Equiv.sumAssoc X.Port Y.Port Z.Port).trans (T.rightTriple X Y Z))
  sign_eq := by
    intro b
    obtain ⟨c, rfl⟩ := (T.leftTriple X Y Z).surjective b
    change (T.tensorObj X (T.tensorObj Y Z)).sign
      (T.rightTriple X Y Z (Equiv.sumAssoc X.Port Y.Port Z.Port
        ((T.leftTriple X Y Z).symm (T.leftTriple X Y Z c)))) = _
    rw [Equiv.symm_apply_apply, T.rightTriple_sign, T.leftTriple_sign]
    rcases c with (a | b) | c <;> rfl

/-- Swapping the two sum components supplies the symmetry. -/
noncomputable def symmetryPorts (X Y : SignedInterface B) :
    PortIso (T.tensorObj X Y) (T.tensorObj Y X) where
  equiv := (T.tensorPortEquiv X Y).symm.trans
    ((Equiv.sumComm X.Port Y.Port).trans (T.tensorPortEquiv Y X))
  sign_eq := by
    intro b
    obtain ⟨c, rfl⟩ := (T.tensorPortEquiv X Y).surjective b
    change (T.tensorObj Y X).sign (T.tensorPortEquiv Y X
      (Equiv.sumComm X.Port Y.Port
        ((T.tensorPortEquiv X Y).symm (T.tensorPortEquiv X Y c)))) = _
    rw [Equiv.symm_apply_apply, T.tensorPort_sign, T.tensorPort_sign]
    cases c <;> rfl

omit [DecidableEq B] in
private theorem emptyPortElim (b : (SignedInterface.empty : SignedInterface B).Port) : False :=
  Finset.notMem_empty _ b.2

private def leftEmptyEquiv (X : SignedInterface B) :
    (SignedInterface.empty : SignedInterface B).Port ⊕ X.Port ≃ X.Port where
  toFun := Sum.elim (fun b => (emptyPortElim b).elim) id
  invFun := Sum.inr
  left_inv := by
    intro b
    cases b with
    | inl b => exact (emptyPortElim b).elim
    | inr b => rfl
  right_inv _ := rfl

private def rightEmptyEquiv (X : SignedInterface B) :
    X.Port ⊕ (SignedInterface.empty : SignedInterface B).Port ≃ X.Port where
  toFun := Sum.elim id (fun b => (emptyPortElim b).elim)
  invFun := Sum.inl
  left_inv := by
    intro b
    cases b with
    | inl b => rfl
    | inr b => exact (emptyPortElim b).elim
  right_inv _ := rfl

/-- Empty signed interface is the tensor unit. -/
noncomputable def leftUnitorPorts (X : SignedInterface B) :
    PortIso (T.tensorObj SignedInterface.empty X) X where
  equiv := (T.tensorPortEquiv SignedInterface.empty X).symm.trans (leftEmptyEquiv X)
  sign_eq := by
    intro b
    obtain ⟨c, rfl⟩ := (T.tensorPortEquiv SignedInterface.empty X).surjective b
    change X.sign (leftEmptyEquiv X ((T.tensorPortEquiv SignedInterface.empty X).symm
      (T.tensorPortEquiv SignedInterface.empty X c))) = _
    rw [Equiv.symm_apply_apply, T.tensorPort_sign]
    cases c with
    | inl c => exact (emptyPortElim c).elim
    | inr c => rfl

noncomputable def rightUnitorPorts (X : SignedInterface B) :
    PortIso (T.tensorObj X SignedInterface.empty) X where
  equiv := (T.tensorPortEquiv X SignedInterface.empty).symm.trans (rightEmptyEquiv X)
  sign_eq := by
    intro b
    obtain ⟨c, rfl⟩ := (T.tensorPortEquiv X SignedInterface.empty).surjective b
    change X.sign (rightEmptyEquiv X ((T.tensorPortEquiv X SignedInterface.empty).symm
      (T.tensorPortEquiv X SignedInterface.empty c))) = _
    rw [Equiv.symm_apply_apply, T.tensorPort_sign]
    cases c with
    | inl c => rfl
    | inr c => exact (emptyPortElim c).elim


/-- Reassociation acts by the three ordinary coproduct injections.
State the equations in terms of the actual encoded port subtypes. -/
theorem associatorPorts_leftTriple (X Y Z : SignedInterface B)
    (b : (X.Port ⊕ Y.Port) ⊕ Z.Port) :
    (T.associatorPorts X Y Z).equiv (T.leftTriple X Y Z b) =
      T.rightTriple X Y Z (Equiv.sumAssoc X.Port Y.Port Z.Port b) := by
  change T.rightTriple X Y Z (Equiv.sumAssoc X.Port Y.Port Z.Port
    ((T.leftTriple X Y Z).symm (T.leftTriple X Y Z b))) = _
  rw [Equiv.symm_apply_apply]

theorem symmetryPorts_inl (X Y : SignedInterface B) (b : X.Port) :
    (T.symmetryPorts X Y).equiv (T.tensorPortEquiv X Y (.inl b)) =
      T.tensorPortEquiv Y X (.inr b) := by
  change T.tensorPortEquiv Y X (Equiv.sumComm X.Port Y.Port
    ((T.tensorPortEquiv X Y).symm (T.tensorPortEquiv X Y (.inl b)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem symmetryPorts_inr (X Y : SignedInterface B) (b : Y.Port) :
    (T.symmetryPorts X Y).equiv (T.tensorPortEquiv X Y (.inr b)) =
      T.tensorPortEquiv Y X (.inl b) := by
  change T.tensorPortEquiv Y X (Equiv.sumComm X.Port Y.Port
    ((T.tensorPortEquiv X Y).symm (T.tensorPortEquiv X Y (.inr b)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem leftUnitorPorts_inr (X : SignedInterface B) (b : X.Port) :
    (T.leftUnitorPorts X).equiv (T.tensorPortEquiv SignedInterface.empty X (.inr b)) = b := by
  change leftEmptyEquiv X ((T.tensorPortEquiv SignedInterface.empty X).symm
    (T.tensorPortEquiv SignedInterface.empty X (.inr b))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem rightUnitorPorts_inl (X : SignedInterface B) (b : X.Port) :
    (T.rightUnitorPorts X).equiv (T.tensorPortEquiv X SignedInterface.empty (.inl b)) = b := by
  change rightEmptyEquiv X ((T.tensorPortEquiv X SignedInterface.empty).symm
    (T.tensorPortEquiv X SignedInterface.empty (.inl b))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- At the port-map level, the symmetry is involutive. The
structural composition law lifts it to weighted programmes. -/
theorem symmetryPorts_involutive (X Y : SignedInterface B) :
    (T.symmetryPorts X Y).trans (T.symmetryPorts Y X) =
      PortIso.refl (T.tensorObj X Y) := by
  apply PortIso.ext_equiv
  intro b
  obtain ⟨c, rfl⟩ := (T.tensorPortEquiv X Y).surjective b
  change (T.symmetryPorts Y X).equiv
    ((T.symmetryPorts X Y).equiv (T.tensorPortEquiv X Y c)) = _
  cases c with
  | inl c => rw [T.symmetryPorts_inl, T.symmetryPorts_inr]; rfl
  | inr c => rw [T.symmetryPorts_inr, T.symmetryPorts_inl]; rfl

theorem symmetry_arrow_involutive (X Y : SignedInterface B) :
    Tagged.compose (T.symmetryPorts X Y).arrow (T.symmetryPorts Y X).arrow =
      Tagged.identity (T.tensorObj X Y) := by
  rw [PortIso.arrow_trans, T.symmetryPorts_involutive, PortIso.refl_arrow]



omit [DecidableEq B] in
/-- The embedded structural family is the original indexed family
with just its literal heads embedded. The source indices and unit
weights are unchanged. -/
theorem _root_.Contraction.SeriesAtOne.PortIso.embedded_series
    {X Y : SignedInterface B} (e : PortIso X Y) (g : B ↪ B) (i j : ℕ) :
    embeddedSeries (liftPortEmbedding g) (e.series i j) =
      present (portClause (liftPortEmbedding g) ∘ e.clause i j) (fun _ => 1) := by
  classical
  let U := (X.tagged i).ports ∪ (Y.tagged j).ports
  obtain ⟨p,hp,he⟩ := embeddedSeries_eq_portSeries (liftPortEmbedding g)
    (e.series i j) U (arrow_finite_heads (e.program i j) U
      Finset.subset_union_left Finset.subset_union_right)
  rw [he]
  unfold PortIso.series
  rw [← present_port]
  congr 1
  funext b
  apply portClause_congr
  intro a ha
  apply hp
  rcases e.clause_bound i j b a ha with hx | hy
  · exact Finset.mem_union.2 (Or.inl (SignedInterface.dual_allows_mem hx))
  · exact Finset.mem_union.2 (Or.inr (SignedInterface.allows_mem hy))

/-- Tensoring structural wires is exactly the wire family of the
tensor port bijection. Reindex by the original disjoint sum, with
no need to choose or compare ambient permutation extensions. -/
theorem tensorPortIso_series {X Y Z W : SignedInterface B}
    (e : PortIso X Y) (f : PortIso Z W) (i j : ℕ) :
    (T.tensorPortIso e f).series i j =
      embeddedSeries (liftPortEmbedding T.left) (e.series i j) +
      embeddedSeries (liftPortEmbedding T.right) (f.series i j) := by
  rw [e.embedded_series, f.embedded_series]
  let d := T.tensorPortEquiv X Z
  let P : X.Port ⊕ Z.Port → Clause (ℕ × B) :=
    Sum.elim (portClause (liftPortEmbedding T.left) ∘ e.clause i j)
      (portClause (liftPortEmbedding T.right) ∘ f.clause i j)
  have hcl (b : X.Port ⊕ Z.Port) :
      (T.tensorPortIso e f).clause i j (d b) = P b := by
    cases b with
    | inl b =>
      change (T.tensorPortIso e f).clause i j (T.tensorPortEquiv X Z (.inl b)) =
        portClause (liftPortEmbedding T.left) (e.clause i j b)
      unfold PortIso.clause
      rw [T.tensorPortIso_inl, T.tensorPort_sign]
      rfl
    | inr b =>
      change (T.tensorPortIso e f).clause i j (T.tensorPortEquiv X Z (.inr b)) =
        portClause (liftPortEmbedding T.right) (f.clause i j b)
      unfold PortIso.clause
      rw [T.tensorPortIso_inr, T.tensorPort_sign]
      rfl
  have hpres : (T.tensorPortIso e f).series i j = present P (fun _ => 1) := by
    funext C
    let E : {b : X.Port ⊕ Z.Port // Configuration.mk (P b) = C} ≃
        {b : (T.tensorObj X Z).Port //
          Configuration.mk ((T.tensorPortIso e f).clause i j b) = C} :=
      d.subtypeEquiv (fun b => by rw [hcl b])
    exact (E.tsum_eq (fun _ => (1 : ENNReal))).symm
  rw [hpres]
  have hw : (fun (_ : X.Port ⊕ Z.Port) => (1 : ENNReal)) =
      Sum.elim (fun _ => 1) (fun _ => 1) := by
    funext b
    cases b <;> rfl
  rw [hw]
  unfold P
  rw [present_sum]

theorem tensorPortIso_arrow {X Y Z W : SignedInterface B}
    (e : PortIso X Y) (f : PortIso Z W) :
    (T.tensorPortIso e f).arrow = T.tensorArrow e.arrow f.arrow := by
  apply Subtype.ext
  exact T.tensorPortIso_series e f 0 1



/-- Explicit three leaf-inclusion equations for reassociation. -/
theorem associatorPorts_inll (X Y Z : SignedInterface B) (b : X.Port) :
    (T.associatorPorts X Y Z).equiv
      (T.tensorPortEquiv (T.tensorObj X Y) Z (.inl (T.tensorPortEquiv X Y (.inl b)))) =
    T.tensorPortEquiv X (T.tensorObj Y Z) (.inl b) :=
  T.associatorPorts_leftTriple X Y Z (.inl (.inl b))

theorem associatorPorts_inlr (X Y Z : SignedInterface B) (b : Y.Port) :
    (T.associatorPorts X Y Z).equiv
      (T.tensorPortEquiv (T.tensorObj X Y) Z (.inl (T.tensorPortEquiv X Y (.inr b)))) =
    T.tensorPortEquiv X (T.tensorObj Y Z) (.inr (T.tensorPortEquiv Y Z (.inl b))) :=
  T.associatorPorts_leftTriple X Y Z (.inl (.inr b))

theorem associatorPorts_inr (X Y Z : SignedInterface B) (b : Z.Port) :
    (T.associatorPorts X Y Z).equiv
      (T.tensorPortEquiv (T.tensorObj X Y) Z (.inr b)) =
    T.tensorPortEquiv X (T.tensorObj Y Z) (.inr (T.tensorPortEquiv Y Z (.inr b))) :=
  T.associatorPorts_leftTriple X Y Z (.inr b)

/-- The triangle holds as an equality of actual finite signed port
maps, prior to interpreting those maps as programmes. -/
theorem trianglePorts (X Y : SignedInterface B) :
    (T.associatorPorts X SignedInterface.empty Y).trans
      (T.tensorPortIso (PortIso.refl X) (T.leftUnitorPorts Y)) =
    T.tensorPortIso (T.rightUnitorPorts X) (PortIso.refl Y) := by
  apply PortIso.ext_equiv
  intro b
  obtain ⟨c,rfl⟩ := (T.tensorPortEquiv (T.tensorObj X SignedInterface.empty) Y).surjective b
  cases c with
  | inl c =>
    obtain ⟨d,rfl⟩ := (T.tensorPortEquiv X SignedInterface.empty).surjective c
    cases d with
    | inl d =>
      change (T.tensorPortIso (PortIso.refl X) (T.leftUnitorPorts Y)).equiv
        ((T.associatorPorts X SignedInterface.empty Y).equiv
          (T.tensorPortEquiv (T.tensorObj X SignedInterface.empty) Y
            (.inl (T.tensorPortEquiv X SignedInterface.empty (.inl d))))) = _
      rw [T.associatorPorts_inll, T.tensorPortIso_inl, T.tensorPortIso_inl,
        T.rightUnitorPorts_inl]
      rfl
    | inr d => exact (emptyPortElim d).elim
  | inr c =>
    change (T.tensorPortIso (PortIso.refl X) (T.leftUnitorPorts Y)).equiv
      ((T.associatorPorts X SignedInterface.empty Y).equiv
        (T.tensorPortEquiv (T.tensorObj X SignedInterface.empty) Y (.inr c))) = _
    rw [T.associatorPorts_inr, T.tensorPortIso_inr, T.tensorPortIso_inr,
      T.leftUnitorPorts_inr]
    rfl

theorem triangle_arrow (X Y : SignedInterface B) :
    Tagged.compose (T.associatorPorts X SignedInterface.empty Y).arrow
      (T.tensorArrow (Tagged.identity X) (T.leftUnitorPorts Y).arrow) =
    T.tensorArrow (T.rightUnitorPorts X).arrow (Tagged.identity Y) := by
  rw [← PortIso.refl_arrow X, ← PortIso.refl_arrow Y,
    ← T.tensorPortIso_arrow, ← T.tensorPortIso_arrow, PortIso.arrow_trans, T.trianglePorts]



section Coherence
attribute [local simp] tensorPortIso_inl tensorPortIso_inr
  associatorPorts_inll associatorPorts_inlr associatorPorts_inr
  symmetryPorts_inl symmetryPorts_inr

/-- Pentagon at the level of finite signed port maps. Each path
sends each of the four original port families to the same nested
inclusion, with the same sign. -/
theorem pentagonPorts (A C D E : SignedInterface B) :
    ((T.tensorPortIso (T.associatorPorts A C D) (PortIso.refl E)).trans
      (T.associatorPorts A (T.tensorObj C D) E)).trans
      (T.tensorPortIso (PortIso.refl A) (T.associatorPorts C D E)) =
    (T.associatorPorts (T.tensorObj A C) D E).trans
      (T.associatorPorts A C (T.tensorObj D E)) := by
  apply PortIso.ext_equiv
  intro b
  obtain ⟨c, rfl⟩ :=
    (T.tensorPortEquiv (T.tensorObj (T.tensorObj A C) D) E).surjective b
  cases c with
  | inl c =>
    obtain ⟨d, rfl⟩ := (T.tensorPortEquiv (T.tensorObj A C) D).surjective c
    cases d with
    | inl d =>
      obtain ⟨e, rfl⟩ := (T.tensorPortEquiv A C).surjective d
      cases e with
      | inl e =>
        simp [PortIso.trans, PortIso.refl]
      | inr e =>
        simp [PortIso.trans, PortIso.refl]
    | inr d =>
      simp [PortIso.trans, PortIso.refl]
  | inr c =>
    simp [PortIso.trans, PortIso.refl]

/-- The weighted programme pentagon follows from the port-map
pentagon by structural composition and tensor compatibility. -/
theorem pentagon_arrow (A C D E : SignedInterface B) :
    Tagged.compose
      (Tagged.compose
        (T.tensorArrow (T.associatorPorts A C D).arrow (Tagged.identity E))
        (T.associatorPorts A (T.tensorObj C D) E).arrow)
      (T.tensorArrow (Tagged.identity A) (T.associatorPorts C D E).arrow) =
    Tagged.compose (T.associatorPorts (T.tensorObj A C) D E).arrow
      (T.associatorPorts A C (T.tensorObj D E)).arrow := by
  rw [← PortIso.refl_arrow E, ← PortIso.refl_arrow A,
    ← T.tensorPortIso_arrow, ← T.tensorPortIso_arrow,
    PortIso.arrow_trans, PortIso.arrow_trans, PortIso.arrow_trans,
    T.pentagonPorts]

/-- Forward hexagon, expressed with only forward associators.
Both paths from (A⊗C)⊗D to C⊗(D⊗A) permute the leaves in
the order C,D,A. -/
theorem hexagonPorts (A C D : SignedInterface B) :
    ((T.associatorPorts A C D).trans
      (T.symmetryPorts A (T.tensorObj C D))).trans
      (T.associatorPorts C D A) =
    ((T.tensorPortIso (T.symmetryPorts A C) (PortIso.refl D)).trans
      (T.associatorPorts C A D)).trans
      (T.tensorPortIso (PortIso.refl C) (T.symmetryPorts A D)) := by
  apply PortIso.ext_equiv
  intro b
  obtain ⟨c, rfl⟩ := (T.tensorPortEquiv (T.tensorObj A C) D).surjective b
  cases c with
  | inl c =>
    obtain ⟨d, rfl⟩ := (T.tensorPortEquiv A C).surjective c
    cases d with
    | inl d =>
      simp [PortIso.trans, PortIso.refl]
    | inr d =>
      simp [PortIso.trans, PortIso.refl]
  | inr c =>
    simp [PortIso.trans, PortIso.refl]

theorem hexagon_arrow (A C D : SignedInterface B) :
    Tagged.compose
      (Tagged.compose (T.associatorPorts A C D).arrow
        (T.symmetryPorts A (T.tensorObj C D)).arrow)
      (T.associatorPorts C D A).arrow =
    Tagged.compose
      (Tagged.compose (T.tensorArrow (T.symmetryPorts A C).arrow (Tagged.identity D))
        (T.associatorPorts C A D).arrow)
      (T.tensorArrow (Tagged.identity C) (T.symmetryPorts A D).arrow) := by
  rw [← PortIso.refl_arrow D, ← PortIso.refl_arrow C,
    ← T.tensorPortIso_arrow, ← T.tensorPortIso_arrow,
    PortIso.arrow_trans, PortIso.arrow_trans, PortIso.arrow_trans, PortIso.arrow_trans,
    T.hexagonPorts]



/-- Inverse reassociation on each of the three constituent ports. -/
theorem associatorPorts_symm_inl (X Y Z : SignedInterface B) (b : X.Port) :
    (T.associatorPorts X Y Z).symm.equiv
      (T.tensorPortEquiv X (T.tensorObj Y Z) (.inl b)) =
    T.tensorPortEquiv (T.tensorObj X Y) Z (.inl (T.tensorPortEquiv X Y (.inl b))) := by
  apply (T.associatorPorts X Y Z).equiv.injective
  exact ((T.associatorPorts X Y Z).equiv.apply_symm_apply _).trans
    (T.associatorPorts_inll X Y Z b).symm

theorem associatorPorts_symm_inrl (X Y Z : SignedInterface B) (b : Y.Port) :
    (T.associatorPorts X Y Z).symm.equiv
      (T.tensorPortEquiv X (T.tensorObj Y Z) (.inr (T.tensorPortEquiv Y Z (.inl b)))) =
    T.tensorPortEquiv (T.tensorObj X Y) Z (.inl (T.tensorPortEquiv X Y (.inr b))) := by
  apply (T.associatorPorts X Y Z).equiv.injective
  exact ((T.associatorPorts X Y Z).equiv.apply_symm_apply _).trans
    (T.associatorPorts_inlr X Y Z b).symm

theorem associatorPorts_symm_inrr (X Y Z : SignedInterface B) (b : Z.Port) :
    (T.associatorPorts X Y Z).symm.equiv
      (T.tensorPortEquiv X (T.tensorObj Y Z) (.inr (T.tensorPortEquiv Y Z (.inr b)))) =
    T.tensorPortEquiv (T.tensorObj X Y) Z (.inr b) := by
  apply (T.associatorPorts X Y Z).equiv.injective
  exact ((T.associatorPorts X Y Z).equiv.apply_symm_apply _).trans
    (T.associatorPorts_inr X Y Z b).symm

attribute [local simp] associatorPorts_symm_inl associatorPorts_symm_inrl
  associatorPorts_symm_inrr

/-- The opposite hexagon transports A,B,C to C,A,B, from
A⊗(B⊗C) to (C⊗A)⊗B, using inverse associators. -/
theorem hexagonReversePorts (A C D : SignedInterface B) :
    (((T.associatorPorts A C D).symm).trans
      (T.symmetryPorts (T.tensorObj A C) D)).trans
      (T.associatorPorts D A C).symm =
    ((T.tensorPortIso (PortIso.refl A) (T.symmetryPorts C D)).trans
      (T.associatorPorts A D C).symm).trans
      (T.tensorPortIso (T.symmetryPorts A D) (PortIso.refl C)) := by
  apply PortIso.ext_equiv
  intro b
  obtain ⟨c,rfl⟩ := (T.tensorPortEquiv A (T.tensorObj C D)).surjective b
  cases c with
  | inl c => simp [PortIso.trans, PortIso.refl]
  | inr c =>
    obtain ⟨d,rfl⟩ := (T.tensorPortEquiv C D).surjective c
    cases d <;> simp [PortIso.trans, PortIso.refl]

theorem hexagonReverse_arrow (A C D : SignedInterface B) :
    Tagged.compose
      (Tagged.compose (T.associatorPorts A C D).symm.arrow
        (T.symmetryPorts (T.tensorObj A C) D).arrow)
      (T.associatorPorts D A C).symm.arrow =
    Tagged.compose
      (Tagged.compose (T.tensorArrow (Tagged.identity A) (T.symmetryPorts C D).arrow)
        (T.associatorPorts A D C).symm.arrow)
      (T.tensorArrow (T.symmetryPorts A D).arrow (Tagged.identity C)) := by
  rw [← PortIso.refl_arrow A, ← PortIso.refl_arrow C,
    ← T.tensorPortIso_arrow, ← T.tensorPortIso_arrow,
    PortIso.arrow_trans, PortIso.arrow_trans, PortIso.arrow_trans, PortIso.arrow_trans,
    T.hexagonReversePorts]


end Coherence

open CategoryTheory

noncomputable def associatorIso (X Y Z : Prog B) :
    CategoryTheory.Iso (C := Prog B) (T.tensorObj (T.tensorObj X Y) Z) (T.tensorObj X (T.tensorObj Y Z)) :=
  (T.associatorPorts X Y Z).toIso

noncomputable def symmetryIso (X Y : Prog B) :
    CategoryTheory.Iso (C := Prog B) (T.tensorObj X Y) (T.tensorObj Y X) :=
  (T.symmetryPorts X Y).toIso

noncomputable def leftUnitorIso (X : Prog B) :
    CategoryTheory.Iso (C := Prog B) (T.tensorObj SignedInterface.empty X) X :=
  (T.leftUnitorPorts X).toIso

noncomputable def rightUnitorIso (X : Prog B) :
    CategoryTheory.Iso (C := Prog B) (T.tensorObj X SignedInterface.empty) X :=
  (T.rightUnitorPorts X).toIso

end TensorPorts
end SeriesAtOne
end Contraction
