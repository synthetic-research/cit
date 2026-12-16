import TranscendentalSyntaxMathlib.Lists.Families.ExponentialFormula
import Mathlib.Data.Finite.Perm

/-!
# Orbits

The contraction paper at a38b294d, Section 6, Lemma 6.7 (orbits): permuting the instances of
each index acts on the interactions with a given set of instances; the orbits are the
isomorphism classes, the stabiliser of an interaction is its automorphism group, and so
`(1/m!) ∑_{V_Γ = V_m} φ(Γ) = ∑_{[Γ]} φ(Γ)/|Aut Γ|`.

This module proves it in sequence form, for the instances `(σ t, t)` of a sequence `σ` of `N`
indices (Lemma 6.6 in `TranscendentalSyntaxMathlib.Lists.Families.Copies`). A *labelled interaction* (`Labelled`) is a sequence
with links; the symmetric group on `N` positions acts on them by
`π • (σ, M) = (σ ∘ π⁻¹, π M)`, moving the instance `(σ t, t)` to `(σ t, π t)`. Two labelled
interactions are isomorphic exactly when they lie in one orbit (`classOf_eq_iff`), and the
stabiliser of one is in bijection with its automorphisms (`card_stabilizer`), so by Mathlib's
orbit–stabiliser theorem each isomorphism class with `N` instances meets `N!/|Aut Γ|` labelled
interactions (`card_fibre_mul_autCard`). Summing over `N ≤ d` gives the coefficients of the
weighted execution as labelled sums (`coeff_weightedExecution`).

Before that, isomorphisms are read as relabellings of instances (`Iso.extend`, `Iso.ofMap`), so
that isomorphic interactions have the same number of instances, degree, weight, connectedness,
closed solvable matchings, residual and number of automorphisms (the remark after
Definition 6.2).
-/

namespace Contraction

open TranscendentalSyntax Configuration PowerSeries
open MonoidAlgebra (single)

universe u v

variable {k : Type*} {Symbol : Type u} {I : Type v} {P : Family k Symbol I} {A : Set Symbol}

namespace Interaction

/-! ## Isomorphisms as relabellings -/

section Relabelling

variable [DecidableEq I] {Γ Γ' : Interaction P A}

/-- The isomorphism given by a relabelling of instances that carries instances and links. -/
noncomputable def Iso.ofMap (α : I × ℕ → I × ℕ) (hα : Set.InjOn α Γ.instances)
    (hidx : ∀ v ∈ Γ.instances, (α v).1 = v.1) (hV : Γ.instances.image α = Γ'.instances)
    (hM : imagePairs (liftOcc α) Γ.links = Γ'.links) : Iso Γ Γ' where
  toEquiv := Equiv.ofBijective (fun v => ⟨α v, by rw [← hV]; exact Finset.mem_image_of_mem α v.2⟩)
    ⟨fun v w h => Subtype.ext (hα v.2 w.2 (congrArg Subtype.val h)), fun v' => by
      obtain ⟨v, hv, h⟩ := Finset.mem_image.1 (show (v' : I × ℕ) ∈ Γ.instances.image α by
        rw [hV]; exact v'.2)
      exact ⟨⟨v, hv⟩, Subtype.ext h⟩⟩
  index_eq v := hidx v v.2
  links_iff v w p q := by
    show (((v : I × ℕ), p), ((w : I × ℕ), q)) ∈ Γ.links ↔ ((α v, p), (α w, q)) ∈ Γ'.links
    rw [← hM, mem_imagePairs]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨Q, hQ, hQ'⟩
      have h₁ := Γ.mem_instances Q hQ
      simp only [liftOcc, Prod.mk.injEq] at hQ'
      obtain ⟨⟨h₁₁, h₁₂⟩, h₂₁, h₂₂⟩ := hQ'
      have e₁ := hα h₁.1 v.2 h₁₁
      have e₂ := hα h₁.2 w.2 h₂₁
      have : Q = (((v : I × ℕ), p), ((w : I × ℕ), q)) :=
        Prod.ext (Prod.ext e₁ h₁₂) (Prod.ext e₂ h₂₂)
      rwa [this] at hQ

/-- An isomorphism, extended to all instances by the identity. -/
noncomputable def Iso.extend (f : Iso Γ Γ') (v : I × ℕ) : I × ℕ :=
  if h : v ∈ Γ.instances then (f.toEquiv ⟨v, h⟩ : I × ℕ) else v

theorem Iso.extend_of_mem (f : Iso Γ Γ') {v : I × ℕ} (h : v ∈ Γ.instances) :
    f.extend v = f.toEquiv ⟨v, h⟩ := by
  simp only [Iso.extend, h, ↓reduceDIte]

theorem Iso.injOn_extend (f : Iso Γ Γ') : Set.InjOn f.extend Γ.instances := by
  intro v hv w hw h
  rw [f.extend_of_mem hv, f.extend_of_mem hw] at h
  exact congrArg Subtype.val (f.toEquiv.injective (Subtype.ext h))

theorem Iso.extend_fst (f : Iso Γ Γ') : ∀ v ∈ Γ.instances, (f.extend v).1 = v.1 := fun v hv => by
  rw [f.extend_of_mem hv]
  exact f.index_eq ⟨v, hv⟩

theorem Iso.image_extend (f : Iso Γ Γ') : Γ.instances.image f.extend = Γ'.instances := by
  ext v'
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [f.extend_of_mem hv]
    exact (f.toEquiv ⟨v, hv⟩).2
  · intro hv'
    refine ⟨f.toEquiv.symm ⟨v', hv'⟩, (f.toEquiv.symm ⟨v', hv'⟩).2, ?_⟩
    rw [f.extend_of_mem (f.toEquiv.symm ⟨v', hv'⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]

theorem Iso.links_eq (f : Iso Γ Γ') : imagePairs (liftOcc f.extend) Γ.links = Γ'.links := by
  ext Q'
  rw [mem_imagePairs]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    have h := Γ.mem_instances Q hQ
    have := (f.links_iff ⟨Q.1.1, h.1⟩ ⟨Q.2.1, h.2⟩ Q.1.2 Q.2.2).1 hQ
    simp only [liftOcc, f.extend_of_mem h.1, f.extend_of_mem h.2]
    exact this
  · intro hQ'
    have h := Γ'.mem_instances Q' hQ'
    have hv := f.toEquiv.apply_symm_apply ⟨Q'.1.1, h.1⟩
    have hw := f.toEquiv.apply_symm_apply ⟨Q'.2.1, h.2⟩
    have := (f.links_iff (f.toEquiv.symm ⟨Q'.1.1, h.1⟩) (f.toEquiv.symm ⟨Q'.2.1, h.2⟩)
      Q'.1.2 Q'.2.2).2 (by rw [hv, hw]; exact hQ')
    refine ⟨_, this, ?_⟩
    simp only [liftOcc, f.extend_of_mem (f.toEquiv.symm _).2, Subtype.coe_eta, hv, hw]

omit [DecidableEq I] in
theorem Iso.card_instances (f : Iso Γ Γ') : Γ'.instances.card = Γ.instances.card := by
  classical
  rw [← f.image_extend, Finset.card_image_of_injOn f.injOn_extend]

omit [DecidableEq I] in
theorem Iso.degree_eq (f : Iso Γ Γ') : Γ'.degree = Γ.degree := by
  classical
  rw [degree, degree, ← f.image_extend]
  exact degreeOf_image f.injOn_extend f.extend_fst

omit [DecidableEq I] in
theorem Iso.weight_eq [CommMonoid k] (f : Iso Γ Γ') : Γ'.weight = Γ.weight := by
  classical
  rw [weight, weight, ← f.image_extend]
  exact weightOf_image f.injOn_extend f.extend_fst

omit [DecidableEq I] in
theorem Iso.connected_iff (f : Iso Γ Γ') : Γ'.Connected ↔ Γ.Connected := by
  classical
  rw [Connected, Connected, ← f.image_extend, ← f.links_eq]
  exact isConnected_imagePairs f.injOn_extend Γ.mem_instances

theorem mem_closedMatchings_iff (Γ : Interaction P A) :
    Γ.links ∈ P.closedMatchings A Γ.instances ↔ Γ.Solvable ∧ Γ.Closed := by
  rw [Family.closedMatchings, mem_closedMatchingsOn]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨Γ.pairsIn, Γ.isMatching, h.1, h.2⟩⟩

theorem Iso.mem_closedMatchings (f : Iso Γ Γ') (h : Γ.links ∈ P.closedMatchings A Γ.instances) :
    Γ'.links ∈ P.closedMatchings A Γ'.instances := by
  rw [← f.image_extend, ← f.links_eq]
  exact mem_closedMatchings_image A f.injOn_extend f.extend_fst h

theorem Iso.residual_eq (f : Iso Γ Γ') (h : Γ.links ∈ P.closedMatchings A Γ.instances) :
    Γ'.residual = Γ.residual := by
  rw [residual, residual, ← f.image_extend, ← f.links_eq]
  exact residualOn_image A f.injOn_extend f.extend_fst h

end Relabelling

/-- Conjugating by an isomorphism. -/
def Iso.conj {Γ Γ' : Interaction P A} (f : Iso Γ Γ') : Iso Γ Γ ≃ Iso Γ' Γ' where
  toFun g := f.symm.trans (g.trans f)
  invFun g := f.trans (g.trans f.symm)
  left_inv g := Iso.ext (Equiv.ext fun v => by simp [Iso.trans, Iso.symm])
  right_inv g := Iso.ext (Equiv.ext fun v => by simp [Iso.trans, Iso.symm])

theorem Iso.autCard_eq {Γ Γ' : Interaction P A} (f : Iso Γ Γ') : Γ'.autCard = Γ.autCard :=
  (Nat.card_congr f.conj).symm

theorem autCard_pos (Γ : Interaction P A) : 0 < Γ.autCard := by
  have : Nonempty (Iso Γ Γ) := ⟨Iso.refl Γ⟩
  exact Nat.card_pos

end Interaction

/-! ## Labelled interactions -/

/-- A *labelled interaction* with `N` instances: a sequence `σ` of indices, labelling the
instances `(σ t, t)`, with links. -/
structure Labelled (I : Type v) (N : ℕ) where
  /-- The indices of the instances. -/
  seq : Fin N → I
  /-- The links. -/
  links : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))

namespace Labelled

variable {N : ℕ}

theorem ext' {x y : Labelled I N} (h₁ : x.seq = y.seq) (h₂ : x.links = y.links) : x = y := by
  cases x
  cases y
  cases h₁
  cases h₂
  rfl

theorem liftFin_one : liftFin (⇑(1 : Equiv.Perm (Fin N))) = (id : I × ℕ → I × ℕ) := by
  funext v
  simp only [liftFin, Equiv.Perm.coe_one, id_eq]
  split_ifs <;> rfl

theorem liftFin_mul (π₁ π₂ : Equiv.Perm (Fin N)) :
    liftFin (⇑(π₁ * π₂)) = (liftFin ⇑π₁ ∘ liftFin ⇑π₂ : I × ℕ → I × ℕ) := by
  funext v
  by_cases h : v.2 < N
  · simp [liftFin, h]
  · simp [liftFin, h]

theorem image_liftFin_perm [DecidableEq I] (π : Equiv.Perm (Fin N)) (σ : Fin N → I) :
    (instancesOf σ).image (liftFin ⇑π) = instancesOf (σ ∘ ⇑π.symm) := by
  have h := image_liftFin π.toEmbedding (σ ∘ ⇑π.symm)
  have h₁ : (σ ∘ ⇑π.symm) ∘ ⇑π.toEmbedding = σ := by
    funext t
    simp
  rw [h₁, Finset.map_univ_equiv] at h
  exact h

variable [DecidableEq I]

theorem imagePairs_liftOcc_id (M : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))) :
    imagePairs (liftOcc (id : I × ℕ → I × ℕ)) M = M := by
  simp [imagePairs, liftOcc]

theorem imagePairs_liftOcc_comp (f g : I × ℕ → I × ℕ)
    (M : Finset (((I × ℕ) × ℕ) × ((I × ℕ) × ℕ))) :
    imagePairs (liftOcc (f ∘ g)) M = imagePairs (liftOcc f) (imagePairs (liftOcc g) M) := by
  simp only [imagePairs, Finset.image_image]
  rfl

instance : SMul (Equiv.Perm (Fin N)) (Labelled I N) where
  smul π x := ⟨x.seq ∘ ⇑π.symm, imagePairs (liftOcc (liftFin ⇑π)) x.links⟩

theorem smul_seq (π : Equiv.Perm (Fin N)) (x : Labelled I N) : (π • x).seq = x.seq ∘ ⇑π.symm :=
  rfl

theorem smul_links (π : Equiv.Perm (Fin N)) (x : Labelled I N) :
    (π • x).links = imagePairs (liftOcc (liftFin ⇑π)) x.links := rfl

/-- The symmetric group on the positions acts on labelled interactions, moving the instance
`(σ t, t)` to `(σ t, π t)`. -/
instance : MulAction (Equiv.Perm (Fin N)) (Labelled I N) where
  one_smul x := ext' (by funext t; rfl) (by rw [smul_links, liftFin_one,
    imagePairs_liftOcc_id])
  mul_smul π₁ π₂ x := ext' (by funext t; simp [smul_seq, Equiv.Perm.mul_def]) (by
    rw [smul_links, smul_links, smul_links, liftFin_mul, imagePairs_liftOcc_comp])

variable (P A)

/-- The interaction of a labelled interaction whose links are a closed solvable matching. -/
def toInteraction (x : Labelled I N) (h : x.links ∈ P.closedMatchings A (instancesOf x.seq)) :
    Interaction P A where
  instances := instancesOf x.seq
  links := x.links
  isMatching := (mem_closedMatchingsOn.1 h).2.1
  mem_instances := instances_mem_of_mem_closedMatchings A h

/-- The interaction with no instance. -/
def emptyInteraction : Interaction P A where
  instances := ∅
  links := ∅
  isMatching := isMatching_empty A P.item
  mem_instances := by simp

/-- The isomorphism class of a labelled interaction (of the empty interaction when its links are
not a closed solvable matching). -/
noncomputable def classOf (x : Labelled I N) : Quotient (Interaction.isoSetoid P A) :=
  if h : x.links ∈ P.closedMatchings A (instancesOf x.seq) then
    Quotient.mk _ (x.toInteraction P A h)
  else Quotient.mk _ (emptyInteraction P A)

theorem classOf_of_mem {x : Labelled I N} (h : x.links ∈ P.closedMatchings A (instancesOf x.seq)) :
    classOf P A x = Quotient.mk _ (x.toInteraction P A h) := by
  simp only [classOf, h, ↓reduceDIte]

/-- The connected labelled interactions with `N` instances, of degree `d`, whose links are a
closed solvable matching. -/
noncomputable def labelledSet (N d : ℕ) : Finset (Labelled I N) :=
  open Classical in
  ((P.sequences N d).sigma fun σ =>
    (P.closedMatchings A (instancesOf σ)).filter (IsConnected (instancesOf σ))).map
    ⟨fun p => ⟨p.1, p.2⟩, fun p q h => by
      cases p
      cases q
      cases h
      rfl⟩

variable {P A}

theorem mem_labelledSet {d : ℕ} {x : Labelled I N} :
    x ∈ labelledSet P A N d ↔ x.seq ∈ P.sequences N d ∧
      x.links ∈ P.closedMatchings A (instancesOf x.seq) ∧ IsConnected (instancesOf x.seq) x.links := by
  classical
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_sigma.1 hp
    exact ⟨h₁, (Finset.mem_filter.1 h₂).1, (Finset.mem_filter.1 h₂).2⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact Finset.mem_map.2 ⟨⟨x.seq, x.links⟩, Finset.mem_sigma.2 ⟨h₁, Finset.mem_filter.2 ⟨h₂, h₃⟩⟩,
      rfl⟩

theorem smul_mem_closedMatchings (π : Equiv.Perm (Fin N)) {x : Labelled I N}
    (h : x.links ∈ P.closedMatchings A (instancesOf x.seq)) :
    (π • x).links ∈ P.closedMatchings A (instancesOf (π • x).seq) := by
  rw [smul_links, smul_seq, ← image_liftFin_perm]
  exact mem_closedMatchings_image A (injOn_liftFin π.injective _) (fun _ _ => rfl) h

theorem smul_mem_labelledSet {d : ℕ} (π : Equiv.Perm (Fin N)) {x : Labelled I N}
    (hx : x ∈ labelledSet P A N d) : π • x ∈ labelledSet P A N d := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_labelledSet.1 hx
  refine mem_labelledSet.2 ⟨?_, smul_mem_closedMatchings π h₂, ?_⟩
  · rw [P.mem_sequences] at h₁ ⊢
    rw [smul_seq, ← h₁]
    exact Equiv.sum_comp π.symm fun t => P.degree (x.seq t)
  · rw [smul_links, smul_seq, ← image_liftFin_perm]
    exact (isConnected_imagePairs (injOn_liftFin π.injective _)
      (instances_mem_of_mem_closedMatchings A h₂)).2 h₃

/-! ## Orbits and stabilisers -/

/-- The positions of the instances of a sequence. -/
noncomputable def instEquiv (σ : Fin N → I) : Fin N ≃ instancesOf σ :=
  Equiv.ofBijective (fun t => ⟨(σ t, (t : ℕ)), mem_instancesOf.2 ⟨t, rfl⟩⟩)
    ⟨fun _ _ h => Fin.ext (Prod.ext_iff.1 (congrArg Subtype.val h)).2, fun v => by
      obtain ⟨t, ht⟩ := mem_instancesOf.1 v.2
      exact ⟨t, Subtype.ext ht⟩⟩

omit [DecidableEq I] in
theorem instEquiv_apply (σ : Fin N → I) (t : Fin N) :
    (instEquiv σ t : I × ℕ) = (σ t, (t : ℕ)) := rfl

variable (P A)

/-- The isomorphism given by a permutation of the positions. -/
noncomputable def isoOfPerm (π : Equiv.Perm (Fin N)) {x y : Labelled I N}
    (hx : x.links ∈ P.closedMatchings A (instancesOf x.seq))
    (hy : y.links ∈ P.closedMatchings A (instancesOf y.seq)) (h : π • x = y) :
    Interaction.Iso (x.toInteraction P A hx) (y.toInteraction P A hy) :=
  Interaction.Iso.ofMap (liftFin ⇑π) (injOn_liftFin π.injective _) (fun _ _ => rfl)
    (by
      show (instancesOf x.seq).image (liftFin ⇑π) = instancesOf y.seq
      rw [← h, smul_seq, image_liftFin_perm])
    (by
      show imagePairs (liftOcc (liftFin ⇑π)) x.links = y.links
      rw [← h, smul_links])

theorem isoOfPerm_apply (π : Equiv.Perm (Fin N)) {x y : Labelled I N}
    (hx : x.links ∈ P.closedMatchings A (instancesOf x.seq))
    (hy : y.links ∈ P.closedMatchings A (instancesOf y.seq)) (h : π • x = y)
    (v : (x.toInteraction P A hx).instances) :
    ((isoOfPerm P A π hx hy h).toEquiv v : I × ℕ) = liftFin ⇑π v := rfl

variable {x y : Labelled I N} {hx : x.links ∈ P.closedMatchings A (instancesOf x.seq)}
  {hy : y.links ∈ P.closedMatchings A (instancesOf y.seq)}

/-- The permutation of the positions given by an isomorphism. -/
noncomputable def permOfIso
    (f : Interaction.Iso (x.toInteraction P A hx) (y.toInteraction P A hy)) :
    Equiv.Perm (Fin N) :=
  (instEquiv x.seq).trans (f.toEquiv.trans (instEquiv y.seq).symm)

variable {P A}

theorem permOfIso_spec (f : Interaction.Iso (x.toInteraction P A hx) (y.toInteraction P A hy))
    (t : Fin N) : (f.toEquiv (instEquiv x.seq t) : I × ℕ) =
      (y.seq (permOfIso P A f t), (permOfIso P A f t : ℕ)) := by
  have : instEquiv y.seq (permOfIso P A f t) = f.toEquiv (instEquiv x.seq t) :=
    Equiv.apply_symm_apply (instEquiv y.seq) (f.toEquiv (instEquiv x.seq t))
  rw [← this]
  rfl

theorem seq_permOfIso (f : Interaction.Iso (x.toInteraction P A hx) (y.toInteraction P A hy))
    (t : Fin N) : y.seq (permOfIso P A f t) = x.seq t := by
  have h := f.index_eq (instEquiv x.seq t)
  rw [permOfIso_spec] at h
  exact h

theorem liftFin_permOfIso (f : Interaction.Iso (x.toInteraction P A hx) (y.toInteraction P A hy))
    (v : I × ℕ) (hv : v ∈ instancesOf x.seq) :
    liftFin ⇑(permOfIso P A f) v = (f.toEquiv ⟨v, hv⟩ : I × ℕ) := by
  obtain ⟨t, rfl⟩ := mem_instancesOf.1 hv
  rw [liftFin_apply, show (⟨(x.seq t, (t : ℕ)), hv⟩ : (x.toInteraction P A hx).instances) =
    instEquiv x.seq t from rfl, permOfIso_spec, seq_permOfIso]

theorem permOfIso_smul
    (f : Interaction.Iso (x.toInteraction P A hx) (y.toInteraction P A hy)) :
    permOfIso P A f • x = y := by
  refine ext' ?_ ?_
  · funext s
    rw [smul_seq, Function.comp_apply, ← seq_permOfIso f, Equiv.apply_symm_apply]
  · rw [smul_links]
    refine (Finset.image_congr fun Q hQ => ?_).trans f.links_eq
    have h := instances_mem_of_mem_closedMatchings A hx Q hQ
    simp only [liftOcc, liftFin_permOfIso f _ h.1, liftFin_permOfIso f _ h.2,
      f.extend_of_mem h.1, f.extend_of_mem h.2]

theorem isoOfPerm_permOfIso
    (f : Interaction.Iso (x.toInteraction P A hx) (y.toInteraction P A hy)) :
    isoOfPerm P A (permOfIso P A f) hx hy (permOfIso_smul f) = f :=
  Interaction.Iso.ext (Equiv.ext fun v => Subtype.ext (by
    rw [isoOfPerm_apply, liftFin_permOfIso f v v.2]))

theorem isoOfPerm_injective {π₁ π₂ : Equiv.Perm (Fin N)} (h₁ : π₁ • x = x)
    (h₂ : π₂ • x = x) (h : isoOfPerm P A π₁ hx hx h₁ = isoOfPerm P A π₂ hx hx h₂) : π₁ = π₂ := by
  refine Equiv.ext fun t => ?_
  have : ((isoOfPerm P A π₁ hx hx h₁).toEquiv (instEquiv x.seq t) : I × ℕ) =
      ((isoOfPerm P A π₂ hx hx h₂).toEquiv (instEquiv x.seq t) : I × ℕ) := by
    rw [h]
  have h' : liftFin ⇑π₁ (x.seq t, (t : ℕ)) = liftFin ⇑π₂ (x.seq t, (t : ℕ)) := this
  rw [liftFin_apply, liftFin_apply] at h'
  exact Fin.ext (Prod.ext_iff.1 h').2

/-- **Lemma 6.7(1), stabilisers.** The stabiliser of a labelled interaction is in bijection with
the automorphisms of its interaction. -/
theorem card_stabilizer :
    Nat.card (MulAction.stabilizer (Equiv.Perm (Fin N)) x) = (x.toInteraction P A hx).autCard :=
  Nat.card_eq_of_bijective (fun π => isoOfPerm P A π.1 hx hx (MulAction.mem_stabilizer_iff.1 π.2))
    ⟨fun _ _ h => Subtype.ext (isoOfPerm_injective _ _ h), fun f =>
      ⟨⟨permOfIso P A f, MulAction.mem_stabilizer_iff.2 (permOfIso_smul f)⟩,
        isoOfPerm_permOfIso f⟩⟩

/-- **Lemma 6.7(1), orbits.** Two labelled interactions are isomorphic exactly when they lie in
one orbit. -/
theorem classOf_eq_iff {d : ℕ} {x y : Labelled I N} (hx : x ∈ labelledSet P A N d)
    (hy : y ∈ labelledSet P A N d) :
    classOf P A y = classOf P A x ↔ y ∈ MulAction.orbit (Equiv.Perm (Fin N)) x := by
  have hx' := (mem_labelledSet.1 hx).2.1
  have hy' := (mem_labelledSet.1 hy).2.1
  rw [classOf_of_mem P A hy', classOf_of_mem P A hx', Quotient.eq, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨f⟩
    exact ⟨permOfIso P A f.symm, permOfIso_smul f.symm⟩
  · rintro ⟨π, rfl⟩
    exact ⟨(isoOfPerm P A π hx' hy' rfl).symm⟩

/-- **Lemma 6.7(3), one class.** An isomorphism class meets the labelled interactions with `N`
instances in `N!/|Aut Γ|` elements. -/
theorem card_fibre_mul_autCard [DecidableEq (Quotient (Interaction.isoSetoid P A))] {d : ℕ}
    {x : Labelled I N} (hx : x ∈ labelledSet P A N d) :
    ((labelledSet P A N d).filter fun y => classOf P A y = classOf P A x).card *
      (x.toInteraction P A (mem_labelledSet.1 hx).2.1).autCard = N.factorial := by
  have h₁ : (↑((labelledSet P A N d).filter fun y => classOf P A y = classOf P A x) :
      Set (Labelled I N)) = MulAction.orbit (Equiv.Perm (Fin N)) x := by
    ext y
    rw [Finset.coe_filter]
    constructor
    · rintro ⟨hy, h⟩
      exact (classOf_eq_iff hx hy).1 h
    · intro h
      obtain ⟨π, rfl⟩ := MulAction.mem_orbit_iff.1 h
      have hy := smul_mem_labelledSet π hx
      exact ⟨hy, (classOf_eq_iff hx hy).2 h⟩
  rw [← card_stabilizer, ← Set.ncard_coe_finset, h₁, ← MulAction.index_stabilizer, mul_comm,
    Subgroup.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ## Every class has a labelled representative -/

/-- **Lemma 6.7(2).** Every interaction whose links are a closed solvable matching is
isomorphic to a labelled one, with its instances numbered. -/
theorem exists_labelled (Γ : Interaction P A) (h : Γ.links ∈ P.closedMatchings A Γ.instances) :
    ∃ x : Labelled I Γ.instances.card, ∃ hx : x.links ∈ P.closedMatchings A (instancesOf x.seq),
      Nonempty (Interaction.Iso Γ (x.toInteraction P A hx)) := by
  let e := Γ.instances.equivFin
  let α : I × ℕ → I × ℕ := fun v => if h : v ∈ Γ.instances then (v.1, (e ⟨v, h⟩ : ℕ)) else v
  let σ : Fin Γ.instances.card → I := fun t => (e.symm t : I × ℕ).1
  have hα : Set.InjOn α Γ.instances := by
    intro v hv w hw hvw
    simp only [α, Finset.mem_coe.1 hv, Finset.mem_coe.1 hw, ↓reduceDIte, Prod.mk.injEq] at hvw
    exact congrArg Subtype.val (e.injective (Fin.ext hvw.2))
  have hidx : ∀ v ∈ Γ.instances, (α v).1 = v.1 := fun v hv => by simp only [α, hv, ↓reduceDIte]
  have hV : Γ.instances.image α = instancesOf σ := by
    ext v'
    rw [Finset.mem_image, mem_instancesOf]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨e ⟨v, hv⟩, ?_⟩
      simp only [σ, α, hv, ↓reduceDIte, Equiv.symm_apply_apply]
    · rintro ⟨t, rfl⟩
      refine ⟨e.symm t, (e.symm t).2, ?_⟩
      simp only [α, (e.symm t).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply, σ]
  let x : Labelled I Γ.instances.card := ⟨σ, imagePairs (liftOcc α) Γ.links⟩
  have hx : x.links ∈ P.closedMatchings A (instancesOf x.seq) := by
    show imagePairs (liftOcc α) Γ.links ∈ P.closedMatchings A (instancesOf σ)
    rw [← hV]
    exact mem_closedMatchings_image A hα hidx h
  exact ⟨x, hx, ⟨Interaction.Iso.ofMap α hα hidx hV rfl⟩⟩

/-! ## The weighted execution as a labelled sum -/

section Sums

variable [Field k]

omit [DecidableEq I] in
theorem weightOf_instancesOf (σ : Fin N → I) :
    P.weightOf (instancesOf σ) = ∏ t, P.weight (σ t) := by
  rw [Family.weightOf, instancesOf, Finset.prod_map]
  rfl

theorem sequenceSum_connectedSum (N d : ℕ) :
    P.sequenceSum (P.connectedSum A) N d = ∑ x ∈ labelledSet P A N d,
      (∏ t, P.weight (x.seq t)) •
        single (residualOn P.item (P.occurrences (instancesOf x.seq)) x.links) 1 := by
  rw [labelledSet, Finset.sum_map, Finset.sum_sigma, Family.sequenceSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Family.connectedSum, Finset.smul_sum]
  rfl

omit [Field k] in
theorem iso_out {x : Labelled I N} (h : x.links ∈ P.closedMatchings A (instancesOf x.seq)) :
    Nonempty (Interaction.Iso (classOf P A x).out (x.toInteraction P A h)) := by
  rw [classOf_of_mem P A h]
  exact Quotient.mk_out (s := Interaction.isoSetoid P A) _

variable [CharZero k]

/-- **Lemma 6.7(3), sequence form.** `(1/N!) ∑ w^σ res` over the connected closed solvable
labelled interactions with `N` instances of degree `d` sums `w(Γ) res(Γ)/|Aut Γ|` over their
isomorphism classes. -/
theorem inv_factorial_smul_sequenceSum [DecidableEq (Quotient (Interaction.isoSetoid P A))]
    (N d : ℕ) :
    (N.factorial : k)⁻¹ • P.sequenceSum (P.connectedSum A) N d =
      ∑ q ∈ (labelledSet P A N d).image (classOf P A),
        (q.out.weight / (q.out.autCard : k)) • single q.out.residual 1 := by
  have hψ : ∀ x ∈ labelledSet P A N d, (∏ t, P.weight (x.seq t)) •
      single (residualOn P.item (P.occurrences (instancesOf x.seq)) x.links) (1 : k) =
      (classOf P A x).out.weight • single (classOf P A x).out.residual (1 : k) := by
    intro x hx
    have h₂ := (mem_labelledSet.1 hx).2.1
    obtain ⟨f⟩ := iso_out h₂
    rw [f.symm.weight_eq, f.symm.residual_eq h₂, ← weightOf_instancesOf]
    rfl
  have hcomp : ∑ x ∈ labelledSet P A N d,
      (classOf P A x).out.weight • single (classOf P A x).out.residual (1 : k) =
      ∑ q ∈ (labelledSet P A N d).image (classOf P A),
        ((labelledSet P A N d).filter fun y => classOf P A y = q).card •
          (q.out.weight • single q.out.residual (1 : k)) :=
    Finset.sum_comp (fun q : Quotient (Interaction.isoSetoid P A) =>
      q.out.weight • single q.out.residual (1 : k)) (classOf P A)
  rw [sequenceSum_connectedSum, Finset.sum_congr rfl hψ, hcomp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨f⟩ := iso_out (mem_labelledSet.1 hx).2.1
  have hcard := card_fibre_mul_autCard hx
  rw [f.autCard_eq] at hcard
  have ha : ((classOf P A x).out.autCard : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (Interaction.autCard_pos _).ne'
  have hc : (((labelledSet P A N d).filter fun y => classOf P A y = classOf P A x).card : k) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h0 => ?_
    rw [h0, zero_mul] at hcard
    exact Nat.factorial_ne_zero N hcard.symm
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, smul_smul, div_eq_mul_inv]
  congr 1
  rw [← hcard, Nat.cast_mul]
  field_simp

omit [Field k] [CharZero k] in
/-- Every class of connected, solvable, closed interactions of degree `d` is the class of a
labelled interaction with at most `d` instances. -/
theorem exists_mem_labelledSet {d : ℕ} {q : Quotient (Interaction.isoSetoid P A)}
    (h : q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧ q.out.degree = d) :
    ∃ N < d + 1, ∃ x ∈ labelledSet P A N d, classOf P A x = q := by
  obtain ⟨hc, hs, hcl, hd⟩ := h
  obtain ⟨x, hx, ⟨f⟩⟩ := exists_labelled q.out
    ((Interaction.mem_closedMatchings_iff _).2 ⟨hs, hcl⟩)
  have hx₁ : x.seq ∈ P.sequences _ d := by
    rw [P.mem_sequences, ← P.degreeOf_instancesOf]
    exact f.degree_eq.trans hd
  refine ⟨q.out.instances.card, ?_, x, mem_labelledSet.2 ⟨hx₁, hx, f.connected_iff.2 hc⟩, ?_⟩
  · have := P.le_degree_sequence x.seq
    rw [P.mem_sequences.1 hx₁] at this
    omega
  · rw [classOf_of_mem P A hx]
    conv_rhs => rw [← Quotient.out_eq q]
    exact Quotient.sound ⟨f.symm⟩

omit [Field k] [CharZero k] in
/-- Finitely many classes of connected, solvable, closed interactions have degree `d`. -/
theorem finite_classes (d : ℕ) :
    {q : Quotient (Interaction.isoSetoid P A) |
      q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧ q.out.degree = d}.Finite := by
  classical
  refine ((Finset.range (d + 1)).biUnion fun N =>
    (labelledSet P A N d).image (classOf P A)).finite_toSet.subset fun q hq => ?_
  obtain ⟨N, hN, x, hx, rfl⟩ := exists_mem_labelledSet hq
  exact Finset.mem_coe.2
    (Finset.mem_biUnion.2 ⟨N, Finset.mem_range.2 hN, Finset.mem_image_of_mem _ hx⟩)

/-- **Lemma 6.7, summed.** In degree `d`, the weighted execution is the labelled sum of the
connected closed solvable matchings. -/
theorem coeff_weightedExecution (d : ℕ) :
    coeff d (P.weightedExecution A) = P.labelledSum (P.connectedSum A) d := by
  classical
  let U := (Finset.range (d + 1)).biUnion fun N => (labelledSet P A N d).image (classOf P A)
  have hclass : ∀ N, ∀ q ∈ (labelledSet P A N d).image (classOf P A),
      (q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧ q.out.degree = d) ∧
        q.out.instances.card = N := by
    intro N q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h₁, h₂, h₃⟩ := mem_labelledSet.1 hx
    obtain ⟨g⟩ := iso_out h₂
    have hsc := (Interaction.mem_closedMatchings_iff _).1 (g.symm.mem_closedMatchings h₂)
    refine ⟨⟨g.symm.connected_iff.2 h₃, hsc.1, hsc.2, ?_⟩, ?_⟩
    · rw [g.symm.degree_eq]
      show P.degreeOf (instancesOf x.seq) = d
      rw [P.degreeOf_instancesOf]
      exact P.mem_sequences.1 h₁
    · rw [g.symm.card_instances]
      show (instancesOf x.seq).card = N
      simp [instancesOf]
  have hsupp : ∀ q : Quotient (Interaction.isoSetoid P A),
      (q.out.Connected ∧ q.out.Solvable ∧ q.out.Closed ∧ q.out.degree = d) → q ∈ U := by
    intro q h
    obtain ⟨N, hN, x, hx, rfl⟩ := exists_mem_labelledSet h
    exact Finset.mem_biUnion.2 ⟨N, Finset.mem_range.2 hN, Finset.mem_image_of_mem _ hx⟩
  have hdisj : (↑(Finset.range (d + 1)) : Set ℕ).PairwiseDisjoint
      fun N => (labelledSet P A N d).image (classOf P A) := by
    intro N _ N' _ hNN'
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    exact hNN' ((hclass N q hq).2.symm.trans (hclass N' q hq').2)
  rw [Family.weightedExecution, coeff_mk, Family.labelledSum,
    finsum_eq_sum_of_support_subset _ (s := U) ?_]
  · rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [inv_factorial_smul_sequenceSum]
    exact Finset.sum_congr rfl fun q hq => ite_eq_left (hclass N q hq).1
  · intro q hq
    rw [Function.mem_support] at hq
    by_contra hU
    exact hq (ite_eq_right fun h => hU (hsupp q h))

end Sums

end Labelled

end Contraction
