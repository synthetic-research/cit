import Contraction.SeriesAtOneInterfaces
import Contraction.SeriesAtOnePorts

/-!
# Fixed fresh copies for programme composition

Use an explicitly tagged ambient alphabet Nat × Base. A programme
from X to Y has source ports in tag 0 and target ports in tag 1,
even when X = Y. Term symbols belong to the ambient alphabet and
are never changed by tag transport. This constructs a global
composition operation for this alphabet, not yet a Category instance.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne
namespace SignedInterface

universe v
variable {Base : Type v}

def tagEmbedding (n : ℕ) : Base ↪ ℕ × Base :=
  ⟨fun b => (n, b), fun _ _ h => congrArg Prod.snd h⟩

theorem mem_tagged_ports (X : SignedInterface Base) (n : ℕ) (s : ℕ × Base) :
    s ∈ X.ports.map (tagEmbedding n) ↔ s.1 = n ∧ s.2 ∈ X.ports := by
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 h
    exact ⟨rfl, hb⟩
  · rintro ⟨hn, hb⟩
    exact Finset.mem_map.2 ⟨s.2, hb, Prod.ext hn.symm rfl⟩

/-- Each copy has precisely the original ports and signs, with a
distinct explicit tag. -/
def tagged (X : SignedInterface Base) (n : ℕ) : SignedInterface (ℕ × Base) where
  ports := X.ports.map (tagEmbedding n)
  sign := fun s => X.sign ⟨s.1.2, ((mem_tagged_ports X n s.1).1 s.2).2⟩

theorem tagged_allows_iff (X : SignedInterface Base) (n : ℕ)
    (s : ℕ × Base) (t : Sign) :
    (X.tagged n).Allows s t ↔ s.1 = n ∧ X.Allows s.2 t := by
  constructor
  · rintro ⟨h, hs⟩
    have hm := (mem_tagged_ports X n s).1 h
    exact ⟨hm.1, hm.2, hs⟩
  · rintro ⟨hn, hb, hs⟩
    exact ⟨(mem_tagged_ports X n s).2 ⟨hn, hb⟩, hs⟩

theorem tagged_dual (X : SignedInterface Base) (n : ℕ) :
    (X.dual).tagged n = (X.tagged n).dual := rfl

theorem tagged_disjoint (X Y : SignedInterface Base) {i j : ℕ}
    (hij : i ≠ j) : Disjoint (X.tagged i).ports (Y.tagged j).ports := by
  apply Finset.disjoint_left.2
  intro s hx hy
  exact hij (((mem_tagged_ports X i s).1 hx).1.symm.trans
    ((mem_tagged_ports Y j s).1 hy).1)

theorem tagged_homBound_iff (X Y : SignedInterface Base) (i j : ℕ)
    (s : ℕ × Base) (t : Sign) :
    HomBound (X.tagged i) (Y.tagged j) s t ↔
      (s.1 = i ∧ X.dual.Allows s.2 t) ∨ (s.1 = j ∧ Y.Allows s.2 t) := by
  rw [HomBound, ← tagged_dual, tagged_allows_iff, tagged_allows_iff]

end SignedInterface

namespace Tagged

universe v
variable {Base : Type v}

/-- A tag permutation acts on literal heads through this ambient
permutation; the underlying base symbol is preserved. -/
def tagPerm (p : Equiv.Perm ℕ) : Equiv.Perm (ℕ × Base) where
  toFun := fun s => (p s.1, s.2)
  invFun := fun s => (p.symm s.1, s.2)
  left_inv s := Prod.ext (p.symm_apply_apply s.1) rfl
  right_inv s := Prod.ext (p.apply_symm_apply s.1) rfl

/-- Transport an already typed programme between the corresponding
copies. This uses signed support, not a restriction on term symbols. -/
def moveProgram (p : Equiv.Perm ℕ) {X Y : SignedInterface Base} {i j : ℕ}
    (F : SignedInterface.Program (X.tagged i) (Y.tagged j)) :
    SignedInterface.Program (X.tagged (p i)) (Y.tagged (p j)) := by
  refine ⟨portSeries (tagPerm p) F.1, ?_⟩
  intro C h a ha
  have hh := portSeries_signedSupport (tagPerm p) F.1 _ F.2 C h a ha
  have hh' := (SignedInterface.tagged_homBound_iff X Y i j
    ((tagPerm p).symm a.symbol) a.sign).1 hh
  apply (SignedInterface.tagged_homBound_iff X Y (p i) (p j) a.symbol a.sign).2
  rcases hh' with ⟨hi, hX⟩ | ⟨hj, hY⟩
  · change p.symm a.symbol.1 = i at hi
    exact Or.inl ⟨by simpa only [Equiv.apply_symm_apply] using congrArg p hi, hX⟩
  · change p.symm a.symbol.1 = j at hj
    exact Or.inr ⟨by simpa only [Equiv.apply_symm_apply] using congrArg p hj, hY⟩

/-- Source and target are distinct copies, including for endomorphisms. -/
def Arrow (X Y : SignedInterface Base) :=
  SignedInterface.Program (X.tagged 0) (Y.tagged 1)

/-- Move (0,1) to (1,2), then return the surviving output 2 to 1. -/
def stepPerm : Equiv.Perm ℕ :=
  (Equiv.swap 0 1).trans (Equiv.swap 0 2)

def returnPerm : Equiv.Perm ℕ := Equiv.swap 1 2

theorem stepPerm_zero : stepPerm 0 = 1 := by decide
theorem stepPerm_one : stepPerm 1 = 2 := by decide
theorem returnPerm_zero : returnPerm 0 = 0 := by decide
theorem returnPerm_two : returnPerm 2 = 1 := by decide

def shiftRight {X Y : SignedInterface Base} (F : Arrow X Y) :
    SignedInterface.Program (X.tagged 1) (Y.tagged 2) :=
  ⟨portSeries (tagPerm stepPerm) F.1, by
    have h := (moveProgram stepPerm F).2
    change SignedSupport (portSeries (tagPerm stepPerm) F.1)
      (SignedInterface.HomBound (X.tagged (stepPerm 0)) (Y.tagged (stepPerm 1))) at h
    rw [stepPerm_zero, stepPerm_one] at h
    exact h⟩

def returnOutput {X Y : SignedInterface Base}
    (F : SignedInterface.Program (X.tagged 0) (Y.tagged 2)) : Arrow X Y :=
  ⟨portSeries (tagPerm returnPerm) F.1, by
    have h := (moveProgram returnPerm F).2
    change SignedSupport (portSeries (tagPerm returnPerm) F.1)
      (SignedInterface.HomBound (X.tagged (returnPerm 0)) (Y.tagged (returnPerm 2))) at h
    rw [returnPerm_zero, returnPerm_two] at h
    exact h⟩

/-- Global composition on the fixed-copy hom types. First transport
the second arrow to tags 1,2, cut the common tag-1 interface, then
return the surviving output to tag 1. No condition X ≠ Y is needed. -/
noncomputable def compose [DecidableEq Base] {X Y Z : SignedInterface Base}
    (F : Arrow X Y) (G : Arrow Y Z) : Arrow X Z :=
  returnOutput (SignedInterface.comp F (shiftRight G))


/-- Agreement at the two occupied tags suffices for an arrow. -/
theorem transport_congr {X Y : SignedInterface Base} {i j : ℕ}
    (F : SignedInterface.Program (X.tagged i) (Y.tagged j))
    (p q : Equiv.Perm ℕ) (hi : p i = q i) (hj : p j = q j) :
    portSeries (tagPerm p) F.1 = portSeries (tagPerm q) F.1 := by
  apply portSeries_congr_of_signedSupport _ _ _ _ F.2
  intro s t hs
  rcases (SignedInterface.tagged_homBound_iff X Y i j s t).1 hs with
    ⟨h, _⟩ | ⟨h, _⟩
  · apply Prod.ext
    · change p s.1 = q s.1
      rw [h, hi]
    · rfl
  · apply Prod.ext
    · change p s.1 = q s.1
      rw [h, hj]
    · rfl

theorem tagPerm_trans (p q : Equiv.Perm ℕ) :
    (tagPerm (Base := Base) p).trans (tagPerm q) = tagPerm (p.trans q) := by
  apply Equiv.ext
  intro s
  rfl

theorem tagPerm_refl :
    tagPerm (Base := Base) (Equiv.refl ℕ) = Equiv.refl (ℕ × Base) := by
  apply Equiv.ext
  intro s
  rfl

theorem tagSeries_comp (p q : Equiv.Perm ℕ) (S : SeriesAtOne (ℕ × Base)) :
    portSeries (tagPerm q) (portSeries (tagPerm p) S) =
      portSeries (tagPerm (p.trans q)) S := by
  rw [portSeries_comp, tagPerm_trans]

theorem tagSeries_refl (S : SeriesAtOne (ℕ × Base)) :
    portSeries (tagPerm (Equiv.refl ℕ)) S = S := by
  rw [tagPerm_refl, portSeries_refl]

/-- Image of a selected tagged interface under the ambient permutation. -/
theorem tagSelection (Y : SignedInterface Base) (i : ℕ) (p : Equiv.Perm ℕ) :
    (fun s : ℕ × Base => (tagPerm p).symm s ∈ (Y.tagged i).ports) =
      (fun s : ℕ × Base => s ∈ (Y.tagged (p i)).ports) := by
  funext s
  apply propext
  change (tagPerm p).symm s ∈ Y.ports.map (SignedInterface.tagEmbedding i) ↔
    s ∈ Y.ports.map (SignedInterface.tagEmbedding (p i))
  rw [SignedInterface.mem_tagged_ports, SignedInterface.mem_tagged_ports]
  change (p.symm s.1 = i ∧ s.2 ∈ Y.ports) ↔ (s.1 = p i ∧ s.2 ∈ Y.ports)
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨by simpa only [Equiv.apply_symm_apply] using congrArg p h, hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨by rw [h, Equiv.symm_apply_apply], hs⟩

theorem tagExecute [DecidableEq Base] (Y : SignedInterface Base) (i : ℕ)
    (p : Equiv.Perm ℕ) (S : SeriesAtOne (ℕ × Base)) :
    portSeries (tagPerm p) (execute S (fun s => s ∈ (Y.tagged i).ports)) =
      execute (portSeries (tagPerm p) S) (fun s => s ∈ (Y.tagged (p i)).ports) := by
  rw [← execute_port, tagSelection]

/-- Transport a composite into a fresh three-tag layout. The output
permutation r need agree only on the two surviving endpoint tags.
The auxiliary permutation p chooses the intermediate cut as p 1. -/
theorem compose_transport [DecidableEq Base] {X Y Z : SignedInterface Base}
    (F : Arrow X Y) (G : Arrow Y Z) (p r : Equiv.Perm ℕ)
    (h0 : r 0 = p 0) (h1 : r 1 = p 2) :
    portSeries (tagPerm r) (compose F G).1 =
      execute (portSeries (tagPerm p) F.1 +
        portSeries (tagPerm (stepPerm.trans p)) G.1)
        (fun s => s ∈ (Y.tagged (p 1)).ports) := by
  let H := SignedInterface.comp F (shiftRight G)
  change portSeries (tagPerm r) (portSeries (tagPerm returnPerm) H.1) = _
  rw [tagSeries_comp]
  calc
    _ = portSeries (tagPerm p) H.1 :=
      transport_congr H (returnPerm.trans r) p
        (by change r (returnPerm 0) = p 0; rw [returnPerm_zero, h0])
        (by change r (returnPerm 2) = p 2; rw [returnPerm_two, h1])
    _ = _ := by
      change portSeries (tagPerm p)
        (execute (F.1 + portSeries (tagPerm stepPerm) G.1)
          (fun s => s ∈ (Y.tagged 1).ports)) = _
      rw [tagExecute, portSeries_add, tagSeries_comp]


/-- Transport by a tag permutation is injective on series. -/
theorem tagSeries_injective (p : Equiv.Perm ℕ) :
    Function.Injective (portSeries (tagPerm (Base := Base) p)) := by
  intro S T h
  funext C
  have hc := congrFun h (portConfigurationEquiv (tagPerm p) C)
  simpa only [portSeries_apply] using hc

/-- Global associativity. Both bracketings are compared on the
same four-tag chain, with cuts on tags 1 and 2, and with endpoints
0 and 3. The agreement lemmas discard the unused tag choices. -/
theorem compose_assoc [DecidableEq Base] {X Y Z W : SignedInterface Base}
    (F : Arrow X Y) (G : Arrow Y Z) (K : Arrow Z W) :
    compose (compose F G) K = compose F (compose G K) := by
  apply Subtype.ext
  let r : Equiv.Perm ℕ := Equiv.swap 1 3
  let l : Equiv.Perm ℕ := (Equiv.swap 1 2).trans (Equiv.swap 1 3)
  let m : Equiv.Perm ℕ := Equiv.swap 2 3
  let n : Equiv.Perm ℕ := stepPerm.trans (Equiv.swap 0 3)
  let k : Equiv.Perm ℕ := stepPerm.trans l
  apply tagSeries_injective r
  have hl := compose_transport (compose F G) K l r (by decide) (by decide)
  have hli := compose_transport F G (Equiv.refl ℕ) l (by decide) (by decide)
  have hr := compose_transport F (compose G K) m r (by decide) (by decide)
  have hri := compose_transport G K n (stepPerm.trans m) (by decide) (by decide)
  have hf : portSeries (tagPerm m) F.1 = F.1 :=
    (transport_congr F m (Equiv.refl ℕ) (by decide) (by decide)).trans
      (tagSeries_refl _)
  have hg : portSeries (tagPerm (stepPerm.trans (Equiv.refl ℕ))) G.1 =
      portSeries (tagPerm stepPerm) G.1 :=
    transport_congr G _ _ (by decide) (by decide)
  have hg' : portSeries (tagPerm n) G.1 = portSeries (tagPerm stepPerm) G.1 :=
    transport_congr G n stepPerm (by decide) (by decide)
  have hk : portSeries (tagPerm (stepPerm.trans n)) K.1 =
      portSeries (tagPerm k) K.1 :=
    transport_congr K _ k (by decide) (by decide)
  have hF : AvoidsSelection F.1 (fun s => s ∈ (Z.tagged 2).ports) :=
    SignedInterface.program_avoids
      (SignedInterface.tagged_disjoint X Z (by decide))
      (SignedInterface.tagged_disjoint Y Z (by decide)) F
  have hK : AvoidsSelection (portSeries (tagPerm k) K.1)
      (fun s => s ∈ (Y.tagged 1).ports) :=
    SignedInterface.program_avoids
      (SignedInterface.tagged_disjoint Z Y (show k 0 ≠ 1 by decide))
      (SignedInterface.tagged_disjoint W Y (show k 1 ≠ 1 by decide))
      (moveProgram k K)
  rw [hl, hli, hr, hri, tagSeries_refl, hf, hg, hg', hk]
  change execute
      (execute (F.1 + portSeries (tagPerm stepPerm) G.1)
        (fun s => s ∈ (Y.tagged 1).ports) + portSeries (tagPerm k) K.1)
      (fun s => s ∈ (Z.tagged 2).ports) =
    execute
      (F.1 + execute (portSeries (tagPerm stepPerm) G.1 + portSeries (tagPerm k) K.1)
        (fun s => s ∈ (Z.tagged 2).ports))
      (fun s => s ∈ (Y.tagged 1).ports)
  exact execute_comp_assoc _ _ _ _ _ hF hK

end Tagged
end SeriesAtOne
end Contraction
