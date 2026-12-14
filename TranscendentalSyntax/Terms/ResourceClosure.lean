import TranscendentalSyntax.Terms.ResourceHeight

/-!
# Linear balanced flow products

A variable-depth profile is equality of all additive measurements of
variable occurrences labelled by absolute depth. It is preserved by
substitution, so the outer endpoints inherit it from the common middle
instance. This formulation also gives pathwise profile preservation.
-/

namespace TranscendentalSyntax
namespace ResourceClosure

open ResourceOverlay ResourcePath FiniteUnification

universe u
variable {Symbol : Type u}

/-- Additive measurement of variable occurrences at absolute depth. -/
def measure (f : Nat → Nat → Nat) (d : Nat) : Term Symbol → Nat
  | .var x => f x d
  | .symbol _ => 0
  | .pair a b => measure f (d+1) a + measure f (d+1) b

def Profile (a b : Term Symbol) : Prop :=
  ∀ f : Nat → Nat → Nat, measure f 0 a = measure f 0 b

theorem measure_subst (f : Nat → Nat → Nat) (ρ : Nat → Term Symbol)
    (d : Nat) (t : Term Symbol) :
    measure f d (t.subst ρ) =
      measure (fun x e => measure f e (ρ x)) d t := by
  induction t generalizing d with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    simp only [Term.subst_pair, measure, ih₁, ih₂]

theorem Profile.subst {a b : Term Symbol} (h : Profile a b)
    (ρ : Nat → Term Symbol) : Profile (a.subst ρ) (b.subst ρ) := by
  intro f
  rw [measure_subst, measure_subst]
  exact h _

theorem Profile.trans {a b c : Term Symbol} (h₁ : Profile a b)
    (h₂ : Profile b c) : Profile a c :=
  fun f => (h₁ f).trans (h₂ f)

theorem Profile.symm {a b : Term Symbol} (h : Profile a b) : Profile b a :=
  fun f => (h f).symm

/-- A shared depth assignment and equal variable multisets imply profile
equality, including for nonlinear rules of consistent depth. -/
theorem measure_depth (f : Nat → Nat → Nat) (δ : Nat → Nat)
    (d : Nat) (t : Term Symbol) (h : depthOK δ d t) :
    measure f d t = ((occurrences t).map (fun x => f x (δ x))).sum := by
  induction t generalizing d with
  | var x =>
    change δ x = d at h
    simp [measure, occurrences, h]
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    obtain ⟨ha,hb⟩ := h
    simp only [measure, occurrences, List.map_append, List.sum_append, ih₁ _ ha, ih₂ _ hb]

private theorem sum_perm (f : Nat → Nat) {xs ys : List Nat}
    (h : xs.Perm ys) : (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem profile_of_balanced {a b : Term Symbol} (δ : Nat → Nat)
    (ha : depthOK δ 0 a) (hb : depthOK δ 0 b)
    (hp : (occurrences a).Perm (occurrences b)) : Profile a b := by
  intro f
  rw [measure_depth f δ 0 a ha, measure_depth f δ 0 b hb]
  exact sum_perm _ hp

/-- Count occurrences of one variable, ignoring depths. -/
def countVar (x : Nat) : Term Symbol → Nat
  | .var y => if x = y then 1 else 0
  | .symbol _ => 0
  | .pair a b => countVar x a + countVar x b

theorem countVar_measure (x d : Nat) (t : Term Symbol) :
    countVar x t = measure (fun y _ => if x = y then 1 else 0) d t := by
  induction t generalizing d with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ => simp only [countVar, measure, ih₁ (d+1), ih₂ (d+1)]

theorem Profile.count_eq {a b : Term Symbol} (h : Profile a b) (x : Nat) :
    countVar x a = countVar x b := by
  rw [countVar_measure x 0 a, countVar_measure x 0 b]
  exact h _

theorem absent_iff_count_zero (x : Nat) (t : Term Symbol) :
    Term.Absent x t ↔ countVar x t = 0 := by
  induction t with
  | var y =>
    change y ≠ x ↔ (if x = y then 1 else 0) = 0
    by_cases h : x = y
    · subst y
      simp
    · have hn : y ≠ x := Ne.symm h
      simp [h, hn]
  | symbol _ => simp [Term.Absent, countVar]
  | pair a b ih₁ ih₂ =>
    change (Term.Absent x a ∧ Term.Absent x b) ↔ countVar x a + countVar x b = 0
    rw [ih₁, ih₂]
    omega

theorem linear_iff_count (t : Term Symbol) :
    Linear t ↔ ∀ x, countVar x t ≤ 1 := by
  induction t with
  | var y =>
    constructor
    · intro _ x
      simp [countVar]
      split <;> omega
    · intro _
      trivial
  | symbol _ => simp [Linear, countVar]
  | pair a b ih₁ ih₂ =>
    constructor
    · rintro ⟨ha,hb,hd⟩ x
      have hca := (ih₁.mp ha) x
      have hcb := (ih₂.mp hb) x
      change countVar x a + countVar x b ≤ 1
      by_cases hz : countVar x a = 0
      · omega
      · have he := hd x (fun h => hz ((absent_iff_count_zero x a).mp h))
        have := (absent_iff_count_zero x b).mp he
        omega
    · intro h
      refine ⟨ih₁.mpr (fun x => ?_), ih₂.mpr (fun x => ?_), ?_⟩
      · have hx := h x
        change countVar x a + countVar x b ≤ 1 at hx
        omega
      · have hx := h x
        change countVar x a + countVar x b ≤ 1 at hx
        omega
      · intro x ha
        have hx := h x
        change countVar x a + countVar x b ≤ 1 at hx
        have hn : countVar x a ≠ 0 := fun hz => ha ((absent_iff_count_zero x a).mpr hz)
        exact (absent_iff_count_zero x b).mpr (by omega)

theorem Profile.linear {a b : Term Symbol} (h : Profile a b)
    (ha : Linear a) : Linear b := by
  apply (linear_iff_count b).mpr
  intro x
  rw [← h.count_eq x]
  exact (linear_iff_count a).mp ha x

/-- An overlay never duplicates a variable occurrence from its inputs. -/
theorem overlay_count_le {a b c : Term Symbol} (h : Overlay a b c) (x : Nat) :
    countVar x c ≤ countVar x a + countVar x b := by
  induction h with
  | left _ _ => omega
  | right _ _ => omega
  | symbol _ => simp [countVar]
  | pair _ _ ih₁ ih₂ =>
    simp only [countVar]
    omega

theorem overlay_linear {a b c : Term Symbol} (h : Overlay a b c)
    (ha : Linear a) (hb : Linear b) (hd : Disjoint a b) : Linear c := by
  apply (linear_iff_count c).mpr
  intro x
  have he := overlay_count_le h x
  have hca := (linear_iff_count a).mp ha x
  have hcb := (linear_iff_count b).mp hb x
  by_cases hz : countVar x a = 0
  · omega
  · have hzero := (absent_iff_count_zero x b).mp
      (hd x (fun h => hz ((absent_iff_count_zero x a).mp h)))
    omega

/-- A round-trip substitution fixes the images of every occurring variable. -/
theorem subst_eq_on_occ {t : Term Symbol} {ρ : Nat → Term Symbol}
    (h : t.subst ρ = t) (x : Nat) (hx : ¬ Term.Absent x t) :
    ρ x = .var x := by
  induction t with
  | var y =>
    have he : y = x := Classical.byContradiction hx
    subst y
    exact h
  | symbol _ => exact False.elim (hx trivial)
  | pair a b ih₁ ih₂ =>
    simp only [Term.subst_pair, Term.pair.injEq] at h
    by_cases ha : Term.Absent x a
    · exact ih₂ h.2 (fun hb => hx ⟨ha,hb⟩)
    · exact ih₁ h.1 ha

/-- If a variable is sent to a variable, its multiplicity is bounded by
the multiplicity of that image after substitution. -/
theorem count_le_subst {ρ : Nat → Term Symbol} {x y : Nat}
    (he : ρ x = .var y) (t : Term Symbol) :
    countVar x t ≤ countVar y (t.subst ρ) := by
  induction t with
  | var z =>
    by_cases hz : x = z
    · subst z
      simp [countVar, he]
    · simp [countVar, hz]
  | symbol _ => exact Nat.le_refl 0
  | pair a b ih₁ ih₂ =>
    simp only [countVar, Term.subst_pair]
    omega

/-- If two terms are mutual substitution instances, linearity of either
implies linearity of the other. -/
theorem linear_of_mutual {a b : Term Symbol} (ρ σ : Nat → Term Symbol)
    (hab : a.subst ρ = b) (hba : b.subst σ = a) (ha : Linear a) : Linear b := by
  apply (linear_iff_count b).mpr
  intro x
  by_cases hz : countVar x b = 0
  · omega
  · have hr : b.subst (fun z => (σ z).subst ρ) = b := by
      rw [← Term.subst_comp, hba, hab]
    have he := subst_eq_on_occ hr x (fun h => hz ((absent_iff_count_zero x b).mp h))
    cases hσ : σ x with
    | var y =>
      have hc := count_le_subst hσ b
      rw [hba] at hc
      have hb := (linear_iff_count a).mp ha y
      omega
    | symbol s =>
      rw [hσ] at he
      cases he
    | pair s t =>
      rw [hσ] at he
      cases he

/-- Every principal middle instance of fresh linear patterns is linear. -/
theorem principal_middle_linear {a b : Term Symbol} {μ : Nat → Term Symbol}
    (ha : Linear a) (hb : Linear b) (hd : Disjoint a b)
    (hm : Principal [(a,b)] μ) : Linear (a.subst μ) := by
  have he := ((solves_cons_iff a b [] μ).mp hm.1).1
  obtain ⟨c,hc⟩ := overlay_exists he
  obtain ⟨ν,hνa,hνb⟩ := hc.realize ha hb hd
  have hn : Solves [(a,b)] ν :=
    (solves_cons_iff a b [] ν).mpr ⟨hνa.trans hνb.symm, by simp [Solves]⟩
  obtain ⟨θ,hθ⟩ := hm.2 ν hn
  have hf : a.subst ν = (a.subst μ).subst θ := by
    rw [Term.subst_comp]
    exact Term.subst_congr_of_absent fun x _ => hθ x
  exact linear_of_mutual μ θ (hc.agrees μ he) (hf.symm.trans hνa)
    (overlay_linear hc ha hb hd)

/-- Full output linearity and variable-depth-profile preservation for
a binary principal product. -/
theorem principal_flow_profile {u v s t : Term Symbol} {μ : Nat → Term Symbol}
    (hleft : Profile u v) (hright : Profile s t)
    (hv : Linear v) (hs : Linear s) (hd : Disjoint v s)
    (hm : Principal [(v,s)] μ) :
    Linear (u.subst μ) ∧ Linear (t.subst μ) ∧ Profile (u.subst μ) (t.subst μ) := by
  have he := ((solves_cons_iff v s [] μ).mp hm.1).1
  have hl := hleft.subst μ
  have hr := hright.subst μ
  rw [← he] at hr
  have hmid := principal_middle_linear hv hs hd hm
  exact ⟨hl.symm.linear hmid, hr.linear hmid, hl.trans hr⟩

/-- Arbitrarily many globally solved links preserve the complete
variable-depth profile, even without linearity or principality. -/
theorem path_profile (p : Path Symbol) (hp : p.allRules Profile)
    (ρ : Nat → Term Symbol) (hρ : Solves p.equations ρ) :
    Profile (p.first.subst ρ) (p.last.subst ρ) := by
  induction p with
  | one a b => exact hp.subst ρ
  | cons a b p ih =>
    obtain ⟨he,ht⟩ := (solves_cons_iff b p.first p.equations ρ).mp hρ
    have hf := hp.1.subst ρ
    rw [he] at hf
    exact hf.trans (ih hp.2 ht)

end ResourceClosure
end TranscendentalSyntax
