import TranscendentalSyntax.Width.Chains.Sharpness
import TranscendentalSyntax.Terms.Unification.TotalExecutableUnifier
import TranscendentalSyntax.Terms.Unification.StagedUnification

/-!
# Closure of arbitrary principal paths at cap two

Use the repository's certified solver and staged-unification theorem.
Solving a tail cannot consume the variables of a fresh head: by
principality, any reassignment of the head variables can be realized
by postsubstitution while fixing the solved tail endpoint. This proves
disjointness without assuming a particular normal form for unifiers.
-/

namespace TranscendentalSyntax
namespace ResourceClosure

open ResourceOverlay ResourcePath FiniteUnification

universe u
variable {Symbol : Type u}

theorem measure_ones (d : Nat) (t : Term Symbol) :
    measure (fun _ _ => 1) d t = holes t := by
  induction t generalizing d with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ => simp only [measure, holes, ih₁ (d+1), ih₂ (d+1)]

theorem Profile.holes_eq {a b : Term Symbol} (h : Profile a b) : holes a = holes b := by
  have he := h (fun _ _ => 1)
  rwa [measure_ones, measure_ones] at he

theorem principal_exists {eqs : List (Equation Symbol)}
    (h : ∃ ρ, Solves eqs ρ) : ∃ μ, Principal eqs μ := by
  classical
  cases TotalExecutableUnifier.solve eqs with
  | solved μ cert => exact ⟨μ, cert.principal⟩
  | impossible refutation =>
    obtain ⟨ρ, hρ⟩ := h
    exact False.elim (refutation ρ hρ)

/-- Principal choices have mutually instantiable results on every term. -/
theorem principal_mutual {eqs : List (Equation Symbol)} {μ ν : Nat → Term Symbol}
    (hm : Principal eqs μ) (hn : Principal eqs ν) (t : Term Symbol) :
    ∃ θ σ : Nat → Term Symbol,
      (t.subst μ).subst θ = t.subst ν ∧ (t.subst ν).subst σ = t.subst μ := by
  obtain ⟨θ,hθ⟩ := hm.2 ν hn.1
  obtain ⟨σ,hσ⟩ := hn.2 μ hm.1
  exact ⟨θ,σ,(FactorsThrough.subst_eq hθ t).symm,(FactorsThrough.subst_eq hσ t).symm⟩

/-- The head is independent of the solved tail. A postsubstitution
can reassign the head arbitrarily while keeping the tail endpoint fixed. -/
theorem independent_head (p : Path Symbol) (a : Term Symbol)
    (hd : ∀ x, ¬ Term.Absent x a → p.allAbsent x)
    {ν : Nat → Term Symbol} (hn : Principal p.equations ν)
    (τ : Nat → Term Symbol) :
    ∃ θ : Nat → Term Symbol,
      (a.subst ν).subst θ = a.subst τ ∧
      (p.first.subst ν).subst θ = p.first.subst ν := by
  classical
  let ρ : Nat → Term Symbol := fun x => if Term.Absent x a then ν x else τ x
  have ha : a.subst ρ = a.subst τ := by
    apply Term.subst_congr_of_absent
    intro x hx
    simp [ρ,hx]
  have hp : ∀ x, ¬ p.allAbsent x → ρ x = ν x := by
    intro x hx
    have he : Term.Absent x a := Classical.byContradiction fun hh => hx (hd x hh)
    simp [ρ,he]
  obtain ⟨hf,_,he⟩ := p.congr_on hp
  obtain ⟨θ,hθ⟩ := hn.2 ρ (he.mpr hn.1)
  exact ⟨θ,(FactorsThrough.subst_eq hθ a).symm.trans ha,
    (FactorsThrough.subst_eq hθ p.first).symm.trans hf⟩

theorem independent_head_linear (p : Path Symbol) (a : Term Symbol)
    (hd : ∀ x, ¬ Term.Absent x a → p.allAbsent x)
    {ν : Nat → Term Symbol} (hn : Principal p.equations ν) (ha : Linear a) :
    Linear (a.subst ν) ∧ holes (a.subst ν) = holes a := by
  obtain ⟨θ,he,_⟩ := independent_head p a hd hn Term.var
  rw [Term.subst_id] at he
  exact ⟨linear_of_mutual ν θ rfl he ha,(holes_eq_of_instances ν θ rfl he).symm⟩

theorem independent_head_disjoint (p : Path Symbol) (a : Term Symbol)
    (hd : ∀ x, ¬ Term.Absent x a → p.allAbsent x)
    {ν : Nat → Term Symbol} (hn : Principal p.equations ν) :
    Disjoint (a.subst ν) (p.first.subst ν) := by
  intro x hx
  by_cases hy : Term.Absent x (p.first.subst ν)
  · exact hy
  · obtain ⟨θ,ha,hf⟩ := independent_head p a hd hn (fun _ => .var (x+1))
    have hfix := subst_eq_on_occ hf x hy
    have hcount := count_le_subst hfix (a.subst ν)
    rw [ha] at hcount
    have hab : Term.Absent x (a.subst fun _ => .var (x+1)) :=
      Term.absent_subst_var (fun _ _ => by omega)
    have hz := (absent_iff_count_zero _ _).mp hab
    have hpos : countVar x (a.subst ν) ≠ 0 := fun h => hx ((absent_iff_count_zero _ _).mpr h)
    exfalso
    omega

/-- The sharp bound preserves any cap at most two. -/
theorem resourceBound_cap {m n k : Nat} (hk : k ≤ 2) (hm : m ≤ k) (hn : n ≤ k) :
    resourceBound m n ≤ k := by
  unfold resourceBound
  split <;> omega

/-- A source flow is linear, balanced in profile, and capped. -/
def cappedRule (k : Nat) (a b : Term Symbol) : Prop :=
    Linear a ∧ Linear b ∧ Profile a b ∧ holes a ≤ k ∧ holes b ≤ k

theorem capped_product {k : Nat} (hk : k ≤ 2)
    {u v s t : Term Symbol} (hl : cappedRule k u v) (hr : cappedRule k s t)
    (hd : Disjoint v s) {μ : Nat → Term Symbol} (hm : Principal [(v,s)] μ) :
    cappedRule k (u.subst μ) (t.subst μ) := by
  obtain ⟨ha,hb,hprof⟩ := principal_flow_profile hl.2.2.1 hr.2.2.1 hl.2.1 hr.1 hd hm
  have hmiddle := principal_middle_holes hl.2.1 hr.1 hd hm
  have hcap := Nat.le_trans hmiddle (resourceBound_cap hk hl.2.2.2.2 hr.2.2.2.1)
  have hu := (hl.2.2.1.subst μ).holes_eq
  refine ⟨ha,hb,hprof,by omega,?_⟩
  rw [← hprof.holes_eq]
  omega

/-- Every principal choice preserves a previously established capped
endpoint property. -/
theorem capped_of_principal {k : Nat} {eqs : List (Equation Symbol)}
    {μ ν : Nat → Term Symbol} (hm : Principal eqs μ) (hn : Principal eqs ν)
    {a b : Term Symbol} (h : cappedRule k (a.subst ν) (b.subst ν))
    (hp : Profile (a.subst μ) (b.subst μ)) :
    cappedRule k (a.subst μ) (b.subst μ) := by
  obtain ⟨θ,σ,ha,h'a⟩ := principal_mutual hn hm a
  obtain ⟨θ',σ',hb,h'b⟩ := principal_mutual hn hm b
  exact ⟨linear_of_mutual θ σ ha h'a h.1,linear_of_mutual θ' σ' hb h'b h.2.1,
    hp, by rw [← holes_eq_of_instances θ σ ha h'a]; exact h.2.2.2.1,
    by rw [← holes_eq_of_instances θ' σ' hb h'b]; exact h.2.2.2.2⟩

/-- **Theorem 3.1(3)** (Paper IV at e2082f50, RES-011) with Lemma 2.7
(RES-008), along a path of any length: every principal endpoint pair is
again linear, balanced and of rank at most `k`, for `k ≤ 2`. -/
theorem principal_path_cap {k : Nat} (hk : k ≤ 2) (p : Path Symbol)
    (hs : p.freshScopes) (hp : p.allRules (cappedRule k))
    {μ : Nat → Term Symbol} (hm : Principal p.equations μ) :
    cappedRule k (p.first.subst μ) (p.last.subst μ) := by
  have hprof := path_profile p (p.allRules_mono (fun _ _ h => h.2.2.1) hp) μ hm.1
  induction p generalizing μ with
  | one a b =>
    have hi : Principal (Path.one a b).equations Term.var := principal_empty
    have hcap : cappedRule k ((Path.one a b).first.subst Term.var)
        ((Path.one a b).last.subst Term.var) := by
      change cappedRule k (a.subst Term.var) (b.subst Term.var)
      rw [Term.subst_id,Term.subst_id]
      exact hp
    exact capped_of_principal hm hi hcap hprof
  | cons a b p ih =>
    obtain ⟨hd,hs'⟩ := hs
    obtain ⟨hab,hp'⟩ := hp
    obtain ⟨he,ht⟩ := (solves_cons_iff b p.first p.equations μ).mp hm.1
    obtain ⟨ν,hn⟩ := principal_exists ⟨μ,ht⟩
    have htail := ih hs' hp' hn
      (path_profile p (p.allRules_mono (fun _ _ h => h.2.2.1) hp') ν hn.1)
    have hda : ∀ x, ¬ Term.Absent x a → p.allAbsent x :=
      fun x hx => hd x fun hh => hx hh.1
    have hdb : ∀ x, ¬ Term.Absent x b → p.allAbsent x :=
      fun x hx => hd x fun hh => hx hh.2
    obtain ⟨hla,hca⟩ := independent_head_linear p a hda hn hab.1
    obtain ⟨hlb,hcb⟩ := independent_head_linear p b hdb hn hab.2.1
    have hhead : cappedRule k (a.subst ν) (b.subst ν) :=
      ⟨hla,hlb,hab.2.2.1.subst ν,by rw [hca]; exact hab.2.2.2.1,
        by rw [hcb]; exact hab.2.2.2.2⟩
    have hdis := independent_head_disjoint p b hdb hn
    obtain ⟨θ,hθ⟩ := hn.2 μ ht
    have hlink : Solves [(b.subst ν,p.first.subst ν)] θ := by
      apply (solves_cons_iff _ _ [] θ).mpr
      constructor
      · rw [← FactorsThrough.subst_eq hθ b, ← FactorsThrough.subst_eq hθ p.first]
        exact he
      · intro e he
        cases he
    obtain ⟨τ,hτ⟩ := principal_exists ⟨θ,hlink⟩
    have hcomp := capped_product hk hhead htail hdis hτ
    have hstage : Principal (p.equations ++ [(b,p.first)]) (compose ν τ) :=
      hn.compose_append (show Principal (transform ν [(b,p.first)]) τ from hτ)
    have hwhole : Principal (Path.cons a b p).equations (compose ν τ) := by
      apply (principal_congr_mem (fun e => ?_) _).mp hstage
      change e ∈ p.equations ++ [(b,p.first)] ↔ e ∈ (b,p.first)::p.equations
      simp [List.mem_append, or_comm]
    have hcap : cappedRule k ((Path.cons a b p).first.subst (compose ν τ))
        ((Path.cons a b p).last.subst (compose ν τ)) := by
      change cappedRule k (a.subst (compose ν τ)) (p.last.subst (compose ν τ))
      rw [Term.subst_comp,Term.subst_comp] at hcomp
      exact hcomp
    exact capped_of_principal hm hwhole hcap hprof


/-- The sharp bound is attained by an actual certified principal unifier,
not only a structural overlay. Identity flows on the two input terms
are linear and have the same variable-depth profile on both sides. -/
theorem sharp_principal (m n : Nat) :
    ∃ a b : Term Unit, ∃ μ : Nat → Term Unit,
      Linear a ∧ Linear b ∧ Disjoint a b ∧ Principal [(a,b)] μ ∧
      holes a = m ∧ holes b = n ∧ holes (a.subst μ) = resourceBound m n := by
  obtain ⟨a,b,c,ha,hb,hd,hc,ham,hbn,hcB⟩ := sharp_overlay m n
  obtain ⟨ν,hνa,hνb⟩ := hc.realize ha hb hd
  have hν : Solves [(a,b)] ν :=
    (solves_cons_iff a b [] ν).mpr ⟨hνa.trans hνb.symm, by simp [Solves]⟩
  obtain ⟨μ,hm⟩ := principal_exists ⟨ν,hν⟩
  have he := ((solves_cons_iff a b [] μ).mp hm.1).1
  obtain ⟨θ,hθ⟩ := hm.2 ν hν
  have hf := FactorsThrough.subst_eq hθ a
  have hcounts := holes_eq_of_instances μ θ (hc.agrees μ he) (hf.symm.trans hνa)
  exact ⟨a,b,μ,ha,hb,hd,hm,ham,hbn,hcounts.symm.trans hcB⟩

end ResourceClosure
end TranscendentalSyntax
