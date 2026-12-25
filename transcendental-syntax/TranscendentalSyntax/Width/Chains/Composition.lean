import TranscendentalSyntax.Width.Chains.PathClosure

/-!
# The composition bound, with ranks as numbers of distinct variables

Paper IV, Theorem 3.1 (*Composition bound*, RES-011). The rank of a flow is its number of
distinct variables (Definition 2.3, `distinctVars`). On a balanced flow it is the number of
occurrences of variables in either argument (`distinctVars_balanced`), which the overlay bounds
of `Overlay.lean` count. A flow `[c⁻(a), d⁺(b)]` is given here by its two arguments `a` and `b`,
and a path of flows by a `ResourcePath.Path`, whose equations are the links of consecutive flows;
the symbols play no part in the statements.

* `product_bound`: Theorem 3.1(1). The principal product of two balanced flows with no common
  variable is balanced, of rank at most `resourceBound k l`, that is `0` if `k` or `l` is `0` and
  `max(k, l, k + l - 2)` otherwise.
* `product_bound_attained`: Theorem 3.1(2). Over any alphabet with a symbol, for all `k` and `l`
  there are such flows whose principal product has rank exactly `resourceBound k l`, for every
  principal unifier. With `k = l = 3` the rank is `4`.
* `product_excess`, `principal_path_excess`: Theorem 3.1(3). The excess over `2` is subadditive,
  and the principal product of `n ≥ 1` balanced flows, when it is defined, is a balanced flow of
  rank at most `2 + Σ_j max(0, rk E_j - 2)` (`pathExcess`). The proof is an induction along the
  path, which unifies the links in stages with the core's `Principal.compose_append`, as
  `principal_path_cap` does for the caps `1` and `2`.
* `principal_path_rank_cap`: the balanced flows of rank at most `1`, and those of rank at most
  `2`, are closed under principal products along paths.
-/

namespace TranscendentalSyntax
namespace ResourceClosure

open ResourceOverlay ResourcePath FiniteUnification

universe u
variable {Symbol : Type u}

/-! ## Ranks as numbers of distinct variables -/

/-- The number of distinct variables of two terms: the rank of a flow with these two
arguments (Paper IV, Definition 2.3). -/
def distinctVars (a b : Term Symbol) : Nat := (occurrences a ++ occurrences b).eraseDups.length

theorem countVar_eq_count (x : Nat) (t : Term Symbol) :
    countVar x t = (occurrences t).count x := by
  induction t with
  | var y =>
    by_cases h : x = y
    · subst h
      simp [countVar,occurrences]
    · have h' : ¬ (y == x) = true := by simpa using Ne.symm h
      simp [countVar,occurrences,h,List.count_cons,h']
  | symbol _ => simp [countVar,occurrences]
  | pair a b iha ihb => simp only [countVar,occurrences,List.count_append,iha,ihb]

theorem holes_eq_length (t : Term Symbol) : holes t = (occurrences t).length := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b iha ihb => simp only [holes,occurrences,List.length_append,iha,ihb]

theorem absent_iff_not_mem (x : Nat) (t : Term Symbol) :
    Term.Absent x t ↔ x ∉ occurrences t := by
  induction t with
  | var y =>
    simp only [Term.Absent,occurrences,List.mem_singleton]
    exact ⟨fun h h' => h h'.symm,fun h h' => h h'.symm⟩
  | symbol _ => simp [Term.Absent,occurrences]
  | pair a b iha ihb => simp only [Term.Absent,occurrences,List.mem_append,iha,ihb,not_or]

/-- A linear term has distinct variables. -/
theorem linear_nodup {t : Term Symbol} (h : Linear t) : (occurrences t).Nodup := by
  induction t with
  | var _ => simp [occurrences]
  | symbol _ => simp [occurrences]
  | pair a b iha ihb =>
    obtain ⟨ha,hb,hd⟩ := h
    simp only [occurrences]
    refine List.nodup_append.mpr ⟨iha ha,ihb hb,?_⟩
    intro x hx y hy hxy
    subst hxy
    exact (absent_iff_not_mem x b).mp (hd x (fun h => (absent_iff_not_mem x a).mp h hx)) hy

/-- The variables of the second term of a profile are variables of the first. -/
theorem Profile.occurrences_subset {a b : Term Symbol} (h : Profile a b) :
    occurrences b ⊆ occurrences a := by
  intro x hx
  have hb : 0 < (occurrences b).count x := List.count_pos_iff.mpr hx
  rw [← countVar_eq_count,← h.count_eq x,countVar_eq_count] at hb
  exact List.count_pos_iff.mp hb

theorem eraseDups_of_nodup {l : List Nat} (h : l.Nodup) : l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.eraseDups_cons]
    have ha : a ∉ l := (List.nodup_cons.mp h).1
    have hf : l.filter (fun b => !b == a) = l := by
      apply List.filter_eq_self.mpr
      intro b hb
      have : b ≠ a := fun e => ha (e ▸ hb)
      simpa using this
    rw [hf,ih (List.nodup_cons.mp h).2]

theorem removeAll_of_subset {l l' : List Nat} (h : l' ⊆ l) : l'.removeAll l = [] := by
  unfold List.removeAll
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  simpa using h hx

/-- **On a balanced flow the rank is the number of occurrences of variables in the left
argument** (Paper IV, the remark after Definition 2.3). -/
theorem distinctVars_balanced {a b : Term Symbol} (hl : Linear a) (hp : Profile a b) :
    distinctVars a b = holes a := by
  unfold distinctVars
  rw [List.eraseDups_append,eraseDups_of_nodup (linear_nodup hl),
    removeAll_of_subset hp.occurrences_subset,List.eraseDups_nil,List.append_nil,
    holes_eq_length]

/-- A balanced flow (Paper IV, Definition 2.3), given by its two arguments: both are linear and
have the same variables at the same depths. -/
def balancedFlow (a b : Term Symbol) : Prop := Linear a ∧ Linear b ∧ Profile a b

theorem cappedRule_iff {k : Nat} {a b : Term Symbol} :
    cappedRule k a b ↔ balancedFlow a b ∧ distinctVars a b ≤ k := by
  constructor
  · rintro ⟨ha,hb,hp,hk,_⟩
    exact ⟨⟨ha,hb,hp⟩,by rw [distinctVars_balanced ha hp]; exact hk⟩
  · rintro ⟨⟨ha,hb,hp⟩,hk⟩
    rw [distinctVars_balanced ha hp] at hk
    exact ⟨ha,hb,hp,hk,by rw [← hp.holes_eq]; exact hk⟩

/-! ## Two flows: Theorem 3.1(1) and the first claim of (3) -/

/-- **Theorem 3.1(1) of Paper IV** (*Composition bound*, RES-011). Let `[a⁻(u), b⁺(v)]` and
`[b⁻(s), c⁺(t)]` be balanced flows of ranks `k` and `l` with no common variable (for balanced
flows it is the same as for `v` and `s` to have none), such that `v` and `s` unify, and let `μ`
be a principal unifier of `v ≐ s`. Their principal product `[a⁻(u[μ]), c⁺(t[μ])]` is balanced,
of rank at most `0` if `k` or `l` is `0`, and at most `max(k, l, k + l - 2)` otherwise. -/
theorem product_bound {u v s t : Term Symbol} {μ : Nat → Term Symbol}
    (h₁ : balancedFlow u v) (h₂ : balancedFlow s t) (hd : Disjoint v s)
    (hm : Principal [(v,s)] μ) :
    balancedFlow (u.subst μ) (t.subst μ) ∧
      distinctVars (u.subst μ) (t.subst μ) ≤
        resourceBound (distinctVars u v) (distinctVars s t) := by
  obtain ⟨hlu,hlt,hp⟩ := principal_flow_profile h₁.2.2 h₂.2.2 h₁.2.1 h₂.1 hd hm
  refine ⟨⟨hlu,hlt,hp⟩,?_⟩
  have hmid := principal_middle_holes h₁.2.1 h₂.1 hd hm
  rw [distinctVars_balanced hlu hp,distinctVars_balanced h₁.1 h₁.2.2,
    distinctVars_balanced h₂.1 h₂.2.2,(h₁.2.2.subst μ).holes_eq,h₁.2.2.holes_eq]
  exact hmid

theorem resourceBound_excess {m n r : Nat} (h : r ≤ resourceBound m n) :
    r - 2 ≤ (m - 2) + (n - 2) := by
  unfold resourceBound at h
  split at h <;> omega

/-- **The excess over `2` is subadditive** (Paper IV, Theorem 3.1(3)): with the flows of
`product_bound`, `max(0, rk E - 2) ≤ max(0, k - 2) + max(0, l - 2)`. -/
theorem product_excess {u v s t : Term Symbol} {μ : Nat → Term Symbol}
    (h₁ : balancedFlow u v) (h₂ : balancedFlow s t) (hd : Disjoint v s)
    (hm : Principal [(v,s)] μ) :
    distinctVars (u.subst μ) (t.subst μ) - 2 ≤
      (distinctVars u v - 2) + (distinctVars s t - 2) :=
  resourceBound_excess (product_bound h₁ h₂ hd hm).2

/-! ## The bound is attained: Theorem 3.1(2) -/

/-- The terms over `Unit` as terms over any alphabet, with `()` sent to the symbol `c`. -/
def ofUnit (c : Symbol) : Term Unit → Term Symbol
  | .var x => .var x
  | .symbol _ => .symbol c
  | .pair a b => .pair (ofUnit c a) (ofUnit c b)

theorem holes_ofUnit (c : Symbol) (t : Term Unit) : holes (ofUnit c t) = holes t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b iha ihb => simp only [ofUnit,holes,iha,ihb]

theorem countVar_ofUnit (c : Symbol) (x : Nat) (t : Term Unit) :
    countVar x (ofUnit c t) = countVar x t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b iha ihb => simp only [ofUnit,countVar,iha,ihb]

theorem linear_ofUnit (c : Symbol) {t : Term Unit} (h : Linear t) : Linear (ofUnit c t) := by
  apply (linear_iff_count _).mpr
  intro x
  rw [countVar_ofUnit]
  exact (linear_iff_count t).mp h x

theorem disjoint_ofUnit (c : Symbol) {a b : Term Unit} (h : Disjoint a b) :
    Disjoint (ofUnit c a) (ofUnit c b) := by
  intro x hx
  rw [absent_iff_count_zero,countVar_ofUnit] at hx ⊢
  rw [← absent_iff_count_zero] at hx ⊢
  exact h x hx

theorem overlay_ofUnit (c : Symbol) {a b d : Term Unit} (h : Overlay a b d) :
    Overlay (ofUnit c a) (ofUnit c b) (ofUnit c d) := by
  induction h with
  | left x t => exact Overlay.left x _
  | right t y => exact Overlay.right _ y
  | symbol _ => exact Overlay.symbol c
  | pair _ _ ih₁ ih₂ => exact Overlay.pair ih₁ ih₂

/-- Every principal unifier of two linear terms with no common variable lays them over each
other: the unified term has the occurrences of variables of their overlay. -/
theorem principal_overlay_holes {a b d : Term Symbol} {μ : Nat → Term Symbol}
    (hc : Overlay a b d) (ha : Linear a) (hb : Linear b) (hd : Disjoint a b)
    (hμ : Principal [(a,b)] μ) : holes (a.subst μ) = holes d := by
  have he := ((solves_cons_iff a b [] μ).mp hμ.1).1
  obtain ⟨ν,hνa,hνb⟩ := hc.realize ha hb hd
  have hν : Solves [(a,b)] ν :=
    (solves_cons_iff a b [] ν).mpr ⟨hνa.trans hνb.symm,by simp [Solves]⟩
  obtain ⟨θ,hθ⟩ := hμ.2 ν hν
  have hfactor : a.subst ν = (a.subst μ).subst θ := by
    rw [Term.subst_comp]
    apply Term.subst_congr_of_absent
    intro x _
    exact hθ x
  exact (holes_eq_of_instances μ θ (hc.agrees μ he) (hfactor.symm.trans hνa)).symm

/-- **Theorem 3.1(2) of Paper IV** (*Composition bound*, RES-011): the bound is attained. Over
any alphabet with a symbol `c`, for all `k, l ≥ 0` there are balanced flows `[a⁻(v), b⁺(v)]` and
`[b⁻(s), c⁺(s)]`, of ranks `k` and `l`, with no common variable, such that `v` and `s` unify, and
whose principal product has rank exactly `resourceBound k l` for every principal unifier. As in
the paper's proof, they are flows whose two arguments are equal. -/
theorem product_bound_attained (c : Symbol) (k l : Nat) :
    ∃ v s : Term Symbol, balancedFlow v v ∧ balancedFlow s s ∧ Disjoint v s ∧
      distinctVars v v = k ∧ distinctVars s s = l ∧ (∃ μ, Principal [(v,s)] μ) ∧
      ∀ μ, Principal [(v,s)] μ → distinctVars (v.subst μ) (s.subst μ) = resourceBound k l := by
  obtain ⟨a,b,d,ha,hb,hd,hc,hak,hbl,hdB⟩ := sharp_overlay k l
  have hv : Linear (ofUnit c a) := linear_ofUnit c ha
  have hs : Linear (ofUnit c b) := linear_ofUnit c hb
  have hds : Disjoint (ofUnit c a) (ofUnit c b) := disjoint_ofUnit c hd
  have hov := overlay_ofUnit c hc
  refine ⟨ofUnit c a,ofUnit c b,⟨hv,hv,fun _ => rfl⟩,⟨hs,hs,fun _ => rfl⟩,hds,?_,?_,?_,?_⟩
  · rw [distinctVars_balanced hv (fun _ => rfl),holes_ofUnit,hak]
  · rw [distinctVars_balanced hs (fun _ => rfl),holes_ofUnit,hbl]
  · obtain ⟨ν,hνa,hνb⟩ := hov.realize hv hs hds
    exact principal_exists ⟨ν,(solves_cons_iff _ _ [] ν).mpr ⟨hνa.trans hνb.symm,by simp [Solves]⟩⟩
  · intro μ hm
    have he := ((solves_cons_iff _ _ [] μ).mp hm.1).1
    have hlin := principal_middle_linear hv hs hds hm
    rw [← he,distinctVars_balanced hlin (fun _ => rfl),principal_overlay_holes hov hv hs hds hm,
      holes_ofUnit,hdB]

/-- **Two flows of rank `3` can give rank `4`** (Paper IV, Theorem 3.1(3)). -/
theorem rank_three_gives_four (c : Symbol) :
    ∃ v s : Term Symbol, balancedFlow v v ∧ balancedFlow s s ∧ Disjoint v s ∧
      distinctVars v v = 3 ∧ distinctVars s s = 3 ∧ (∃ μ, Principal [(v,s)] μ) ∧
      ∀ μ, Principal [(v,s)] μ → distinctVars (v.subst μ) (s.subst μ) = 4 :=
  product_bound_attained c 3 3

/-! ## Paths: Theorem 3.1(3) -/

/-- The sum over the flows of a path of their excess `max(0, rk E_j - 2)` over `2`. -/
def pathExcess : Path Symbol → Nat
  | .one a b => distinctVars a b - 2
  | .cons a b p => (distinctVars a b - 2) + pathExcess p

/-- The step of the induction along a path: a balanced head with `m` occurrences of variables
and a tail capped at `2 + K` give a product capped at `2 + (max(0, m - 2) + K)`. -/
theorem excess_product {m K : Nat} {u v s t : Term Symbol}
    (hl : balancedFlow u v) (hlm : holes u = m)
    (hr : cappedRule (2 + K) s t) (hd : Disjoint v s) {μ : Nat → Term Symbol}
    (hm : Principal [(v,s)] μ) :
    cappedRule (2 + ((m - 2) + K)) (u.subst μ) (t.subst μ) := by
  obtain ⟨hlu,hlt,hp⟩ := principal_flow_profile hl.2.2 hr.2.2.1 hl.2.1 hr.1 hd hm
  have hmid := principal_middle_holes hl.2.1 hr.1 hd hm
  have hu := (hl.2.2.subst μ).holes_eq
  have huv := hl.2.2.holes_eq
  have hs := hr.2.2.2.1
  have hb : resourceBound (holes v) (holes s) ≤ 2 + ((m - 2) + K) := by
    unfold resourceBound
    split <;> omega
  refine ⟨hlu,hlt,hp,by omega,?_⟩
  rw [← hp.holes_eq]
  omega

/-- The induction along a path behind `principal_path_excess`: the principal product is capped
at `2 + pathExcess p`. -/
theorem principal_path_capped (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules balancedFlow) {μ : Nat → Term Symbol} (hm : Principal p.equations μ) :
    cappedRule (2 + pathExcess p) (p.first.subst μ) (p.last.subst μ) := by
  have hprof := path_profile p (p.allRules_mono (fun _ _ h => h.2.2) hp) μ hm.1
  induction p generalizing μ with
  | one a b =>
    have hi : Principal (Path.one a b).equations Term.var := principal_empty
    have hcap : cappedRule (2 + pathExcess (Path.one a b))
        ((Path.one a b).first.subst Term.var) ((Path.one a b).last.subst Term.var) := by
      change cappedRule (2 + (distinctVars a b - 2)) (a.subst Term.var) (b.subst Term.var)
      rw [Term.subst_id,Term.subst_id,distinctVars_balanced hp.1 hp.2.2]
      refine ⟨hp.1,hp.2.1,hp.2.2,by omega,?_⟩
      rw [← hp.2.2.holes_eq]
      omega
    exact capped_of_principal hm hi hcap hprof
  | cons a b p ih =>
    obtain ⟨hd,hs'⟩ := hs
    obtain ⟨hab,hp'⟩ := hp
    obtain ⟨he,ht⟩ := (solves_cons_iff b p.first p.equations μ).mp hm.1
    obtain ⟨ν,hn⟩ := principal_exists ⟨μ,ht⟩
    have htail := ih hs' hp' hn
      (path_profile p (p.allRules_mono (fun _ _ h => h.2.2) hp') ν hn.1)
    have hda : ∀ x, ¬ Term.Absent x a → p.allAbsent x :=
      fun x hx => hd x fun hh => hx hh.1
    have hdb : ∀ x, ¬ Term.Absent x b → p.allAbsent x :=
      fun x hx => hd x fun hh => hx hh.2
    obtain ⟨hla,hca⟩ := independent_head_linear p a hda hn hab.1
    obtain ⟨hlb,_⟩ := independent_head_linear p b hdb hn hab.2.1
    have hhead : balancedFlow (a.subst ν) (b.subst ν) := ⟨hla,hlb,hab.2.2.subst ν⟩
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
    have hcomp := excess_product hhead hca htail hdis hτ
    have hstage : Principal (p.equations ++ [(b,p.first)]) (compose ν τ) :=
      hn.compose_append (show Principal (transform ν [(b,p.first)]) τ from hτ)
    have hwhole : Principal (Path.cons a b p).equations (compose ν τ) := by
      apply (principal_congr_mem (fun e => ?_) _).mp hstage
      change e ∈ p.equations ++ [(b,p.first)] ↔ e ∈ (b,p.first)::p.equations
      simp [List.mem_append,or_comm]
    have hcap : cappedRule (2 + pathExcess (Path.cons a b p))
        ((Path.cons a b p).first.subst (compose ν τ))
        ((Path.cons a b p).last.subst (compose ν τ)) := by
      change cappedRule (2 + ((distinctVars a b - 2) + pathExcess p))
        (a.subst (compose ν τ)) (p.last.subst (compose ν τ))
      rw [distinctVars_balanced hab.1 hab.2.2]
      rw [Term.subst_comp,Term.subst_comp] at hcomp
      exact hcomp
    exact capped_of_principal hm hwhole hcap hprof

/-- **Theorem 3.1(3) of Paper IV** (*Composition bound*, RES-011), for `n ≥ 1` flows: the
principal product of balanced flows `E_1, …, E_n`, renamed apart, when it is defined, is a
balanced flow of rank at most `2 + Σ_j max(0, rk E_j - 2)`, for every principal unifier `μ` of
the links of consecutive flows. -/
theorem principal_path_excess (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules balancedFlow) {μ : Nat → Term Symbol} (hm : Principal p.equations μ) :
    balancedFlow (p.first.subst μ) (p.last.subst μ) ∧
      distinctVars (p.first.subst μ) (p.last.subst μ) ≤ 2 + pathExcess p :=
  cappedRule_iff.mp (principal_path_capped p hs hp hm)

/-- **The balanced flows of rank at most `1`, and those of rank at most `2`, are closed under
principal products along paths** (Paper IV, Theorem 3.1(3)), with the rank as the number of
distinct variables (`principal_path_cap`). -/
theorem principal_path_rank_cap {k : Nat} (hk : k ≤ 2) (p : Path Symbol) (hs : p.freshScopes)
    (hp : p.allRules fun a b => balancedFlow a b ∧ distinctVars a b ≤ k)
    {μ : Nat → Term Symbol} (hm : Principal p.equations μ) :
    balancedFlow (p.first.subst μ) (p.last.subst μ) ∧
      distinctVars (p.first.subst μ) (p.last.subst μ) ≤ k :=
  cappedRule_iff.mp (principal_path_cap hk p hs
    (p.allRules_mono (fun _ _ h => cappedRule_iff.mpr h) hp) hm)

end ResourceClosure
end TranscendentalSyntax
