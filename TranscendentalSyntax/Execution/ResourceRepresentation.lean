import TranscendentalSyntax.Execution.ResourceScannerPrincipal

/-!
# Finite ground-relation representations require exponentially many holes

A general template lemma uses two ground instances: the constant
grounding forces all template pairs to be explicit, and a sufficiently
large payload at every template hole forces at least one pattern hole
there. No infinite alphabet or linearity assumption is needed for the
occurrence-count inequality.
-/
namespace TranscendentalSyntax
namespace ResourceRepresentation

open ResourceOverlay

universe u
variable {Symbol : Type u}

def GroundSub (ρ : Nat → Term Symbol) : Prop := ∀ x, holes (ρ x) = 0

theorem ground_const (c : Symbol) : GroundSub (fun _ => Term.symbol c) :=
  fun _ => rfl

theorem holes_zero_subst (t : Term Symbol) (ρ : Nat → Term Symbol)
    (h : holes t = 0) : t.subst ρ = t := by
  induction t with
  | var x => cases h
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    change holes a + holes b = 0 at h
    rw [Term.subst_pair,ih₁ (by omega),ih₂ (by omega)]

/-- The two-test lemma: soundness on the constant grounding ensures
the template's pair skeleton; coverage of the large-payload instance
forces a hole under every template variable position. -/
theorem template_demand (s t : Term Symbol) (c : Symbol)
    (ρ σ : Nat → Term Symbol) (big : Term Symbol) (N : Nat)
    (hsize : nodes t ≤ N) (hbig : N < nodes big)
    (hshape : t.subst (fun _ => .symbol c) = s.subst σ)
    (hcover : t.subst ρ = s.subst (fun _ => big)) :
    holes s ≤ holes t := by
  induction s generalizing t with
  | var x =>
    change 1 ≤ holes t
    by_cases hz : holes t = 0
    · have he := holes_zero_subst t ρ hz
      rw [he,Term.subst_var] at hcover
      rw [hcover] at hsize
      omega
    · omega
  | symbol _ => exact Nat.zero_le _
  | pair a b ih₁ ih₂ =>
    cases t with
    | var x => cases hshape
    | symbol x => cases hshape
    | pair l r =>
      have hs := Term.pair.inj hshape
      have hc := Term.pair.inj hcover
      change 1 + nodes l + nodes r ≤ N at hsize
      have hl := ih₁ l (by omega) hs.1 hc.1
      have hr := ih₂ r (by omega) hs.2 hc.2
      exact Nat.add_le_add hl hr

def largeTree (c : Symbol) : Nat → Term Symbol
  | 0 => .symbol c
  | n+1 => .pair (.symbol c) (largeTree c n)

theorem largeTree_ground (c : Symbol) (n : Nat) : holes (largeTree c n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [largeTree,holes,ih]

theorem largeTree_size (c : Symbol) (n : Nat) : n < nodes (largeTree c n) := by
  induction n with
  | zero => exact nodes_pos _
  | succ n ih => simp only [largeTree,nodes]; omega

def inputBound (L : List (Term Symbol)) : Nat := (L.map nodes).sum

theorem mem_size (L : List (Term Symbol)) (t : Term Symbol) (ht : t ∈ L) :
    nodes t ≤ inputBound L := by
  induction L with
  | nil => cases ht
  | cons a L ih =>
    change nodes t ≤ nodes a + inputBound L
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · have h := ih ht
      omega

/-- Finite union of ground instances, with no restriction on
substitution image sizes. -/
def GroundLanguage (L : List (Term Symbol)) (x : Term Symbol) : Prop :=
  ∃ t ∈ L, ∃ ρ : Nat → Term Symbol, GroundSub ρ ∧ t.subst ρ = x

/-- General finite-cover obstruction for any template over any
nonempty symbol alphabet. It is a hole-occurrence bound; on linear
patterns these are independent variables. -/
theorem finite_cover (s : Term Symbol) (L : List (Term Symbol)) (c : Symbol)
    (he : ∀ x, GroundLanguage L x ↔ GroundLanguage [s] x) :
    ∃ t ∈ L, holes s ≤ holes t := by
  let big := largeTree c (inputBound L)
  have hground : GroundSub (fun _ => big) := fun _ => largeTree_ground c _
  have htarget : GroundLanguage [s] (s.subst (fun _ => big)) :=
    ⟨s,by simp,fun _ => big,hground,rfl⟩
  obtain ⟨t,ht,ρ,_,hcover⟩ := (he _).mpr htarget
  have hsmall : GroundLanguage L (t.subst (fun _ => .symbol c)) :=
    ⟨t,ht,fun _ => .symbol c,ground_const c,rfl⟩
  obtain ⟨s',hs',σ,_,hshape⟩ := (he _).mp hsmall
  have h : s' = s := List.mem_singleton.mp hs'
  subst s'
  exact ⟨t,ht,template_demand s t c ρ σ big (inputBound L)
    (mem_size L t ht) (largeTree_size c _) hshape.symm hcover⟩

end ResourceRepresentation

namespace ResourceScanner

open ResourceOverlay ResourceInteraction ResourceRepresentation

/-- Ground relation of a finite family of root flows, ignoring weights.
This statement is about the public pair relation, not a scalar focus. -/
def GroundPairs (L : List (Flow Sym)) (x y : T) : Prop :=
  ∃ f ∈ L, ∃ ρ : Nat → T, GroundSub ρ ∧ f.left.subst ρ = x ∧ f.right.subst ρ = y

def TemplatePairs (D : Nat) (x y : T) : Prop :=
  ∃ ρ : Nat → T, GroundSub ρ ∧
    (template D .enter).subst ρ = x ∧ (template D .done).subst ρ = y

theorem pair_domain (L : List (Flow Sym)) (x : T) :
    (∃ y, GroundPairs L x y) ↔ GroundLanguage (L.map Flow.left) x := by
  constructor
  · rintro ⟨y,f,hf,ρ,hρ,hx,_⟩
    exact ⟨f.left,List.mem_map.mpr ⟨f,hf,rfl⟩,ρ,hρ,hx⟩
  · rintro ⟨t,ht,ρ,hρ,hx⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
    exact ⟨f.right.subst ρ,f,hf,ρ,hρ,hx,rfl⟩

theorem template_domain (D : Nat) (x : T) :
    (∃ y, TemplatePairs D x y) ↔ GroundLanguage [template D .enter] x := by
  constructor
  · rintro ⟨y,ρ,hρ,hx,_⟩
    exact ⟨_,by simp,ρ,hρ,hx⟩
  · rintro ⟨t,ht,ρ,hρ,hx⟩
    have he := List.mem_singleton.mp ht
    subst t
    exact ⟨_,ρ,hρ,hx,rfl⟩

/-- Any finite exact public ground-pair representation contains an
input pattern with at least 2^D variable occurrences. In particular,
a linear representation needs at least 2^D distinct input variables. -/
theorem finite_representation_lower_bound (D : Nat) (L : List (Flow Sym))
    (he : ∀ x y, GroundPairs L x y ↔ TemplatePairs D x y) :
    ∃ f ∈ L, 2^D ≤ holes f.left := by
  have hd : ∀ x, GroundLanguage (L.map Flow.left) x ↔ GroundLanguage [template D .enter] x := by
    intro x
    rw [← pair_domain,← template_domain]
    exact ⟨fun ⟨y,h⟩ => ⟨y,(he x y).mp h⟩,fun ⟨y,h⟩ => ⟨y,(he x y).mpr h⟩⟩
  obtain ⟨t,ht,hcap⟩ := finite_cover (template D .enter) (L.map Flow.left) .stop hd
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
  rw [template_holes] at hcap
  exact ⟨f,hf,hcap⟩

/-- Constant grounding removes all holes, independently of the input. -/
theorem ground_all (t : T) : holes (t.subst fun _ => .symbol .stop) = 0 := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ => simp only [Term.subst_pair,holes,ih₁,ih₂,Nat.zero_add]

/-- The exact relation of the certified public word restricted to ground
endpoints is precisely the ground-pair template relation. -/
theorem ground_public_exact (D : Nat) (x y : T) :
    (Run (publicWord D) x y ∧ holes x = 0 ∧ holes y = 0) ↔ TemplatePairs D x y := by
  constructor
  · rintro ⟨hr,hx,hy⟩
    obtain ⟨F,hF,he,he'⟩ := (public_exact D x y).mp hr
    obtain ⟨ρ,hρ⟩ := fullTree_instance D 0 F hF
    have ha : (template D .enter).subst ρ = x := by
      rw [template,subst_record,hρ,Term.subst_symbol,he]
    have hb : (template D .done).subst ρ = y := by
      rw [template,subst_record,hρ,Term.subst_symbol,he']
    let σ : Nat → T := fun z => (ρ z).subst fun _ => .symbol .stop
    refine ⟨σ,fun z => ground_all (ρ z),?_,?_⟩
    · rw [show (template D .enter).subst σ =
          ((template D .enter).subst ρ).subst (fun _ => .symbol .stop) from
          (Term.subst_comp ρ _ _).symm,ha,holes_zero_subst x _ hx]
    · rw [show (template D .done).subst σ =
          ((template D .done).subst ρ).subst (fun _ => .symbol .stop) from
          (Term.subst_comp ρ _ _).symm,hb,holes_zero_subst y _ hy]
  · rintro ⟨ρ,hρ,rfl,rfl⟩
    have hg (t : T) : holes (t.subst ρ) = 0 := by
      induction t with
      | var z => exact hρ z
      | symbol _ => rfl
      | pair a b ih₁ ih₂ => simp only [Term.subst_pair,holes,ih₁,ih₂,Nat.zero_add]
    refine ⟨?_,hg _,hg _⟩
    apply (public_exact D _ _).mpr
    refine ⟨(fullTree D 0).subst ρ,?_,?_,?_⟩
    · have hf (h s : Nat) : Full h ((fullTree h s).subst ρ) := by
        induction h generalizing s with
        | zero => trivial
        | succ h ih => exact ⟨ih s,ih (s+2^h)⟩
      exact hf D 0
    · rw [template,subst_record,Term.subst_symbol]
    · rw [template,subst_record,Term.subst_symbol]

theorem finite_public_word_representation (D : Nat) (L : List (Flow Sym))
    (he : ∀ x y, GroundPairs L x y ↔
      Run (publicWord D) x y ∧ holes x = 0 ∧ holes y = 0) :
    ∃ f ∈ L, 2^D ≤ holes f.left :=
  finite_representation_lower_bound D L
    (fun x y => (he x y).trans (ground_public_exact D x y))

end ResourceScanner
end TranscendentalSyntax
