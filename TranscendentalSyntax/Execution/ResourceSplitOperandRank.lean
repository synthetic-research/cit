import TranscendentalSyntax.Execution.ResourceSplitComposition
import TranscendentalSyntax.Terms.GroundMaxima

/-!
# Label-sensitive intrinsic ranks of the two operands

For multiport flat flows the heads are part of the pattern, but not
of its resource measure. Packing both heads as constants preserves
the simultaneous substitution relation. The scanner's disjoint
guards prove maximality of its source rules.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction ResourceOverlay GroundBasis

def symIndex : Sym → Nat
  | .tag _ n => n
  | _ => 0

def forbiddenBound (L : List Sym) : Nat := (L.map symIndex).sum

theorem forbidden_le (L : List Sym) (z : Sym) (hz : z ∈ L) :
    symIndex z ≤ forbiddenBound L := by
  induction L with
  | nil => cases hz
  | cons a₀ as ih =>
    change symIndex z ≤ symIndex a₀ + forbiddenBound as
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · have h := ih hz
      omega

theorem scanner_fresh : FreshSupply Sym := by
  intro L
  refine ⟨fun x => .tag .enter (forbiddenBound L+1+x),?_,?_⟩
  · intro x y h
    have he := congrArg symIndex h
    change forbiddenBound L+1+x = forbiddenBound L+1+y at he
    omega
  · intro x hx
    have he := forbidden_le L _ hx
    change forbiddenBound L+1+x ≤ forbiddenBound L at he
    omega

def packFlow (f : Flow Sym) : T :=
  .pair f.left (.pair f.right (.pair (.symbol f.input) (.symbol f.output)))

theorem flow_instance {f g : Flow Sym} :
    GroundBasis.Instance (packFlow f) (packFlow g) ↔
      f.input = g.input ∧ f.output = g.output ∧
      ∃ ρ : Nat → T, g.left.subst ρ = f.left ∧ g.right.subst ρ = f.right := by
  constructor
  · rintro ⟨ρ,hρ⟩
    have h := Term.pair.inj hρ
    have h' := Term.pair.inj h.2
    have h'' := Term.pair.inj h'.2
    exact ⟨(Term.symbol.inj h''.1).symm,(Term.symbol.inj h''.2).symm,ρ,h.1,h'.1⟩
  · rintro ⟨hi,ho,ρ,hl,hr⟩
    exact ⟨ρ,by simp only [packFlow,Term.subst_pair,Term.subst_symbol,hl,hr,hi,ho]⟩

theorem labelled_rank_eq (L : List (Flow Sym)) :
    rank leftHoles (L.map packFlow) = flatRank L := by
  induction L with
  | nil => rfl
  | cons f fs ih =>
    change max (holes f.left) (rank leftHoles (fs.map packFlow)) =
      max (holes f.left) (flatRank fs)
    rw [ih]

def LabelEquivalent (L K : List (Flow Sym)) : Prop :=
  Equivalent (L.map packFlow) (K.map packFlow)

noncomputable def intrinsicRank (L : List (Flow Sym)) : Nat :=
  rank leftHoles (maxima (L.map packFlow))

theorem intrinsic_minimal (L K : List (Flow Sym)) (h : LabelEquivalent L K) :
    intrinsicRank L ≤ flatRank K := by
  rw [← labelled_rank_eq]
  exact rank_minimal scanner_fresh leftHoles leftHoles_variant _ _ h

theorem intrinsic_le_flat (L : List (Flow Sym)) : intrinsicRank L ≤ flatRank L :=
  intrinsic_minimal L L (fun _ => Iff.rfl)

theorem intrinsic_of_maximal (L : List (Flow Sym)) (f : Flow Sym)
    (h : Maximal (L.map packFlow) (packFlow f)) :
    holes f.left ≤ intrinsicRank L :=
  measure_le_rank leftHoles _ _ ((mem_maxima _ _).mpr h)

theorem F_maximal (D : Nat) (f : Flow Sym) (hf : f ∈ F D) :
    Maximal ((F D).map packFlow) (packFlow f) := by
  refine ⟨List.mem_map.mpr ⟨f,hf,rfl⟩,?_⟩
  intro z hz h
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hz
  obtain ⟨fi,hfi,rfl⟩ := List.mem_map.mp hf
  obtain ⟨gi,hgi,rfl⟩ := List.mem_map.mp hg
  have hf₀ := (List.mem_filter.mp hfi).1
  have hg₀ := (List.mem_filter.mp hgi).1
  obtain ⟨hi,_,ρ,hl,hr⟩ := flow_instance.mp h
  rw [split_left,split_left] at hl
  rw [split_right,split_right] at hr
  have hin := congrArg collapsePort hi
  rw [(collapse_split D fi hf₀).1,(collapse_split D gi hg₀).1] at hin
  obtain ⟨r,hrv,rfl⟩ := source_rule D fi hf₀
  have hs₁ : Step (r.flow D) (r.flow D).left (r.flow D).right :=
    ⟨Term.var,Term.subst_id _,Term.subst_id _⟩
  have hgstep : Step gi (r.flow D).left (r.flow D).right := ⟨ρ,hl,hr⟩
  have hguard := rule_step_guard D r _ _ hs₁
  have he := forced_rule D r hrv gi hg₀ _ _ hgstep (by rw [← hin]; exact hguard)
  rw [he]
  exact GroundBasis.Instance.refl _

theorem G_wire_maximal (D : Nat) : Maximal ((G D).map packFlow) (packFlow wire) := by
  refine ⟨List.mem_map.mpr ⟨wire,by simp [G],rfl⟩,?_⟩
  intro z hz h
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hz
  simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · exact GroundBasis.Instance.refl _
  · have he := (flow_instance.mp h).2.1
    cases he

theorem F_intrinsic (D : Nat) (hD : 0 < D) : intrinsicRank (F D) = 3 := by
  apply Nat.le_antisymm (Nat.le_trans (intrinsic_le_flat _) (F_rank_bound D))
  let f := splitFlow (downL D 0)
  have hs : downL D 0 ∈ source D := by
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr hD,by simp⟩
  have hf : f ∈ F D := List.mem_map.mpr
    ⟨downL D 0,List.mem_filter.mpr ⟨hs,decide_eq_true (show (downL D 0).output = .p from rfl)⟩,rfl⟩
  have he := intrinsic_of_maximal _ f (F_maximal D f hf)
  change holes (splitFlow (downL D 0)).left ≤ intrinsicRank (F D) at he
  rw [split_left] at he
  change holes (splitSource D 0 .enter) ≤ intrinsicRank (F D) at he
  rwa [split_holes] at he

theorem G_intrinsic (D : Nat) : intrinsicRank (G D) = 1 := by
  apply Nat.le_antisymm (Nat.le_trans (intrinsic_le_flat _) (G_rank_bound D))
  exact intrinsic_of_maximal _ wire (G_wire_maximal D)

end Split
end ResourceScanner
end TranscendentalSyntax
