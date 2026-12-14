import TranscendentalSyntax.Execution.ResourceScanner

/-!
# Exact semantics of the scanner's prescribed word

The word is realized by independent substitutions at each rule
occurrence. No groundness assumption is needed: arbitrary terms,
including variables, can be the leaf payloads.
-/

namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceInteraction

theorem subst_pad (ρ : Nat → T) (n : Nat) (t : T) :
    (padN n t).subst ρ = padN n (t.subst ρ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [padN,ih]

theorem subst_record (ρ : Nat → T) (D i : Nat) (q : Phase) (F C : T) :
    (record D i q F C).subst ρ = record D i q (F.subst ρ) (C.subst ρ) := by
  simp only [record,ballast,Term.subst_pair,Term.subst_symbol,subst_pad]

theorem subst_frameL (ρ : Nat → T) (i : Nat) (Y Z : T) :
    (frameL i Y Z).subst ρ = frameL i (Y.subst ρ) (Z.subst ρ) := by
  simp only [frameL,Term.subst_pair,Term.subst_symbol,subst_pad]

theorem subst_frameR (ρ : Nat → T) (i : Nat) (X Z : T) :
    (frameR i X Z).subst ρ = frameR i (X.subst ρ) (Z.subst ρ) := by
  simp only [frameR,Term.subst_pair,Term.subst_symbol,subst_pad]

theorem pad_inj (n : Nat) {a b : T} (h : padN n a = padN n b) : a = b := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (Term.pair_right_injective h)

theorem record_inj {D i : Nat} {q : Phase} {F C F' C' : T}
    (h : record D i q F C = record D i q F' C') : F = F' ∧ C = C' := by
  have hh := Term.pair_right_injective (Term.pair_right_injective h)
  have h' := Term.pair.inj hh
  exact ⟨pad_inj _ h'.1,pad_inj _ h'.2⟩

theorem frameL_inj {i : Nat} {Y Z Y' Z' : T}
    (h : frameL i Y Z = frameL i Y' Z') : Y = Y' ∧ Z = Z' := by
  have hh := Term.pair.inj (Term.pair_right_injective h)
  exact ⟨pad_inj _ hh.2,hh.1⟩

theorem frameR_inj {i : Nat} {X Z X' Z' : T}
    (h : frameR i X Z = frameR i X' Z') : X = X' ∧ Z = Z' := by
  have hh := Term.pair.inj (Term.pair_right_injective h)
  exact ⟨pad_inj _ hh.2,hh.1⟩

def assign3 (X Y Z : T) : Nat → T :=
  fun n => if n = 0 then X else if n = 1 then Y else Z

def Step (f : Flow Sym) (x y : T) : Prop :=
  ∃ ρ : Nat → T, f.left.subst ρ = x ∧ f.right.subst ρ = y

theorem downL_step (D i : Nat) (x y : T) :
    Step (downL D i) x y ↔ ∃ X Y Z : T,
      x = record D i .enter (.pair X Y) Z ∧
      y = record D (i+1) .enter X (frameL i Y Z) := by
  constructor
  · rintro ⟨ρ,hx,hy⟩
    exact ⟨ρ 0,ρ 1,ρ 2,by simpa [downL,splitSource,subst_record] using hx.symm,
      by simpa [downL,leftTarget,subst_record,subst_frameL] using hy.symm⟩
  · rintro ⟨X,Y,Z,rfl,rfl⟩
    exact ⟨assign3 X Y Z,by simp [downL,splitSource,subst_record,assign3],
      by simp [downL,leftTarget,subst_record,subst_frameL,assign3]⟩

theorem upL_step (D i : Nat) (x y : T) :
    Step (upL D i) x y ↔ ∃ X Y Z : T,
      x = record D (i+1) .done X (frameL i Y Z) ∧
      y = record D i .turn (.pair X Y) Z := by
  constructor
  · rintro ⟨ρ,hx,hy⟩
    exact ⟨ρ 0,ρ 1,ρ 2,by simpa [upL,leftTarget,subst_record,subst_frameL] using hx.symm,
      by simpa [upL,splitSource,subst_record] using hy.symm⟩
  · rintro ⟨X,Y,Z,rfl,rfl⟩
    exact ⟨assign3 X Y Z,by simp [upL,leftTarget,subst_record,subst_frameL,assign3],
      by simp [upL,splitSource,subst_record,assign3]⟩

theorem downR_step (D i : Nat) (x y : T) :
    Step (downR D i) x y ↔ ∃ X Y Z : T,
      x = record D i .turn (.pair X Y) Z ∧
      y = record D (i+1) .enter Y (frameR i X Z) := by
  constructor
  · rintro ⟨ρ,hx,hy⟩
    exact ⟨ρ 0,ρ 1,ρ 2,by simpa [downR,splitSource,subst_record] using hx.symm,
      by simpa [downR,rightTarget,subst_record,subst_frameR] using hy.symm⟩
  · rintro ⟨X,Y,Z,rfl,rfl⟩
    exact ⟨assign3 X Y Z,by simp [downR,splitSource,subst_record,assign3],
      by simp [downR,rightTarget,subst_record,subst_frameR,assign3]⟩

theorem upR_step (D i : Nat) (x y : T) :
    Step (upR D i) x y ↔ ∃ X Y Z : T,
      x = record D (i+1) .done Y (frameR i X Z) ∧
      y = record D i .done (.pair X Y) Z := by
  constructor
  · rintro ⟨ρ,hx,hy⟩
    exact ⟨ρ 0,ρ 1,ρ 2,by simpa [upR,rightTarget,subst_record,subst_frameR] using hx.symm,
      by simpa [upR,splitSource,subst_record] using hy.symm⟩
  · rintro ⟨X,Y,Z,rfl,rfl⟩
    exact ⟨assign3 X Y Z,by simp [upR,rightTarget,subst_record,subst_frameR,assign3],
      by simp [upR,splitSource,subst_record,assign3]⟩

theorem leaf_step (D : Nat) (x y : T) :
    Step (leaf D) x y ↔ ∃ F C : T,
      x = record D D .enter F C ∧ y = record D D .done F C := by
  constructor
  · rintro ⟨ρ,hx,hy⟩
    exact ⟨ρ 0,ρ 1,by simpa [leaf,subst_record] using hx.symm,
      by simpa [leaf,subst_record] using hy.symm⟩
  · rintro ⟨F,C,rfl,rfl⟩
    exact ⟨assign3 F C C,by simp [leaf,subst_record,assign3],
      by simp [leaf,subst_record,assign3]⟩

def Run : List (Flow Sym) → T → T → Prop
  | [],x,y => x = y
  | f::fs,x,y => ∃ z, Step f x z ∧ Run fs z y

theorem run_append (fs gs : List (Flow Sym)) (x y : T) :
    Run (fs++gs) x y ↔ ∃ z, Run fs x z ∧ Run gs z y := by
  induction fs generalizing x with
  | nil =>
    change Run gs x y ↔ ∃ z, x = z ∧ Run gs z y
    constructor
    · intro h
      exact ⟨x,rfl,h⟩
    · rintro ⟨z,rfl,h⟩
      exact h
  | cons f fs ih =>
    change (∃ z, Step f x z ∧ Run (fs++gs) z y) ↔
      ∃ w, (∃ z, Step f x z ∧ Run fs z w) ∧ Run gs w y
    constructor
    · rintro ⟨z,hf,hr⟩
      obtain ⟨w,hs,hg⟩ := (ih z).mp hr
      exact ⟨w,⟨z,hf,hs⟩,hg⟩
    · rintro ⟨w,⟨z,hf,hs⟩,hg⟩
      exact ⟨z,hf,(ih z).mpr ⟨w,hs,hg⟩⟩

theorem run_single (f : Flow Sym) (x y : T) : Run [f] x y ↔ Step f x y := by
  change (∃ z, Step f x z ∧ z = y) ↔ _
  constructor
  · rintro ⟨z,h,rfl⟩
    exact h
  · intro h
    exact ⟨y,h,rfl⟩

theorem run_two (f g : Flow Sym) (x y : T) :
    Run [f,g] x y ↔ ∃ z, Step f x z ∧ Step g z y := by
  change (∃ z, Step f x z ∧ Run [g] z y) ↔ _
  simp only [run_single]

/-- All pairs in a complete binary prefix of depth h are present. -/
def Full : Nat → T → Prop
  | 0,_ => True
  | h+1,.pair a b => Full h a ∧ Full h b
  | _+1,_ => False

def scanWord (D i : Nat) : Nat → List (Flow Sym)
  | 0 => [leaf D]
  | h+1 => [downL D i] ++ (scanWord D (i+1) h ++
      ([upL D i,downR D i] ++ (scanWord D (i+1) h ++ [upR D i])))

theorem scan_exact (D i h : Nat) (hd : i+h = D) (x y : T) :
    Run (scanWord D i h) x y ↔ ∃ F C : T,
      Full h F ∧ x = record D i .enter F C ∧ y = record D i .done F C := by
  induction h generalizing i x y with
  | zero =>
    have hi : i = D := by omega
    subst i
    simp only [scanWord,run_single,leaf_step,Full,true_and]
  | succ h ih =>
    have hd' : i+1+h = D := by omega
    simp only [scanWord,run_append,run_single,run_two]
    constructor
    · rintro ⟨a,h₁,b,h₂,c,⟨m,h₃,h₄⟩,e,h₅,h₆⟩
      obtain ⟨X,Y,Z,hx,ha⟩ := (downL_step D i x a).mp h₁
      obtain ⟨X',C',hX',ha',hb⟩ := (ih (i+1) hd' a b).mp h₂
      obtain ⟨heX,heC⟩ := record_inj (ha.symm.trans ha')
      subst X'
      subst C'
      obtain ⟨X',Y',Z',hb',hm⟩ := (upL_step D i b m).mp h₃
      obtain ⟨heX,heC⟩ := record_inj (hb.symm.trans hb')
      obtain ⟨heY,heZ⟩ := frameL_inj heC
      subst X'
      subst Y'
      subst Z'
      obtain ⟨X',Y',Z',hm',hc⟩ := (downR_step D i m c).mp h₄
      obtain ⟨heP,heZ⟩ := record_inj (hm.symm.trans hm')
      have heXY := Term.pair.inj heP
      obtain ⟨heX,heY⟩ := heXY
      subst X'
      subst Y'
      subst Z'
      obtain ⟨Y',C',hY',hc',he⟩ := (ih (i+1) hd' c e).mp h₅
      obtain ⟨heY,heC⟩ := record_inj (hc.symm.trans hc')
      subst Y'
      subst C'
      obtain ⟨X',Y',Z',he',hy⟩ := (upR_step D i e y).mp h₆
      obtain ⟨heY,heC⟩ := record_inj (he.symm.trans he')
      obtain ⟨heX,heZ⟩ := frameR_inj heC
      subst X'
      subst Y'
      subst Z'
      exact ⟨.pair X Y,Z,⟨hX',hY'⟩,hx,hy⟩
    · rintro ⟨F,C,hF,rfl,rfl⟩
      cases F with
      | var _ => exact False.elim hF
      | symbol _ => exact False.elim hF
      | pair X Y =>
        obtain ⟨hX,hY⟩ := hF
        refine ⟨record D (i+1) .enter X (frameL i Y C),?_,
          record D (i+1) .done X (frameL i Y C),?_,
          record D (i+1) .enter Y (frameR i X C),
          ⟨record D i .turn (.pair X Y) C,?_,?_⟩,
          record D (i+1) .done Y (frameR i X C),?_,?_⟩
        · exact (downL_step _ _ _ _).mpr ⟨X,Y,C,rfl,rfl⟩
        · exact (ih (i+1) hd' _ _).mpr ⟨X,frameL i Y C,hX,rfl,rfl⟩
        · exact (upL_step _ _ _ _).mpr ⟨X,Y,C,rfl,rfl⟩
        · exact (downR_step _ _ _ _).mpr ⟨X,Y,C,rfl,rfl⟩
        · exact (ih (i+1) hd' _ _).mpr ⟨Y,frameR i X C,hY,rfl,rfl⟩
        · exact (upR_step _ _ _ _).mpr ⟨X,Y,C,rfl,rfl⟩

/-- Every rule occurrence in the traversal belongs to the finite source. -/
theorem scanWord_mem (D i h : Nat) (hd : i+h = D) (f : Flow Sym)
    (hf : f ∈ scanWord D i h) : f ∈ source D := by
  induction h generalizing i with
  | zero =>
    simp only [scanWord,List.mem_singleton] at hf
    subst f
    simp [source]
  | succ h ih =>
    have hi : i < D := by omega
    have hd' : i+1+h = D := by omega
    have hnav : ∀ g ∈ [downL D i,upL D i,downR D i,upR D i], g ∈ source D := by
      intro g hg
      apply List.mem_append.mpr
      exact Or.inl (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hg⟩)
    simp only [scanWord,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with hf | hf | hf | hf | hf
    · exact hnav f (by simp [hf])
    · exact ih (i+1) hd' hf
    · rcases hf with hf | hf
      · exact hnav f (by simp [hf])
      · exact hnav f (by simp [hf])
    · exact ih (i+1) hd' hf
    · exact hnav f (by simp [hf])

theorem scanWord_length (D i h : Nat) : (scanWord D i h).length + 4 = 5*2^h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    have hh := ih (i+1)
    simp only [scanWord,List.length_append,List.length_cons,List.length_nil,Nat.pow_succ]
    omega

end ResourceScanner
end TranscendentalSyntax
