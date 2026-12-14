import TranscendentalSyntax.Execution.ResourceScannerGuards

/-!
# Uniqueness of the successful public word

Unlike determinism for a fixed input, this forces the prescribed
word for every successful public run, including initially malformed
inputs (which cannot complete). The induction consumes the recursive
scan as a prefix of any run that eventually exits at b.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceInteraction

def PortRun : List (Flow Sym) → Sym → T → Sym → T → Prop
  | [],port,x,dest,y => port = dest ∧ x = y
  | f::fs,port,x,dest,y => f.input = port ∧ ∃ z, Step f x z ∧ PortRun fs f.output z dest y

theorem portRun_run (w : List (Flow Sym)) (port dest : Sym) (x y : T)
    (h : PortRun w port x dest y) : Run w x y := by
  induction w generalizing port x with
  | nil => exact h.2
  | cons f fs ih =>
    obtain ⟨_,z,hz,hr⟩ := h
    exact ⟨z,hz,ih _ _ hr⟩

theorem portRun_exit_empty (D : Nat) (w : List (Flow Sym)) (x y : T)
    (hw : ∀ f ∈ w, f ∈ source D) (h : PortRun w .b x .b y) :
    w = [] ∧ x = y := by
  cases w with
  | nil => exact ⟨rfl,h.2⟩
  | cons f fs => exact False.elim (source_no_b D f (hw f (by simp)) h.1)

theorem consume_rule (D : Nat) (w : List (Flow Sym)) (port : Sym) (x y : T)
    (hw : ∀ f ∈ w, f ∈ source D) (h : PortRun w port x .b y) (hp : port ≠ .b)
    (r : Rule) (hr : r.valid D) (hg : guard D port x = some (r.key D)) :
    ∃ rest z, w = r.flow D :: rest ∧ Step (r.flow D) x z ∧
      PortRun rest (r.flow D).output z .b y ∧ ∀ f ∈ rest, f ∈ source D := by
  cases w with
  | nil => exact False.elim (hp h.1)
  | cons f fs =>
    obtain ⟨hi,z,hs,hrest⟩ := h
    have he := forced_rule D r hr f (hw f (by simp)) x z hs (by rw [hi]; exact hg)
    subst f
    exact ⟨fs,z,rfl,hs,hrest,fun g hg => hw g (List.mem_cons.mpr (Or.inr hg))⟩

theorem scan_prefix (D i h : Nat) (hd : i+h=D) (w : List (Flow Sym)) (F C y : T)
    (hw : ∀ f ∈ w, f ∈ source D)
    (hr : PortRun w .p (record D i .enter F C) .b y) :
    ∃ rest, w = scanWord D i h ++ rest ∧ Full h F ∧
      PortRun rest .p (record D i .done F C) .b y ∧ ∀ f ∈ rest, f ∈ source D := by
  induction h generalizing i w F C with
  | zero =>
    have hi : i = D := by omega
    subst i
    obtain ⟨rest,z,he,hs,hn,hmem⟩ := consume_rule D w .p _ y hw hr (by decide)
      .leaf trivial (guard_record D D .p .enter F C)
    obtain ⟨F',C',hx,hz⟩ := (leaf_step D _ _).mp hs
    obtain ⟨hF,hC⟩ := record_inj hx
    subst F'
    subst C'
    rw [hz] at hn
    exact ⟨rest,he,trivial,hn,hmem⟩
  | succ h ih =>
    have hi : i < D := by omega
    have hd' : i+1+h=D := by omega
    obtain ⟨w₁,z₁,he₁,hs₁,hr₁,hm₁⟩ := consume_rule D w .p _ y hw hr (by decide)
      (.dl i) hi (guard_record D i .p .enter F C)
    obtain ⟨X,Y,Z,hx,hz⟩ := (downL_step D i _ _).mp hs₁
    obtain ⟨hF,hC⟩ := record_inj hx
    subst F
    subst Z
    rw [hz] at hr₁
    obtain ⟨w₂,he₂,hX,hr₂,hm₂⟩ := ih (i+1) hd' w₁ X (frameL i Y C) hm₁ hr₁
    obtain ⟨w₃,z₃,he₃,hs₃,hr₃,hm₃⟩ := consume_rule D w₂ .p _ y hm₂ hr₂ (by decide)
      (.ul i) hi (guard_record D (i+1) .p .done X (frameL i Y C))
    obtain ⟨X',Y',Z',hx₃,hz₃⟩ := (upL_step D i _ _).mp hs₃
    obtain ⟨heX,heC⟩ := record_inj hx₃
    obtain ⟨heY,heZ⟩ := frameL_inj heC
    subst X'
    subst Y'
    subst Z'
    rw [hz₃] at hr₃
    obtain ⟨w₄,z₄,he₄,hs₄,hr₄,hm₄⟩ := consume_rule D w₃ .p _ y hm₃ hr₃ (by decide)
      (.dr i) hi (guard_record D i .p .turn (.pair X Y) C)
    obtain ⟨X',Y',Z',hx₄,hz₄⟩ := (downR_step D i _ _).mp hs₄
    obtain ⟨heP,heZ⟩ := record_inj hx₄
    obtain ⟨heX,heY⟩ := Term.pair.inj heP
    subst X'
    subst Y'
    subst Z'
    rw [hz₄] at hr₄
    obtain ⟨w₅,he₅,hY,hr₅,hm₅⟩ := ih (i+1) hd' w₄ Y (frameR i X C) hm₄ hr₄
    obtain ⟨rest,z₆,he₆,hs₆,hr₆,hm₆⟩ := consume_rule D w₅ .p _ y hm₅ hr₅ (by decide)
      (.ur i) hi (guard_record D (i+1) .p .done Y (frameR i X C))
    obtain ⟨X',Y',Z',hx₆,hz₆⟩ := (upR_step D i _ _).mp hs₆
    obtain ⟨heY,heC⟩ := record_inj hx₆
    obtain ⟨heX,heZ⟩ := frameR_inj heC
    subst X'
    subst Y'
    subst Z'
    rw [hz₆] at hr₆
    refine ⟨rest,?_,⟨hX,hY⟩,hr₆,hm₆⟩
    rw [he₁,he₂,he₃,he₄,he₅,he₆]
    simp only [scanWord,Rule.flow,List.append_assoc,List.cons_append,List.nil_append]

theorem source_input_a (D : Nat) (f : Flow Sym) (hf : f ∈ source D)
    (ha : f.input = .a) : f = entry D := by
  obtain ⟨r,_,rfl⟩ := source_rule D f hf
  cases r <;> first | rfl | cases ha

/-- All successful public port-compatible words are the prescribed
scanner word, not merely words starting from a particular good input. -/
theorem public_word_unique (D : Nat) (w : List (Flow Sym)) (x y : T)
    (hw : ∀ f ∈ w, f ∈ source D) (hr : PortRun w .a x .b y) :
    w = publicWord D := by
  cases w with
  | nil =>
    have h : Sym.a = Sym.b := hr.1
    cases h
  | cons f fs =>
    obtain ⟨hi,z,hs,ht⟩ := hr
    have he := source_input_a D f (hw f (by simp)) hi
    subst f
    obtain ⟨F,hx,hz⟩ := (entry_step D x z).mp hs
    rw [hz,hx] at ht
    have hm : ∀ g ∈ fs, g ∈ source D := fun g hg => hw g (List.mem_cons.mpr (Or.inr hg))
    obtain ⟨rest,he,_,hr,hm'⟩ := scan_prefix D 0 D (by omega) fs F (.symbol .stop) y hm ht
    obtain ⟨tail,z',he',_,hr',hm''⟩ := consume_rule D rest .p _ y hm' hr (by decide)
      .exit trivial (guard_record D 0 .p .done F (.symbol .stop))
    have htail := (portRun_exit_empty D tail z' y hm'' hr').1
    rw [he,he',htail]
    rfl

end ResourceScanner
end TranscendentalSyntax
