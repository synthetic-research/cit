import TranscendentalSyntax.Width.Scanner.Observational

/-!
# Split scanner: return wires and exact public behaviour

Paper IV, Section 3.3, the paragraph before Proposition 3.8 (RES-015). The
literal symbol `q` is the relabelled copy `e'` of the hidden symbol `e`
(written `p` here): the symbol `Sym.p'`, which occurs in no argument. Only
literal symbols change. `F` is `f_D`: the entry and the flows down, up and
leaf, with their negative literal moved from `p` to `q`. `G` is `g_D`: the
wire `[p⁻(y), q⁺(y)]` and the exit. The common interface is `p` positive
and `q` negative on `F`, and dual on `G`.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction

/-- The relabelled copy `e'` of the hidden symbol. -/
def q : Sym := .p'

def wire : Flow Sym := ⟨.p,q,.var 0,.var 0⟩

def splitFlow (f : Flow Sym) : Flow Sym :=
  if f.input = .p ∧ f.output = .p then {f with input := q} else f

def F (D : Nat) : List (Flow Sym) :=
  ((source D).filter fun f => decide (f.output = .p)).map splitFlow

def G (D : Nat) : List (Flow Sym) := [wire,exit D]

def combined (D : Nat) : List (Flow Sym) := F D ++ G D

def selected (port : Sym) : Prop := port = .p ∨ port = q

theorem wire_step (x y : T) : Step wire x y ↔ x = y := by
  constructor
  · rintro ⟨ρ,hx,hy⟩
    exact hx.symm.trans hy
  · rintro rfl
    exact ⟨fun _ => x,rfl,rfl⟩

theorem split_step (f : Flow Sym) (x y : T) : Step (splitFlow f) x y ↔ Step f x y := by
  unfold splitFlow
  split <;> rfl

theorem split_hidden (f : Flow Sym) (hi : f.input = .p) (ho : f.output = .p) :
    (splitFlow f).input = q ∧ (splitFlow f).output = .p := by
  simp [splitFlow,hi,ho]

theorem split_entry (D : Nat) : splitFlow (entry D) = entry D := rfl

theorem split_exit (D : Nat) : splitFlow (exit D) = exit D := rfl

theorem source_output_b (D : Nat) (f : Flow Sym) (hf : f ∈ source D)
    (hb : f.output = .b) : f = exit D := by
  obtain ⟨r,_,rfl⟩ := source_rule D f hf
  cases r <;> first | rfl | cases hb

theorem split_mem (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    splitFlow f ∈ combined D := by
  rcases source_output_cases D f hf with hb | hp
  · have he := source_output_b D f hf hb
    subst f
    rw [split_exit]
    exact List.mem_append_right _ (by simp [G])
  · apply List.mem_append_left
    exact List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true hp⟩,rfl⟩

theorem wire_mem (D : Nat) : wire ∈ combined D := by simp [combined,G]

/-- Expand an original word, inserting an identity immediately before
each internal scanner rule. No identity is inserted before the exit. -/
def expand : List (Flow Sym) → List (Flow Sym)
  | [] => []
  | f::fs =>
    if f.input = .p ∧ f.output = .p then wire :: splitFlow f :: expand fs
    else splitFlow f :: expand fs

theorem expand_mem (D : Nat) (w : List (Flow Sym))
    (hw : ∀ f ∈ w, f ∈ source D) (g : Flow Sym) (hg : g ∈ expand w) :
    g ∈ combined D := by
  induction w with
  | nil => cases hg
  | cons f fs ih =>
    have hf := hw f (by simp)
    have ht : ∀ h ∈ fs, h ∈ source D := fun h hh => hw h (List.mem_cons_of_mem _ hh)
    unfold expand at hg
    split at hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact wire_mem D
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact split_mem D f hf
        · exact ih ht hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact split_mem D f hf
      · exact ih ht hg

theorem expand_run (w : List (Flow Sym)) (port dest : Sym) (x y : T)
    (h : PortRun w port x dest y) :
    PortRun (expand w) port x dest y := by
  induction w generalizing port x with
  | nil => exact h
  | cons f fs ih =>
    obtain ⟨hi,z,hs,hr⟩ := h
    have htail := ih f.output z hr
    unfold expand
    split
    · rename_i hh
      obtain ⟨hin,hout⟩ := split_hidden f hh.1 hh.2
      refine ⟨hh.1.symm.trans hi,x,(wire_step x x).mpr rfl,?_⟩
      exact ⟨hin,z,(split_step f x z).mpr hs,by rw [hout]; simpa only [hh.2] using htail⟩
    · rename_i hh
      exact ⟨by simpa only [splitFlow,ite_eq_right hh] using hi,z,
        (split_step f x z).mpr hs,by simpa only [splitFlow,ite_eq_right hh] using htail⟩

def collapsePort (port : Sym) : Sym := if port = q then .p else port

theorem collapse_split (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    collapsePort (splitFlow f).input = f.input ∧
      collapsePort (splitFlow f).output = f.output := by
  obtain ⟨r,_,rfl⟩ := source_rule D f hf
  cases r <;> exact ⟨rfl,rfl⟩

/-- Every successful word over the split source projects to a successful
word over the original source. This includes arbitrary malformed
starts and all possible word lengths, not only expanded words. -/
theorem collapse_run (D : Nat) (w : List (Flow Sym)) (port dest : Sym) (x y : T)
    (hw : ∀ f ∈ w, f ∈ combined D) (hr : PortRun w port x dest y) :
    ∃ v : List (Flow Sym), (∀ f ∈ v, f ∈ source D) ∧
      PortRun v (collapsePort port) x (collapsePort dest) y := by
  induction w generalizing port x with
  | nil =>
    exact ⟨[],fun _ h => False.elim (List.not_mem_nil h),congrArg collapsePort hr.1,hr.2⟩
  | cons f fs ih =>
    obtain ⟨hi,z,hs,ht⟩ := hr
    obtain ⟨v,hv,hvr⟩ := ih f.output z
      (fun g hg => hw g (List.mem_cons_of_mem _ hg)) ht
    have hf := hw f (by simp)
    rw [combined,List.mem_append] at hf
    rcases hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      have hg' := (List.mem_filter.mp hg).1
      obtain ⟨hin,hout⟩ := collapse_split D g hg'
      refine ⟨g::v,?_,?_,z,(split_step g x z).mp hs,?_⟩
      · intro t ht'
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact hg'
        · exact hv t ht'
      · exact hin.symm.trans (congrArg collapsePort hi)
      · rwa [hout] at hvr
    · simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl
      · have he := (wire_step x z).mp hs
        subst z
        have hp : port = .p := hi.symm
        subst port
        exact ⟨v,hv,hvr⟩
      · have hex : exit D ∈ source D := by simp [source]
        refine ⟨exit D::v,?_,?_,z,hs,?_⟩
        · intro t ht'
          rcases List.mem_cons.mp ht' with rfl | ht'
          · exact hex
          · exact hv t ht'
        · rw [← hi]
          rfl
        · exact hvr

theorem public_relation (D : Nat) (x y : T) :
    (∃ w : List (Flow Sym), (∀ f ∈ w, f ∈ combined D) ∧ PortRun w .a x .b y) ↔
    PortRun (publicWord D) .a x .b y := by
  constructor
  · rintro ⟨w,hw,hr⟩
    obtain ⟨v,hv,hvr⟩ := collapse_run D w .a .b x y hw hr
    change PortRun v .a x .b y at hvr
    rw [public_word_unique D v x y hv hvr] at hvr
    exact hvr
  · intro h
    exact ⟨expand (publicWord D),fun f hf => expand_mem D _ (public_mem D) f hf,
      expand_run _ _ _ _ _ h⟩


/-- A run ending at the public output is not merely represented by
a collapsed word: its original split word is recovered exactly.
At the intermediate port q the leading wire has already been
consumed, so prepend it before comparing with the expansion. -/
theorem collapse_run_exact (D : Nat) (w : List (Flow Sym)) (port : Sym)
    (x y : T) (hw : ∀ f ∈ w, f ∈ combined D) (hr : PortRun w port x .b y) :
    ∃ v : List (Flow Sym), (∀ f ∈ v, f ∈ source D) ∧
      PortRun v (collapsePort port) x .b y ∧
      (if port = q then wire :: w else w) = expand v := by
  induction w generalizing port x with
  | nil =>
    have hp : port = .b := hr.1
    subst port
    exact ⟨[],fun _ h => False.elim (List.not_mem_nil h),
      ⟨rfl,hr.2⟩,rfl⟩
  | cons f fs ih =>
    obtain ⟨hi,z,hs,ht⟩ := hr
    obtain ⟨v,hv,hvr,he⟩ := ih f.output z
      (fun g hg => hw g (List.mem_cons_of_mem _ hg)) ht
    have hf := hw f (by simp)
    rw [combined,List.mem_append] at hf
    rcases hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      have hg' := (List.mem_filter.mp hg).1
      have hout : g.output = .p := of_decide_eq_true (List.mem_filter.mp hg).2
      have hmem : ∀ t ∈ g::v, t ∈ source D := by
        intro t ht'
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact hg'
        · exact hv t ht'
      rcases source_input_cases D g hg' with hin | hin
      · have hgentry := source_input_a D g hg' hin
        subst g
        change Sym.a = port at hi
        subst port
        have he' : fs = expand v := by
          change (if Sym.p = q then wire :: fs else fs) = expand v at he
          exact he
        refine ⟨entry D :: v,hmem,?_,?_⟩
        · exact ⟨rfl,z,hs,hvr⟩
        · simpa [expand,entry,splitFlow,q] using congrArg (List.cons (entry D)) he'
      · obtain ⟨hinput,houtput⟩ := split_hidden g hin hout
        have hp : port = q := hi.symm.trans hinput
        subst port
        have hvr' : PortRun v .p z .b y := by
          rw [houtput] at hvr
          exact hvr
        have he' : fs = expand v := by simpa [houtput,q] using he
        refine ⟨g::v,hmem,?_,?_⟩
        · refine ⟨?_,z,(split_step g x z).mp hs,?_⟩
          · rw [hinput]
            exact hin
          · rw [hout]
            exact hvr'
        · rw [hinput,ite_eq_left rfl]
          simp only [expand,ite_eq_left (show g.input = .p ∧ g.output = .p from ⟨hin,hout⟩),he']
    · simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl
      · have hsame := (wire_step x z).mp hs
        subst z
        have hp : port = .p := hi.symm
        subst port
        exact ⟨v,hv,hvr,by simpa [wire,q] using he⟩
      · have hp : port = .p := hi.symm
        subst port
        have hmem : ∀ t ∈ exit D :: v, t ∈ source D := by
          intro t ht'
          rcases List.mem_cons.mp ht' with rfl | ht'
          · simp [source]
          · exact hv t ht'
        have he' : fs = expand v := by simpa [exit,q] using he
        refine ⟨exit D::v,hmem,?_,?_⟩
        · exact ⟨rfl,z,hs,hvr⟩
        · simpa [expand,exit,splitFlow,q] using congrArg (List.cons (exit D)) he'

/-- The public split word is unique, not just its endpoint
relation. In particular no extra hidden wire loops are possible. -/
theorem split_public_word_unique (D : Nat) (w : List (Flow Sym)) (x y : T)
    (hw : ∀ f ∈ w, f ∈ combined D) (hr : PortRun w .a x .b y) :
    w = expand (publicWord D) := by
  obtain ⟨v,hv,hvr,he⟩ := collapse_run_exact D w .a x y hw hr
  change PortRun v .a x .b y at hvr
  rw [public_word_unique D v x y hv hvr] at he
  exact he

end Split
end ResourceScanner
end TranscendentalSyntax
