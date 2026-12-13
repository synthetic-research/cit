import TranscendentalSyntax.Execution.ResourceScannerWord
import TranscendentalSyntax.Execution.ResourceExecution

/-!
# Realizing a finite public word by an actual interaction

The generic chain uses each word entry as an instance, not as a new
source index. Its adjacent links are the only links.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourcePath ResourceInteraction ResourceOverlay ResourceClosure FiniteUnification

universe u
variable {ι : Type u}

def chain (is : List ι) : Interaction ι :=
  ⟨is,(List.range (is.length-1)).map fun j => (pos j,neg (j+1))⟩

theorem chain_link {is : List ι} {l : Link} :
    l ∈ (chain is).links ↔ ∃ j < is.length-1, l = (pos j,neg (j+1)) := by
  simp only [chain,List.mem_map,List.mem_range]
  exact ⟨fun ⟨j,hj,he⟩ => ⟨j,hj,he.symm⟩,fun ⟨j,hj,he⟩ => ⟨j,hj,he.symm⟩⟩

theorem chain_edge {is : List ι} {a b : Nat} :
    Edge (chain is) a b ↔ a < is.length-1 ∧ b = a+1 := by
  constructor
  · rintro (h | h)
    · obtain ⟨j,hj,he⟩ := chain_link.mp h
      have ha := congrArg (fun l : Link => l.1.inst) he
      have hb := congrArg (fun l : Link => l.2.inst) he
      change a = j at ha
      change b = j+1 at hb
      omega
    · obtain ⟨j,_,he⟩ := chain_link.mp h
      have hb := congrArg (fun l : Link => l.1.pos) he
      cases hb
  · rintro ⟨ha,rfl⟩
    exact Or.inl (chain_link.mpr ⟨a,ha,rfl⟩)

theorem chain_order (is : List ι) (hne : is ≠ []) :
    Order (chain is) (is.length-1) id := by
  have hpos := List.length_pos_iff.mpr hne
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    change i < is.length
    omega
  · intro i _ j _ he
    exact he
  · intro i hi
    exact chain_edge.mpr ⟨hi,rfl⟩
  · intro v hv
    change v < is.length at hv
    exact ⟨v,by omega,rfl⟩
  · intro i _ j _ he
    exact Or.inl (chain_edge.mp he)

theorem chain_open (is : List ι) : ¬ Edge (chain is) (is.length-1) 0 :=
  fun h => Nat.lt_irrefl _ (chain_edge.mp h).1

theorem chain_disjoint (is : List ι) : (chain is).endpoints.Nodup := by
  simp only [Interaction.endpoints,chain,List.flatMap_map,Function.comp_def,List.Nodup,List.pairwise_flatMap]
  constructor
  · intro i _
    simp [pos,neg]
  · refine List.nodup_range.imp ?_
    intro i j hij a ha b hb he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hij (congrArg Occurrence.inst he)
    · have hp := congrArg Occurrence.pos he
      cases hp
    · have hp := congrArg Occurrence.pos he
      cases hp
    · have hi := congrArg Occurrence.inst he
      change i+1 = j+1 at hi
      exact hij (by omega)

theorem chain_connected (is : List ι) (n : Nat) (hn : n < is.length) :
    (chain is).Reaches 0 n := by
  induction n with
  | zero => exact .refl 0
  | succ n ih =>
    apply Interaction.Reaches.tail (ih (by omega))
    exact ⟨(pos n,neg (n+1)),chain_link.mpr ⟨n,by omega,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩

/-- Reading a word with slot-indexed arguments agrees with wordPath. -/
theorem read_word (l r : Nat → T) (n : Nat) (f : Flow Sym) (fs : List (Flow Sym))
    (h : ∀ j g, (f::fs)[j]? = some g →
      l (n+j) = g.left.rename (slot (n+j)) ∧ r (n+j) = g.right.rename (slot (n+j))) :
    readPath l r id n fs.length = wordPath n f fs := by
  have h₀ := h 0 f rfl
  simp only [Nat.add_zero] at h₀
  induction fs generalizing n f with
  | nil =>
    change Path.one (l n) (r n) = _
    rw [h₀.1,h₀.2]
    rfl
  | cons g gs ih =>
    change Path.cons (l n) (r n) (readPath l r id (n+1) gs.length) = _
    rw [h₀.1,h₀.2]
    have ht : ∀ j g', (g::gs)[j]? = some g' →
        l (n+1+j) = g'.left.rename (slot (n+1+j)) ∧
        r (n+1+j) = g'.right.rename (slot (n+1+j)) := by
      intro j g' hg
      have hh := h (j+1) g' (by simpa only [List.getElem?_cons_succ] using hg)
      rwa [show n+(j+1) = n+1+j by omega] at hh
    rw [ih (n+1) g ht (by simpa only [Nat.add_zero] using ht 0 g rfl)]
    rfl

theorem chain_read (F : ι → Flow Sym) (is : List ι) (f : Flow Sym) (fs : List (Flow Sym))
    (h : is.map F = f::fs) :
    readPath (leftArg F (chain is)) (rightArg F (chain is)) id 0 (is.length-1) =
      wordPath 0 f fs := by
  have hlen := congrArg List.length h
  simp only [List.length_map,List.length_cons] at hlen
  rw [hlen,show fs.length+1-1 = fs.length by omega]
  apply read_word
  intro j g hg
  have hget := congrArg (fun l : List (Flow Sym) => l[j]?) h
  rw [hg,List.getElem?_map] at hget
  cases hi : is[j]? with
  | none => simp [hi] at hget
  | some i =>
    have he : F i = g := by simpa [hi] using hget
    subst g
    simp only [Nat.zero_add]
    exact ⟨leftArg_eq (show (chain is).instances[j]? = some i from hi),
      rightArg_eq (show (chain is).instances[j]? = some i from hi)⟩

end ResourceScanner
end TranscendentalSyntax
