import TranscendentalSyntax.Width.Scanner.Potential
import TranscendentalSyntax.Width.SplitScanner.Scanner

/-!
# A decreasing potential for arbitrary split scanner states

The potential of the original scanner (`ResourceScanner.potential`, in
`Width/Scanner/Potential.lean`) is computed from the actual context frames,
not from an assumed well-formed initial state. Malformed inherited contexts
may block execution, but do not invalidate strict descent on a matched
navigation rule. The split potential doubles it and adds one at the port
`p`, so that the identity wire, which keeps its term, also descends.
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction

def splitPotential (D : Nat) (port : Sym) (t : T) : Nat :=
  2 * potential D t + if port = .p then 1 else 0

theorem hidden_descent (D : Nat) (f : Flow Sym) (hf : f ∈ combined D)
    (hin : selected f.input) (hout : selected f.output) (x y : T)
    (hs : Step f x y) :
    splitPotential D f.output y < splitPotential D f.input x := by
  rw [combined,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨hg,ho⟩ := List.mem_filter.mp hg
    have hp : g.output = .p := of_decide_eq_true ho
    rcases source_input_cases D g hg with ha | hi
    · have he := source_input_a D g hg ha
      subst g
      change selected .a at hin
      rcases hin with h | h <;> cases h
    · obtain ⟨h₁,h₂⟩ := split_hidden g hi hp
      have hd := original_descent D g hg hi hp x y ((split_step g x y).mp hs)
      unfold splitPotential
      rw [h₁,h₂]
      change 2 * potential D y + 1 < 2 * potential D x + 0
      omega
  · simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have he := (wire_step x y).mp hs
      subst y
      change 2 * potential D x + 0 < 2 * potential D x + 1
      omega
    · change selected .b at hout
      rcases hout with h | h <;> cases h

end Split
end ResourceScanner
end TranscendentalSyntax
