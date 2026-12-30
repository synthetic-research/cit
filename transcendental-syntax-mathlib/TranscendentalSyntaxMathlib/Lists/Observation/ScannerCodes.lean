import TranscendentalSyntaxMathlib.Lists.Observation.ScannerTransport
import TranscendentalSyntax.Width.Scanner.CodeExecution

/-!
# Ground codes: the weight `1`

Theorem 3.5 "Ground codes" (RES-210) of Paper IV (Resources), Section 3.3, part (2), its last
words: the residual of the new flows is `E_fine` with the same replacements, "a balanced flow of
rank 2^D, with the weight 1". The rest of part (2) is `ResourceScanner.codes_execution` in the
core (`Width/Scanner/CodeExecution.lean`).

* **The weight `1`** (`codes_groupoidWeight_one`): with each new flow at the weight `1`, every
  accepted interaction of the new flows, executed on `{e}` under completeness, has the weight
  `w(Γ) / |Aut Γ| = 1`. It is an accepted interaction of the scanner
  (`ResourceScanner.codes_accepted_iff`), whose weight is `1` (`scanner_groupoidWeight_one`).

Readings: those of the core module, (R7) and (R8): the new flows are indexed by the flows of the
scanner, `nm` is injective and the ballasts of the levels `i ≤ D` are ground.

Uses, from the core: `Interaction`, `Interaction.Accepted`, `Completion.closed`, `Term.vars`,
`ResourceInteraction.programme`, `ResourceScanner.Phase`, `ResourceScanner.Sym`,
`ResourceScanner.T`, `ResourceScanner.Source`, `ResourceScanner.selected`,
`ResourceScanner.codeFlow`, `ResourceScanner.codes_accepted_iff`; and, from the package:
`groupoidWeight`, `scanner_groupoidWeight_one`.
-/

namespace Contraction
namespace QuantitativeZeta

open TranscendentalSyntax ResourceInteraction ResourceScanner

/-- **The weight `1`** (Paper IV, Theorem 3.5(2), RES-210): for an injective `nm` and the
ballasts of the levels `i ≤ D` ground, with each new flow at the weight `1`, every accepted
interaction of the new flows, executed on the hidden symbol under completeness, has the weight
`w(Γ) / |Aut Γ| = 1`, as an accepted interaction of the scanner
(`ResourceScanner.codes_accepted_iff`, `scanner_groupoidWeight_one`). With
`ResourceScanner.codes_execution` (exactly one class, whose residual is `E_fine` replaced), the
new flows execute to that flow with the weight `1`. -/
theorem codes_groupoidWeight_one {nm : Phase → Sym} (hnm : Function.Injective nm) {β : Nat → T}
    (D : Nat) (hβ : ∀ i ≤ D, (β i).vars = []) (δ : Interaction (Source D))
    (ha : δ.Accepted (programme fun f : Source D => codeFlow nm β f.val) selected .closed) :
    groupoidWeight (fun _ => 1) δ = 1 :=
  scanner_groupoidWeight_one D δ ((codes_accepted_iff hnm hβ δ).1 ha)

end QuantitativeZeta
end Contraction
