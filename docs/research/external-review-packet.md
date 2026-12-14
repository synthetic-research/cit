# External mathematical review packet

Prepared 2026-12-14. This is a request for independent mathematical scrutiny, not a claim of external certification. No reviewer has been contacted.

## First priority: H4 (ordinary existence)

Read [Complexity and Compression in Linear Balanced Wirings](https://github.com/synthetic-research/transcendental-syntax/blob/b9f4dc82/research/balanced-wiring-complexity/balanced-wirings.tex), together with the [review-edition checkpoint](https://github.com/synthetic-research/transcendental-syntax/blob/b9f4dc82/research/balanced-wiring-complexity/review-edition-checkpoint.md), [three-variable soundness note](https://github.com/synthetic-research/transcendental-syntax/blob/b9f4dc82/research/balanced-wiring-complexity/three-variable-soundness.md), and reproduction sources in the same directory. The independent internal review [7692921135](https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7692921135) reports an eight-page clean build and no counterexample. This packet does not rerun that build.

The candidate theorem is NL/P/PSPACE/EXPSPACE completeness for cyclic existence in explicit linear depth-balanced binary root wirings at caps 0/1/2/at least 3. No specified initial configuration or length bound. The five falsification targets from the original checkpoint are:
1. One-hole exact return, including cuts in ground equality macros, and legal suffixes.
2. Two-hole protected-fork transport and polynomial-size word-preserving pruning.
3. Three-hole virtual tape invariant and rank/reset soundness on arbitrary malformed starts.
4. Fixed-signature decoder reflection and exact witness/grammar lower bounds.
5. Signed-interface closure correspondence and priority relative to resolution algebra and rewriting.

Ask for a verdict on each target: proof accepted, concrete gap/counterexample, or insufficient evidence. In particular, the finite tests do not prove the arbitrary-start soundness lemma.

## Second priority: quantitative observation

Read the [consolidated note](quantitative-observation.md). Its certified checkpoints are:
- [CR3 c65fb20](https://github.com/synthetic-research/transcendental-syntax/commit/c65fb2022e069c6ca4e8faeb123c041cae7d9283), [strict run](https://github.com/synthetic-research/transcendental-syntax/actions/runs/49254187470): actual weighted scanner contextual lower bound under explicit freshness, positive finite weights and zero source offset, plus normal-form and focus classification theorems.
- [CR4 5192190](https://github.com/synthetic-research/transcendental-syntax/commit/5192190dd3d3cc12ea04673423cb0a1bb998a4fc), [strict run](https://github.com/synthetic-research/transcendental-syntax/actions/runs/49254966096): harmonic execution finiteness iff complex spectral radius of the bounded ground adjacency matrix is below one. This is not equality of the trace and execution scalar.

The final reorganised CR3 checkpoint [d93aaf0](https://github.com/synthetic-research/transcendental-syntax/commit/d93aaf07619fb7430247c8f61ea681e6e82fe396) passed [all strict CI checks](https://github.com/synthetic-research/transcendental-syntax/actions/runs/49256902564). See also the [targeted prior-art comparison](priority-comparison.md), which records the evidence limits for the related rewriting literature.

Review mathematical hypotheses as well as proof correctness. For CR3, check independent freshening in every deleted occurrence, extended-real masking, and arbitrary-context sufficiency in each focus regime; compare the scope to s-semantics and negative constraint independence. The exact-unit tomography uses nonnegative real test weights, not rational-only tests. The scanner result concerns flat presentation rank, not arbitrary compression or computational hardness.

For CR4, review the word/rotation/stabiliser bridge, finite ground truncation, power reflection and bounded multiplicity. The exterior-power zeta identity is a separate hand proof: periodic points must be converted to fixed-point acceptance via power reflection, and signed determinant factors may cancel at one. Compare explicitly with cyclic-language and symbolic-dynamics zeta theory. Do not infer exact scalar equality from the certified convergence comparison.

## Separate complexity extensions

Keep the one-hole PosSLP classification conditional pending the complete word/weight-preserving compiler and minimum-cut/stabiliser transfer. Compare its acyclic call structure with Etessami–Yannakakis. The weighted two-hole upper bound still needs the polynomial-bit word-preserving pruning representation. The unbalanced scalar-range compiler and analytic examples are not prerequisites for review of H4 or the certified balanced convergence theorem.

## Decision record

Priorities: outside H4 reader first; then quantitative proof/priority review. Reopen exploration only in response to a specific mathematical objection or a separately approved new hypothesis. No E5 claim, no submission or authorship decision. Record findings at theorem level, not as a general endorsement of the project.
