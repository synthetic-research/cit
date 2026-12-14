# C3.2 continuation — Full closure and indexed source reflection

Issue #671. Review of the pinned Part III interfaces (977e7271, Definition Closure and execution, Definition Programmes and interactions, Lemma Execution at 1) against actual enriched acceptance.

## Source reflection

The earlier strict run 49278867987 at 6a1b501 completed successfully, including the surviving singleton coefficient inequality. Commit 83249a6 adds accepted_has_centre and weightedValueExecution_centre in Contraction/WeightedHiding/Support.lean. If every noncentre source contains a linkable selected label, and all selected labels of noncentres have the same sign, a nonempty accepted interaction consisting only of noncentres is impossible. Completeness would force a link and admissibility would give opposite signs, a contradiction. This does not require the degree-one leaf hypothesis or finite support. The weighted version extracts a positive centre whose clause avoids the unselected output symbols absent from the residual. It proves existence, not uniqueness of a centre.

Part III requires every selected literal to be linked, unlike ordinary enriched completeness, which tests Linkable. Commit d112a9e adds linkable_of_full_support, complete_iff_all_selected_labels and weightedValueExecution_centre_full_support. Full support makes every selected label linkable: flip its sign and keep its symbol and argument. For self-labelled input clauses this is exactly the full-selection completeness condition. This is not a proof that unrestricted enriched execution already has that condition.

For the constant wire, choose the centre predicate identifying the h-source indices. The noncentre wire has one selected positive literal, so the premises hold in the full-support self-labelled presentation. The generic drop residual has no Q-output symbol; support reflection extracts a positive h clause without Q-output literals. To finish the concrete reflection, apply the certified singleton inequality in the two compositions with the same h source presentation, first the counit and then dereliction. Still needed: exact coefficient transfer under the source-index embeddings and variant equality, and exact copying/drop/constant-wire equations. This does not yet instantiate the Mathlib lifting-obstruction theorem.

The new code is submitted to strict CI (83249a6: run 49282440188; d112a9e: run 49282618735). Do not count either as certified until its entire strict run succeeds.

## Direct presentation-invariance proof route (hand argument)

The complete category remains blocked on presentation invariance at one and identity/composition. Here is a useful alternative to taking graded finite truncations as in Part III's Lemma Execution at 1.

Fix a representative list for each configuration C, where the equivalence is permutation and bijective variable renaming. For every source index i of configuration C_i, choose once a position bijection and a compatible variable renaming to this representative. Transport occurrence links accordingly. This is possible even for repeated equal-valued positions: fix a bijection, never quotient positions by value. The resulting indexed interactions are equivalent to those using the canonical representatives, preserving residual variants and automorphism groups. In Lean the bridge between the current mutual-instance variants and these position/renaming witnesses must be established or reused explicitly.

Collapse source indices to their configuration classes. Over one fixed accepted interaction Gamma of the canonical family, with vertex set V and finite group G = Aut(Gamma), the refined indexed interactions mapping to its class form the action groupoid of G acting on assignments of an index i_v in the fibre over C_v to each vertex v. The action is by permuting vertices. There is no extra action on individual positions. More explicitly: choose an isomorphism from the collapsed representative to Gamma, transport its indices along that isomorphism, and observe that different choices give precisely one G-orbit; the refined automorphisms are the stabilizer. Conversely every assignment constructs an accepted refinement with the same residual.

For a refinement x = (i_v), let w(x) = product_v w_i_v. This is constant on G-orbits. For a finite group acting on an arbitrary set with invariant extended-nonnegative weight, the weighted orbit-stabilizer identity is

    sum_[x] w(x) / |Stab_G(x)| = (1 / |G|) sum_x w(x).

Each orbit is finite, of size |G|/|Stab|. Sum the equality for each orbit; all sums are nonnegative and finite denominators are positive, so infinity and zero coefficients cause no cancellation. Empty fibres yield no refinements and a zero product sum. Every accepted interaction has at least one vertex.

By finite distributivity over arbitrary nonnegative sums,

    sum_x product_v w_i_v = product_v (sum_{i : C_i = C_v} w_i).

Therefore the total refined contribution over Gamma is exactly the canonical contribution with the aggregated weights, divided by |G|. Partitioning the interaction sum by the collapsed class proves equality coefficientwise, since every refinement has the same residual variant as Gamma. This proves presentation invariance at one directly for fixed-selection closure, assuming the stated representative transport, orbit-stabilizer, and nonnegative sum reindexing lemmas. It needs neither finite support nor a grading. It is a hand proof route, not a Lean implementation, and uses standard finite-group action cardinality rather than a new priority claim.

This suggests a single reusable formalisation target: weighted refinement of source indices, followed by source representative transport. The latter must keep literal positions and variable scopes. The former is not an independence assumption about weights: assignments of indices are independent per vertex, and automorphism stabilizers account for the repeated indices. Once proved it will support composition on arbitrary at-one series and both erasure and deletion transports. The identity-wire and associativity theorems still need their own proofs; no declaration of a Prog category yet.

No main or manuscript changes; no admissions or audit weakening.
