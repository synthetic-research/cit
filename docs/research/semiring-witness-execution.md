# B4 — Two-level semiring execution and the limits of Boolean feasibility

Issue #671, 2026-12-14. Hand proofs with finite checks, not Lean-certified. Builds on [B1](changing-requirements.md), [B2](relational-boundary-execution.md), [B3](boundary-representation-rank.md). Distinguish three things: the internal semiring of assignment weights K, the external rational/characteristic-zero coefficient algebra of interaction classes, and any final operation evaluating the latter in K. They need not coincide.

## 1. Internal contraction

Fix finite nonempty value domains D_l for each immutable port label l. Let K be a nontrivial commutative semiring. On finite labelled positions P take a tensor F: product D_l -> K. For an admissible link e=(p,q) choose a fixed kernel J_e in K^(D_p × D_q), transposed when orientation is reversed. Each clause instance has its own independent position variables. Disjoint product is the external tensor product (multiply entries). For a matching M write U=P minus its endpoints, and define

    C_M(F)(y) = sum_{x on P, x|U=y} F(x) product_{e in M} J_e(x_p,x_q).

All sums finite. Closed boundary is a K-valued scalar (one entry); no-position unit is the tensor with entry 1_K, not all zero-port tensors. Tropical zero is infinity and its multiplicative unit is 0.

For disjoint M,N, C_N C_M = C_(M union N) by expanding finite sums and distributing factors; the N kernel depends only on surviving positions. Also C_(M disjoint union N)(F tensor G)= C_M(F) tensor C_N(G) when the links are within independent factors. These laws are natural under position bijections. No positivity, field structure, inverses, or principal unifiers are needed. Every contraction of an identically zero tensor is zero; nonzero output implies that every earlier partial contraction and every independently contracted component used by it is nonzero. This last implication is one-way even over a field: later contraction may cancel.

Consequently the B2 expand/collapse proof works verbatim for structural connected complete matchings with tensor boundaries, and for the full subgroupoid of matchings having nonzero final tensor, retaining only nonzero intermediate tensors. In the reverse construction a nonzero full residual ensures the inner components have nonzero tensors; expansion preserves the same final tensor. Include all decoration morphisms, not additional tensor stabilizers. Coloured deadline schedules from B1 still work. This is a connected staging theorem, not a statement about a monoidal groupoid of nonzero boundaries for arbitrary K.

## 2. Exactly when support is compositional (known algebraic criterion)

Let supp(F) be the relation of entries unequal to 0_K. The map s:K -> Boolean with s(k)=[k != 0_K] is a semiring homomorphism iff K is positive, meaning:

- a+b=0 implies a=b=0 (zero-sum-free);
- ab=0 implies a=0 or b=0 (no zero divisors).

Proof: the two conditions are exactly preservation of addition and multiplication; 0 and 1 are preserved because K is nontrivial. Thus support commutes with every finite tensor product and every matching contraction iff K is positive, provided the calculus includes arbitrary tensors and equality kernels on a two-element domain (and zero-port tensors). Sufficiency: apply s to each finite sum of products. Necessity: the product of zero-port tensors of values a,b witnesses a failure of multiplicativity; contraction of unary tensors (a,b) and (1,1) with equality yields a+b and witnesses a failure of additivity. Equivalently use two unary singleton values for the product witness. These witnesses are actual connected one-link contractions, with source and dual labels distinct. For the additivity witness the Boolean closure is feasible whenever at least one coefficient is nonzero. For the product witness take nonzero a,b with ab=0. Hence the condition is also necessary for nonzero closed scalar to be equivalent to existence of a locally supported assignment for every such connected graph.

Examples:
- Boolean, N, nonnegative rationals/reals, min-plus on nonnegative extended costs: positive. Support is exact Boolean feasibility, with infinity the zero of min-plus.
- Z, R, C: no zero divisors but additive cancellation. Connect (1,1) and (1,-1) with equality; two nonzero assignments, summed scalar 0.
- Z/4Z: nonzero factors 2 and 2 multiply to 0. Disconnected nonzero zero-port tensors likewise have zero product.
- A field is not positive: 1+(-1)=0. Characteristic zero is irrelevant to internal support.

Thus B2 Boolean feasibility is the exact support shadow of positive semiring execution only. For arbitrary K one can still retain separate feasibility and amplitude, e.g. contract a pair (support relation, K-tensor) componentwise, where the first is computed by Boolean operations and the second by K operations. This stores existential local-support feasibility independently of cancellation; it is not the support of the final tensor in nonpositive K.

This criterion is established prior art in semiring provenance. It is used here to identify the exact boundary of the Boolean interpretation, not claimed as a novel semiring theorem.

## 3. Outer interaction enumeration: two valid policies for zero

Define the external coefficient field to be Q (or any characteristic-zero field). There are two different based configuration algebras.

(A) Structural policy: retain every tensor as a formal configuration basis object, including the identically zero tensor on each port set. A zero tensor is an ordinary basis symbol, NOT the zero vector in the outer algebra. Product of basis configurations is labelled tensor product; it may have zero entries, but the resulting basis symbol is retained. The unit is the zero-port tensor 1_K. Elementary contraction sums over all admissible disjoint pairs, with their tensor residuals, even when the latter is zero. Acceptance requires connectedness and completeness, not nonzero amplitude. For this policy the ordinary graph-component groupoid decomposition works for every K.

(B) Nonzero policy: quotient the outer algebra by the ideal spanned by all identically zero tensor basis symbols, on every port set. It is an ideal since tensor products with a zero tensor are identically zero. It is stable under elementary contractions, projections, and port relabelling. The quotient has a basis of nonzero tensors, with product declared the outer zero vector whenever the tensor product is identically zero. Contraction to zero is rejected. For connected interactions, this counts exactly the nonzero-final-tensor classes, since zero terms never revive. The quotient is a valid associative unital algebra and inherits all contraction operator laws.

In particular define D_A over the outer field as sum of elementary pair contractions on representative positions, pi_Q as the absence-of-required-labels projection. For either policy, D_A^k/k! equals the matching sum of order k, because every order of a matching gives the same tensor, and identically zero intermediates give zero final terms under policy B. D_A is locally nilpotent, contractions commute, and the schedule algebra of B1 follows. For an invariant scalar weight per source object and positive integer degree, finite groupoid in each degree with finite automorphism groups, set

    S = sum_[i] (w_i/|Aut(i)|) z^degree_i [F_i].

The outer exponential enumerates unordered decorated instances with factorial and internal symmetry denominators. The matching sum followed by pi_Q selects complete matchings, and connected component decomposition proves

    log(pi_Q exp(D_A) exp S)
       = sum_[connected complete graphs] (w_graph/|Aut graph|) z^degree [F_graph]

under policy A, where all structural graphs are included. Policy B follows by applying the quotient homomorphism (including commuting with exp/log degreewise). Its RHS keeps only nonzero connected tensors. This is an equality in a Q-algebra of tensor-valued basis symbols, not an equality of arbitrary K-valued numbers. No division by |Aut| or k! inside K is needed, even in Boolean or finite characteristic.

**Obstruction to a stronger groupoid statement.** In policy B the groupoid of *all* nonzero disconnected matchings is not generally the free symmetric monoidal groupoid on nonzero connected matchings: two components each nonzero may tensor to zero. E.g. two zero-port components with scalar 2 over Z/4. If K has no zero divisors, every tensor product of finitely many nonzero tensors is nonzero (choose one nonzero entry per factor); thus the ordinary nonzero groupoid decomposition works in that case, even with additive cancellation. Conversely arbitrary zero-port examples force absence of zero divisors for this statement. Zero-sum-freeness is not required here, only for the Boolean shadow. In the presence of zero divisors the algebraic exponential formula still holds via the quotient, but it must not be justified by the false groupoid equivalence.

For policy A, specialization along any unital semiring homomorphism h:K->K' acts pointwise on tensors, preserves tensor and matching contractions by finite sums, and hence commutes with outer execution including exp/log (outer coefficient field unchanged). In policy B it additionally maps a basis symbol to zero when the specialized tensor vanishes. This descends because zeros remain zero. On decorated graph groupoids, specialization that creates zeros can remove accepted graphs; do not claim equivalence of accepted groupoids under arbitrary specialization.

## 4. Two measurements are genuinely different

At zero ports a graph residual is a tensor with entry t in K. In the based outer algebra [t] denotes a basis symbol, so [2] is not 2[1]. For two unary unit tensors over a two-element domain joined by equality, a single graph class has internal sum 2 and external class count 1. Conversely a single structurally admissible graph with cancellation can have internal amplitude zero. The outer class count under policy A is still one; under B it is zero.

Only when K admits an appropriate Q-algebra structure, or another target receiving both the outer coefficients and the internal values, can we evaluate [t] -> t linearly and multiplicatively on the zero-port outer algebra, and obtain a scalar sum of internal weights with external symmetry denominators. For example K=C works for formal degreewise evaluation; N does not receive 1/2, so extend to Q>=0 or use the rational external algebra. Tropical and Boolean evaluation cannot simply interpret the rational automorphism factors. Even for C, evaluating at z=1 requires a separate convergence argument. On open boundaries evaluation can use fixed named ports and a common coordinate space; do not silently identify distinct graph histories or change the source representation by splitting one tensor into separately indexed clauses.

A universal witness annotation for a fixed finite graph assigns independent commuting variables to source tensor entries and link kernel entries (shared variables when shared parameters are intended). Each boundary entry is a polynomial in N[X], the sum of monomials for assignments; any concrete finite-domain semiring evaluation is its specialization. This standard provenance construction commutes with internal contraction by distributivity. Keeping the polynomial boundary in the outer structural algebra retains the graph structure separately. It does not claim that the outer sum itself is universal in arbitrary semirings with division, nor that graph counting is determined by the internal tensor.

## 5. Weighted profile theorem and observable dimension

Extend B3 with finite named positive ports and dual domains. Define the weighted profile

    W_J(F)(y) = sum_x F(x) product_i J_i(x_i,y_i).

Full closure against independently indexed unary delta tensors at y gives one structural star with this internal scalar. Even if the scalar is zero, it is read as zero (under policy B, no nonzero class). With equality kernels this recovers each tensor entry. With arbitrary kernels equal weighted profiles suffice for equality of every fully attached graph residual, as follows: sum over each independent source instance's coordinates first, obtaining its W_J evaluated on adjacent context coordinates; then sum over remaining context assignments. The graph itself and all its decorations are kept. Thus equality of profiles is iff exact agreement of internal graph-residual readings for every closing test, with the necessity given by the one-star tests. This also gives equality of outer series of fully closed graph residuals under the same decorations, in either zero policy; no claim that equality of a single numerical aggregate under arbitrary outer weights implies graphwise equality. For the one-source unit-weight probes the based scalar distinguishes different t, with absence corresponding to zero in policy B.

Over a field K identify the finite profile map with L= tensor_i L_i, where L_i(y,x)=J_i(x,y). Its rank is product_i rank(L_i): reduce each matrix by invertible row/column transformations to a rectangular identity block with zero complement and tensor the transformations. The exact linear observational quotient of the vector space of all boundary tensors (including zero) is V/ker L, isomorphic to im L. Its dimension is this product. Any linear encoding from which all weighted probe values can be recovered has kernel contained in ker L and hence rank at least rank L; a coordinate system on im L attains it. This is linear dimension, not a bit lower bound, and assumes unrestricted field-valued tensors and exact scalar readings, not merely pass/fail foci. Equality kernels have full rank; total all-ones kernels of nonempty domains have rank one. If observations are only nonzero membership, this dimension claim does not follow. The matrix rank identity is standard linear algebra; its interpretation is the weighted analogue of the B3 profile quotient.

## 6. Evidence

Finite check over Boolean, N, Z, Z/4, and nonnegative min-plus: 8 selected binary factor tables per semiring, 4 kernels and 27 assignments of triangle links to absent/first/second stage. Compare each exact staged residual tensor against direct contraction. 55,296 comparisons per semiring, 276,480 total, no differences. Identically zero residuals respectively 31,968; 18,316; 6,592; 35,612; 18,252. This is a finite family, not exhaustive over all tensors, and tests neither groupoid nor outer exponential correspondence. The small cancellation and zero-divisor examples are explicit hand counterexamples. The companion script reproduces the check.

Prior art: Aji–McEliece, *The generalized distributive law*, IEEE Trans. Inf. Theory 46(2), 325–343 (2000), DOI [10.1109/18.825794](https://doi.org/10.1109/18.825794), is the established sum-product/distributivity framework. Green–Karvounarakis–Tannen, *Provenance semirings*, PODS 2007, DOI [10.1145/1265530.1265535](https://doi.org/10.1145/1265530.1265535), establishes semiring-annotated relational algebra and polynomial provenance. Grädel–Tannen, [Semiring Provenance for First-Order Model Checking](https://arxiv.org/abs/1712.01980) (2017), and the indexed provenance literature explicitly identify positivity with the support homomorphism. Bibliographic/abstract/indexed-excerpt comparison only, no new proof-level priority claim. Sum-product, support criterion, rank identity, and polynomial provenance are not new. The research contribution to assess is the separation of these semantics from the external connected matching groupoids, with exact conditions for the Boolean shadow, zero policies and schedule/exponential correspondence.

## 7. Scope and next gates

B4 supplies a finite-domain model, not an arbitrary infinite-domain integration theorem. To extend, require specified complete or summation semirings with Fubini/distributivity, local finiteness or convergence, and conditions for preserving support of infinite sums. No claims about quantum unitary evolution, probability normalization, quantum logic or HoTT follow merely from using C. No new Lean results. A1–A3 and B1–B4 now merit a verification checkpoint before additional abstract generalizations. Next: review/organize these proofs, then Track C (logical reconstruction), or formalize a focused fragment first. No main or manuscript changes.
