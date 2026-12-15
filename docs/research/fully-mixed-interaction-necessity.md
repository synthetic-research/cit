# C5.8 — Fully mixed interaction necessity at exponential foci

Hand proofs, not independently reviewed or Lean certified. Paper III baseline 56d58fe9: s2-interfaces (definition of accepted interactions, source indices and isomorphisms, series at one, X1 presentation invariance, X2 staging, X3 independent parts), s3-observation (polars, transfer, tensor lattice), s4-types (Interval formulas, tight map identity). Follow-up to C5.6 bcbec3b37be48a36d59fdc5462d0bf2911aeaccb and C5.7 e578875da5901817509def7660cda5ea5fa1e5bd. No main or manuscript edits.

Write e=[] and F_q={q^n e:n>=0}, q an integer >=2. For a series u write a(u)=u(e). Nondegenerate tight type means both sides nonempty. Results concern unrestricted series at one, including arbitrary clause arities, weights, supports and cyclic interactions.

## 1. Source-subset decomposition of scalar execution

Let z be a fixed test series of a disjoint union of input interfaces R_1,...,R_k (additional interfaces and fixed input series allowed). On each R_i take an independently variable nonempty family G_i of points. Assume every tuple of choices executes against z and the fixed inputs to an accepted scalar P(u_1,...,u_k)e at F_q. In particular P is finite. By independent parts and nonnegativity,
  P(u_1,...,u_k) >= a(u_i) for each i.
All chosen series have pure finite literal-free parts, since any other literal-free contribution survives and is rejected.

By X1 present the input series with separate source-tagged indices, even if configurations coincide. Use one fixed index per configuration and source, assigning weight zero for absent clauses. Accepted classes under completeness are determined by indices, positions, links, unification and completeness on the fixed executed interfaces, not the weights or existence of unused positive-weight clauses. This permits a single index universe across all choices. The automorphism group keeps the index of every instance. Therefore each class can be assigned the subset J of variable sources from which it uses at least one instance. Sum its nonnegative class weight into P_J(u_J), restricting to classes with empty residual. Because every accepted outcome is pure, omitted nonempty-residual classes have zero total weight. The class weight of an interaction involving just the sources in J and fixed sources is independent of all u_i with i not in J, including their weights and supports. This gives the exact finite decomposition
  P(u_1,...,u_k) = sum_{J subseteq [k]} P_J(u_J).
Every P_J is finite at every allowed tuple, by nonnegativity and acceptance. There is no finiteness bound on the number of classes in a given contribution. Define H=P_[k], the total weight of fully mixed connected interactions. For k>=2 these cannot use literal-free input clauses, since such a vertex is isolated and an accepted interaction is connected. In the disjoint-interface typed setting, such a class contains at least one z instance, because input sources alone have no complementary literals on a shared symbol.

## 2. Arithmetic lemma and quantitative mixed-interaction theorem

Assume the scalar offsets a(G_i) are unbounded above for every i. Choose any base tuple u_i^0 and write P(u^0)=q^N. Independently choose u_i^1 in G_i with a(u_i^1)>q^N; indeed any such choices work. For epsilon in {0,1}^k write P_epsilon=P(u_1^{epsilon_1},...,u_k^{epsilon_k}) and define
  Delta P = sum_epsilon (-1)^(sum epsilon_i) P_epsilon.
For epsilon!=0 at least one high-offset input survives independently, so P_epsilon>q^N. Since P_epsilon is an integer power of q, q^(N+1) divides P_epsilon. Hence
  Delta P = q^N mod q^(N+1)
and |Delta P|>=q^N. This works for every integer q>=2 (not only prime q), every finite k>=1, and arbitrary real weights of the sources; integrality is only of the accepted outcome.

For any proper J, the terms in the alternating difference of P_J pair and cancel along a coordinate outside J. Hence
  Delta P = Delta H.
This identity uses a finite sum of finite real numbers, not a signed exchange of infinite class sums. The finite decomposition was established first by nonnegative summation.

Since H_epsilon>=0, the absolute alternating difference is bounded by 2^(k-1) times max_epsilon H_epsilon (each sign has 2^(k-1) corners). Consequently:

THEOREM. For every base tuple and every choice of alternatives with offsets greater than its observed weight,
  max_epsilon H(u^epsilon) >= P(u^0)/2^(k-1).
In particular some fully mixed connected interaction has positive weight on at least one corner. Moreover H is unbounded on the Cartesian product of any independently chosen subfamilies of the G_i whose offsets are unbounded. Proof: choose the base tuple in those subfamilies with arbitrarily large offset (hence large P), then choose the alternatives in the same subfamilies. In particular H is unbounded even after restricting every input to any prescribed scalar-offset tail.

The conclusion does not assert H>0 at every tuple, that H dominates the total outcome at the corner realizing the bound, or that a single fixed interaction class accounts for the growth. It is a statement about the total of positive classes using all varying sources, not necessarily about a single clause of z.

A related arithmetic consequence: no sum G of arbitrary real-valued functions each missing at least one of the k inputs can approximate P with a uniform finite additive error over these families. Its alternating difference vanishes, so if |P-G|<=C everywhere, |Delta P|<=2^k C, contradicted by a base with P>2^k C. This requires no positivity of G; positivity of H improves the quantitative bound for the actual class contribution.

The same result holds for any selected subset of input sources with unbounded offsets after fixing all remaining input sources at arbitrary valid values. One simply treats the others as fixed in section 1. For k=1 the arithmetic statement still holds, but literal-free singleton contributions need not be excluded; the genuinely mixed connected-interaction conclusion concerns k>=2.

## 3. Consequences for the binary-operation existence problem

By C5.5, a nondegenerate D(A,B)=(A tensor A*) tensor (B tensor B*) at F_q requires unbounded scalar offsets on all four atomic point/test predicates. Its test z must pass every sum of independently chosen atomic points by the tensor/stability identities.

Apply the theorem with k=4 and G_1=U, G_2=U^perp, G_3=V, G_4=V^perp on distinct leaf copies. For every such z, the contribution of connected interactions using all four leaf sources is unbounded, even on every product of unbounded-offset subfamilies. For any base observed weight q^N and the high choices as above some corner has fully mixed weight at least q^N/8. In particular a sum of separate tests, or any test whose interactions touch at most three distinct input sources, cannot witness nondegeneracy. Contributions from merely pairwise or three-source interactions cannot account for the accepted outcome, regardless of their magnitudes.

Now suppose a nondegenerate A admits the two typed binary operations m:A tensor A->A and n:A* tensor A*->A* of C5.6. Then D(A,A) is nondegenerate, so both sides of A have unbounded offsets. Read m as a scalar test against two independent A points and an independent A* point (the output test); acceptance follows from typed composition and stability. Similarly n is a test against two A* points and an A point. Hence each operation has fully mixed three-source contributions of unbounded weight, with the bound q^N/4 on some high-choice corner. This is a necessary condition for the maps themselves, not just the derived four-way test.

This forbids any such operation whose execution, when tested, decomposes into connected contributions of order at most two in its three external sources. It does not forbid nonlinear interactions of finite clause arity in general: chains through multi-literal inputs can connect more sources than any individual clause mentions.

## 4. Structural and degree consequences

For a test of a tensor of k inputs, form the incidence hypergraph on the k leaf interfaces, with a hyperedge for the ports touched by each positive literal-bearing clause of z. If this hypergraph disconnects the ports into two nonempty groups, no connected interaction can involve sources in both groups: each input clause is on just its own interface, and every z instance stays within one group. Hence a test of k independent unbounded-offset families must have connected incidence hypergraph (k>=2). This is only a necessary support condition, not sufficient for a fully mixed solvable interaction. Moreover any positive fully mixed class contains at least k input instances and at least one z instance, so has at least k+1 vertices and at least k links.

If each of the k families consists of points whose literal-bearing clauses have exactly one literal, every input vertex is degree one in the executed graph. Two different z vertices cannot be connected through these degree-one vertices. No z-z links exist because its signs are fixed on each input symbol. Thus an accepted connected class touching k>=2 inputs has exactly one z vertex; that clause must have a literal on every one of the k input interfaces. Scalar vertices and plain terms cannot link. Hence the theorem forces actual clauses of arity at least k in z, under this unary hypothesis. For arbitrary multi-literal inputs the conclusion is only about the connected class, not the individual clause arity.

By C5.6, a single nondegenerate D would give a constant interpretation A under which all finite nonempty multiplicative tensor words of A and A* have points and tests. C5.5 gives unbounded offsets on both A sides. For every k>=2 and every test of any such k-factor tensor, the theorem forces unbounded fully mixed class contributions, including positive classes of size >=k+1.

In particular no uniform fixed cutoff d on the total number of clause instances in accepted classes can preserve acceptance on all these tensor words and all independent typed input choices. To see the direct statement for a word with k>=max(2,d), truncate the test execution to classes of size <=d (d>=1), keeping the source presentation with degree 1 per instance. Truncation keeps the independent scalar singleton contributions, so the scalar coefficient is still >= each input offset; every truncated class depends on at most a proper subset of the k input sources since a fully mixed class requires >=k+1 vertices. If every truncated outcome were accepted at F_q, sections 1-2 applied to the truncated sums would force a nonzero fully mixed contribution, contradiction. This is a failure of exact acceptance under uniform degree truncation; it is not a claim that finite-degree approximations of numerical weights are impossible for each fixed tuple, and not a prohibition on finite presentations or finite arity of raw morphisms. Degree here is the number of source instances in the chosen degree-one presentation, as in Paper III.

## 5. Limits and next research

This is a general necessary condition on arbitrary cyclic and multi-literal interaction at exponential foci, without the earlier tagged-ground, observable-offset or replication assumptions. It connects arithmetic of scalar observation with genuinely high-order connected interaction. It does NOT resolve the existence of typed binary operations from C5.6. Unrestricted execution may supply the required classes and mixed contributions; no bound on them follows from the manuscript. Even a finite raw series can have arbitrarily large connected interactions. Do not infer general collapse, or that an individual clause must span all ports without the unary hypothesis.

The next precise task C5.9 is to use the forced fully mixed classes in the binary-operation scenario: investigate whether their repeated compositions and connected covers necessarily cause an infinite scalar outcome, or construct a type whose weights and unification constraints sustain the required unbounded mixed response while every individual observation remains finite. The mixed-contribution theorem only proves growth across choices of inputs, not divergence for any single choice; bridging those quantifiers is the key open obligation. Alternatively formulate a concrete restricted no-go theorem for classes with a uniform bound on cross-source participation under iteration, and test whether this holds for natural CIT morphism fragments.

Hand proof relying on pinned source definitions and earlier hand results C5.5-C5.6 for the application to D. No independent review, Lean certification, experiment or literature priority claim. No main/manuscript changes. This is a native interaction-algebra result, not a HoTT reconstruction target.
