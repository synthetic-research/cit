# C5.10 — Replication cycle budget and dual-operation obstruction

Hand proofs, not independently reviewed or Lean certified. Paper III baseline 56d58fe9: s2-interfaces (configuration product, accepted interactions, X1-X3), s3-observation (transfer and stability), s4-types (tensor and typed map identity), s6-decide (Growth theorem, cycle rank >=2 implies divergence). The existing Growth theorem is NOT claimed new. Follows C5.6 bcbec3b37be48a36d59fdc5462d0bf2911aeaccb, C5.7 e578875da5901817509def7660cda5ea5fa1e5bd, C5.8 aa609f0d1f22e1a0f87479682f151023c213d9f7, C5.9 9742cfe1c33562de4b295d5c33017b602320750d. No main/manuscript edits.

Let e=[], F_q={q^n e:n>=0}, integer q>=2. For a series u, a(u)=u(e). Nondegenerate tight means point and test predicates nonempty. For a fixed source series, call a literal-bearing positive configuration C N-replicable if its configuration product C^N, formed by concatenating N renamed-apart copies, also has positive coefficient in that same source. Call a series N-rich if all its literal-bearing positive configurations are N-replicable. The C5.6 replication-rich condition implies N-rich for every N>=1. Here triplication alone will suffice. All source tags are kept separate under presentation invariance.

## 1. Exact cycle-rank formula for replicated vertex merging

LEMMA. Let Gamma be a positive accepted connected interaction in a source-tagged presentation, on a fixed executed interface. Write b=|E|-|V|+1 for its multigraph cycle rank, with parallel links and self-links counted as usual. Select s>=1 DISTINCT vertices of Gamma, such that each corresponding source configuration C_i is N-replicable in its own source, for a common integer N>=2. Then the same source programme has a positive accepted connected class Gamma' with cycle rank
    b(Gamma') = N b(Gamma) + (s-1)(N-1).
The source series need not themselves be N-rich; the condition is local to the selected vertices.

Proof. Take N disjoint copies of the entire accepted graph with all instance variables renamed apart. For each selected vertex i, replace its N copies by ONE instance of C_i^N, retaining all former positions in the corresponding renamed-apart subconfigurations. The new index is in the same source, with positive weight. Even if several selected vertices have the same configuration/index, their merged vertices remain distinct instances, allowed by the programme semantics. Keep every link and attach its ends to the corresponding positions; no occurrence acquires two links. The equations are exactly the original N disjoint systems up to renaming, since no variable is shared between subconfigurations of C_i^N. The original solutions therefore combine to a solution. Completeness and the executed-symbol restriction hold at each retained position. Connectivity follows because each of the N connected copies meets the first merged vertex. Parallel links or loops created by identification are allowed; positions remain distinct. No condition on structural maximality is used: we are in Paper III's completeness-based execution. The resulting interaction has N|E| links and N|V|-s(N-1) vertices. This gives the formula. All weights are positive and the automorphism group is finite, so its class contributes positively. If the original residual was empty then the new residual is empty as well; even otherwise the Growth theorem concerns augmentation. QED.

THEOREM (replication budget). In any execution of finite augmentation, every positive accepted class and every such selection must satisfy
    N b + (s-1)(N-1) <= 1.
Indeed a class violating this bound gives a positive rank>=2 class. Restrict to its finitely many positive source indices, replacing any positive infinite coefficients by positive finite lower bounds if necessary. The existing Growth theorem (Part III 56d58fe9, s6-decide, Growth(1)) gives infinite augmentation on this finite subprogramme; presentation invariance and monotonicity give infinite augmentation in the original. This uses no H condition or bound on original support. Arbitrarily small positive weights do not avoid factorial cover divergence.

Consequences:
- A positive unicyclic class cannot contain even one 2-replicable vertex.
- A positive tree class cannot contain two distinct 3-replicable vertices.
- A positive tree class cannot contain three distinct 2-replicable vertices.
- Any finite execution has at most one 3-replicable vertex in each nontrivial connected class (and if one is 2-replicable as well, that class is a tree).
This is not a sufficient condition for convergence; there can be other causes of divergence (C5.9). In particular it is not a classification of the allowed source programmes.

## 2. Star reduction against a replication-rich point

Let u and x be on complementary signed interfaces with a finite pure scalar interaction. Assume u is both 2-rich and 3-rich (e.g. replication-rich). All nontrivial connected classes use at least one instance from each source, since no same-source link is possible on a fixed-sign interface. The budget says there is exactly one u vertex and the class is a tree. Therefore every x vertex in it has exactly one link, since the only possible neighbour is the single u vertex and two links to it would make a parallel-edge cycle. Completeness on the entire interface implies every such x configuration has exactly one literal. Thus all nontrivial positive contributions are cappings of a single u configuration by unary x clauses. In particular deleting every x clause with two or more literals leaves the outcome unchanged (as a raw series, not merely its augmentation). Scalar-only clauses survive independently.

If u and x are both 3-rich, then NO positive nontrivial connected class exists in a finite execution: any link has two distinct literal-bearing endpoints, each 3-replicable. Thus the only outcome is lf(u)+lf(x), with lf denoting the literal-free part. At F_q these scalar parts are pure and finite whenever accepted.

For a type A generated by a family of 2- and 3-rich points, every test of A remains a test after deleting its multi-literal clauses, since that deletion does not change any outcome against the generators and polar identity applies. No claim that the deleted clauses are absent, or that all points of A remain rich after taking closure. This is a new use of the Growth theorem: a structural reduction of execution against replication-rich sources, beyond the original unary-capping hypothesis.

## 3. Two-source no-go theorem at exponential foci

THEOREM. Suppose a fixed scalar test z accepts all independent tuples from two families G_1,G_2 (with possible other inputs fixed), both on disjoint signed interfaces, and both consist of 3-rich series with unbounded scalar offsets. This is impossible at F_q.

Proof. For any fixed tuple the accepted output is finite. A fully mixed class involving both variable sources would contain two distinct 3-replicable vertices: its vertices from these sources must be literal-bearing, since scalar-only vertices are isolated. The cycle budget rules it out. Hence the fully mixed contribution H of C5.8 (k=2) is identically zero. But C5.8 shows H must be unbounded: choose base outcome q^N, choose both alternatives with scalar offsets >q^N, and the alternating difference of the four outcomes is q^N modulo q^(N+1), while all proper-source contributions cancel. Contradiction. QED.

This argument is valid with additional fixed input sources and arbitrary nonnegative test weights and supports. It does not require any replication condition on the test itself, on the fixed sources, or on the type's other side.

There is also a useful bounded conclusion without assuming both families have unbounded offsets. If all choices are accepted, the same source decomposition is additive:
    P(u,v)=c+L(u)+R(v),
where all terms are finite and nonnegative, L(u)>=a(u), R(v)>=a(v) by the scalar singleton terms. If L and R both take at least two distinct values, choose increasing pairs independently: the four outputs form a strictly positive additive rectangle in S={q^n}, forbidden by uniqueness of positive differences of powers. Therefore at least one of L,R is constant on its whole family. In particular if the first family's offsets are unbounded then the second family's offsets are bounded by any base outcome P(u_0,v_0), and vice versa. If G_1 and G_2 are relabelled copies of the SAME family G, then all its offsets are bounded by P(u_0,u_0) for each u_0 in G, even without a priori unboundedness. This uses only finite sums and exact arithmetic, not continuity.

## 4. Stronger dual-map and binary-operation obstructions

Let A be nondegenerate tight at F_q and assume it contains an unbounded-offset family G of 3-rich points (not necessarily generating A; no bounded arity or finite support required anywhere).

(a) There is NO typed map A->A*. Indeed such a map, read as a test on A tensor A, would pass all pairs of points of G by the typed map identity/staging. Section 3 forbids this. More generally, for any such map and nonempty family of 3-rich points G, their offsets would be bounded by the observation against two copies of any fixed u_0 in G.

(b) There is NO typed map A tensor A->A. Fix any test x of A (nondegeneracy) and postcompose the putative operation with x, obtaining a test of A tensor A. This must pass all pairs of G, again impossible. Equivalently no test of A tensor A exists at all: it has points but no tests, so its tight point predicate is top. This is stronger than merely ruling out a particular typed operation. It does not claim that A tensor B is top for every B; the second source must have the rich unbounded-offset family as well.

(c) By duality, if A* has an unbounded-offset 3-rich family then Hom(A*,A) and Hom(A* tensor A*,A*) are empty. Thus either side's possession of such a family suffices to rule out the binary-operation scenario of C5.6 and a nondegenerate D(A,B) for every B. The latter also follows from the C5.5 necessary dual maps. The conclusion is local to the given A; general tight collapse is still open.

(d) General version: for nondegenerate T,W at F_q, if both T and W* have unbounded-offset 3-rich families, then Hom(T,W) is empty. No bounded-arity condition on W. This is a different hypothesis from C5.6's original no-map theorem (which had only one rich family and bounded target arity), so neither is claimed to imply the other in full generality. The dual-map/binary-operation special cases above remove the bounded-arity condition because the same rich family appears twice.

## 5. C5.7 amplification now excludes all observable unary generator types

C5.7 constructs replication-rich tests with unbounded scalar offsets for every nonempty plain-free unary generator family with positive capping-observable offset a(u)=c+R_u(H) and nonempty F_q polar. The original corollary additionally required pointwise bounded arity of the tight closure to rule out A*->A using C5.6.

That additional hypothesis is now unnecessary. Apply section 4(c) to the amplified tests, considered as points of A*. Therefore ANY atomic type satisfying C5.7's amplification hypotheses cannot occur in a nondegenerate D(A,B), irrespective of how large or infinite the clause arities of its closure points become. No ground-tag coverage or exact characterization of the closure is needed. The same holds if the dual atomic type satisfies those hypotheses. This strictly strengthens the previous deduction from the amplification theorem; it does not claim that its hypotheses are necessary or that arbitrary polar predicates admit rich families.

## 6. Limits, next investigation

This is a general topological obstruction to a class of dual-compatible algebras. It does NOT prove that a nondegenerate tight type with unbounded offsets must have an unbounded-offset 3-rich family on either side. That is the remaining gap in applying the theorem globally. C5.9's tagged cyclic example does not contradict the budget: its variable unary/binary generator clauses are not 3-replicable. The general finite observations there remain possible.

Next C5.11: investigate local triplication rather than globally replication-rich series. Is there a way to force at least two triplicable vertices into a fully mixed accepted class using the two typed binary operations, polar closure, or other native constraints? Alternatively construct a type with both offset sets unbounded and both dual binary operations while maintaining the replication budget (at most one triplicable vertex in every finite class). The local lemma does not require every clause of a source to replicate, so weaker hypotheses may suffice. Do not assume raw binary operations generate configuration products, or that unbounded offsets force triplication.

Hand proofs, no independent review, Lean certification, experiment, or literature priority claim. No main/manuscript edits. Native CIT interaction algebra, not HoTT reconstruction.
