# C5.6 — Dual reachability, binary operations, and replication obstruction

Hand proofs, not independently reviewed or Lean certified. Baseline Paper III 56d58fe9, s2-interfaces (complete execution, independent parts, presentation at one, composition), s3-observation (transfer and tensor of closed predicates), s4-types (tight tensor/map identity and functoriality), s5-proofs (Cappings). Follow-up C5.5 84122cc4fb34cc367d8a51085acb0669cf90ce3b. No main or manuscript edits. Write e=[] and 0 for the zero series. Fpow={2^n e:n>=0}; the arithmetic arguments below also apply to F_q for integer q>=2.

A tight type is nondegenerate if both its point and test predicates are nonempty. All statements concern unrestricted series at one. No finite-presentation claim.

## 1. Exact reduction to a single atom and two binary operations

Let D(A,B)=(A tensor A*) tensor (B tensor B*).

THEOREM. The following are equivalent at Fpow:
(i) some tight atomic types A,B have nondegenerate D(A,B);
(ii) some tight atomic type A has nondegenerate D(A,A);
(iii) some nondegenerate tight atomic type A admits typed raw maps
    m:A tensor A -> A, n:A* tensor A* -> A*.
(iv) some nondegenerate tight atomic type A has a reachability class (mutual existence of typed maps) containing A* and A tensor A.

The equivalence itself is structural, independent of arithmetic, for the manuscript's tight construction with bottom=empty. At Fpow C5.5 additionally identifies these conditions with failure of tight uniformity of zero on D* par D.

Proof:
(i)->(ii): choose z a test of D(A,B). All atomic point/test predicates are nonempty, since a bottom factor makes the tensor bottom. Fix a point of A* and a point of B, and partially execute z against them. Remaining inputs are A and B*, so by staging and tightness this series is a map f:A->B. Fix a point of A and a point of B* instead to obtain g:A*->B*. Tensor id_A,id_A*,f,g to obtain a typed map D(A,A)->D(A,B). Pull back z along this map. D(A,A) also has points by taking sums of atomic points. All port copies distinct, relabelling implicit.

(ii)->(iii): take a test z of D(A,A), reorder its ports to A,A,A*,A*. Fix one point x of A* and partially execute z on that port. The remaining series, read as a morphism with the two A ports as input and the remaining A* port as the dual of the output, sends every sum of two A points into A, by staging. Since A has closed points, transfer extends this to the closure of the sums (the point predicate of A tensor A). Thus it is m:A tensor A->A. Fix instead a point u of A, and exchange roles, to obtain n:A* tensor A*->A*.

(iii)->(ii): tensor m and n to obtain D(A,A)->A tensor A* after the symmetry. The raw identity wire is a test of A tensor A*: against u+x it gives x o u in F, and transfer/stability handles the closure. Pull this test back. D(A,A) has points because A is nondegenerate.

(iii)->(iv): (ii) and C5.5 dual-map obstruction give mutual reachability of A and A*. Map A->A tensor A by tensoring its identity with any fixed point of A (and the unit isomorphism); m supplies the reverse map. The fixed point is a map from the tensor unit by Paper III. Conversely (iv)->(iii): choose m:A tensor A->A from mutual reachability; choose g:A*->A, f:A->A* and put n=f o m o (g tensor g). QED.

No associativity, commutativity, unit or algebra laws for m,n are required or asserted. They are just typed binary operations. Mutual dual maps alone are necessary, not known sufficient: the theorem adds a binary operation. This does not prove that either dual maps or the stronger data exist.

## 2. Consequence: an entire multiplicative fragment would be nondegenerate

If the conditions above hold, every unit-free formula whose atoms are all interpreted by the same A is mutually reachable with A. Proof by induction. Base A and A* by (iv). For tensor, mutual maps between factors and A tensor to maps both ways between their tensor and A tensor A, and use (iv). For par, use duality and the tensor case (or first dualize both mutual maps, then tensor them and dualize back). A raw morphism out of a type with a point forces the target to have a point, and a raw morphism into a type with a test forces the source to have a test. Hence mutual reachability with nondegenerate A implies nondegeneracy. This statement concerns a single interpretation, not uniform points or derivability. In particular arbitrarily long finite tensor words of A and A* would all have points and tests; iterating m,n explicitly gives their tests. Finding one isolated nondegenerate four-factor tensor is equivalent to finding this persistent class.

At Fpow, by C5.5 the existence of such an A is equivalent to zero not being tight-uniform on D* par D (where D denotes the formula with alpha,beta), and its nonexistence is equivalent to every raw series being tight-uniform there. This is an exact existence problem, not a solution to it.

## 3. Scalar-offset uniqueness within a literal series

For a series w let lf(w) be its literal-free part, a(w)=w(e), and lit(w) the restriction to configurations containing a literal. If a tight type T has points and tests, their literal-free parts are pure finite scalar series by independent parts. Suppose the scalar offsets of its tests are unbounded.

LEMMA. For any fixed raw literal-bearing series r (with no literal-free clauses), there is at most one finite a>=0 with a e+r a point of T.

Proof: if none exists there is nothing to prove. Otherwise choose a fixed test x of T. The outcome x o r is pure finite, say c e, because adding the existing a e gives a pure finite accepted outcome (no cancellation). Choose another test y with a(y)>c. Similarly y o r=d e is pure finite and d>=a(y)>c. For any candidate a, both a+c and a+d are in S={2^n:n>=0}. The fixed positive difference d-c has at most one representation as difference of two elements of S, since factoring out the smaller power of 2 leaves an odd integer. Hence a uniquely determined. Dual statement interchanges points/tests. Works for integer q>=2 by maximal q-divisibility of q^k-1. QED.

Thus for a candidate nondegenerate D at Fpow, all four predicates (unbounded offsets on both sides by C5.5) are graphs of partial scalar-offset functions of their literal-bearing series. This is stronger than the trivial observation that scalar-only points are absent: no literal-bearing series, even infinite, admits two different offsets. It says nothing about continuity or computability of the function.

A useful corollary: any raw typed map T->W into a nondegenerate type W whose tests have unbounded offsets must distinguish inputs with different offsets if the output literal series were fixed and the input offsets unbounded. Indeed independent scalar parts force output offsets >= input offsets, whereas the lemma fixes the only possible output offset. We will use this precise obstruction below.

## 4. Replication of interactions: a new general obstruction to dual maps

Call a raw series x replication-rich if for each positive-weight literal-bearing configuration C of x and each integer N>=1, the N-fold configuration product C^N (concatenate N renamed-apart copies; disjoint variables between copies) has positive weight in x. This is a support condition, not a statement that its coefficients are powers, or that x itself is obtained by a copying operation. A family of such series need not have common support or uniform weights.

LEMMA (replication of a through-interaction). Suppose f:R->S is any raw morphism, x a replication-rich point of R, and an accepted connected interaction of x+f on R uses an instance of a literal-bearing clause C of x and has a residual with s>=1 output literals on S. Then f o x has positive-weight residual configurations with N s output literals for every N>=1.

Proof: take N disjoint renamed copies of the accepted interaction. In each copy choose the instance of C corresponding to the chosen original vertex. Replace these N vertices by one instance of C^N, which exists with positive weight in x, and attach the old links to the corresponding positions in each copy of C. This is one connected graph since each connected copy now shares the merged vertex. Every executed literal is still linked exactly once and to an opposite sign on its symbol. Variables in the N subconfigurations of C^N are independent; use the N original unifiers on the disjoint variable sets, so the link equations are solvable. The interaction is complete on R, connected, and has N s output literals (the residual may also contain plain terms, irrelevant to the literal count). It is an accepted interaction under the manuscript's complete-execution rule. The source weights are positive; its automorphism group is finite because the graph is finite, hence its class weight is strictly positive, including the possible infinite case. Presentation invariance and nonnegative summation ensure it contributes positively to f o x. QED.

If f o x has bounded output clause arity (a bound on the number of output literals in every positive clause, specific to this point), the lemma rules out EVERY through-interaction with output literals. An accepted interaction leaving an output literal and not using x must be a singleton instance of a clause of f without any input literal: f's input signs are all fixed per symbol, so no internal f-f link on R is possible, and completeness would fail for an input literal. An interaction using only x cannot leave output literals (its interface is R). Thus the literal-bearing part of f o x is precisely the fixed zero-input literal-bearing part of f. This assertion covers arbitrary mixed/multi-literal f clauses and arbitrary support of x; it is not restricted to stars or ground tags.

THEOREM. Let T,W be nondegenerate tight types at Fpow. Suppose:
- T has a family of replication-rich points with unbounded scalar offsets;
- W has tests with unbounded scalar offsets;
- every individual point of W has bounded clause arity, with the bound allowed to depend on the point.
Then Hom(T,W) is empty.

Indeed if f were a typed map, all images of the designated family are points of W of bounded clause arity, so by the preceding lemma have identical literal-bearing series. Section 3 forces their scalar offsets to equal one fixed finite number, but independent parts make them at least the unbounded input offsets. Contradiction.

Stronger contrapositive: under the first two hypotheses, any typed f must send at least one designated point to a point of W having unbounded clause arity. It is not enough for W to have a sequence of points with larger and larger finite arities. In particular a nondegenerate D cannot use an atom A whose dual has a replication-rich unbounded-offset family and whose points each have bounded clause arity, or vice versa. Apply C5.5's required dual maps in the respective direction.

C5.5's x_m satisfy replication richness (the product of k identical ground caps repeated N times is C_(Nk), all these coefficients positive), with offsets 2^m unbounded. All points of its U are unary, so this theorem subsumes the previous no-map proof and removes its ground/single-clause special assumptions. The new obstruction is a general property of connected interaction under vertex replication and nonnegative weights. No application of it to arbitrary T without a replication-rich family is justified.

## 5. Next investigation

We did not settle whether a tight atomic type with unbounded offsets on both sides admits mutual maps to its dual. We sharpened the target: existence of a nondegenerate atom with mutual dual maps AND one binary tensor operation, equivalently operations on both dual sides, is exactly existence of a counterexample to the known D-collapse at exponential foci. The replication theorem rules out a broader family of candidate types.

Next C5.7: try to construct such a pair of operations or prove they cannot coexist. A specific promising restricted case is a type and dual both with pointwise bounded arity: the replication obstruction says a successful interpretation cannot have an unbounded-offset replication-rich family on either side; one can ask whether polar closure forces such a family, or another source of unbounded arity. Another route is an explicit candidate with unbounded arity on both sides and arithmetic control of connected covers. Do not assume polarity generates replication-rich families; that is open. No independent review, Lean certification, experiments, literature priority claim, or changes to main/manuscript. The investigation concerns the intrinsic CIT tensor and duality, not a reconstruction of HoTT.
