# A1 — No best closing at all five foci

Research issue #671, 2026-12-14. Status: hand proof, not Lean-certified or independently reviewed. This addresses the three open cases following Theorem "No best closing" in the [types pilot at 50961264](https://github.com/synthetic-research/transcendental-syntax/blob/50961264c06dafa0c87861db46a980c7b78819b6/tex/types-pilot/sections/types.tex). The [observation definitions](https://github.com/synthetic-research/transcendental-syntax/blob/50961264c06dafa0c87861db46a980c7b78819b6/tex/types-pilot/sections/observation.tex) and [Prog, execution at one and free action](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/interfaces.tex) fix the conventions. No change to those manuscripts.

## The common obstruction

Let q be one of the five foci. Write Y_u = pol({u}), a closed predicate on tests. Suppose points u,v and tests x,y,z on one interface satisfy

    u ⟂ x, v ⟂ y, u not⟂ z, v not⟂ z,
    for every point w, (w ⟂ x and w ⟂ y) implies w ⟂ z.

Then z belongs to cl(Y_u union Y_v), since every point in pol(Y_u union Y_v) passes x and y, but z belongs to neither Y_u nor Y_v. Thus two closed predicates have nonclosed union. The pilot's No best closing theorem (2), including its duality argument, rules out both adjoints to Interval -> Compatible. This uses the pilot's hypothesis that false is closed at the five foci. It does not assert that individual compatible objects never have a reflection.

All new witnesses use R={a+}, a single positive port, and two distinct ground terms c0 = nil, c1 = (nil,nil). These are available with a single constant and binary pairing. The negative test sign forbids point-point and test-test links.

## 1. Exact star expansion

For r,s>0 finite, put t(r,s)=r[a-(c0)] + s[a-(c1)]. Every point is an arbitrary series at one u, possibly infinitely supported and with plain terms. In u+t(r,s) every accepted connected interaction has exactly one instance of a point clause and one unary test instance per literal of that clause. Indeed a test instance has degree one and cannot connect two point instances, a test-only component cannot close, and completeness requires all literals linked. A point clause with no literals is a singleton. For a representative C of a point configuration, an assignment e of 0 or 1 to each literal position determines all test indices and links. It contributes precisely when the joint equations matching its arguments to the chosen ground terms are solvable. This includes all variable sharing and repeated literals. Count each assignment once, not its unifiers.

Two assignments differ in a fixed literal position and yield distinct interaction classes. Within one assignment the star is unique up to renaming its leaf instances. The centre is the only instance of its point index (point and test indices disjoint), and fixing it fixes every position and leaf, so the automorphism group is trivial. Equivalently use the manuscript's free-action lemma. Clause representatives are lists with positions fixed in interaction isomorphisms; there is no extra factorial for repeated literals. Replacing the representative reindexes the assignments. The plain items survive the substitution, so the residual is empty iff C has no plain terms.

Let F(u;r,s)=aug(t(r,s) composed with u) and G(u;r,s) be its empty coefficient. In the common index set J of pairs (C,e) with u(C)>0 and solvable e, define m(e),n(e) as the numbers of 0,1 choices. Then

    F(u;r,s) = sum_(C,e in J) u(C) r^m(e) s^n(e),
    G(u;r,s) = the same sum restricted to C without plain terms.

The index set is independent of r,s in the strictly positive finite quadrant. Arbitrary nonnegative sums use the supremum of finite subsums. Infinite source weights cause no difficulty: if either endpoint sum is finite, every contributing coefficient in that common index set is finite. This derivation is for the series-at-one execution with its trivial per-clause symmetry groups; no assertion for nontrivial internal groups or structural maximality.

## 2. Finiteness and GoI

For either sum H=F,G, whenever H(u;r1,s1) and H(u;r2,s2) are finite, each midpoint summand equals the geometric mean of its endpoint summands. Cauchy–Schwarz on every finite subset of J, followed by the supremum over finite subsets, gives

    H(u;sqrt(r1*r2),sqrt(s1*s2))
        <= sqrt(H(u;r1,s1) H(u;r2,s2)).

For G the common support implies positivity either at every parameter pair or at none (including infinite values). Thus the midpoint preserves both finiteness and strict positive finiteness of the appropriate sum. No analytic continuation or exchange of signed sums.

Choose x=t(1,4), y=t(4,1), z=t(2,2). Put

    u0 = sum_(k>=1) 2^(-k) [a+(c0), ..., a+(c0)] (k literals),
    u1 = sum_(k>=1) 2^(-k) [a+(c1), ..., a+(c1)] (k literals).

These are countably supported points with no plain terms. Their configurations have distinct lengths, so no unintended coefficient aggregation. Each has exactly one accepted assignment per configuration, all leaves of the corresponding colour. Both F and G are the geometric series sum_(k>=1)(r/2)^k or sum_(k>=1)(s/2)^k respectively.

| Point | x | y | z |
| --- | --- | --- | --- |
| u0 | 1 | infinity | infinity |
| u1 | infinity | 1 | infinity |

For arbitrary points, the midpoint inequality gives the implication in the common obstruction, with F for F_fin and G (plus common-support positivity) for F_GoI. These points and tests give the four required evaluations. Neither adjoint exists at either focus. The proof uses infinite-support points permitted in Prog; it does not imply this obstruction holds in a category restricted to finite programmes. Tests themselves are finite with finite rational weights.

## 3. Support focus F_set

F_set(s) means the scalar is lambda times the empty configuration with lambda in (0,infinity], i.e. a positive empty coefficient and no positive coefficient of any nonempty residual. This focus is independent of the magnitude of positive weights.

Use three different finite tests on the same interface:

    x = [a-(c0)]
    z = [a-(y)] (y a variable)
    ytest = z + []

For every point w, if w passes x, its positive empty-residual mass supplies some positive accepted interaction with empty residual. Replacing each unary ground-test leaf by a fresh instance of the variable test z preserves solvability (extend the old solution), completeness and emptiness; no plain item is introduced. Point-only scalar interactions also persist. Hence w against z has positive empty coefficient. This argument is existential on contributing positive terms, so it does not require finite total mass or equality of weights.

The test ytest differs from z only by one empty clause of weight one. An instance of that clause has no links, so it contributes only as a singleton connected interaction. Thus (w+ytest)_R=(w+z)_R+[]. The claim follows directly using the index-presentation invariance lemma at one if w already has an empty clause. If w passes ytest then w against z has no positive nonempty coefficient, by nonnegativity. Combining with positivity from x proves w passes z.

Now choose

    u = [a+(c0)] + [a+(c1), c0]  (the second item in the second clause is plain)
    v = 0 (the empty series, not the empty configuration).

Exact outcomes:

| Point | x | ytest | z |
| --- | --- | --- | --- |
| u | [] | 2[] + [c0] | [] + [c0] |
| v | 0 | [] | 0 |

The two distinct ground terms cannot unify. The ground test excludes the second clause of u, whereas the variable test accepts it with the plain residual. Each accepted non-scalar interaction here is a two-instance tree with trivial automorphism group. Thus u passes x but not z; v passes ytest but not z. The common obstruction now rules out both adjoints for F_set. Unlike the preceding cases these separating points have finite support, and all source weights are one. The implication was nevertheless checked for arbitrary points.

## 4. Result and limitations

Conditional only on the existing pilot definitions and its proved No best closing theorem, the inclusion Interval -> Compatible has neither adjoint at each of the five named foci: F_1 and F_{[]} by the existing scalar-interface counterexamples, F_fin and F_GoI by the star midpoint obstruction, and F_set by the support obstruction above. The three previously open cases fail on a one-symbol interface; the pilot establishes closed-predicate union closure on the empty interface at these three foci, so the witness uses the smallest possible nonempty interface.

These are hand proofs. No new execution semantics, Lean declarations, manuscript edits, or claims about other foci, arbitrary symmetry groups, finite-programme-only categories or full completeness. No external novelty claim. Cauchy–Schwarz/log-convexity and the Galois closure argument are classical (compare Melczer, *An Invitation to Analytic Combinatorics in Several Variables*, sec. 3.1.2, [author manuscript](https://melczer.ca/files/Melczer-SubmittedManuscript.pdf), indexed excerpt only, not a new proof-level literature review). The specific contribution is their interaction-theoretic realization and the independent support-focus witness. An independent reader should check the star enumeration, the support implication, and the categorical reduction in the pinned pilot. Next A2: indexed plain-term erasure/deletion and transport of typed observations, not new complexity exploration.
