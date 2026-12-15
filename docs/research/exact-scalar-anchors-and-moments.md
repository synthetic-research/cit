# C4.11 — Scalar-anchored exact types and finite moment rigidity

Status: hand proofs plus executed finite exact-rational checks (seed715). No independent mathematical review, Lean certification, or literature priority claim. No main/manuscript edits. Continues [C4.10](support-tensor-test-bases.md) at 7dea8551526e2d33347bd73e8550a5851995924f. Sources reopened: C4.5 unary-two-sided-test-bases.md, C4.8 tensor-branching-test-bases.md, C4.9 zero-containing-tensor-test-bases.md (5a5f3503d76f6d01194f0b6ac6153a46e00fffde), pinned Part III 977e7271 interfaces.tex (groupoid weights, presentation invariance at one, independent parts) and constructions.tex (stability, tensor). Use exact F_1 = augmentation 1 and F_[] = [] as in types pilot 50961264. Full raw Prog and arbitrary ambient symbol set. Two separate positive theorems, not unrestricted exact tensor closure.

## A. Scalar-anchored types

### A1. Definition and characterization

For either exact focus and a nondegenerate tight type A=(R,U,X) (both sides nonempty), call A scalar-anchored at a if:
- every u in U has scalar-only subseries of augmentation a, and
- a[] belongs to U.
At F_[] the scalar-only subseries must equal a[] because any positive nonempty scalar residual violates every test; at F_1 arbitrary scalar support of total a is allowed. Necessarily 0<=a<=1.

Equivalently, both U and X contain a purely scalar element. Indeed if a[] in U, all x in X have scalar-only augmentation 1-a; if a purely scalar x in X it must have this augmentation and enforces scalar augmentation a of every u. Conversely if the displayed conditions hold, (1-a)[] is orthogonal to every u, hence in X. At F_[] scalar anchors must be empty-supported. The dual is anchored at 1-a.

In particular every zero-containing nondegenerate exact type is anchored at 0: all tests have scalar-only augmentation 1 (and support [] at F_[]), hence every point scalar-only augmentation 0 by nonnegativity, and [] is in its test predicate. Its dual is anchored at 1.

### A2. Translation to a zero-containing type

Write p^lit for the subseries of all literal-bearing configurations, and s(p) for the scalar-only subseries. For anchored A, every pair u in U, x in X has zero positive non-scalar interaction contribution: their scalar parts already sum to the required total 1. At F_[] the scalar contributions are empty-supported. At either exact focus, ZERO non-scalar contribution means absence of every positive complete connected non-scalar interaction, not merely absence of nonempty residuals.

Define U0={u^lit:u in U}; every p in U0 has no scalar part. It includes zero and is tight-closed at the same focus. If T={x_i} is a finite defining family of U, use T0={[]+x_i^lit}. A point p passing T0 must have scalar-only part zero, since each test carries baseline []. (T nonempty since nondegenerate U cannot be all points.) No positive non-scalar interaction against x_i^lit may occur. Consequently a[]+p passes all x_i, so belongs to U. Conversely each u^lit passes T0. Thus T0^perp=U0. The same argument using X rather than finite T proves closedness and zero-containing without finite testability. All tests of U0 have scalar-only augmentation1 (and empty support at F_[]) and their permitted literal-bearing parts are exactly those of X: replace scalar part by (1-a)[], or conversely by []. This is a translation of predicates and finite TEST bases, not a claim about preservation of finite point generators under the translation itself.

### A3. Tensor closure and duality

Let B similarly anchored at b, with finite test basis of size n, and A's size m. If a+b>1, the tensor generator a[]+b[] already has augmentation>1, so tensor polar empty, point predicate all points. Otherwise put c=a+b.

A tensor test must have scalar-only augmentation 1-c, since the scalar generator c[] belongs to U+V. At F_[] it must be empty-supported. Its literal-bearing part must produce no positive non-scalar interaction against any u+v, equivalently against every u^lit+v^lit in U0+V0. Conversely these conditions suffice. By C4.9 the zero-containing tensor with factors U0,V0 has a finite test basis Z of size <=m+n, every z in Z with scalar augmentation1 (empty-supported at F_[]). Replace scalar part of each z by (1-c)[], and add the pure scalar test (1-c)[]. These are all admissible tensor tests. The additional scalar test forces a candidate w's scalar-only augmentation exactly c (and empty support at F_[]), so passing the normalized lifted tests is exactly w^lit passing Z. Thus the family defines the tensor points. Bound m+n+1. Tensor is itself anchored at c because all its points have scalar measurement c, and c[] is a generator. No subtraction of a scalar from an arbitrary programme or negative weight operation is required; only removal/replacement of the scalar-only subseries.

If a factor point predicate empty, tensor points empty; if both nonempty but a factor test predicate empty, that factor has all points, including a scalar of augmentation2, so tensor tests empty. At each interface the degenerate predicates empty and all points are finitely generated on both sides: positive scalar 2[] passes no point, giving all points as cl{2[]} and empty points as cl(empty family). Thus degenerates are allowed.

Stability in Part III gives finite point generation of tensor from finite point generators of the ORIGINAL types A,B, independently of the translation. Negation preserves the anchored property (a -> 1-a) and swaps finite generators. Par follows by duality. Both units on I are anchored (at 0 and 1 respectively) and singly generated on each side. Hence the full subcategory of two-sided finitely generated scalar-anchored and degenerate tight types inherits a *-autonomous structure at F_1 and F_[]. This is a proper sufficient fragment, not the full two-sided class. In particular for zero-containing two-sided finite A, A tensor A^perp is again two-sided finite at both exact foci (allow fresh relabelled interface), unlike C4.8 at convergence foci. More generally both factors may have anchors strictly between 0 and 1.

## B. Finite moment rigidity for one finite ground generator

### B1. Statement

At F_1 let p be a finite-support series with finite nonnegative coefficients, all literal arguments ground. Plain items allowed, including in scalar-only configurations. Then U=cl{p} has a finite defining test family, so the tight type is two-sided finitely generated. At F_[] the same holds if p is plain-free (including scalar part supported on []).

Let s=augmentation of scalar-only subseries of p. For 0<=s<1, let alpha^1,...,alpha^l be distinct nonzero count vectors of positive literal-bearing configurations of p, indexed by its finite ground coordinate palette. Aggregate weights of identical count vectors to p_alpha. There is a basis of <=2l+3 tests, independent of palette size, for U. In this case U consists exactly of points with the same scalar-only augmentation s and the same aggregate ground literal-count weights as p, no other literal configurations (F_1 permits arbitrary plain items). At F_[] under plain-free hypothesis U is exactly {p}: equal scalar coefficient and literal count distribution determine the series. No restriction on candidate series, which may initially have infinite/uncountable support, nonground arguments or infinite weights. No assertion for arbitrary finite families with different generators, or for marked generator p at F_[] with s<1.

### B2. Scalar and palette restrictions

If s>1 then X empty and U all points, empty test basis. If s=1, every admissible test has scalar-only part zero and no non-scalar interaction with p. Remove p's scalar-only subseries, set U0=cl{0,p^lit}. C4.6 (polyhedral-ground-test-bases.md) gives a finite test basis at either exact focus. Remove each basis test's scalar baseline and include the scalar test zero: candidates must have scalar augmentation1 (empty support at F_[]), and their literal parts must pass the original normalized zero-containing basis, exactly the same condition as passing every x in X. Thus U finitely based. Equivalently apply scalar-anchor normalization as in A. This case is not in the moment-rigidity assertion.

Suppose s<1. Pure scalar test (1-s)[] belongs to X and forces candidate scalar-only augmentation s, empty-supported at F_[]. Next take T_out=(1-s)[] plus every ground literal-bearing test centre having at least one coordinate outside the finite palette, all weight1, no plain items. It has no positive non-scalar interaction against p: the outside coordinate cannot be matched. Thus T_out in X. If a candidate w with scalar measurement s has a positive clause with nonground argument, choose a simultaneous ground substitution giving an outside-palette coordinate (a variable has ground values of arbitrarily large height). If already outside, choose any simultaneous grounding. A single ground test centre from T_out matches the entire clause; its positive non-scalar weight exceeds already supplied total1. Contradiction. Thus all positive literal-bearing clauses of w have ground arguments in the palette. This is stronger than just testing individual outside coordinates by unary leaves, which could leave the inside ports unmatched. If palette empty, these two tests suffice, since all literal-bearing clauses excluded.

### B3. Unary tests are exact moment evaluations

For m positive ground coordinates and z=(z_1,...,z_m) all strictly positive, let d(z) be the test series consisting of one ground dual unary literal per coordinate with coefficient z_i. Every positive complete connected non-scalar interaction of w with d(z) is a star centred at one clause of w: all test vertices degree1. For a ground clause of count vector alpha the contribution to augmentation is its weight times z^alpha; there is exactly one class, with trivial automorphism (centre positions fixed). Hence for arbitrary palette-restricted w the non-scalar augmentation is exactly
 F_w(z)=sum_{alpha nonzero} w_alpha z^alpha
 with extended nonnegative coefficients and possibly infinitely many count vectors. F_p is a finite polynomial with finite coefficients. At F_1 plain items do not affect solvability or augmentation. At F_[] the plain-free p and unary d(z) produce only [] residuals.

Choose strictly positive h_i<=1 small enough that F_p(h)<=1-s, possible since every monomial has positive degree. Choose r_i reciprocals of distinct primes, and define lambda_alpha=r^alpha. Unique prime factorization implies alpha -> lambda_alpha injective on N^m. For k=0,...,2l set z^(k)_i=h_i*r_i^k. Since all r_i<1, F_p(z^(k))<=1-s. The tests
 T_k=(1-s-F_p(z^(k)))[]+d(z^(k))
 are admissible, with finite nonnegative scalar coefficient. They use no negative programme weight. Passing T_k forces F_w(z^(k))=F_p(z^(k)), as scalar measurement already s. At F_[] passing even T_0 excludes every marked literal-bearing clause of w, because all palette unary weights positive and that clause yields a nonempty residual. Hence we may use the same augmentation identities there.

### B4. Nonnegative annihilator and Vandermonde recovery

Take the real polynomial
 P(t)=prod_{j=1..l}(t-lambda_{alpha^j})^2 = sum_{k=0..2l} P_k t^k.
It is nonnegative for every real t and vanishes exactly on the l distinct nodes. Since each moment F_w(z^(k)) finite, a finite signed linear combination is legitimate (absolute sum bounded by sum |P_k| F_w(z^(k))). Using the exact moment equalities,
 sum_{alpha nonzero} w_alpha h^alpha P(lambda_alpha)
   =sum_k P_k F_w(z^(k))
   =sum_k P_k F_p(z^(k))
   =0.
Each summand on the left nonnegative. Since h^alpha strictly positive and distinct nodes injective, any alpha outside the generator support must have w_alpha=0. Infinite coefficient at any alpha impossible already by moment k=0. This is the crucial step excluding all unseen arities, not a finite truncation or Vandermonde fit of a preselected finite candidate support.

Now using moments k=0,...,l-1, the unknown weights w_{alpha^j} h^{alpha^j} solve the square Vandermonde system with nodes lambda_{alpha^j}; invertible since distinct. Hence w_alpha=p_alpha for all alpha. At F_1 ground literal count vectors determine the list of ground literals up to permutation, and erasing plain items and aggregating identical literal lists preserves the total augmentation of every execution against every test (same accepted matchings under source indices, then use at-one presentation invariance for erased variants). Scalar augmentation also agrees. So w and p pass exactly the same tests. At F_[] all surviving configurations plain-free, count distribution and scalar coefficient imply w=p. In either case w in U. Conversely every w in U passes the constructed tests because all belong to X. Hence <=2l+3 tests (scalar, palette, 2l+1 normalized moments) suffice. The palette test may have infinite support, all other tests finite programmes. For l=0 the scalar and palette tests suffice.

Signed coefficients occur only in the mathematical certificate P, never in a native test. The use of finite exact equalities rather than inequalities is fundamental; at fin/GoI the same annihilator argument is not available. This does not rely on a bound on the number of clauses in w.

### B5. Tensor and limitations

For singleton-generated types cl{p}, cl{q} on disjoint interfaces, stability gives tensor cl{p+q}. The sum retains finite ground support and finite weights, and is plain-free if both were. Hence the singleton fragments are tensor-closed at the respective exact foci, and two-sided finite generation holds. The dual of a singleton-generated type need not be singleton-generated, so no negation-closure assertion for this fragment. It is not the scalar-anchored fragment: e.g. a unit-weight ground unary generator with no scalar part, at s=0, has a nonzero singleton closure at F_[], and excludes zero. Thus B supplies a genuinely different positive result from A.

For multiple distinct generators, the same normalization of a test by a scalar may not make all generators pass: F_{p_i}(z) can differ. Do not infer unrestricted finite point-generation -> finite testability, which is already false even at exact foci by C4.4 (nonground binary shift). No theorem for unrestricted two-sided exact tensor closure. A and B also do not imply mixed tensor closure between the two different fragments.

## C. Verification and next gate

Actually ran /mnt/data/c411/check_exact_moments.py in this turn (seed715, self-contained exact fractions, independent Gaussian elimination for Vandermonde systems). 100 random finite distributions in dimensions1..3, support size1..4, rational positive weights and scalar part<1. 556 normalized moment tests, 2868 nonnegative annihilator evaluations including off-support nodes, 228 outside-support positive perturbations and 72 inside-support positive perturbations, 100 exact coefficient recoveries. All passed. These are finite arithmetic checks only; they do not prove the infinite-series argument, scalar-anchor theorem, or universal orthogonality. No new native execution enumeration and no formal certification. The hand proofs above use C4.9 and C4.6 as earlier hand theorems; their independent review remains pending.

Status: unrestricted tensor closure false at fin/GoI (C4.8), true at support (C4.10), open at both exact foci. Exact positive fragments now include the *-autonomous scalar-anchored two-sided class, and tensor closure of finite ground singleton generation. Next decisive case: genuinely nonanchored two-sided finite types whose finitely many generators cannot be represented by one ground distribution. Need joint normalization or a counterexample exploiting distinct generator equalities. No main/manuscript edits; general H/UH unaffected.