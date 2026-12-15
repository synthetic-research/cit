# C5.17 — Multi-literal routing without replication extensions

Hand proofs, not independently reviewed or Lean certified. Paper III pin 56d58fe9: s2-interfaces (accepted classes, positions, X1-X3, free action), s3-observation (polars, transfer, tensor stability), s5-proofs (Cappings), s6-decide (Growth(1)). Uses C5.16 7917761f5703e2ebf23a79af7e793cbfc5664067, C5.15 f9558132899921b1ee58143a2644bb529a57589f, C5.10 9d4111515cc9deb92db7527bbfccb9681eeada60, C5.9 9742cfe1c33562de4b295d5c33017b602320750d. No main/manuscript edits. Growth and the cycle count are reused, not claimed new.

Write e=[], F={s e:s in S}, S={1,2} union M, M=d N_{>0}, integer d>=4. All types tight; distinct interfaces when composing. At this focus pure scalar finite acceptance excludes all plain residuals and infinite weights. This is not a result at exponential F_q.

## 1. Both support-extension properties can fail in a nondegenerate D

Choose distinct nested ground terms t_n, t_0=nil, t_(n+1)=(nil,t_n), and complementary ground unary configurations L_n,K_n on a singleton interface. Let
    u_n=nd e+L_n^2, n>=0,
where the square is a single configuration with two literals, not raw addition. Let U=cl_F({u_n}), X=pol(U), A=[U,U].

The unary-cap test y=sum_n sqrt(d) K_n gives (n+1)d e against u_n (a single star with two unary caps). Thus y+j d e is a test for every j>=0; both offset sets unbounded. The finite shift f=d e+[a-(v),b+((nil,v))] sends u_n to u_(n+1), since both literals are capped by independent copies of its wire, and input offsets survive. Transfer makes f typed on the whole closure. Every x o f o u with u in U,x in X is accepted and has scalar coefficient at least d, hence in M. Two disjoint copies of f as tests of A tensor A* therefore test D(A,A) by stability; it has points and tests.

There is also an exceptional atomic pairing using ACTIVE binary clauses. Put w=(1-exp(-2))/4>0 and define
    x=w K_0^2 + sum_{n>=1} sqrt(d) K_n.
At u_0 the alternating binary cycles give scalar sum -log(1-4w)/2=1 (C5.9); at u_n,n>=1, the unary star gives (n+1)d. Thus x in X and x o u_0=e. Both u_0 and x are outside their sector cores.

Neither u_0 nor x is triplication-extendible in its own predicate. Any point containing (L_0^2)^3=L_0^6 with positive weight interacts with x's positive binary K_0^2 in a graph with one sextuple vertex and three binary vertices (each binary vertex joined to the centre twice). It is complete, solvable, rank 6-4+1=3, so Growth forces divergence. Symmetrically any test containing K_0^6 positively would diverge against u_0. In fact a square L_0^4 or K_0^4 already forces rank two. Thus neither U nor X has the C5.16 extension property. This is not a contradiction to C5.16, which is only a sufficient criterion. Both atomic cores are proper and unbounded; all four predicates of nondegenerate D lack that extension property. It remains to check whether this makes an exceptional D observation possible. The next sections prove it does not.

## 2. Local cap response for a homogeneous ground-tag clause

Generalize the generators to
    G={u_i=a_i e+lambda_i L_i^(k_i): i in I},
where I is nonempty, t_i distinct ground terms, L_i=[a+(t_i)], k_i>=1 finite integers (may vary and be unbounded over I), a_i>=0 and lambda_i>0 finite. Let X=pol(G). For arbitrary x in X, write x=b_0 e+r with r literal-bearing; its literal-free part is pure finite by nonempty G. Define an active clause of r at i as one whose literal arguments simultaneously unify with t_i. The one tag on u_i implies that a clause can participate only if active at i, and conversely an active clause of arity j can participate in the complete bipartite interaction K_(j,k_i) consisting of j point vertices of arity k_i and k_i test vertices of arity j, all positions matched and solvable using the chosen ground substitution at every test instance. Thus positive active plain-bearing clauses are impossible: that class has nonempty residual, or infinite augmentation, both rejected. For k_i>=2 and j>=2 with (k_i-1)(j-1)>=2, the same class forces divergence by Growth. Consequently:
- k_i=1: arbitrary active arities allowed, all plain-free;
- k_i=2: active clauses unary or binary only;
- k_i>=3: active clauses unary only.
There may be arbitrary inactive clauses, including infinite weights or plain terms. We never remove the background r, even when it contains such invisible clauses. The arguments also apply to positive infinite coefficients by lower bounds or directly by nonnegative summation.

Let h_i be the total coefficient of active unary clauses of r. It is finite because the star with one u_i literal-bearing vertex and k_i unary caps contributes lambda_i h_i^(k_i). For k_i=2 let b_i be the total coefficient of active binary clauses. Their cycle response is sum_{n>=1}(4 lambda_i b_i)^n/(2n); finiteness implies 4 lambda_i b_i<1. Justification of grouping: all active test vertices have independent ground solutions because every link faces the same ground t_i. Count labelled positions and divide by permutations of each vertex kind, summing choices of active source indices and their nonnegative weights; the resulting groupoid weight is exactly that with total h_i,b_i. This does not identify raw configurations or claim a general quotient of execution.

Now append a new unary cap K_i complementary to L_i, of coefficient s_i>=0, independently at every tag. For each generator u_i only its matching new cap is active; all original active classes retain the same combinatorics. If the scalar offset of x is replaced by b>=0, the exact outcome coefficient at u_i is
    p_i=a_i+b+C_i+A_i(h_i+s_i)^(k_i),
where C_i>=0 and A_i>0 are fixed finite constants depending on r,u_i:
- k_i=1: A_i=lambda_i; C_i is the sum of capping contributions of all active clauses of arity >=2, finite by baseline acceptance;
- k_i=2: A_i=lambda_i/(1-4 lambda_i b_i); C_i=-log(1-4 lambda_i b_i)/2;
- k_i>=3: A_i=lambda_i; C_i=0.

For k_i=1 and >=3 these are stars. For k_i=2 all positive nontrivial accepted graphs have degree two on the point side and degree one or two on the test side; connected graphs are either alternating cycles (no unary endpoints) or paths with exactly two unary test endpoints. Cycles have the C5.9 coefficient 4^n/(2n) for n vertices of each binary kind. Paths with n>=1 point vertices, n-1 binary test vertices, and two unary test vertices have coefficient 4^(n-1) before weights. To see it, label vertices within each of the three kinds; choose their linear order along an oriented path (n! (n-1)! 2!), choose the two labelled port assignments at each of the 2n-1 binary vertices (2^(2n-1)), divide by 2 for reversal and by the three labelling factorials for groupoid weight. This includes n=1, one point capped by two unary instances. Sum path weights
    sum_{n>=1} 4^(n-1) lambda_i^n b_i^(n-1)(h_i+s_i)^2
    = A_i(h_i+s_i)^2.
The sums are finite at every finite s_i, as the cycle threshold is strict. These arguments concern scalar outcome at the fixed ground generator, not general execution. No term-height or finite-support assumption on r.

## 3. Power routing with arbitrary retained background

Fix an arbitrary original x=b_0 e+r in X, and the constants in section 2. For any b>=0 and independent p_i in S satisfying
    p_i>a_i+b+C_i+A_i h_i^(k_i)
define s_i=((p_i-a_i-b-C_i)/A_i)^(1/k_i)-h_i>0. The augmented test
    x(b,p)=b e+r+sum_i s_i K_i
belongs to X by the local formula. The original x is the zero-added-cap boundary at b=b_0, p_i^0=a_i+b_0+C_i+A_i h_i^(k_i) in S. The new cap indices are separate from background indices, even if the configuration coincides.

Consider ANY fixed surrounding interaction accepting all these tests, with other sources fixed, fully executed to a scalar. Its accepted scalar coefficient has a nonnegative expansion in the new cap weights, plus independent b and a constant C. Each connected class using new caps gives a finite positive coefficient times a monomial in finitely many s_i, with integer degrees. At any strictly positive allowed baseline every positive contributing class has finite weight, and no nonempty residual occurs. All nonzero classes in these supports are fixed by positions, solvability and completeness; no weights affect those conditions. C is the finite sum of classes without new caps and excluding b. Scalar singletons are independent.

Fix all p_i sufficiently large that the s_i are strictly positive throughout 0<=b<=1. The monomials are continuous, nonincreasing in b; dominated convergence by their finite total at b=0 proves continuity of the entire response on [0,1]. Its values lie in discrete S, hence it is constant. Since b increases by one, the sum of decreases of all monomial contributions between b=0 and b=1 is exactly one. Every decrease is nonnegative, so each individual class's decrease is at most one.

(A) No class uses new caps at two distinct tags i,j. Hold p_j and all other coordinates fixed and increase p_i without bound in M. In a monomial with positive powers of both, its decrease is at least the strictly positive decrease of the j-factor times the product of all other factors evaluated at b=1. The i-factor tends to infinity; contradiction.

(B) No class uses more than k_i new caps at any tag i. For a monomial c s_i^r with r>k_i, as p_i grows in M its decrease between b=0 and b=1 is asymptotic to (c r/k_i) A_i^(-r/k_i) p_i^(r/k_i-1), which diverges. This follows from the mean value theorem on the explicit root formula, including the subtraction h_i. Contradiction.

Thus the response is exactly
    Phi=C+b+sum_i P_i(s_i),
where P_i is a polynomial with nonnegative finite coefficients, zero constant, degree <=k_i. Grouping classes is nonnegative; coefficient finiteness follows from any strictly positive baseline. The same expansion holds for arbitrary nonnegative finite cap coefficients at b>=0 for these fixed supports, as an extended nonnegative sum, including zeros; the routing conclusion below makes it finite. No analytic continuation or signed rearrangement needed.

(C) The finite difference P_i(s_i(0))-P_i(s_i(1)) is independent of p_i at every sufficiently large accepted p_i, since all other decreases are fixed and their sum with this one is 1. Write Q_i(v)=P_i(v-h_i), an ordinary real polynomial degree <=k_i, now just a finite algebraic expression. Put v=((p_i-a_i-C_i)/A_i)^(1/k_i). The difference is
    Q_i(v)-Q_i((v^(k_i)-1/A_i)^(1/k_i)).
For the term of degree k_i it is its coefficient divided by A_i, constant. For every lower degree r>=1 the difference tends to zero as v->infinity, with leading asymptotic (r/(k_i A_i)) v^(r-k_i). Thus the constant value of the whole difference equals the top coefficient divided by A_i (zero if degree smaller). Subtract the degree k_i term; if any nonconstant lower-degree term remains, the highest such degree has nonzero leading asymptotic of the difference (lower degrees are smaller order), contradicting vanishing at arbitrarily large accepted p_i. Therefore Q_i contains only its degree k_i and constant terms. For k_i=1 there are no lower positive degrees. Since P_i(0)=0, this gives
    P_i(s)=B_i[(h_i+s)^(k_i)-h_i^(k_i)], B_i>=0.
The sum of decreases now reads sum_i B_i/A_i=1, from the original exact finite-difference identity; no infinite subtraction. For any i with B_i>0, vary p_i through sufficiently large consecutive multiples of d with b and others fixed. Phi increases unboundedly, eventually in M, and consecutive increments are d B_i/A_i, so B_i/A_i is a positive integer. Normalization forces exactly one selected index k with B_k=A_k; all other polynomials vanish.

ROUTING THEOREM. The surrounding accepted response is exactly
    Phi=C+b+A_k[(h_k+s_k)^(k_k)-h_k^(k_k)]
       =p_k+C-a_k-C_k-A_k h_k^(k_k).
The fixed shift is in d Z by high p_k choices. The selected index is determined by existence of positive classes using the added cap at that tag; therefore independent of changes of other sources' strictly positive weights with fixed literal-bearing supports. Formula extends to zero caps (original x) and is valid with arbitrary full-polar background. This generalizes C5.15 to one homogeneous ground configuration of ANY positive finite arity per distinct tag. No restriction on how k_i varies. The argument does not allow multiple distinct generator constraints on the same tag, or nonhomogeneous/multi-clause generators in general.

## 4. Two-source theorem

Suppose A,B both generated as in section 2, possibly with different arities, weights, offsets, and tag sets. Fix any two positive generator choices u_i,v_j, arbitrary full-polar x,y on the negative leaves, and a test z of D(A,B). Independently augment x and y by section 3, retaining their backgrounds and separate new cap indices. All positive choices accepted, with fixed literal-bearing support.

Apply routing to x with y fixed in the positive family and vice versa. The selected indices k,l are independent of the other family's positive weights. The coefficients of each positive degree in P_k(s_k)=A_k[(h_k+s_k)^(k_k)-h_k^(k_k)] are fixed independent of y (and similarly for B). In particular the leading coefficient is strictly positive. No positive class can contain new caps from both families: its monomial would contribute to a coefficient of P_k an unbounded positive term as the other selected cap coefficient tends to infinity. If the corresponding coefficient of P_k is zero, already impossible; otherwise the fixed finite coefficient bounds it. Nonnegative weights forbid cancellation. Thus with original scalar offsets b_0,c_0 fixed,
    Phi=C+b_0+c_0+
         A_k[(h_k+s_k)^(k_k)-h_k^(k_k)]
         +A'_l[(h'_l+t_l)^(k'_l)-(h'_l)^(k'_l)].
By positivity this holds at zero cap weights too. All terms finite, no residuals beyond empty (any class positive at a boundary is present at positive baseline, apart from scalar singletons). Equivalently Phi=p_k+q_l+Delta for fixed finite Delta. Taking both selected outcomes high in M forces Delta in d Z. Recover original x while making q_l arbitrarily large in M: acceptance forces its original p_k^0 in M. Symmetrically original q_l^0 in M. At both original x,y, Phi is a multiple of d and accepted, hence in M. All arbitrary full-polar choices were allowed; only the two fixed positive inputs were generators.

By iterated tensor stability these generator sums generate D. For any z testing D, z+d e passes all generator sums, hence D; every full D point's observation and its translate by d are accepted. Thus ALL pairings belong to M. The same statement holds swapping A or B with its dual, since D is symmetric under pair permutations. Degenerate D has no observations and its bottom/top predicate is preserved by all raw maps.

COROLLARY. On this entire class of tight interpretations, including the active binary example of section 1, id_D+j d e is typed for all j>=0. No exceptional observation of the identity occurs. The disconnected mix of two copies of id_D on their par likewise passes such interpretations by additive sector closure (as in C5.15). These are restricted uniformity statements only, not unrestricted counterexamples to full tight completeness.

## 5. Significance and limits

The example explicitly achieves the C5.17 requested conditions of multi-literal generators, nondegenerate D, both atomic cores proper and unbounded, and failure of the extension property on BOTH sides (indeed on all four D leaves). Yet a separate analytic/combinatorial routing argument rules out exceptional D observations. Thus sector regularization is not explained solely by configuration replication; independent adjustability of observation coordinates also suffices even where replication is prohibited by cycles.

The general exceptional-D problem is still open. In particular this theorem uses distinct ground tags and ONE homogeneous clause per generator. It does not cover coupled multi-literal generator families (multiple overlapping constraints on the same tags), generators with several interacting clause kinds, or nonground multi-literal generators. No claim that every tight type has a representation of the form studied here. Next C5.18 should target genuinely overlapping MULTI-literal families, where neither the support-extension exponential of C5.16 nor the independent coordinate routing of C5.17 applies. A useful concrete start: a single ground tag with points carrying both unary and binary clauses, so local responses depend on two nonlinear parameters, and the infinitely many generator constraints may tie these parameters together. Try to construct an exceptional D observation, or derive a different obstruction from its endomaps and polar. Do not keep reusing independent tags as a proposed route to exceptions.

Hand proofs only; no independent review, Lean certification, numerical experiment, literature priority claim or main/manuscript edits. Exponential-focus question remains separately open. Native CIT research; proof-net discrimination is calibration.
