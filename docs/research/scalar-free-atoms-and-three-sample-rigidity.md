# C5.21 — Scalar-free atoms and three-sample rigidity

Hand proofs. Paper III at 56d58fe9, §§2–3 (staging, independent parts, polarity and stability). Uses C5.15 at f9558132 (sector shifts), [C5.18](coupled-binary-polar-and-path-obstruction.md) at c137dcdf §§1,3–5 and [C5.20](two-scalar-deletion-and-scalar-free-types.md) at 830fc5f4. No independent review or formal certification.

Write e=[] and take the additive focus F={s e : s in S}, S={1,2} union M, M=d N_{>0}, integer d>=4. All ports are disjoint signed copies. Write D(A,B)=(A tensor A*) tensor (B tensor B*). A pairing is exceptional if its scalar is 1 or 2.

**Result.** A nondegenerate D can have zero scalar-replaceable leaves, even with exceptional atomic pairings on both atoms. Yet the family below has only M-valued D pairings. A separate obstruction uses three unary samples and one change of binary weight. It applies also when all generator coefficients are rational.

## 1. Coordinates for the full polar

On a single ground tag write L for the unary clause and K for its complement. Powers denote single configurations. Let U=cl_F(G), X=pol_F(G) for ground generators a e+n L+mu L² with coefficients finite and nonnegative, allowing the coefficients to vary. Assume some binary weight is positive.

By C5.18 §1 the full polar has finite scalar part b e and finite active unary and binary totals h,beta. Inactive clauses are unrestricted, and no other active clauses are allowed. At a reference binary weight mu occurring in G put

    delta=1-4 mu beta > 0,
    A=beta/delta, H=h/delta,
    C=b+mu h²/delta - log(delta)/2.

The observation at weight mu is a+C+H n+A n². At another generator a' e+lambda L+nu L² put t=mu-nu and Q=1+4tA. The observation is

    a' + C + (A lambda² + lambda H - t H²)/Q - log(Q)/2.      (1)

Indeed 1-4 nu beta=delta Q. Subtracting the reference constant gives (1). Strict positivity of each such Q and membership of all observations in S complete the necessary and sufficient conditions on X.

## 2. An atom with neither pure scalar points nor pure scalar tests

Let t be the unique root in (0,2/d²) of

    t d² - log(1+4dt)/2 = 1.

The left side starts at zero, has derivative at least d²-2d on this interval and ends above 1 since log(3)/2<3/4. The root is irrational. Otherwise log(1+4dt) would be a nonzero rational with rational exponential, contradicting transcendence of Euler's number.

Choose

    mu=2/d²,   nu=mu-t,   a0=d-3/4,   a1=t d²-3/4,
    u_n=(nd+a0)e+n L+mu L²   (n>=1),
    u_*=a1 e+nu L²,          G={u_n : n>=1} union {u_*}.

Here 0<nu<mu and 1/4<a1<1 by the root equation. For the high family, the exact polar constraints are

    2A, A+H, a0+C in d Z.

Indeed the observations exceed 2 and their quadratic polynomial has coefficients in d Z in the binomial basis, by differences at 1,2,3 and extrapolation to zero. Conversely these conditions suffice on the high family. Also impose (1) at u_*.

Put c=log(1+4 mu d)/2 and define two tests

    x0=(3/4-c)e + [d/(1+4 mu d)] K²,
    xs=(d-5/4)e + d K.

Both offsets are positive since c<=log(3)/2<3/4. For x0 we have A=d,H=0,a0+C=d. For xs we have A=0,H=d,a0+C=2d. Direct substitution gives the following scalar coefficients.

| Test | u_n | u_* |
| --- | --- | --- |
| x0 | d(n²+n+1) | t d²-log(1+4dt)/2 = 1 |
| xs | 2d(n+1) | d |

Thus both belong to the full polar. A pure scalar test would have rational offset by u_1 and irrational observation at u_*. A pure scalar point would have rational offset by xs and irrational observation at x0, since c is irrational by the same exponential argument. This excludes zero as well. Both predicates have unbounded offsets, witnessed by u_n and by xs+j d e for integers j>=0. The latter pass every generator by the table. Both predicates admit a pairing outside M.

**Nondegeneracy.** For every u in U the observation xs o u lies in M e since both xs and xs+d e pass u and S intersect (S-d)=M. Put u_H=u_1. Every u_H+j d e belongs to U since its unshifted observation against each test exceeds 2. The disjoint sum of the input test xs and the output point u_H therefore defines a typed endomap

    f o u = u_H + (xs o u).

All its evaluations against X are in M e. Taking two disjoint copies gives a test of D(A,A) by independent parts, closure of M under addition and tensor stability. Generator sums give points. Hence D is nondegenerate and none of its four leaves admits a pure scalar. This answers the existence question of C5.20 §5.

## 3. Arithmetic obstruction for a single polar

Suppose three generators at the reference binary weight mu have distinct rational unary weights and offsets a0 plus rationals. Suppose there is also one generator with binary weight nu different from mu, arbitrary unary weight lambda and arbitrary offset a'. Other generators are allowed.

**Lemma.** If the full polar realizes three distinct H at one fixed A, then every test in that polar has the same A.

For every test, subtract the three rational offset corrections from the three integer observations. Interpolation at distinct rational arguments gives

    A, H, a0+C rational.

For the three tests at fixed A, (1) therefore gives three rational values of the polynomial in H

    (a'-a0) + A lambda²/Q - log(Q)/2 + (lambda/Q) H - (t/Q) H².

Interpolation again gives rational t/Q and lambda/Q. Since 1-4A(t/Q)=1/Q, both t and lambda are rational. For any further test with parameter A', its Q'=1+4tA' is now positive rational. Subtract (1) for this test and one of the original three, removing their respective a0+C terms. All terms except log(Q'/Q)/2 are rational. Hence this logarithm is rational, forcing Q'=Q. Since t is nonzero, A'=A. This proves the lemma without a rationality hypothesis on mu or on either offset baseline.

In §2 there is an even simpler obstruction. At a fixed A two H values would give rational (t/Q)(H²-H'²) by (1) with lambda=0. But t/Q is irrational, so nonnegativity forces H=H'.

## 4. From polar rigidity to separation of the point ports

Assume the single-tag binary-network hypotheses of C5.18 §3 on each atom, in particular a positive binary generator and a positive active binary test on each. Use the hypotheses of §3 above on the first atom. On the second assume three distinct unary weights at one fixed binary weight, and some other binary weight. The second atom needs no arithmetic constraints. Assume each point family has a generator of offset above 2.

**Theorem.** Every pairing of D(A,B) lies in M e.

Fix a D-test z and ground positive binary reservoirs at the two dual ports. Let i,j be the first and second point ports. By C5.18 §§3–4 there is a fixed symmetric nonnegative network matrix B (here B denotes the matrix), and the quadratic term in the input unary vector is governed by

    W=(I-BT)^(-1) B,    T=diag(twice the four input binary weights).

The term is one half of the quadratic form with matrix W. All selected tuples have spectral radius below one. If the off-diagonal graph connects i to j, then W_ij>0 by the simple path term of the Neumann series. Its internal ports are dual reservoirs, so even zero binary weights at the endpoints are harmless.

For each second generator v, stage all inputs except i into z. The result is a full first-atom test since it passes every first generator. At the reference binary weight on i, compare its observation polynomial with the matrix formula on the three first samples, subtracting the first input offset. Polynomial uniqueness gives

    A(v)=W_ii/2,   H(v)=constant + W_ij times the unary weight of v,

where the constant is fixed while the binary weight of v is fixed. The scalar offset of v contributes only to the constant coefficient of the observation polynomial. Thus the three second samples give three distinct H at the same A. By §3 every staged test must now have that A.

Change only the second binary entry in T to the value from the other generator, calling the new matrices T' and W'. The unary and scalar coefficients of that generator can change freely since they do not enter W. The resolvent identity gives

    W'-W = W'(T'-T)W,
    W'_ii-W_ii = (T'_jj-T_jj) W'_ij W_ji.

Both path factors are strictly positive by the same simple path. Thus A changes, a contradiction. For the particular first atom of §2, two distinct second unary weights at one binary weight already contradict uniqueness of H. No second binary change is needed in that case.

Consequently the point ports are in separate components. The network is fixed for arbitrary full-polar dual choices by C5.18 §3. Holding those choices fixed, the scalar observation splits as C'+L(u)+R(v) by components. Replace each point generator by a high-offset alternative. The other three corners of this rectangle exceed 2 and lie in M, so the original corner is a multiple of d and, being accepted, lies in M. Therefore z+d e passes the generating sums and by stability tests all of D. Pairing both tests with any full point forces its original observation into M e.

## 5. Scope

In particular §2 gives a scalar-free example where id_D+j d e is typed for every integer j>=0, by the theorem and polarity. Atomic exceptions do not survive in D here. Only three high generators u_1,u_2,u_3 and u_* are needed to generate the same atom, by the finite-difference calculation.

The obstruction leaves open families where every point generator has the same binary weight. In that case Q=1 and the variation in W used above disappears. A next test is to analyze whether a low unary sample outside the high arithmetic progression can sustain a connected network there. The general exceptional-D question, unrestricted uniformity, tight completeness and exponential-focus collapse remain open.
