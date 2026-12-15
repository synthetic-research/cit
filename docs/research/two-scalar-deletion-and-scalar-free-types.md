# C5.20 — Two-scalar deletion and tight types with no pure scalar points

Hand proofs; not independently reviewed or Lean certified. Paper III pin 56d58fe9: s2-interfaces (positions, source-index presentations, independent parts, execution), s3-observation (transfer, stability, polars), s6-decide (Growth). Uses C5.19 582a42497ebaba55256eb25689444d9792064974, C5.18 c137dcdfa013fd833817eae97cffed5198c7dcd6, C5.17 356fb4938531477864bca28baec0c002d6edfb38, C5.15 f9558132899921b1ee58143a2644bb529a57589f, C5.10 9d4111515cc9deb92db7527bbfccb9681eeada60. Existing Growth and path/cycle formula reused; no literature priority claim. No main/manuscript edits.

Write e=[] for the unit empty configuration (not Euler's number), S={1,2} union M, M=d N_{>0}, d integer>=4, F={s e:s in S}. This is the additive focus, not the exponential one. All interfaces are disjoint copies when combined. Nondegenerate tight means both predicates nonempty. For a series u let a(u)=u(e).

## 1. Full polar constraints without the scalar generator

Fix a single ground tag t and complementary unary clauses L,K. Choose mu>0 and a finite ground plain-free unary/binary low generator u_*=a_* e+lambda_* L+mu_* L^2. Define
    G={u_n=nd e+n L+mu L^2:n>=1} union {u_*},
    U=cl_F(G), X=pol_F(G).
In contrast with C5.19 do NOT include de as a point generator. In particular no condition b in d N_0 follows from a pure scalar point generator.

By C5.18 any x in X has pure finite scalar part b e, active unary/binary coefficients h,beta finite and nonnegative, with delta=1-4mu beta>0, and no positive active plain-bearing or higher-arity clause. Inactive literal-bearing clauses unrestricted. The exact symmetric response is
    P(n)=nd+b+(n h+mu h^2+beta n^2)/delta-log(delta)/2.
Set A0=beta/delta, H0=h/delta, C0=b+mu h^2/delta-log(delta)/2. As in C5.19, membership on all n>=1 is equivalent to
    2A0 in d Z, A0+H0 in d Z, C0 in d Z.
This follows by finite differences; P(n)>=nd makes positivity automatic. Therefore all allowed signatures are obtained as follows:
    A0=d r/2, H0=d(s-r/2), integers r,s>=0, s>=r/2;
    delta=1/(1+4mu A0), beta=A0 delta, h=H0 delta;
    b=d k - [mu H0^2/(1+4mu A0)+log(1+4mu A0)/2],
       k in Z, b>=0.
The constant in brackets is nonnegative, so k>=0. Finally impose the low-generator test:
    4mu_* beta<1,
    a_*+b+(lambda_* h+mu_* h^2+beta lambda_*^2)/(1-4mu_* beta)
       -log(1-4mu_* beta)/2 in S.
This includes mu_*=0. These constraints plus purity and active-arity restrictions are necessary AND sufficient for the full X, with arbitrary inactive clauses. All generator observations are exactly accounted for, so polarity identity ensures this is the actual test predicate, not a selected compatible family. The point closure need not be discrete.

If mu>0 is rational and beta>0, b is necessarily irrational: A0,H0 and the rational path correction are rational, but delta is a rational in (0,1). Its logarithm cannot be rational by transcendence of Euler's number (as in C5.19). In C5.19 b was a multiple of d, giving a contradiction. Here the non-rational b can absorb the logarithm.

## 2. Explicit rational-mu construction with no pure scalar points

Choose any rational mu in the nonempty open interval
    (exp(2(d-1))-1)/(4d) < mu < (exp(2d)-1)/(4d).
Such rational values exist by density, and no particular numerical approximation is required. Define
    C=log(1+4mu d)/2,  b0=d-C,
    beta0=d/(1+4mu d).
Then d-1<C<d, so 0<b0<1, and b0 is irrational by the preceding argument. Put
    mu_*=(1-exp(-2(1-b0)))/(4 beta0),  u_*=mu_* L^2.
We have 0<mu_*<mu: 1-4mu_* beta0=exp(-2(1-b0)) and 1-4mu beta0=exp(-2C), with C=d-b0>1-b0. The chosen low generator has scalar offset zero.

Let
    x0=b0 e+beta0 K^2.
Here A0=d, H0=0, C0=b0+C=d. Consequently
    x0 o u_n=d(n^2+n+1)e   (n>=1),
    x0 o u_*= (b0-log(1-4mu_* beta0)/2)e=e.
Thus x0 is in the FULL polar of G, with a positive binary coefficient and an exceptional observation. No numerical approximation to real weights is involved.

Every pure scalar m d e, m>=1, belongs to X: all displayed generator offsets lie in d N_0. Conversely any pure scalar point c e in U would have to pass every such test, forcing finite c in d N_0. But pairing with x0 would give (c+b0)e, not accepted since it is irrational. Thus U contains NO pure scalar point, including zero. The same argument with pure scalar tests shows every point of U has pure finite scalar part a(u)e with a(u) in d N_0. It does NOT say its literal-bearing coefficients are lattice-valued. This answers the constructive question of whether polarity must force pure scalar points: no, even in a nondegenerate diagnostic tensor.

Both offset sets unbounded (the u_n and pure scalar tests). Both cores proper by u_* and x0 with observation 1. Neither side has the triplication-extension property: a positive L^6 in any point is impossible against x0's K^2, and K^6 in any test is impossible against u_*'s L^2, by the rank-three graph of C5.17. The scalar offset b0 does not change that divergence. Thus all four leaves of D(A,A) fail the extension property, but exactly two (the dual leaves) admit pure d scalars.

For nondegeneracy choose u_H=u_1. Since a(u_H)=d>2, it is in the sector core of U, and all its translates by nonnegative multiples of de belong to U (C5.15). The raw constant-output morphism f whose output is u_H and which has no input literal satisfies
    f o u=u_H+a(u)e in U   for every u in U.
It is typed; every evaluation of f(u) is in M by its offset. The sum of two disjoint copies of f, read as pair tests on A tensor A*, tests D by independent parts and stability. D has points, hence is nondegenerate. The issue is now whether the absence of pure scalars from U permits an exceptional D observation. Section 4 rules it out without assuming U has any more scalar points.

## 3. Full ground closure in the binary-network class

We will strengthen C5.19's theorem for the entire C5.18 network class, not only the construction above. First observe a useful closure fact.

LEMMA. Let A=cl(G) where G is a nonempty family of finite-coefficient plain-free ground unary-binary series on one fixed ground tag t. Suppose G contains a positive binary coefficient and its polar X contains a test with positive aggregate active binary coefficient. Then EVERY member of U=cl(G) is itself a finite-coefficient series a e+lambda L+mu L^2 on this same tag. No claim that the set of parameters is discrete or bounded in unary weight.

Proof. A test x0 with positive aggregate active binary coefficient can be replaced by its ground aggregate (scalar, unary and binary) preserving all generator observations, as in C5.18. Thus take a ground test in X with beta0>0. Any u in U has pure finite literal-free part because it passes this test. Suppose a positive literal-bearing clause E of u has an argument not literally equal to t. Choose a ground instance of its whole argument tuple not all t; this is possible in the free term algebra (a nonground argument can be assigned a ground value different from t, and a different ground term is already suitable). Append the complementary ground tuple with a plain nil to the ground test. This added clause is inactive against every generator, so the enlarged test still belongs to X. Its complete interaction with E leaves a positive plain residual, contradicting acceptance. Therefore all positive literal-bearing clauses of u are ground at t. If such a clause has a plain term, the complete solvable K_(j,2) interaction with K^2 (j its arity) gives a positive plain residual. If j>=3 the same graph has rank j-1>=2 and Growth gives divergence. Thus only L,L^2 remain. The symmetric path/cycle response against the ground test with beta0>0 forces finite lambda,mu and 4mu beta0<1 (the unary endpoint contribution beta0 lambda^2 is a finite upper bound on lambda after rescaling). This proves the lemma.

Hence we can use the entire U as the generator family for the C5.18 network reduction. All its hypotheses persist: the original positive binary generator remains; the dual binary reservoir remains. This is important for using the unbounded-offset theorem C5.15 on the actual point predicates, rather than assuming an arbitrary initial generating family already has unbounded offsets. The full polar still may have infinitely many inactive clauses or nonground active clauses; the observational reduction treats their aggregate active unary/binary weights as in C5.18.

## 4. Main theorem: TWO scalar-replaceable ports suffice

THEOREM. Let A,B (or either dual after relabelling) belong to the binary-network class of C5.18: same-tag ground unary-binary generators with a positive binary generator AND a positive active binary test on each atom. Suppose at least TWO of the four leaf predicates of
    D=(A tensor A*) tensor (B tensor B*)
contain some positive pure scalar multiple of de. Then every observation of D belongs to M e.

This improves C5.19's three-port sufficient condition, without requiring that the two scalar-replaceable leaves come from different atoms.

Proof. If D degenerate there are no point-test observations. Otherwise all four atomic predicates have unbounded offsets by C5.15. By section 3 take the entire positive U predicates as ground unary-binary generating families. Let z be an arbitrary D-test. On sums of four atomic inputs, the C5.18 network reduction applies, with one fixed ground tag per port and unary/binary coefficients of z independent of the chosen inputs. Suppose some tuple has exceptional observation p e, p in {1,2}.

Choose two different scalar-replaceable ports i,j. By the scalar-deletion lemma C5.19 every positive original connected class must use BOTH i and j. In particular no independent scalar singleton can have positive weight (it uses at most one source); hence all four input scalar offsets and a(z) are zero at this tuple. No nonempty plain residual can occur.

CLAIM: each of the four ports has positive active literal-bearing weight at this tuple. Indeed its point-dual partner has offset zero too. By the symmetric unary-binary response formula (or simply the definition of active configurations against a ground point), if either side has no active unary or binary coefficient, their atomic pairing is zero. On the point side section 3 guarantees only ground L,L^2; on the dual side all inactive clauses are invisible in the atomic pairing. But both chosen members of each pair belong to mutually polar predicates, so zero is forbidden. Thus all four ports have a positive unary or binary coefficient (or both).

Now consider ANY positive contributing unary or binary configuration pattern of the reduced z network, not only one that was used in a previously exhibited class. Since every port is active at the exceptional tuple, the small-support construction of C5.19 section 2 applies: a unary at a port, or a binary on one or two ports, admits a complete solvable positive connected class using only its own incident ports. The fixed-ground reduction ensures it lifts to actual positive source indices. Its support must include BOTH i and j. Therefore z has no positive unary pattern, no same-port binary pattern, and no cross-port binary pattern except the one joining i and j. This is a support restriction on the entire fixed reduced network, not just on one accepted class or one tuple. It may have invisible raw clauses; they cannot affect observations on the generator sums.

Let k,l be the other two distinct ports. For ALL choices of the four inputs, the reduced network has no connection to k or l. Hold inputs i,j fixed at their exceptional choices. The response then has the exact form
    P(v_k,v_l)=C+a(v_k)+a(v_l),
where C is the finite contribution of the fixed inputs and z; at the original tuple C=p because all offsets vanish. No literal-bearing clause of the other two ports can participate; there are no links available there. This follows directly from the fixed-support reduction or the matrix formula with isolated ports.

Choose independently v'_k,v'_l of scalar offset >2 from the respective full predicates. All three tuples obtained by replacing one or both are accepted and have scalar coefficient >2, hence in M. The rectangle identity
    p=P(v'_k,v_l)+P(v_k,v'_l)-P(v'_k,v'_l)
forces p in d Z. Contradiction for p=1 or 2, d>=4.

Thus no generator-sum observation is exceptional. For each z, z+d e passes every sum of atomic points, hence the full tight D by stability. Any D-point observation and its d-translate are accepted; this implies it lies in M. QED.

Remarks:
- The earlier three-port argument needs only existence of a small class. The two-port improvement needs ALL ports to be active at the exceptional tuple; that is forced here by atomic mutual polarity and the zero offsets from two scalar deletions. This use of duality is essential.
- No assumption about the full polar having independent cap adjustments, continuous curves or replication extensions.
- We did not prove the entire network of an arbitrary D-test always separates. We show a necessary support collapse if it ever has an exceptional outcome, then rule out that outcome.
- Two scalar-replaceable ports is a sufficient hypothesis, not proved necessary for regularization; zero or one remain open even in this network class. The ground closure lemma and fixed-tag reduction are not justified for general multi-tag or nonground generators.
- The theorem applies to section 2, where exactly two leaves contain pure d scalars and the others have no pure scalars of any kind. Consequently every D(A,A) pairing is in M. It also applies to any two atoms from this construction, with separate choices of mu and tags.

As in C5.14, id_D+j d e is a typed endomap for j>=0 in all interpretations covered by the theorem, including degenerate bottom/top. Disconnected mix of two such identities passes their par tests by independent parts and additive closure of M, as in C5.15. These are restricted uniformity statements, not unrestricted counterexamples to full tight completeness.

## 5. General offset criterion and what a remaining candidate must satisfy

For ANY nondegenerate tight A at F, with offsets a(u) and a(x), the following equivalences are exact:
    U contains some m d e (m>=1) iff all x in X have a(x) in d N_0;
    X contains some m d e (m>=1) iff all u in U have a(u) in d N_0.
Proof: pairing with the pure scalar is just its scalar plus the literal-free part of the opposite side, which is pure finite (because that side has a nonempty compatible predicate). For a positive multiple of d, accepted addition holds iff the opposite offset is a nonnegative multiple of d. Hence if one such scalar is present then all positive multiples are present; otherwise no such scalar exists. These equivalences also justify the scalar statements in section 2.

Combining with section 4: any exceptional diagnostic D in the binary-network class must have AT MOST ONE scalar-replaceable leaf. Equivalently at least THREE of the four leaf predicates must have some non-multiple-of-d offset on their opposite sides, which are exactly the same four predicates permuted in pairs. In particular both atoms must have at least one side with non-multiple offsets, and at least one atom must have such offsets on BOTH sides. It is not enough to remove pure scalar generators or to give irrational offsets to only one side of each atom. The explicit construction above realizes exactly one non-lattice offset side per atom, and fails for this precise reason. This necessary condition does not force the particular exceptional tuple to have non-lattice offsets: those are separate existence conditions on the predicates.

Next C5.21: attempt a genuine binary-network atom with non-lattice scalar offsets on BOTH sides, with unbounded offsets and a nondegenerate D. A specific candidate modification is to replace the high point offsets nd by nd+a0 with a0 not in d Z, and also alter the low generator, so the full-polar constant constraint becomes a0+b+path+cycle in d Z. Unlike a cosmetic shift of an existing mutually polar pair, the new generator family must be checked against the nonnegative offset restriction and the full polar, and a typed sector-producing endomap must be exhibited. The two-scalar theorem leaves open whether one can obtain at most one scalar-replaceable leaf in a nondegenerate D, and whether exceptions then actually occur. Do not treat the necessary offset condition as sufficient. Alternatively investigate extensions of the two-scalar argument beyond binary networks, where small-support witnesses need not exist. General exceptional-D question, unrestricted id_D+de uniformity, tight completeness and exponential-focus collapse remain open.

Hand proofs only; no independent review, Lean certification, numerical experiment, literature priority claim or main/manuscript edits. Native CIT research.
