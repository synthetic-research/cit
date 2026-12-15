# C5.19 — Scalar deletion and discrete coupled binary algebra

Hand proofs, not independently reviewed or Lean certified. Paper III pin 56d58fe9: s2-interfaces (accepted connected classes, independent parts, source-index presentation invariance), s3-observation (polars, transfer, tensor stability), s6-decide (Growth). Uses C5.18 c137dcdfa013fd833817eae97cffed5198c7dcd6 for symmetric response and finite network reduction, C5.15 f9558132899921b1ee58143a2644bb529a57589f for sector cores, C5.14 65df312cc13b46f0443205f1ade8c7dec8aff76c for the scalar ray, C5.10 9d4111515cc9deb92db7527bbfccb9681eeada60 for replication. Existing Growth and network results reused, not claimed new. No main/manuscript edits. Here e=[] is the empty configuration at weight one, S={1,2} union M, M=d N_{>0}, d integer>=4, F={s e:s in S}. Not the exponential focus. All ports are distinct copies when combined.

## 1. Scalar deletion lemma (arbitrary raw programmes)

Suppose a test z accepts all independent tuples from a collection of input predicates on disjoint signed interfaces, with all symbols executed. Fix a tuple of typed inputs with exceptional outcome p e, p=1 or 2. Let J be a set of input ports whose predicates each contain some pure scalar m_j d e, m_j>=1 integer (not necessarily the same). Then EVERY positive accepted connected class at this tuple must use a vertex from EVERY source in J.

Proof. For any j in J use a source-tagged presentation and replace just that source by m_j d e. The sum of all classes which did not use the original j-th source is unchanged: completeness, unification, graph and class weight depend only on the used indices, and all symbols are still executed. No other new classes can occur except the independent empty scalar singleton of the replacement. This follows from X1 and the disjoint indices convention; removing a literal-bearing index never changes acceptance of a given class. The unchanged classes have pure empty residual, and their total weight R_j lies in [0,p], by nonnegativity of the original accepted outcome. The new accepted scalar is (m_j d+R_j)e. The only member of S in [m_j d,m_j d+2] is m_j d. Thus R_j=0. Every original positive class uses source j. Repeat independently for each j. QED.

No restriction on original coefficients, term structure, arity or support. In particular if |J|>=2, all original positive contributions are nontrivial and all original independent scalar offsets (including that of z) vanish. If |J|>=3, every original positive class spans at least three input ports. This is a necessary condition for an exception, not a claim about all accepted observations. An equivalent statement is that an exceptional outcome cannot contain even one positive class avoiding a scalar-replaceable source.

The argument generalizes to any pure scalar focus with an accepted small p>0 and an available pure scalar c>0 in each selected input predicate such that S intersect [c,c+p]={c}. Here c=m_j d and p<=2.

## 2. Low-port witness lemma for the finite binary network

Use the exact network reduction from C5.18: each input on the selected generator/dual tuple reduces observationally to unary and binary clauses at its fixed ground tag (weights h_i,mu_i>=0); the surrounding test z reduces to unary and binary clauses at the matching tags. All active aggregate coefficients finite, no positive nonempty residual. The reduction is only an equality of observations on generator sums; raw invisible clauses can remain. In a reduced network with any positive nontrivial contribution, there is some positive complete connected class involving at most TWO input sources.

Proof. Choose any positive nontrivial class, and any z vertex in it. Its one or two positions meet input sources that have positive unary or binary configurations at the corresponding ground tags. We can build a small complete interaction using only this z configuration and those sources:
- If z is unary at port i and h_i>0, one z and one unary input suffice. Otherwise mu_i>0, and two z unary vertices cap the two positions of one binary input.
- If z is binary at distinct ports i,j and both have unary clauses, one z and two unary input vertices suffice. If precisely one port has a unary clause while the other has a binary clause, two copies of z connect the two positions of the binary input, with their other ends capped by two unary vertices. If both ports have binary clauses, two copies of z and one binary input at each port form a four-cycle. These choices still work if a port has both arities. All weights positive.
- If z is binary on one port, use two unary caps there if present, otherwise pair its two positions with a single binary input on that port.
All proposed graphs are connected, complete, ground-solvable and finite, with finite automorphism groups. Thus at least one of their class weights is positive. In the observational reduction these ground constructions represent actual source classes: choose positive original indices contributing to the indicated aggregate weights, repeat instances as necessary, and use their independently renamed unifiers with the common fixed ground tuple. This is not a graph cover of the original class or a claim that the new class is a subgraph. QED.

In particular the support of an exceptional observation in a binary network cannot be forced to involve three independent scalar-replaceable inputs. The lemma concerns existence of a small class, even if the original class was a long path/cycle involving all ports.

## 3. Scalar-replaceable binary-network theorem

THEOREM. Suppose A,B (or their duals) have same-tag ground plain-free unary-binary generator families as in C5.18 section 3: each has some generator with positive binary weight, and each full polar has a test with positive active binary weight. Suppose at least THREE of the four leaf predicates of
    D=(A tensor A*) tensor (B tensor B*)
contain a pure scalar positive multiple of d e. Then every observation of D lies in M e.

Proof. Fix z testing D and consider the generator sums consisting of a positive generator of A and B and arbitrary members of their full polars. Suppose one observation is exceptional. Section 1 uses replacements in the FULL predicates, not necessarily in the chosen generating families, so its conclusion is valid even when a pure scalar is a closure point rather than a listed generator. Every positive class must involve the three selected sources, and there are no positive independent scalar contributions. Since the outcome is positive, there exists a positive nontrivial class. The C5.18 reduction and section 2 produce a positive class involving at most two ports, a contradiction. Thus all generator-sum observations belong to M. By tensor stability z+d e tests D, so all full D observations and their translates by d pass; hence all full D observations lie in M. Degenerate D has no pairings, so the result is vacuous there. QED.

This is strictly a sufficient theorem for the stated network class; no necessity or full tight completeness. It avoids all continuous curves, arithmetic coordinate independence and replication-extension assumptions. In particular a single connected network B may join the two point ports, but exceptions are impossible regardless: low-port classes cannot be removed by cancellation. The mechanism is different from separation of all observations in C5.15-C5.18. It forces a small-support witness whenever an exception would require large support, not global additivity of the network response.

As before, id_D+j d e is typed for every j>=0 over this restricted class (including bottom/top). The disconnected sum of two diagnostic identities is also typed on their par for this restricted class, by independent parts and additive closure of M, and so are its positive d-scalar additions. Not unrestricted uniformity.

## 4. Exact arithmetic constraints for the discrete family

Fix mu>0 and one ground tag with complementary unary configurations L,K. Consider the generating family
    G={u_n=n d e+n L+mu L^2:n>=1} union {d e,u_*},
where u_* is a chosen finite ground plain-free unary-binary point. No continuum is used. Extra generators can be added, provided their further constraints are checked; here G is exactly as displayed. Let A=cl_F(G), X=pol_F(G).

By C5.18 section 1 a test of G must have pure finite offset b e; all its active literal-bearing clauses at this tag are plain-free unary or binary. Let h,beta be their finite aggregate coefficients, delta=1-4mu beta>0. All inactive literal-bearing clauses are unrestricted in the polar. The scalar generator d e forces b in d N_0. For n>=1 the response is
    P(n)=d n + b + (n h+mu h^2+beta n^2)/delta -(1/2)log delta.
Because n d>=d, acceptance requires P(n) in M. Define
    A0=beta/delta, H0=h/delta,
    C0=b+mu h^2/delta -(1/2)log delta.
Then P(n)=A0 n^2+(H0+d)n+C0. Finite differences on the consecutive positive integers give EXACTLY
    2 A0 in d Z,
    A0+H0 in d Z,
    C0 in d Z.
Necessity: second difference is 2A0; first difference at n=1 and the previous condition give A0+H0; P(1) then gives C0. Sufficiency: write P(n)=2A0 binom(n,2)+(A0+H0+d)n+C0. Every term lies in d Z for n>=1; P(n)>=nd>0 by original nonnegative formula, so accepted. The nonnegativity of C0 also follows from the original formula.

In terms of nonnegative integers r,s with s>=r/2, set
    A0=d r/2, H0=d(s-r/2),
    delta=1/(1+4mu A0),
    beta=A0 delta, h=H0 delta.
The remaining constant condition (since b in d N_0) is
    mu H0^2/(1+4mu A0)+(1/2)log(1+4mu A0) in d Z.
Also the single extra generator u_*=a_* e+lambda_* L+mu_* L^2 imposes its exact symmetric response in S (with strict 4mu_* beta<1 when mu_*>0). If lambda_*,mu_* zero, use the same formula with denominator 1. This describes the FULL polar, not merely chosen tests: local formula checks every generator, and invisible configurations do not contribute. Closure cannot remove or add tests beyond these conditions by polar identity. The active signature set is at most countable; no claim about whether its point closure contains continuous curves.

## 5. Rational mu obstruction (independent arithmetic consequence)

If the fixed binary coefficient mu is positive rational, then EVERY active binary coefficient beta of a test of G must be zero. Indeed A0,H0,b are rational by section 4; delta is positive rational, and mu h^2/delta is rational. The constant condition C0 in d Z forces log(delta) rational. A positive rational with rational logarithm is necessarily 1: if log(delta)=p/q nonzero rational (q>0), then exp(p)=delta^q rational, making exp(1) algebraic, contrary to its classical transcendence (for negative p invert first). Thus delta=1 and beta=0.

This uses only the classical transcendence of e (Euler's number, not the empty configuration), no unproved arithmetic conjecture. The proof is valid for any extra constraints u_*; they cannot reintroduce binary tests. It does NOT imply the atom is degenerate or lacks exceptional unary tests. It also does not apply if one omits the pure scalar generator and hence allows a non-rational scalar offset b compensating the logarithm. Therefore a rational fixed mu with this scalar generator is not a viable active-cycle candidate for C5.19.

## 6. Explicit discrete active-cycle example

We can choose a positive real mu for which the lattice constraints are satisfied by a nonzero beta. Put
    E=exp(2d),
    mu=(E-1)/(4d),
    beta0=d/E,
    mu_*=(1-exp(-2))/(4 beta0).
Then delta0=1-4mu beta0=1/E, and 0<mu_*<mu because d>1. Take
    G={nd e+n L+mu L^2:n>=1} union {d e, u_*=mu_* L^2}.
The ground scalar-free test x0=beta0 K^2 belongs to X: its observations are
    x0 o u_n=(nd+d n^2+d)e,
    x0 o (d e)=d e,
    x0 o u_*=e.
These identities use the exact response: A0=d, H0=0, -(1/2)log delta0=d; at u_* the path term vanishes and cycle term equals 1. No approximation to the real weights is involved. There are active binary clauses on both sides and an exceptional atomic observation produced entirely by cycles.

The pure scalar de is also a test of G (every offset is a multiple of d), hence de belongs to both U and X. In fact all positive multiples of de belong to both: all x offsets are in d N_0 because de is a point, and all u offsets are in d N_0 because de is a test; scalar addition with a positive multiple of d is accepted. Both offset sets unbounded, both sector cores proper (u_*,x0). Both replication-extension properties fail: L^6 versus the active K^2, or K^6 versus L^2, forces rank>=2 as in C5.17. Thus this discrete generator family satisfies the same nontrivial side conditions as the previous continuous construction.

Nondegenerate D: the finite raw constant-output map f with output d e and no input literals sends any point u in U to (d+a(u))e, a positive scalar multiple of d in U. It is typed. Every pairing with f(u) is in M. The sum of two copies of f, read as tests on the two point-dual pairs, tests D(A,A) by stability; D has points and tests. Theorem 3 applies since all four leaves admit pure scalar replacements and the network hypotheses hold. Hence EVERY D pairing belongs to M, and no exceptional D observation exists. No independent cap coordinates and no continuous-curve hypothesis were needed. We have characterized the full polar through exact arithmetic constraints in section 4, not proved that only x0 and scalar tests occur. The transcendental choice of mu is deliberate; section 5 explains why a rational choice under these constraints fails.

## 7. Remaining question and next investigation

C5.19 proves a new general scalar-deletion constraint on any exceptional observation, and a sector theorem for reduced binary networks with three scalar-replaceable leaves. It provides a genuinely discrete active-cycle construction with exact polar conditions, nondegenerate D, proper cores, and no replication extensions, yet no exceptional composite observations. Unlike previous proofs, it does not require disconnection of the entire surrounding network. No claim that the point closure is itself discrete or that arbitrary same-tag types contain pure scalars.

Next C5.20: investigate binary-network types WITHOUT pure scalar points/tests (or with at most two scalar-replaceable leaves). For an exceptional witness in this class, the scalar-deletion lemma implies at most two such leaves; moreover no point in a sector core can be chosen at the exceptional tuple. A useful target is to characterize when pure scalar points are forced by the arithmetic of offsets: if both sides' offsets lie in d N_0 then both contain all positive d scalars, so a candidate must have non-multiple offsets on at least one side of at least one atom (more precisely, at least two of the four predicates must lack pure positive d scalars). Analyze coupled polynomial constraints WITHOUT the scalar generator de, allowing the independent offset b to absorb the logarithm, and check the full polar. Alternatively prove that an exceptional observation must always have a small-support witness even beyond binary networks. General exceptional-D question, unrestricted id_D+de uniformity, tight completeness and exponential-focus collapse remain open. Hand proofs only; no independent review, Lean certification, new numerical experiment, literature priority claim, or main/manuscript edits. Native CIT research.
