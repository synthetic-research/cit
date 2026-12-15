# C5.16 — Replication extensions and sector regularization

Hand proofs, not independently reviewed or Lean certified. Paper III pin 56d58fe9: s2-interfaces (configuration product, complete execution, X1-X3, nonnegative weights), s3-observation (transfer, stability and polars), s5-proofs (Cappings), s6-decide (Growth(1)). Follows C5.15 f9558132899921b1ee58143a2644bb529a57589f, C5.14 65df312cc13b46f0443205f1ade8c7dec8aff76c, C5.10 9d4111515cc9deb92db7527bbfccb9681eeada60, C5.7 e578875da5901817509def7660cda5ea5bd. No main/manuscript edits. The Growth theorem is reused, not claimed new.

Let e=[], F=F_d^+={s e:s in S}, S={1,2} union M, M=d N_{>0}, integer d>=4. All results at this focus unless otherwise specified. A tight type is nondegenerate when both predicates are nonempty. Write a(u)=u(e). All executed interfaces are distinct port copies when needed.

## 1. A local support-extension criterion

Given a predicate U of raw points, call u in U triplication-extendible in U if there is v in U such that for every literal-bearing configuration C with u(C)>0 both v(C)>0 and v(C^3)>0. Configuration powers use renamed-apart products. No equality of coefficients, offsets or literal support is required. The witness need not be 3-rich on its entire support. Say U has the extension property if every member is extendible. This is a property relative to the predicate, not a new operation in Prog or a claim about arbitrary polar closure.

LEMMA. Fix a test z accepting all independently chosen points on a finite tensor of interfaces (some other inputs may be fixed). If two of the selected inputs u,v are extendible in their respective predicates, no positive accepted connected class on this tuple can use instances from both of those variable sources.

Proof. A class involving both sources must use literal-bearing vertices from each, since a literal-free vertex is isolated. If positive, keep the same graph, indices relabelled to the configurations in the extension witnesses uhat,vhat, and keep its link positions and unifier. Since every participating original configuration remains positive, this gives a positive accepted class against the extended tuple. Acceptance is determined by solvability and completeness, independent of unused source clauses. Its two selected vertices are now triplicable. C5.10's three-copy merger produces a positive connected class of rank 3b+2 >=2, where b is the original cycle rank. Apply Paper III's Growth theorem to the finite positive source subprogramme used by this class, lowering any infinite weights to positive finite ones, then monotonicity. The extended tuple has infinite augmentation, contradicting acceptance at the pure finite scalar focus. QED.

This lemma works at every focus accepting only finite-augmentation scalars. It prohibits mixed classes of the ORIGINAL inputs, not just classes on rich extensions. It does not prohibit interactions of either source individually or with other fixed sources.

## 2. Sector regularization from two extendible families

THEOREM. Let G,H be independently varying families of extendible points on two different input ports of an accepting tensor test z, with the other inputs fixed. Suppose both families have unbounded scalar offsets. Then every observation on G x H is in M e.

Proof. By section 1 the contribution of connected classes involving both sources is identically zero. Source-tagged presentation as in C5.8 partitions the remaining finite pure scalar sum into
    P(u,v)=C+L(u)+R(v),
with finite nonnegative terms and L(u)>=a(u), R(v)>=a(v) from independent scalar singleton classes. Terms with no variable source contribute C. No signed infinite rearrangement is involved; the classes are grouped by source and each total is finite by acceptance. Fix any u,v and choose u',v' with offsets >2. The three outcomes P(u',v), P(u,v'), P(u',v') are accepted and exceed 2, hence belong to M. The exact additive rectangle identity
    P(u,v)=P(u',v)+P(u,v')-P(u',v')
therefore implies P(u,v) is an integer multiple of d. It is accepted, so it is a positive multiple. QED.

Only the existence of a high-offset member in each extendible family is needed for this argument; unboundedness is a convenient sufficient condition. The other input choices were arbitrary and may themselves be nonextendible, and no special form of z is assumed.

Application to D(A,B)=(A tensor A*) tensor (B tensor B*). If D is nondegenerate then by C5.15 all four predicates have unbounded offsets. If ANY TWO of its four independent leaf predicates have the extension property, every generator-sum observation is in M. Stability gives the full D conclusion: for each z, z+d e tests all generator sums, hence the full D, so every observation of z is in M by translation recovery of the sector. In particular id_D+j d e is a typed endomap for all j>=0, and the identity cannot have exceptional observations. Degenerate cases have no point-test pairs, so the assertion is vacuous and the shifts preserve the bottom/top predicates. If only subfamilies of extendible members on two sides have high offsets, an exceptional generator sum must avoid choosing extendible members on both of those sides. The same result holds for arbitrary finite tensor words with two such independent sources.

The arithmetic is not unique-difference rigidity. It uses absence of mixed contributions plus a single exact additive rectangle modulo d. No assumption that atoms have only additive-sector observations.

## 3. Constructing extensions by capping convolution: lattice-offset hypothesis

Let A be generated by a nonempty family G of plain-free unary points
    u=a(u)e+u_lit,
where every clause of u_lit is a single literal with no plain term. The unary weights and arguments are otherwise arbitrary; G may be coupled across overlapping ground tags, nonground, countably supported or infinite. Let X=pol(G) and assume a test x_sec in X with offset >2 exists. Hence every x_sec observation on G belongs to M. This existence is guaranteed when A is one of the atoms in a nondegenerate D by C5.15.

For any test-side series P let R_u(P) denote the augmentation of P o u_lit. For the plain-free unary u_lit, Cappings gives
    R_u(P+Q)=R_u(P)+R_u(Q),
    R_u(PQ)=R_u(P) R_u(Q), R_u(e)=1
for configuration convolution products (renamed-apart factors), by independence of cap choices/unifiers on factors. This is the C5.7 capping algebra, now allowing P,Q with plain terms: augmentation counts all residuals, and the independent capping choices are unchanged by plain terms. In addition, if P and Q have pure finite scalar responses against u_lit, their product does as well, since every positively contributing factor configuration has empty residual and the product choices are independent. This includes positive infinite coefficients on invisible clauses using 0*infinity=0 and nonnegative summation. The same observation applies to nonnegative series sums. This is not multiplicativity of categorical composition or of execution against general multi-literal points.

Assume first that there exists an integer m>=1 such that m a(u) is an integer for every generator u. No positive observability of a is assumed. Fix any x in X, including arbitrary multi-literal and plain-bearing clauses. Since x and x_sec pass u, their responses against u_lit are pure finite:
    R_u(x)=s_x(u)-a(u), R_u(x_sec)=s_sec(u)-a(u),
where s_x(u) in S and s_sec(u) in M are the full observed coefficients. Thus m R_u(x+x_sec) is a nonnegative integer.

Define the nonnegative convolution exponential
    Exp(P)=sum_{n>=0} P^n/n!,
with unit e, and set
    xhat=x_sec + d Exp((m log 2)(x+x_sec)).
All coefficients are well-defined nonnegative extended reals. This formula does not require subtraction, finite presentation, or approximation to real coefficients. Against each u in G, pure scalar response and multiplicativity give
    xhat o u = (s_sec(u) + d 2^(m R_u(x+x_sec))) e in M e.
Indeed the exponent is a nonnegative integer and all terms finite at this u. Hence xhat in X by polar identity. The degree-one term of Exp contains every positive literal-bearing configuration of x and x_sec, the degree-three term contains its cube. More generally xhat is replication-rich: every positive literal-bearing clause comes either from x_sec or some finite product of positive clauses of x+x_sec; all its powers occur by repeating that product in Exp. Infinite sums of nonnegative terms have positive value only if some summand is positive. Scalar clauses cannot create a literal-bearing configuration without a literal-bearing factor. No requirement that x's plain-bearing clauses be deleted: such a clause cannot have a positive capping against any generator u_lit (otherwise x would fail that generator), and its renamed-apart products remain invisible. This preservation of invisible support is essential when x is used in a surrounding multi-source execution.

Also xhat's offset is at least a(x_sec)+d (the n=0 term of Exp), so every test has an extendible witness of offset >2. The proof requires only the one sector test x_sec and the common offset lattice of the chosen G. It works for any m, including integer offsets m=1.

## 4. Congruence-observable offsets: further generalization

Replace the lattice-offset condition by the following weaker hypothesis: there exist m>=1 integer and a plain-free opposite-interface series H (including scalar part allowed) such that R_u(H) is finite for every u in G and
    m (a(u)-R_u(H)) in Z.
In particular H may be zero (section 3), or H may encode the exact positively observable offset of C5.7 by incorporating its constant term as a scalar configuration. No requirement that H be typed. The congruence condition does not follow from arbitrary offset uniqueness and is not asserted necessary.

Use Q=x+x_sec+2H in the exponential formula:
    xhat=x_sec + d Exp((m log 2) Q).
For every u in G, R_u(Q) is finite with pure residual (H is plain-free). Moreover
    m R_u(Q)
     = m (s_x(u)+s_sec(u)-2(a(u)-R_u(H))) in N_0.
Thus the same proof gives pure accepted sector responses and rich support extensions. This includes a constant offset c not in a rational lattice if H includes c e; it also includes nonlinear positive capping-observable offsets or observable offsets up to any common rational lattice. The entire construction is within the configuration algebra, using no general replication principle for arbitrary multi-literal generators.

COROLLARY. At F_d^+, suppose each of A,B (or their duals after swapping signs) admits a plain-free unary generating family satisfying either the lattice-offset or congruence-observable hypothesis. Then every D(A,B) pairing belongs to M e. If D nondegenerate, each of the two opposite predicates has a high-offset sector test by C5.15, hence the extension property by sections 3-4. Apply section 2 on those two independent leaves. No restriction on the rest of the full polar, including its plain-bearing invisible clauses, support or arity. The resulting absence of exceptional identity observations and positive scalar-ray membership is RESTRICTED to this larger interpretation class. The same conclusion holds if any other two of the four predicates have the extension property.

Note the distinction from C5.7 at exponential foci: there, a rich family obstructed the tensor itself by C5.10 and required genuinely observable offsets for amplification. At F_d^+, rich extensions need not obstruct nondegeneracy, because observations can add within M; instead they prohibit exceptional observations in the specified tensor. The new construction can avoid positive offset observability using the integrality of all accepted coefficients.

## 5. A coupled example not covered by independently tagged generators or positive offset observability

Fix one ground tag t and L=[a+(t)], K=[a-(t)]. Take
    u_n=n d e+d^n L, n>=0.
All generators use the SAME ground tag, so the independent-coordinate construction of C5.15 is not available on this generating family. Let A be their tight closure. K passes them with outcomes nd+d^n, exceptional 1 at n=0 and positive multiples of d at n>=1. Thus A is not sector-stable. The tests d K+j d e, j>=0, also pass all generators, giving unbounded test offsets, as well as the unbounded point offsets of G.

The finite raw morphism f=d e+d id sends u_n to u_(n+1), since input scalar offsets are preserved and the unary wire multiplies the literal coefficient by d. Transfer makes f a typed endomap on the full A. Every x o f o u for u in U,x in X is accepted and has scalar offset at least d, so is in M. Taking two disjoint copies of f as pair tests gives a test z of D(A,A): its evaluation on every atomic generator sum is the sum of two M outcomes. By stability it tests the full D. The tensor has points, hence nondegenerate.

The positive-observability hypothesis of C5.7 fails for this displayed G. Indeed any plain-free H with a positive literal-bearing configuration fitting t gives capping response >=c(d^n)^k for a finite c>0 and some k>=1, which exceeds nd for sufficiently large n. If no such positive clause exists, its response is a constant scalar. Neither can equal nd (or nd minus a fixed nonnegative constant) for every n. This argument permits infinite support and infinite coefficients; one positive fitting coefficient suffices. Thus no c+R_u(H) with c>=0 and H literal-bearing equals a(u)=nd on this family. No claim that A has no alternative generating family of C5.7's form or of C5.15's form.

Nevertheless offsets lie in d N_0, so section 3 gives rich extensions for EVERY x in the full polar, including K giving an exceptional pairing with u_0. Section 2 then proves all observations of D(A,A) belong to M. This is an explicit coupled, nondegenerate interpretation outside the previously used generating-family hypotheses, with exceptional atomic observations but no exceptional composite observations. In particular both sector cores of each atomic type are proper (u_0,K witness this) and unbounded, yet this does not suffice to construct an exceptional D. The scalar-free observation witness K o u_0=e is lost at the composite level.

## 6. Remaining problem and next task

No actual exceptional D observation has been constructed. We have not proved that arbitrary polar predicates have the extension property, nor that general unary generators have a common rational lattice or congruence-observable offsets. The new theorem bypasses independent cap coordinates and covers coupled generators, with full polarity checked by the convolution exponential. It does not cover genuinely multi-literal generator families unless an extension property is proved independently. In particular it does not establish unrestricted uniformity of id_D+d e or full tight completeness. Exponential-focus collapse remains separately open.

Next C5.17: investigate whether genuinely multi-literal generators can block support extension in BOTH relevant polar predicates while admitting a nondegenerate D. A specific direction is to use active binary clauses with cyclic interactions: configuration triplication of an opposing cap can itself force divergence, so exponential support extension genuinely fails there. Construct or rule out a pair of mutually polar types with such active clauses, unbounded offsets, and a four-factor test with a small exceptional outcome. Also investigate whether a weaker extension condition restricted to classes used by one proposed D-test suffices in arbitrary tight types; section 1 only requires two triplicable vertices in the participating class, not entire support extension. Hand proofs only; no independent review, Lean certification, new numerical experiment, literature priority claim, main/manuscript edits. Native CIT interaction algebra, not HoTT reconstruction.
