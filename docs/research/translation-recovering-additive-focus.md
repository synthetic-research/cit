# C5.13 — A translation-recovering focus with nondegenerate dual binary algebra

Hand proofs, not independently reviewed or Lean certified. Paper III baseline 56d58fe9: s2-interfaces (independent parts, staging, wires, cappings), s3-observation (polars, transfer, stability, tensor of closed predicates), s4-types (tight tensor and map identity), s5-proofs (interval completeness). Uses C5.3 056608cb3493d85e23d7823f7632df57920fa2da (translation recovery and interval completeness), C5.4 52c8a2774518a6a58e119afe34719716202cba52 (independently tagged routing obstruction), C5.6 bcbec3b37be48a36d59fdc5462d0bf2911aeaccb (binary-operation characterization), C5.12 7a3ca2f2717b3890dab9897cfdadc53fed8bb384. No main or manuscript edits. Not a result at F_q={q^n e:n>=0}; the new positive result explicitly changes the focus. The original general collapse question at F_q remains open.

Write e=[] for the empty configuration at weight one, 0 for the zero series. All interfaces are distinct copies when used together. All scalar foci below reject nonempty plain residuals and infinite coefficients.

## 1. Ground-term multiplication without mixed scalar production at F_q

The direct proposal from C5.12 is realizable but fails the dual condition. Let T be the set of finite binary trees freely built from the ground leaf nil, represented as ground terms by pairing. Write |t| for leaf count (a positive integer), with |(t,s)|=|t|+|s|. Take points
    u_t=|t| e+[a+(t)], t in T.
The finite raw morphism
    m=[a-(x),b-(y),c+((x,y))]
has just one clause, weight one. Cappings on unary generators and independent scalar parts give
    m o (u_t+u_s)=u_(t,s).
There is no scalar-result clause, and the output scalar growth on these generators is entirely independent addition. A test of the generator family at F_q is the countably supported sum of complementary ground caps at t with weight q^|t|-|t|>0. Thus the tight closure A has points and tests; transfer and stability extend m to a typed A tensor A->A. No associativity is claimed for this tree-pairing operation. But these are independently tagged unary ground generators, so C5.4 rules out every nondegenerate D(A,B) at F_q. By C5.6 no dual binary operation can exist on this A. This step is a concrete application of the earlier obstruction, not a new general no-go theorem about maps without mixed scalar clauses.

## 2. A new family of discrete, unbounded, translation-recovering foci

Fix any integer d>=4 and set
    S_d={1,2} union {d,2d,3d,...},
    F_d^+= {s e:s in S_d}.
The plus label distinguishes this focus from the earlier exponential notation F_q. This is not augmentation-determined, downward closed, or closed under all additions (2+1=3 is rejected). No nonzero scalar translation takes the entire focus into itself: any such translation is necessarily pure finite c e, c>=0. If c>0 and preserves all multiples of d then c is a positive multiple of d (choose sufficiently large multiples); but 1+c is then rejected. It nevertheless has a positive translation-stable sector.

Exact translation recovery: for arbitrary raw scalar s,
    s=e iff s and s+e both belong to F_d^+.
Indeed acceptance of s first forces a finite pure scalar, and the only two consecutive accepted real numbers in S_d are 1 and 2: d>=4 separates the exceptional pair from the progression, whose spacing is d. Consequently C5.3's translation recovery lemma applies. Every exact-closed predicate is F_d^+-closed, and the exact completeness construction for intervals carries over, giving for every unit-free MLL formula P
    Unif_Intv,F_d^+(P)=Nets(P).
The interpretation-count bound of C5.3 remains 8+ceil(log2 k) for k>=1 (k the manuscript's leaf parameter); exact finite tests are simulated by each test and its translate by e. No assertion of completeness for tight interpretations is made here. The transport is the C5.3 theorem, not a new proof or an assumption that all tensors transport.

## 3. Construct a tight atom with all local evaluations in the additive sector

Fix a ground term t and let L=[a+(t)], K=[a-(t)]. Define G={u_j:j>=0}, with
    u_j=j d e+L.
Let U=cl_(F_d^+)(G), X=pol(G)=pol(U), A the tight type [U,U]. The finite scalar-free test x_0=d K passes all generators with outcome (j+1)d e, so both sides nonempty. For every j, x_j=j d e+d K is also a test, with outcome (i+j+1)d e against u_i. Both point and test offset sets are unbounded. No exact characterization of U or X is needed.

The finite shift f=d e+id_A (raw identity wire) sends u_j to u_(j+1), so transfer and closedness make it a typed endomorphism of A. For any u in U and x in X, write x o u=s e, s in S_d. Since f o u=u+d e is again in U (independent parts and identity), s+d is also in S_d. The exceptional values 1,2 fail this condition, so
    x o u in {d,2d,...} e      for ALL u in U,x in X.
This is an exact closure-level statement. It does not assume the closure still consists of the generators or is unary. In particular U is closed under adding n d e by f^n, and X also is: for any x in X, any u in U, adding n d e to x adds n d to an already positive multiple of d, so the shifted test remains in X. This positive additive sector is enforced by the typed shift, not by selecting a restricted class of tests.

## 4. Both finite binary operations really are typed

Point-side multiplication on disjoint positive input copies a,b and positive output c:
    m=[a-(t),b-(t),c+(t)]
with weight one. For generators u_j,u_k, cappings give precisely u_(j+k): input scalar offsets add and the one mixed through-clause produces the single ground output literal with weight one. No mixed scalar-result clause. By transfer and stability m is typed A tensor A->A, with no assumptions about arbitrary closure elements. No unit or associativity law needed (the ground restriction prevents claiming the raw universal identity as a unit).

Dual-side multiplication on disjoint negative input copies a,b and negative output c:
    n=[a+(t)] + [b+(y),c-(y)],
both weights one. This is the sum of a cap by u_0=L on the first input and the universal identity wire on the second. For any x,y in X, independent parts on the separate input ports give
    n o (x+y) = y + (x o u_0)
with relabelling. The scalar x o u_0 is a positive multiple of d by section 3. For every u in U, testing this output against u gives
    u o y + x o u_0,
a sum of positive multiples of d, hence accepted. Therefore this output lies in X, and transfer/stability give the typed map A* tensor A*->A*. This is full tight typing, not just preservation of a designated test generator family. Both m and n have finite support and finite integer coefficients; the types are defined by countably many point generators, not claimed to have finite point/test bases.

Thus the dual-compatible binary-operation criterion of C5.6 is satisfied at the new focus. In contrast to the C5.12 attempt at F_q, no adverse closure element can invalidate n: its proof uses the additive sector property of ALL point/test pairings.

## 5. Explicit rejection of zero in D* par D

Let D=(A tensor A*) tensor (A tensor A*) (four distinct port copies). Its point predicate contains the sum of u_0 and x_0 on the first pair and u_0 and x_0 on the second. Let z be the sum of the two ordinary scalar evaluation wires, one on each pair. For arbitrary u,v in U, x,y in X, independent parts and the identity wire law give
    z o (u+x+v+y) = (x o u)+(y o v).
Each term is a positive multiple of d; their sum is accepted. Stability proves z is a test of the full tight D. Thus D is nondegenerate.

Take w=u_0+x_0+u_0+x_0 on the four copies. It has no literal-free part (all clauses are literal-bearing). The raw zero endomorphism executes all its input literals without any complement, hence 0 o w=0. Against the test z, 0 has outcome lf(z)=0 since both evaluation wires are literal-bearing. The focus rejects 0. Consequently 0 is not a point of D, and the zero endomorphism is not typed D->D. By the tight par/map identity,
    0 notin Points(D* par D).
In particular, for the formula D=(alpha tensor alpha*) tensor (beta tensor beta*) with both atoms interpreted by A,
    0 notin Unif_Tight,F_d^+(D* par D).
This is the explicit witness sought since C5.2-C5.4: a translation-recovering discrete unbounded focus with interval completeness and actual tight rejection of zero on the original diagnostic formula. It proves no general tight completeness theorem. The C5.5 dichotomy at F_q (which relies on unique positive differences) is NOT used to infer rejection at this new focus; the witness above is direct.

Note the distinction: F_d^+ has arbitrarily large additive rectangles inside its stable sector, so the divisibility and difference-uniqueness arguments of C5.4-C5.11 for exponential foci do not transfer wholesale. It has no global positive scalar translation, just as F_q has none, but it has a local translation-stable additive sector. Thus absence of a global translation by itself is not a sufficient condition for the exponential-style collapse obstruction.

## 6. General sufficient criterion for positive tight discrimination

Let S be any subset of finite nonnegative real numbers containing 1 but not 0, and use the pure scalar focus F={s e:s in S}. Suppose there is c>0 and s_0>0 such that
    S_c = {s in S: s+n c in S for all integers n>=0}
contains s_0 and S_c+S_c subset S (equivalently in this setting S_c+S_c subset S_c, since (s+t)+nc=(s+nc)+t and s+nc belongs to S_c). This condition is an additive stable-sector sufficient hypothesis, not a classification or a necessary condition. The focus may also separately satisfy the translation-recovery hypothesis of C5.3.

Use G={j c e+L:j>=0}, U=cl_F(G), X=pol(G), x_0=s_0 K. The scalar shift c e+id is typed. Every evaluation x o u belongs to S_c e because its translates by every nc are accepted via the typed shift. X contains x_0, and X is stable under adding any S_c e by its additive closure. Exactly the same finite m and n as section 4 are typed: m preserves G, n adds evaluation against u_0 to its second input. The two evaluation wires test D, and the same scalar-free w witnesses rejection of the raw zero endomorphism. All conclusions hold without assuming integrality of c or s_0. F_d^+ realizes this with c=s_0=d, S_c=d N_{>0}, and translation recovery with supplements 0,e.

This gives a general constructive sufficient condition for simultaneous interval completeness (if translation recovery also holds) and nontrivial tight discrimination on D* par D. It says nothing yet about full tight completeness. In particular S={q^n} has empty S_c for every c>0, so this criterion cannot settle the original exponential-focus case.

## 7. Research status and next investigation

We executed the ground-term proposal at F_q and found it falls under a previous obstruction. We then intentionally explored another focus and obtained a positive result on the original diagnostic formula, with both finite binary operations genuinely typed. This shows tight polarity does not universally prohibit dual-compatible nonlinear algebra. It isolates a useful arithmetic mechanism: exact recovery by isolated accepted values can coexist with additive stability on an enforced sector. It is not a general focus classification, nor a proof about all exponential foci.

Next C5.14: investigate whether the new focus F_d^+ has full tight MLL completeness, or merely removes the particular D* par D collapse. In particular, can the exact-focus palette/interval tests be encoded into tight atoms using the stable sector without destroying the separating tests? Alternatively find another tight-uniform non-net counterexample at F_d^+. Preserve the exponential-focus existence question as a separate open branch; do not conflate the change of focus with solving it. The objective is intrinsic logical discrimination in CIT, with existing logic used as calibration, not HoTT reconstruction.

Hand proofs, no independent review, Lean certification, new experiment, literature priority claim, or main/manuscript edits.
