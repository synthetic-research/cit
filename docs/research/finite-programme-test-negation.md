# C4.4 — Finite unit-weight defining programmes and infinite dual test bases

Status: hand proof and executed finite construction checks, seed710. No independent review, Lean certification or priority claim. No main/manuscript edits. Extends [C4.3](finite-test-negation.md) at bfcd31df17883d5a933aec7c65cf851cb4d23771. Pinned native definitions: Part III 977e7271 interfaces.tex (series at one, connected complete accepted interactions, groupoid weights, position-preserving isomorphisms, independent tensor execution), constructions.tex (tight negation), types pilot 50961264 observation.tex (five foci). Work in the full raw Prog, not a restriction of the point/test universe. The finite defining programmes below have exclusively unit coefficients; proposed finite bases may consist of arbitrary legal extended series. Shift graphs are classical (Erdos–Hajnal): see https://mathworld.wolfram.com/ShiftGraph.html and https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/226/2/88526/en . The colouring bound is proved directly here; no novelty claim about shift graphs.

## 1. Theorem

For EACH of the five native foci there is a tight one-port type A defined by a SINGLE finite programme of at most TWO unit-weight clauses, with no finite test basis for A^perp. Moreover a unit-free formula X^perp tensor Y lacks finite tests even though both original atoms are singly defined by such finite unit-weight programmes. This closes the finite-support/finite-weight defining-test restriction left open in C4.3. It does not settle preservation under tensor alone on positive finitely test-based atoms, or closure starting from two-sided finitely generated atoms.

## 2. One finite shift clause

Choose distinct ground terms c_i (c_0=nil,c_(i+1)=(nil,c_i)), let g_ij=(c_i,c_j) for i<j, and use one positive port a. Write p_ij=[a+(g_ij)], d_ij=[a-(g_ij)]. Let b=[a-((x,y)),a-((y,z))] with x,y,z distinct variables; b' adds one plain nil marker. Test b simultaneously accepts g_ij at its first position and g_kl at its second exactly if j=k. In particular it cannot accept two copies of g_ij when i<j. This realizes the shift adjacency (i,j) -- (j,k) for i<j<k.

Define t and probes as follows (all coefficients of t one):
 F_fin: t=b; x_(ij,lambda)=lambda d_ij.
 F_GoI: t=[]+b; x_(ij,lambda)=[]+lambda d_ij.
 F_1,F_[]: t=[]+b; x_ij=[]+d_ij.
 F_set: t=[]+b'; x_ij=[]+[a-(g_ij),nil].
 Here lambda>0 is finite. Put U={t}^perp, X=U^perp, A=(R,U,X). Zero and every p_ij pass t because copies of one unary point cannot supply both required arguments of b. More generally a point whose only literal-bearing clauses have all arguments g_ij, with arbitrary arities and weights and no scalar part, passes t. Indeed each b instance would require its two incident point arguments to share the middle coordinate, which is impossible even when both attach to one multiport point instance.

At the exact and support foci p_ij fails its own probe. At finiteness and GoI, infinity*p_ij lies in U and fails EVERY lambda>0 probe (infinite augmentation or infinite empty coefficient). If finite coefficients on the separating points are desired, use the infinite series sum_(r>=1) r!*[a+(g_ij) repeated r times]. All its coefficients finite and it passes t for the same structural reason; against a probe the sum of star weights is sum r! lambda^r=infinity. Thus every specified probe is outside X. Probe and defining test are finite-support, unit-weight t and finite-weight probes even in these cases. Do not claim this proves the analogous result if the point universe is restricted to finite-support finite-weight programmes.

## 3. Arbitrary u in U and star measurements

The scalar-only subseries s_u obeys the same restrictions as C4.3 by the scalar contribution to the passing t outcome:
 F_fin aug(s_u) finite; F_GoI s_u([]) finite; F_1/F_[] s_u=0; F_set supported on [].
 Hence s_u plus the appropriate probe baseline passes.

For a coordinate ij and r>=1 define A_r(ij,u) as the sum of weights of all point clauses of u having exactly r positive literals and whose arguments can simultaneously unify with g_ij. For GoI include only plain-free clauses. These extended sums range over configurations (not over ground substitutions). Against the unary probe, each accepted nonscalar interaction is a star with one such centre and r probe leaves. There is exactly ONE class for each qualifying centre, because leaf instances have one port and all centre positions fixed. Its automorphism group trivial; weight = centre weight times lambda^r. Thus for fin/GoI the added selected reading is EXACTLY sum_(r>=1) A_r lambda^r. For GoI it adds to 1+s_u([]), positive finite. For exact/support failure of the probe is equivalent to existence of a positive homogeneous centre (any plain items allowed), by positive mass or plain marker and the scalar restriction.

## 4. Gluing adjacent coordinates with unit weights

Let ij,jk be adjacent (i<j<k). Suppose D is a positive homogeneous centre at jk, arity s>=1 (plain-free at GoI), coefficient v>0. For each r>=1 choose an ORDERED s-tuple (D_1,...,D_s) of homogeneous centres of arity r at ij, allowing repeated choices. Take fresh instances L_1,...,L_s of those centres and R_1,...,R_r of D. Subdivide K_(s,r) by fresh instances b_(l,h) of the SINGLE clause b (or b' for support). Link literal position h of L_l to the FIRST port of b_(l,h), and literal position l of R_h to its SECOND port. Here positions are numbered within the ordered list of literal occurrences of a fixed representative, regardless of any plain items. All links disjoint and complete, connected, solvable: independently copy the homogeneous substitutions on point instances, and on b assign x=c_i,y=c_j,z=c_k. In GoI there are no plain items anywhere; at support every b' retains a plain marker.

The canonical layout has TRIVIAL automorphism group, and different ordered tuples of source indices give different interaction classes. Explanation: any isomorphism must preserve first/second positions of b and thus the left/right classes of point instances, even if the same source configuration occurs on both sides. It preserves literal positions of each point. For the fixed layout, the left index l equals the literal ordinal used at EVERY right neighbour; similarly right index h is the ordinal at every left neighbour. Consequently any isomorphism between two such layouts must fix both indices and every intermediate b. Source index preservation now forces identical ordered centre tuples. This relies on native position-preserving isomorphisms, as specified in pinned interfaces.tex, not on quotienting away the ordering of ports under automorphisms. Distinct r give distinct numbers rs of test instances for fixed s.

For fin/GoI sum the weights over JUST this subset of accepted classes for a fixed r. Nonnegativity and distributivity of extended sums give the lower bound on total selected reading M of t against u:
 M >= v0^r * A_r(ij,u)^s,
 where v0=min(v,1)>0 finite. No factorial loss, because of the rigid layout. This holds with arbitrary support and infinity coefficients (zero coefficients discarded, use 0*infty=0). M is finite by u∈U. In particular A_r<=M^(1/s) v0^(-r/s) for all r. Thus the star measurement sum A_r lambda^r converges at every 0<lambda<v0^(1/s). If M=0 all these A_r vanish. Swapping left/right gives the symmetric statement when a fixed homogeneous centre at ij is given and the arity family at jk varies.

At exact/support foci any pair of positive homogeneous centres at adjacent coordinates already gives ONE forbidden interaction, without weight amplification. At F_1/F_[] extra positive mass violates baseline 1; at F_set nonempty residual violates support. This directly excludes simultaneous detection of adjacent coordinates.

## 5. No finite basis by shift colouring

At exact/support call u a detector of ij iff its probe fails. The previous section proves each detector set is independent in the infinite shift graph.

For fin/GoI call u a HARD detector of ij iff its probe fails for every lambda>0 (equivalently for arbitrarily small positive lambda by monotonicity and the scalar baseline). This means the nonnegative power series sum A_r lambda^r diverges for every positive lambda. Hard detection implies there is a positive homogeneous centre. The preceding bound then implies that no point u∈U can hard-detect two adjacent coordinates: a centre at one gives positive convergence radius at the other. Ordinary detection at a FIXED lambda need not be independent; this is why the varying probe weights are essential for unit-weight defining tests at fin/GoI.

Suppose a finite B⊆U of size k defines X (any purported basis automatically subset U by tightness). For exact/support every probe is outside X, so B must cover all coordinates by its detector sets. For fin/GoI every positive lambda probe is outside X. If no member of B hard-detects a coordinate, for each choose lambda_u>0 at which it passes, and choose the minimum of these finitely many weights (or any positive lambda if B empty). All pass the common probe by monotonicity, contradiction. Thus B's HARD detector sets cover all coordinates.

Choose one covering detector as a colour for each coordinate. This is a proper k-colouring of the shift graph. For indices i in {0,...,n-1}, define S_i to be the set of colours of outgoing arcs (i,j) for i<j<n. If i<j, the colour of (i,j) belongs to S_i and NOT S_j, because it is adjacent to every (j,l) for j<l<n; if j=n-1, S_j empty. Hence all n subsets are distinct, forcing n<=2^k. Choose n=2^k+1. Contradiction. Thus no finite test basis. Quantitative consequence: separating all the probe families on the first n indices requires at least ceil(log2 n) points of U (all lambda>0 required at fin/GoI). No claim of equality for minimum basis cardinality on the entire dual; countable upper bound at fin/GoI not established by the support-restriction argument of C4.3, which used infinite-weight mixed tests.

## 6. Both atomic interpretations can have finite unit-weight definitions

The zero-extension argument of C4.3 can be used more generally here. Take Y to be a relabelled copy C of A on fresh one-port S. It has the SAME finite unit-weight definition, contains zero, and every v in C has harmless scalar-only subseries s_v by section3: adding s_v to any passing scalar preserves the focus. This follows separately for the five foci from finite augmentation, finite empty coefficient, zero scalar, or empty-only support, respectively.

Put B=A^perp with point set X and W=cl({w tensor v:w∈X,v∈C}). For f=id_(R*) tensor 0_S, f^-1(W)=X. Forward since zero∈C. For w outside X select a test y∈U failing it. Then y tensor zero_test_S passes every generator of W by independent execution and harmless scalar contributions, but fails f(w) with unchanged outcome. Pull back any finite test basis along f, contradict section5. Thus X^perp tensor Y (where X now denotes the atom name, not the point-set symbol) is a unit-free multiplicative formula with singly finite-unit-programme-defined atom interpretations but no finite test basis.

## 7. Executed finite checks and scope

Ran /mnt/data/c44/check_shift_test.py in current container, seed710, PYTHONPATH=/mnt/data/d31; independent D31 quotient solver with all roots supplied. 784 ordered shift compatibility comparisons on 28 arcs (8 coordinates), 810 homogeneous checks, 180 complete/disjoint/connected mixed witnesses, 2205 binary test instances. Explicit position-labelled wiring permutation test for arities1..4:1089 permutation checks, only identity preserves wiring for each layout. 16 rational-weight sum identity checks on two source choices; 63 finite shift colouring controls for n=2..64,677040 adjacency comparisons. All completed comparisons agreed. Finite verification does not prove convergence estimates, universal test nonexistence, or priority. Proofs by hand; no independent review or Lean formalization. Script dependency: check_H_frames.py at 4cbe893583dc52e9f61117c8cdce724e5d076146, docs/research. No main/manuscript changes.

Next: tensor closure for TWO-SIDED finitely generated types, or tensor alone on singly test-based positive atoms. This is a different question, not resolved by the present negation counterexample. General H/UH unaffected.
