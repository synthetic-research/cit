# C5.12 — Finite binary generator algebras and the obstruction from polarity

Hand proofs, not independently reviewed or Lean certified. Paper III baseline 56d58fe9: s2-interfaces (configuration product, completeness, X1-X3, wires, free action), s3-observation (polars, transfer, stability), s4-types (tight tensor and map identity), s5-proofs (Cappings), s6-decide (Growth). Follows C5.11 63804bcaa7c370122926441212a981a902423f61, C5.10 9d4111515cc9deb92db7527bbfccb9681eeada60, C5.7 e578875da5901817509def7660cda5ea1e5bd and C5.6 bcbec3b37be48a36d59fdc5462d0bf2911aeaccb. No main/manuscript edits. This is an explicit constructive partial result, not a nondegenerate D(A,B) witness. No new experiment or literature priority claim.

Let q>=2 be an integer, F_q={q^n e:n>=0}, e=[], 0 the zero series. Fix a ground term t, L=[a+(t)], K=[a-(t)], and use disjoint signed port copies under composition. Write h_j=q^j-1, j>=0.

## 1. Mutually compatible generator families

Define
    u_j=h_j e+h_j L,
    x_j=(h_j+1)e+h_j K.
Let G={u_j:j>=0}, H={x_j:j>=0}. Unary capping and independent parts give x_k o u_j=(1+h_j)(1+h_k)e=q^(j+k)e. Thus G and H are mutually orthogonal. Both offset sets are unbounded; for j>=1 their N-defects for every N>=2 equal their nonzero unary parts and vary indefinitely. Their literal-only suprema have infinite response against a fixed nonzero complementary generator (e.g. j=1). Thus the particular families exhibit all the necessary escape properties of C5.11, although they are not asserted to be mutual polars.

## 2. A genuine finite commutative monoid on the point side

Let m on input ports a,b and output c be the sum of four weight-one clauses:
    [a-(y),c+(y)] + [b-(y),c+(y)]
    + [a-(t),b-(t),c+(t)] + [a-(t),b-(t)].
Variables are independent across clause instances. The first two clauses are the ordinary wires, not ground-restricted wires. With unary input generators the nontrivial interactions are cappings of these clauses. Scalar offset and unary output weight each become h_j+h_k+h_j h_k=h_(j+k), so
    m o (u_j+u_k)=u_(j+k).
By transfer and stability m is typed A tensor A -> A for A with point predicate cl(G). This does not depend on the exact characterization in section 4. The zero series u_0 is a typed point and the tensor unit map.

In fact m is commutative and associative as a raw morphism, not merely on these points. Symmetry exchanges a,b. Composing with zero on either input removes every clause with that input port and leaves precisely the other universal wire. For associativity, expand m o (m tensor id) and m o (id tensor m) on three distinct inputs. Each internal occurrence of the inner multiplication output and outer multiplication input is unary on the common executed port, with opposite signs. Thus each nontrivial class on that port is exactly one link between two clause instances, with trivial automorphism; clauses without internal port survive independently. The universal identity wire on the unused input can be removed by the raw identity law, or the same one-link argument. In either bracketing, the resulting output-bearing clauses are the three universal wires for singleton subsets of the three inputs, and one ground mixed clause with those input ports and output t for each subset of size >=2. The scalar-result clauses are one ground cap configuration on precisely each subset of size >=2 (three pairs and one triple). Each has weight one, and there are no other classes or clauses. This proves literal raw equality, including scalar terms. Thus (A,m,0) is a commutative monoid in the tight category.

There is also a finite typed map A->A*: read
    f=e+[a-(t),b-(t)]
as a morphism from the positive input a to the negative output b. Then f o u_j=x_j (with relabeling). Since H subset pol(G) and f sends G into pol(G), transfer gives the typed map A->A*. In particular this f is not asserted to have an inverse.

## 3. A finite binary operation on the designated dual family

On two negative input ports a,b and negative output c, define n0 by:
  scalar coefficient q-2;
  output-only clause [c-(t)] with weight q-1;
  each input-only singleton cap [a+(t)] or [b+(t)] with weight q-1;
  each through-clause [a+(t),c-(t)] or [b+(t),c-(t)] with weight q;
  mixed scalar clause [a+(t),b+(t)] with weight q;
  mixed output clause [a+(t),b+(t),c-(t)] with weight q.
All weights nonnegative, the scalar clause is omitted for q=2. This is a finite raw series. For inputs x_j,x_k, cappings give the scalar coefficient
  (1+h_j)+(1+h_k)+(q-2)+(q-1)(h_j+h_k)+q h_j h_k
  = q(1+h_j)(1+h_k)=q^(j+k+1).
The unary output coefficient is
  (q-1)+q(h_j+h_k)+q h_j h_k=q^(j+k+1)-1.
Thus n0 o (x_j+x_k)=x_(j+k+1).

This exhibits finite raw programmes m and n0 preserving the two mutually orthogonal families. In particular the two independent nonlinear operations do coexist on the selected generators. This is NOT yet a pair of typed binary maps on the tight A and A*, since H need not generate pol(G).

## 4. Exact point closure and explicit failure of dual closure

Let A have U=cl(G), X=pol(G). For each p=q^m, m>=1, and integer d>=1, put
  x_(p,d)=p e+(p d-1)K + p sum_{k=2}^d binom(d,k) K^k.
This is a finite plain-free test of G, since x_(p,d) o u_j=p(1+h_j)^d e=q^(m+dj)e. The case d=1 is the original x_m.

THEOREM. U=G exactly.

Proof. If r in U, its literal-free part must be a pure finite scalar a e. Every positive clause E of r with literals has all arguments literally equal to t. Otherwise choose a ground instance of its argument tuple not all equal to t (the term algebra has infinitely many distinct ground terms); form the complementary ground clause for this tuple with an appended plain nil. Adding it to x_(p,1) preserves the test property on G, since its literals cannot all be capped by u_j's single ground tag. But the one-E/one-poison-clause interaction is complete and solvable, with a positive plain residual, contradiction. If E has all-t literals and a plain term, x_(p,k) contains its complementary k-literal cap, where k is its arity, and the paired interaction produces a plain residual (for k=1 the coefficient p-1>0). Thus all remaining literal-bearing clauses are ground and plain-free.

For any positive E=L^k with k>=2, x_(p,k) contains K^k with weight p. The one-E/one-cap complete class has rank k-1. For k>=3 this gives divergence by Growth(1); for k=2 choose p sufficiently large that r(E)p>=1 and use the rank-one cover threshold of C5.9 (or lower-bound any infinite weight by a positive finite value). Both contradict finite acceptance. Thus r=a e+hL with h finite (passing x_(q,1) bounds h). Passing x_(p,1) gives p(1+h)+(a-h) in {q^n:n>=0} for all p=q^m. Divide by p and use discreteness of integer powers of q near the positive finite limit 1+h. The values eventually equal that limit, forcing a=h and 1+h=q^j, j>=0. Hence r=u_j. Converse by generation. QED.

Now x_(p,2)=p e+(2p-1)K+p K^2 belongs to X. Put two copies of x_(p,2) into n0. The two binary input vertices K^2, one on each input port, and two mixed scalar n0 vertices [a+(t),b+(t)] form a connected complete four-cycle, all equations ground-solvable and residual empty. Its vertex-weight product is p^2 q^2>=1. By C5.9's cycle threshold the scalar part of n0 o (x_(p,2)+x_(p,2)) is infinite. It cannot belong to X because it fails every point of G, including zero. Thus n0 is NOT typed on A*. No numerical approximation is involved.

H is strictly insufficient to generate X: let r=L+L^2 (zero scalar offset). Against x_j it gives (1+h_j)+h_j+h_j^2=(1+h_j)^2=q^(2j), so r in pol(H), but r not in U by the exact theorem (or by divergent interaction with x_(q,2)). If cl(H)=X, pol(H)=pol(X)=U, contradiction. This is a direct witness of the failure to identify a mutually compatible generator pair with a pair of mutually polar predicates.

## 5. Actual finite typed unary dynamics on BOTH sides

Despite the missing dual multiplication, both sides do admit finite typed unary morphisms with unbounded-offset orbits.

Fix u_l with l>=1 and let g_l=m o (id tensor u_l):A->A. It is a finite raw series: executing the one fixed unary generator against m only gives one-link cappings and independent clauses (the other input is unexecuted). By section 2, g_l o u_j=u_(j+l). On the dual side its transpose g_l^*:A*->A* is typed by transfer and duality. It sends x_j to x_(j+l) exactly. To verify, after executing the fixed point of offset and unary weight h_l, the remaining scalar part is h_l, the ground input cap coefficient is h_l, the output-only unary coefficient h_l, and the through part is the universal wire plus a ground wire of coefficient h_l. Pairing with x_j on the output gives scalar h_l+(1+h_j)+h_l h_j=q^(j+l), and input-side unary coefficient h_l+(1+h_l)h_j=q^(j+l)-1. No other connected interactions arise (all executed input clauses unary, through configurations at most one executed literal).

Hence the two sides have simultaneous typed escape dynamics, even finite and coming from a single genuine multiplication. Unbounded scalar offsets, escape from fixed defects, and absence of finite observational envelopes do not by themselves force the dual binary operation. C5.6 needs actual binary maps, not just such orbits.

## 6. Stronger extension obstruction: not merely a problem with the least closure

The preceding example might suggest enlarging the point predicate to exclude x_(p,2) and recover n0. We can rule out this repair while preserving m and the generator pair.

THEOREM. Let T be ANY nondegenerate tight type on this atomic interface with G subset Points(T), H subset Tests(T). If the specific finite raw m of section 2 is typed T tensor T->T, then the tests of T contain an unbounded-offset replication-rich family. Therefore T* tensor T* has no tests, and no typed binary operation T* tensor T*->T* exists (not only n0). In particular any such T cannot appear in a nondegenerate D(T,B). The H hypothesis also follows if f of section 2 is typed T->T*, since f(G)=H.

Proof. Write W=Points(T), Y=Tests(T). For any r in W, its literal-free part is a pure finite scalar a e by H acceptance. Call a positive literal-bearing clause E of r active if all its literal arguments simultaneously unify with t (one substitution on E). Active plain-bearing clauses are impossible by capping against x_1, whose ground unary weight is q-1>0. Inactive clauses may be arbitrary, and we do NOT claim they are absent.

Suppose an active E has arity k>=2 and weight w>0. For arbitrary l>=1, g_l is typed T->T since m typed and u_l in W. As described in section 5, g_l includes a ground through-wire of weight h_l. Capping a single E with k instances of this through-wire is connected, solvable, complete on the input and has residual L^k; its automorphism group is trivial by free action on the unique E vertex. Thus r_l=g_l o r has coefficient r_l(L^k)>=w h_l^k. If w=infinity this inequality is interpreted in nonnegative extended reals; in particular choose l with coefficient at least 1. Because r_l is typed, m o (r_l+r_l) is typed. But the programme m plus these two points admits the complete connected interaction with one L^k vertex from each point and k mixed scalar m vertices, each joining one position of each point. Its graph is K_(2,k), rank k-1, weight at least 1. For k>=3 Growth forces divergence irrespective of weights; for k=2 the rank-one threshold gives divergence, reducing positive infinite weights to finite lower bounds if needed. This is an infinite EMPTY scalar contribution in the partial execution on the two inputs: the constructed class and all its covers use only scalar-result clauses and leave empty residual. It survives independently when applying x_0 or any other typed test, contradicting typing. Hence every active literal-bearing clause of r is unary and plain-free.

Let h be the sum of its active unary weights (finite by x_1 acceptance). Against the ground unary H tests only active clauses contribute, so p(1+h)+(a-h) is an accepted power for every p=q^m. The discreteness argument of section 4 proves a=h=q^j-1 for some j>=0. This pins the active signature of every r in W to the original family, even if r contains arbitrary inactive clauses. It uses actual typed iteration of m, not an assumption about support of W.

For each p=q^m sufficiently large (p log q>1) define
    y_p=p e+(p log q-1) K
         + p sum_{k>=2} ((log q)^k/k!) K^k.
These are replication-rich, with unbounded scalar offsets p. In interaction against any r in W, every literal of a participating r clause must unify with the ground term t, because every test port carries t; so only active unary clauses can occur. Cappings give
    y_p o r = [p+a+p(exp((log q) h)-1)-h]e
            = p q^h e,
since a=h=q^j-1 is a nonnegative integer. This is accepted at F_q. All terms finite at each h. Hence every y_p in Y. By C5.10 (or its proof using two triplicable vertices and C5.8), T* tensor T* has no tests. T* has points and tests by nondegeneracy, so any dual binary operation postcomposed with a test would contradict that fact. QED.

This is a robust no-go theorem for a natural finite constructive algebra, not a theorem about all m or all tight types. It also excludes enlarging U while retaining the two mutually orthogonal generator families and the specific point-side multiplication. No assumption that T has finite support, bounded arity, or the same closure as G.

## 7. Limits and next investigation

We constructed genuine finite m, finite f:A->A*, and simultaneous finite typed unary dynamics on both sides; n0 is a finite raw binary operation on the designated dual family but fails full tight typing, with an explicit rank-one divergence witness. More generally the extension theorem excludes ANY dual binary operation if one retains the chosen finite m and generator pair. Thus the next attempt must change the point-side multiplication itself (or the offset/observation signatures), not merely choose another n0 or enlarge A. The proof uses a mixed scalar clause and a mixed through-clause of m to amplify active binary weights and make covers divergent. Neither clause is logically required in a general typed multiplication, and we have not proved that arbitrary binary operations contain an equivalent mechanism.

Next C5.13: try a multiplication that never has a mixed scalar-result clause (all scalar growth is by independent input offsets), encodes index growth by ground-term movement, and examine whether any choice can escape independent-cap flexibility on the dual side. Alternatively find an invariant that forces an effective mixed scalar clause and a growth-amplifying through path in every pair of dual-compatible binary operations. The exact existence problem from C5.6 and global tight uniformity remain open. Hand proofs, no independent review, Lean certification, new experiment or literature priority claim. No main/manuscript edits. Native CIT, not HoTT reconstruction.
