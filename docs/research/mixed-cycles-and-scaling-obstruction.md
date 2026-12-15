# C5.9 — Finite fully mixed cyclic execution and a scaling obstruction

Hand proofs; not independently reviewed or Lean certified. Paper III baseline 56d58fe9: s2-interfaces (accepted interactions, free action, X1-X3, dimension example), s3-observation (polars and stability), s4-types (tight tensor), s6-decide (Growth, Lemma covers). C5.8 aa609f0d1f22e1a0f87479682f151023c213d9f7 and C5.6 bcbec3b37be48a36d59fdc5462d0bf2911aeaccb. The factorial covering-growth fact is ALREADY in Paper III, and used by C4.5/C4.7; not claimed new. See also C4.7 183eed685c58eb6f428226219e839678867bfa21 for the two-ground-binary cycle coefficient. No main/manuscript edits.

Let e=[] and F_q={q^n e:n>=0}, integer q>=2. Write a(u)=u(e), and let nondegenerate tight mean both points and tests nonempty.

## 1. What finite observation actually excludes

Every positive accepted class in an execution with finite pure scalar result has cycle rank at most 1, by the existing Growth theorem: restrict to the finitely many source clauses used in a hypothetical rank>=2 class, apply the cover lower bound (or reduce positive infinite weights to positive finite weights), and use X1 and monotonicity. This does not require (H), bounded support of the original programme, or any assumption on term sharing. A solvable base interaction has solvable port-preserving covers by lifting its unifier to the renamed instances.

For a rank-one positive accepted class Gamma with vertex-weight product w(Gamma), connected d-fold covers are obtained by taking all spanning-tree permutations to be identities and the remaining edge permutation to be a d-cycle. They are complete and solvable; distinct d give distinct sizes. By free action the automorphism group of each cover has order at most d|V_Gamma|. Its class weight is at least w(Gamma)^d/(d|V_Gamma|). Thus a finite observation requires w(Gamma)<1. This is necessary, not sufficient for the whole execution to be finite: different classes may sum to infinity. Trees have no nontrivial connected graph covers. The rank-one argument is the general form of the dimension example in s2-interfaces; no priority claim.

The important question from C5.8 is whether arbitrary growth of fully mixed contributions over independent choices forces some rank>=2 class or a rank-one class above threshold. The next construction refutes that implication for general typed tensors, including when all mixed contributions are genuinely cyclic.

## 2. Explicit counterexample: arbitrary-order mixing through subcritical cycles

Fix k>=2 distinct positive singleton interfaces a_1,...,a_k, and distinct ground terms t_0,t_1,... (e.g. t_0=nil, t_(n+1)=(nil,t_n)). Take independently variable generators, n>=0:
  u_i(n)=n e+[a_i+(t_n)] for i<k,
  u_k(n)=n e+[a_k+(t_n),a_k+(t_n)].
Every offset family is unbounded. For a tuple N=(n_1,...,n_k), set
  s_N=sum_i n_i,
  R_N=q^(1+s_N)-s_N>0,
  w_N=(1-exp(-2 R_N))/4.
Then 0<w_N<1/4. Construct a SINGLE fixed test series z on the union of the k interfaces:
  z=sum_{N in N_0^k} w_N Z_N,
  Z_N=[a_1-(t_(n_1)),...,a_(k-1)-(t_(n_(k-1))),
       a_k-(t_(n_k)),a_k-(t_(n_k))].
No plain terms; each test clause has k+1 literals. Countable support, positive real weights, allowed by the unrestricted Paper III series at one. The exponential formula is mathematical, not floating-point evaluation.

Fix any generator tuple. By completeness and ground unification, each participating z vertex must be an instance of Z_N: all its ports must link to the chosen tags. The scalar clauses survive independently with total s_N e. All other accepted classes have a bipartite core: every z vertex has two ports on a_k, and every instance of the binary u_k clause has two a_k ports. Each z vertex additionally has exactly one unary leaf at each other input interface, forced by completeness. There are no input-input or z-z links (signs are fixed per port). Unary leaves cannot connect two core vertices. Therefore a connected accepted nonscalar-source class is an alternating cycle with d z and d binary input vertices, d>=1, and k-1 unary leaves at each z vertex. Every such graph is solvable by the given ground tags, with empty residual. Cycle rank exactly one. All its source weights except z are one. All nontrivial classes involve all k variable input sources; there are no other nontrivial classes.

The attached leaves are forced at specific positions, so they contribute weight one and do not change the core automorphism groups. The total weighted groupoid coefficient for the alternating cycle with d vertices of each core kind is 4^d/(2d), the same coefficient as C4.7. For d=1 there are exactly two matchings of the two labelled ports, giving 2. For d>=2 label the d vertices of each kind. Choose alternating cyclic orders of the two sets, giving (d!)^2/(2d) undirected alternating cycles (divide by d choices of starting z and 2 orientations). Independently choose which port is used for each of the two adjacent edges at each of the 2d vertices, giving 4^d assignments. Divide the labelled count by (d!)^2, by orbit-stabilizer, to obtain the sum of 1/|Aut| over unlabelled classes. This accounts for fixed port positions, even when the two ground literal expressions coincide. The argument includes d=2, a four-cycle.

It follows that the total fully mixed scalar weight is
  H_N=sum_{d>=1} (4w_N)^d/(2d)
      = -(1/2) log(1-4w_N)=R_N.
The series converges at EVERY N, since 4w_N<1, and H_N is unbounded. Hence
  z o (sum_i u_i(n_i))=(s_N+R_N)e=q^(1+s_N)e in F_q.
No divergence, and every nontrivial accepted class is both fully mixed and cyclic. The critical point 1/4 is approached but never attained; the gap is exp(-2R_N)/4. Individual class product w_N^d<1, while the multiplicity of classes produces the large response.

Tight version: set U_i=cl_Fq({u_i(n):n>=0}) and let T_i=[U_i,U_i]. Stability (iterated over the disjoint interfaces) implies z is a test of the tight tensor T_1 tensor ... tensor T_k, because it passes every generator sum. The tensor has points. Each T_i has nonempty polar by partially executing z against fixed generators of all other factors (and applying transfer), and unbounded point offsets. The exact descriptions of the U_i are not needed. The claims that all nontrivial interactions are unicyclic and fully mixed, and the formula for H_N, are for the specified generator tuples; we do NOT claim identical graph structure for arbitrary closure points. The theorem nevertheless gives a genuine nondegenerate tight tensor with a single test and unbounded mixed cyclic contribution on a Cartesian subfamily of typed points.

Crucial limit: these T_i are arbitrary independently chosen tight factors, NOT known to satisfy T_2=T_1*, T_4=T_3*, or the C5.6 mutual binary operations. In fact the first k-1 types are instances of the independently tagged unary generator class of C5.4, which cannot occur as an atom in a nondegenerate D(A,B). Thus this is NOT a counterexample to general tight collapse. It disproves a possible intermediate implication: unbounded fully mixed cyclic contribution, even at arbitrary order and under exact exponential observation on a tight tensor, does not by itself force divergence at some input. The remaining argument must use duality/iteration beyond C5.8.

## 3. A restricted new no-go theorem: finite-support integer rays

First, even without finite support: let z accept all tuples (n u_1,...,n u_k) for integers n>=1, with fixed z, and let P_n be their finite pure accepted scalar. Every nontrivial accepted class uses at least one input instance (the test has one sign per port and inputs have complementary fixed signs, all input interfaces disjoint). Its positive support is unchanged by n>=1. If a cyclic class is present at n=1, its vertex-weight product at n is n^j times the original product, with j>=1 the number of input instances. Rank>=2 is already impossible; rank one reaches w>=1 for sufficiently large n, contradicting section 1. So every positive nontrivial class is a tree. This is an exact necessary condition, not sufficient for finiteness.

THEOREM (finite-support ray obstruction). Suppose z and all fixed u_i are finite-support series with finite coefficients, on the disjoint typed interfaces above. Suppose sum_i a(u_i)>0. Then z cannot accept every simultaneously scaled tuple (n u_1,...,n u_k) at F_q for all integers n>=1.

Proof. Assume it does. Use fixed source-labelled indices and let delta be the minimum of 1 and all strictly positive source weights at n=1; delta>0. Let D be the maximum number of literals in any positive input clause, finite. A nontrivial accepted class has j>=1 input instances and l test instances. Every test instance in it has at least one link to an input; all links join a test and an input, and input positions are disjoint in the links. Thus l<=D j, total vertex number v<= (D+1)j. Free action bounds its automorphism group by v. At scaling n its weight divided by automorphism order is at least
   delta^v n^j/v >= (delta^(D+1) n)^j/((D+1)j).
If j is unbounded among positive classes at n=1, choose integer n>delta^(-D-1); the lower bound diverges along those classes, contradicting the finite execution at that single n. Therefore j is bounded. Then v is bounded, and the finite source alphabet and finite clause arities give only finitely many classes (the links are finite matchings on finitely many positions; unification does not create extra classes). The scalar singleton contributions are also finite in number. Nonempty-residual classes cannot have positive weights by acceptance at n=1. Consequently P_n=P(n) is a finite polynomial in n with nonnegative coefficients. Its coefficient of n is at least sum_i a(u_i)>0 from independent scalar clauses. Thus P(n+1)>P(n)>0 and P(n+1)/P(n) tends to 1. But two strictly increasing integer powers of q have ratio at least q>1. Contradiction. QED.

The proof needs no (H), no bounded term height, and no a priori bound on the number of connected classes. It derives the bound from integer scalability and positive finite support. It is not a prohibition on arbitrary finite programmes acting on independently varying families: the ray hypothesis is essential.

A parallel version for a point u and a test x both scaled by n, with finite supports and finite weights, is simpler: each positive class of v vertices has weight >=(delta n)^v/v. Finite outcome at one sufficiently large n forces a finite vertex bound; hence P(n) polynomial, again impossible when a(u)+a(x)>0. More generally any positive nontrivial polynomial degree would force the same contradiction. For a candidate from C5.6, an atom with a finite-support compatible pair of positive combined offset cannot have both point and test predicates closed under all positive integer scalar multiplications. In particular both sides cannot be raw-additively closed (raw addition implies all integer multiples). This does NOT rule out typed binary operations m,n: they need not implement raw addition, nor need their iterates give coefficientwise scaled rays. The obstruction applies only to this specified fragment, not general mutual reachability.

## 4. Next target

The original fixed-input divergence question from C5.8 has a negative answer in general; arbitrary-order finite unicyclic mixing is possible and explicit. Global tight collapse at exponential foci remains open because the construction does not satisfy dual compatibility. The scaling theorem rules out natural additive implementations of the required binary operations under the stated finite-support witness hypothesis, but not all typed maps. Next C5.10: exploit the requirement that the SAME tight type and its polar admit binary operations, rather than mixing alone. In particular investigate whether those operations force an actual scalar ray, or a different recurrent support/weight pattern that crosses a cycle threshold. Alternatively try to construct a dual-compatible example by controlling which ground-tagged cycles are present on both sides. Do not assume typed multiplication is raw addition or that unbounded weights along distinct tuples imply any single divergence.

Hand proofs only. No independent review, Lean certification, new experiment, or literature priority claim. Infinite support and real weights in the example are essential features of this construction, not a finite-presentation claim. No main/manuscript edits.
