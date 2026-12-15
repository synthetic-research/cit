# C5.7 — Replication by observation amplification

Hand proofs, not independently reviewed or Lean certified. Paper III baseline 56d58fe9: s2-interfaces (configuration product, series at one, X1-X3), s3-observation (polars, transfer), s5-proofs (Cappings/lem:stars), s2-interfaces dimension/cover example. Follows C5.6 bcbec3b37be48a36d59fdc5462d0bf2911aeaccb and C5.5 84122cc4fb34cc367d8a51085acb0669cf90ce3b. No main or manuscript edits. Let q>=2 be an integer, S={q^n:n>=0}, F_q={s e:s in S}, e=[] and 0 the empty series. Unrestricted series at one, not a finite-presentation result.

## 1. Capping evaluation is multiplicative

Fix an atomic point u=a(u)e+u_lit, where every clause of u_lit is a single literal with no plain term and a(u) is finite nonnegative. On the opposite interface take the algebra of plain-free series with coefficientwise addition and convolution using configuration product (concatenate renamed-apart copies). The product unit is e. Define R_u(P) by P o u_lit=R_u(P)e. Since u_lit consists of unary caps, Cappings expresses this as a sum over individual P clauses and choices of caps for all their literal positions. All residuals are empty. For a configuration E E' the choices of caps form the Cartesian product of the choices for E and E': their variables are renamed apart and the cap instances are independent, so solvability splits. The capping lemma has no automorphism correction for these stars. The empty configuration has response 1 even if u_lit=0. Consequently R_u preserves sums (including arbitrary nonnegative sums), multiplication and the unit, by nonnegative distributivity with 0*infinity=0. This is a homomorphism of the configuration convolution algebra to nonnegative extended reals. It is NOT a multiplicativity claim for categorical composition or general multi-literal u. By independent parts, P o u=(a(u)+R_u(P))e.

## 2. Observable-offset hypothesis and amplification theorem

Let G be a nonempty family of points of the above unary plain-free form, and A be its tight closure at F_q, U=cl(G), X=pol(G). Assume X nonempty. Suppose there are a finite c>=0 and a plain-free series H on the opposite interface with no literal-free clauses, such that
   a(u)=c+R_u(H) for every u in G.
H need not be a test, unary, finite-support or finite-weight; its responses on G are finite by the equality. This is a positive capping-observable offset hypothesis. It includes affine nonnegative functions of unary weights, and also nonlinear nonnegative capping series H. It is an assumption on generators, NOT inferred from the uniqueness lemma of C5.6.

Choose any x in X. Its literal-free part is b e, b finite nonnegative, since G nonempty and F_q rejects other scalar clauses. Delete its plain-bearing clauses: since u in G has no plain terms, any successful capping of a plain-bearing clause would contribute a nonempty residual and violate acceptance. Hence deletion changes no outcome against G and the resulting x=b e+K is still in X. K is plain-free and literal-bearing.

Put p=c+b, M=H+K, alpha=2 log q (>1), Q=exp(alpha p)=q^(2p). For u in G write s(u)=a(u)+R_u(x) in S. Then p+R_u(M)=s(u).

Define the amplified series
   T(x)=(Q-c)e + (Q alpha-1)H + Q alpha K
        + Q sum_{j>=2} (alpha^j/j!) M^j .
This is a genuine nonnegative series: Q>=1+p, Q-c>=b+1, Q alpha-1>0. The expression avoids any subtraction of series or infinity-infinity. Products are configuration convolution, not categorical composition; e is their unit. Equivalently one can formally think of it as exp(alpha(c e+H+x))-(c e+H), but only the displayed positive formula is used.

By the capping algebra, for every u in G:
   a(u)+R_u(T(x))
   = Q exp(alpha R_u(M)) = exp(alpha s(u)) = q^(2s(u)).
Here s(u)=q^n is a positive integer, so 2s(u) is a nonnegative integer and the result lies in S. All terms evaluate finitely since R_u(M)=s(u)-p finite. Thus T(x) in X. It is plain-free. Its scalar offset Q-c is at least b+1, so repeating T gives unbounded offsets (starting from ANY test, without assuming unbounded offsets beforehand).

Each T(x) is replication-rich in the sense of C5.6: every literal-bearing positive clause C arises from a finite product of positive clauses of M (degree 1 via H or K, or j>=2); C^N arises from repeating that product N times, which has a strictly positive coefficient in the displayed series. A positive sum has at least one positive summand even for arbitrary index sets. No finiteness assumption on support is needed. The coefficients need not equal powers of the original coefficients.

THEOREM (amplification). Every nonempty unary plain-free generator family with nonempty F_q polar and a positive capping-observable offset as above has in its polar a family of replication-rich tests with unbounded scalar offsets.

In particular if every individual point of U=cl(G) has bounded clause arity (pointwise, no common bound necessary), then Hom(A*,A) is empty. Apply C5.6 replication theorem with T=A*, W=A: the unbounded test offsets required for W and the replication-rich unbounded point family of T are both supplied by amplification. Alternatively every map's images of that family have a fixed literal-bearing part (C5.6 replication lemma), a unique possible offset (C5.6 offset-fiber lemma) and unbounded required offsets (independent parts), contradiction. By the dual-map necessary condition of C5.5, every D(A,B) is degenerate at F_q. No claim that the bounded-arity hypothesis on closure follows from unary generation alone.

## 3. A criterion to verify unary closure on arbitrary ground tags

Assume additionally that G uses only single ground literals L_t, t in some set J of distinct ground terms, with no other literal-bearing configurations. Suppose the union of its positive unary supports is exactly J. Assume H and one plain-free test x=b e+K as above satisfy: for each t in J, the complementary single ground literal C_t has strictly positive weight in M=H+K. No uniform lower bound and no finite J required.

Then every point in U has only ground unary literals at tags in J and no plain terms, plus a pure finite scalar offset.

Proof:
(a) A point r in U passes T(x), so its scalar part is pure finite. If a literal-bearing clause E of r has a ground instance of its argument tuple with at least one term outside J, append nil as a plain term to the complementary ground clause with that tuple. This clause is invisible to every generator by capping, so it may be added to T(x) without changing its membership in X. One instance of E linked to the complementary clause gives a positive plain residual, contradiction. In particular any ground argument outside J is excluded. If J is not the entire ground term algebra this also excludes clauses admitting such an outside-J ground instance, but NOT necessarily all nonground clauses.
(b) To exclude plain terms and higher arity even for nonground E with a ground instance wholly in J, choose that ground instance with k literals. For each term in the tuple the corresponding C_t is in M. Their product C has positive weight in the degree k term of T(x) (k=1 also has positive weight by the coefficient formula). Iterate amplification. The scalar coefficient tends to infinity; every original positive clause of M remains positive in the literal part and eventually its weight grows without bound since the degree-one multiplier of K is Q alpha, and H keeps a positive multiplier. Consequently the coefficient of each fixed such product C becomes arbitrarily large along the iterates. More explicitly after the first step it is positive, and each further iteration has degree-one multiplier Q alpha>1, with Q growing without bound. If E contains a plain term, one E-C interaction produces a nonempty residual. If E has k>=2 literals, take a test iterate with w(E)w(C)>=1. The d-fold connected covers of the E-C pair (match one position identically, a second cyclically, other positions identically) have solvable equations using the chosen ground substitution in every copy of E; variables of distinct instances are renamed apart. The automorphism group order is at most d by free action on instances of E. They give at least 1/d each, hence infinite outcome. Thus every E has exactly one literal and no plain terms. Every finite clause has some ground instance; either (a) or (b) applies. This proves unary closure, regardless of whether J is the entire ground term algebra. It only proves that all ground instances of remaining unary arguments belong to J, not that those arguments themselves are ground.
(c) If J is finite, every argument with a variable has infinitely many distinct ground instances (substitute arbitrary ground terms in that variable). Therefore (a) excludes all nonground arguments as well. The same conclusion holds for any J containing no full set of ground instances of a nonground term.

Correction to the opening statement of this section: for arbitrary infinite J the conclusion is plain-free unary closure, with all ground instances of each argument in J; literal arguments are necessarily ground only under (c). This is all that is needed for the amplification/no-map theorem.

Hence the no-map theorem applies automatically to this class of ground-unary generators, without a separate bounded-arity assumption. The support coverage by H+K is a real hypothesis; it is not known to follow from arbitrary nondegeneracy.

## 4. Explicit exact multivariate coupled types

Let J={t_1,...,t_d} be a finite nonempty collection of distinct ground terms. For arbitrary c>=0 it is not automatic that the following generators have tests; here take c=0. For n=(n_1,...,n_d) in N_0^d put
  u_n=(sum_i n_i)e+sum_i n_i L_i,  L_i=[a+(t_i)].
H=sum_i C_i, C_i=[a-(t_i)] gives the observable offset. For p=q^m sufficiently large, and k_i positive integers, define
  x_(p,k)=p e+sum_i (p log(q) k_i-1) C_i
        + p sum_{j>=2} (log(q)^j/j!) (sum_i k_i C_i)^j .
All coefficients nonnegative, unary coefficients strictly positive if p log q>1. Against generators, outcome p q^(sum_i k_i n_i)e, accepted. Thus the polar nonempty and has unbounded scalar offsets, and H+K covers all tags.

By section 3, closure points have form r=a e+sum_i h_i L_i, finite a,h_i>=0 (any test with positive unary weights bounds each h_i). Passing x_(p,k) for every sufficiently large p=q^m gives
  p q^(sum_i k_i h_i) + a-sum_i h_i in S.
Dividing by p and letting m grow, discreteness of integer powers q^j, j in Z, near a positive finite limit forces a=sum_i h_i and sum_i k_i h_i integer for each vector k of positive integers. Take k all ones and then increment one coordinate: subtracting the two integers gives h_i integer for each i. Thus U={u_n:n in N_0^d} exactly. The converse is immediate since these are the generators. This extends the one-tag example C5.5 to a genuinely multi-coordinate coupled lattice; all unary weights participate in one scalar offset. The dual tests include arbitrarily high-degree mixed ground configurations. No map A*->A, hence no pair of binary operations as required by C5.6, for any finite d.

## 5. What remains open

The construction uses the capping semiring homomorphism, not a general copying theorem. It does not show arbitrary tight types admit replication-rich families, that arbitrary scalar offsets are positive capping-observable, or that any atomic type with bounded arity on both sides has this form. The exact existence problem from C5.6 (mutual dual reachability plus binary operation) remains open at F_q. New obstruction: a successful candidate cannot have a unary plain-free generator family with observable offset and pointwise bounded-arity closure, including the covered ground-tag subclass above. The next useful test is a type with scalar offsets NOT positively capping-observable, or one with genuinely multi-literal generators on both sides. One can also investigate necessary conditions for a nondegenerate D-test that follow directly from mixed-input connected interactions rather than any generator normal form.

Hand proofs only; no independent review, Lean certification, experiment or literature priority claim. No main/manuscript edits. Native CIT interaction algebra is the target, not HoTT reconstruction.
