# Finite presentations and multiplicative closure

Research proof draft, C4.16. Intended for Paper III after independent review. This is a consolidated argument, not a manuscript edit. The native calculus, focus and category are those of Part III at 977e7271efebc8f8e459d84972f76e1eaeb6ff3e (sections interfaces, number, constructions), with all five foci as in types pilot 50961264c06dafa0c87861db46a980c7b78819b6 (section observation). The starting research checkpoint is 4174597b56060254fa644a67384b4d05ce21a141. We assume the interface regime permits two disjoint nonempty singleton interfaces; this is needed for the negative examples. Use the manuscript's polar notation \(E^\circ\) and reserve \(A^\perp\) for linear negation.

## 1. Statement

A tight type \(A=(R,U,X)\) has a *finite presentation on both sides* if there are finite sets \(G\subseteq U\) and \(T\subseteq X\) with
\[
 U=G^{\circ\circ}=T^\circ,\qquad X=T^{\circ\circ}=G^\circ.
\]
The elements of the finite sets are series at one, not necessarily finite programmes. Let \(\mathsf{FG}_{\mathcal F}\) be the full subcategory on these types for a focus \(\mathcal F\).

**Theorem (Finite presentations and multiplicative closure).** Among the five foci
\[
\begin{array}{ll}
\mathcal F_{\rm fin}=\{s:\operatorname{aug}(s)<\infty\},&
\mathcal F_{\rm GoI}=\{s:0<s([])<\infty\},\\
\mathcal F_1=\{s:\operatorname{aug}(s)=1\},&
\mathcal F_{[]}=\{[]\},\\
\mathcal F_{\rm set}=\{\lambda[]:0<\lambda\leq\infty\},&
\end{array}
\]
the class \(\mathsf{FG}_{\mathcal F}\) is closed under tensor exactly at \(\mathcal F_{\rm set}\). There it inherits the ambient \(*\)-autonomous structure. At the other four foci tensor closure fails already for types on distinct nonempty singleton interfaces.

More strongly, at \(\mathcal F_{\rm set}\), if two tight types have defining test sets of sizes \(m,n\), and all four of their point and test predicates are nonempty, their tensor has a defining test set of size at most \(mn+2m+2n\). The factors need not be finitely generated on the point side for this bound. If a point predicate is empty the tensor has a one-test presentation; otherwise, if a test predicate is empty the tensor has an empty test basis.

We use the following native facts. Execution is a sum over connected, nonempty, solvable complete matchings of fresh clause instances; an isomorphism preserves source indices and literal positions. Each summand is the product of instance weights divided by the finite automorphism order. Presentation invariance permits splitting or aggregating source indices. Execution is monotone in the coefficients. The scalar-only clauses contribute independently by addition, not multiplication. A plain item is never removed by execution; on a fully closed interface a nonempty residual exists exactly when an accepted positive-weight interaction contains a plain item. We call a clause with such an item *marked*. The literal-bearing clauses of a point and of its test have opposite fixed signs at every head. Hence their nonscalar complete interactions have both point and test instances, with no links between two point instances or two test instances.

Two results of Part III are used. First, focussed stability gives
\[
 (U+V)^\circ=(G+H)^\circ
 \quad\text{if }U=G^{\circ\circ},\ V=H^{\circ\circ}.
\]
Thus the tensor has finite point generators whenever both factors do, for every focus. The question is preservation of finite test bases. Second, the Growth theorem (1) says that a finite positive-weight programme admitting an accepted interaction of cycle rank at least two has infinite augmentation at one. This implication extends to arbitrary series at one: retain the finitely many positive source clauses in the witness, lower their weights to finite positive numbers, and apply monotonicity. For the GoI reading apply this implication to the plain-free subprogramme, so the divergent contribution is on the empty residual. No hypothesis (H) is required for this implication.

In proofs with ground arguments, all groundings refer to simultaneous substitutions for the arguments of the entire clause, not independent per-literal unification.

## 2. Finiteness and GoI: incompatible criticalities

Throughout this section, “selected” means all interactions for \(\mathcal F_{\rm fin}\) and those with empty residual for \(\mathcal F_{\rm GoI}\). Equivalently, use all clauses in the former case and only plain-free clauses in the latter. Write \(e=0\) at finiteness and \(e=[]\) at GoI.

### 2.1. The factors

Fix a ground term \(c\) and a positive singleton interface \(a\). Put \(g=[a^+(c)]\) and \(U=\{0,g\}^{\circ\circ}\). Let \(d_j\) be the clause of \(j\) copies of \(a^-(c)\). The single test
\[
 D=e+\sum_{j\geq1}j^{-2}d_j
       +\sum_{\substack{d\ {\rm ground}\\d\ne c}}\infty[a^-(d)]
\]
defines \(U\).

Indeed, \(D\) passes \(0,g\). If \(u\) passes \(D\), its selected scalar-only mass is finite. Every positive selected literal-bearing clause must have all arguments literally \(c\). Otherwise choose a simultaneous grounding with some argument different from \(c\), possible for a nonground argument by substituting terms of arbitrarily large height, and close the clause against unary tests, including an infinite-weight outside-coordinate test. This gives an infinite selected contribution.

If such a clause has \(r\geq2\) literals, three copies of it and \(r\) copies of \(d_3\) admit the complete bipartite interaction \(K_{3,r}\), of cycle rank \(2(r-1)\geq2\). The Growth theorem excludes it. The remaining selected literal-bearing clauses are unary. Let \(W\) be their aggregate coefficient. The corresponding star contributions against \(D\) have sum \(\sum_{j\geq1}W^j/j^2\), finite exactly for \(W\leq1\) (the term with \(j=1\) also excludes \(W=\infty\)). Conversely, any \(u\) satisfying these conditions passes every test of \(\{0,g\}^\circ\). Every selected nonscalar interaction has a single test centre and unary point leaves; its weight sum is dominated by that against \(g\). The selected scalar part is finite. At GoI every test of \(\{0,g\}^\circ\) already has positive finite empty scalar coefficient because it passes zero. Hence the conditions suffice at both foci. This proves \(D^\circ=U\).

Let \(A\) have points \(U\) and let \(A'\) be a sign-reversed relabelling on a negative singleton interface \(b\). Put \(B=(A')^\perp\). Both \(A,B\) have finite presentations on both sides. The tensor interface has heads \(a,b\) of positive sign.

### 2.2. Every admissible test has a branching-series description

Let \(x\) be any test of \(A\otimes B\). By stability and staging, \((g+x)_a\) is a point of \(A'\). So is \(x_a=(0+x)_a\). Consider the positive selected clauses of \(x\) whose arguments at both heads can simultaneously match the ground term \(c\). Call these clauses eligible. Only these can participate with points having all their arguments \(c\).

Closing the \(a\)-positions of an eligible clause against copies of \(g\) gives one star, of weight equal to the coefficient of the clause, leaving its \(b\)-positions. For a clause with no \(a\)-positions it gives the isolated clause itself. Since \((g+x)_a\in U'\), the characterization in §2.1 shows that every eligible clause has at most one \(b\)-position. Define \(q_j\) to be the total weight of eligible clauses with one \(b\)-position and \(j\) \(a\)-positions, and \(r_j\) that of eligible clauses with no \(b\)-positions and \(j\geq1\) \(a\)-positions. In particular
\[
 \sum_{j\geq0}q_j\leq1,\qquad \sum_{j\geq1}r_j<\infty.
\]
The selected scalar-only part of \(x\) is finite as well. These assertions follow by nonnegative summation of the star contributions; the residual \(b\)-argument of an eligible clause need not be presumed ground before the partial execution. Membership in \(U'\) supplies the relevant arity and weight restrictions.

In an interaction with a point having only ground arguments \(c\), each eligible test vertex can be replaced by the clause of the same literal multiplicities grounded at \(c\). All equations of such a matching are soluble, since fresh test instances have independent variables. No multiplicity of substitutions is counted. Erasing plain items for the augmentation reading and then aggregating grounded variants by presentation invariance gives the aggregate weights \(q_j,r_j\). At GoI the erased variants are not used: only plain-free clauses contribute to the selected reading. This reduction is valid for arbitrary test supports.

### 2.3. Connected trees and directed cycles

For \(k\geq2\) let
\[
 u_k=e+[a^+(c),\underbrace{b^+(c),\ldots,b^+(c)}_{k}].
\]
Orient \(b\)-links from point to test and \(a\)-links from test to point. Each point vertex has indegree one and outdegree \(k\); a \(q_j\)-vertex has indegree one and outdegree \(j\); an \(r_j\)-vertex has indegree zero and outdegree \(j\). In a finite connected complete interaction the number of edges is the number of vertices minus the number of indegree-zero vertices. Connectedness therefore gives at most one such vertex. With one, the component is an outward rooted tree. With none, repeatedly following predecessors gives a directed cycle, necessarily unique by the edge count, with outward trees attached. This includes the directed cycle of two parallel links.

Put \(F(s)=\sum_{j\geq0}q_js^j\), so \(F(1)\leq1\). The total mass \(t\) of finite planted point trees (with their incoming \(a\)-position left for attachment) is the least nonnegative fixed point of
\[
 H(s)=F(s)^k.
\]
Indeed the \(k\) outgoing positions independently receive \(q_j\)-roots with \(j\) ordered planted point trees. Rooted position-preserving isomorphisms are trivial: fixing the root fixes every vertex along the links. Iterating \(H\) from zero sums trees of bounded depth, and nonnegative convergence yields \(t=H(t)\), \(0\leq t\leq1\), and leastness. Tree components with an \(r_j\)-root contribute \(\sum_{j\geq1}r_jt^j\), which is finite.

On a cycle, a point vertex chooses one of its \(k\) outgoing positions for the next cycle vertex and attaches finite trees to the others, contributing \(kF(t)^{k-1}\). The cycle test vertex chooses one of its \(j\) outgoing positions for the next point, contributing \(F'(t)\). Thus the mass of one decorated cycle pair is
\[
 L=kF(t)^{k-1}F'(t).
\]
For \(t=0\), use \(F'(0)=q_1\); this formula includes the vanishing decorations. For \(t=1\) use the nonnegative left derivative, possibly infinite. A cycle with \(n\) point vertices admits \(n\) choices of a distinguished point vertex; its directed orientation fixes the traversal. Marking a point kills every automorphism. The sum of the unmarked groupoid weights is therefore the marked sum divided by \(n\) (the action on markings is free), and the cycle contribution is \(\sum_{n\geq1}L^n/n\). There is no additional reversal factor. We obtain
\[
 \sum_{j\geq1}r_jt^j+\sum_{n\geq1}\frac{L^n}{n}
\]
for the selected nonscalar mass. These are nonnegative sums over finite configurations of trees and cycles; the factorization and aggregation require no analytic extension beyond \([0,1]\).

### 2.4. Criticality

We claim that \(u_k\) fails \(x\) if and only if
\[
 F(1)=1,\qquad \sum_{j\geq0}jq_j=1/k.                 \tag{1}
\]
If \(q_0=0\), then \(t=0\) and \(L=0\) because \(k\geq2\). Otherwise \(t>0\). When \(t<1\), \(H\) is differentiable there; convexity and the secant from \((t,t)\) to \((1,H(1))\) give \(H'(t)<1\) if \(H(1)<1\). If \(H(1)=1\) and \(F\) is nonconstant, \(H\) is strictly convex on \((0,1)\), since \(k\geq2\), \(F>0\) and \(F'>0\) there. The same strict inequality follows. The constant case has derivative zero.

If \(t=1\), then \(F(1)=1\). A left derivative \(H'(1)>1\), including infinity, would imply \(H(s)<s\) for some \(s<1\), contradicting leastness of \(t\) by iteration from zero. Conversely, when \(F(1)=1\) and \(H'(1)\leq1\), convexity and strict convexity in the nonconstant case give \(H(s)>s\) for \(0<s<1\). Also \(q_0>0\): otherwise \(F'(1)\geq F(1)=1\), contradicting \(H'(1)\leq1\). The constant case \(F=1\) is immediate. Thus the least fixed point is one. The cycle sum diverges precisely when \(H'(1)=1\), where it is harmonic. Since \(H'(1)=k\sum_j jq_j\), (1) follows. At finiteness all other contributions are finite; at GoI the same is true for selected contributions, and \(u_k\) contains the positive baseline \([]\). Hence there is no extra failure by zero measurement.

For each \(k\geq2\), the finite test
\[
 x_k=e+(1-1/k)[b^-(c)]+(1/k)[b^-(c),a^-(c)]
\]
is admissible. Closing \(0\) or \(g\) on \(a\) gives a point of \(A'\) by §2.1, and stability extends these checks to \(U\). Its \(F(s)=1-1/k+s/k\) satisfies (1), so \(u_k\) is not a tensor point. On the other hand, (1) shows that every admissible test fails at most one \(u_k\). A finite test family in the tensor polar misses some \(u_k\). Since any defining family must lie in that polar, no finite defining family exists. This proves the negative cases for the convergence foci.

## 3. Support: finite bases from count cones

Work now at \(\mathcal F_{\rm set}\).

### 3.1. Ground count cones

For an interface \(R\), let the coordinates be pairs of a head of \(R\) and a ground term, identifying the test sign with the dual point sign. For a series \(p\), take the nonzero literal-count vectors of all simultaneous groundings of its positive literal-bearing clauses. Define \(C(p)\) to be their rational nonnegative conic hull (including zero). Define \(D(p)\) to be the subset admitting a finite conic expression using a vector of a marked clause with positive coefficient. No topological closure is taken. The vectors have finite support; the coordinate set need not be finite or countable. These sets satisfy
\[
 C(p)+C(p)\subseteq C(p),\qquad
 D(p)+C(p)\subseteq D(p),\qquad
 0\notin D(p).
\]
Both are closed under positive rational scaling.

**Balancing lemma.** For a point \(p\) and test \(x\), a positive accepted nonscalar interaction exists exactly if \(C(p)\cap C(x)\) contains a nonzero vector. Such an interaction with nonempty residual exists exactly if
\[
 D(p)\cap C(x)\ne\varnothing
 \quad\text{or}\quad
 C(p)\cap D(x)\ne\varnothing.
\]

To prove the forward directions, ground a unifier of the finite matching by further substituting ground terms for remaining variables. The equal count totals and marker, if present, give the required common vector. Conversely clear the denominators of the finite rational expressions on both sides, take the resulting integer numbers of fresh instances, and match by coordinate bijections. Their groundings unify all links. Every connected component is accepted, and a component containing a marked instance gives a nonempty residual. Every component has positive weight. This proves the lemma, including arbitrary extended coefficients.

### 3.2. The tests and their admissibility

Let \(A=(R,U,X), B=(S,V,Y)\) be tight types with defining families \(x_1,\ldots,x_m\) and \(y_1,\ldots,y_n\) on disjoint interfaces. If either point predicate is empty, the tensor point predicate is empty: its test predicate is all tests, including the impossible positive scalar \([\mathrm{nil}]\), which itself defines the empty predicate. If both point predicates are nonempty but one test predicate is empty, that factor contains every point, including the impossible scalar; the tensor test predicate is empty and its empty basis suffices. In the remaining case all predicates are nonempty and \(m,n\geq1\).

Every scalar-only part of a point or a test in either type is supported on \([]\): otherwise no orthogonal counterpart exists. Its coefficient may be zero or infinite. Write
\[
 C_i=C(x_i),\ D_i=D(x_i),\ E_j=C(y_j),\ K_j=D(y_j).
\]
A ground count on the tensor interface is a pair \((a,b)\). A lift is a test consisting of the baseline \([]\) plus one ground clause of unit weight for every integral vector pair of the indicated region (with each clause of finite support), plain-free except where specified. Use the following lifts:
* For each \(i\), a marked lift with \(a\in D_i\), \(b\) unrestricted.
* For each \(j\), a marked lift with \(b\in K_j\), \(a\) unrestricted.
* For each \(i,j\), a plain-free lift with \((a,b)\in(C_i\times E_j)\setminus\{(0,0)\}\).

Marked centres carry a single plain \(\mathrm{nil}\). All regions are closed under nonempty finite sums, and contain only nonzero pairs.

Each lift passes \(U+V\). Its baseline supplies positive empty output. A nonscalar interaction with a marked left lift has its nonzero left count in \(C(u)\cap D_i\), contradicting \(u\perp x_i\) by the balancing lemma. The right case is symmetric. For a plain-free lift, an offending marker must come from a point clause of one factor. Its nonzero count projection belongs to \(D(u)\cap C_i\) or \(D(v)\cap E_j\), again impossible. This argument also covers zero projections on the unmarked side.

Include, in addition, the \(m+n\) local tests \(x_i\) and \(y_j\) separately extended to the combined interface. Each is admissible: the other factor adds only a harmless empty scalar coefficient, since its literal-bearing clauses cannot close without corresponding test literals. The family has at most \(mn+2m+2n\) members.

### 3.3. Positivity and legal backgrounds

Suppose \(w\) passes this family. Let \(s\) be its scalar-only subseries and \(w_R,w_S\) its pure-left and pure-right literal-bearing subseries. The local tests imply that \(s\) is empty-supported and
\[
 s+w_R\in U,\qquad s+w_S\in V.
\]
Indeed no mixed clause can close against a local test. Against any admissible tensor test \(x\), if \(s\ne0\), it already provides positive empty output. If \(s=0\), \(w_R+w_S\) is a generator in \(U+V\), contained coefficientwise in \(w\), so monotonicity supplies positive empty output. Thus it remains only to exclude nonempty residuals.

Deleting plain items from literal-bearing clauses and aggregating the resulting configurations preserves support orthogonality: every positive empty interaction persists; any newly counted matching is the image of an original matching with the same literal equations, and a remaining nonempty residual implies an original nonempty residual. Presentation invariance justifies the aggregation. Adding a scalar supported on \([]\) also preserves support orthogonality.

We may therefore use the legal unmarked backgrounds
\[
 u_0=s+\operatorname{unmark}(w_R),\qquad
 v_0=s+\operatorname{unmark}(w_S).
\]
Each positive literal-bearing background clause comes from an actual positive clause of \(w\) with the same literal arguments. Groundings extend to the extra plain-only variables if necessary.

For an integral nonzero count \(a\) on \(R\), let \(P_a\) be the single unmarked ground centre of weight one and count \(a\), and \(P_a^M\) its marked counterpart. Put \(P_0=0\); there is no marked version of this zero projection.

**Extension lemma.** If \(u_0+P_a\notin U\), there exist \(i\) and \(c\in C(u_0)\) with \(a+c\in D_i\). If \(u_0+P_a\in U\) but \(u_0+P_a^M\notin U\), there exist \(i\) and \(c\in C(u_0)\) with \(a+c\in C_i\).

In either case positivity is inherited from \(u_0\). In the first, a failure must be a nonempty residual from a test marker, so the balancing lemma gives a common vector \(\alpha a+c_0\in D_i\) with \(c_0\in C(u_0)\), \(\alpha\geq0\) rational. If \(\alpha=0\), \(u_0\) would already fail \(x_i\); hence divide by \(\alpha>0\). In the second, the ordinary cone is unchanged by marking \(P_a\), so a new failure cannot come from a test marker alone. The common vector uses the marked added centre positively, giving the same rational expression in \(C_i\), normalized as before. The right-side version holds symmetrically.

### 3.4. Completeness

If an arbitrary admissible tensor test \(x\) fails \(w\), §3.3 supplies positivity. The scalar-only parts are empty-supported, so there is a positive nonscalar witness of a nonempty residual. Ground its equations, writing \((a,b)\ne(0,0)\) for its total count.

If some test instance in the witness is marked, the two unmarked extensions \(u_0+P_a,v_0+P_b\) cannot both be legal. Otherwise replace the witness's point instances by the added projected centres (omit zero), keep its grounded test instances, and match equal counts. The component containing a test marker contradicts admissibility against a generator from the extended backgrounds. If either unmarked extension is illegal, the extension lemma gives \(a+c\in D_i\) or \(b+d\in K_j\). Use the indicated marked lift.

The remaining case is that both unmarked extensions are legal and the witness has only point-side markers. For each nonzero projection, its marked extension must be illegal. Otherwise replace the witness's point side by that marked centre and the other unmarked centre; balancing gives a component with the new point marker, again contradicting admissibility. The extension lemma gives \(a+c\in C_i\) and \(b+d\in E_j\) on nonzero sides. On a zero side choose any corresponding index and use zero additional count. Use the indicated plain-free paired lift.

In both cases the lift yields an actual separator of \(w\) as follows. Choose one positive integer \(N\) clearing all denominators of the normalized background expressions. Take \(N\) copies of the original witness's point instances together with the indicated integer multiplicities of pure background clauses from \(w\), using their chosen groundings. The lift contains a single ground centre with the resulting integral count pair. Match all these actual point instances to that centre. The interaction is connected, complete and soluble. In the marked case the centre supplies a marker; in the plain-free case an original point marker remains. Its contribution is positive and its residual nonempty. This contradicts passing the lift. Note that replacing point instances in the admissibility contradiction need not preserve connectedness, whereas the final separating interaction is connected by construction.

Thus passing the finite family implies membership in \((U+V)^{\circ\circ}\). The reverse inclusion follows from admissibility of every member, proving the bound.

Negation exchanges finite presentations on the two sides. Stability gives finite point generation of the tensor from finite point generators; hence the subcategory is closed under tensor, negation and par. On the empty interface the tensor unit has point predicate \(\{\lambda[]:0\leq\lambda\leq\infty\}=\{[]\}^\circ=\{0\}^{\circ\circ}\), and test predicate \(\mathcal F_{\rm set}=\{0\}^\circ=\{[]\}^{\circ\circ}\). The dual unit exchanges them. Since the subcategory is full and closed under these operations, the ambient \(*\)-autonomous structure restricts. This proves the positive case.

## 4. The exact foci: a scalar shift and polynomial interpolation

The following construction is on two nonempty singleton interfaces throughout. On a positive singleton interface choose three pairwise distinct ground arguments, for example \(\mathrm{nil}\), \((\mathrm{nil},\mathrm{nil})\), \(((\mathrm{nil},\mathrm{nil}),\mathrm{nil})\). Denote the positive literals with these arguments by \(a,b,c\), respectively, and their duals by \(\bar a,\bar b,\bar c\). These are coordinates of one head, not three distinct heads. Ground test clauses over this palette encode monomials in \(X,Y,Z\) by their literal multiplicities; their weight is the coefficient of that monomial. A constant term encodes a multiple of \([]\). Against a unary ground point of weight vector \(w\) and scalar augmentation \(s\), the outcome augmentation of a plain-free test polynomial \(Q\) is \(s+Q(w)\). The nonscalar components are stars with one test centre, whose fixed positions give trivial automorphisms. For plain-free points and tests this is also the empty coefficient, with no other residual.

### 4.1. A type with three point generators and three defining tests

Set
\[
 \beta=1/4,\quad\lambda=1/4096,\quad
 t_j=\lambda16^j,\quad d_j=2^j/8,\quad j=0,1,2.
\]
Then \(d_j^4=t_j\). Take the three unary points
\[
 p_j=s_j[]+t_j[a]+t_j[b]+d_j[c],
 \qquad s_j=1-\beta-t_j,\quad g_j=(t_j,t_j,d_j).
\]
All coefficients are finite positive numbers. A nonnegative polynomial is an admissible test of their closure if \(Q(g_j)=\beta+t_j\) for all \(j\).

We first exhibit an admissible polynomial containing a positive pure cubic term in every coordinate. Write \(v(z)=(1,z,z^2)\). The evaluations of \(X^iY^kZ^\ell\) form the column \(\lambda^{i+k+\ell/4}v(16^{i+k+\ell/4})\). The identity
\[
 2v(4096)+596700v(8)
    =317696v(1)+279006v(16)
\]
gives the desired positive polynomial:
\[
 Q_0=(\beta-317696\delta)
      +(1-279006\delta/\lambda)X
      +(\delta/\lambda^3)(X^3+Y^3)
      +512\delta\,596700\, Z^3,
 \qquad\delta=1/2285625344.
\]
The five displayed coefficients are strictly positive, and \(Q_0(g_j)=\beta+t_j\). The evaluation columns for \(1,X,X^3\) are independent by the Vandermonde determinant (the nodes \(1,16,4096\) are distinct).

Define the real polynomial
\[
 P(w)=\prod_{j=0}^2\sum_{i=1}^3(w_i-g_{ji})^2.
\]
It is nonnegative and vanishes exactly on the three vectors. Let \(S\) be the polynomial giving coefficient one to every monomial in the support of \(P\). Subtract a real linear combination of \(1,X,X^3\) from \(S\) so that its evaluation vector on the generators is zero; call the result \(S'\). This is possible by the stated independence. For sufficiently small \(\eta>0\), \(Q=Q_0+\eta S'\) retains positivity at every monomial of \(Q_0\), is positive at every monomial of \(P\), and has all coefficients nonnegative. It has the required evaluations. Choose \(\varepsilon>0\) sufficiently small that \(Q'=Q+\varepsilon P\) is also coefficientwise nonnegative. Both are legal finite test programmes. Only the certificates and the coefficient corrections, not the native tests, are signed.

Let \(T_{\rm out}\) contain all plain-free ground literal-bearing test clauses with at least one argument outside the three-coordinate palette, of unit weight. We claim that the three tests
\[
 Q,\qquad Q+T_{\rm out},\qquad Q'
\]
define \(A\), the tight type with point generators \(p_0,p_1,p_2\). All pass the generators. For a candidate passing them, compare executions against \(Q\) and against \(Q+T_{\rm out}\) using disjoint source indices. Both have augmentation one. Nonnegativity forces the absence of any positive interaction involving an outside-centre source. If a positive point clause has a nonground argument or a ground argument outside the palette, choose a simultaneous grounding with an outside argument and close it against its single ground dual centre in \(T_{\rm out}\), contradiction.

Now a positive point clause of arity \(r\geq2\) in the palette gives an accepted interaction \(K_{3,r}\): use three copies of the clause and for each literal position one corresponding homogeneous ternary test of \(Q\). Its cycle rank is at least two. By Growth it forces infinite augmentation. Hence every positive literal-bearing point clause is unary. The three pure cubic terms in \(Q\) force all aggregate unary coefficients finite; scalar augmentation is finite as well. At the exact empty-residual focus a positive marked unary clause yields a nonempty residual with the homogeneous ternary test, so none can occur, and the scalar part is empty-supported.

For the remaining finite unary vector \(w\) and scalar mass \(s\), the first and third test equalities give
\[
 s+Q(w)=s+Q'(w)=1,\qquad \varepsilon P(w)=0.
\]
Thus \(w=g_j\) and \(s=s_j\) for some \(j\). At the exact empty-residual focus this is literally \(p_j\). At exact augmentation, deleting plain items and aggregating preserves all augmentation readings (literal equations and accepted matchings unchanged under the source-index presentation, then apply presentation invariance). So the candidate is observationally equivalent to \(p_j\) at this focus and in the closure as well. This proves the claim and finite presentation on both sides of \(A\).

### 4.2. Tensor with a scalar point on a second interface

On a distinct positive singleton interface let \(B\) have point generator \(\beta[]\). Two tests define it: \((1-\beta)[]\), and the same baseline plus every ground unary dual literal on that interface at weight one. The first fixes the scalar measurement; if there is a positive literal-bearing point clause, its simultaneous grounding closes against unary leaves, contradicting the second test equality. These tests are admissible, and the remaining scalar-only points with mass \(\beta\) (literally \(\beta[]\) at \(\mathcal F_{[]}\)) pass every test of the generator. Thus \(B\) is two-sided finitely generated.

Stability gives point generators \(p_j+\beta[]\) for the tensor. They have no literals on the second interface. The separating witnesses below have none either. Any test clause containing a literal there is invisible to them by completeness. On the first interface consider the simultaneous assignments of palette arguments to each test clause's literal positions. Only soluble assignments are retained. An accepted interaction against a palette-ground point determines exactly one such ordered assignment per test instance from its matched ground point arguments. Splitting the test source into assignment-decorated ground indices, of the original weight each, gives the same accepted matching classes and automorphism orders on these points: isomorphisms preserve assignments determined by the links and point indices, and each copied test instance has independent variables. At exact augmentation plain items may be erased in this calculation. At exact empty residual, no positive marked test clause with a soluble palette assignment is possible, since the unary generators have positive coefficients in all three coordinates and that assignment would produce a marked star. Noneligible clauses cannot participate. This explains the projection for arbitrary test syntax and support; it does not count different unifiers of a fixed assignment.

In particular the evaluation vector of an admissible tensor test on the three unary generators must equal the shifted budget \(\lambda v(16)\). It is a nonnegative sum of the projected monomial columns above, including the scalar column \(v(1)\). Apply the functional
\[
 L(u_0,u_1,u_2)=256u_0-32u_1+u_2,\qquad
 L(v(z))=(z-16)^2.
\]
All column values under \(L\) are nonnegative, while \(L(\lambda v(16))=0\). The coordinate sums are finite, so taking this finite signed linear combination of them is justified even for arbitrary support. Every positive eligible monomial must have \(i+k+\ell/4=1\). The only possibilities are \(X,Y,Z^4\); the scalar-only mass is zero. Thus the total weights of eligible clauses of these shapes are finite nonnegative numbers \(x,y,z\) with \(x+y+z=1\). Conversely every triple in this simplex gives an admissible test (on the first interface, extended to the second). This description exhausts the eligible part of all admissible tests, not just finite ground ones.

### 4.3. Realizing polynomials by complete interactions

Let \(F,H\) be polynomials in \(X,Y\) with nonnegative finite coefficients and \(F(0,0)=0\). Define a point \(w(F,H)\) with no scalar or plain items. A monomial of \(F\) gives a point clause with the indicated \(a,b\) multiplicities, and a monomial of \(H\) one with those multiplicities and exactly one \(c\)-literal. In both cases use the monomial coefficient as weight.

Its exact measurement against a simplex test is
\[
 M(F,H;x,y,z)=F(x,y)+zH(x,y)^4.                     \tag{2}
\]
To see this, every \(a,b\)-test is a unary leaf. A point clause without \(c\) is the only point centre of its component. A clause with a \(c\)-literal is joined through its sole \(c\)-position to a quartic \(c\)-test centre; that centre joins four such point instances with their unary leaves, and cannot reach another quartic centre. These are all connected complete interactions, are trees, and have trivial automorphism group since the unique centre is fixed and literal positions are fixed. Summing independently over the ordered positions gives (2). The same computation holds for arbitrary admissible test series by the projection above and presentation invariance. At \(\mathcal F_{[]}\) all participating clauses are plain-free, so the measurement is the entire empty coefficient and no nonempty residual exists.

### 4.4. Exact identities of unbounded degree

For \(N\geq1\), put
\[
 h_j=\frac{(1/4)_j}{j!},\qquad
 H_N(t)=\sum_{j=0}^N h_jt^j,\qquad
 F_N(t)=1-(1-t)H_N(t)^4.
\]
Here \((a)_j\) is the rising factorial, including \((a)_0=1\). The polynomials \(H_N,F_N\) have nonnegative coefficients; moreover \(F_N\) has strictly positive coefficients at every degree from \(N+1\) to \(4N+1\) and zero coefficients at smaller degrees. Indeed the recurrence for \(h_j\) gives
\[
 (1-t)H_N'(t)-\tfrac14H_N(t)
   =-(N+\tfrac14)h_Nt^N,\qquad
 F_N'(t)=(4N+1)h_Nt^NH_N(t)^3.
\]
All coefficients of \(H_N^3\) in degrees zero through \(3N\) are strictly positive, and \(F_N(0)=0\). This proves the coefficient assertion.

The point \(w(F_N(X+Y),H_N(X+Y))\) passes every tensor test, by (2) and \(z=1-x-y\). Its finite nonnegative coefficients give room to perturb it without leaving the native calculus.

### 4.5. Separation from every finite defining family

Let \(T\) be any finite proposed defining family. It lies in the tensor polar. Write \((x_i,y_i,z_i)\) for its eligible weight triples, omitting from the following product the pairs \((x_i,y_i)=(0,0)\). Let \(r\) be the number remaining and take \(N\geq1\) with \(N+1\geq2r\). Define
\[
 J(X,Y)=(X+Y)^{N+1-2r}
          \prod_{i=1}^r(y_iX-x_iY)^2.
\]
This nonzero homogeneous polynomial of degree \(N+1\) is nonnegative on the nonnegative orthant and vanishes at all the finite probe pairs, including the omitted origin. It is strictly positive at some pair \(x,y>0\) with \(x+y<1\): avoid the finitely many zero rays and rescale. Every monomial of degree \(N+1\) has a positive coefficient in \(F_N(X+Y)\). Hence for a sufficiently small real \(\epsilon>0\),
\[
 F=F_N(X+Y)+\epsilon J
\]
has nonnegative coefficients. The legal finite ground point \(w(F,H_N(X+Y))\) has measurement one at each member of \(T\) by (2), with only empty residual at \(\mathcal F_{[]}\). But it has measurement \(1+\epsilon J(x,y)>1\) at the selected admissible simplex test. Thus \(T^\circ\) is not the tensor point predicate. This also covers the empty family. The separating point need not have rational coefficients if the proposed tests have arbitrary real weights; finite nonnegative coefficients are sufficient.

This establishes the two remaining negative cases on distinct singleton interfaces, proving the theorem. \(\square\)

## 5. Scope of the result

For every focus the ambient tight category is still \(*\)-autonomous by the Types theorem of Part III. The four negative cases are failures of finite presentations under an existing tensor, not failures of multiplicative structure in the ambient category. For the support focus the stronger tensor statement concerns finite test bases alone, but preservation under negation requires finite generation on both sides. It follows that multiplicative formulas interpreted in two-sided finitely presented atoms remain two-sided finitely presented at support. At each other focus there is already a binary, unit-free tensor of such atoms whose type has no finite test basis.

The result concerns finite sets of series at one. Some basis tests used here have infinite support or infinite coefficients; the theorem neither gives finite-programme presentations nor an algorithm to decide finite testability. It does not characterize which individual types admit finite bases, settle full completeness, characterize arbitrary one-sided atom interpretations, or address additives and exponentials. No priority claim about related calculi is made. The open question in Part III's limitations concerning finite tests should be refined by this theorem, not replaced by an unrestricted claim that it is entirely solved.

---

### Research provenance and review gates (not intended as publication text)

This draft consolidates C4.8 (tensor-branching-test-bases.md), C4.10 (support-tensor-test-bases.md), C4.14 (exact-scalar-shift-obstruction.md), and the C4.15 audit (finite-presentation-classification-audit.md). It uses the shorter one-test factor presentation, the merged unmarked support lifts, and the singleton-coordinate exact examples from the audit. The preliminary facts were checked against the pinned manuscript's Execution at 1 lemma, Growth theorem, Focussed orthogonalities are stable lemma and Types theorem. In the current C4.16 turn an exact Fraction calculation verified the moment-curve identity, positivity of the five Q0 coefficients (2230815/8928224, 139504/279007, 8388608/279007, 8388608/279007, 149175/1116028), and all three original generator equalities. This is only arithmetic verification. The earlier finite matching and arithmetic checks are documented with their limitations in the C4.15 audit; they are not represented as newly rerun here.

Status: consolidated hand-proof draft, following second-pass assistant review; not independent referee review, Lean verification or a publication claim. The use of a symbolic alphabet admitting two distinct singleton interfaces is made explicit here. The exact singleton projection and arbitrary-support tree/groupoid counting remain important review targets. A future manuscript integration should translate the notation and place the theorem after the tight Types theorem or in a separate finite-presentation section, referencing the existing Growth and stability lemmas. Main and all manuscript files remain unchanged. No new research result on the other #671 topics is claimed.
