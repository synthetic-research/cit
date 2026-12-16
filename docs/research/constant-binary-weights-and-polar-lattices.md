# C5.22 — Constant binary weights force separation

Hand proof, pending independent review. Paper III at 56d58fe9 §§2–3. Uses [C5.15 §2](exceptional-observations-and-routing.md), [C5.18 §§1,3–4](coupled-binary-polar-and-path-obstruction.md), [C5.20 §3](two-scalar-deletion-and-scalar-free-types.md) and the coordinates of [C5.21 §1](scalar-free-atoms-and-three-sample-rigidity.md), commit 3f847ed7.

Take e=[] and the additive focus F={s e : s in S}, S={1,2} union M, M=d N_{>0}, integer d>=4. All interfaces in a tensor are disjoint signed copies. Write D=(A tensor A*) tensor (B tensor B*).

**Theorem.** In the single-ground-tag binary-network class of C5.18 §3, suppose each atom has a generating family with a constant binary coefficient, possibly different between atoms. Then every D pairing lies in M e. No assumptions on the arithmetic, size or unboundedness of the generating families are needed. In particular an extra low unary sample anywhere on the nonnegative real line cannot give an exceptional D pairing in this class.

The key distinction is between fixing the binary coefficient in a generating family and proving it stays fixed throughout its bipolar closure. We prove the latter when the unary coefficients lie in a translate of a discrete lattice. A connecting path supplies precisely that hypothesis where needed.

## 1. Polar tests along a lattice

Consider one atom with U=cl_F(G), X=pol_F(G), where every generator has form

    a e + n L + mu L²,     n in r + s Z,     s>0.

Here L is a unary clause on a fixed ground tag, K its complement, and squares denote single binary configurations. All series coefficients are finite and nonnegative, mu>0 is constant, and r is any real number. Assume X contains a member of offset above 2. In applications this follows from C5.15 for nondegenerate D.

For a ground test b e+h K+beta K² put

    delta = 1-4 mu beta,    A = beta/delta,    H = h/delta,
    C = b + mu H² delta - log(delta)/2.

For delta>0 the scalar response is a+C+H n+A n². Take the ground aggregate of the high-offset test by C5.18 §1, giving initial coordinates A0,H0,C0. Every generator response is in M. For integers p,q>=0 set

    A = A0 + p d/s²,
    H = H0 - 2r p d/s² + q d/s,
    C = C0 + r² p d/s² - r q d/s + k d.

The response change is d times

    p ((n-r)/s)² + q ((n-r)/s) + k.

For each p choose q sufficiently large that H>=0. Recover delta=1/(1+4 mu A), beta=A delta and h=H delta. Choose an integer k large enough that b=C-mu H² delta+log(delta)/2 exceeds 2. All generator responses remain multiples of d and are positive by the actual nonnegative coefficients. Hence these are genuine tests in X. The choice of k may depend on p,q and works simultaneously for every generator. In particular beta increases to 1/(4 mu) as p tends to infinity, and at each p the available H include a whole tail of step d/s.

**Closure lemma.** Every point of U has binary coefficient mu.

By C5.20 §3 every point has form a' e+lambda L+nu L². The tests just constructed provide the required positive binary reservoir. Finiteness against all of them implies nu<=mu since 4 nu beta<1. Suppose t=mu-nu>0. Fix a generator with unary coefficient n and offset a. Subtract its observation from the point's observation against the same test. With Q=1+4tA the difference is

    a'-a + (A lambda² + lambda H - t H²)/Q
         - log(Q)/2 - H n - A n².

This is an integer, even a multiple of d, since both observations exceed 2. At fixed p the second difference over three consecutive sufficiently large q is

    -2t (d/s)² / (1+4tA).

The offset correction k cancels before taking differences. As p increases this is strictly negative and tends to zero, impossible for integers. Thus nu=mu. This also covers a singleton unary set, which lies in a translate of any lattice.

## 2. What a connecting path forces

Assume D nondegenerate, so all four predicates have unbounded offsets by C5.15 §2. Fix a D-test z. Apply C5.18 to the full point predicates, allowed by C5.20 §3. Denote the point ports by i,j and their duals by k,l respectively. Write B for the symmetric network matrix in the following formulas, T for the diagonal matrix of twice the input binary weights, and

    W=(I-BT)^(-1) B.

The graph of positive off-diagonal entries of B is fixed for all choices. The coefficient of the product of two distinct input unary variables is the corresponding entry of W. Along a simple path with positive binary weights at internal vertices it is strictly positive by the Neumann expansion. All evaluations here converge strictly by acceptance.

Suppose i and j are connected. Fix positive binary reservoirs on k,l and take point generators on i,j. Then W_ij>0 and the same W applies throughout these generator choices. The mixed difference on any rectangle of unary coefficients n,n' and m,m' is

    W_ij (n-n') (m-m') in Z.

Indeed all four observations are integers and every separate offset cancels, including when offsets have arbitrary dependence on unary weights. If the second family has two distinct m,m', fixing them confines the first unary family to a translate of the lattice of step 1/(W_ij |m-m'|). If the second family is a singleton in unary weight it already satisfies the lattice condition itself.

Thus at least one atom satisfies §1. Relabel it as the first. The singleton case does not yet give a lattice on the other atom.

## 3. Separation from a variable port

For the first atom, every point has binary weight mu by §1. Hold all inputs other than k fixed and stage them into z. This gives a point of U since it passes every member of X. At port k use the tests of §1 for one fixed p. Subtract their scalar offset b. The staged point formula as a polynomial in h has quadratic coefficient mu/(1-4 mu beta). The network formula has quadratic coefficient W_kk/2. At least three distinct h are available at this beta, so

    W_kk = 2 mu/(1-4 mu beta).

This identity is independent of the other inputs. If any other port v admits two binary weights, use positive binary reservoirs at all remaining ports and change the input at v between those weights. Then

    0 = W'_kk-W_kk = (T'_vv-T_vv) W'_kv W_vk

by the resolvent identity. A path from k to v would make both factors positive. Thus k is separated from every port admitting two binary weights. In particular, if l has two binary weights, k and l are separated.

It remains to cover the possibility that both j and l have fixed binary weights throughout their full predicates. Assume the graph is connected. If l has two distinct active unary weights, the mixed difference on j,l with positive binary reservoirs at i,k puts the generator unary weights at j in a lattice translate. Section 1 then produces varying binary weights at l, a contradiction. Thus l has just one active unary weight.

**Dual version of §1.** The ground aggregates of the full polar X may themselves be used as generators on the reversed tag for calculations with ground points. Every original ground point passes these aggregates. Conversely every finite ground unary-binary series on that tag passing them passes X because the response to a ground unary-binary series depends only on the active aggregate (C5.18 §1). Thus the construction of §1 on these aggregates, when they have fixed positive binary weight and lattice unary weights, produces actual ground points of U with varying binary weights. A high-offset ground point exists by C5.15 and C5.20.

Apply this to the singleton unary set at l. We obtain varying binary weights at j, again a contradiction.

## 4. Conclusion by components

If any two ports are separated, hold the other two inputs fixed. Component additivity gives zero mixed difference on the selected ports. Choose a high-offset alternative on each of them in the full predicates. The three corners with at least one replacement exceed 2, hence lie in M. The fourth is a multiple of d and accepted, hence also in M.

Otherwise the graph is connected. Section 2 supplies the first lattice atom. Section 3 then forces both j and l to have fixed binary weights and rules out that possibility.

Thus every sum of four leaf inputs gives an M observation. By tensor stability z+d e tests all of D. Since S intersect (S-d)=M, the original z has only M observations on the full tensor. Degenerate D has no pairings. This proves the theorem.

## 5. Scope

The proof also gives a sufficient condition with only one lattice atom: the other atom may be arbitrary within the C5.18 network class. Indeed §3 either separates k from a varying port of the other atom or analyzes two fixed full sides there, independently of its original generators. In these cases id_D+j d e is typed for every integer j>=0 by polarity. This is a restricted result.

For a remaining connected candidate outside these hypotheses, the mixed difference in §2 no longer has a common W. The next question is whether varying the binary weights can supply an arithmetic obstruction through the resolvent instead. General exceptional D, unrestricted uniformity, tight completeness and exponential-focus collapse remain open.
