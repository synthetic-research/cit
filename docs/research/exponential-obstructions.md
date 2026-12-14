# C3 — Finite-slice exponential obstruction and raw comonoid counits

Issue #671, 2026-12-14. Hand proofs; not Lean-certified or independently reviewed. Read [Part III, exponentials at 977e7271](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/exponentials.tex), especially No exponential with !I iso I, Surviving clauses, The exponential is not cofree, and No cofree comonoids. Follow-up to [C2](finite-slice-additives.md). The original Prog questions remain open; the principal new negative theorem concerns the finite-slice category and its type lifts.

## 1. Counting slices is a symmetric monoidal functor

Let C=Prog (the proof also works for any locally small symmetric monoidal category with the indicated points). D=Mat_fin(N[C]) as in C2: objects finite families, entries finite bags of original arrows, bilinear composition/tensor, formal empty bag zero. Define

    L:D -> Mat_fin(N)
    L((R_i)_{i=1}^n)=n
    L(f)_{ji}= number of slices in f_{ji} (with multiplicity).

Products of bags in the composition have length the product of lengths, even if two different pairs compose to the same original arrow: repetitions are retained. Summing bags adds lengths. Hence L(gf)=L(g)L(f) and L(id)=id. The tensor is the Kronecker product on length matrices; symmetry, units and family reindexing are preserved. With canonical choices of product index order this is a strong symmetric monoidal functor. It is also additive. No claim that original programme addition or scalar weight equals slice length: a singleton containing an infinite-weight programme has length one. The powerset completion does not have this length functor, because deduplication can destroy multiplicities.

## 2. Every fixed comonoid has bounded group-like slice size

Let Q be any commutative comonoid in D, with n family entries, weakening omega:Q->I and duplication delta:Q->Q tensor Q. Write v=L(u) for a group-like point u:I->Q, meaning omega u=id_I and delta u=u tensor u. L(delta)=D_0 is an n^2 by n matrix over N. Put

    t=sum_i v_i,
    b_j=sum_{i,k} (D_0)_{(i,k),j},
    B=max_j b_j.

Take B=0 when n=0. The copying equation and summing all entries give

    t^2=sum_j b_j v_j <= B t.

Weakening gives L(omega) v=1, so t>0 (in particular a zero-entry family cannot be a comonoid). Thus t<=B. The bound applies to *every* comonoid point on Q, even if the individual original programmes in its slices contain arbitrary infinite weights and support. No bound on the number of distinct possible points is claimed: there can be many programmes of the same length. Only their total slice multiplicity is bounded.

For a fixed c:Q->A, put H=max_j sum_i L(c)_{ij}, with maximum of empty set zero. Then the total slice length of c u is <=H t<=H B. This also proves the result if the underlying category is only monoidal and the finite slice construction is not compact closed.

## 3. No cofree object on any nonempty family

Every interface R in Prog has at least the zero-series point I->R, which is an arrow, not the formal zero bag. For a nonempty family A select one component R_i and a point p:I->R_i. Form a point a_m:I->A by putting m copies of p in that entry and empty bags elsewhere. Its length is m, unbounded as m varies.

A cofree commutative comonoid (Q,omega,delta) with dereliction c:Q->A would have to lift every a_m to a morphism from the unit comonoid, i.e. a group-like point u_m:I->Q. By Section 2, L(c u_m) has total length <=HB. Choosing m>HB contradicts existence, not merely uniqueness. Therefore no nonempty family admits a cofree commutative comonoid. The empty family is the zero object, and does admit the unit comonoid as cofree object: every comonoid has exactly one comonoid map to I (its counit), and exactly one underlying arrow to the empty family. So D is not Lafont.

## 4. Stronger: no linear exponential comonad of any kind in D

Use exactly the definition in the pinned Part III (a symmetric monoidal comonad, monoidal natural weakening and duplication and coalgebra compatibility). A much smaller fragment already suffices for the contradiction. Suppose ! is such a comonad. For every point a:I->A, its promotion

    u_a = !a composed with m_I : I -> !A

is group-like. Indeed naturality and monoidality of weak and dup give weak_A u_a=id_I and dup_A u_a=u_a tensor u_a (insert the canonical unitors). Monoidality of der at I and its naturality give

    der_A u_a = a der_I m_I = a.

Thus !A with c=der_A satisfies the existence property ruled out in Section 3. Take A=I, or any nonempty family. This contradiction does not require free cofreeness, a Seely isomorphism, the comonad's dig law, or !I iso I. In fact no object with a comonoid and a map to I can surject on the points of I via its group-like points.

The same obstruction applies after Karoubi splitting of D: length extends to Kar(Mat_fin(N)) by applying it to the idempotents and the underlying arrows. A group-like point into an object (Q,e) still has finite vector v with L(delta)v=v tensor v and L(omega)v=1 (the unit is the original singleton I, identity length 1). The same B bound applies. Every nonzero idempotent matrix e in D has a nonzero fixed point: choose a column containing a nonempty entry, compose e with a singleton point in that column. Length of the composite is positive, and e fixes it by idempotence. Arbitrary finite repetitions of that point remain fixed by bilinearity, giving unbounded lengths. Hence no cofree comonoid on any object with nonzero identity in Kar(D), and no linear exponential comonad on Kar(D), by taking the unit. Zero-identity objects are isomorphic to the zero object. These conclusions are about Kar(D), NOT the original Kar(Prog), which has the explicit exponential of the manuscript.

## 5. The MALL type models of C2 cannot be extended with exponentials on the same categories

The tight and interval categories constructed over D with any of the five universal slice foci have forgetful functors to D preserving the monoidal unit and tensor. On their multiplicative unit, the identity is a typed point. All m repetitions of that identity slice are typed points too, by the exact Bag lifting proved in C2. Their underlying lengths are m. For a hypothetical linear exponential comonad on either typed category, promote these typed points. Under forgetting, they are group-like points of a fixed finite-family comonoid and derelict to arrows with length m. This contradicts Section 2. Thus these MALL models are not MELL models with an exponential on the same underlying categories, even if one does not require the hypothetical modality to be inherited from D. The argument applies to the universally lifted compatible model as well whenever it has the manuscript's monoidal structure and multiplicative unit with identity-series point; no claim about arbitrary other focuses that restrict the multiplicities. In particular rejecting or identifying repeated slices may change the conclusion, but would also change C2's exact hom-bag property.

This strengthens the warning from C2: finite slices give a faithful semiadditive extension and preserve multiplicative types, but introduce a new quantitative obstruction to exponential promotion. A larger completion allowing countable families or infinite branching may evade the bound (no finite uniform column bound), and a qualitative quotient may remove the unbounded points. Neither automatically yields a conservative MELL model.

## 6. A raw Prog theorem: counits of commutative comonoids have no plain items and no infinite coefficients

Return now to the uncompleted Prog and its nonnegative extended-weight series, with all fixed-selection closure semantics. The existing Part III theorem No cofree comonoids uses the comonoid Y_infty on the object (Y,infty*id_Y) in Kar(Prog). We cannot apply it to raw Prog. The following structural restriction explains why the infinite-counit witness is not directly available there.

**Theorem.** If (R,omega,delta) is a commutative comonoid in raw Prog, then every positive-weight clause of omega has at least one literal on R, contains no plain item, and has finite weight.

Proof. The counit law says execution of delta with omega on its first output copy, retaining the second and relabelling it, is exactly id_R, a series of generic wires, each weight 1 (or zero series if R=I). Any clause of omega with no literals would survive as a singleton in that execution and contribute a clause with no literals, which id_R never has. So none.

By the counit law and staging,

    (omega tensor omega) composed with delta = omega

as maps R->I, using unit identifications. Let E be any positive-weight clause of omega. In the composition of omega with id_R obtained after the first execution, E has a positive accepted interaction: the ordinary identity-wire computation, one instance of E with wires attached to all its literals. Expand the staged execution along the two disjoint output selections, using the manuscript's fixed-requirement expansion/collapse (or the at-one weighted interaction factorization). For every inner wire needed by this graph, some positive accepted inner interaction produces that wire, because its coefficient 1 is a sum of nonnegative class weights. Choose one for each of finitely many wire instances. This gives a positive accepted full graph of delta with both copies of omega, containing an instance of E on the second copy. The same argument applies for R empty if any E were present, but the first paragraph already rules it out. Swapping output copies uses the actual commutativity equation of delta: after swapping indices and positions, its clause series is unchanged. Therefore there is a positive accepted full graph with an instance of E on the FIRST copy of omega. More formally choose a variant-preserving bijection of positive clause indices of delta with the swapped series (canonical clause classes with relabelled representatives); automorphism weights remain positive; only existence matters.

Collapse the graph along first-copy links. The connected block containing this E is a positive accepted interaction of delta with first-copy omega under full closure of that copy. Completeness on first-copy ports holds inside the block because every such link of the full graph belongs to that block, and second-copy ports are not selected. Feasibility restricts to the block. Its residual contributes positively to id_R by the counit law. Plain items of E, if any, survive substitution and cannot be linked, giving a residual containing a plain item, impossible for a wire. If omega(E)=infinity, the block's product weight is infinity since every participating clause has positive weight, and division by its finite positive automorphism order leaves infinity. The corresponding wire coefficient would then be infinite, contradicting coefficient 1. Hence no such E. The argument uses nonnegativity, finite interactions, actual raw identity wires and symmetric duplication; it does not establish a uniform upper bound on all finite counit weights, that the support is finite, that all clauses are unary, or any bound on duplication weights.

In particular the infinite-weight drop map of Y_infty cannot be a raw counit. This theorem does not rule out retracts in Kar(Prog), where the identity may itself carry infinite coefficients. It is not a proof that every raw comonoid is cartesian or a copying comonoid.

A second elementary necessary condition: any raw comonoid group-like point u has no scalar-only clause, since omega u=0 and the surviving-clauses lemma forces every such coefficient to vanish. If omega contains a positive generic unary test on every port (one literal, variable argument), then every nonzero point u has a positive closed star against these tests (one point instance, each literal matched independently). Its residual has positive coefficient, contradicting omega u=0. So only the zero point can be group-like (it need not be group-like unless delta has no source-free clauses). Such a comonoid cannot be cofree on I, nor serve as !I: both require group-like lifts of all scalar points, including distinct 0 and []. On the other extreme, the manuscript already excludes weakening zero for a cofree object using the copying comonoid. Thus any hypothetical cofree object in raw Prog must have a nonzero, plain-free, coefficientwise finite counit, yet permit nonzero group-like points invisible to this counit. For an exponential comonad (not necessarily cofree), weakening zero is NOT excluded by that cofree argument.

## 7. Evidence and limits

The central finite-length inequality is an exact hand proof, no finite tests are needed to establish it. Its use of length matrices can be mechanized independently of stellar syntax or the difficult prior groupoid infrastructure. The counit result uses the pinned manuscript's hand-proved staging and identity laws; it is not newly certified.

Prior art context: [Hyland and Schalk, Glueing and orthogonality for models of linear logic](https://doi.org/10.1016/S0304-3975(01)00241-9) discuss exponential structure and limitations of finite-dimensional vector spaces; standard free commutative comonoid models use finite multisets as *indices* in potentially infinite webs, not a finite family of finite bags of morphisms. [Coderelictions for Free Exponential Modalities](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CALCO.2021.19) discusses Lafont categories and free exponentials. Comparison is bibliographic/abstract only (no proof-level priority finding). The finite-matrix inequality is elementary; the new scope result is its application to C2 and its actual type categories. Do not claim universal impossibility of exponentials in finite-dimensional models or any theorem for arbitrary infinite completions.

Next C3: classify raw comonoids/counit support, or find a raw substitute for the Karoubi witness. Alternatively pursue an infinite-slice or branch-success completion, but do not assume the old multiplicative/exponential structure survives. No conclusion on whether raw Prog admits a linear exponential comonad or is Lafont (even the raw cofree unit remains open). No main/manuscript edits; no Lean certification, no independent review. C1/C2 still need verification. 
