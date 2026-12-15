# C4.3 — Finite testability is not preserved by linear negation

Status: hand proof, with executed finite witness-construction checks (seed709). No independent review, Lean certification, or priority claim. No main/manuscript edits. Separate research branch based on C4.2.

## Sources and scope

[C4.1](infinite-test-bases.md) (4dc0b586) and [C4.2](mixed-ground-test-bases.md) (2eb7b03c) show some tight types require infinite test bases, but begin with infinitely test-based atomic interpretations. Part III 977e7271, sections interfaces.tex (syntax, configurations, accepted interactions, series at one, presentation invariance, tensor), constructions.tex (tight types, negation, tensor), limitations.tex (Finite tests for types); types pilot 50961264, sections observation.tex (five foci). All reopened in this round. Work in FULL raw Prog of arbitrary series at 1, coefficients [0,infinity], 0*infinity=0, closure and nonnegative groupoid weights. Orthogonality is symmetric under exchanging R with R*, and tight negation swaps point/test sets. Finite test basis means finitely many legal series, NOT necessarily finite support of each series.

## 1. The theorem

For each of the five native foci there exists a tight one-port type A whose points U are defined by ONE test t, but whose dual A^perp has NO finite test basis. Equivalently U is not the biorthogonal closure of any finite set of points. The result holds even when every non-scalar clause in the defining test has exactly TWO literals. All the separating points and probes (except the infinite coefficient needed for the finiteness and GoI probes) have finite support. This disproves preservation of finite testability under linear negation. It does not disprove preservation starting with interpretations required to be finitely generated on BOTH polar sides, or starting exclusively with finite-support tests.

## 2. A single mixed binary test

Fix one positive port a and distinct ground terms c_n (e.g. c_0=nil, c_(n+1)=(nil,c_n)). Let p_n=[a+(c_n)], d_n=[a-(c_n)], and for n<m let b_nm=[a-(c_n),a-(c_m)]. Let b'_nm and d'_n be the same configurations with one extra plain nil item.

Choose the following single defining test t and coordinate probes x_n, all on the negative interface:

focus        t                                      x_n
F_fin        sum_(n<m) infinity b_nm                 infinity d_n
F_GoI        [] + sum_(n<m) infinity b_nm            [] + infinity d_n
F_1,F_[]     [] + sum_(n<m) b_nm                     [] + d_n
F_set        [] + sum_(n<m) b'_nm                    [] + d'_n

All unspecified coefficients are one. Define U={t}^perp and X=U^perp. Then (R,U,X) is tight by the polarity identities. Each t is a single legal series (infinite support), and its non-scalar configurations have arity 2. At F_fin the scalar baseline is zero; at all other foci it is []. Zero passes t. Every p_n passes t: any accepted non-scalar interaction would include a binary test clause requiring two distinct ground arguments, while all point instances have only one occurrence of c_n. Such a connected complete matching is impossible. Every p_n fails x_n by one positive accepted two-instance class: infinity at F_fin, infinity empty mass at F_GoI, extra positive empty mass at exact foci, extra nonempty mass at F_set.

## 3. Detection of one coordinate by an arbitrary point

Let u∈U, and let s_u be its scalar-only subseries. Against t its scalar contribution is s_u plus the displayed baseline, since no scalar clause can connect to another instance. Nonnegativity gives:
- F_fin: aug(s_u)<infinity;
- F_GoI: s_u([])<infinity;
- F_1,F_[]: s_u=0;
- F_set: s_u supported on [] (possibly zero or infinity).
Thus s_u plus the baseline of any x_n always passes the given focus.

Call u a detector of n when x_n fails u (u not orthogonal to x_n). The only possible non-scalar accepted interactions against x_n are stars centred at ONE literal-bearing point clause D with positive coefficient, one unary probe leaf per positive occurrence. In fact if all leaves have degree one a connected component cannot contain two distinct point centres. The star exists precisely if all r>=1 arguments of D can SIMULTANEOUSLY be unified with c_n. Plain residuals are retained. At F_GoI, failure requires such a star with empty residual, hence D has NO plain item; plain-bearing stars cannot affect empty mass. At the other foci, any such positive star suffices (the probe adds a plain marker at F_set, and infinite probe weight gives infinite weight at F_fin). Conversely failure implies at least one such star, because if no relevant positive star exists the selected reading of s_u plus baseline is unchanged and passes. This does not assume finite support or finite coefficients of u, or ground arguments of D. For infinite sums, absence of all positive relevant terms gives zero addition; positivity of a sum implies at least one positive class. Infinite weights are legitimate and strictly positive on a connected witness with all its clause weights positive.

## 4. Binary gluing lemma: each point detects at most one coordinate

Suppose u detects distinct n,m. Choose homogeneous witnessing point clauses D_n,D_m of arities r,s>=1 as above, with positive weights and jointly groundable to c_n,c_m respectively on all their positive literals. Take s fresh instances of D_n and r fresh instances of D_m. Join each of the s left instances to each of the r right instances THROUGH one fresh instance of the appropriate binary mixed clause of t (b_nm or b'_nm, order irrelevant). I.e. subdivide every edge of the complete bipartite graph K_(s,r) by a binary test instance. Each left point has r required links, each right point s, each binary test 2. This gives an actual legal disjoint complete matching, connected because r,s>=1. It is solvable by independently copying the respective homogeneous unifiers, since the mixed test clauses have ground arguments. There are r*s test instances and s+r point instances. The automorphism group is finite and the weight divided by its order strictly positive (infinite if mixed weights infinite). No exact coefficient formula required.

At F_fin this interaction has infinite augmentation. At F_GoI both chosen point clauses have no plain items and b_nm has none, so the residual is [] and the weight infinite. At either exact focus it adds strictly positive augmentation on top of the baseline [] already present. At F_set the test clause has a plain item, so the residual is nonempty and has positive weight. In every case u fails t, contradiction.

Therefore each u∈U detects AT MOST ONE coordinate n, even for arbitrary nonunary, nonground, infinitely supported points. The binary construction strengthens the single mixed-star mechanism of C4.2 in the reverse polar direction. Unbounded arities of test clauses are unnecessary.

## 5. No finite basis of the dual

If B is a finite family of tests of A^perp defining its point predicate X, then B consists of points of R, and B^perp=X forces B⊆X^perp=U. At most |B| coordinates are detected by B. Pick n missed by all of them. Then x_n∈B^perp but x_n∉X, since p_n∈U fails x_n. Contradiction. This proves the theorem for all five foci, including arbitrary choice of finite B, not only finite-support B.

Optional sharp cardinality: if the ambient symbol set is countable (in particular a fixed finite alphabet), the least test basis of A^perp is aleph_0. Native syntax does not require Sym countable, so this upper bound is stated conditionally. For F_fin/F_GoI use the family consisting of zero and all members of U with finite literal-bearing support, no scalar-only clauses, and every positive coefficient infinity. For F_1/F_[]/F_set use the analogous family with every positive coefficient one. These families are countable under countable syntax. To verify they separate any x∉X: if x fails zero it is already separated. Otherwise choose u∈U failing x. Its scalar-only contribution cannot on its own turn the passing scalar baseline x into a failure, by the scalar restrictions of section 3. At F_GoI x([])>0 finite, so failure is infinite empty mass, never zero; at F_set the already positive empty coefficient cannot be removed. Hence there exists a relevant positive non-scalar accepted interaction of x with u (any positive residual for F_fin/exact, empty residual for F_GoI, nonempty residual for F_set). Take the finitely many literal-bearing point clauses used by it, give them the indicated weights and no scalar-only part. This point remains in U: membership of u in U excludes all relevant positive non-scalar mixed-test interactions (infinite mixed weights at fin/GoI, extra positive mass at exact, marker at support), and that exclusion depends only on support; restricting support preserves it. Its chosen interaction with x now has infinite weight for fin/GoI, positive extra mass for exact, or nonempty residual for support. It separates x. Thus the countable families generate X under the stated alphabet condition. Lower bound independent of alphabet.

## 6. Nontrivial unit-free formula with finitely test-based atomic interpretations

There is also a general zero-extension lemma for any focus on raw Prog. Let B be any tight type with point set W on R', S a fresh interface, V=cl({0_S}) and C the tight type with points V. Let Z=cl({w⊗v:w∈W,v∈V}), the points of B⊗C. Define f=id_(R')⊗0_S:R'->R'⊗S. Then f^{-1}(Z)=W. Forward inclusion since 0_S∈V. Conversely if w∉W choose test y∈W^perp failing w. The test y⊗0_(S->I) belongs to Z^perp: on w'⊗v with w'∈W, scalar t'=y∘w' passes; considered as a scalar-only test of S it passes 0_S, hence by v∈cl{0_S}, t'+s_v passes. This is exactly the composite by independent execution. On f(w) the outcome is y∘w, failing. Thus any finite basis of Z pulls back via f to a finite basis of W, using associativity. This argument applies even when the focus is not closed under addition in general; no cancellation or subtraction used.

For each of the five foci, C itself is finitely test-based on a fresh ONE-positive-port interface S. In fact one test suffices. Write d=[b^-(x)] for a universal unary variable argument and d'=[b^-(x),nil]. Choose t_C=infinity d at F_fin; []+infinity d at F_GoI; []+d at F_1/F_[]; []+d' at F_set. Any literal-bearing point clause can be closed by unary d leaves (independent variables, arbitrary original argument shapes). Plain-free clauses give empty residual; others give nonempty residual. Consequently the polar of t_C is exactly:
- F_fin: scalar-only finite augmentation;
- F_GoI: finite empty coefficient of scalar part, arbitrary clauses containing at least one plain item, and NO plain-free literal-bearing clause;
- F_1/F_[]: zero alone;
- F_set: scalar-only supported on [], including zero.
These are precisely cl{0_S}: necessity since each t_C passes zero; sufficiency since no forbidden interactions with any test passing zero can occur, and scalar-only contributions have the harmless values shown. At GoI plain-bearing clauses may have arbitrary mass including infinity, but cannot contribute any empty residual, even through several instances. This characterization is for the full one-signed interface.

Use B=A^perp from sections 1–5 and this C as the atomic interpretation of Y. The unit-free formula X^perp⊗Y, with X interpreted by A, has no finite test basis by the zero-extension lemma, although BOTH original atomic interpretations A,C have a single defining test. This is a genuine failure of connective closure for one-sided finitely test-based atoms. It does not settle preservation by tensor alone on finitely test-based positive atoms, or simultaneous finite generation of both polar sides.

## 7. Evidence and next question

Executed /mnt/data/c43/check_binary_gluing.py with seed709 and PYTHONPATH=/mnt/data/d31. It uses the independent quotient implementation in D31 (4cbe893583dc52e9f61117c8cdce724e5d076146, docs/research/check_H_frames.py; fetch that file beside the check script or put it on PYTHONPATH). For r,s=1..8, four random distinct-coordinate pairs and randomly generalized homogeneous argument lists each: 512 homogeneous witness checks, 256 complete connected mixed witnesses, 5184 binary test instances in total, maximum witness 80 vertices. All checked connectivity, port disjointness/completeness and independent finite-term unification passed. These tests only check the finite gluing construction, not a universal orthogonality oracle or the nonfinite-basis theorem itself. Proofs above are by hand. No literature priority assertion; no Lean certification or independent review. No main/manuscript edits.

Next: can the counterexample be realised when the single defining test itself is a finite-support programme? Or can tensor alone destroy finite testability even when both atoms and their duals have finite test bases? These are stronger remaining questions. General H/UH are unaffected by this logical result.
