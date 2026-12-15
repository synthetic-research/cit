# C4.10 — Unrestricted finite-test tensor closure at the support focus

Status: hand proof; actual finite rational checks in this turn (seed714). No independent review, Lean certification or priority claim. No main/manuscript edits. Continues C4.9 at 5a5f3503d76f6d01194f0b6ac6153a46e00fffde. Sources reopened: that note and pinned Part III 977e7271 constructions.tex (stability, tight tensor, negation and unit). Support focus F_set = {lambda []: 0<lambda<=infinity}, as in types pilot 50961264 observation.tex. Work in full raw Prog.

## 1. Theorem

At F_set tensor preserves finite testability of arbitrary tight types A=(R,U,X), B=(S,V,Y) with disjoint interfaces. If U,V have finite defining test bases of sizes m,n, and neither point nor test predicate of either factor is empty, a basis of at most mn+3m+3n tests suffices. Empty predicates handled below. No zero-containing, finite point-generation, groundness, palette, finite-support, arity or finite-coefficient hypothesis. Tests constructed may have arbitrary support. No efficiency or minimum basis claim.

Consequently the full class of two-sided finitely generated tight types is closed under tensor (finite point generators preserved by stability), negation (exchanges sides), and par (by duality). It contains the tensor unit and its dual: on empty interface the unit points are cl{0}, namely scalars supported on [] including zero, and its tests are F_set, which are respectively defined by [] and zero. Thus this full subcategory inherits the *-autonomous structure. No assertion about additives/exponentials, nor about finite-support presentations of its objects. This settles unrestricted two-sided tensor closure at F_set positively, contrasting with C4.8's negative F_fin/F_GoI result. Unrestricted F_1 and F_[] remain open.

## 2. Ground balancing and conventions

Use C4.9's count cones C(p), D(p): finite rational nonnegative combinations of simultaneously grounded literal-count vectors of positive literal-bearing clauses; D(p) requires some positive marked (plain-bearing) clause coefficient. A positive nonscalar interaction exists iff C(p) intersect C(x) contains a nonzero vector. A positive nonempty-residual nonscalar interaction exists iff D(p) intersects C(x) or C(p) intersects D(x). Proof by grounding the finite unifier or clearing denominators and matching equal coordinates, taking an accepted component, containing a marker if needed. No topological closure.

At support, orthogonality requires positive empty output and no positive nonempty residual. If both polar sides nonempty, every point and test scalar-only subseries is supported on [] (including zero). Adding a nonnegative multiple of [] to a point/test preserves all its existing orthogonalities. Similarly unmarking literal-bearing clauses (delete plain items, sum coefficients on coincident configurations) preserves orthogonality: for every previously accepted positive empty interaction the same matching remains, and deletion does not create a marked interaction that was not already possible. More explicitly, support existence of matchings is unchanged by deleting plain items, since literal equations unchanged, including variables shared with plain items. A new positive interaction lifts to one with positive original source choices; if new residual nonempty, the old residual was nonempty as well. This uses only support, not exact weighted equality.

Degenerate cases: if U or V empty, tensor test predicate all tests, point predicate empty (positive scalar [nil] is orthogonal to no point), one defining test [nil] suffices. If both point predicates nonempty and either test predicate empty, that factor's points are all points, including a positive marked scalar. No tensor test passes all generators; tensor point predicate all points, empty basis. Otherwise all predicates nonempty and m,n>=1.

Write bases x_i, y_j. C_i=C(x_i), D_i=D(x_i), E_j=C(y_j), K_j=D(y_j). P_a is a single unit-weight ground literal-bearing clause with nonzero integral count vector a, P_a^M adds one plain nil marker. P_0=0; do not use a marked zero projection.

## 3. Admissible finite family

Take all C4.9 support lifts, now WITHOUT assuming zero in factors. Each lift has scalar baseline [] and unit coefficients on all ground centres of the specified region:
- marked left: a in D_i, arbitrary b;
- marked right: b in K_j, arbitrary a;
- unmarked paired: a in C_i minus zero, b in E_j minus zero;
- unmarked left-only: a in C_i minus zero, b=0;
- unmarked right-only: a=0, b in E_j minus zero.
Marked centres carry one plain nil item. These are admissible by exactly the absence-of-marked-balance argument in C4.9: each region additive, and a forbidden marked interaction would violate a factor test. For unmarked paired/pure lifts, any marker must originate on the point side, whose corresponding projection is forced into the appropriate ordinary basis cone. Positive output supplied by [] independently of whether factors contain zero. Point scalar parts harmless by section2.

Add m+n local tests: x_i alone extended by no clauses on S, and y_j alone extended by no clauses on R. These pass U+V by independent execution (the inactive factor contributes only its scalar part, supported on []). They are crucial for positivity. Total count mn+3m+3n.

## 4. Recover legal backgrounds from a candidate w

Suppose w passes every proposed test. Let s be its scalar-only subseries; w_R,w_S its literal-bearing pure-left/pure-right subseries, excluding all mixed clauses. By the local tests, s supported on [], and
    s+w_R in U, s+w_S in V.
Indeed with x_i alone on combined interface no clause containing an S literal can participate in a complete matching, so the outcome is exactly that of s+w_R against x_i. Similarly right. Let u0=s+unmark(w_R), v0=s+unmark(w_S). They are legal points of U,V by section2, and their literal-bearing clauses have no markers. Any grounded literal-count vector from such a background comes from an actual positive clause of w with the same literal arguments. Select one such original clause and extend the grounding to any additional plain-only variables.

First show w passes the POSITIVITY requirement against every admissible tensor test x. If s has positive coefficient on [], it contributes positive empty output. Otherwise s=0 and w_R in U,w_S in V, so w_R+w_S passes x. This is a subseries of w. Monotonicity of nonnegative execution implies positive empty output for w as well. We need only exclude nonempty residuals in the remaining proof. This step is the missing ingredient in C4.9: positivity is handled by the pure-part local tests, not by assuming a scalar baseline on arbitrary tensor tests.

## 5. Background extension lemma

For a nonzero integral projection a, if u0+P_a is not in U, positivity against every x_i is inherited from u0, so a marked interaction exists. All its point clauses unmarked; thus for some i,
    C(u0+P_a) intersect D_i nonempty.
The common vector has a finite rational expression as alpha a + c with c in C(u0), alpha>0. Indeed if alpha=0, u0 alone violates x_i. Divide by alpha to obtain a+c' in D_i, c' in C(u0). Analogous on right.

If u0+P_a IS in U but u0+P_a^M is NOT, the ordinary count cone is unchanged. No interaction with a test-side marker can arise (it would already occur with the unmarked addition); hence some ordinary basis cone C_i meets D(u0+P_a^M). Since background unmarked, the expression necessarily uses the marked added centre positively. Again normalize to
    a+c' in C_i minus zero, c' in C(u0).
Analogous on right. These are rational expressions in finite multisets of grounded background clauses; no uniform bound on multiplicities needed. Zero projection always uses the legal unchanged background, with zero additional counts.

When both projections have such witnesses, use a single positive integer N clearing ALL denominators from both expressions. Then N copies of the original w multiset of total (a,b), plus the corresponding integer multiplicities of pure-left/pure-right background clauses of w, have total (N(a+c'),N(b+d')). It is legitimate to copy the original witness instances arbitrarily many times because native interactions allow arbitrarily many instances per source. Match all these actual positive w instances to ONE fresh ground test centre of that total. This produces a connected complete soluble interaction. If the original multiset was marked, its marker remains. If only one projection needs an extension witness, use zero additional clauses on the other side. The new total is an integer vector with the required projection(s) in the cones by rational scaling.

## 6. Completeness for arbitrary tensor test

Suppose x admissible fails w. By section4 positivity is already assured, so there is a positive nonempty residual. Scalar-only subseries of both w and x supported on [], so choose a nonscalar accepted witness. Ground its equations, let total (a,b) nonzero. Keep the actual test instances and their chosen grounding for the following replacement contradictions.

Case A: one of its test instances marked. If both u0+P_a and v0+P_b legal (P_0=0), replace original point side by the indicated one or two added centres (omit zero), using only these clauses of the two legal points. Equal counts produce a complete matching of all actual test instances, and a component containing a test marker violates admissibility. Thus at least one unmarked extension illegal, giving section5's D_i or K_j extension witness. Normalize, clear denominators, add pure clauses of w, and match to one marked left/right lift centre. Its marker violates the proposed test. Contradiction.

Case B: no test instance marked, so some original w point instance marked. If either unmarked extension illegal, use the same marked lift argument. Otherwise both unmarked extensions legal. For every NONZERO projection a, the marked extension u0+P_a^M must be illegal: if legal, balance the original test multiset against that marked centre and the other unmarked centre, contradicting admissibility by the component containing the point marker. Same for b. Section5 now gives ordinary cone witnesses for every nonzero projection. Clear denominators jointly, as specified there; use paired unmarked lift if both nonzero, otherwise pure lift. Close the enlarged actual multiset of w clauses against one lift centre. Its residual contains an original w marker. Contradiction.

Thus no admissible x fails w. The proposed tests define tensor points exactly. Replacements used to contradict admissibility need not retain connectedness: one accepted marked component suffices. The final lifted witness IS connected because one test centre attaches to every point instance. Grounding original test patterns, unmarking backgrounds, and clearing denominators do not require all variables to be ground in the source. Arbitrary positive coefficients, including infinity, do not obstruct existence of a positive finite matching weight.

## 7. Actual finite checks and scope

Executed /mnt/data/c410/check_background_lifts.py, seed714, with PYTHONPATH=/mnt/data/c46 (C4.6 check_count_cones.py at 02ff5e8ce57513279df4a28893ad24aa5f974707). Rational basic-solution enumeration for cone intersections, with point multiplicities normalized to sum one; feasible polytope bounded since all count columns nonzero/nonnegative before signing. Tested180 pairs of random legal unmarked backgrounds and finite test families on two coordinates,17 pairs without scalar backgrounds. 78 unmarked extension conflicts,109 marked extension conflicts after unmarked extension safety,66 normalized projection witnesses,36 common integer scale checks, all passed. These checks test only the finite rational background extension and normalization construction, not universal orthogonality, the infinite-dimensional theorem or independent proof review. No Lean certification or priority claim.

This answers the support case of #671's general finite-presentation closure problem. The convergence foci remain negative by C4.8. Exact F_1,F_[] with zero-containing factors remain positive by C4.9, but unrestricted exact closure remains open: local tests are not automatically admissible when the inactive factor contributes a positive scalar mass, and even with positivity an exact numerical equality is not a support condition. No changes to general H/UH.