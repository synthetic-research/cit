# C5.2 — Endpoint discrimination and diagonal dominance

Status: hand proofs, finite combinatorial sanity check, not independently reviewed or Lean certified. Baseline Paper III 56d58fe9, s4-types (Interval formulas, Ends of a tensor, filtration remark), s5-proofs (Uniform points of intervals, Proved below, Tensors of atoms), app-c-proofs-proofs (bounded-focus obstruction, moments and sums). Builds on C5.1 c81116ed2df01b43038748e8e79fb4871e58752b. No main/manuscript changes.

## 1. Endpoint information is compositional, not an envelope of diagonal values

For an interval [L,H] the upper tensor is (L tensor N) join (H tensor M), not H tensor N. The lower par is (L par N) meet (H par M), not L par M. The n-ary upper tensor formula of Paper III allows at most one upper factor; by duality, the n-ary lower par is the meet over terms with one lower factor and all other factors upper (n >= 1). These are the manuscript's two-step filtration and its dual; no new tensor definition.

Consider D=(alpha tensor alpha*) tensor (beta tensor beta*) at exact focus. Give both atoms the interval A=(R,{u},{x}), u=[a+(y)], x=[a-(y)]. The free unary singleton predicates are closed by the palette proposition, and u and x pass each other. For the dual leaf the guaranteed predicate is {x} relabelled. Write p for the sum of the four free unary literals on their distinct leaf symbols. Lower tensor is strict, and the closed-sums lemma gives L_D={p}. Thus 0 is not a map D->D: 0 composed with p = 0, since each clause of p has a literal to be executed but no partner. This is a direct witness for 0 failing the interval interpretation of D* par D without using proof-net completeness. At F1 use the inverse-image free interval under C5.1: the lower predicate is the erasure fiber of p, with the same failure of 0.

Now replace each atom's interval by either of its tight endpoints. Both endpoints have a point and a test, since L is nonempty, H contains L, and pol(H) contains x, while pol(L) contains pol(H). The bounded-focus argument in app-c-proofs-proofs (step 2) makes the resulting tight D have no tests and all series as points. This holds for all four choices of endpoints independently for alpha and beta, not only the two global completions. In fact the manuscript proves every raw series is tight-uniform in D* par D. Thus taking the meet, join, or interval hull of these diagonal point predicates of D cannot give L_D. This does not say the atomic endpoints themselves fail to determine the interval; they determine it exactly, and it is their *composition law* that cannot be recovered by those diagonal evaluations.

## 2. Diagonal-dominance theorem for flat multiplicative sequents

This section is focus-independent. A flat formula has the form F=T_1 par ... par T_b, b>=1, with every T_j a nonempty tensor of signed atom occurrences (one leaf is allowed). Occurrences can repeat, with either sign. For each atom alpha take an arbitrary interval [L_alpha,H_alpha]. At a positive occurrence the lower/upper ends are L_alpha/H_alpha, at a negative occurrence they are pol(H_alpha)/pol(L_alpha), with the required relabellings. Let P_j,Q_j be the lower/upper predicates of T_j.

By the interval formulas and the n-ary endpoint formulas:
- P_j is the tensor of all lower leaf endpoints in block j.
- Q_j is the join of leaf tensors using at most one upper leaf endpoint (the others lower).
- L_F is the meet over roots r=1,...,b of the terms P_r par (par_{j != r} Q_j), with the factors arranged in their original order. For b=1 this is P_1. Only the nonempty case is used.

Define a Boolean variable t_alpha for each atom. A diagonal interpretation at its lower endpoint has t_alpha=0; at its upper endpoint t_alpha=1. For an occurrence i of alpha define h_i=t_alpha if positive, h_i=not t_alpha if negative. Its endpoint selected by that interpretation is the occurrence's upper iff h_i=1 (as a formal endpoint label even if the two endpoints happen to coincide).

For each root r separately impose:
(C1) all h_i in T_r are 0;
(C2) at most one h_i in each T_j, j != r, is 1.
Call F endpoint-coherent if these constraints have a solution for every r; solutions may differ with r. This is a syntactic sufficient condition, not a characterization of equality of uniformity.

Theorem. If F is endpoint-coherent then Unif_Intv(F)=Unif_Tight(F) at every focus of Paper III (indeed any focus with the stated interval formulas).

Proof. Fix any interval interpretation and let u be tight-uniform. For root r choose a solution and use the resulting diagonal interpretation (atoms independently assigned one of their two tight endpoints). In this interpretation T_r is exactly P_r by C1, and the point predicate of each other T_j is included in Q_j by C2 and the upper tensor formula. Monotonicity of tight par makes the point predicate of F in this tight interpretation a subset of the r-th meet term of L_F. Since u is tight-uniform, it belongs to that term. Repeat for each r, hence u belongs to L_F. The interval interpretation was arbitrary. Reverse inclusion is immediate because tight interpretations are interval interpretations. QED.

For each r the constraints are 2-CNF: unit clauses not h_i for root leaves; binary clauses (not h_i or not h_k) for every pair of distinct leaf occurrences i,k within a non-root block. Repeated occurrences and complementary signed occurrences use the same underlying t_alpha, never independent variables. Thus the criterion is decidable by b ordinary 2-SAT instances of polynomial size (at most quadratic in the number of leaves per instance). No solver or complexity assumption about execution is used. Failure of the criterion is not evidence of unequal uniformity; the dominance proof uses only selected endpoint terms, not all possible tight interpretations.

Corollary: all pure-par formulas, allowing repeated atoms and arbitrary signs, are endpoint-coherent. Each block has one leaf; the root's single h_i can always be set to 0, and the other constraints are vacuous. This extends the manuscript's two-leaf comparison. At exact focus their tight uniform points are exactly proof nets; at F1 exactly the inverse images of nets under E by C5.1. In particular a pure par of more than two leaves has no tight-uniform point at these foci (no mix-free proof net). The familiar alpha* par alpha is included.

## 3. Exact forest criterion for the syntactic certificate in the linear-balanced case

Suppose every atom occurs exactly twice in F, once positively and once negatively. Construct a multigraph G: vertices are tensor blocks; each atom contributes an edge between its two occurrence blocks (loops and parallel edges retained). Selecting one atomic endpoint marks exactly one of the two occurrences upper; orient the edge toward that occurrence. Conditions C1/C2 become indegree(root)=0, indegree(other)<=1. There is a bijection between endpoint selections and such orientations with the constraints, including loops counted once at their receiving vertex.

Proposition. F is endpoint-coherent iff G is a forest (acyclic as a multigraph).

If G is a forest, choose the specified r as root of its component and an arbitrary root for each other tree component; orient each edge away from its component root. All constraints hold. Conversely, if G has a cyclic component with v vertices and e>=v edges, choose r in that component. The sum of allowed indegrees there is at most v-1, whereas the actual sum must be e. Contradiction. Covers isolated vertices, parallel-edge cycles and loops.

Consequently for every such forest formula, tight and interval uniformity coincide at every focus. At exact and F1, the unique possible linking is the edge set of G. In any switching of a flat formula, the syntax edges connecting the tensor blocks to the outer par tree leave one component per block (possibly with extra par vertices but no cycles), so contracting these components gives G. Hence the unique linking is a proof net iff G is a tree. If G is a disconnected forest there are no tight-uniform points at exact/F1, despite each individual pair being a legal link. If G is a tree the exact uniform point is the unique net; at F1 the uniform points are its entire erasure fiber. This is a structural corollary of Paper III plus C5.1, not a new proof of net correctness.

## 4. Sharp boundary of the argument

D* par D is a flat formula: four singleton blocks from D* and a fifth block of four leaves in D. The root r=D block requires both polarities of alpha (and beta) to be lower simultaneously. This is impossible for a single atomic tight endpoint choice. Section 1 proves that here the failure is genuine. In contrast, alpha tensor alpha* is a one-block formula with the same obstruction to the syntactic criterion but both uniform sets are empty at exact focus: assign alpha the tight bottom predicate, which is empty there, and bottom tensor anything is bottom (tensor preserves joins). So the syntactic criterion is strictly sufficient, not necessary for equality in the full language.

Even without repeating atom names, a cycle in the block graph prevents this particular certificate, not necessarily equality of uniform sets. Do not identify certificate failure with logical failure. More general formulas containing tensor above par are not covered: one cannot distribute tensor over meets to flatten arbitrary lower endpoint expressions.

## 5. Sanity check and next steps

Exhaustive finite enumeration, independent of the algebraic proof: 3527 multigraphs on 1-4 labelled vertices, 0-5 edges, edges enumerated as multisets of unordered pairs with loops. For every graph, enumerated all 2^m edge orientations for each possible root and checked the indegree constraints. Compared the all-roots condition to union-find detection of multigraph cycles. Zero mismatches. This checks only the combinatorial proposition; not a verification of execution or uniformity. See companion script if committed.

Open: characterize tight/interval uniformity for cyclic flat graphs and repeated atoms beyond the sufficient certificate; find a focus-independent or focus-specific necessary condition, or show that exact equality is not syntactically decidable. Another next item C5.3 is discrete unbounded scalar foci, to test whether tight completeness can escape the bounded-focus obstruction. Neither is established here. No priority claim, no Lean certification, no independent review; no changes to main or the manuscript. Existing proof nets used as calibration of CIT's intrinsic endpoint algebra, not a reconstruction target for HoTT.
