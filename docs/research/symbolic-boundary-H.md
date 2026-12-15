# D23 — Exact symbolic boundary saturation and cofinal certificates

Status: hand proofs, actually executed finite tests. No Lean certification, independent review, or priority claim. Unrestricted H and UH remain open. Rather than another syntactic sufficient fragment, this gives an exact symbolic algorithm for every fixed height and an equivalent finite-certificate formulation of the unrestricted boundedness conjecture.

Sources: [native H, Part III 977e7271](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/number.tex), [D5](low-cycle-witness-H.md), [D6](uniform-height-H.md), [D17](decomposition-rounds-H.md), [D18](stabilization-undecidability-H.md), [D21](multisource-H.md), [D22](layered-support-H.md). Use all finite partial disjoint native partner matchings and the ORIGINAL separately-renamed partner table, including possible within-instance links. Trees here have instance cycle rank zero. Height of a pattern treats variables as leaves of height zero. No restrictions on argument syntax, supports, or source count.

## 1. Exact one-port boundary language

For each selected template port p, let B_p be the set of alpha-equivalence classes of patterns sigma(t_p) obtained as follows: take ANY finite soluble matching tree, root it at an instance of p's clause, leave p unmatched (reserved), and apply an idempotent most general unifier sigma of the tree equations. Use canonical first-occurrence numbering of residual variables. Fresh variables per instance. This set includes the singleton argument pattern. The pattern is unique up to renaming, by mutual factorization of MGUs. Its ground instances are exactly possible values at the boundary, by MGU factorization and grounding residual variables absent from the projection. The same factorization works with non-ground substitutions, using fresh external parameters.

There is an exact finite-rule, potentially infinite-state saturation for these languages. At state p of clause i choose, independently for every other port q of i, either no link or a child state r with q~r and one pattern Q in B_r. Use fresh variables for EACH chosen child pattern. Unify root arguments t_q with the chosen Qs simultaneously. On success insert the canonical MGU image of t_p in B_p; on failure record an actual unsolvable tree (or omit failed combinations if enumerating only soluble trees). Start with empty sets and the empty-child choices. No partner is silently removed because a specialized summary fails to unify with a parent. Each successful derivation has a concrete realizing tree, stored via pointers to the child derivations. Conversely induction on tree height gives every soluble rooted tree's summary. The local equations are exact: child internal solutions factor through their disjoint MGUs, and the boundary equations are the only equations connecting children to the parent.

## 2. All tree failures and exact minimum height from pairs

Let H_tree mean every finite tree-shaped matching soluble. Then
 H_tree iff for every original partner pair p~q and every P in B_p, Q in B_q, the separately-renamed patterns P,Q unify.
Forward: glue fresh realizing trees along their reserved ports. Reverse: if a tree fails, take a minimal unsolvable connected tree (minimum edge count, or repeatedly remove edges until every proper connected subtree soluble). It has an edge, since singleton no-equation systems are soluble. Cut any edge. Both sides soluble and their boundary patterns incompatible, else MGU factorization would extend a shared value into both sides. This criterion uses all B_p even on inputs violating H_tree. A failed local saturation rule also directly witnesses not-H_tree.

For compatible P,Q write P meet Q for their common MGU pattern (apply an MGU of P=Q to either). Not a lattice operation on all patterns: incompatible pairs have no meet. The exact possible values at a matched root of a soluble tree are instances of this common pattern, by cutting its link. At an unmatched root the possible values are instances of an element of B_p. The least height of any instance of a pattern is its syntactic height, attained by grounding all its variables with nil.

The simultaneous minimum maximum height of ALL selected roots of a soluble tree equals the maximum of their individual minimum heights. Proof: take a global idempotent MGU; its images of all selected roots have minimum heights simultaneously, achieved by the SAME substitution setting every residual variable to nil. No trade-off between roots is needed. This fact is essential: gluing arbitrary individually minimal boundary assignments would not prove simultaneous minimality.

Consequently define d_sol(P) as the supremum of minimum selected-root heights over SOLUBLE finite matchings (0 if no selected roots). Then exactly
 d_sol = sup( {0} union {ht(P): P in B_p} union {ht(P meet Q): p~q, P in B_p, Q in B_q, P,Q compatible} ).
First prove this over trees by the root/cut argument. Every free pattern is attained by a realizing tree; every compatible pair by the tree gluing. To extend to ALL soluble matchings use D6: any height-d failure lifts to a finite tree witness, and if the original matching is soluble, the lifted matching is soluble by copying that solution along the local cover. Thus a uniform bound on soluble trees is exactly a bound on soluble graphs. This requires no cycle-solvability hypothesis.

## 3. A new exact characterization of uniformity

There are finitely many patterns up to alpha-renaming of height <=d over the finite input constants (MGUs introduce no new constants). Hence the following are equivalent, WITHOUT assuming H:
 - every soluble finite matching has a uniformly bounded minimum solution height;
 - every soluble finite matching tree has a uniformly bounded minimum solution height;
 - every B_p is finite.
The implication from finiteness follows by section 2: finite family gives finite heights for all compatible joins. The converse follows since all patterns realized by soluble trees have height at most the uniform bound.

Moreover H iff H_tree AND every B_p finite, *if* the uniform-height conjecture H=>UH holds. The proved unconditional statement is
 UH iff H_tree AND every B_p finite.
For the reverse use section 2 and D6; forward is immediate. In particular if H_tree holds but H fails (only cyclic failures), the B_p cannot all be finite. Under H, the conjecture is now equivalently finite generation of these boundary languages by the exact saturation. This is different from the earlier condition Stab(k); it tracks the actual MGU patterns, not decomposition depth.

## 4. Symbolic decision for H_d and exact height on successful saturation

Given d>=0 run the exact saturation while checking:
 (i) any failed local unification => reject;
 (ii) any new free pattern of height >d => reject;
 (iii) for every original partner pair and every pair of current patterns, independently renamed, require compatibility and common MGU pattern of height <=d; otherwise reject.
Each rejection has a realizing finite tree witness (construct the root with realizing children, or glue two realizing trees). A failed unification is a witness against H; an excessive height alone is a witness against H_d, not H.

If no rejection, all current patterns are height <=d. Let C0=#input constants (include nil harmlessly), N=#selected positions, Delta=max selected arity, n_d=2^(d+1)-1. A crude bound on patterns per port is F_d=(2+C0+2^d)^n_d, encoding absent/pair/constant/canonical variable index at every possible address. Thus at most N F_d insertions; synchronous saturation stops after at most N F_d+1 rounds unless rejected. At stable state all tree summaries reached, no minimal tree clash by (iii), and the exact formula in section 2 yields H_d. By D6 this is an exact total algorithm for H_d without enumerating ground term domains or subsets of assignments. Witness trees have bounded derivation height, and joining two adds only one link (coarse height <=2(N F_d+2)); no efficiency claim optimal. Enumerating child choices can still be very expensive, especially at high arity.

If instead run without d cutoff, halt positively when finite stable closure and all compatibility tests pass. Compute the least uniform height d exactly as max of free and joined pattern heights. This positive termination occurs iff UH, not yet known iff H. Local/pair failure may terminate negatively; otherwise dovetail ordinary negative enumeration of D5 rank-zero/one witnesses to handle H false. Height-only overflow at an externally chosen cutoff cannot be reported as ordinary H failure. There is no unconditional total unknown-bound algorithm.

The join test matters: P=(x,(x,c)), Q=((y,d),z) each have height 2; their common MGU pattern is ((y,d),((y,d),c)), height 3. A bound on each free pattern height alone does not give the same bound on matched roots.

## 5. Finite cofinal certificates and exact pruning

For patterns on one port define P <= Q when Q is a syntactic substitution instance of P (up to fresh alpha-renaming); Q is MORE restrictive. A finite certificate consists of families A_p, such that:
 - the empty-child pattern has an instance in A_p;
 - for every local choice of children from their respective A_r (or no child at each allowed port), the local unification succeeds and its projected MGU pattern has an instance in A_p;
 - every original partner pair of families is pairwise unifiable;
 - every family pattern and every compatible joined pattern has height <=d.
The first requirement is also included in the second for empty choices. The families need not be exactly the reachable patterns. No hidden ground domain or weights.

Soundness: by induction on soluble rooted trees, and simultaneously proving solvability of every rooted tree with a reserved port, its actual boundary MGU pattern is more general than some A_p pattern. In the induction replace each actual child summary by a more restrictive A_r instance. The certificate's successful local equations give an actual solution (extend through child MGUs), and the projected pattern of the restricted equations is an instance of the actual projected MGU, by factorization. Taking the further A_p instance preserves this. For a whole tree with an edge, cut it and apply induction to both halves; the pair of more restrictive patterns unify by certificate, so the tree unifies. Singletons trivial. Free root heights are <= heights of their covering patterns, and matched root minima are <= heights of joined covering patterns: any solution of the stricter pair is a solution of the original pair. Global MGU realizes all minima simultaneously. D6 gives H_d. Completeness if H_d holds: take A=B, finite by section 3. Thus existence of such finite certificate at some d iff UH.

In exact saturation one may keep only maximal (most restrictive) currently reached patterns under <=. For each removed P retain a realizing Q that is its instance, or a further surviving instance. This pruning is sound for the positive closure/compatibility criterion above. All kept patterns are realizable, so negative witnesses remain sound. At bounded d, the down-closures of kept antichains in the finite height-d pattern poset increase monotonically: every new maximal set dominates the old. Once stable, the cofinal certificate conditions hold. Therefore the pruned algorithm is also total for H_d, and if it succeeds its maximum free/joined pattern height is EXACTLY the least uniform height, not merely an upper bound: certificate gives upper bound and realizing patterns/joins give lower bound. Do not discard more restrictive patterns in favor of more general ones; that would be unsound for universal failure detection. No claim that pruning always saves states or solves unknown-bound termination.

This is a finite symbolic alternative to D6's powersets of finite root assignments. It also isolates a potential new route to the conjecture: prove existence of a finite cofinal invariant under H, rather than try to bound every deterministic source count or separator depth. Under H, an invariant of the above sort is equivalent to UH, so merely proposing such an invariant is not a resolution.

## 6. Actual local verification

Executed /tmp/check_H_symbolic_boundary.py, seed 692, 400 random finite programmes (1–3 clauses, 1–3 ports, arbitrary depth-1 terms with two variables and two constants, two heads/signs), d=0,1: 800 comparisons of exact symbolic solver, cofinal-pruned solver, and independent finite-ground-domain D6 saturation. All agree. At d=0: 52 stable positives,348 summary-height negatives. At d=1: 344 stable positives,42 summary-height negatives,13 local-clash negatives,1 join-clash negative. All negative results in both symbolic solvers reconstruct concrete witness trees and independently check minimum height or unsolvability using a separate term-quotient algorithm. On positives, both symbolic algorithms compute the same exact least height. Max 4 synchronous rounds, max 12 retained patterns in unpruned stable sets; pruning saves 70 retained patterns summed across positive comparisons. Controls: recurrent incomparable supports (D21) min uniform height 2; alternative compatible partner constraints min height 1; shared-variable tree clash; cyclic growth with height-5 unfolded witness at cutoff4; matched join raising height2 to3. These tests do NOT establish H for every random programme or universal termination, and no entire unknown-bound search was run. Proof above is the unbounded result. Independent review, formalization and full literature priority comparison outstanding; no main or manuscript edits.
