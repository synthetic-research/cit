# D13 — Native prefix-growth witnesses and tree-only occurs failures encode PCP

Status: hand proofs and actually executed local finite checks. Native unrestricted H and D6's uniform-height conjecture remain open. No Lean certification, independent review, or priority claim.

Sources: [native H, Part III 977e7271](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/number.tex), [D7](tree-H-undecidability.md), [D11](folding-nonlinear-H.md), [D12](constrained-folding-H.md). Use separately-renamed finite-term native partnerhood, partial disjoint matching, including within-instance links. The reduction uses binary PCP with nonempty tile words; see [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Post_correspondence_problem), [Cslib formalized binary PCP](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/PostCorrespondence/Undecidable.html). No claim about optimal fixed tile count.

## 1. Statements

(a) Existence of a finite tree-shaped partner matching whose equations fail the occurs check is undecidable, even when every selected term uses ONLY ordered pairing and variables, one selected head, and at most two literals per clause. All matchings of the constructed programmes have rational-tree solutions and no constructor clash. The ordinary H_tree predicate is therefore undecidable even on this constant-free class.

(b) Existence of a foldable closed trace with native prefix-replacement normal form r w -> s w for proper-prefix-comparable r,s, restricted to an input regular language of native trace labels, is undecidable. The same construction gives (a) and (b). Unlike D12's externally supplied arbitrary CFL, the unbounded address operations here are genuine native subtree equalities; the external constraint is only a regular trace scheme. The scheme uses a two-pass traversal and a final same-port sharing turn. Every successful trace is realized in a tree matching.

Neither statement proves ordinary native H undecidable: each tile has an unrelated legal self-link with an occurs failure. Removing that source of false positives remains an open obligation for a full reduction.

## 2. Terms and partner table

Encode binary letters by e(0)=00, e(1)=01, extended homomorphically. For address alpha, C_alpha(t) is a binary term with t at alpha and fresh independent variables for all siblings (D7). Distinct terminated addresses e(U)1 and e(V)1 are prefix-incomparable. Let z occur in both markers below; all other variable occurrences in contexts are fresh.

For tile words (u_i,v_i) use one head a, with clauses
 S=[a+((C_1((z,z)), C_1(z)))]
 B_i=[a-((x,y)), a+((C_e(ui)(x), C_e(vi)(y)))]
 F=[a-((h,h))].
Use fresh x,y per tile; siblings distinct from them and from each other. No constant appears in a selected argument. Distinct identical tile configurations may be indexed, or distinguished by unselected plain ground tags if needed (do not affect H).

Actual native partners are S->B_i, B_i->B_j, B_i->F (positive to negative), all such pairs. S->B_i and B_i->B_j are compatible because the negative tile root is a pair of independent variables. B_i->F is compatible because the two positive context patterns on independent variables admit a common sufficiently deep full finite binary tree. S->F is NOT a partner: equating S's two tracks forces (z,z)=z by decomposition at address 1. No other pairs have opposite signs.

Every concrete connected matching is an oriented path, singleton or tile-only directed cycle, since each instance has at most one positive and one negative port. All matching equations, even cycles, have a rational-tree solution by assigning every variable the same regular infinite term T=(T,T). There is no constant or conflicting constructor in any quotient, and finite-term unification can fail only by an occurs check.

## 3. Exact tree reduction

For a nonempty sequence i_1,...,i_k along an S-to-F path, put U=u_(i_k)...u_(i_1), V=v_(i_k)...v_(i_1). The order is reversed because every relay wraps its incoming track in a new context. Eliminating intermediate track variables by the tile equations gives two patterns that must agree at F:
 C_(e(U)1)((z,z))
 C_(e(V)1)(z).
All siblings are independent. If U=V, decomposition gives (z,z)=z, impossible for finite terms. If U!=V, the two marked addresses are prefix-incomparable. Assign z=nil (a ground constant allowed in the solution, not present in selected arguments); realize both markers at their disjoint addresses in one finite binary tree, filling unspecified leaves with nil. This common instance yields all track and sibling values by subterm extraction, reversing the elimination, so is an actual unifier. Thus the path fails exactly on a PCP solution (reverse the chosen index sequence when passing back to PCP).

Paths without F admit finite solutions by choosing initial incoming values (respect S if present, z=nil) and wrapping forwards, assigning siblings nil. Paths ending at F without S admit finite solutions by choosing a sufficiently deep full finite binary tree at F, extracting preceding track values backwards along the two context paths; the tracks have independent variables. Isolated vertices have no equations. No direct S->F link is legal. Therefore the ONLY unsolvable tree matchings are full S-to-F paths whose tile sequences solve PCP. All their failures are occurs failures, not clashes. This proves (a) and implies no computable bound on the smallest tree occurs witness, when one exists. The complement universal tree condition is co-r.e. and undecidable; the existential witness condition is r.e. by finite enumeration.

## 4. Actual native growth trace with only regular shape restriction

Use D11 trace labels and prefix-replacement composition. Fix the regular scheme:
- Start at S's positive port; traverse a nonempty sequence of tiles forwards, entering each negative port and exiting its positive port via the variable x on the LEFT track.
- Enter F, turn within its one port using repeated variable h from left child to right child.
- Traverse a nonempty sequence of tiles backwards, entering each positive port and exiting its negative port via variable y on the RIGHT track.
- Return to S's positive port, then share from the occurrence of z at address 11 to the occurrence of z at address 010. Stop at that same port.
Require endpoints identified (in fact folding forces this without the explicit requirement). The regular scheme constrains only phases and native port/sharing labels, not any equality of tile sequences, address words or lengths.

Folding forces the return sequence to be exactly the reverse of the outward sequence by the D12 one-port return argument. It is realized by the corresponding simple chain. A mismatched type or number of visits cannot pass folding. Each actual matching edge preserves the address. The local native sharing transitions are:
 forward tile i: 0 w -> 0 e(u_i) w;
 F turn: 0 w -> 1 w;
 backward tile i: 1 e(v_i) w -> 1 w;
 final S turn: 11 w -> 010 w.
These are actual variable-occurrence equalities of the displayed native terms, not an externally specified stack grammar.

For a foldable trace, the forward sequence gives combined prefix 0 -> 0 e(U); the reverse traversal pops e(V) on the right. Compose with the F turn and final S turn.
- If U=V, the normalized prefix map is 01 w -> 010 w. The range properly extends the domain, and the closed trace forces the subtree at 01 equal to its child at 010. An occurs failure.
- If e(U),e(V) incomparable, composite domain empty.
- If V is a proper prefix of U, write e(U)=e(V)e(R) for nonempty R; the remaining e(R) starts with 0, whereas final S sharing requires 11 (right track followed by 1). Domain empty.
- If U is a proper prefix of V, write e(V)=e(U)e(R); the normalized map is 0 e(R)1 w -> 010 w. These prefixes are incomparable (their second bits differ). No growth certificate.

All cases are exhaustive because e uses fixed-length injective blocks. Consequently the scheme contains a foldable native proper-prefix-growth trace iff the PCP instance has a solution. This proves (b). The fixed terminal address 1 is essential to avoid false matches at strict word prefixes.

The theorem is strictly about regularly RESTRICTED native witness search, unlike D12's regular constrained folding with address operations ignored or bounded. There is no contradiction with that decidability theorem: intermediate address lengths here are unbounded. Nor does this show the unrestricted native witness language has undecidable emptiness. Regularly selecting one family of witnesses can discard unrelated witnesses; our reduction relies on doing so.

## 5. Precise blocker for ordinary H

Each tile's own positive and negative ports are partners; joining them inside one instance forces x=C_e(ui)(x), y=C_e(vi)(y). For nonempty words this is an occurs failure even if PCP has no solution. In fact every tile-only directed cycle has this problem by composition along the left track. Thus ordinary H is false for ALL constructed nonempty PCP instances. The reduction cannot show undecidability of ordinary H, does not refute H=>UH, and does not show arbitrary native occurs-check witness existence undecidable. It shows that even restricting to constant-free terms, rationally unifiable graphs and tree-shaped failures is not a route to a total standalone decision for occurs failures. A future native reduction must remove the spurious cyclic failures, rather than merely hide them with a regular filter.

## 6. Executed checks

Ran Python check_H_occurs_pcp.py locally (seed 682): 200 random two-tile instances of nonempty binary words length<=2; all nonempty sequences of length<=4; three explicit controls (proper prefix each way, two-tile equality with reversed order). Tested 6003 sequences. Independent finite-term substitution with occurs check on four endpoint choices per sequence: 23733 solvable paths, 279 unsolvable paths. Native prefix composition: 279 proper-prefix-growth and 5724 negative. All 6003 relay cycles unsolvable. Total 36018 component/trace comparisons, no discrepancies against predictions. Also checked the S/F nonpartner and S/tile, tile/F compatibility. These are bounded checks, not proofs of undecidability or all partner matchings. The trace script computes the prefix maps for the forced reverse sequence; folding of mismatched sequences was proved and separately checked in D12, not rerun here. The rational-tree claim follows from the explicit T solution; no rational-tree solver needed.

No main or manuscript changes. Independent review, formalization and priority comparison remain pending. Next: seek a construction where a repeated-word comparison is enforced by native term equations but every unwanted cycle is finite-term solvable, or establish a theorem that rules out such a construction under H. The key restriction is now the absence of spurious occurs failures, not the ability of native address operations to perform word comparison.
