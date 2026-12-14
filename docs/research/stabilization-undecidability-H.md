# D18 — Uniform decomposition boundedness is undecidable, even on tree-solvable programmes

Status: hand reduction and actually executed local finite checks. No Lean certification, independent mathematical review, or priority claim. Native unrestricted H and the conditional uniform-height conjecture remain open.

Sources: [Part III 977e7271, native H](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/number.tex); [D7](tree-H-undecidability.md); [D13](native-occurs-pcp-H.md); [D17](decomposition-rounds-H.md). Use D17's exact E_0 and E_(k+1) (equivalence closure of linked roots and corresponding children of E_k-equivalent pair parents). Standard infinite PCP undecidability for tuples of nonempty words: https://www.sciencedirect.com/science/article/abs/pii/S0020019015000320 ; https://users.utu.fi/harju/articles/HalHar_inf9.pdf . We use unrestricted finite tile count, NOT the two-tile variant. A fixed-length injective binary encoding of the finite output alphabet preserves equality of infinite words and nonemptiness, so binary output alphabet is sufficient.

## 1. Statement

The property US(P)=exists k Stab_P(k) from D17 is undecidable, even on programmes in which all finite tree matchings are finite-term unifiable, all finite matchings are rational-tree unifiable, selected arguments contain no constants, there is one selected head and at most two literals per clause, all relay arguments linear, and only the terminal one-port clause nonlinear.

There is no computable upper bound in the input programme on the least uniform stabilization index when US holds, even in this promised class. Otherwise D17's fixed-k decision at that bound would decide US.

This does NOT decide H or refute H=>US. Every nonempty relay construction below has legal unsolvable self-links. Thus all constructed programmes fail H, both positive and negative instances of US. The stronger conditional boundedness question under H remains open. The result excludes a total separate US oracle on arbitrary input (even with the stated tree-solvability promise), not a partial procedure that can terminate negatively on native occurs failures.

## 2. Construction

Take an infinite PCP instance of nonempty binary words (u_i,v_i), with at least one tile. Let C_w(x) be the pair pattern whose path to x is the binary word w and whose off-path siblings are independent fresh variables. Use just the following native clauses:

 B_i=[a-((x,y)), a+((C_(u_i)(x), C_(v_i)(y)))]
 F=[a-((h,h))].

There is no start marker. Each tile has distinct x,y and fresh siblings in both contexts. Each instance has fresh variables. Distinct identical tiles can be kept indexed or tagged by unselected plain ground items, without changing selected equations. All selected terms use only pairs and variables.

All tile positives partner every tile negative and F. The first claim holds since the negative tile argument is a pair of independent variables; the latter holds because the two independent finite context patterns have a common finite full binary tree instance. These are all possible partners. Every connected matching is a directed path of tiles optionally ending at F, a tile-only directed cycle, or an isolated vertex (loops and parallel cycles included). No two terminal F vertices in a component, since F has only an incoming port.

Every path without F is solvable by wrapping the two tracks forwards from arbitrary initial values; every path ending at F is solvable by taking a sufficiently deep finite full binary tree at F and extracting all track and sibling values backwards. The two tracks have no shared variables before F. All isolated vertices solvable. All matching graphs have rational-tree solution T=(T,T), assign every variable T. But every tile self-link forces x=C_u(x) with nonempty u, hence is finite-term unsolvable.

## 3. Exact decomposition-round count

For a path with n>=1 tiles B_(i1)...B_(in) ending at F, write
 U=u_(in)...u_(i1), V=v_(in)...v_(i1).
The order is reversed because the relays wrap forwards. Let r=lcp(U,V), length in bits of their longest common prefix. Define b=1 if r<min(|U|,|V|) (both words still have a bit and those bits differ), b=0 otherwise (at least one word ends at r).

Claim: the FIRST stable round of this component is
 k_G = 1+r+b.
For a tile path without F the first stable round is 1 if it has any link, 0 for a singleton; for any tile-only cycle it is 1; isolated F has round 0.

Proof in detail: E_0 identifies only whole linked argument roots. Each tile input root is a distinct pair of track variables and each output root a distinct pair of context roots. Nonempty words ensure neither is syntactically equal to any other selected root of that tile. F is its own pair node with two identical variable children. There is no other rigid node in an E_0 class except the two root pairs of one link; variables occur only as proper subterms. E_1 decomposes every root equation. Along each track it identifies each incoming variable with the previous tile's context root (if linked). The outermost output track at F is identified with h, the same for both tracks. No E_1 equality connects the two tracks anywhere else. Off-spine sibling variables are independent, and their E_1 classes are singletons.

For the path, each track now has a chain of pair representatives spelling the reversed concatenation U or V. A track-variable node at a boundary between tile contexts lies in the E_1 class of the corresponding pair representative; it does not add a new pair node. The final node of each spine is an unbound initial variable. The only E_1 class containing TWO non-root pair representatives is the one at F containing the two outermost track pair nodes. The original root pair classes have already had their children decomposed. Thus after E_1, further rounds can only arise by comparing the two spines. At every matching bit they identify the two off-spine variables and identify the next spine nodes at that bit, one round per bit. The next spine node may be a boundary variable, but the E_1 equivalence has already identified it with its unique pair representative when there is a continuation. Until reaching position r, these new merges are between previously distinct classes: spines in a path have distinct pair occurrences and no variable is shared between different spine positions. At position r:
 - if one or both words end, at most one of the newly identified nodes is a pair, so decomposition stops;
 - if both continue, their next bits are different. One more decomposition identifies each next spine node with the other's independent off-spine variable. Neither resulting class contains two distinct pair representatives, so there is no further decomposition.
Hence exactly 1+r+b rounds. This reasoning also works if identical local subterms are interned: all spine and sibling variables are fresh in the relevant positions; the only repeated variable inside one argument is h in F. No rigid subterm is shared in a way that adds an equality shortcut. In a tile path without F or a tile cycle, after the first root decompositions each track class has at most one non-root pair representative, even when a variable is equated with a context containing itself. There is no equality joining different spine positions, and the E_0 root pairs have already decomposed. Therefore stability at round 1 (or 0 for no links) follows, despite unsolvability of the cycles.

Consequently US(P) holds exactly when the common-prefix lengths lcp(u_(j1)...u_(jn),v_(j1)...v_(jn)) over ALL finite nonempty tile sequences j1...jn are bounded. Disconnected matchings take the maximum of the component stabilization indices. D17 already proves equivalence of uniform stability on trees and on arbitrary graphs; here the explicit cycle analysis also gives it directly.

## 4. Infinite PCP and unbounded common prefixes

If an infinite PCP solution exists, its finite prefixes of n tiles have equal initial letters through the length of their shorter concatenation. That length is at least n, so common-prefix lengths are unbounded.

Conversely suppose common-prefix lengths are unbounded. Let L be the maximum length of any tile word, finite and >=1. For every m choose a finite sequence whose common prefix has length >=m L. It has at least m tiles, because shorter sequences cannot produce that much output. The first m tiles on each side produce at most m L letters, all agreeing for the shorter word; the two concatenations of those first m tiles are therefore prefix-comparable. The same holds for every shorter prefix of that sequence. Form the finitely branching prefix tree of tile sequences with prefix-comparable concatenations. Prefix comparability is inherited by prefixes (a mismatch cannot disappear by appending words). The tree has nodes of every depth. By König's lemma it has an infinite branch. Both output lengths along the branch tend to infinity (nonempty tiles), and every finite position eventually belongs to the common prefix. The branch is an infinite PCP solution.

Thus US(P) iff the infinite PCP instance has NO infinite solution. Undecidability follows. There is no need to claim any precise arithmetical-hierarchy classification here. For a given k, Stab(k) is still decidable by D17; enumerating k semidecides US. The new theorem concerns existence of an unknown finite bound, not fixed-k stability.

## 5. Consequences and scope

(a) There is no computable general threshold function B(P) such that if US(P) holds then Stab_P(B(P)) holds. Such a function together with D17's fixed-bound test would decide US. This includes functions of the entire finite input programme, not merely its size or syntax depth.

(b) Neither tree-solvability nor rational-tree solvability is a sufficient promise for deciding US. In particular, the conditional H hypothesis of D17 is mathematically substantive: a positive proof must exploit finite-term solvability of cyclic matchings as well. D18 cannot be used as a counterexample to H=>US or to unrestricted H decidability.

(c) Standard monadic Datalog/MSO boundedness theorems over trees are not directly applicable. D17's iterated equality predicate is binary (with equivalence closure inside each round), and fixed-k MSO definability does not establish uniform boundedness decidability. See https://lmcs.episciences.org/1225 (monadic least-fixed-point recursion) and https://research.ibm.com/publications/decidable-optimization-problems-for-database-logic-programs (contrast monadic and general binary Datalog boundedness). Our lower bound is specific to the native decomposition operation, not a direct corollary of general binary Datalog undecidability.

(d) The exact round formula distinguishes arbitrary long propagation from arbitrary many decomposition rounds. For the one-tile instance (0,1), all paths ending in F stabilize at 2, all cycles stabilize at 1 but fail H. For (0,00), stabilization indices grow as n+1 on n-tile paths ending at F, because the infinite outputs are equal, despite there being no nonempty finite PCP solution. For (01,01), indices grow as 2n+1. This isolates the infinite-word comparison rather than finite PCP equality.

Next target: determine whether US can be decided under the stronger PROMISE that every rank-one matching is finite-term solvable, or prove H=>US using that promise. D5 implies this promise together with tree solvability is H; D18's programmes violate it immediately. A new argument must exploit this distinction, rather than invoke a general boundedness theorem or repeat the same relay construction.

## 6. Actual finite verification

Ran final Python check_H_stabilization.py locally using seed 687: 200 random two-tile binary instances of nonempty words of length <=2, all nonempty sequences of length <=4 (6000 sequences); 30 further explicit controls from (0,00),(0,1),(01,01), lengths 1..10. For all 6030 sequences compare independent iterative equivalence/decomposition closure with exact formula for terminal paths and round predictions for open paths and cycles. Independent first-order substitution with occurs check also verifies every terminal/open path solvable and every cycle unsolvable. 18,090 component cases, zero discrepancies; maximum observed first stable round 21. This tests the exact finite formula and cycle/path classification, not infinite PCP undecidability or a uniformity algorithm. Hand proof gives the universal equivalence.

No main or manuscript edits. Independent review, Lean certification and priority comparison pending.
