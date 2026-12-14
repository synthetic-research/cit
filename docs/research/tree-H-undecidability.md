# D7 — Tree-only (H) and rational-tree (H) are undecidable

Status: hand reduction with locally executed bounded computational checks. This does NOT resolve native finite-term (H), or the D6 uniform-height conjecture. No Lean certification or independent review.

Pinned sources: [Part III, 977e7271, Values of the measurement](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/number.tex), [syntax and interactions](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/interfaces.tex), [D5](low-cycle-witness-H.md), [D6](uniform-height-H.md). Use ordinary finite-term, separately-renamed-apart native partnerhood throughout, even for the rational-tree variant of the universal condition. Partial matchings are allowed.

## 1. Statements

Define H_tree: every finite tree-shaped partner matching is finite-term unifiable. Define H_clash: every finite partner matching is free of incompatible rigid labels in its decomposition quotient, equivalently rational-tree unifiable (D5). Both predicates are undecidable, even for one selected literal head, unit weights, at most two literals per clause, and the fixed pairing constructor with two distinct constants. All non-endpoint literal arguments in the reduction are linear; only the start argument repeats a variable.

The construction reduces the complement of binary Post correspondence (nonempty words, nonempty sequence of indices) to each predicate. Classical undecidability: https://encyclopediaofmath.org/wiki/Post_correspondence_problem ; formalized binary PCP undecidability: https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/PostCorrespondence/Undecidable.html . We use undecidability, not an unverified sharper complexity assertion. Both predicates are co-r.e. by finite matching enumeration and the standard finite quotient check. D5 separately implies H_clash iff all tree-shaped matchings are free of clashes; our construction additionally excludes occurs failures on the trees.

## 2. Address coding

Let e be the injective monoid homomorphism on binary words e(0)=00,e(1)=01. The addresses e(w)1 are prefix-free: read two-bit blocks beginning with 0 until the delimiter 1; if one word is a proper prefix of another, the shorter address has 1 at the boundary where the longer has 0. Equality of encoded terminated addresses iff equality of words.

For a bit address alpha define a term pattern C_alpha(t) with t at that address. C_empty(t)=t, C_(0 beta)(t)=(C_beta(t),z), C_(1 beta)(t)=(z,C_beta(t)); every sibling variable z is freshly chosen at its occurrence and is distinct from all other variables, unless a particular hole variable is explicitly shared. Distinct uses of contexts have fresh sibling variables. Composition of contexts along a sequence gives the same path as concatenation, with independent siblings.

For two distinct ground constants c,d, the two patterns C_(e(u)1)(c), C_(e(v)1)(d) with independent siblings are jointly unifiable exactly when u != v. Equal addresses force c=d by decomposition. For different addresses, prefix-freeness means neither marker is an ancestor of the other; construct a finite binary term with pair nodes along the union of their internal address prefixes, the prescribed constants at the two marker leaves, and nil at other leaves. Each pattern matches this term independently. The sentinel is essential: without it a proper-prefix relation would force a constant-pair clash.

## 3. Programme for a PCP instance

Given nonempty tiles (u_i,v_i), use one head a and clauses

 S = [a+((z,z))]
 B_i = [a-((C_(e(u_i))(x), C_(e(v_i))(y))), a+((x,y))]
 F = [a-((C_1(c),C_1(d)))]

Every x,y in a tile are distinct; siblings are fresh and used only in their own context. z appears twice only in S. Every copy of every clause renames all its variables apart from other copies. F uses independent siblings. All are native configurations over ordered pairing and constants; no plain items, no new constructors, no special execution rule.

The separately renamed partner table consists of S -> B_i, B_i -> B_j, and B_i -> F for every i,j, with arrows from the positive occurrence to the negative occurrence. B_i -> B_i is permitted, including within-instance links. There is NO S -> F edge because (z,z) cannot unify with two patterns prescribing different constants at the same address 1. S -> B_i is a partner since its two contexts have no ground marker and independent variable leaves, so they have a common finite full binary-tree instance. B_i positive is a pair of distinct unconstrained variables; it partners all tile inputs and F. This accounts for every possible pair (signs eliminate all others). In particular the reduction never relies on pairing individually nonunifiable positions.

Every concrete partial partner matching is a disjoint union of oriented paths, oriented cycles of tile instances, and isolated vertices. Each instance has at most one incoming and one outgoing edge; S has no incoming edge and F no outgoing edge. A nontrivial connected tree matching is an oriented path (no parallel edges or loops), optionally beginning at S and optionally ending at F. If both endpoints present, at least one tile occurs by the partner table. Other paths may begin/end at unused tile ports. No other component shape is possible even with arbitrary multiplicities and intra-instance links.

## 4. Paths are unsolvable exactly at PCP solutions

Consider a path S -> B_(i1) -> ... -> B_(ik) -> F, k>=1. Decompose its pair-root equations. The two tracks propagate independently through the tile contexts until the equality at S identifies their outer values. Composing the contexts from F backwards gives exactly the constraints on z of matching two patterns:

 C_(e(u_i1 ... u_ik)1)(c)
 C_(e(v_i1 ... v_ik)1)(d).

All sibling variables remain independent, including across the tracks and tiles. This elimination is reversible: a common finite instance of these two patterns determines the intermediate track values by taking their successive subterms and the sibling assignments by reading the corresponding other branches; conversely any unifier yields a common instance. Thus the path is unsolvable iff the tile sequence solves PCP, and the failure is a constructor clash.

Paths without S have independent tracks; choose values at the last positive tile port from F if present, or nil for both holes if absent, and fill sibling variables with nil, then compute the two tracks backwards. Paths with S but without F have two composed patterns with only distinct variable leaves (the final holes are also independent); any sufficiently deep complete finite binary tree with all leaves nil matches both, allowing a common value for z. Isolated instances are solvable. These constructions prove all other trees finite-term unifiable, not merely the absence of obvious clashes.

Hence H_tree(P_PCP) iff the PCP instance has no nonempty solution. The map from a finite binary PCP instance to this finite native programme is effective. H_tree is undecidable. As an immediate corollary there is no computable bound, in programme size or the programme itself, on the smallest unsolvable TREE witness when one exists. Otherwise bounded enumeration with ordinary unification decides H_tree.

## 5. Cycles distinguish ordinary and rational (H)

A cycle consists only of tile copies. Every tile context contains only pair nodes and variables. Assign every variable the same rational full binary tree T=(T,T), represented by a single cyclic pair node. Every literal argument then has value T, so all cycle link equations hold in rational trees. For a complete path the PCP clash is still impossible in rational trees (distinct constants at the same finite address); all other paths already have finite solutions. Thus H_clash(P_PCP) iff PCP has no solution. H_clash undecidable, and there is no computable bound on the smallest clash witness even among arbitrary matchings (a bound would decide H_clash by finite enumeration). By D5 the clash witness can be a tree.

In contrast every tile B_i has a legal native self-link, equating its positive root (x,y) with its negative root (C_(e(u_i))(x),C_(e(v_i))(y)). Since both words are nonempty, this forces a variable equal to a proper term containing itself. No finite solution. Thus ordinary H is FALSE for every nonempty PCP instance in the reduction, independently of PCP solvability. We must NOT claim this proves ordinary H undecidable or provides a counterexample to H=>UH. It is a sharp obstruction to separating off the tree or constructor-clash subproblem as an independent total decision step. Any full H algorithm must exploit the simultaneous presence of occurs-check obstructions (or other restrictions) rather than assume an independent decision oracle for clashes.

This also clarifies D6: each fixed height H_d is decidable, but H_tree (unbounded individual solutions) is not. The constructed programmes all fail H_d for every d, since arbitrarily long tile paths demand arbitrary depths, even with endpoints absent. Consequently H_tree is strictly different from existence of a uniform bound, and the undecidability of H_tree alone gives no answer to the uniform-height conjecture conditional on H.

## 6. Executed verification

Local standard-library Python script check_H_pcp.py, seed 677, 200 random two-tile PCP instances with nonempty binary words of length <=2; enumerate every nonempty sequence of length 1..4, and compare predicted PCP result with direct decomposition quotient unification (finite and rational variants) for all four endpoint options and the cycle. Two additional controls: proper-prefix non-solution and a solution using two different tiles. Tested S/F nonpartner separately. Observed 23,685 solvable paths, 323 unsolvable paths, 6,002 cycles (all finite-term unsolvable and rational-tree solvable), 30,010 component checks, no discrepancies. The hand proof is the theorem; bounded tests do not establish undecidability. Reproducible script next commit.

The reduction uses standard PCP and rational unification ingredients; no priority claim for this formulation. No changes to main or manuscripts. Next: seek a way to encode arbitrary comparison chains while eliminating automatic self-link occurs failures, OR prove the D6 implication under the hypothesis that ALL cyclic matchings are finite-term unifiable. The unrestricted native problem remains open.
