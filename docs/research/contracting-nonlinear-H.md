# D9 — Contract bounded internal components before testing H

Status: hand proof plus actually executed local tests of concrete contraction and a small gadget enumeration. Not Lean certified or independently reviewed. Unrestricted H and the unrestricted uniform-height conjecture remain open.

Sources: [native condition H, Part III 977e7271](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/number.tex), [D6](uniform-height-H.md), [D8](linear-address-H.md). All finite partial disjoint matchings of separately-renamed-apart native partners, including self-links. No claim about preservation of weighted execution.

## 1. A false positive for naive nonlinear address reachability

Let c,d be distinct constants. Take [a+((x,x))] + [a-((c,y))] + [a-((z,d))]. Both positive-to-negative partner pairs are legal. Every matching consists of single edges or isolated vertices and is solvable; H_1 holds. An automaton that permits same-port sharing turns and then freely chooses a new partner has a path carrying c from the first negative's left child to the positive's left child, turning to its right child by repetition of x, then reaching the second negative's right child d. This is spurious: the path uses two different partners of one occupied literal occurrence. The same-port turn is valid, forgetting partner choice is not. This example refutes that extension of D8 even at bounded term depth, not D8's stated linear theorem.

## 2. Internal/external partner partition

Compute the finite native partner table R on template positions. Choose an arbitrary symmetric subset I of R as internal; the remaining allowed links E=R\I are external. The partition is on partner pairs, not necessarily on individual positions. One convenient choice uses a subset of executed heads. A concrete matching decomposes into connected components of its internal links, including isolated vertices. Each component contains disjoint links and has a definite set of unused ports.

There is an exact effective test for whether sizes of connected internal components are bounded uniformly over all partial matchings:
- Construct the D1-style two-phase graph with internal partner transitions (p,0)->(q,1) for (p,q) in I, and turn transitions (p,1)->(q,0) for DISTINCT positions p,q of the same clause, regardless of whether they share variables.
- If the graph is acyclic, every concrete internal component is a tree, because a loop, parallel-edge cycle or ordinary cycle would project to a closed alternating walk. Each simple path projects to a directed walk with at most 2N-1 edges, hence at most N actual links, for N selected positions. Maximum degree at most Delta=max number of selected positions per clause. Rooting at any vertex yields size <= B=sum_{k=0}^N Delta^k (convention 0^0=1).
- Conversely, a directed cycle alternates internal links and distinct-port turns. Repeat it as a path with fresh endpoint instances and one fresh instance per turn. This is a legal connected partial internal matching of unbounded size. No unifiability requirement here, because H quantifies over all partner matchings including unsolvable ones. Thus acyclicity is equivalent to uniform size boundedness of the internal components.

This graph uses no terms beyond the original partner table, and no equal-variable criterion on turns. Port disjointness, not unification, is what makes the component bound valid.

## 3. Finite gadget enumeration and contraction

Assume the internal graph is acyclic. Enumerate all connected internal partial matching gadgets up to B vertices, with their clause indices, literal positions and links, including isolated singletons. This is finite up to renaming/copy indices. Can instead enumerate rooted trees with a reserved parent port via the acyclic graph, choosing at each remaining port no child or one permitted child. Retain each gadget's unused ports that have an external partner in E; these are its exposed ports. Other unused ports are hidden. No external link is allowed at an occupied internal port.

If any gadget's internal equations are unsolvable, it is itself a legal counterexample to H, and the procedure stops negatively. Otherwise solve its internal equations by an ordinary finite-term MGU sigma_G on variables of fresh copies of its instances (the usual solved substitution, preserving any variables not bound by it). Construct one decorated template per gadget G: for each exposed port p, keep its sign/head and replace its argument t_p by sigma_G(t_p). Retain the origin template position p on every exposed port. Repeated clause copies and repeated original position labels within a gadget are distinguished.

Define the decorated allowed-pair table E' by original origins: decorated ports are allowed to pair iff their origins belong to E, regardless of whether the substituted arguments are still unifiable. This is essential. Recomputing the partner table from decorated syntax and dropping newly incompatible pairs could erase actual counterexamples. Check every E' pair with variables separately renamed apart. If one is now incompatible, take fresh copies of the two realizing gadgets and join the exposed ports: a legal native counterexample. Otherwise E' is a subrelation of the ordinary partner relation of decorated templates. Do NOT add extra compatible pairs either. Such pairs may correspond to internal edges or forbidden original origins. Use exactly E'.

## 4. Exact reduction theorem

After checking all internal gadgets, H for the original programme is equivalent to H for the decorated programme with the specified table E' (the latter is a universal unifiability predicate with prescribed allowed links).

Forward: any decorated partial matching expands into fresh concrete copies of its gadgets, with the specified internal links and original external links. All used ports are disjoint by construction, including an external link within one decorated gadget; the latter joins distinct exposed ports, even if on the same original instance. Every external link is a native partner because E' is defined by original origins. If the expanded equations are unifiable, the unifier factors through the disjoint union of the internal MGUs, by the defining property of most-general unifiers. The factor substitution unifies the decorated equations. Thus any decorated failure expands to a native failure.

Backward: given any original concrete matching, its internal components are among the enumerated gadgets. Collapse each to its template and preserve all external links, including those within a component, which become decorated self-links. Internal equations have MGUs by the preliminary check. External equations after applying their disjoint MGUs are exactly the decorated equations. If these are solvable, composing the substitution with the internal MGUs solves all original equations. Hidden variables not used by an exposed argument can be freely assigned after factorization. This establishes equivalence. An undecorated clause without any selected literals or a gadget without exposed ports poses no issue: its internal equations were checked already.

## 5. Consequence for uniformity and decision

If every decorated exposed literal argument is linear, apply D8 to the decorated programme with the prescribed symmetric E' table. D8's proof uses only that each traversed partner edge is allowed and concrete port usage is disjoint; it works for arbitrary restricted tables, including our compatible E'. Its pumping and clash witnesses expand into legal native matchings via the theorem. Thus H is decidable for this fragment, with no extra assumptions on repeated variables INSIDE gadgets. The reduction itself may be large; no polynomial-time bound in the original input is claimed. D8 remains polynomial in the explicit decorated input.

Moreover the D6 uniform-height conjecture holds here. Let K be the maximum syntactic height of ALL original selected argument templates after applying their respective gadget MGUs, over the finite family, including internal and hidden ports. If decorated H holds, D8 gives a uniform ground height d for its exposed arguments. Each residual variable occurring in an exposed argument then has height <=d (it is a subterm); every other residual variable can be set to nil. Composing with the internal MGU gives an original solution of height <=K+d for every selected argument, including unmatched ones. All original matchings are covered. Conversely original H_d implies decorated H_d, by expanding and factoring bounded ground solutions; residual variables in exposed terms can be grounded without changing their values. This also explains why the uniform bound must include the hidden substituted templates, not merely exposed argument height.

Given a programme, the existence of a partition with acyclic internal graph, no unsolvable gadget or exposed pair, and all exposed arguments linear is decidable by finite enumeration of symmetric I subsets (if an unsolvable gadget/pair is discovered, H is already false). This is an effective sufficient class for deciding H, not a necessary characterization. A practical heuristic is to choose internal links incident to nonlinear ports, then check the transformed boundary: solving internal equations may itself CREATE repetitions. One must test the boundary after substitution, not before.

## 6. Example beyond D4, D5.1, D6.1 and D8

Take four clauses:
  C = [a+((x,y)), b+(x), b+((x,c))]
  R = [a-((z,z))]
  L = [b-(u)]
  Q = [b-((v,w))]
where c is ground. Select a,b. Choose I all a links, so internal components are isolated vertices or a C--R pair. The pair MGU identifies x,y,z; the two exposed b arguments become a variable and (variable,c), both linear. All singleton exposed args are linear too. Thus contraction applies. The ordinary programme contains a repeated-variable argument R, actual variable-to-nonground-compound b partners (not D4), incompatible template-level equations since b-(u) partners both b+(x) and b+((x,c)) (not D5.1), and ambiguous b partners of the variable-sharing multiport C (not D6.1). Every actual matching is indeed solvable: set x=y=(nil,nil) in every C copy, take z the same in matched R copies, and independently choose each one-port L/Q leaf's variables to match the attached b value. Isolated leaves get nil variables. H_2 holds; H_1 fails by matching b+(x) to Q and retaining the unmatched b+((x,c)) root, which has height at least 2. This is a small demonstration of the contraction's extra scope, not evidence that arbitrary nonlinear programmes can be reduced.

## 7. Actual computational checks

Locally executed Python script check_H_gadgets.py, seed 679. Generated 3,000 concrete legal partial partner matchings with arbitrary depth-2 pair terms, repetitions, multiport cores and one-port internal leaves; internal head a (bounded stars), external heads b,c. Independently tested unifiability of complete equation systems, then solved internal component equations, substituted and tested external equations. Results:
- 21 internal-component failures (all original failures).
- 1,593 solvable and 82 unsolvable with linear substituted boundary.
- 1,154 solvable and 150 unsolvable with nonlinear substituted boundary.
No discrepancies for the contraction equivalence. Checked the false-positive same-port example and an explicit clash propagated through an internal nonlinear leaf. The example in section 6 enumerated six ROOTED gadget variants (duplicates of the same unrooted gadget are harmless); all exposed arguments linear. A self-link cycle correctly fails the internal acyclicity test. These experiments test concrete contraction, the bounded enumeration on a small example, and the controls; they are not an implementation of full decorated D8 pushdown reachability or an unbounded verification of H.

## 8. Remaining problem

Repeated-variable turns embedded in unbounded internal components are not eliminated by D9. One cannot choose an internal partition and simply contract infinitely many possible components; their boundary substitutions may have unbounded size. No proof of unrestricted H=>UH, no counterexample to it, and no reduction proving native H undecidable. D7's undecidable tree-only/clash-only predicates still preclude relying on a separate unrestricted decision oracle for those properties. The next useful target is a pumping or finite-summary theorem for nonlinear turns that traverse and return through unbounded components, retaining their specific port choices. Standard MGU composition and finite graph arguments used here are not claimed novel; priority comparison, independent review and Lean certification remain outstanding. No main/manuscript edits.
