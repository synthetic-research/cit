# D1 — Condition (H) in the variable-or-ground fragment

Hand proof, computational cross-check, not Lean certified. The unrestricted decidability question remains open.

Pinned source: [Part III 977e7271, Values of the measurement](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/number.tex), and [Syntax and interactions](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/interfaces.tex). (H) quantifies over ALL finite matchings joining partners, including incomplete matchings and links within one instance. The selected set A is fixed. No requirements on degrees or weights are needed for (H) itself. The argument of every literal on A must be a variable or a ground term (arbitrary finite depth). Terms and items not selected by A do not enter the matching equations.

## Theorem

Let P be the finite set of positions on A, N=|P|. Form a directed two-phase graph with 2N vertices (p,0),(p,1). Add (p,0)→(q,1) iff p,q are partners as in Part III: same head, opposite sign, arguments unifiable with variables renamed apart. Here this means at least one argument is a variable or both are the same ground term. Add (p,1)→(q,0) iff p≠q are positions of the same clause index with the same variable argument. These edges have no condition on literal head or sign. (H) fails iff some (p,0) with ground argument c reaches some (q,1) with ground argument d≠c.

Proof (necessity of graph conflict): in any actual partner matching, all equations are variable-variable, variable-ground or ground-ground (the last pair necessarily has identical ground terms). Identify each variable by its instance, and each ground term by its syntax. The equations are solvable iff no component of the equality graph contains two distinct ground terms. If no conflict, assign each variable in a component its sole ground term if present, otherwise a representative free variable; extend by identity outside these variables. Conversely distinct ground terms cannot be equal under any substitution. In a conflicting component choose a shortest equality-graph path between distinct ground vertices with no ground vertex internally (choose the endpoints along a path with consecutive distinct ground vertices). Its edges are matching links, and at each intervening variable the two incident links use different literal occurrences in the same instance, since the links are distinct and the matching is disjoint. Their position labels are distinct (one occurrence of each position per instance). Thus the path projects to the indicated two-phase walk. Internal ground vertices are unnecessary; they would themselves supply a nearer conflict. This reasoning handles links within one instance without special assumptions.

Proof (sufficiency of graph conflict): take a shortest accepting graph path, starting in phase 0 and ending in phase 1. For each internal variable-sharing edge create a fresh instance of its clause index with the two specified distinct positions. Use fresh endpoint instances for the ground positions. Join the appropriate occurrences by each successive partner edge. All links join partners, and are disjoint: each internal instance uses just two distinct positions and each endpoint just one. Fresh instances ensure disjointness even if the projected positions or clause indices repeat. This is an actual finite matching on A, not necessarily complete, as permitted in (H). Its equations identify the two distinct ground terms by transitivity. Hence unsolvable. This witness is connected and its instance graph is a simple path.

## Complexity and witness bound

Build the graph by syntactic comparison of the input terms and clause/position metadata. O(N²) edges; from each ground start run BFS, accepting if a different ground argument is reached in phase 1. Time O(N³) after ground term identities are interned; polynomial in full input size. Shortest accepting paths in a 2N-vertex graph use at most 2N−1 edges, hence at most N partner edges and N+1 instances. Thus in this fragment if (H) fails it has an unsolvable partner matching with at most N links, on at most N+1 instances, whose graph is a path. This is a bound on partial matching witnesses, not accepted interaction size. The algorithm also returns a witness via BFS predecessors. Empty selection or no ground terms satisfy (H) vacuously/by variable equality.

This is strictly stronger than the two sufficient conditions in the manuscript. For example [a+(x),b+(x)] + [a−(c),b−(c)] satisfies (H) in this fragment despite shared variables and ground arguments: only one distinct ground term is present.

## Unbounded local-witness size as the programme varies

For any m≥1 take distinct heads a_0,...,a_m, distinct ground c,d and clauses
  [a_0+(c)],
  [a_(i−1)−(x), a_i+(x)] for i=1,...,m,
  [a_m−(d)].
All arguments are variables or ground. Each head has exactly one positive position and one negative position. The only way to propagate from c to d is to traverse the whole chain. The programme violates (H) with m+1 links and m+2 instances, and no witness can use fewer (the projected graph must traverse all m+1 distinct heads and all m internal clause indices). Deleting any clause destroys all conflicts. Even when at most two selected literals occur per clause, there is no constant cutoff on the number of instances/links to test independent of the programme size. This example uses a growing number of heads; no claim for a fixed signature bound.

## Why the proof does not settle general (H)

The full term grammar allows arguments such as (c,x). For [a−(x),a+((c,x))], the two positions are partners after renaming apart. The within-instance link is allowed and asks x=(c,x), which fails the occurs check. There need be no selected literal with ground argument and hence no ground-to-ground conflict path. For nested variables, decomposition of constructor equations and the occurs check require more than the two-phase equality graph. General finite first-order unification is decidable, but here the matching size is unbounded. A literature search on ordinary unification and resolution does not establish priority or settle this uniform question. The manuscript's Pi^0_1 upper bound remains valid. No claim of full decidability or undecidability.

## Computation

[check_flat_H.py](check_flat_H.py) compares the finite graph criterion against independent enumeration of partial partner matchings on two copies per clause, detecting equality conflicts directly in the concrete instance graph. Locally executed equivalent Python code: 3,000 seeded random cases (2 violations), 4,096 exhaustive one-head cases with two clauses of two positions (48 violations), no discrepancies. Tested chain lengths 1 through 6 and deletion of every clause. The computations are bounded evidence only; the theorem is the hand proof above.

Next: examine arbitrary nested-variable arguments, beginning with the one-variable unary-constructor fragment and explicit occurs-check witnesses. No changes to main or manuscripts; no independent review or Lean certification.
