# B3 — Boundary observability and exact equality-pattern cover rank

Issue #671, 2026-12-14. Hand proofs and finite enumeration, no new Lean certification. Builds on [B2](relational-boundary-execution.md) and the fixed signed interface principle of CR3. This is a representation theorem for individual residual relations, not a new complexity classification of #660.

## 1. Exact observation of a boundary relation

Fix n distinct named positive ports p_i, one position of each label, and one corresponding negative dual port per label. All value sets D_i are nonempty, and links join only corresponding opposite ports. Let J_i subset D_i × E_i be their fixed compatibility relations, with E_i the dual value domain. Define the externally visible profile of a nonempty boundary relation B subset product_i D_i by

    Obs_J(B) = { y in product_i E_i : exists x in B, for every i J_i(x_i,y_i) }.

The empty relation can also be considered as a rejected boundary, but B2's actual configuration objects are nonempty. For every tuple y define a closing test consisting of n independently indexed unary negative singleton clauses with values y_i, all weights one. Assume n>=1 (the zero-port case is just truth versus falsehood). The source is a single positive boundary configuration of weight one, with trivial internal source group and distinct named ports.

A connected complete matching against the test contains exactly one source instance and one test leaf for each port. The source signs prevent source-source links, test leaves cannot connect distinct source instances, test-only components cannot close, and distinct labels force the unique pairing. Its automorphism group is trivial and the residual is true at zero ports iff y belongs to Obs_J(B). Thus the scalar is exactly 1 or 0, independent of how many witnesses x satisfy the constraints.

**Theorem.** Two such source boundaries are indistinguishable by all full-interface closing relational contexts in the B2 sense (even at the level of exact groupoid-weighted scalar, with equal source weights and retained index/position structure) iff their profiles agree.

Necessity: the singleton-leaf tests above recover every profile membership. Sufficiency: fix a candidate graph/matching with any finite number of source instances and arbitrary dual-side context clauses, with all ports of every source instance consumed. For fixed assignments of the context-side variables satisfying their internal constraints, a source instance can be filled independently exactly when the vector of its partner values lies in Obs_J(B). This condition is identical for the other source. Existentially quantify the context assignments. Feasibility is preserved for each graph; accepted graph isomorphisms are the same, since source indices and position maps are retained (distinct labels leave no extra source position permutations). All residual values on remaining context positions also agree by applying this reasoning with those positions fixed. In particular the fully closed scalar sums agree, including infinite nonnegative sums wherever defined. This is not an equivalence of arbitrary source decoration groupoids if their automorphism groups differ, nor a statement about partial execution leaving source-side ports unconsumed. If compatibility predicates depend on more than the fixed paired labels, replace the profile by one that includes the chosen partner label and its value.

For equality J_i with E_i=D_i, Obs_J(B)=B. Therefore the full boundary relation is forced by these named feasibility observations: any summary that preserves the tests must determine B. Conversely B2 shows that B suffices for subsequent execution. This is an exact observational quotient of the residual, not a claim that its extensional table is the smallest encoding.

For general J, distinct B may have the same profile. E.g. a total link relation gives the full dual product for every nonempty B. Singleton tests are legal in the all-relations model; a restricted context language might distinguish less. The observation here is membership/positive support, not F_fin on finite values (both 0 and 1 are finite). F_GoI and F_1 also distinguish these particular probes.

Counting bound: if |D_i|=d>=2 and equality tests are available, there are 2^(d^n)-1 possible nonempty B. Any injective fixed-length binary summary has length at least ceil(log2(2^(d^n)-1))=d^n. Even arbitrary variable-length codes of maximum length L have at most 2^(L+1)-1 codewords, so L>=d^n-1. These are worst-case counting bounds over arbitrary relations, not an exponential lower bound for compactly described inputs.

## 2. When does one principal equality pattern suffice?

Here restrict to a pure value language: a coordinate of a template is either a constant in D or a variable ranging independently over the common domain D, with repeated occurrences imposing equality. Assume |D|>=2. There are no function symbols, disequalities, negated variables, affine expressions or auxiliary constraint formulas in a template. A template denotes the set of its simultaneous assignments. This is a sorted equality-only model of principal substitutions, not a theorem about all first-order term patterns.

For nonempty B subset D^n construct H(B):
- fix every coordinate constant throughout B to its observed value;
- among remaining coordinates identify i,j precisely if b_i=b_j for every b in B;
- assign one fresh independent variable to each resulting equivalence class.

Then H(B) is the unique least template relation containing B. Proof: B satisfies its own constant and equality constraints. Any template containing B can impose only constants and equalities valid throughout B; the constructed template imposes all these valid constraints (equalities among constant coordinates are already implied by their constants). Its denotation is therefore contained in any other such template. In particular B admits a single principal equality template iff B=H(B). In that case the constant/equality partition is unique up to renaming of the independent variables (the domain has at least two values). This gives an explicit test for when principal equality substitution is sufficient, without asserting that every boundary admits one.

## 3. A sharp exponential separation

Take D={0,1}. Let

    R = {000,011,101,110}
    B_m = R^m  (3m distinct boundary positions).

Each triple has even parity. B_m has a description using m ternary even-parity constraints, O(m) coordinate occurrences.

Define the equality-pattern cover rank c(B) to be the minimum number of principal equality templates whose UNION of denotations equals B. This is Boolean union inside a single relational boundary; it is not the sum of independently indexed weighted clauses, which could duplicate an interaction class or introduce new graphs. The rank counts templates, not variables, and differs from CR3's maximum per-flow variable rank.

**Theorem.** c(B_m)=3^m.

Upper bound: R is the union of the three templates (0,x,x), (x,0,x), (x,x,0). Take their products over the m triples, using disjoint fresh variables in distinct triples. This gives 3^m templates.

Lower bound: let T be any equality template contained in B_m, allowing variable reuse across triples. A variable occurs an even number of times within each triple, since toggling it cannot change the parity of that triple. Thus a triple contains either no variable (a fixed even-parity tuple), or one variable occurring twice with the remaining coordinate fixed to 0 (the constants must have even parity). In either case its projection contains at most one member of {011,101,110}. Consequently T contains at most one hard tuple in {011,101,110}^m, even if variables are shared between triples. There are 3^m such hard tuples, each belonging to B_m. Every exact cover must have at least that many templates. Positive unions cannot cancel an out-of-relation assignment; every constituent must be contained in B_m.

An explicit ground table instead uses 4^m tuples. The parity-factor formula is linear size. This demonstrates that losing the principal-unifier property is not repaired economically by allowing finite unions of equality patterns, even in a two-element value domain. It does not rule out other compact constraint languages, decision diagrams, affine templates (which express the whole B_m as m linear equations over F2), or arbitrary compressed representations.

## 4. Realization by connected execution

For m>=2 arrange m source vertices in a chain. At vertex i keep three public ports with joint relation R, and one private port to each adjacent vertex (two at interior vertices, one at endpoints). The private coordinates are fixed to 0, independent of the public triple. Use a fresh private label per chain edge with opposite signs at its endpoints, and equality compatibility. Assign all source weights one, internal decoration groups trivial. Execute precisely the private labels under closure.

Every accepted connected interaction has exactly one vertex of each chain type. To see this, each private edge label occurs once at each of its two adjacent types, all such occurrences must be matched, and hence the selected graph is locally a covering of the finite path. Starting at any instance and following adjacent edge labels, there is a unique lift of each path from that vertex; because the base path is a tree, this exhausts its connected component with one instance of each type. Alternatively each edge induces a bijection between the copies of its adjacent types, and transport along the chain labels components by the copies of the first type. There is one matching class and it has trivial automorphisms, since source types are distinct and there is exactly one copy of each. The private constraints impose only 0=0; eliminating them leaves exactly B_m. For m=1 simply use a singleton source vertex with relation R. No plain items, no cycles, all weights one.

Each source relation table has four rows and at most five coordinates, and the number of ports and source types is linear in m. Under an explicit indexed alphabet representation the labels may cost logarithmic bits, so the bound is O(m) occurrences, O(m log m) bits under conventional binary naming. The residual's equality-template cover rank is precisely 3^m. By Section 1, no alternative Boolean union with a different relation can pass all named closing probes. This is an interaction-theoretic realization of the exact representational lower bound, not a lower bound for arbitrary indexed weighted programmes with the same observations, nor a running-time lower bound.

## 5. Finite corroboration and literature

Enumerated all equality templates modulo first-occurrence variable renaming, with constants 0,1, for n=3,6,9. Counts 37, 3263, 562595; templates contained in B_m: 7,58,559. In each case every valid template hits at most one hard tuple, and every hard tuple is hit. This checks the lower-bound combinatorics on three instances; the upper bound is constructive for every m. The script is separate. No exhaustive check of arbitrary relation graphs or formal proof.

Existential boundary projection is the established join/project operation of variable elimination (Poole and Mackworth, Artificial Intelligence: Foundations of Computational Agents, 3rd ed., [§4.5](https://artint.info/3e/html/ArtInt3e.Ch4.S5.html)). Cover lower bounds using hard sets and restrictions on constituents are classical; compare [Knowledge Compilation Meets Communication Complexity, IJCAI 2016](https://ijcai.org/proceedings/2016/147). These are preliminary comparisons, not priority findings. The exact 3^m calculation here is for equality-only templates, not the standard DNF model or DNF of parities. Do not conflate these representation classes. The elementary parity relation is not novel. The target contribution is its precise boundary-cover rank and realization as a connected residual, with the named-test observability theorem. A broader literature comparison of constraint representation, equality-pattern covers and knowledge compilation remains open.

Next: B4, distinguish witness-sensitive semiring contraction from Boolean feasibility and the outer groupoid counting; determine how they relate and which hypotheses survive. Alternatively mechanise B1-B3 and A1-A3 before expanding. No main/manuscript edits or new complexity claim.
