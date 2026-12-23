# Computed checks of Paper IV

These scripts test, on finitely many cases, constructions of Sections 2
to 8 of *A Theory of Compositional Interaction IV: Resources*. The
appendix "Checks and mechanisation" of the paper sums them up in one table,
and the file `../record/computed-checks.md` describes each of them.

They are bounded checks. They support the proofs of the paper and replace
none of them. A check that passes shows that two computations agree on the
cases it tries; it cannot show that a statement holds for all cases.

- `deciding/`: thirteen scripts for Sections 3 and 6 (pruning, the table of
  complexities, the one-variable compiler, the rank problems).
- `fragments/`: twenty-five scripts for Section 7 (condition (H) and its
  fragments).
- `composition/`: three scripts for Sections 2, 3 and 5 (products of
  flows, the composition bound, the scanner, the largest residuals at rank
  at most 2, and the test of closing of the symbolic automaton).
- `focus/`: one script for Section 4 (the tape test, which separates the
  weights on rectangles from the flow order).
- `types/`: nine scripts for Section 8 (feasible sets, cover numbers and
  the bound lb(E) of small ground relations, the search of upper bounds
  for their test numbers, the decomposition of the corner series, the
  exclusion of test bases with few tests, the census of the connected
  relations with at most seven pairs, the cover numbers of the relations
  with nested rows, of small relations and of trees, the assignment
  numbers of small relations, of cycles and of one relation of 21 pairs,
  and the test bases of paths, cycles, relations with nested rows and two
  further relations).

## Running them

The scripts need Python 3 and its standard library only. They read and
write no files. The runs reported below used Python 3.14.0; the times are
wall-clock times of single runs. The scripts `check.py` and
`audit_check.py` of `composition/` were timed in a separate run, on
2026-12-16, three scripts of `types/` in another, on 2026-12-17, the
script of `focus/` in another, on 2026-12-17, `residual_size_check.py`
of `composition/` in another, on 2026-12-17, `types/exclusion.py` and
`types/census.py` in another, on 2026-12-20, `types/staircase.py`,
`types/covers.py` and `types/assignments.py` in another, on 2026-12-21,
and `types/designs.py` in another, on 2026-12-23.

Run a script by its path, from any directory, for example

    python3 -I -B checks/deciding/check_h4_pruning.py

Four scripts import a script that lies beside them:
`ts660_s25_navigation.py`, `ts660_phase_audit.py` and
`ts660_fixed_signature.py` import `ts660_s25.py` (and
`ts660_fixed_signature.py` also imports `ts660_phase_audit.py`), and
`ts660_s27.py` imports `ts660_s23.py`. With `-I`, Python does not put the
folder of the script on its module path, so a plain run of these four stops
with `ModuleNotFoundError`. Run them with that folder added to the path,
from the folder that contains `checks/`:

    python3 -I -B -c "import runpy, sys; sys.path.insert(0, 'checks/deciding'); runpy.run_path('checks/deciding/ts660_s27.py', run_name='__main__')"

A failed comparison stops a script with an exception and a nonzero exit
status, so a run that ends with status 0 is one in which every comparison
agreed. All 51 scripts end with status 0. `types/upper_bound.py` reads
`types/feasible_cov.py`, which must lie beside it, by its path; it needs
no change of the module path. In the same way `types/census.py` reads
`types/feasible_cov.py`, `types/upper_bound.py` and `types/exclusion.py`,
and `types/covers.py` reads `types/staircase.py`.

`check_cr48_compiler.py` takes optional arguments.

- `none 8` is the run recorded in `check_cr48_compiler-output.txt` (98 s).
- Without arguments it runs a smaller sample (360 systems, 9 s).
- `noG`, `nocollapse`, `nobasepop` and `schur_noexcl` are negative
  controls. Each removes one ingredient of the compiler: the sibling pairs
  of the dictionary, the collapse to the base, the pops at the base, or the
  exclusion of the base in the Schur elimination. A run with one of them
  must stop with an `AssertionError`, and each does.

## Recorded outputs

Next to each script, `NAME-output.txt` holds its standard output.

- For the thirteen scripts in `deciding/`, these are the outputs recorded
  when the scripts were first run. The runs for the paper reproduce every
  one of them byte for byte.
- For the twenty-five scripts in `fragments/`, the outputs are those of the runs
  for the paper. Their counts equal the counts recorded when the scripts
  were first run.
- For the scripts in `composition/`, `check-output.txt` is the output
  recorded when `check.py` was first run, and the run of 2026-12-16
  reproduces it byte for byte. `audit_check-output.txt` is the output of
  that run; its counts equal those recorded when the script was first run.
  `residual_size_check-output.txt` is the output of the run of 2026-12-17; its
  counts and values equal those of the first run of the script.
- For `feasible_cov.py`, `upper_bound.py` and `species_check.py` in
  `types/`, the outputs are those of their first runs, on 2026-12-17,
  and a second run reproduces each byte for byte. For `exclusion.py` and
  `census.py`, they are those of their first runs, on 2026-12-20, for
  `staircase.py`, `covers.py` and `assignments.py` those of their runs of
  2026-12-21, after the changes of that day, and for `designs.py` that of
  its run of 2026-12-23, after a change of the wording of its output; a
  second run reproduces each byte for byte.
- For the script in `focus/`, `check_tape_test-output.txt` is the output
  of its first complete run, and a second run reproduces it byte for
  byte.

The SHA-256 of each standard output is listed below. The SHA-256 of the
source `deciding/ts660_s25.py` itself is
`8e01808061d2a6c94d675ccf2700d8a1be01482fffec526fb3b2eb26e400b556`; that of
its output is `9c23a288...`, as listed. The scripts keep the names under
which they were written.

## The scripts of `deciding/` (Sections 3 and 6)

Each entry gives what the script checks, the statement it supports (by its
label in the source of the paper), its counts, its run time, and the first
16 hex digits of the SHA-256 of its output.

- `check_h4_pruning.py`. Pruning commutes with each step of a rule with at
  most two variables, and pruned terms obey the size bound; with three
  variables commutation fails. Supports `lem:pruning`,
  `thm:polynomial-residuals` (Section 3) and `lem:support` (Section 6).
  72,000 steps, in 11,034 of which pruning changes the term; 4,000 terms
  for the size bound;
  negative control: 12,698 failures of commutation with three variables.
  10.5 s. `d574ccb95770d073`.
- `ts660_s24.py`. Pruning of protected forks with two variables:
  transport, canonical cut, commutation with rewriting, size bound.
  Supports `lem:pruning` and `lem:support`. 5,000 random steps, 684 with
  protected cuts and 556 with cuts and moving holes; the largest input, of
  1,037 nodes, prunes to 17; a full tree of 4,095 nodes prunes to 3.
  0.6 s. `274642d19ba11251`.
- `check_cr48_compiler.py none 8`. The compiler of rules with at most one
  variable into a weighted stack system. On 2,880 random systems (sides of
  height at most 2 over two or three constants, or at most 3 over one
  constant), symbolic unification, the truncated ground support and the closed
  macro paths agree on all 474,165 cyclic words (39,980 solvable); 374,902
  runs on canonical stacks give the canonical form of the result; 490,854
  completed runs on arbitrary stacks denote actual steps; 1,073,414
  comparisons of micro and macro steps. Finiteness: the exact ground test
  and the Schur pivots agree in 4,774 comparisons, with the weights scaled
  to 0.1 per cent below and above the threshold, 2,250 of them also against
  a floating-point bracket of the spectral radius. Supports `thm:posslp` (the upper bound). 98.2 s.
  `14f6451f3558a5f0`.
- `check_cr48_bounds.py`. The sign filter (400 random conjunctions with
  1,219 values, and 200 conjunctions of outputs of straight-line programs),
  the normalisation of straight-line programs and the nonnegative circuit
  of the result (120 cases each), and the lower bound: in the 97 instances
  whose circuit has at most 70 gates (46 of them with a positive output),
  the exact weight of the ground paths from the reset back to the empty
  stack equals the value of the circuit.
  Supports `thm:posslp`. 33.6 s. `005fb631163f8e14`.
- `cr5_public_compiler.py`. The compiler of the rank problems: 38 compiled
  fixtures (D = 1 to 4, with ranks at most 2 and at most 3), every accepted
  residual rechecked by direct joint unification; 57 malformed ground
  cases; 3,900 comparisons of disjoint guards; compiled sizes up to D = 32.
  Supports `thm:rank-complexity`. 15.7 s. `a05962e1bbdfbb2c` (equal to the
  recorded hash).
- `ts660_s23.py`. One variable: the frame semantics of rules with one
  hole (220 families, 146 of them cyclic, 14,856 representations, 57,958
  checks of frame macros). Two variables: the two-field compiler (14
  machines, 709,400 quotient states, 1,153 rules, 4 accepting cycles).
  Supports `thm:table` (the upper bound with one variable, the lower bound
  with two). 5.3 s. `491bfec91a73b30a`.
- `ts660_s26.py`. One variable: the reduction from monotone circuit values
  (160 circuits, 88,720 quotient states, 43,592 edges, 943 rules, 73 true
  outputs); circuits of depth m = 2, 5, 10, 15 that share their AND gates
  expand in 2^m - 1 steps. Supports `thm:table` (the lower bound with one
  variable). 1.8 s.
  `2a0d5f5f5ab79276`.
- `ts660_s27.py` (run with the folder on the path). One variable with
  weights: the least weights of cycles, by saturation of a weighted
  pushdown system, agree with a search of the ground graph (100 families,
  67 of them cyclic, 5,301 transitions, 19,004 weighted summaries).
  Supports the encoding of one-variable rules by pushdown systems behind
  `thm:table`. 0.1 s. `50d763e95c54c780`.
- `ts660_s25.py`. Three variables: the zipper compiler (scans for heights
  2 to 7, 252 tests with one invalid leaf, 13 machines, 40,800 root
  fixtures, 257,065 visited states, 1,275 rules, 4 accepting cycles, 30
  larger canonical checks). Supports `thm:table` (the lower bound with
  three variables). 6.5 s. `9c23a28837609c4c`.
- `ts660_s25_navigation.py` (run with the folder on the path). Navigation
  of the zipper from arbitrary states: 48,408 starts; each of the 16,240
  successful returns to a leaf changes the decoded rank by exactly 1; 448
  exits at the boundary, 31,720 stuck. Supports `thm:table`. 2.0 s.
  `9b52f5e2876adb9d`.
- `ts660_phase_audit.py` (run with the folder on the path). The phases of
  the three-variable compiler: 39 compilers, 3,985 phase tags, 210
  recurrent scan components, 3,558 checks of pairs of guards; 119,589
  starts from all phase tags, 363,385 visited states, 6 accepting cycles.
  Supports `thm:table`. 11.6 s. `fff4716b096bc36b`.
- `ts660_fixed_signature.py` (run with the folder on the path). The
  three-variable compiler over one constant and binary pairs: 8 compilers,
  1,182 rules, 838 checks of guards, 11,820 decoding equations, 5,910
  matches under arbitrary substitutions, 191 canonical simulation steps.
  Supports `thm:table` (a fixed signature). 4.7 s. `a7b4483f028aaa7a`.
- `check_invariants.py`. The invariants of the three-variable soundness
  proof: the projection of the clock (583 inputs, 276 strict increments),
  the reset scan (87,036 inputs, 80 canonical exits), and navigation from
  malformed states (60,000 inputs, 19,108 exact changes of rank). Supports
  `thm:table`. 0.6 s. `906321deeb930d64`.

## The scripts of `fragments/` (Section 7)

Each compares a decision procedure of Section 7, or a construction, with
direct unification of the matchings it concerns, on random and explicit
programmes.

- `check_flat_H.py`. Arguments that are variables or ground terms: bounded
  enumeration of matchings against the finite alternating graph. 3,000
  random cases (2 violations), 4,096 exhaustive cases (48 violations), and a
  chain family of 6 lengths, in which deleting any clause removes every
  violation. Supports `thm:fragments`. 0.7 s. `b7198b5922063613`.
- `check_unary_H.py`. One unary constructor: the weighted position graph
  against concrete unification. 3,000 random cases (65 and 2,935 of the two
  answers). Supports `thm:fragments`. 0.3 s. `cfdd88ba742c78a5`.
- `check_multi_unary_H.py`. Several unary constructors: the counter
  criterion against bounded enumeration. 5,000 random cases (202 and
  4,798), and explicit controls. Supports `thm:fragments`. 0.4 s.
  `cbbd2beba25a74b8`.
- `check_flat_branching_H.py`. Flat-decomposable branching arguments: tree
  saturation against bounded concrete unification. 1,500 random cases (23
  and 1,477), 1,036 linear cases also against a graph criterion, and a
  programme with a repeated variable, in which the trees find a violation
  that the graph criterion misses. Supports
  `thm:fragments`. 0.4 s. `57a35e29db2d9a7c`.
- `check_H_cover.py`. Witnesses of cycle rank 0 or 1 for a failure of (H).
  2,500 random matchings: 1,874 solvable; 422 fail by a clash, each with a
  witness of cycle rank 0; 204 fail the occurs check, 2 with a witness of
  cycle rank 0 and 202 with one of cycle rank 1; every witness has at most
  7 vertices. Also explicit cases. Supports the reduction of failures of
  (H) to matchings of cycle rank 0 or 1 (Section 7). 0.4 s. `b5735d64e6b08412`.
- `check_uniform_height_H.py`. Saturation at a fixed height against a
  bounded search of assignments, for H_0 and H_1: 600 comparisons. Supports
  the decidability of each H_d (Section 7, `def:height-bound`). 0.1 s.
  `d9dfe087a43076a4`.
- `check_H_pcp.py`. The coding of Post's correspondence problem against
  direct unification of path and cycle components: 30,010 component checks.
  Supports the undecidability of the tree and rational-tree variants of
  (H) (Section 7). 2.9 s. `7ba65bc931cedb7d`.
- `check_linear_address_H.py`. Linear arguments: reachability of addresses
  against unification in the quotient. 500 random programmes: 451 satisfy
  (H), and every matching tried on them has a solution of height at most
  4, within the bound; 46 fail by pumping and 3 by a clash. Also two
  controls. Supports `thm:fragments`. 0.1 s.
  `2742678304c9048e`.
- `check_H_gadgets.py`. Contraction of bounded internal components: 3,000
  matchings keep their answer, and explicit controls. Supports the
  reductions of Section 7. 0.4 s. `bc28a76c2b323a19`.
- `check_H_marked.py`. Saturation of finite marked trees for unbounded
  components: a chain with 45 states and 6 tuples, and a nonlinearity
  caused by substitution, detected (15 states, 2 patterns). Supports the
  reductions of Section 7. Under 0.1 s. `ddf00aee693b24dd`.
- `check_H_folding.py`. Folding against exhaustive partitions: 3,000
  comparisons, a failed growing loop and 10 relay controls, and 2,044
  subsets of exposed constraints. Supports the folding of Section 7. 0.2 s.
  `7cf5471508b6a301`.
- `check_H_trace_languages.py`. The traces of one programme of four
  clauses: 9,281 folding checks and 345 exhaustive partitions. Supports
  folding under constraints (Section 7). 0.2 s. `e22fca460707ea07`.
- `check_H_occurs_pcp.py`. Failures of the occurs check that code Post's
  correspondence problem, with pairs and variables only: 36,018
  comparisons. Supports the undecidability of the tree variant of (H)
  without constants (Section 7). 0.6 s.
  `40596a60fc818da6`.
- `check_H_tree_monoid.py`. Arguments whose leaves are all one variable:
  626 factorisations, and 2,000 random programmes with 33,586 checks of
  partners. Supports `thm:fragments`. 0.6 s. `87d034bd937c7206`.
- `check_H_onevar.py`. One variable per argument, with ground subterms: 150
  patterns, 22,500 classifications of pairs, 1,155 overlaps of distinct
  primes, 2,028 samples of forests. Supports `thm:fragments`. 0.5 s.
  `156fa726b2c5fc86`.
- `check_H_multitrack.py`. Unifiers that bind variables to ground terms or
  to terms with one variable: closure of marked contexts on 1,800 random
  marked trees (6,131 contexts), and controls. Supports `thm:fragments`.
  0.8 s. `d18fad6fc49c5cdf`.
- `check_H_decomposition.py`. Decomposition rounds against walks of bounded
  addresses: 400 matchings, 1,600 comparisons, ladders of 5 lengths, and
  56 closures of rank one rejected by ordinary unification. Supports
  `thm:fragments` (stabilisation after a given number of rounds). 0.2 s.
  `e1a3d41eaa817bc7`.
- `check_H_stabilization.py`. Rounds of two-track relay programmes: 18,090
  components (6,030 each of terminal paths, open paths and cycles). On a
  terminal path, the number of rounds equals the length of the common
  prefix of the two tracks plus 1 or 2, and reaches 21; each cycle fails
  unification. Supports the undecidability of uniform
  stabilisation (Section 7). 2.6 s. `19ffcb0edf4acaa6`.
- `check_H_balanced_transport.py`. The same leaves in every argument: 1,200
  matchings, 3,550 components (3,143 solvable), and controls. Supports
  `thm:fragments`. 0.4 s. `6873338746c79e0f`.
- `check_H_copy_transport.py`. The same variables in every argument: 1,500
  matchings, 4,695 components (4,006 solvable; 21 of the 689 others
  rejected early, by a conflict of constants while composing tables), and
  an explicit path and cycle of 20 instances. Supports `thm:fragments`. 0.6 s. `12a398248e86705f`.
- `check_H_ring_witnesses.py`. Three programmes of two clauses on one
  symbol, of heights 2, 3 and 4 (with 4, 5 and 7 variables in a clause):
  the flows of their routes, with first and last indices, saturate at 110,
  227 and 56 classes, all defined, and the closed routes close, so (H)
  holds; the 1,022 paths and the cycles of at most 9 instances unify
  directly; and the matchings of the cycles of the words 122, 1121212 and
  112 have the least heights 6, 10 and 14, computed from the matchings and
  from the flows of the rotations. Control: [b-((Y,Z)), b+(Y)] with the
  swap is rejected. Supports the computation after
  `frag:prop-ring-heights`. 0.8 s. `7541042253c2ccf2`. Its output is that
  of its first run, reproduced byte for byte.
- `check_H_check_double.py`. Check-and-double flows: on seven machines, the
  vectors T_w(0) found by a breadth-first search with the map of the checks
  agree, on every vector and every flow, with the level map of
  `frag:lem-levels` computed from the pieces of the terms; the token graph
  G(P), built from the terms, has no cycle through an edge of weight 1 and
  gives the same largest level L; the two conditions for the height
  r + L + 1 (a level L at a checked slot, and a_k(u) = L for a variable u
  of a pair slot) agree; and the path of a word w f that meets them unifies
  directly, with the least height r + L + 1. The machines: the conveyors
  K_2 and K_3 (L = 3 and 5, heights 6 and 9), the example after
  `frag:cor-check-double` (L = 1, height 4), the three flows of
  `frag:ex-check-double-sums` (L = 4, height 7, its word followed step by
  step), and its three machines at depth 3 (L = 6, 9 and 15, heights 10, 13
  and 19). Control: the machine of `frag:thm-check-double-cost`(1) on two
  pairs of injective automata; with a common word the levels grow by 2 per
  round, G(P) has a cycle through an edge of weight 1, and the cycle of the
  word does not unify; without one the levels are bounded, with L = 3.
  Supports `frag:cor-check-double`, `frag:thm-check-double-cost` and
  `frag:ex-check-double-sums`. 0.3 s. `1084196ecbdf7ec4`. Its output is
  that of its first run, reproduced byte for byte.
- `check_H_doubling_witness.py`. Doubling machines and their level graphs.
  For the machine A + B + C + S of `frag:ex-level-seven`, the printed maps
  agree with the level map of `frag:lem-levels`, computed from the pieces
  of the terms, on every vector T_w(0); the word A A S B C B C B gives the
  eight printed vectors; the vectors T_w(0) are finitely many, with L = 7;
  and the token graph G(P) has no cycle through an edge of weight 1 and
    gives the same L. For the machine f_0 + ... + f_4 + S of
  `frag:ex-level-nine`, the printed maps agree with that level map on
  [0, 5]^4; the word f_3 f_2 f_3 S f_1 f_0 S f_1 f_0 f_4 f_1 gives the
  eleven printed vectors; the vectors T_w(0) are finitely many, with L = 9;
  its arrow graph has no cycle of negative weight; and G(P) and Pi(P) give
  (H) and the same L. For every machine the script builds the level graph
  Pi(P) of `frag:thm-halving-machines` from the terms, checks
  `frag:lem-surplus` on every edge, and compares the criterion of the
  theorem with the direct unification of the cycles of words. Example
  `frag:ex-halving` fails, with a loop of surplus 1; C_2 + S of
  `frag:prop-halving`(3) meets the criterion. Of 200 random machines at
  depth 1 and 600 at depth 2 (fixed seeds), 47 and 262 reach a level above
  12 and are skipped; 66 and 196 fail, each with a cycle of Pi(P) whose
  word does not unify; and 87 and 142 meet the criterion, with every
  closed word of at most 4 letters unifying within the height
  r + (L + 1)(n|V| + 2) of the theorem. Of the 142, 42 have a halving slot
    and 7 a cycle of negative weight in the arrow graph; at depth 1 none has
  a halving slot. Of the 120 and 280 machines whose arrow graph has no
  cycle of negative weight, none fails: 87 and 135 meet the criterion, and
  the others reach a level above 12, as `frag:thm-no-negative-cycle`(1)
  requires. For the counter Q_r and the machine Q_r + pop of `frag:ex-pop`,
  at depths 2 and 3: the printed maps agree with that level map on [0, 3]^4
  and [0, 2]^8; pop has the halving slot 0 and the arrow 0 -> 0 of weight
  -1, so the arrow graph has a cycle of negative weight, while Q_r has no
  halving slot; the vectors T_w(0) of Q_r and of Q_r + pop are finitely
  many, with the largest level 2^(n-2) - 1, 3 and 63, for both, the bits
  at most 1, and T_pop <= T_count0 at each vector of Q_r + pop; G(P) gives
  (H) and the same L for Q_r; Pi(P) gives (H) for Q_r + pop, and every
  closed word of at most 4 letters at depth 2, and 3 at depth 3, unifies
  within the height of the theorem; and fill with 2^(n-2) - 2 letters
  count_i, each for the lowest bit at 1, reaches the vector with 2^(n-2) - 2
  at the slot 0 and 1 at b_0, where the arrow 0 -> 0 of pop is open and
  lowers the level by 1, and count_0 reaches 2^(n-2) - 1. Supports
  `frag:ex-level-seven`, `frag:ex-level-nine`, `frag:thm-halving-machines`,
  `frag:thm-no-negative-cycle` and `frag:ex-pop`. 4.2 s.
  `0d7918a40046d371`. Its output is that of its first run in this form,
  reproduced byte for byte.
- `check_H_one_check_census.py`. The machines f + S for a check-and-double
  flow f with one check that drops no slot, given by the two slots c and e
  of its check, the slot o of its double, the slot of its new variable and
  the moves of its other slots, with the map of the checks and the token
  graph G(P) of `frag:thm-doubling`. This model agrees with the level map
  and the token graph computed from the terms, with both orders of the
  checked pair, on all 288 flows of depth 2 and on 150 of depth 3, and G(P)
  agrees with a search of the vectors T_w(0) on (H) and on L for all flows
  of depth 2. Depth 2: 208 of the 288 flows satisfy (H), with largest level
  3 = m + 1. Depth 3: the 3,136 choices of (c, e, o, new) fall into 30
  orbits under the 384 permutations of the slots that commute with the swap,
  which keep the verdict and L (checked on 300 flows); with every bijection
  for the moves, weighted by the sizes of the orbits, 718,848 of the
  2,257,920 flows satisfy (H), with L = 1, 2, 3, 4 and 5 for 678,912,
  13,824, 19,968, 4,608 and 1,536 of them; up to these permutations, 20
  classes reach a level of at least 4, and the 4 classes of level 5 = m + 1
  are those of the twisted registers R(3, t) with t odd. Twisted registers
  at depths 2, 3 and 4, for every t: all satisfy (H), with L = 1 + m/gcd(t,
  m) for t != m and L = 1 for t = m; R(r, n - 1) is the conveyor K_r. One
  check commuting with the swap: for every flow, the script computes the
  completion, the orbit O of e under it and the swap, condition (C) and m_O
  = |O|/2, and, under (C) with c in O, the group G_O, checked to act
  regularly on O, and the orders n_tau and m_tau of the element tau with
  tau(e) = c. Depth 2: 96 of the 288 flows satisfy (C), all of them
  commuting with the swap on all slots. Depth 3, weighted by the orbits:
  107,520 of the 2,257,920 flows satisfy (C), 21,504 of them commuting with
  the swap on all slots; renaming keeps these data (checked on 300 flows).
  At both depths, every flow with (C) satisfies (H) with the L of
  `frag:prop-one-check`, and a search of the vectors T_w(0) finds the level
  L at e exactly when c lies in O (2,416 searches at depth 3), as
  `frag:cor-one-check-height` requires through `frag:cor-check-double`;
  every flow with c outside O satisfies (H) with L = 1 (32 at depth 2,
  172,032 at depth 3); every flow with (H) has L <= 1 + m_O, and L <= m_O
  when it fails (C); and at depth 3 the 1,536 flows with (C) of level 5 are
  renamings of the twisted registers R(3, t) with t odd. For the twisted
  registers at depths 2 to 6, (C) holds on all slots, O is all the slots,
  n_tau = n/gcd(t, n) and m_tau = m/gcd(t, m), so that `frag:prop-one-check`
  gives the levels of `frag:cor-twisted`. One check, decided: for every
  flow, the script computes the live set Lambda (checked to be a union of
  lanes that holds every token set and lies in O when it holds e), the slot
  o'_Lambda, the reduced completion and the group G_Lambda, checked to send
  o to every slot of Lambda; a search for relays over the slots and the
  pairs of slots, which visits at most n^2 states; the ready pairs, by a
  search back from (e, c), against a forward search at depth 2 and on 200
  flows of depth 3; and whether the flow is functional, with tau, n_tau and
  m_tau. At depths 2 and 3, (H) holds exactly when there is no relay (80 of
  the 288 flows of depth 2 have one, and 1,539,072 of the 2,257,920 of depth
  3); every flow with c or e outside Lambda satisfies (H) with L = 1 (64 and
  344,064); the others have L <= |Lambda| - 1 under (H), and a relay exactly
  when some pair (s, o) with s in Lambda - {o, o'_Lambda} is ready; renaming
  keeps these data (checked on 200 flows of depth 3). Functional flows: 112
  at depth 2 (96 with G_Lambda commutative) and 218,112 at depth 3 (132,096
  with G_Lambda commutative, 104,448 of these without (C)); each satisfies
  (H) with L <= n_tau - 1, L = 1 + min(m_tau, n_tau - 2) when G_Lambda is
  commutative, and n_tau <= |Lambda|/2 and L <= |Lambda|/2 - 1 otherwise
  (for 23,040 of these flows of depth 3, 2 n_tau does not divide |Lambda|);
  under (C) with c in O, Lambda = O and tau is that of
  `frag:prop-one-check`. The flows that are not functional and satisfy (H),
  32 at depth 2 and 156,672 at depth 3, have L <= |Lambda|/2. The twisted
  registers at depth 4 have no relay, and Lambda holds all their slots. The
  flow of `frag:ex-dead-lane`: L = 4 from G(P), with Lambda, o'_Lambda, the
  cycle pi-hat_Lambda, tau, n_tau = 6 and m_tau = 3. Sums: the token graph
  of f_1 + ... + f_q + S and the relay graph, checked against the code for
  single flows on all 288 flows of depth 2; of the 21,528 sums of two
  different flows of depth 2 that satisfy (H), the 17,696 with a cycle of
  relays violate (H) and the other 3,832 satisfy it; of 600 random sums of
  two such flows of depth 3, the 573 with a cycle of relays violate (H). The
  sum of `frag:ex-relay-sums`: its flows against their terms and printed
  maps, the live sets {0, 4} and {1, 2, 5, 6}, each flow alone with (H) and
  L = 1, the relay graph {f_2 -> f_1} with the relay S f_1 S f_2 S, the word
  y on (1, x, 1, 0, 0, 1, 1, 0) for x = 1 to 50 and from 0, the levels 1, 1,
  3, 5, 7 and 9 at the slot 1 after 1 to 6 laps, and the jumps of y^6, each
  jump of f_2 received by a token made before the token that makes it.
  Supports the computation after `frag:prop-conveyor`,
  `frag:prop-one-check`, `frag:cor-one-check-height`, `frag:cor-twisted`,
  `frag:cor-reaching-top`, `frag:lem-live-set`,
  `frag:thm-one-check-decided`, `frag:cor-one-check-pairs`,
  `frag:cor-functional`, `frag:ex-dead-lane`, `frag:prop-relay-sums` and
  `frag:ex-relay-sums`. 127.7 s. `f222dd2d9ce506e9`. Its output is that of
  its first run in this form, reproduced byte for byte.
- `check_H_one_check_pairs.py`. Single flows with one check that drops no
  slot: the set W of the pairs of slots of Lambda that the moves of the
  letters and their reverses join to (e, c), the orbit of (e, c) under
  G_Lambda, whether W is the graph of a partial injection, whether the flow
  is functional (tau built slot by slot), the least partition of Lambda
  that G_Lambda keeps with c and e in one block, the ready tuples and the
  lineage starts of `frag:prop-lineage-starts` (by a search back from the
  tuples whose jump gives a lineage start with one member fewer; a word read
  off the search moves each lineage start with its jumps), and (H) and L
  from the token graph G(P) of `frag:thm-doubling`. Flows given by a live
  set alone are placed on the lanes of a depth by the construction of
  `frag:lem-prescribed-live-set`, and the flow built has the live set,
  o'_Lambda and pi-hat_Lambda of the lemma. On all 288 flows of depth 2 and
  on the 1,440 flows of depth 3 with (c, e, o, new) = (0, 1, 2, 3) or (0, 4,
  1, 2): when W is the graph of a partial injection, (H) holds (144 and 462
  flows); with (o'_Lambda, o) in W, the flow is functional and W is the
  graph of tau (112 and 166); otherwise L <= |Lambda|/2, and the path of the
  partial injection from o has its slots in different lanes (32 and 296);
  under (H), L <= b - 1 for the least partition through the check, whose
  block of o holds o'_Lambda and every slot that ready pairs reach from o;
  for functional flows the orbits of tau are blocks of n_tau slots through
  the check; and under (H) the ready tuples of two members are the ready
  pairs, consecutive members of ready tuples form ready pairs, parts (3),
  (4) and (6) of `frag:prop-lineage-starts` hold, the members of each
  lineage start of the flows that are not functional lie in different lanes
  (32 and 296), and the bound of part (1) is L (all 144 and 462 flows). The
  flow of `frag:ex-pairs-not-injective`: Lambda, o'_Lambda = 3, the 24
  ready pairs, (2, 3) and (2, 7) through the words f and S f S f, |W| = 96,
  not functional, the halves as blocks exchanged by the swap, L = 3 from
  G(P) (526 token sets) and from the 126,958 vectors T_w(0), and one lineage
  start of each of 1, 2 and 3 members, among the slots 0 to 7, in different
  lanes, with the bound 3. The flows of `frag:ex-levels-grow`, for k = 3, 5,
  ..., 41 and p = 2, ..., 40: the ready pairs and W are the sets B of the
  proof, graphs of partial injections in which no pair ends at o, with paths
  of k and p slots from o; the flows are not functional; the words of the
  example end with the levels (k + 3)/2 and p at o and never go above them;
  and, for family (2), the token sets of its word before the last letters
  f^(3p-1) are those of the proof of L = p, letter by letter, and these
  last letters move a walk from o with p - 1 jumps, at their letters 5, 8,
  ..., 3p - 1, back to o. Exact L from G(P): 3 and 4 for k = 3 and 5, each
  at two depths, and 2, 3 and 4 for p = 2, 3 and 4, each with one lineage
  start of each number of members up to L, in different lanes, and the
  bound L. The flow of `frag:ex-outside-cases`, at depth 5: sigma
  pi-hat_Lambda^5 with cycles of lengths 3, 4 and 13 and its 52-th power the
  cycle (10 19 16), pi-hat_Lambda odd with 7 cycles, the conjugates of that
  cycle under G_Lambda all 2,280 cycles of three of the 20 slots, no
  partition other than {Lambda} through any pair of slots, the 24 ready
  pairs, (3, 1) and (3, 5) through their words, |W| = 380, not functional,
  L = 3 (4,024 token sets), and one lineage start of each of 1, 2 and 3
  members, among u_0 to u_7, in different lanes, with the bound 3. Supports
  `frag:prop-check-blocks`, `frag:prop-ready-injective`,
  `frag:prop-lineage-starts`, `frag:ex-pairs-not-injective`,
  `frag:lem-prescribed-live-set`, `frag:ex-levels-grow` and
  `frag:ex-outside-cases`. 11.5 s. `1b3116db9fa23304`. Its output is that of
  its first run in this form, reproduced byte for byte.

## The scripts of `composition/` (Sections 2, 3 and 5)

- `check.py`. Products of identity flows on the 147 linear patterns of
  height at most 2 over two symbols: 21,609 ordered pairs, 5,771 of them
  with a product, each balanced and within the composition bound; it
  prints the largest ranks for (2, 2), (2, 3) and (3, 3), which are 2, 3
  and 4. The scanner for D = 1 to 6, with a ballast of the size of bl_i
  and without the port symbols: its flows are balanced, of rank at most 3
  and keep the size of a term, and the product along its word of
  5·2^D − 2 flows is E_fine, with 2^D variables. Products are computed by
  overlay. Supports `thm:composition-bound` and `thm:scanner`
  (Section 3). 0.5 s. `05a492f6cddb5761`.
- `audit_check.py`. Products in stages against direct unification: 5,919
  balanced flows of height at most 2 and rank at most 3, and 12,000 random
  words of 1 to 7 of them. The product computed in stages, by overlay,
  equals the product given by Robinson unification of all the link
  equations (5,905 words solvable as paths), and closing it without
  renaming apart agrees with the unification of the cycle (482 words
  solvable as cycles). Control: the flow (X, a) → (b, X) does not close,
  while closing it with its two sides renamed apart would succeed.
  Supports `flows:stages` (Section 2) and `thm:automaton`, parts (2) and
  (3) (Section 5). 0.9 s. `472b7693a25f8ec6`.
- `residual_size_check.py`. Largest residuals at rank at most 2. The
  witness path of Theorem "Largest residuals" for h at most 8 and
  2h + 1 <= m <= 2h + 24 (192 cases): its flows are balanced, of rank at
  most 2, with at most m nodes and height at most h, and the left argument
  of its residual, computed by Robinson unification of all the link
  equations, has exactly M(m, h) nodes. For (m, h) = (3, 1), (5, 1),
  (5, 2), (7, 2), (7, 3) and (9, 3), all the balanced flows of rank at most
  2 over one symbol (11, 11, 75, 252, 708 and 4,424 flows): the largest
  left argument of a residual of a path of them, a longest path in the
  finite graph of the right arguments, is M(m, h). The closed forms of
  Corollary "Two closed forms": M(m, h) = 2^(h+1) - 1 exactly when
  m >= 2^(h-1) + 3, for 2 <= h <= 14, and M(2h + 1, h) = (h^3 + 5h + 3)/3
  for h <= 60; M(15, 4) = 31, where Theorem "Polynomial residuals" allows
  175. Supports `comp:residual-size` and `comp:closed-forms` (Section 3).
  4.6 s. `70b173e4e301a5bb`.

## The script of `focus/` (Section 4)

- `check_tape_test.py`. The tape test of Section 4. For each of the two
  points, every word of length at most 8 over the four pairs of a clause
  and a flow (87,380 words), decided by Robinson unification of the
  equations of its cycle with the occurs check, is solvable exactly when
  the proof says: for v, the flows are all (y, y) and the walk is closed;
  for u, the walk is closed and the letters are constant on each edge.
  The counts W_n(v) = C(n, n/2) and W_n(u), the sum of 2^(edges crossed)
  over the closed walks, are 2, 6, 20, 70 and 4, 20, 100, 500 for n = 2,
  4, 6, 8, and 0 for odd n. The probe [a+(y), b-(y)] for n at most 6: the
  two constant words for u, one word for v. The number of closed walks
  that reach a level, for n at most 12, and the lower bound on W_6t(u) for
  t = 1, 2, 3, computed from the formula. Condition (4) of Theorem "The
  flow order" on 10 explicit rectangles and on 40,000 random ones (seed
  2026, terms of depth at most 4; 2,785 meet both flows of u). Supports
  `focus:tape` (Section 4). 10.8 s. `c59f37f9ee711b87`.

## The scripts of `types/` (Section 8)

- `feasible_cov.py`. Feasible sets, cover numbers and lb(E) of the 35
  relations with at most three rows and three columns, every row and
  column meeting the relation, up to permutations of the rows and of the
  columns, and of named relations; for the 15 whose components are
  complete, lb(E) equals 2 + max min(m_k, n_k). The identity of
  `types:lem-all-pairs`, exactly, in five cases. Supports
  `types:prop-lower-bound`, `types:prop-small-relations` and
  `types:cor-feasible` (Section 8). 0.1 s. `72951dc1a3c41376`.
- `upper_bound.py`. The least number of tests of the construction of
  `types:lem-chain-bases`, over the divisions of E into
  cov(E) feasible sets and the placements of the lifts of the pairs inside
  components that are not in E: lb(E) for 29 of the 35 relations, 5 for
  the six others, 6 for the octagon (which takes 5 with three feasible
  sets, by `designs.py`); never below lb(E). Supports
  `types:prop-small-relations` (Section 8). 3.1 s. `a07c7ce5cc2f298f`.
- `species_check.py`. The decomposition of `types:lem-rank-one`(1), exact
  up to the order 7 in u, in seven cases with classes of cycle rank at
  most 1; a control with classes of cycle rank 2 differs, as it must.
  Supports `types:lem-rank-one` (Section 8). 0.04 s. `cd545fadf0492922`.
- `exclusion.py`. A search that excludes test bases with few tests for
  the points of `types:thm-bases-fin`(3). It places a source killer for
  each row, a sink killer for each column and a critical test for each
  pair of E on m tests, under the rules of the proof of
  `types:prop-lower-bound` and the side rule of the proof of
  `types:thm-joint-critical`, and excludes a placement when a bad clause
  of a finite family survives every test by `types:lem-survival`, or when
  the kills of the gaps and of at most 32 further bad clauses cannot be
  shared out so that each sealed test keeps a potential
  (`types:lem-sealed`). It uses no other rule, and counts a placement as
  not excluded when a search reaches its node limit. For the relation of
  `types:thm-spider` it excludes every placement on 3 and on 4 tests (0
  and 8 placements); controls on 5 tests, where the construction of
  `types:prop-small-relations` gives test bases, leave a placement open
  for that relation (of 5,292) and for the hexagon (of 125). Supports
  `types:thm-spider` (Section 8). 26.1 s. `2873bf30cc942fd1`.
- `census.py`. The 68 connected relations with at most seven pairs, up
  to permutations of the rows and of the columns and transposition (1,
  1, 2, 4, 7, 17 and 36 with 1 to 7 pairs), the octagon, and the
  relation of `types:thm-spider` with the pairs (3, 4) and (4, 4):
  cov(E) and lb(E) by `feasible_cov.py`, the least number ub of tests of
  the construction by `upper_bound.py`, and, when ub > lb(E), the
  verdict of `exclusion.py` on lb(E) tests. ub is at most lb(E) + 1 on
  all 68, and equals lb(E) on 36; on 10 of the other 32, among them the
  hexagon and the paths of six and seven pairs, every placement on 4 =
  lb(E) tests is excluded; on 22 a placement stays open; the octagon and
  the larger relation have lb 4 and ub 6, and every placement on 4 tests
  is excluded (the octagon takes 5 tests with three feasible sets, by
  `designs.py`). Supports the computed values after `types:thm-spider`
  (Section 8) and Section 9.3. 519.3 s. `9278ae2f5047f043`.
- `staircase.py`. The cover numbers of the staircases T_n = {(i, j) :
  i, j <= n, i + j >= n + 1} for 3 <= n <= 7: the n rows are feasible,
  and a complete search finds no division of T_n into n - 1 feasible
  sets, so cov(T_n) = n; R_nn = T_n, so lb(T_n) = n + 2. For n <= 5, a
  second count from the definitions: 23, 72 and 201 nonempty feasible
  sets, of which 8, 16 and 28 are maximal, and no n - 1 maximal ones
  cover T_n. For the 923 relations with nested rows within six rows and
  six columns, cov(E) = min_r (r + lambda_(r+1)): the sets of the proof
  cover E, and no division into one set fewer exists (at most 612 search
  nodes); R_1j = E at a full column j, so lb(E) = 2 + cov(E). Supports
  `types:thm-ferrers` (Section 8). 1.7 s. `0780a6b897e67f12`.
- `covers.py`. The connected relations with at most six pairs, up to
  permutations of the rows and of the columns and transposition (1, 1,
  2, 4, 7 and 17 with 1 to 6 pairs): only the hexagon and T_3 have a
  cover number of 3 or more, both 3 with six pairs, and the 24 trees
  among them have cov(E) <= 2; no three pairs of the hexagon form a
  feasible set; the relation G of `types:lem-cover-numbers`(5) and its
  transpose have the cover number 4; T_5' has 15 pairs, cov 5, R_55 =
  T_5' and lb 7, and T_5 has cov 5 and lb 7. For trees (those above, the
  15 complete trees U_{d,h} with d, h <= 4 and at most 200 pairs, the
  largest with 120, and
  300 random trees with at most 40 pairs, fixed seed) the three classes
  of levels modulo 3 are feasible and each R_ij is a row and a column.
  Reads `staircase.py`. Supports `types:lem-cover-numbers`,
  `types:prop-seven-tests` and `types:lem-trees` (Section 8 and its
  appendix). 2.2 s. `d4d3b871942598d0`.
- `designs.py`. Test bases of the construction of
  `types:lem-chain-bases`, checked against its criterion of chains (1),
  for the paths of 1 to 40 pairs, the
  cycles of 2n pairs with 3 <= n <= 40, the staircases T_1 to T_12 and
  the 923 relations with nested rows within six rows and six columns
  (the r longest rows, for a best r, and the other pairs column by
  column, with every gap in x_+; for the staircases also their n rows,
  with every gap in x_+), T_5' of `types:prop-seven-tests` (its
  five rows, with the gaps in the tests of the rows 2 to 4), the tree Y_7 of
  `types:prop-assignment-numbers`(1), the relation of
  `types:thm-spider` and the tree of nine pairs that contains it: the
  sets are feasible and cover E, every gap is lifted once, no chain of
  the lifts of a test closes up or runs from a row to a column of its
  set, and the tests number at most 5, 5, n + 2, 2 + cov(E), 7, 5, 5 and
  5. For the relations with nested rows and T_5' these are not the bases
  of the proofs of `types:thm-ferrers` and `types:prop-seven-tests`,
  which place the gaps by the lines of a least cover
  (`types:lem-line-covers`), but have as many tests. It checks numbers of
  `types:lem-chain-bases`(3) for these bases of the relations with nested
  rows (nu_i = -2 lambda_i and nu'_j = 1 - 2 rho_j, with rho_j the least
  number of pairs in a row of the column j) and of T_5', which the paper
  does not print, and those that the paper prints for Y_7. lb(E) = 4 for
  the paths of 3 to 12 pairs
  and the cycles with n <= 10, lb(E) = 2 + cov(E) = 4 for the two trees,
  and lb(E) = 4, cov(E) = 3 for Y_7. Controls: nine wrong designs, one
  of them with wrong numbers, are rejected, each by the check named.
  Supports `types:prop-small-relations`(2), `types:thm-ferrers`,
  `types:prop-seven-tests`, `types:prop-assignment-numbers`(1) and
  `types:thm-spider` (Section 8). 0.2 s. `f41de5305357cc12`.
- `assignments.py`. Assignment numbers lb2(E): the least number of tests
  on which every row, every column and every pair of E can be given a
  test under the rules (1) to (3) of `types:prop-assignments`, by a
  complete search that gives the rows and the columns their tests, each
  new test opened as the least unused one, and then places the pairs;
  every assignment found is checked against the rules directly. Values:
  Y_7 cov 3, lb 4, lb2 5 (no assignment on 4 tests, 145 search nodes);
  the relation of `types:thm-spider` cov 2, lb 4, lb2 4; that relation
  with (3, 4) and (4, 4) cov 3, lb 4, lb2 5 (106 nodes); the path of six
  pairs cov 2, lb 4, lb2 4; the cycles with 3 <= n <= 8 cov 3 for odd n
  and 2 for even n, lb 4, lb2 4. The relation H of
  `types:rem-heawood` (21 pairs, any two columns share exactly one row):
  cov 4 (no division into three feasible sets), lb 4, the three paths
  from the row 1 to the column 2, and no assignment on 4 or 5 tests
  (1,838 and 94,463 nodes), so lb2 6. Controls: a plain enumeration of
  all the maps on 4 tests agrees for Y_7 and for the relation of nine
  pairs (none) and for the relation of `types:thm-spider` (some);
  without rule (2) Y_7 has an assignment on 3 tests, and without rule
  (3) the hexagon has one on 3 tests, which it has not with the rule.
  Supports `types:prop-assignments`, `types:prop-assignment-numbers` and
  `types:rem-heawood` (Section 8 and its appendix). 2.2 s.
  `5dcb825f3ba9c66c`.
