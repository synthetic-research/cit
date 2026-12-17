# Computed checks

These scripts compute both sides of the main identities of *A Theory of
Compositional Interaction II: Algebra* on examples and random programmes,
exactly, with rational coefficients. The appendix "Computed checks" of the
paper lists them in one table, and the record
`tex/algebra/record/computed-checks.md` describes them. Until December 2026
this folder was `tex/algebra-of-execution/checks`, beside the previous
version of the paper, whose Appendix A described them.
They need Python 3 and its standard library only. There are five groups:

- the checks C0 to C9 compute under completeness, on the algebra of
  configurations, for weighted plain programmes under completeness;
- the checks L0 to L7, and the exact-conditions check, compute on labelled
  configurations, relative to a set of obligations;
- the checks M1 to M4 compute on interactions, relative to obligations that
  are fixed in every stage, for staging with multiplicities (Theorem
  "Staging adds multiplicities" of the paper);
- the check Z1 computes cycle indices, for programmes with ground lists and
  groups (the cycle-index form of execution);
- the check U1 computes, modulo idempotency and modulo commutativity with a
  unit, the combinations of unifiers that count the solutions of equations
  (the theorem "Decomposable theories" and the proposition "Idempotency and
  commutativity with a unit").

The code, its comments and the tables it prints keep the names of an
earlier draft of the paper: *closure* is completeness, an *item* is an
expression, a *selection* is a set of executed symbols, `S(X)`, the
*weighted image* of a programme `X`, is its series mu(X), a *residual
programme* is an execution, *uncolouring* (`Unc_O`) is freezing, the
indeterminate `p[e,l]` of the check Z1 is zeta_{e,l}, and `chi_k(G)` is
the number of proper colourings of the graph `G` with `k` colours. The tables below are copied from the runs, so they keep these
names.

Run them from this folder:

    python3 -I -B checks.py                      the checks C0 to C8
    python3 -I -B checks.py C3 C7                only the named checks
    python3 -I -B complexity.py                  the check C9
    python3 -I -B labchecks.py                   the checks L0 to L7
    python3 -I -B labchecks.py L4 L5             only the named checks
    python3 -I -B reseed.py 1000 L4 L5 L7        the named checks among L1 to L7,
                                                 with every seed increased by 1000
    python3 -I -B conditions.py 2001 2002 2003   the exact-conditions check, once per seed
    python3 -I -B mutations.py                   the mutation tests of C0 to C8
    python3 -I -B multiplicities.py 1 30 3       the checks M1 to M3: seed 1, 30 cases, degree 3
    python3 -I -B multiplicities.py 2 120 3 bias the same, seed 2, 120 biased cases
    python3 -I -B multiplicities_mutants.py 5 120 3
                                                 the check M4: seed 5, 120 biased cases
    python3 -I -B multiplicities_forced.py 7 120 3
                                                 the check M4 with an obligation on c: seed 7
    python3 -I -B cycleindex.py 1 60 3           the check Z1: seed 1, 60 cases, degree 3
    python3 -I -B cycleindex.py 3 300 4          the same, seed 3, 300 cases, degree 4
    python3 -I -B cycleindex.py 4 100 5          the same, seed 4, 100 cases, degree 5
    python3 -I -B decomposable.py I 3 600        the check U1 modulo idempotency: seed 3, 600 systems
    python3 -I -B decomposable.py CU 3 300       the same modulo commutativity with a unit: seed 3,
                                                 300 systems

The random generators have fixed seeds, so every run gives the same cases.

## Files

| file | contents |
| --- | --- |
| `terms.py` | the code that both sides share: terms, literals and expressions; Robinson unification with the occurs check; the canonical form of configurations |
| `tsalg.py` | the algebra side under completeness: the graded configuration algebra, the contraction operator, the completeness projection, exponential and logarithm, expectation and execution, the fusion bracket, the contraction flow, the augmentation |
| `interactions.py` | the enumeration side under completeness: the series of an execution, by listing interactions, sorting them into isomorphism classes and counting automorphisms by brute force |
| `checks.py` | runs the checks C0 to C8 and prints a table; it also holds the test-only code (a second unification algorithm, the brute-force canonical form, power series, determinants and graph walks) |
| `complexity.py` | the check C9: for two clauses of degree 1 on one symbol, the coefficient of z^2 [ ] by both sides, against a count of the solvable permutations by backtracking, with its own unification, and against the closed forms (products of factorials, permanents, proper colourings) |
| `mutations.py` | breaks one function at a time and records which of the checks C0 to C8 notice; a test of the checks, not part of them |
| `labterms.py` | the code that both sides of the labelled checks share: labelled expressions and the canonical form of labelled configurations, complementarity and requirement |
| `labalg.py` | the algebra side relative to obligations: contraction, the requirement projection, expectation and execution, on top of the series arithmetic of `tsalg.py` |
| `labinter.py` | the enumeration side relative to obligations: programmes with trivial groups and their obligations, their series, their executions |
| `labchecks.py` | runs the checks L0 to L7 and prints a table |
| `reseed.py` | runs some of the checks L1 to L7 with every seed increased by a given offset |
| `conditions.py` | the exact-conditions check: the identities T1 to T6 on random pools of labels that need not lie in the obligations |
| `multiplicities.py` | the checks M1 to M3, self-contained: unification, canonical forms of labelled clauses, interactions relative to fixed obligations, stagings, and the series of an execution in stages against the prediction with the factor c_m of each interaction |
| `multiplicities_mutants.py` | the check M4: staging commutes, the prediction holds, and two wrong predictions fail |
| `multiplicities_forced.py` | the check M4 with an obligation on the shared symbol c, so that forced links on c are common |
| `cycleindex.py` | the check Z1, self-contained: programmes with ground lists and groups; the cycle index of the accepted interactions, from their classes and automorphism groups, against Log, the pairing, the projection and Exp applied to the cycle index of the programme |
| `decomposable.py` | the check U1, self-contained: terms modulo idempotency of a binary symbol `f`, or modulo commutativity of `f` with the unit `e`, beside a free binary and a free unary symbol; the recursion of the proof of the theorem "Decomposable theories", which turns a system of equations into an integer combination of solved unifiers; the count of every ground substitution with values in a finite universe through these unifiers, against the indicator of its solutions; and the order check, which splits the equations of a system in every order; it raises an exception on any mismatch and on any dependence on the order |
| `decomposable-output.txt` | the recorded output of the two runs of the check U1 listed under "Runs" |

`tsalg.py` and `interactions.py` do not import each other; each imports only
`canonical`, `rename`, `substitute` and `unify` from `terms.py`. Likewise
`labalg.py` and `labinter.py` do not import each other, and `labinter.py`
imports neither `tsalg.py` nor `labalg.py`. The test code of `labchecks.py`
takes the second unification algorithm from `checks.py`. `complexity.py`
imports both sides, as `checks.py` does; its count by backtracking uses
neither of them, nor the unification of `terms.py`. `multiplicities.py`
imports none of the other files; `multiplicities_mutants.py` imports it, and
`multiplicities_forced.py` imports both. `cycleindex.py` imports none of the
other files; its two sides share only the polynomial arithmetic and the map
from a list with a symmetry to its monomial. `decomposable.py` imports none
of the other files; its two sides share only the normal forms of terms and
substitution.

## Reading of the definitions

- `f^s` is `f^s(nil)`, and `f(t)` is the pair `(f, t)`.
- A pair is unordered: one occurrence holds `f^+(t)`, the other `f^-(u)`,
  with `f` among the executed symbols. Inside a configuration the variables
  are shared: the two ends of a pair are not renamed apart.
- Isomorphisms of interactions are bijections between instances of the same
  index that keep positions and links. Links inside one instance are
  allowed.
- The canonical form puts each connected factor in its least serialisation
  over all orders of its expressions, with variables numbered in order of first
  appearance, and sorts the factors.
- A labelled expression `(e | e')` has a value `e` and a label `e'`. Links are
  formed on values, and requirement is read on labels: an occurrence is
  required on `B` relative to `O` when its label is a literal on `B`
  complementary to an element of `O`. Each label is put in its own
  canonical form and its variables are frozen into constants, so that the
  canonical form renames the values jointly and each label on its own.
- The programmes of the enumeration side have trivial groups; their
  obligations are their labels and a support. An execution, whose clauses
  have the groups `Aut`, is listed with trivial groups and the weights
  `w / |Aut|`, which gives the same series (the corollary "Presentation
  invariance" of the paper).
- In the checks M1 to M4 the obligations are fixed in every stage and need
  not contain the labels. A link is free when neither of its labels is
  required, and forced otherwise. A stage sums over all the accepted
  interactions on its instances, with the weight divided by the factorials
  of the numbers of instances of each index; this is the sum over classes
  with the groupoid weights. The series of a stage is read as a programme
  with trivial groups, one clause for each term, for the next stage. The
  prediction gives each interaction accepted on the union of the stages
  the product of m_f over its free links, where m_f is the number of stages
  that contain f.
- In the check Z1 the lists are ground and labelled by themselves, so a
  pair is admissible on the executed symbols, and then solvable, exactly
  when it holds f^+(t) and f^-(t) with f among them. A requirement set is
  given by pairs (f, s) of a symbol and a sign, and contains f^s(t) for
  every t: it is the requirement of the obligations f^{-s}(x). A group is
  the list of the permutations of positions by which its elements act, one
  for each element, so a kernel of order 2 lists each permutation twice.
  The monomial of a list with a symmetry has one factor p[e,l] for each
  cycle of length l on positions holding e.
- In the check U1 a term is in normal form when no subterm is `f(t, t)`,
  modulo idempotency, or when no argument of `f` is `e` and the two
  arguments of `f` are in a fixed order, modulo commutativity with a unit.
  The recursion takes the first equation of a system, in a fixed order of
  the equations: it drops it when it holds, eliminates a variable that does
  not occur on the other side, fails, or splits the equation into the
  finite sets of smaller equations of the proof of the proposition
  "Idempotency and commutativity with a unit", by inclusion-exclusion over
  the sets of these sets. Its unifiers are solved, so a ground substitution
  factors through each of them in at most one way. A combination is
  compared with the solutions on every ground substitution of the variables
  with values in a universe U of ground normal forms: a, b, f(a, b),
  g(a, b), h(a), f(f(a, b), a) and g(a, a), and also e modulo
  commutativity with a unit, so 7 and 8 terms. The order check takes every
  system of at least two equations that the recursion reached, splits each
  of its equations first in turn, and compares the combinations. The
  comments of `decomposable.py` call a solved unifier, up to renaming, an
  *NV form*.

## Runs

Every table below comes from a run of the files in this folder as they
stand, with Python 3.14.0. The degree is the largest power of z compared.

### C0 to C8

Every check passes; the run took 525.7 s.

| check | what | result | degrees | cases | seconds | note |
| --- | --- | --- | --- | --- | --- | --- |
| C0a | canonical form = least serialisation (brute force) | pass | - | 400 short lists, 13418 pairs, 300 long lists | 0.5 |  |
| C0b | unification = second algorithm, up to renaming | pass | - | 3000 lists (545 solvable) | 0.0 |  |
| C1 | small examples: S_A = mu = hand value | pass | z^1..z^6 | 7 | 0.1 |  |
| C2 | executing twice, S = X | pass | z^1..z^10 | 3 | 5.1 | all three = closed form |
| C2 | same, by enumeration (5 mu = S_A) | pass | z^1..z^8 | 5 | 0.4 |  |
| C2 | executing twice, S = X + 1/3 z [b+, b-] | pass | z^1..z^10 | 3 | 7.3 | all three = closed form |
| C2 | same, by enumeration (5 mu = S_A) | pass | z^1..z^8 | 5 | 3.9 |  |
| C3a | S_A = mu, hand-picked cases | pass | z^1..z^6 | 12 | 1.0 |  |
| C3b | S_A = mu, random: 2-3 clauses of 1-3 items | pass | z^1..z^6 | 600 (263 nontrivial, 138 with \|Aut\| > 1) | 32.8 |  |
| C3b | S_A = mu, random: 3 clauses of 3 items | pass | z^1..z^6 | 150 (75 nontrivial, 45 with \|Aut\| > 1) | 135.9 |  |
| C4a | (S_A)_B = S_{A u B} | pass | z^1..z^5 | 294 (72 disjoint, 42 equal, 144 nested, 36 overlapping; 157 nontrivial, 99 at both stages) | 47.3 |  |
| C4b | (S_A + T)_B = (S + T)_{A u B}, T A-free | pass | z^1..z^5 | 294 (72 disjoint, 42 equal, 144 nested, 36 overlapping; 203 nontrivial, 161 at both stages) | 142.0 |  |
| C4c | counterexample when T has an A-literal | pass | z^1..z^5 | 1 shown; random: fails 15/37 | 4.2 | identity fails, as it should |
| C5 | D_A D_B = D_B D_A (any A, B) | pass | elements of degree 1, N = 3 | 150 (106 nonzero) | 0.1 |  |
| C5 | pi_A D_B = D_B pi_A (A, B disjoint) | pass | elements of degree 1, N = 3 | 150 (145 nonzero) | 0.1 |  |
| C5 | D_A(F G) = D_A(F) G (G A-free) | pass | elements of degree 1, N = 3 | 150 (132 nonzero) | 0.3 |  |
| C5 | second-order identity for D_A | pass | elements of degree 1, N = 3 | 150 (145 nonzero) | 1.0 |  |
| C5 | {F, GH}_A = {F, G}_A H + G {F, H}_A | pass | elements of degree 1, N = 3 | 150 (140 nonzero) | 1.2 |  |
| C5 | D_A [ ] = 0 | pass | - | 7 | 0.0 |  |
| C6 | flow: pi_A(sum Psi_k) = S_A | pass | z^1..z^5 | 162 (130 with fusion) | 11.0 |  |
| C7a | two graphs: [ ] = -log det(1 - z^2 F_c G_c) | pass | z^1..z^6 | 1 | 20.2 |  |
| C7a | two graphs: rest = alternating walks | pass | z^1..z^6 | 8 configurations | 0.0 |  |
| C7a | two graphs: S_A = mu | pass | z^1..z^6 | 1 | 0.1 |  |
| C7b | three graphs, both orders (9 identities) | pass | z^1..z^6 | 9 | 108.0 |  |
| C8 | mu(split indices) = mu(merged clause) | pass | z^1..z^5 | 62 | 3.3 |  |
| C8 | plain class counts break presentation invariance | pass | z^1..z^5 | 2 shown; random: 11/60 differ | 0.0 | breaks, as it should |

### C9

Every comparison agrees; the run took 59.2 s. P2 and P3 are the paths with
two and three vertices, K3 the triangle and K4 the complete graph on four
vertices. With two colours the construction has one padding expression per edge,
and the coefficient is the number of proper 2-colourings.

| check | what | result | cases | seconds | note |
| --- | --- | --- | --- | --- | --- |
| C9a | ground: coefficient = prod m_t! or 0 | pass | 200 (110 nonzero), n <= 6, all four computations | 0.4 |  |
| C9b | separated: coefficient = perm(M) | pass | 120 random 0/1 matrices (73 nonzero), n <= 6, all four computations | 3.0 |  |
| C9c | shared, 2 colours: coefficient = chi_2(G) | pass | 40 random graphs with at most 3 edges (33 2-colourable), all four computations | 0.5 |  |
| C9c | shared, 2 colours, larger graphs | pass | 51 random graphs with up to 6 vertices (34 2-colourable), count and closed form | 0.0 |  |
| C9d | shared, 3 colours, P2: coefficient = (5!)^\|E\| chi_3(G) | pass | n = 6, count 720, all four computations | 0.0 |  |
| C9d | shared, 3 colours, P3: coefficient = (5!)^\|E\| chi_3(G) | pass | n = 12, count 172800, count and closed form | 0.9 |  |
| C9d | shared, 3 colours, K3: coefficient = (5!)^\|E\| chi_3(G) | pass | n = 18, count 10368000, count and closed form | 54.4 |  |
| C9d | shared, 3 colours, K4: coefficient = (5!)^\|E\| chi_3(G) | pass | n = 36, count 0, count and closed form | 0.0 |  |

### Mutation tests

Twelve changes to the code under completeness, one at a time, each rerun on
shortened versions of C0 to C8; every change is noticed. The run took
320.0 s.

| side | mutation | noticed by |
| --- | --- | --- |
| shared | unifier not most general | C0b, C3a, C4a, C4b, C5, C8 |
| shared | no occurs check | C3a, C4 (crash: RecursionError), C5 (crash: RecursionError); C0 timed out after 90 s |
| shared | canonical form blind to variable identity | C0a, C1, C3a, C3b, C4b, C5, C6, C8 |
| algebra | products not renamed apart | C1, C3a, C3b, C4b, C5, C6, C8 |
| algebra | D_A renames p and q apart | C3a, C3b, C5, C8 |
| algebra | D_A counts each pair twice | C1, C2, C3a, C3b, C7a, C8 |
| algebra | no closure projection | C1, C2, C3a, C3b, C4a, C4b, C8; C7 timed out after 90 s |
| algebra | X instead of log(1 + X) | C1, C2, C3a, C3b, C4a, C4b, C6, C7a, C8 |
| enumeration | instances not renamed apart | C3a, C3b, C8 |
| enumeration | no 1/\|Aut\| | C1, C2, C3a, C3b, C7a, C8 |
| enumeration | disconnected interactions kept | C1, C2, C3a, C3b, C7a, C8 |
| enumeration | pairs inside one instance forbidden | C1, C2, C3a, C3b, C8 |

### L0 to L7

Every identity holds and every control fails, as it should; the run, with
the seeds 100 to 107, took 263.8 s.

| check | what | result | degrees | cases | seconds | note |
| --- | --- | --- | --- | --- | --- | --- |
| L0a | labelled canonical form = brute force; invariant under the 3 changes | pass | - | 550 short lists, 30160 pairs (217 equal), 200 long lists, 755 must-differ | 0.5 |  |
| L0b | complementary and required = second unification algorithm | pass | - | 3000 pairs (1232 compl.), 1000 requirement tests (283 req.) | 0.0 |  |
| L1 | E_{B,O}[K] = sum over matchings (brute force), labels in O | pass | - | 4000 (1399 with D_B K != 0, 322 with E != pi, 156 with 2+ pairs) | 3.9 |  |
| L1 | E_{B,O}[K] = sum over matchings (brute force), labels not all in O | pass | - | 4000 (1764 with D_B K != 0, 760 with E != pi, 359 with 2+ pairs) | 6.1 |  |
| L2a | E_{B,O}[G] = G, G with no required occurrence (labels in O) | pass | degree 1 | 2000 (413 with E[F] != pi F, 909 with D(FG) != 0) | 3.4 |  |
| L2b | E_{B,O}[F] has no required occurrence (labels in O) | pass | degree 1 | 2000 (413 with E[F] != pi F, 909 with D(FG) != 0) | 0.0 |  |
| L2c | E_{B,O}[FG] = E_{B,O}[F] G, G no required occurrence (labels in O) | pass | degree 1, N = 2 | 2000 (413 with E[F] != pi F, 909 with D(FG) != 0) | 0.0 |  |
| L2c-ctrl | (c) fails when a label of F or G is not in O | pass | degree 1, N = 2 | 3 shown; random: fails 172/2000 | 0.9 | identity fails, as it should |
| L3 | E_{B'} E_B = E_{B u B'} (labels in O) | pass | degree 1 | 980 (240 disjoint, 140 equal, 480 nested, 120 overlapping; 552 at both stages, 462 nonzero) | 5.6 |  |
| L3-ctrl | tower with labels outside O | pass | degree 1 | 1 shown; random: fails 6/111 | 0.3 | identity fails: labels in O is needed |
| L4 | S_{B,O} = mu_{B,O}, hand-picked, O = ob(X) | pass | z^1..z^5 | 9 | 0.1 |  |
| L4 | S_{B,O} = mu_{B,O}, random, O = ob(X) | pass | z^1..z^5 | 300 (187 nontrivial, 161 with \|Aut\| > 1, 264 with loops) | 25.5 |  |
| L4 | S_{B,O} = mu_{B,O}, random, O strictly larger than ob(X) | pass | z^1..z^5 | 300 (178 nontrivial, 161 with \|Aut\| > 1, 268 with loops); 58 with a new requirement | 33.4 |  |
| L4 | S_{B,O} = mu_{B,O}, random, O arbitrary (labels may be outside O) | pass | z^1..z^5 | 300 (197 nontrivial, 169 with \|Aut\| > 1, 270 with loops) | 79.2 |  |
| L5 | mu((X_A + Y)_B) = mu((X + Y)_B) | pass | z^1..z^5 | 600 (407 A < B, 193 A = B; 428 nontrivial first stage, 123 X-Y interacting, 102 Y joined to a residual class) | 56.1 |  |
| L5 | mu((X_A + Y)_B) = (S(X)_{A,O} + S(Y))_{B,O} | pass | z^1..z^5 | 600 (407 A < B, 193 A = B; 428 nontrivial first stage, 123 X-Y interacting, 102 Y joined to a residual class) | 0.0 |  |
| L5 | S(X_A) = S(X)_{A,ob X} = S(X)_{A,O} | pass | z^1..z^5 | 600 (407 A < B, 193 A = B; 428 nontrivial first stage, 123 X-Y interacting, 102 Y joined to a residual class) | 0.0 |  |
| L5 | mu((X_A + Y)_B) = mu((X + Y)_B) | pass | z^1..z^6 | 150 (104 A < B, 46 A = B; 110 nontrivial first stage, 32 X-Y interacting, 29 Y joined to a residual class) | 40.9 |  |
| L5 | mu((X_A + Y)_B) = (S(X)_{A,O} + S(Y))_{B,O} | pass | z^1..z^6 | 150 (104 A < B, 46 A = B; 110 nontrivial first stage, 32 X-Y interacting, 29 Y joined to a residual class) | 0.0 |  |
| L5 | S(X_A) = S(X)_{A,ob X} = S(X)_{A,O} | pass | z^1..z^6 | 150 (104 A < B, 46 A = B; 110 nontrivial first stage, 32 X-Y interacting, 29 Y joined to a residual class) | 0.0 |  |
| L6 | Unc_O(D_B K) = D_B(Unc_O K) | pass | degree 1 | 2000 (897 with D != 0, 361 with E != pi) | 0.8 |  |
| L6 | Unc_O(pi_{B,Req(O)} K) = pi_B(Unc_O K) | pass | degree 1 | 2000 (897 with D != 0, 361 with E != pi) | 0.0 |  |
| L6 | Unc_O(E_{B,O}[K]) = E_B[Unc_O K] | pass | degree 1 | 2000 (897 with D != 0, 361 with E != pi) | 0.0 |  |
| L6-ctrl | first identity fails without (W1) | pass | degree 1 | smallest of a systematic search + 1 more | 0.1 | identity fails, as it should |
| L7a | L5 with the support of X_A dropped | pass | z^1..z^4 | smallest of a search; random: fails 9/150 | 2.1 | identity fails, as it should |
| L7b | L5 with Y having an A-literal complementary to a label of X | pass | z^1..z^4 | smallest of a search; random: fails 51/150 | 3.0 | identity fails, as it should |

### L1 to L7 with every seed increased by 1000

`reseed.py 1000 L1 L2 L3 L6` (10.3 s) and `reseed.py 1000 L4 L5 L7`
(720.7 s). Every identity holds and every control fails again. In L7b the
second identity fails in 9 of the 150 random cases, only where
`S(X)_{A,ob X}` and `S(X)_{A,O}` differ (15 cases), and it holds in all 150
with the first in place of the second; with the seeds of the table above
these numbers are 7 and 19.

| check | what | result | degrees | cases | seconds |
| --- | --- | --- | --- | --- | --- |
| L1 | E_{B,O}[K] = sum over matchings (brute force), labels in O | pass | - | 4000 (1324 with D_B K != 0, 341 with E != pi, 148 with 2+ pairs) | 2.2 |
| L1 | E_{B,O}[K] = sum over matchings (brute force), labels not all in O | pass | - | 4000 (1704 with D_B K != 0, 714 with E != pi, 319 with 2+ pairs) | 2.7 |
| L2a | E_{B,O}[G] = G, G with no required occurrence (labels in O) | pass | degree 1 | 2000 (393 with E[F] != pi F, 885 with D(FG) != 0) | 1.3 |
| L2b | E_{B,O}[F] has no required occurrence (labels in O) | pass | degree 1 | 2000 (393 with E[F] != pi F, 885 with D(FG) != 0) | 0.0 |
| L2c | E_{B,O}[FG] = E_{B,O}[F] G, G no required occurrence (labels in O) | pass | degree 1, N = 2 | 2000 (393 with E[F] != pi F, 885 with D(FG) != 0) | 0.0 |
| L2c-ctrl | (c) fails when a label of F or G is not in O | pass | degree 1, N = 2 | 3 shown; random: fails 168/2000 | 0.5 |
| L3 | E_{B'} E_B = E_{B u B'} (labels in O) | pass | degree 1 | 980 (240 disjoint, 140 equal, 480 nested, 120 overlapping; 555 at both stages, 444 nonzero) | 2.4 |
| L3-ctrl | tower with labels outside O | pass | degree 1 | 1 shown; random: fails 4/115 | 0.1 |
| L4 | S_{B,O} = mu_{B,O}, hand-picked, O = ob(X) | pass | z^1..z^5 | 9 | 0.0 |
| L4 | S_{B,O} = mu_{B,O}, random, O = ob(X) | pass | z^1..z^5 | 300 (190 nontrivial, 153 with \|Aut\| > 1, 267 with loops) | 39.9 |
| L4 | S_{B,O} = mu_{B,O}, random, O strictly larger than ob(X) | pass | z^1..z^5 | 300 (178 nontrivial, 159 with \|Aut\| > 1, 268 with loops); 77 with a new requirement | 52.4 |
| L4 | S_{B,O} = mu_{B,O}, random, O arbitrary (labels may be outside O) | pass | z^1..z^5 | 300 (199 nontrivial, 165 with \|Aut\| > 1, 253 with loops) | 113.1 |
| L5 | mu((X_A + Y)_B) = mu((X + Y)_B) | pass | z^1..z^5 | 600 (405 A < B, 195 A = B; 431 nontrivial first stage, 117 X-Y interacting, 102 Y joined to a residual class) | 65.4 |
| L5 | mu((X_A + Y)_B) = (S(X)_{A,O} + S(Y))_{B,O} | pass | z^1..z^5 | 600 (405 A < B, 195 A = B; 431 nontrivial first stage, 117 X-Y interacting, 102 Y joined to a residual class) | 0.0 |
| L5 | S(X_A) = S(X)_{A,ob X} = S(X)_{A,O} | pass | z^1..z^5 | 600 (405 A < B, 195 A = B; 431 nontrivial first stage, 117 X-Y interacting, 102 Y joined to a residual class) | 0.0 |
| L5 | mu((X_A + Y)_B) = mu((X + Y)_B) | pass | z^1..z^6 | 150 (108 A < B, 42 A = B; 113 nontrivial first stage, 40 X-Y interacting, 35 Y joined to a residual class) | 438.4 |
| L5 | mu((X_A + Y)_B) = (S(X)_{A,O} + S(Y))_{B,O} | pass | z^1..z^6 | 150 (108 A < B, 42 A = B; 113 nontrivial first stage, 40 X-Y interacting, 35 Y joined to a residual class) | 0.0 |
| L5 | S(X_A) = S(X)_{A,ob X} = S(X)_{A,O} | pass | z^1..z^6 | 150 (108 A < B, 42 A = B; 113 nontrivial first stage, 40 X-Y interacting, 35 Y joined to a residual class) | 0.0 |
| L6 | Unc_O(D_B K) = D_B(Unc_O K) | pass | degree 1 | 2000 (883 with D != 0, 349 with E != pi) | 0.9 |
| L6 | Unc_O(pi_{B,Req(O)} K) = pi_B(Unc_O K) | pass | degree 1 | 2000 (883 with D != 0, 349 with E != pi) | 0.0 |
| L6 | Unc_O(E_{B,O}[K]) = E_B[Unc_O K] | pass | degree 1 | 2000 (883 with D != 0, 349 with E != pi) | 0.0 |
| L6-ctrl | first identity fails without (W1) | pass | degree 1 | smallest of a systematic search + 1 more | 0.1 |
| L7a | L5 with the support of X_A dropped | pass | z^1..z^4 | smallest of a search; random: fails 12/150 | 3.6 |
| L7b | L5 with Y having an A-literal complementary to a label of X | pass | z^1..z^4 | smallest of a search; random: fails 55/150 | 5.0 |

### The exact-conditions check

`conditions.py 2001 2002 2003`. Each line gives the cases that pass out of
the cases tried; for T3b and T4b, the witnesses that fail, as they should.
Every identity holds in every case, for each seed (5.4 s, 19.5 s and 5.5 s).

| identity | seed 2001 | seed 2002 | seed 2003 |
| --- | --- | --- | --- |
| T1 disjoint tower, any O | 720 / 720 | 720 / 720 | 720 / 720 |
| T2 module law, G with no occurrence on B, any O | 938 / 938 | 937 / 937 | 942 / 942 |
| T3a tower in the covering regime for B n B' | 1237 / 1237 | 1259 / 1259 | 1266 / 1266 |
| T3b witness fails outside the covering regime | 243 / 243 | 221 / 221 | 214 / 214 |
| T4a module law in the full regime for B | 656 / 656 | 684 / 684 | 663 / 663 |
| T4b witness fails outside the full regime | 388 / 388 | 355 / 355 | 378 / 378 |
| T5 full regime iff requirement unchanged by O u L | 2100 / 2100 | 2100 / 2100 | 2100 / 2100 |
| T6 staging, T with no occurrence on B, covering on B n B' | 232 / 232 | 231 / 231 | 229 / 229 |

| identity | seed 2001 | seed 2002 | seed 2003 |
| --- | --- | --- | --- |
| T1 | both stages contract: 121; of these, pool not in the covering regime for B u B': 72 | both stages contract: 119; of these, pool not in the covering regime for B u B': 69 | both stages contract: 106; of these, pool not in the covering regime for B u B': 58 |
| T2 | E[F] != pi F: 300; of these, pool not in the covering regime for B: 148 | E[F] != pi F: 252; of these, pool not in the covering regime for B: 114 | E[F] != pi F: 280; of these, pool not in the covering regime for B: 120 |
| T3a | covering but not full regime, L not in O: 168 | covering but not full regime, L not in O: 202 | covering but not full regime, L not in O: 193 |
| T4a | L not all instances of O: 600; G with unrequired occurrences on B possible: 410 | L not all instances of O: 636; G with unrequired occurrences on B possible: 416 | L not all instances of O: 614; G with unrequired occurrences on B possible: 405 |
| T5 | full regime: 1341 | full regime: 1343 | full regime: 1360 |
| T6 | disjoint: 67; nontrivial outside the full regime for B u B' (covering, if B n B' is empty): 48 | disjoint: 71; nontrivial outside the full regime for B u B' (covering, if B n B' is empty): 52 | disjoint: 71; nontrivial outside the full regime for B u B' (covering, if B n B' is empty): 51 |

### M1 to M4

`multiplicities.py 1 30 3` (0.7 s) and `multiplicities.py 2 120 3 bias`
(86.5 s) run M1 to M3; `multiplicities_mutants.py 5 120 3` (3.3 s) and
`multiplicities_forced.py 7 120 3` (1.8 s) run M4. Every identity holds.
"fibres" is M2 and "series" M3; the last line of each of the first two runs
counts the two-stage cases in which staging differs from execution on the
union in one stage. In M4, `comm_bad` and `pred_bad` count the failures of
commutation and of the prediction, `m1_caught` and `m2_caught` the cases in
which the two wrong predictions fail (the factor m_f on every link, forced
links included, and execution on the union in one stage), and `defect` the
cases in which the prediction differs from execution on the union.

`multiplicities.py 1 30 3`:

    wire, 1 stages, closed coefficients [Fraction(1, 1), Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(1, 5)] expected -log(1-1z): [Fraction(1, 1), Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(1, 5)] OK
    wire, 2 stages, closed coefficients [Fraction(2, 1), Fraction(2, 1), Fraction(8, 3), Fraction(4, 1), Fraction(32, 5)] expected -log(1-2z): [Fraction(2, 1), Fraction(2, 1), Fraction(8, 3), Fraction(4, 1), Fraction(32, 5)] OK
    wire, 3 stages, closed coefficients [Fraction(3, 1), Fraction(9, 2), Fraction(9, 1), Fraction(81, 4), Fraction(243, 5)] expected -log(1-3z): [Fraction(3, 1), Fraction(9, 2), Fraction(9, 1), Fraction(81, 4), Fraction(243, 5)] OK
    seed 1, 30 trials, degree <= 3
    fibres: 197 accepted interactions on C checked, 0 failures
    series: 60 comparisons (two and three stages), 0 failures; two-stage cases where staging differs from direct execution: 4

`multiplicities.py 2 120 3 bias`:

    wire, 1 stages, closed coefficients [Fraction(1, 1), Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(1, 5)] expected -log(1-1z): [Fraction(1, 1), Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(1, 5)] OK
    wire, 2 stages, closed coefficients [Fraction(2, 1), Fraction(2, 1), Fraction(8, 3), Fraction(4, 1), Fraction(32, 5)] expected -log(1-2z): [Fraction(2, 1), Fraction(2, 1), Fraction(8, 3), Fraction(4, 1), Fraction(32, 5)] OK
    wire, 3 stages, closed coefficients [Fraction(3, 1), Fraction(9, 2), Fraction(9, 1), Fraction(81, 4), Fraction(243, 5)] expected -log(1-3z): [Fraction(3, 1), Fraction(9, 2), Fraction(9, 1), Fraction(81, 4), Fraction(243, 5)] OK
    seed 2, 120 trials, degree <= 3
    fibres: 628 accepted interactions on C checked, 0 failures
    series: 240 comparisons (two and three stages), 0 failures; two-stage cases where staging differs from direct execution: 21

`multiplicities_mutants.py 5 120 3`:

    seed 5, 120 trials, degree <= 3
    comm_bad 0
    pred_bad 0
    m1_caught 1
    m2_caught 26
    defect 26
    cases 120

`multiplicities_forced.py 7 120 3`:

    seed 7, 120 trials, degree <= 3, obligations on c
    comm_bad 0
    pred_bad 0
    m1_caught 22
    m2_caught 11
    defect 11
    cases 120

### Z1

`cycleindex.py 1 60 3` (0.1 s), `cycleindex.py 3 300 4` (1.9 s) and
`cycleindex.py 4 100 5` (30.4 s). The first line of each run is the case
[b+, b-] on b under completeness, with the trivial group and with a kernel of
order 2: both sides give one class in each degree. In every random case the
two sides agree; the last line counts the cases in which each of the two
mutants of the algebra side fails, as it should in some.

`cycleindex.py 1 60 3`:

    [b+, b-] on b, degrees 1..5, without and with a kernel: 2 of 2 agree with one class in each degree
    seed 1, 60 cases, degrees 1..3: 60 agree, 0 differ; 21 with no class; 90 classes, 27 with a nontrivial group, 15 whose group acts with a kernel on the residual
    mutants that fail: no factor l in 6 cases, exp and log in 6 cases; 0.1 s

`cycleindex.py 3 300 4`:

    [b+, b-] on b, degrees 1..5, without and with a kernel: 2 of 2 agree with one class in each degree
    seed 3, 300 cases, degrees 1..4: 300 agree, 0 differ; 95 with no class; 2299 classes, 789 with a nontrivial group, 619 whose group acts with a kernel on the residual
    mutants that fail: no factor l in 73 cases, exp and log in 60 cases; 1.9 s

`cycleindex.py 4 100 5`:

    [b+, b-] on b, degrees 1..5, without and with a kernel: 2 of 2 agree with one class in each degree
    seed 4, 100 cases, degrees 1..5: 100 agree, 0 differ; 36 with no class; 5745 classes, 5583 with a nontrivial group, 5504 whose group acts with a kernel on the residual
    mutants that fail: no factor l in 25 cases, exp and log in 22 cases; 30.4 s

### U1

`decomposable.py I 3 600` (29.2 s) and `decomposable.py CU 3 300` (4 min
33 s). Each run prints the size of the universe U, then the combinations of
three named equations, f(x, y) = f(u, v), x = f(x, y) and f(x, y) = a, each
unifier given by its values on the variables. The next line counts the
random systems and the ground substitutions compared, with the mismatches,
the systems whose combination is not a single unifier with the coefficient
1, those with a negative coefficient, and the largest number of unifiers in
a combination; the last line is the order check. The file
`decomposable-output.txt` holds the same two outputs.

`decomposable.py I 3 600`:

    theory I seed 3 universe size 7
    NAMED I ((('f', ('v', 'x'), ('v', 'y')), ('f', ('v', 'u'), ('v', 'v'))),) on ('x', 'y', 'u', 'v') ->
        1 [('x', ('f', ('v', 'w0'), ('v', 'w1'))), ('y', ('f', ('v', 'w0'), ('v', 'w1'))), ('u', ('v', 'w0')), ('v', ('v', 'w1'))]
        -2 [('x', ('v', 'w0')), ('y', ('v', 'w0')), ('u', ('v', 'w0')), ('v', ('v', 'w0'))]
        1 [('x', ('v', 'w0')), ('y', ('v', 'w1')), ('u', ('f', ('v', 'w0'), ('v', 'w1'))), ('v', ('f', ('v', 'w0'), ('v', 'w1')))]
        1 [('x', ('v', 'w0')), ('y', ('v', 'w1')), ('u', ('v', 'w0')), ('v', ('v', 'w1'))]
    NAMED I ((('v', 'x'), ('f', ('v', 'x'), ('v', 'y'))),) on ('x', 'y') ->
        1 [('x', ('v', 'w0')), ('y', ('v', 'w0'))]
    NAMED I ((('f', ('v', 'x'), ('v', 'y')), ('c', 'a')),) on ('x', 'y') ->
        1 [('x', ('c', 'a')), ('y', ('c', 'a'))]
    systems 600 ground substitutions 467754 mismatches 0 non-unitary 17 with negative coefficient 11 max support 4
    order check: systems with >= 2 equations reached 29918 order-dependent 0

`decomposable.py CU 3 300`:

    theory CU seed 3 universe size 8
    NAMED CU ((('f', ('v', 'x'), ('v', 'y')), ('f', ('v', 'u'), ('v', 'v'))),) on ('x', 'y', 'u', 'v') ->
        4 [('x', ('c', 'e')), ('y', ('c', 'e')), ('u', ('c', 'e')), ('v', ('c', 'e'))]
        1 [('x', ('c', 'e')), ('y', ('f', ('v', 'w0'), ('v', 'w1'))), ('u', ('v', 'w0')), ('v', ('v', 'w1'))]
        -2 [('x', ('c', 'e')), ('y', ('v', 'w0')), ('u', ('c', 'e')), ('v', ('v', 'w0'))]
        -2 [('x', ('c', 'e')), ('y', ('v', 'w0')), ('u', ('v', 'w0')), ('v', ('c', 'e'))]
        1 [('x', ('f', ('v', 'w0'), ('v', 'w1'))), ('y', ('c', 'e')), ('u', ('v', 'w0')), ('v', ('v', 'w1'))]
        -2 [('x', ('v', 'w0')), ('y', ('c', 'e')), ('u', ('c', 'e')), ('v', ('v', 'w0'))]
        -2 [('x', ('v', 'w0')), ('y', ('c', 'e')), ('u', ('v', 'w0')), ('v', ('c', 'e'))]
        -1 [('x', ('v', 'w0')), ('y', ('v', 'w0')), ('u', ('v', 'w0')), ('v', ('v', 'w0'))]
        1 [('x', ('v', 'w0')), ('y', ('v', 'w1')), ('u', ('c', 'e')), ('v', ('f', ('v', 'w0'), ('v', 'w1')))]
        1 [('x', ('v', 'w0')), ('y', ('v', 'w1')), ('u', ('f', ('v', 'w0'), ('v', 'w1'))), ('v', ('c', 'e'))]
        1 [('x', ('v', 'w0')), ('y', ('v', 'w1')), ('u', ('v', 'w0')), ('v', ('v', 'w1'))]
        1 [('x', ('v', 'w0')), ('y', ('v', 'w1')), ('u', ('v', 'w1')), ('v', ('v', 'w0'))]
    NAMED CU ((('v', 'x'), ('f', ('v', 'x'), ('v', 'y'))),) on ('x', 'y') ->
        1 [('x', ('v', 'w0')), ('y', ('c', 'e'))]
    NAMED CU ((('f', ('v', 'x'), ('v', 'y')), ('c', 'a')),) on ('x', 'y') ->
        1 [('x', ('c', 'a')), ('y', ('c', 'e'))]
        1 [('x', ('c', 'e')), ('y', ('c', 'a'))]
    systems 300 ground substitutions 375808 mismatches 0 non-unitary 29 with negative coefficient 11 max support 13
    order check: systems with >= 2 equations reached 33553 order-dependent 0
