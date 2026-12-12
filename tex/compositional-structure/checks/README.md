# Computed checks

These scripts compute both sides of the staging theorem of *A Theory of
Compositional Interaction I: Staging, Symmetry and Information Loss*,
(X_A + W)_B ~ (X + W)_{A u B} for W free of A, and of some of its
consequences, on small ground programmes with groups, by enumeration. The
last subsection of Appendix C of the paper, "The computed check of the
staging theorem", describes them. They need Python 3 and its standard
library only. Run them from this folder:

    python3 -I -B staging_check.py 5 400 3        hand-picked cases, then 400 random programmes
    python3 -I -B staging_mutations.py 5 400      the mutation tests
    python3 -I -B staging_check.py 6 400 5        the same as the first, with N = 6
    python3 -I -B staging_targeted.py 6 200 11    200 targeted programmes
    python3 -I -B staging_targeted.py 7 150 23    150 targeted programmes, with N = 7

The arguments are N, the largest number of leaves of a class that is
enumerated, the number of random programmes, and the seed of the random
generator; `staging_mutations.py` always uses the seed 7. So every run with
the same arguments gives the same cases. With `-I` the folder of a script is
not on the import path, so `staging_targeted.py` and `staging_mutations.py`
add their own folder before importing `staging_check.py`; `-B` keeps Python
from writing a `__pycache__` folder.

## Files

| file | contents |
| --- | --- |
| `staging_check.py` | the enumeration: accepted interactions of a ground programme with groups, their classes as orbits, the orders of their automorphism groups, the residual programme X_A with its groups, kernels included; the comparisons 1 to 5 below; run directly, it checks eight hand-picked cases and then random programmes |
| `staging_targeted.py` | targeted programmes: the first-stage classes keep literals on e, which the second stage links again; comparisons 1 to 4 |
| `staging_mutations.py` | breaks comparison 1 in three ways and counts how often it then fails; a test of the check, not part of it |
| `run-random-n5.log`, `run-random-n6.log`, `run-targeted-n6.log`, `run-targeted-n7.log`, `run-mutations-n5.log` | the output of the five recorded runs |

The comparisons:

1. staging: (X_A + W)_B against (X + W)_{A u B}, for W free of A;
2. inert survivors: (X_A + W)_B against (X_A + W)_{A u B};
3. three stages: ((X_C)_A)_B against X_{C u A u B};
4. weights: for a programme Z, the sum of 1/|Aut| over the classes of
   Z on B, against the sum of prod_j |G_j|^(-t_j) / |Aut| over the classes
   of the same interactions with the groups of Z made trivial, where t_j is
   the number of instances of the clause j;
5. (P1) alone: (X_A + Y)_{A u B} against (X + Y)_{A u B}, with X_A
   executed relative to the obligations of X only, and Y with no label on A
   but with obligations on A.

## Reading of the definitions

- Every item is ground: a literal is one of the symbols b, c, e with a sign
  (its argument is nil), and a term is one of the constants a, d. Every
  item is its own label and its own value, so links and requirement read
  the items, every admissible interaction is solvable, and the residual of
  an interaction is the multiset of the items at its unlinked occurrences.
- A clause carries a finite group: its order, kernel included, and the
  permutations of positions through which it acts, each of which keeps the
  items. Every weight and degree is 1.
- An interaction is a list of instances with a set of disjoint links between
  their occurrences, each joining two complementary literals (the same
  symbol, opposite signs) on a selected symbol. It is accepted when it is
  connected and every occurrence required on the selection, a literal on a
  selected symbol that is complementary to an obligation, is linked.
- An isomorphism is a bijection between instances of the same clauses, with
  a group element at each instance, that carries links onto links. For t_j
  instances of each clause j, the group H_t = prod_j (G_j wr S_{t_j}) acts
  on the accepted interactions; the classes are its orbits, and
  |Aut| = |H_t| / |orbit|.
- The residual programme X_A has one clause for each class: the items at
  the unlinked occurrences of a representative, with the automorphism group
  of the representative, kernel included, acting on those positions. Each
  clause records its leaves, the clauses of X at the instances of the
  representative, and execution keeps the obligations.
- Every enumeration stops at N leaves in total. Expansion keeps leaves, so
  each comparison is exact for the classes with at most N leaves.
- Two sides agree when, for each residual and each multiset of leaves, the
  sorted lists of the orders |Aut| of their classes are equal. A script
  prints `None` for a comparison that agrees, and otherwise the first key
  that differs with the two lists.
- A case is skipped when computing the action of an automorphism group on
  positions would enumerate more than 400000 group elements.

## Recorded runs

The five runs below were made with these files and Python 3.14.0, and their
output is kept in the logs. The last line of each log, added by the shell
that ran the command, gives its exit status and its time in seconds. Every
comparison holds, except in the hand-picked case that breaks a hypothesis,
where the difference is expected, and in the mutations, which break the
check on purpose.

| run | command | what | result | numbers | seconds | log |
| --- | --- | --- | --- | --- | --- | --- |
| random, N = 5 | `staging_check.py 5 400 3` | 8 hand-picked cases; 400 random programmes, comparisons 1 to 5 | pass; the eighth hand-picked case differs, as expected | hand-picked: 5, 5, 20, 4, 1, -, 1, 2 staged classes; random: 400 run, 1413 classes compared by 1 and 2, 909 by 3, 1411 by 5; A not in B in 185 programmes, a nontrivial group in X + W in 314, a kernel in 292, obligations on A for 5 in 351; failures 0 | 5 | `run-random-n5.log` |
| mutations, N = 5 | `staging_mutations.py 5 400` | comparison 1 on 400 random programmes, and three broken versions of it | the theorem holds for 400; each broken version fails for some | 1504 staged classes, 961 with a nontrivial automorphism group, 27 with two or more instances, one of a clause of X_A with two or more leaves; fails with the groups of X_A forgotten for 252 programmes, with their kernels dropped for 229 of the 234 whose X_A has a kernel, with the direct side on B for 35 of the 179 with A not in B | 2 | `run-mutations-n5.log` |
| random, N = 6 | `staging_check.py 6 400 5` | as the first run | pass; the eighth hand-picked case differs, as expected | hand-picked: 9, 9, 34, 11, 1, -, 1, 2; random: 400 run, 1764, 1077 and 2162 classes; 182, 312, 294 and 341 programmes; failures 0 | 19 | `run-random-n6.log` |
| targeted, N = 6 | `staging_targeted.py 6 200 11` | 200 targeted programmes, comparisons 1 to 4 | pass | 200 run; A not in B in 114; 3322 staged classes, 2005 on three stages; 1447 with two or more instances, one of a clause of X_A with two or more leaves, of which 959 have a nontrivial automorphism group and 1071 such an instance whose clause has a nontrivial group; failures 0 | 41 | `run-targeted-n6.log` |
| targeted, N = 7 | `staging_targeted.py 7 150 23` | 150 targeted programmes, comparisons 1 to 4 | pass | 138 run, 12 skipped; A not in B in 91; 4853 and 3430 classes; 1560, of which 468 and 1162; failures 0 | 202 | `run-targeted-n7.log` |

The hand-picked cases, in the order of the log: the programme
[b+, b-, e+] with the context [e-, a] + [e-, d], A = {b}, B = {b, e} and
then B = {e}; the same with the clause [b+, b-] added, B = {e}; three
stages, on b, e and c, of [b+, b-, e+, c+] + [e-, c-] + [c-, a];
[c+, c+, e+] + [c-] + [e-, a], whose first clause has a group of order 4
acting through the exchange of its two c+, on c and then on e, and its
weights on {c, e}; and (P1) alone, X = [c+, e+] + [e+, e+], the second
clause with the exchange of its positions, Y = [e-, a] with the obligation
c-, A = {c}, B = {c, e} and then B = {e}. In the last case A is not
contained in B, and the staged side has a class with the residual [c+, a]
and the leaves [c+, e+] and [e-, a] that the direct side does not have.
