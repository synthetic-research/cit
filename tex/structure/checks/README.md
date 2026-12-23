# Computed checks

These scripts check results of *A Theory of Compositional Interaction I:
Structure* by enumeration. They need Python 3 and its standard library
only. The paper's appendix "Mechanisation and computed checks" lists them,
and the record `../record/computed-checks.md` describes them, with the
other computed checks of the paper. There are three sets:

- `staging_check.py`, `staging_targeted.py` and `staging_mutations.py`
  compute both sides of the staging theorem,
  (X_A + W)_B ~ (X + W)_{A u B} for W free of A, and of some of its
  consequences, on small ground programmes with groups. The section
  "The computed check of the staging theorem" of the record describes
  them.
- `multiplicity_check.py`, `multiplicity_mutations.py` and
  `multiplicity_forced.py` check that staging adds multiplicities, for a
  fixed set of obligations, on small plain programmes with variables. The
  section "The computed check of staging with multiplicities" of the
  record describes them, and the section
  [Staging with multiplicities](#staging-with-multiplicities) below says
  how to run them.
- `room_for_cancellation.py`, alone, recomputes the numbers in the proof of
  Proposition "Room for cancellation" from the recursions that the proof
  states, compares each with the printed value, and checks the recursions
  against the definitions for small arguments. The section "The computed
  check of the room for cancellation" of the record describes it, and the
  section [Room for cancellation](#room-for-cancellation) below says how to
  run it.

## The staging theorem

Run the first set from this folder:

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

### Files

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

### Reading of the definitions

- Every expression is ground: a literal is one of the symbols b, c, e with a sign
  (its argument is nil), and a term is one of the constants a, d. Every
  expression is its own label and its own value, so links and requirement read
  the expressions, every admissible interaction is solvable, and the residual of
  an interaction is the list of the expressions at its unlinked occurrences, up to order.
- A clause carries a finite group: its order, kernel included, and the
  permutations of positions through which it acts, each of which keeps the
  expressions. Every weight and degree is 1.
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
- The residual programme X_A has one clause for each class: the expressions at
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

### Recorded runs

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

## Staging with multiplicities

Run the second set from this folder:

    python3 -I -B multiplicity_check.py 1 30 3              the wire, then 30 random programmes
    python3 -I -B multiplicity_check.py 2 120 3 bias        the wire, then 120 programmes that favour free links on A n B
    python3 -I -B multiplicity_mutations.py 5 120 3         commutation and the two mutants, on 120 such programmes
    python3 -I -B multiplicity_forced.py 7 120 3            the same, with one obligation on c

The arguments are the seed of the random generator, the number of random
programmes and N, the largest degree, that is number of instances, that is
enumerated. With `bias`, `multiplicity_check.py` draws O, A and B so as to
favour free links on A n B: O has none or one literal, with a constant
argument, and A and B each contain c and none or one other symbol.
`multiplicity_mutations.py` always draws them so, and
`multiplicity_forced.py` draws A and B so and takes for O one literal on c.
Every run with the same arguments gives the same cases. The two other scripts add
their own folder to the import path before importing
`multiplicity_check.py`.

### Files

| file | contents |
| --- | --- |
| `multiplicity_check.py` | the enumeration: accepted interactions of a plain programme with labelled expressions relative to a fixed set of obligations O, the formal sum of weights, the two-stage execution; comparisons 1 to 3 below |
| `multiplicity_mutations.py` | comparisons 4 and 5 on programmes that favour free links on A n B |
| `multiplicity_forced.py` | comparisons 4 and 5 with O one literal on c, so that forced links on A n B are common |
| `run-multiplicities-seed1.log`, `run-multiplicities-seed2.log`, `run-multiplicities-mutations.log`, `run-multiplicities-forced.log` | the output of the four recorded runs |

The comparisons:

1. the wire: for the clause [c+(x), c-(x)], labelled by itself, with O
   empty and A = {c}, executed n = 1, 2, 3 times, the coefficients of the
   part at the empty residual up to degree 5 against those of
   -log(1 - n z);
2. fibres: for each interaction accepted on A u B, with named instances, the
   pairs (L1, L2) of a first stage L1 on A whose components are accepted and
   a second stage L2 on B over their residuals that is accepted, with
   L1 u L2 the links of the interaction, number exactly 2^k, where k is the
   number of its links on A n B neither of whose labels is required (its
   free links there); and every such pair is accepted on A u B;
3. series: the formal sum of the execution on A and then on B against that
   of the execution on A u B with each interaction counted N_m times, the
   product of m_s over its free links, for m_s the number of stages that
   contain s; likewise for three stages, the third on a random set;
4. commutation: the execution on A and then on B against the execution on
   B and then on A;
5. mutants, which the check must tell from the staged side: (M1) each link
   on a symbol of A n B counted twice, forced or free; (M2) every link
   counted once, which is the execution on A u B.

### Reading of the definitions

- A term is a variable (a string), a constant or a compound with the unary
  symbol g. A literal is a symbol among a, b and c, a sign and a term; these
  three are symbols of literals, and the constants are a0 and b0. A
  labelled expression is a pair of a value and a label, two literals with the
  same symbol and sign, the value an instance of the label.
- A plain programme is a list of clauses, each a tuple of labelled expressions,
  with weight 1 and degree 1. The obligations O are a list of literals,
  the same in every stage. A label is required on a set of symbols D when
  its symbol is in D and it is complementary to an element of O: same
  symbol, opposite signs, and arguments that unify once their variables are
  renamed apart. Unification is syntactic, with the occurs check.
- An interaction is a set of disjoint links between the occurrences of
  numbered instances, each joining two complementary labels on a selected
  symbol. It is accepted when it is connected, complete (every occurrence
  required on the selection is linked) and solvable (the equations between
  the values at the ends of its links, renamed apart by instance, unify).
  Its residual is the list of the labelled expressions at its unlinked
  occurrences, values under the unifier and labels kept, up to variants.
- For t_j instances of each clause j, each accepted interaction is counted
  with the weight 1 / prod_j t_j!; summed over a class, this gives
  1 / |Aut|. The formal sum maps each degree and residual to the sum of
  these weights.
- The second stage executes the formal sum of the first as a plain
  programme, one clause for each degree and residual, whose weight is the
  coefficient. Every enumeration stops at the degree N, and degrees add up
  along the stages, so each comparison is exact up to the degree N.
- A link is free when neither of its labels is required. The prediction
  counts each accepted interaction on A u B the product of m_s over its
  free links.

### Recorded runs

The four runs below were made with these files and Python 3.14.0, and their
output is kept in the logs. The last line of each log, added by the shell
that ran the command, gives its exit status and its time in seconds. In the
mutation logs, `comm_bad` counts the programmes for which comparison 4
fails, `pred_bad` those for which comparison 3 fails, `m1_caught` and
`m2_caught` those for which the mutants differ from the staged side, and
`defect` those for which the prediction differs from the execution on
A u B.

| run | command | result | seconds | log |
| --- | --- | --- | --- | --- |
| first | `multiplicity_check.py 1 30 3` | wire OK for n = 1, 2, 3; fibres: 197 accepted interactions, 0 failures; series: 60 comparisons, 0 failures; the two-stage execution differs from the execution on A u B for 4 programmes | 1 | `run-multiplicities-seed1.log` |
| favoured | `multiplicity_check.py 2 120 3 bias` | wire OK; fibres: 628, 0 failures; series: 240, 0 failures; differs for 21 programmes | 101 | `run-multiplicities-seed2.log` |
| mutants | `multiplicity_mutations.py 5 120 3` | comm_bad 0, pred_bad 0, m1_caught 1, m2_caught 26, defect 26 | 3 | `run-multiplicities-mutations.log` |
| forced | `multiplicity_forced.py 7 120 3` | comm_bad 0, pred_bad 0, m1_caught 22, m2_caught 11, defect 11 | 2 | `run-multiplicities-forced.log` |

The checks are evidence on examples, not proofs: they compare formal sums,
not classes and automorphism groups one by one, and count the splittings of
interactions with named instances, not the morphisms of the groupoids.

## Room for cancellation

Run the third set from this folder:

    python3 -I -B room_for_cancellation.py

It takes no arguments and draws nothing at random. Its arithmetic is exact,
on Python's integers, and every comparison raises an exception when its two
sides differ, so a mismatch ends the run with a traceback and a nonzero
exit status.

### Files

| file | contents |
| --- | --- |
| `room_for_cancellation.py` | the values printed in the proof of Proposition "Room for cancellation" (`one-partner:room`); part 1, the numbers of the proof from its recursions; part 2, the recursions against the definitions |
| `run-room-for-cancellation.log` | the output of the recorded run |

The comparisons of part 1, each with the values printed in the proof:

1. a_2(1), ..., a_2(8), from a_2(n) = n n! - sum_{k=1}^{n-1} (n-k)! a_2(k);
2. beta_2(1), ..., beta_2(8), from
   N beta_2(N) = a_2(N) - sum_{d | N, d < N} d beta_2(d), each division
   checked to be exact;
3. delta_{K,K} for K = 2, ..., 8, from the definition in the statement,
   delta_{1,1} = -1, delta_{1,2} = 1 and
   delta_{K,K} = - sum_{V | K, V < K} sum_{r >= 2} delta_{V,r} beta_r(K/V),
   with beta_2 from comparison 2 and beta_r(2) = 2^(r-1) - 1, the two
   sources that the proof gives; the script stops if any other Witt
   exponent is needed. Then
   delta_{K,K} = -beta_2(K) at K = 2, 3, 5, 7; delta_{4,4}, delta_{6,6} and
   delta_{8,8}, both from the definition and from the three displays of the
   proof as printed; the lists of |delta_{K,K}| and of 2 a_2(K - 1) for
   K = 2, ..., 8; and the bounds |delta_{1,1}| <= n_{1,1} = 2,
   |delta_{1,2}| <= n_{1,2} = 1 and |delta_{K,K}| <= 2 a_2(K - 1), with
   n_{1,1} and n_{1,2} as the proof quotes them from Lemma "Minimal
   interactions of the largest rank".

The comparisons of part 2:

4. the Witt exponents beta_r(N), for r, N = 1, ..., 8, from their definition,
   sum_{n >= 0} (n!)^(r-1) z^n = prod_{N >= 1} (1 - z^N)^(-beta_r(N)),
   solved coefficient by coefficient: beta_2 against comparison 2,
   sum_{N | n} N beta_2(N) against a_2(n) of comparison 1, beta_r(2)
   against 2^(r-1) - 1, beta_r(1) = 1, and beta_1(N) = 0 for N >= 2;
5. the display of the statement,
   sum_{V | K} sum_{r >= 1} delta_{V,r} beta_r(K/V) = 0, for K = 1, ..., 8,
   with the Witt exponents of 4;
6. tr_2(n), the number of pairs of permutations of {1, ..., n} that act
   transitively, for n = 1, ..., 6, by enumeration of all pairs, and
   tr_2(n)/(n - 1)! against a_2(n) of comparison 1.

### Recorded run

The run below was made with these files and Python 3.14.0, and its output
is kept in the log, whose last line, added by the shell that ran the
command, gives its exit status and its time in whole seconds.

| run | command | result | seconds | log |
| --- | --- | --- | --- | --- |
| the proposition | `room_for_cancellation.py` | 31 comparisons, all agree; tr_2(1), ..., tr_2(6) = 1, 3, 26, 426, 11064, 413640 | 0 | `run-room-for-cancellation.log` |

The check recomputes the numbers of the proof for K <= 8 only. The bound
for K >= 9, which the proof shows by induction, is not computed.
