# Computed checks of Paper I

This record belongs to *A Theory of Compositional Interaction I: Structure*
(Paper I). Its appendix "Mechanisation and computed checks" has one table
of computed checks; this record describes them. Every check is evidence on
finite examples, not a proof: each result it supports is proved in Paper I
by hand or in Lean, or is stated there as an open question.

The first three checks have their scripts and logs in the folder
`tex/structure/checks` of this repository. The other checks were made
during the research behind the rewrite of Paper I; their scripts are not
in the repository, and this record says what they computed. Results are
named as in the previous version of Paper I (commit `c48c002f`), whose
labels the rewrite keeps for the results that survive.

## The computed check of the staging theorem

Theorem "The staging theorem" is proved by hand for programmes with groups. As a check on the proof, and on our reading of the definitions, we computed both sides of the theorem, and of some of its consequences, on small ground programmes, by enumeration. The scripts use Python 3 and its standard library only. They are in the folder `tex/structure/checks` of this repository, with the output of the five runs of the table below, and its file `README.md` says how to run them. Each run is the command `python3 -I -B`, run in that folder, followed by the script and its arguments: $N$, the number of programmes and the seed of the table. The script is `staging_check.py` for the random runs and `staging_targeted.py` for the targeted ones; `staging_mutations.py` takes $N$ and the number of programmes only, and always uses the seed $7$.

#### What is computed

The programmes are ground and given by skeletal presentations. An expression is a literal on one of the symbols $\mathrm{b}$, $\mathrm{c}$ and $\mathrm{e}$, with the argument $\mathrm{nil}$, or one of the constants $\mathrm{a}$ and $\mathrm{d}$, a plain term. Each expression is its own label and its own value, so links and requirement read the expressions, every admissible interaction is solvable, and the residual of an interaction is the list of the expressions at its unlinked occurrences. A clause carries a finite group, given by its order and by the permutations of positions through which it acts. Each permutation keeps the expressions, so it is an automorphism of the labelled list of the clause, and the order may exceed the number of permutations, which gives a kernel (Definition "Presentations"). Every weight and degree is $1$. The obligations are the labels, with, in some programmes, one more literal.

For each vector $t$ of numbers of instances, $t_j$ of the clause $j$, the scripts list the sets of links between the occurrences that make an interaction accepted: admissible, complete and connected. The group

$$H_t := \prod_j G_j \wr \mathfrak{S}_{t_j}$$

acts on these interactions; the classes are its orbits, and the automorphism group of an interaction is its stabiliser, so $|\operatorname{Aut}(\Gamma)| = |H_t| / |H_t \Gamma|$. The residual programme $X_A$ is computed as Definition "Execution" gives it: one clause for each class, with the expressions at the unlinked occurrences of a representative and the automorphism group of the representative, kernel included, acting on them. Each clause of $X_A$ records the clauses of $X$ at the instances of its representative, its *leaves*; the leaves of an interaction over $X_A + W$ are those of its residual instances and the clauses of $W$ at its other instances, so expansion keeps them. Every enumeration stops at $N$ leaves in total, and each comparison is exact for the classes with at most $N$ leaves.

Two sides are compared class by class: for each residual, a multiset of expressions, and each multiset of leaves, the sorted lists of the orders $|\operatorname{Aut}(\Gamma)|$ of the classes over them must be equal. This compares the classes, their residuals and the orders of their automorphism groups. The comparisons are:

1. *staging*: $(X_A + W)_B$ against $(X + W)_{A \cup B}$, for $W$ free of $A$ (Theorem "The staging theorem");

1. *inert survivors*: $(X_A + W)_B$ against $(X_A + W)_{A \cup B}$ (Lemma "Inert survivors"(3));

1. *three stages*: $((X_C)_A)_B$ against $X_{C \cup A \cup B}$ (Corollary "The laws", (L1) twice);

1. *weights*: for a programme $Z$, the sums of $1/|\operatorname{Aut}(\Gamma)|$ over the classes of $\mathcal{I}_B(Z)$ against the sums of $\prod_j |G_j|^{-t_j} / |\operatorname{Aut}(\Delta)|$ over the classes of the same interactions with the groups of $Z$ made trivial, for each residual and multiset of leaves, where $t_j$ is the number of instances of the clause $j$ of $Z$ (Lemma `lem:orbit-stabiliser` and Theorem "Weights"(1));

1. *(P1) alone*: $(X_A + Y)_{A \cup B}$ against $(X + Y)_{A \cup B}$, with $X_A$ executed relative to $\operatorname{ob}(X)$, and $Y$ with no label on $A$ but with obligations on $A$ (Theorem "The staging theorem": with the second stage on $A \cup B$, (P1) gives its hypotheses).

#### The programmes

Eight cases are chosen by hand. The first two split the programme of Example "Executing twice" into $X := [\mathrm{b}^+, \mathrm{b}^-, \mathrm{e}^+]$ and the context $W := [\mathrm{e}^-, \mathrm{a}] + [\mathrm{e}^-, \mathrm{d}]$, with $A := \{\mathrm{b}\}$ and $B := \{\mathrm{b}, \mathrm{e}\}$ or $B := \{\mathrm{e}\}$. The third adds the clause $[\mathrm{b}^+, \mathrm{b}^-]$ to $X$, so that the cycles on $\mathrm{b}$ mix two clauses, with $A := \{\mathrm{b}\}$ and $B := \{\mathrm{e}\}$. The fourth executes $[\mathrm{b}^+, \mathrm{b}^-, \mathrm{e}^+, \mathrm{c}^+] + [\mathrm{e}^-, \mathrm{c}^-] + [\mathrm{c}^-, \mathrm{a}]$ in three stages, on $\mathrm{b}$, on $\mathrm{e}$ and on $\mathrm{c}$. The fifth and sixth take $X := [\mathrm{c}^+, \mathrm{c}^+, \mathrm{e}^+] + [\mathrm{c}^-] + [\mathrm{e}^-, \mathrm{a}]$, whose first clause has a group of order $4$ that acts through the exchange of its two literals $\mathrm{c}^+$, so with a kernel of order $2$: they execute it on $\mathrm{c}$ and then on $\mathrm{e}$, and compare its weights on $\{\mathrm{c}, \mathrm{e}\}$, with $Z := X$. The last two check (P1) alone, with $X := [\mathrm{c}^+, \mathrm{e}^+] + [\mathrm{e}^+, \mathrm{e}^+]$, the second clause with the exchange of its positions as its group, $Y := [\mathrm{e}^-, \mathrm{a}]$, with the obligation $\mathrm{c}^-$ besides its labels, and $A := \{\mathrm{c}\}$. For $B := \{\mathrm{c}, \mathrm{e}\}$ the two sides agree. For $B := \{\mathrm{e}\}$, where $A \not\subseteq B$, the comparison of $(X_A + Y)_B$ with $(X + Y)_{A \cup B}$ fails, as Proposition "Witnesses for privacy"(1) of the record says: the staged side has one class with the plain residual $[\mathrm{c}^+, \mathrm{a}]$, whose leaves are $[\mathrm{c}^+, \mathrm{e}^+]$ and $[\mathrm{e}^-, \mathrm{a}]$, with a trivial automorphism group, and the direct side has none.

In the random runs, $A$ is one or two of the symbols $\mathrm{b}$, $\mathrm{c}$ and $\mathrm{e}$, and $B$ one to three of them. The programme $X$ has one to three clauses, on all three symbols, and $W$ none to two, on the symbols not in $A$; each clause has one to three expressions, literals and constants. The obligations of $X$ are its labels and none or one random literal. Each clause has the cyclic group generated by a random permutation of its positions that keeps its expressions, with its order multiplied by $1$, $2$ or $3$, with probabilities $3/5$, $1/5$ and $1/5$; the factor is the order of the kernel. Each programme is checked by comparisons 1 and 2; by 3, with $C$ one random symbol, and by 4, with $Z := X_A$ on $B$, both for $X$ with its labels as its only obligations; and by 5 on $A \cup B$, with $Y$ of one or two random clauses on the symbols not in $A$, and each literal on $A$ among its obligations with probability $1/2$.

In the targeted runs, the one to three clauses of $X$ are drawn from a list of thirteen clauses on $\mathrm{b}$, $\mathrm{c}$, $\mathrm{e}$ and $\mathrm{a}$, such as $[\mathrm{b}^+, \mathrm{b}^-, \mathrm{e}^+]$, $[\mathrm{b}^+, \mathrm{b}^+, \mathrm{e}^+]$ and $[\mathrm{c}^+, \mathrm{c}^+, \mathrm{e}^+]$, and the none to two clauses of $W$ from a list of six clauses on $\mathrm{e}$, $\mathrm{a}$ and $\mathrm{d}$; $A$ is $\{\mathrm{b}\}$, $\{\mathrm{b}, \mathrm{c}\}$ or $\{\mathrm{c}\}$, and $B$ is $\{\mathrm{e}\}$, $\{\mathrm{b}, \mathrm{e}\}$, $\{\mathrm{c}, \mathrm{e}\}$ or $\{\mathrm{b}, \mathrm{c}, \mathrm{e}\}$. So the classes formed in the first stage keep their literals on $\mathrm{e}$, which the second stage links again, and their automorphism groups can act on these literals. The obligations are the labels, the order of each kernel is $1$ or $2$, and each programme is checked by comparisons 1 and 2, by 3 with the stages $\mathrm{b}$, $\mathrm{c}$ and $\mathrm{e}$, in this order, and by 4 with $Z := X_A + W$ on $B$.

To see that comparison 1 notices a missing datum or a missing hypothesis, a fifth run breaks it in three ways, on $400$ random programmes as above, without the extra literal: it forgets the groups of $X_A$; it keeps their actions on positions but drops their kernels; and, when $A \not\subseteq B$, it executes the direct side on $B$ instead of $A \cup B$.

#### The runs

the table below gives the five runs. Every comparison holds in every run, except where a hypothesis is broken: in the case of Proposition "Witnesses for privacy"(1) of the record among the cases chosen by hand, and in the mutations, where the unbroken comparison holds for all $400$ programmes and each broken one fails for some. In the targeted run with $N = 7$, $12$ programmes were skipped, for which computing the action of an automorphism group on positions would enumerate more than $400{,}000$ elements.

| Run | Programmes | Classes and programmes counted | s |
|---|---|---|---|
| random, $N = 5$ | 8 by hand; 400 random, seed 3 | by hand: 5, 5, 20, 4, 1, 1 and 2 classes on the staged sides of the cases other than the weights; random: 1,413 classes compared by 1 and 2, 909 by 3 and 1,411 by 5; $A \not\subseteq B$ in 185 programmes, a nontrivial group in $X + W$ in 314, a kernel in 292, obligations on $A$ for 5 in 351 | 5 |
| random, $N = 6$ | 8 by hand; 400 random, seed 5 | by hand: 9, 9, 34, 11, 1, 1 and 2; random: 1,764, 1,077 and 2,162 classes; 182, 312, 294 and 341 programmes | 19 |
| targeted, $N = 6$ | 200, seed 11 | 3,322 classes compared by 1 and 2, 2,005 by 3; 1,447 classes with two or more instances, one of them of a clause of $X_A$ with two or more leaves, of which 959 have a nontrivial automorphism group and 1,071 such an instance whose clause has a nontrivial group; $A \not\subseteq B$ in 114 programmes | 41 |
| targeted, $N = 7$ | 150, seed 23; 138 run | 4,853 and 3,430 classes; 1,560, of which 468 and 1,162; $A \not\subseteq B$ in 91 programmes | 202 |
| mutations, $N = 5$ | 400, seed 7 | 1,504 classes compared by 1, 961 with a nontrivial automorphism group, 27 with two or more instances, one of them of a clause of $X_A$ with two or more leaves; comparison 1 fails with the groups of $X_A$ forgotten for 252 programmes, with the kernels dropped for 229 of the 234 whose $X_A$ has a kernel, and with the direct side on $B$ for 35 of the 179 with $A \not\subseteq B$ | 2 |

The five runs of the computed check, with Python 3.14.0. The cases by hand
are the eight described above, in their order; the random and targeted
runs count the classes of $(X_A + W)_B$, those on three stages, those of
comparison 5, and the classes that link again a class of two or more
leaves of the first stage. The last column gives the time in seconds. The
logs are `run-random-n5.log`, `run-random-n6.log`, `run-targeted-n6.log`,
`run-targeted-n7.log` and `run-mutations-n5.log`.

#### What is not compared

The programmes are ground, so unification is never exercised: every admissible interaction is solvable, and the residuals are the expressions at unlinked occurrences. The parts of the proofs that solve equations, such as the solvability of expansions (Theorem "Two stages are one marked stage"(1)) and Fact "Staged unification", are not tested. The programmes are small: three symbols and two constants, at most three clauses in $X$ and two in the context, of at most four expressions, and at most $N = 7$ leaves in a class. Every weight and degree is $1$, so the weights compared are those that the groups induce. The comparisons concern classes, residuals and the orders of automorphism groups, not the groups themselves, nor the equivalences between the two sides: coherence (Proposition "Coherence") is not tested. The checks are evidence on examples, not proofs.

## The computed check of staging with multiplicities

Theorem "Staging adds multiplicities" and its corollaries are proved by hand. As a check on the proofs, and on our reading of the definitions, we computed both sides of Corollaries "Two stages"(1) and "Counting stages", and of the commutation $\mathbf{P}_B \circ \mathbf{P}_A \simeq \mathbf{P}_A \circ \mathbf{P}_B$, on small programmes with variables, by enumeration. The three scripts use Python 3 and its standard library only. They are in the same folder as those of the staging check, with the output of the four runs of the table below. Each run is the command `python3 -I -B` followed by the script and its arguments: the seed, the number of programmes and $N$, as in the table. The script is `multiplicity_check.py` for the first two runs, the second with the further argument `bias`, and `multiplicity_mutations.py` and `multiplicity_forced.py` for the last two.

#### What is computed

The programmes have trivial groups and every weight and degree $1$, and their expressions are labelled. A literal has one of three symbols, among them $\mathrm{c}$, and an argument built from the variables $x$ and $y$, two constants and one unary symbol; its label is a literal with the same symbol and sign, and its value an instance of its label. A programme has one to three clauses, each of one to three expressions. The obligations are a fixed set $O$ of literals, used in every stage, as in Section "Execution is a polynomial functor". Unification is syntactic, with the occurs check; two labels are complementary as in Definition "Complementary literals", and a label is required on $D$ when it lies in $\operatorname{Req}_D(O)$.

For each vector $t$, with $t_j$ instances of the clause $j$, the scripts list the sets of links between the occurrences that make an interaction accepted on a set of symbols relative to $O$: admissible, connected, complete and solvable. Each such interaction is counted with the weight $1 / \prod_j t_j!$, so that, by the orbit-stabiliser theorem as in the proof of Lemma `lem:orbit-stabiliser`, each class $\Delta$ contributes $1 / |\operatorname{Aut}(\Delta)|$. This gives the weights $\mu$ of Definition "Observations", a formal sum over the degrees and the residuals up to variants. The second stage executes the formal sum of the first, read as a programme with trivial groups: one clause for each degree and residual, whose weight is its coefficient. By Lemma `lem:orbit-stabiliser` and the proof of Theorem "Weights"(2), which read the obligations only through acceptance and so hold for a fixed set $O$, this gives the formal sum of the two-stage execution. Every enumeration stops at the degree $N$, the number of instances, and degrees add up along the stages, so each comparison is exact up to the degree $N$.

The comparisons are:

1. *the series of the wire*: for the clause $[\mathrm{c}^+(x), \mathrm{c}^-(x)]$, labelled by itself, with $O := \emptyset$ and $A := \{\mathrm{c}\}$, executed $n = 1, 2, 3$ times, the coefficients of the part at $[\,]$ up to the degree $5$ against those of $-\log(1 - nz)$. As in the proof of Theorem "Idempotence"(4), the classes over $[\,]$ are the cycles of $k$ instances, with $k$ links, all free, and $k$ automorphisms; their equations only identify variables, so they are solvable. So Corollary "Counting stages"(1) gives this series;

1. *fibres*: for each interaction $\Delta$ accepted on $A \cup B$, with named instances, the pairs of a first stage on $A$, a set of links whose components are accepted on $A$, and a second stage on $B$ over their residuals, accepted on $B$, whose links together are those of $\Delta$, number exactly $2^{k(\Delta)}$; and the links of every such pair make an interaction accepted on $A \cup B$ (Theorem "Staging adds multiplicities"(4), the pairs $(\Delta, \Lambda)$ with $\Lambda \subseteq \operatorname{fr}(\Delta)$);

1. *series*: the formal sum of the execution on $A$ and then on $B$ against the formal sum of the execution on $A \cup B$ with each interaction counted $N_m(\Delta)$ times, for $m := 1_A + 1_B$; and the same for three stages, on $A$, on $B$ and on a random third set (Corollary "Counting stages"(1));

1. *commutation*: the formal sums of the execution on $A$ and then on $B$ and of the execution on $B$ and then on $A$ (Theorem "Staging adds multiplicities");

1. *mutants*: two wrong predictions, which the check must tell from the staged side: (M1) each link on a symbol $s$ with $m_s = 2$ counted twice, forced or free; and (M2) every link counted once, that is, the execution on $A \cup B$.

Comparisons 1 to 3 are made by `multiplicity_check.py`, and 4 and 5 by the other two scripts.

#### The programmes

In the first run, $O$ has none to three literals, each with a random symbol, a random sign and the argument $x$ or a constant, and $A$ and $B$ are random nonempty sets of the three symbols. The second and third runs favour free links on $A \cap B$: $O$ has none or one literal, with a constant as its argument, and $A$ and $B$ each contain $\mathrm{c}$ and none or one other symbol. In the last run, $A$ and $B$ are drawn in the same way and $O$ is one literal on $\mathrm{c}$, with the argument $x$ or a constant, so that forced links on $A \cap B$ are common and (M1) is put to the test. Every run takes $N = 3$, and computes the wire up to the degree $5$.

#### The runs

the table below gives the four runs. Comparisons 1 to 4 hold in every run that makes them, and each mutant fails for some programmes: (M2) fails exactly for the programmes whose execution on $A$ and then on $B$ differs from the execution on $A \cup B$. Mutant (M1) is caught once in the third run, where forced links on $A \cap B$ are rare, and $22$ times in the last.

| Run | Programmes | Results | s |
|---|---|---|---|
| first | 30 random, seed 1 | wire: the coefficients agree for $n = 1, 2, 3$; fibres: comparison 2 holds for all 197 interactions accepted on $A \cup B$; series: 60 comparisons, two and three stages, all hold; the two-stage execution differs from the execution on $A \cup B$ for 4 programmes | 1 |
| favoured | 120, seed 2 | wire as above; fibres: 628 interactions, all hold; series: 240 comparisons, all hold; the two-stage execution differs from the execution on $A \cup B$ for 21 programmes | 101 |
| mutants | 120, seed 5, as in the second run | commutation and series hold for all 120; (M1) fails for 1 programme, (M2) for 26, the programmes whose two-stage execution differs from the execution on $A \cup B$ | 3 |
| forced | 120, seed 7, $O$ on $\mathrm{c}$ | commutation and series hold for all 120; (M1) fails for 22 programmes, (M2) for 11, again those whose two-stage execution differs from the execution on $A \cup B$ | 2 |

The four runs of the computed check of staging with multiplicities, with
Python 3.14.0 and $N = 3$. The last column gives the time in seconds. The
logs are `run-multiplicities-seed1.log`, `run-multiplicities-seed2.log`,
`run-multiplicities-mutations.log` and `run-multiplicities-forced.log`.

#### What is not compared

The comparisons of series concern formal sums, that is, sums of $w / |\operatorname{Aut}|$ over classes, not the classes or their automorphism groups one by one. The comparison of fibres counts the splittings of interactions with named instances, not the morphisms of the groupoids, and the equivalences of Theorem "Staging adds multiplicities" and their coherence are not tested. The programmes are small: three symbols, at most three clauses of at most three expressions, and at most three instances in a class. Their groups are trivial and every weight is $1$, so the groups of the first stage enter the second only through its weights. The checks are evidence on examples, not proofs.

## The computed check of the room for cancellation

Proposition "Room for cancellation" (`one-partner:room`) is proved by hand. For $K \le 8$ its proof computes $a_2(1), \ldots, a_2(8)$, $\beta_2(1), \ldots, \beta_2(8)$ and $\delta_{K,K}$ from recursions that it states, and compares $|\delta_{K,K}|$ with $2 a_2(K - 1)$. The script `room_for_cancellation.py`, in the same folder as the scripts above, recomputes each of these numbers from the same recursions, in exact integer arithmetic, compares each with the printed value, and raises an exception at the first mismatch. It also checks the recursions against the definitions for small arguments: the Witt exponents $\beta_r(N)$, for $r, N \le 8$, from their defining product, and $\mathrm{tr}_2(n)$, for $n \le 6$, by enumerating the pairs of permutations; the file `README.md` of that folder lists its 31 comparisons. Its one run, the command `python3 -I -B room_for_cancellation.py` with Python 3.14.0, took less than a second, and all 31 comparisons agree; its log is `run-room-for-cancellation.log`. The bound for $K \ge 9$, which the proof shows by induction, is not computed.


## Checks whose scripts are not in the repository

Each row names the result of Paper I, or of its companions, that the
check supports, what was computed, and the outcome. None of them is a
proof; the results named are proved in Paper I or its companions, or
stated there as open questions.

| Result | What was computed | Outcome |
|---|---|---|
| Theorem "The staging theorem" (`thm:staging`), with (P2) needed only on $A \setminus B$ | both sides, on small programmes up to degree 4 | agreement |
| Theorem "Counts compose" (`thm:counts-compose`) and Corollary "Characters of executions" (`cor:characters-executions`), against Definition "Framed fibres and characters" (`def:character`) read literally | independent brute force, on kernels, both completions, cycles of length 2 and 3 with holonomy, and lists with the group $D_4$ | 0 mismatches over more than 4,000 pairs $(K, y)$ |
| Proposition "Cycle types do not suffice" (`prop:cycle-types`) | its example | reproduced |
| Theorem "Wheels" (`thm:wheels`) | every class of subgroups of $S_2$ to $S_4$ | the numbers of classes equal the numbers of double cosets |
| Theorem "Wheels" (`thm:wheels`) and Corollary "Factoring"(3), *The Gassmann obstruction* (`cor:factoring`) | for the subgroups of $S_1$ to $S_6$, the vectors of numbers of double cosets, one for each partition (the numbers of classes beside the wheels); the non-conjugate Gassmann pairs in $S_6$, $S_7$ and $S_8$; the pair in $S_6$ beside 8 wheels and 5 other contexts | the vectors are equal exactly for Gassmann-equivalent subgroups; the pairs agree; the pair in $S_6$ has the same counts and weights |
| Theorem "Full abstraction for counts" (`thm:full-counts`) | its probes, by brute force | in all 14 cases the count equals the average of the character over the class |
| The character with labels forgotten: with $H = \{\mathrm{h}\}$, $X := [\mathrm{h}^+(\mathrm{a})] + [\mathrm{h}^-(x), \mathrm{f}^+(x)]$ and $X' := [\mathrm{h}^+(\mathrm{a}), \mathrm{f}^+(\mathrm{a})] + [\mathrm{h}^-(\mathrm{a})]$, under completeness | counts beside six contexts | equal counts |
| Question 9.1 of the previous version (`q:four-ports`), now answered no | the families of groups $(V_4, V_4, 1)$ and $(C_2, C_2, C_2)$ over $L_4$ | equal summed characters and weights, and the same numbers of classes beside all wheels |
| The lemmas of that answer: free actions, quotients and cyclic covers | actions and quotients in 700 trials; the invariant double covers of a class with group $V_4$ | 0 non-free actions and 0 unsolvable quotients; 7 invariant double covers, all with groups of order 8 |
| Full abstraction for weights under completeness (`thm:full-weights` of the rewrite) | the reading of the probes, for three modules, to degree 3 | computed, with no failure recorded |
| A fifth identification under structural maximality: a label at a position that is forced whenever its object takes part can be invisible | its witness beside 11 plain contexts, to degree 4; the argument for every context is by hand | equal counts and weights |
| Question 9.2 of the previous version (`q:closed`), answered yes for infinite programmes | a search of small ground programmes | no candidate found |
| Question 9.2' (`q:closed-finite`), open | searches over hundreds of thousands of small finite ground programmes | no pair found |
| The limits of plain representations that survive under completeness, among them caps and marked caps (`thm:caps`) | under both completions, up to degree 4 | they hold in the cases computed |
| Theorem "Masking" in its linear form (`thm:masking-linear`) | 8 orders and 7 monoids | agreement with the theorem |
| Theorem "Masking" over derivation systems (`thm:masking`) | 60 random systems closed under substitution, with 4 to 6 points, up to 92 derivations and values in $\{0, 1, 2, \infty\}$: items (1) to (3) of the theorem, the equality of the masked sets, and the lemma that gives a masked point a derivation of infinite weight with unmasked sources | no failure |
| The minimality of the normal form without cancellation up to absorption (open) | every order with at most 4 points, for the truncated monoid $\{0, 1, 2\}$ and for $\{0, 1\}^2$ under max | no failure |
| Theorem "Twists generate on a triangle and a hexagon" (`plain:thm-twists-generate`), Lemma "Readings on a triangle and a hexagon" (`plain:lem-readings-hexagon`) and Example "One instance does not suffice" (`plain:ex-one-instance`) | by brute force, with first-order unification and the occurs check, every matching beside the eleven contexts (120 with one instance of the module; 665,280 beside the parallel context, as ordered pairings up to identical clauses), and the classes as orbits under the groups of the objects, the exchange of the two instances and the permutations of the clauses, for the modules $Z_1$ and $Z_2$ of Theorem "Contexts with groups see more" (`context:thm-groups-see-more`) and $Z_3$ and $Z_4$ of the example | 0 mismatches with the lemma on the eleven contexts; 24 pairings on the triangle and 384 on the hexagon beside the parallel context, each joining the two instances; $Z_1$ and $Z_2$ have the same counts beside all eleven, 2,152 classes each beside the parallel context; $Z_3$ and $Z_4$ have the same counts beside the ten block contexts (15, 12, 5, 4, 5, 4, 5, 4, 9 and 11), and 3,414 and 3,406 classes beside the parallel context |
| Corollary "What plain contexts decide on a triangle and a hexagon" (`plain:cor-twists-decide`), part (3) | whether some programme with another character has the same counts beside plain contexts, that is, by the theorem, whether the character with its values at the critical elements exchanged is the character of a programme: all 704 programmes $X$ with $\chi_X(0, 0) \le 12$, with $Y$ searched among the programmes with the same value at $(0, 0)$; 27,000 programmes with $n_C, n_{C^*} \le 4$, $n_D, n_{D^*} \le 2$, $n_{N_9} \le 4$, $n_1 \le 2$, at most one class with each of the framed images $\langle (1, 0) \rangle$, $\langle (0, 2) \rangle$ and $G$, and no other framed image, by a depth-first solver; 21,600 programmes with $m$ even in a range with $n_C, n_{C^*} \le 6$, $n_{N_9} \le 7$ and $n_1 \le 2$, by elimination over the ten cyclic subgroups | 0 mismatches with the criterion; 5,808 and 9,840 programmes not decided in the last two searches |
| Example "Labels that do not follow values" (`context:ex-labels-values`), with two positions | the counts of the two modules beside six plain contexts, every literal being required | equal counts beside all six |
| Lemma "Attaching relays" (`context:lem-relay-attach`) | the module with the clauses $[\mathrm{f}^+(x), \mathrm{f}^-(x)]$ and $[\mathrm{f}^+(\mathrm{a}), \mathrm{g}^+(\mathrm{b})]$ beside the plain context $[\mathrm{f}^-(z), \mathrm{g}^-(w), \mathrm{m}(z, w)]$: the classes over $[\mathrm{m}(\mathrm{a}, \mathrm{b})]$ with at most $N$ instances of the module, for $N = 1, \ldots, 5$, and the same without the first clause | $1, 2, 3, 4, 5$ classes, one for each number of relays; $1$ without the relay |
