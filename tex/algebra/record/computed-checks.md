# Computed checks of Paper II

This record belongs to *A Theory of Compositional Interaction II: Algebra*
(Paper II). Its appendix "Computed checks" lists the checks in three tables;
this record describes them: the two sides, the random programmes, the
exact-conditions check, the checks of multiplicities, of counts and of
property (F), the controls, and what the checks can and cannot see. It is
the former
Appendix A of the paper (commit `48fd5914`, folder
`tex/algebra-of-execution`), moved out of the paper by the rewrite. Every
check is evidence on finite examples, not a proof: each result it supports
is proved in the paper by hand, and some also in Lean.

The scripts use Python 3 and its standard library only. They are in the
folder `tex/algebra/checks` of this repository (until the rewrite,
`tex/algebra-of-execution/checks`); its file `README.md` says how to run
them, lists the files, and copies the tables of every run, with the seeds
and the times. Run each script from that folder, as `python3 -I -B`
followed by the script and its arguments.

Results are named as in the paper. Names in quotes are the names of
results ("Theorem "Correspondence""); the code, its comments and the tables
it prints keep the names of an earlier draft, which `README.md` translates
(*closure* is completeness, an *item* is an expression, `S(X)` is the
series of a programme, *uncolouring* is freezing).

## Two sides

The identities are computed both ways, up to a degree $N$ in $z$.

In each of the first two groups (C0 to C9, and L0 to L7 with the
exact-conditions check) the *algebra side* computes with the operators of
the sections "The algebra of configurations", "Contraction" and "The
execution formula": the product, with the configurations renamed apart;
the contraction operator $D_B$, which applies the principal unifier of
each solvable pair to the whole configuration; the projection, $\pi_B$
under completeness and $\pi_{B,\mathrm{Req}(O)}$ in general; exponentials
and logarithms of series, truncated at the degree $N$; the expectation and
the execution $\log E_{B,O}[e^S]$; and, under completeness, the fusion
bracket and the recursion of Corollary "One pair at a time".

The *enumeration side* computes the right side of Theorem
"Correspondence" for a programme with trivial groups, from the definition
of interactions and execution. For every multiset of indices of total
degree at most $N$, it lists the instances, renamed apart, and the
matchings on $B$ that link every required occurrence, and keeps the
connected ones. It sorts them into isomorphism classes, as orbits of the
bijections between instances of the same index, counts
$|\mathrm{Aut}(\Gamma)|$ as the stabiliser, and computes the residual with
a principal unifier of all the links at once, keeping the solvable
classes. It never multiplies configurations, applies $D_B$, or takes an
exponential or a logarithm.

The two sides of a group share only the code for terms: Robinson's
unification algorithm with the occurs check, whose unifiers are tidy (Fact
"Tidy unifiers"); and a canonical form of configurations, which puts each
connected factor in the least of its serialisations over all orders of its
expressions, with the variables numbered in order of first appearance, and
sorts the factors. For labelled configurations each label is first put in
its own canonical form, with its variables made constants, so that the
same canonical form renames the values jointly and each label on its own.
Two lists represent the same configuration exactly when their canonical
forms are equal. The test code, used by neither side, has a second
unification algorithm, by elimination, the canonical forms by brute force,
matchings by brute force, and, for the graphs of the section "Classical
cases", power series, determinants and paths. For C9 it counts the
solvable permutations of the subsection "Computing a coefficient" by
backtracking, with a third unification algorithm, and computes permanents
and proper colourings by brute force.

## The random programmes

The random weighted plain programmes under completeness have two or three
clauses of one to three expressions, over two or three symbols, with terms
built from two variables, two constants and a unary function symbol, and
weights among $1$, $1/2$, $2/3$, $3$ and $1/5$; each clause has degree two
with probability $0.15$, and degree one otherwise. The random labelled
programmes have clauses of degree one whose labels come from a small pool,
often with complementary pairs, and whose values are instances of their
labels, so that (W1) holds, with a support of up to two obligations.

## The checks under completeness

The degree is the largest power of $z$ compared.

| Check | Claim and cases | Degree |
|---|---|---|
| C0 | The shared code under completeness. The canonical form against its brute-force definition (400 random lists of up to 6 expressions, all 13,418 pairs of them of equal length), and for invariance and separation (300 lists of 7 to 15 expressions); the unifier against the second algorithm, up to renaming (3000 random lists of equations, 545 solvable). | — |
| C1 | Theorem "Correspondence" and values computed by hand, on 6 executions of small programmes, among them the loop $[b^+(x), b^-(x)]$, whose execution on $b$ is $-\log(1 - z)\,[\,]$; and the augmentation of that execution. | 6 |
| C2 | Example "Executing twice" with $w = w_a = w_d = 1$, without and with the clause $\frac13 z\,[b^+, b^-]$: $S_{\{b, e\}} = (S_b)_e = (S_e)_b$, all equal to the closed form of the example; and Theorem "Correspondence" for the five executions, the second stages over residual programmes listed with trivial groups. | 10 (enumeration 8) |
| C3 | Theorem "Correspondence" under completeness: 12 programmes chosen by hand, 9 of them also against values computed by hand, and 750 random programmes; for 338 of them the execution differs from the projection, and 183 have a class with a nontrivial automorphism group. | 6 |
| C4 | Corollary "Staging under completeness": $(S_A)_B = S_{A \cup B}$, and $(S_A + T)_B = (S + T)_{A \cup B}$ for $T$ with no literal on $A$, each on 294 random series over all pairs of nonempty subsets of three symbols, disjoint, nested, overlapping or equal. | 5 |
| C5 | Propositions "Contraction is of order two" and "Laws of contraction" on unlabelled configurations: $D_A D_B = D_B D_A$; $\pi_A D_B = D_B \pi_A$ for disjoint $A$ and $B$; $D_A(FG) = D_A(F)\,G$ for $A$-free $G$; the identity of order two; the derivation rule of the fusion bracket, each on 150 random elements; and $D_A [\,] = 0$. | 3 |
| C6 | Theorem "Contraction flow"(3) and Corollary "One pair at a time" under completeness: $\pi_A \sum_k \Psi^{(k)} = S_A$, with $\Psi^{(k)} = 0$ beyond the bound on $k$, on 162 series, 130 of them with a nonzero fusion bracket $\{S, S\}_A$. | 5 |
| C7 | The section "Classical cases". Two graphs: the coefficient of $[\,]$ is the determinant of Corollary "The determinant", and the rest is $\mathrm{enc}(F :: G)$, the alternating paths (Theorem "Graph execution and measurement"), both computed without configurations. Three graphs, with loops at a shared vertex: Theorem "Trefoil and associativity" for two orders, with the same remaining graph, and executing all cuts at once, with the determinant of Theorem "Determinant and execution formula". Both: Theorem "Correspondence". | 6 |
| C8 | Corollary "Presentation invariance": a clause listed under two indices, once as a variant, with weights $w_1$ and $w_2$, gives the same series as the clause listed once with the weight $w_1 + w_2$ (62 cases). | 5 |
| C9 | Lemma "Two clauses" and Theorem "Computing a coefficient": the coefficient of $z^2\,[\,]$ for two clauses of degree 1 on $c$, by both sides, with no other term up to $z^2$ and no class with a nontrivial automorphism, against the count of solvable permutations and the closed forms. All four agree on 200 random ground cases (110 nonzero), on 120 random matrices of 0 and 1 of size $n \le 6$ (73 nonzero), and on 40 random graphs for the construction with two colours, which gives the number of proper colourings with two colours by the same argument. The count and the closed form alone agree on 51 larger graphs with two colours, and on $(5!)^{|E|}$ times the number of proper colourings with three colours for the paths with one and two edges, the triangle and $K_4$: 720, 172,800, 10,368,000 and 0. | 2 |

## The labelled checks

The degree is the largest power of $z$ compared; in L5 the first 600 cases
stop at $z^5$. A degree of 1 means single configurations.

| Check | Claim and cases | Degree |
|---|---|---|
| L0 | The shared code of the labelled checks. The canonical form against its brute-force definition (550 lists of up to 5 expressions, 150 of them variants of others, all 30,160 pairs of equal length, 217 of them the same configuration), and for invariance and separation (200 lists of 7 to 12 expressions, and 755 changed lists that must differ); complementarity and requirement against the second unification algorithm (3000 pairs of labels, 1000 requirement tests). | — |
| L1 | Proposition "Expectation of a configuration": $E_{B,O}[K]$ against the sum over the solvable matchings on $B$ that link every required occurrence, computed by brute force with the second unification algorithm, on 4000 configurations of 2 to 9 expressions with labels in $O$, and 4000 with labels not all in $O$. | 1 |
| L2 | Theorem "Exact conditions"(1) and (2) for labels in $O$, which are in the full regime (Lemma "Where the full regime comes from"(1)): $E_{B,O}[F]$ has no required occurrence, and $E_{B,O}[G] = G$ and $E_{B,O}[FG] = E_{B,O}[F]\,G$ for $G$ with no required occurrence; 2000 random cases. | 2 |
| L3 | Corollary "The laws of staging"(3) for labels in $O$: $E_{B',O} E_{B,O} = E_{B \cup B',O}$, on 980 random cases over all pairs of nonempty subsets of three symbols, 552 of them with contractions at both stages. | 1 |
| L4 | Theorem "Correspondence" for labelled programmes: 9 programmes chosen by hand, and three sets of 300 random programmes, with $O = \mathrm{ob}(X)$, with $O$ strictly larger than $\mathrm{ob}(X)$, and with any $O$, the labels possibly outside it; 161, 161 and 169 of them have a class with a nontrivial automorphism group. | 5 |
| L5 | Theorem "Weighted staging" for $A \subseteq B$ and $Y$ free of $A$, with $O = \mathrm{ob}(X + Y)$ fixed when series are executed: $\mu((X_A + Y)_B) = \mu((X + Y)_B) = (\mu(X)_A + \mu(Y))_B$; and $\mu(X_A)$ is the execution of $\mu(X)$ on $A$ relative to $\mathrm{ob}(X)$, and also relative to $O$, as its proof uses. 600 random pairs, half of them built to interact on $B \setminus A$, and 150 more to degree 6; 102 and 29 of them have an accepted interaction that joins $Y$ to a clause of $X_A$ of degree at least 2. | 6 |
| L6 | Proposition "When freezing commutes with execution" for labels in $O$: freezing commutes with $D_B$, with the projection and with the expectation, on 2000 random elements whose values satisfy (W1). | 1 |
| L7 | Controls for L5; see "Controls" below. | 4 |

## The exact conditions

A separate check, `conditions.py`, tests the conditions of the section
"The algebra of composition" on random pools $L$ of labels that need not
lie in $O$: part of $O$ and random labels, half the time with a
complementary pair of literals whose argument is a new constant, possibly
under a function symbol. With the seed 2002, all identities hold:

- the tower of Corollary "The laws of staging"(3) for disjoint sets of
  symbols in all 720 cases, 69 of them with contractions at both stages and
  outside the covering regime for the union;
- the module law of Theorem "Exact conditions"(2) for $G$ with no
  occurrence on $B$ in all 937, 114 of them with
  $E_{B,O}[F] \ne \pi_{B,\mathrm{Req}(O)}(F)$ and outside the covering
  regime for $B$;
- the tower in the covering regime for $B \cap B'$ in all 1259, 202 of them
  outside the full regime for $B \cap B'$ and with labels outside $O$;
- the module law for $G$ in the image, in the full regime, in all 684, 636
  of them with labels that are not all instances of obligations;
- Lemma "Where the full regime comes from"(2) in all 2100;
- the identity $(S_B + T)_{B'} = (S + T)_{B \cup B'}$ of Corollary
  "Staging and the module law"(1), to $z^3$, in all 231, 52 of them
  nontrivial and outside the full regime for $B \cup B'$, or outside the
  covering regime when $B \cap B' = \emptyset$.

The witnesses of necessity fail every time: 221 of 221 for the tower
outside the covering regime, and 355 of 355 for the module law outside the
full regime. The seeds 2001 and 2003 give the same outcome; `README.md`
has the numbers for all three seeds.

## Multiplicities

The checks M1 to M4 test the subsection "Staging adds multiplicities" on
programmes with trivial groups, relative to obligations that are fixed in
every stage and need not contain the labels. Their three scripts share no
code with the others: they have their own unification, with the occurs
check, and their own canonical form of labelled configurations, which
sorts the expressions by the shape of their values and by their labels,
and tries every order of the expressions that agree on both. They compute
on interactions only. A stage lists, for every multiset of instances of
total degree at most $N$, the matchings on its set of symbols that are
accepted, and adds their weights divided by the factorials of the numbers
of instances of each index, which is the sum over the classes with the
groupoid weights, by Lemma "Orbits"(3). The series of a stage is read as a
programme with trivial groups, one clause for each term, and executed in
the next stage with the same obligations. The prediction sums over the
interactions accepted on the union of the sets of symbols, each with the
factor $c_m(\Gamma)$ of Corollary "Staging counts free links".

The random programmes have one to three clauses of one to three
expressions on the symbols $a$, $b$ and $c$, with degrees and weights 1;
their labels are built from two variables, a constant and a unary function
symbol, and their values are instances of their labels. Up to three random
obligations and two random sets of symbols complete a case. In the biased
cases both sets contain $c$ and the obligations are at most one ground
literal, which makes free links on $c$ common.

| Check | Claim and cases | Degree |
|---|---|---|
| M1 | Example "The wire": the clause $[c^+(x), c^-(x)]$, labelled by itself, relative to $O = \emptyset$, executed in $n = 1$, 2 and 3 stages on $c$: the coefficients of $z^k\,[\,]$ are $n^k/k$, those of $-\log(1 - nz)$. | 5 |
| M2 | The stagings behind Corollary "Staging counts free links": on a fixed set of instances, every interaction accepted on $A \cup B$ is the union of exactly $2^k$ stagings, where $k$ is its number of free links on $A \cap B$; a staging is a first stage on $A$ whose components are accepted, and a second stage on $B$ over their residuals that is accepted; and the union of every staging is accepted on $A \cup B$. 197 interactions from 30 random cases, and 628 from 120 biased ones. | 3 |
| M3 | Corollary "Staging counts free links" with Corollary "Execution is an action of multiplicities"(2): the series executed in two stages, on $A$ and then on $B$, and in three stages, with a third random set of symbols, equals the prediction; 60 and 240 comparisons, from the same cases. Staging differs from execution on $A \cup B$ in 4 and 21 of the two-stage comparisons. | 3 |
| M4 | Corollary "Execution is an action of multiplicities"(2): staging commutes, $(S_A)_B = (S_B)_A$, and the prediction of M3 holds, in 120 biased cases, and in 120 cases with one obligation on $c$, which makes forced links on $c$ common. | 3 |

## Counts

The check Z1 tests the cycle-index form of execution (label
`thm:cycle-index`) in the form of Proposition "Ground clauses", on
programmes with ground lists and groups. Its script, `cycleindex.py`,
shares no code with the others. Both of its sides compute the cycle index
as a polynomial in $z$ and the indeterminates $\zeta_{e,l}$ of Proposition
"Ground clauses", up to a degree $N$. The interaction side lists, for every
family of instances of total degree at most $N$, the accepted matchings,
sorts them into the orbits of the group $H_m$ of Lemma "Orbits", and adds
for each orbit the cycle index of its stabiliser acting on the residual
(Definition "Cycle index and character"). The algebra side computes $Z(X)$
from the lists and the groups, then $\mathrm{Exp}$, the pairing, the
projection and $\mathrm{Log}$.

The random programmes have one to three lists of two to four expressions
drawn from $c^\pm(a)$, $c^\pm(b)$, $c^+(s(a))$, $b^\pm(a)$, $e^+(a)$ and the
plain term $d(a)$, with degrees 1 and 2 and the groups generated by up to
two random symmetries, some with a kernel of order 2; $B$ is $\{c\}$ or
$\{b, c\}$, and the requirement set contains all the literals of some
symbols and signs. The two sides agree in all 460 cases, with the seeds 1,
3 and 4 and the degrees 3, 4 and 5, whose executions have 8134 classes,
6399 with a nontrivial group and 6138 whose group acts on the residual with
a kernel; and for $[b^+, b^-]$ on $b$ both give one class in each degree up
to 5, with and without a kernel of order 2 in the group of the clause.
Without the factor $l$ of the pairing the prediction fails in 104 of the
cases, and with $\exp$ and $\log$ in the place of $\mathrm{Exp}$ and
$\mathrm{Log}$ in 88.

## Property (F)

The check U1 tests Theorem "Decomposable theories" and Proposition
"Idempotency and commutativity with a unit" for the two theories of the
proposition: idempotency of a binary symbol $f$, and commutativity of $f$
with the unit constant $e$, beside a free binary symbol $g$, a free unary
symbol $h$ and the constants $a$ and $b$. Its script, `decomposable.py`,
shares no code with the others. One side follows the proof of the theorem:
for a system of equations and a list $V$ of variables, it drops an
equation that holds, eliminates a variable that does not occur on the
other side, or splits an equation into the finite sets of smaller
equations of the proof of the proposition, by inclusion-exclusion over the
sets of these sets, always on the first equation of the system in a fixed
order; it returns an integer combination of solved unifiers on $V$. The
other side normalises terms and compares them. For every ground
substitution of $V$ with values in a universe $U$ of ground normal forms,
$a$, $b$, $f(a, b)$, $g(a, b)$, $h(a)$, $f(f(a, b), a)$ and $g(a, a)$,
with $e$ too modulo commutativity with a unit, so seven and eight terms,
the check compares the count of the combination, the sum of the
coefficients of the unifiers through which the substitution factors, with
$1$ when the substitution solves the system and $0$ otherwise. The order
check takes every system of at least two equations that the recursion
reached, splits each of its equations first in turn, and compares the
combinations. The script raises an exception on any mismatch and on any
dependence on the order, and its output is recorded beside it, in
`decomposable-output.txt`.

The random systems have two to four variables and one or two equations,
most with $f$ at the top of a side and arguments that are variables,
constants, or one more application of $f$ or $g$. With the seed 3, the two
sides agree on all 467754 ground substitutions of 600 systems modulo
idempotency, and on all 375808 of 300 systems modulo commutativity with a
unit; 17 and 29 of the combinations are not a single unifier with the
coefficient 1, 11 and 11 have a negative coefficient, and the largest have
4 and 13 unifiers. The order check finds no difference, on 29918 and 33553
systems. The runs also print the combinations of three equations, among
them those of the paragraph after the proposition: $f(x, y) \doteq f(u, v)$
modulo idempotency, with the coefficient $-2$ on the unifier that makes the
four variables equal, and $f(x, y) \doteq a$ modulo commutativity with a
unit, with two unifiers.

## Controls

Some identities must fail without their hypotheses, and they do.

- The second identity of C4 fails for some $T$ with a literal on $A$, in 15
  of 37 random cases.
- With each class counted once in place of its groupoid weight, the
  identity of C8 fails in 11 of 60 random cases, as Proposition
  "Presentation invariance forces the weights" predicts.
- With labels outside $O$, the module law of L2 fails in 172 of 2000 random
  cases and the tower of L3 in 6 of 111; the example shown for the tower is
  the smallest instance of the subsection "Two routes to the laws",
  $B = B' = \{c\}$, $O = \emptyset$ and $z\,[(c^+ | c^+), (c^- | c^-)]$,
  where two stages give the term $2z\,[\,]$ and one stage $z\,[\,]$.
- On lists that violate (W1), the first identity of L6 fails, and a
  systematic search finds as its smallest failure the list shown after
  Proposition "When freezing commutes with execution".
- In L7 a search over small programmes finds the smallest failures of
  Theorem "Weighted staging" in two variants: when $X_A$ drops the support
  of $X$, it finds the example after Example "Privacy is needed"; when $Y$
  has a literal on $A$ complementary to a label of $X$, it finds Example
  "Privacy is needed"(1). Among random cases built as in L5 the two
  variants fail in 9 and in 51 of 150. In the second, the identity with the
  algebra side fails only when the executions of $\mu(X)$ on $A$ relative
  to $\mathrm{ob}(X)$ and to $O$ differ, and with the first of them in
  place of the second it holds in all 150 cases.
- In M4 two wrong predictions fail: the factor $m_f$ on every link, forced
  links included, fails in 1 of the 120 biased cases and in 22 of the 120
  cases with an obligation on $c$; and execution on $A \cup B$ in one stage
  fails in 26 and in 11 of them, which are all the cases in which the
  prediction differs from it.

## What the checks can and cannot see

An error on one side would have to be matched by an equal error on the
other, in thousands of comparisons. To see whether the checks notice
errors, we broke the code under completeness one function at a time,
twelve times, and reran shortened versions of C0 to C8 (`mutations.py`).
Every change was noticed, among them renaming the two ends of a pair
apart, counting each pair twice, dropping the groupoid weights, keeping
disconnected interactions and forbidding pairs inside one instance. An
error in the shared code can make both sides agree on a wrong answer: a
unifier that is not most general passed the random comparisons of C3. Such
errors are caught by C0, by the values computed by hand, and by the
identities of C4 and C5, which involve one side only; each of the three
errors of this kind that we tried was caught by at least two of them. L0
tests the shared code of the labelled checks as C0 does. The checks L1 to
L7 were also run with every seed increased by 1000 (`reseed.py`), with the
same outcome: every identity holds and every control fails.

The checks cannot rule out a misreading of a definition that both sides
share. The enumeration sides of C0 to C9 and L0 to L7 handle programmes
with trivial groups only: the second stages of C2 and L5 run over residual
programmes listed with trivial groups and with each weight divided by the
order of its group, which have the same series by Corollary "Presentation
invariance", so the checks test Theorem "Correspondence" directly only for
trivial groups. Z1 handles groups, but only on ground lists, where
unification is equality. The programmes are small, the degrees are at most
6, except in C2, and the canonical forms are compared with their
brute-force definitions only on lists of up to six expressions. The checks
M1 to M4 have no algebra side: both of their sides list interactions, so
they test Corollary "Staging counts free links", and Theorem "Staging adds
multiplicities" only through Theorem "Correspondence"; and M2 counts
stagings on a fixed set of instances, not up to isomorphism. U1 has no
control, and its two sides share the normal forms; its universe is finite
and not closed under $f$, so it samples the ground substitutions, its
systems have at most four variables and two equations, and it tests
property (F) and the order of splitting, not the axioms of contraction on
lists, which the paper derives from them. The checks are evidence on
examples, not proofs.

## Results of the section "Classical cases" that the rewrite proves

Two results of the section "Classical cases" rested on computation in the
research behind the rewrite, and the rewrite proves them, so no check in
this folder covers them:

- that every length-graded measurement that merging keeps is spectral
  (Proposition "Spectral measurements"(2)), first computed for $nd \le 6$;
- that merging changes Seiller's other measurements, such as $m(x) = x$ and
  $m(x) = x/(1 - x)$, first computed on random pairs of graphs; it follows
  from Proposition "The determinant is forced", and the paper gives the
  smallest witness, the coefficient of $ab$ on two parallel edges.
