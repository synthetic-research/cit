# Computed checks of Paper III

This record belongs to *A Theory of Compositional Interaction III: Logic*
(Paper III). Its appendix "Computed checks" lists the computed checks in
one table; this record describes them. Every check is evidence on finite
examples, not a proof: each result it supports is proved in Paper III by
hand.

The scripts are in the folder `tex/logic/checks` of this repository, and
its file `README.md` says how to run them. They were in the folder
`tex/logic-of-execution/checks` with the previous version of the paper
(commit `56d58fe9`), whose Appendix B described the same two checks.

## What is checked

The results of Paper III are proved by hand. As a check on the proofs of
Theorem "A compact closed category", Proposition "Execution is a trace"
and Proposition
"Partitions", and on our reading of the definitions, a reference
implementation computes both sides of their identities on examples and on
random series, exactly, with rational coefficients, up to a fixed degree
in $z$. It also computes the maps of the example "Constructors and
addresses", which the previous version of the paper had in its Appendix A
and which is now in the companion note *Where Eng and Seiller's Statements
Fail*. It uses Python 3 and its standard library only. The command

    python3 -I -B checks.py C9 C10

run in the folder `tex/logic/checks`, runs the two checks described here.

## Two sides

The *algebra side* (`tsalg.py`) computes with the operators of the
definition "Execution of graded series" of Paper III: the product of
configurations, with renaming apart; the contraction operator $D_A$,
which applies the principal unifier of each pair to the whole
configuration; the completeness projection $\mathrm{cp}_A$; exponentials
and logarithms of series, truncated at a degree $N$; the expectation $E_A$
and the execution $S_A$.

The *enumeration side* (`interactions.py`) computes $\mu(P_A)$ from the
definition "Programmes and interactions", for the programme $P$ of the
clauses of $S$. For every multiset of clauses of total degree at most $N$,
it lists the instances, renamed apart, and the matchings on $A$ of their
literals that pair every literal on $A$, and keeps the connected ones. It
sorts them into isomorphism classes, as orbits of the bijections between
instances of the same clause, counts $|\mathrm{Aut}\,\Gamma|$ as the
stabiliser, and computes the plain residual with the principal unifier of
all the pairs at once. It never multiplies configurations, applies $D_A$,
or takes an exponential or a logarithm.

The two sides share only the code for terms (`terms.py`): Robinson's
unification algorithm with the occurs check, whose unifiers bind only
variables of the equations, to terms in those variables, and so are tidy
(Fact "Tidy unifiers" of Paper III); and a canonical form of
configurations. The canonical form puts each connected factor in the least
of its serialisations over all orders of its expressions, with the
variables numbered in order of first appearance, and sorts the factors;
two lists represent the same configuration exactly when their canonical
forms are equal. `tsalg.py` and `interactions.py` do not import each other.

## The checks

Both checks compute with the grading, so they compare each identity with
the degree of each clause raised by the number of wires it meets (Remark
"Why at one, and why signs" of Paper III), or take values at $z = 1$. The
random morphisms have one to three clauses of one to three expressions,
with terms built from two variables, two constants, $\mathrm{nil}$ and a
unary symbol, some plain terms, and weights among $1$, $1/2$, $2$ and
$1/3$.

- **C9**, Theorem "A compact closed category" and Proposition "Execution
  is a trace":
  - the identity laws, with $(F + \mathrm{id}_Y)_Y$ equal on both sides to
    the morphism relabelled, on 60 random morphisms with variables,
    function symbols and plain terms;
  - execution of one symbol as the composite of a cap with the series
    split on that symbol, on 40 series with both signs on one symbol;
  - the zigzag identities;
  - the dimension $\sum_m z^{2m}/m$ of an interface (Example "Evaluation
    after coevaluation");
  - associativity, on 150 random triples, and on 60 with mostly unifiable
    arguments;
  - the tensor product, on 25 quadruples.
- **C10**, Proposition "Partitions", on all 30 pairs of partitions of up to
  three elements, 11 of them with a cycle; and the maps of the example
  "Constructors and addresses" of the companion note, at $z = 1$.

## A recorded run

C9 and C10 pass. The run below, of the files of `tex/logic/checks` with
Python 3.14.0 on 2026-12-15, took 34.2 s. The degree is the largest power
of $z$ compared; "at 1" means values at $z = 1$.

| check | what | result | degrees | cases | seconds | note |
| --- | --- | --- | --- | --- | --- | --- |
| C9 | identity laws: S_A = mu(P_A) = F relabelled | pass | z^1..z^4 | 60 (46 with literals on X, 46 on Y) | 0.5 | degree raised by the wires used |
| C9 | S_b = (cap on b1, b2) o split(S) | pass | z^1..z^6 | 40 | 2.3 | degree raised by the b+ literals |
| C9 | zigzag: a path of four wires executes to one wire | pass | z^1..z^8 | 2 | 0.9 | |
| C9 | dimension: two wires joined at both ends | pass | z^1..z^10 | 1 | 0.2 | sum of z^2m / m |
| C9 | associativity, random arguments | pass | z^1..z^5 | 150 (23 with a composite of 2 or more clauses) | 12.6 | |
| C9 | associativity, mostly unifiable arguments | pass | z^1..z^5 | 60 (45 with a composite of 3 or more clauses) | 9.1 | |
| C9 | (F' + G') o (F + G) = (F' o F) + (G' o G) | pass | z^1..z^5 | 25 (14 with a composite of 2 or more clauses) | 6.6 | |
| C10 | partitions: x_q o u_p = components of a forest, else a double cover | pass | z^1..z^6 | 30 pairs on up to 3 elements (11 with a cycle) | 1.8 | |
| C10 | constructor M and destructor N: N o M = id, M o N is not | pass | at 1 | 8 identities | 0.1 | |
| C10 | addresses: N' o M' = id, M' o N' is a projection | pass | at 1 | 2 | 0.2 | |

## What the checks can and cannot see

They see whether two computations agree, coefficient by coefficient, up to
the degree compared. An error on one side would have to be matched by an
equal error on the other. An error in the shared code can make both sides
agree on a wrong answer, and the checks cannot rule out a misreading of a
definition that both sides share. The series are small, the weights
rational and the degrees at most $10$. As the checks compare truncated
series, they cannot see a value at $z = 1$ that is an infinite sum, nor
the weight $\infty$: of the dimension they see the terms up to $z^{10}$,
and of two partitions whose graph has a cycle only that a double cover
occurs. Of the results of Sections 3 to 8 of Paper III they test only
Proposition "Partitions"; the other results there are checked by hand
only.

## The other checks in the folder

`checks.py` also holds the checks C0 to C8. C0 tests the shared code
against brute force and a second unification algorithm; C1 to C8 test
identities of the companion paper *A Theory of Compositional Interaction
II: Algebra*. `mutations.py` breaks one function at a time and records
which of the checks C0 to C8 notice. Paper III uses none of them.
