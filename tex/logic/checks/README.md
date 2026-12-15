# Computed checks

These scripts accompany *A Theory of Compositional Interaction III:
Logic*. They compute both sides of identities on examples and random
series, exactly, with rational coefficients. The appendix "Computed
checks" of the paper lists the two checks it uses, C9 and C10, in one
table, and the record `tex/logic/record/computed-checks.md` describes
them. The scripts need Python 3 and its standard library only. Run them
in this folder, `tex/logic/checks`:

    python3 -I -B checks.py C9 C10     the checks of this paper
    python3 -I -B checks.py            every check
    python3 -I -B mutations.py         the mutation tests

The random generators have fixed seeds, so every run gives the same cases.

## The checks of this paper

- C9 checks the category Prog of Section 2: the identity laws, execution
  as the composite with a cap, the zigzag identities, the dimension of an
  interface, associativity and the tensor product. Its random morphisms
  have variables, function symbols and plain terms.
- C10 checks the partitions proposition of Section 4 on all pairs of
  partitions of up to three elements, and, at z = 1, the maps of the
  example on constructors and addresses, which the previous version of
  the paper had in its Appendix A and which is now in the companion note
  *Where the Sources' Statements Fail*.

C9 and C10 compute with the grading. They compare each identity with the
degree of each clause raised by the number of wires it meets, or take
values at z = 1.

`checks.py` also holds the checks C0 to C8. C0 tests the shared code
against brute force and a second unification algorithm; C1 to C8 test
identities of the companion paper *A Theory of Compositional
Interaction II: Algebra*. This paper does not use them, and this file does
not describe them further.

## Files

| file | contents |
| --- | --- |
| `terms.py` | the code both sides share: terms, literals and expressions; Robinson unification with the occurs check; the canonical form of configurations |
| `tsalg.py` | the algebra side: series of configurations truncated at a degree, the product, the contraction operator D_A, the completeness projection pi_A, exponential and logarithm, the expectation E_A, the execution S_A and the augmentation; also the bracket and the flow that C5 and C6 use |
| `interactions.py` | the enumeration side: mu(P_A) for a programme P, by listing interactions, sorting them into isomorphism classes and counting automorphisms by brute force |
| `checks.py` | runs the checks C0 to C10 and prints a table; it also holds the test-only code (a second unification algorithm, the brute-force canonical form, power series, determinants and graph walks) |
| `mutations.py` | breaks one function at a time and records which of the checks C0 to C8 notice; a test of the checks, not part of them |

`tsalg.py` and `interactions.py` do not import each other; each imports only
`canonical`, `rename`, `substitute` and `unify` from `terms.py`.

In `checks.py` a series is a dict `{(degree, configuration): coefficient}`.
`alg.execute(A, S, N)` computes its execution S_A up to degree N. The
clauses of S, listed with their degrees and weights, form a programme P
with mu(P) = S, and `mu_execution(A, S, N)` computes mu(P_A) from it by
enumeration.

## Reading of the definitions

- `f^s` is `f^s(nil)`, and `f(t)` is the pair `(f, t)`.
- A pair is unordered: one occurrence holds `f^+(t)`, the other `f^-(u)`,
  with `f` in `A`. Inside a configuration the variables are shared: the two
  ends of a pair are not renamed apart.
- Isomorphisms of interactions are bijections between instances of the same
  clause that keep positions and pairs. Pairs inside one instance are
  allowed.
- The canonical form puts each connected factor in its least serialisation
  over all orders of its expressions, with variables numbered in order of
  first appearance, and sorts the factors.

## Recorded run

C9 and C10 pass. The run below, of these files with Python 3.14.0, took
39 s. The degree is the largest power of z compared; "at 1" means values at
z = 1.

| check | what | result | degrees | cases | seconds | note |
| --- | --- | --- | --- | --- | --- | --- |
| C9 | identity laws: S_A = mu(P_A) = F relabelled | pass | z^1..z^4 | 60 (46 with literals on X, 46 on Y) | 0.6 | degree raised by the wires used |
| C9 | S_b = (cap on b1, b2) o split(S) | pass | z^1..z^6 | 40 | 3.6 | degree raised by the b+ literals |
| C9 | zigzag: a path of four wires executes to one wire | pass | z^1..z^8 | 2 | 1.3 |  |
| C9 | dimension: two wires joined at both ends | pass | z^1..z^10 | 1 | 0.8 | sum of z^2m / m |
| C9 | associativity, random arguments | pass | z^1..z^5 | 150 (23 with a composite of 2 or more clauses) | 15.2 |  |
| C9 | associativity, mostly unifiable arguments | pass | z^1..z^5 | 60 (45 with a composite of 3 or more clauses) | 9.1 |  |
| C9 | (F' + G') o (F + G) = (F' o F) + (G' o G) | pass | z^1..z^5 | 25 (14 with a composite of 2 or more clauses) | 6.4 |  |
| C10 | partitions: x_q o u_p = components of a forest, else a double cover | pass | z^1..z^6 | 30 pairs on up to 3 elements (11 with a cycle) | 1.7 |  |
| C10 | constructor M and destructor N: N o M = id, M o N is not | pass | at 1 | 8 identities | 0.1 |  |
| C10 | addresses: N' o M' = id, M' o N' is a projection | pass | at 1 | 2 | 0.2 |  |
