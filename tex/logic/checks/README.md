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
  *Where Eng and Seiller's Statements Fail*.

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
| `tsalg.py` | the algebra side: series of configurations truncated at a degree, the product, the contraction operator D_A, the completeness projection cp_A, exponential and logarithm, the expectation E_A, the execution S_A and the augmentation; also the bracket and the flow that C5 and C6 use |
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

C9 and C10 pass. The latest run, with its cases, degrees and times, is in
`record/computed-checks.md`.
