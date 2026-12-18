# Compositional Interaction Theory

**When can we recognise a proof by the way it interacts with tests?**

In [Jean-Yves Girard’s transcendental syntax](https://girard.perso.math.cnrs.fr/trsy1.pdf#page=4), a formula specifies tests that a proof must pass. A test is itself a programme. If we run part of it in advance, will we get the same verdict? Which differences between programmes can a test detect, and at what cost?

Compositional interaction theory asks how logical types and proofs arise from such experiments. Its basic operation, **contraction**, joins complementary positions and computes what remains. The running example is [Boris Eng and Thomas Seiller’s stellar resolution](https://arxiv.org/abs/2207.08465), where joining two positions imposes an equation on their arguments.

## The mathematical question

A programme copies any input to its output. Add a second clause that copies just the constant $c$. Give each clause weight one. Both programmes realise the same input–output relation, but the second has two ways to copy $c$. Can a test see the difference?

Send $c$ back from the output to the input with weight $3/4$. A cycle of $n$ turns has one sequence of forward choices in the first programme and $2^n$ in the second. Accounting for the $n$ rotations gives

$$
\sum_{n\ge 1}\frac{(3/4)^n}{n}=\log 4,
\qquad
\sum_{n\ge 1}\frac{(3/2)^n}{n}=\infty.
$$

The test separates the programmes if we ask whether the total weight is finite. If we ask only whether the empty list is the sole result of positive weight, even allowing infinite weight, **every test** gives the same verdict on both programmes. [Work through the example](docs/compositional-interaction.md#one-relation-two-verdicts).

## Principal results and connections

The results below draw on the cited literature and Rin Arakaki’s four working manuscripts. The [mathematical guide](docs/compositional-interaction.md) explains the hypotheses and links to the proofs and Lean declarations.

### How do interactions compose?

**Staging.** Write $X_A$ for execution on symbols $A$ and $+$ for combining programmes. Retain labels, obligations and symmetries. When the added programme $W$ has no obligation on $A$, the following equivalence of groupoids preserves weights and degrees.

$$
(X_A+W)_B\simeq (X+W)_{A\cup B}.
$$

With obligations fixed, stage multiplicities add and staging becomes substitution of polynomial functors. [I, Theorems 4.23 and 5.15](docs/compositional-interaction.md#execution-in-stages)

**Typed matchings.** A linear contraction system satisfying the four contraction axioms acts on typed matchings. With the underlying data fixed, this action determines the contractions. [Kaufmann and Ward’s Feynman categories](https://arxiv.org/abs/1312.1269) organise operations indexed by graphs. The [Lean correspondence](docs/compositional-interaction.md#contraction-and-typed-matchings) treats the restricted case of flattened matchings, which forget how positions are grouped into vertices.

### Why do logarithms appear?

**Weighted execution.** For a formal series $S$ with zero constant term over a field of characteristic zero, execution on symbols $B$ with requirement $R$ takes the form

$$
S_B=\log\!\left(\pi_{B,R}\,e^{D_B}e^S\right).
$$

Reading from right to left, the operations supply copies, contract pairs, enforce the requirement and keep connected interactions. Without variables, when every selected literal must be linked, the operator $\pi_{B,R}e^{D_B}$ computes the Gaussian moments of Wick’s theorem. [II, Theorems 3.10 and 7.2](docs/compositional-interaction.md#counting-connected-interactions)

**Geometry of interaction.** For a finite set of locations with formal edge weights of positive degree, boundary paths give the new edges. Cycles contribute $-\log\det(I-\Omega)$ for the internal edge matrix $\Omega$. [Seiller’s circuit measurement](https://arxiv.org/abs/1205.6558) survives merging parallel edges. Conversely, among finite-valued nonnegative functions of circuit weight, this invariance forces $m(t)=-c\log(1-t)$ for $0<t<1$ and $c\ge 0$. [II, Theorem 7.4 and Proposition 7.16](docs/compositional-interaction.md#paths-cycles-and-the-determinant)

### What can a test recognise?

**Contextual equivalence.** Even programmes with nonisomorphic symmetry groups can agree in every context on residuals, counts and weights. One such pair uses the regular actions of $C_4\times C_4$ and $Q_8\times C_2$. [I, Example 6.31 and the full abstraction theorems](docs/compositional-interaction.md#what-contexts-can-distinguish)

[Danos and Regnier’s switching criterion](https://doi.org/10.1007/BF01622878) recognises proof nets among linkings in unit-free multiplicative linear logic. Can tests recognise them among **all weighted series**?

**The closed wire.** A *focus* specifies which outcomes pass. Suppose it accepts the empty list with weight one. For [interval types](docs/compositional-interaction.md#one-wire-and-all-formulas), these two statements are equivalent.

- For every formula, the series accepted in all interpretations are exactly the series of its proof nets.
- Every alternative to the identity wire fails some test the wire passes.

[III, Theorem 5.21](docs/compositional-interaction.md#one-wire-and-all-formulas) · [Why the converse to soundness fails with exponentials](docs/compositional-interaction.md#copying-and-its-limits)

### What does observation cost?

**Number of tests.** When only the empty list with weight one passes, a unit-free multiplicative sequent with $n\ge1$ atomic leaves, $n$ dual leaves and $p$ par connectives needs at most $3n+9+2^p$ tests to recognise its proof-net series. Yet for each of the five foci studied there is a tight type on one symbol whose smallest defining family of tests is countably infinite. [III, Corollary 5.29 and IV, Theorem 8.4](docs/compositional-interaction.md#how-many-tests)

**Number of variables.** In a balanced rule each variable occurs once on each side at the same depth. Composing balanced binary clauses with at most two variables each preserves that bound. Allowing three gives unbounded growth. The table gives completeness results for finite programmes of balanced rules on one symbol, over an infinite symbol set, with binary-encoded nonnegative rational weights and no external test.

| Variable bound per rule | An accepted interaction exists | Total weight is finite |
| --- | --- | --- |
| 0 | NL | PL |
| 1 | P | PosSLP |
| 2 | PSPACE | PSPACE |
| Any fixed bound of 3 or more | EXPSPACE | EXPSPACE |

[IV, Theorems 3.1, 3.3 and 6.6](docs/compositional-interaction.md#the-variable-bound) · [Undecidability of equality on points](docs/compositional-interaction.md#equality-on-points)

## Open problems

- If the candidates and tests of a type must determine each other, [when do these tight types still characterise proofs](docs/compositional-interaction.md#tight-types)?
- If two programmes agree on counts and weights in every context made of ordinary clauses, [can a context with its own symmetries distinguish them](docs/compositional-interaction.md#plain-contexts)?

## A Theory of Compositional Interaction

Rin Arakaki’s manuscripts are working drafts hosted by Synthetic Research. They have not undergone independent peer review. No approved versioned PDF release is available yet.

| Manuscript | A starting point |
| --- | --- |
| [I. Structure](tex/structure/) | Why keeping only the remaining clauses can change a later execution |
| [II. Algebra](tex/algebra/) | Symmetry factors, Wick’s theorem and the geometry of interaction |
| [III. Logic](tex/logic/) | From points and tests to types, proof nets and exponential modalities |
| [IV. Resources](tex/resources/) | The cost of representing, deciding and specifying an observation |

The companions study [composition under structural maximality](tex/maximality-supplement/) and [the scope of statements in the stellar resolution literature](tex/sources-note/).

[Readings of the primary sources](docs/README.md#readings-of-the-sources) · [TeX sources and build instructions](tex/README.md) · [Release page](https://github.com/synthetic-research/transcendental-syntax/releases)

## Formalisation and reproducibility

The Lean 4 library has two Lake packages.

| Library | Scope |
| --- | --- |
| [Core Lean library](transcendental-syntax/README.md) | Terms, interactions and unification, execution and staging, concrete models and source correspondence. No external mathematical package is required. |
| [Mathlib-dependent library](transcendental-syntax-mathlib/README.md) | Contraction systems, weighted execution, observation, types, algebra and concrete models. |

The package guides give build commands and describe formalisation coverage. Compare each Lean statement and its assumptions with the corresponding manuscript result. Coverage is partial. The [paper-specific computational checks](tex/README.md#computational-checks) provide separate evidence.

## Contributing and licensing

Mathematical critiques, corrections, counterexamples and related literature are welcome. See [Contributing](CONTRIBUTING.md).

Original research software is licensed under Apache-2.0 and original papers and exposition under CC BY 4.0. Copyright © 2026 Synthetic LLC. Third-party material is excluded. See the [licence notice](LICENSE.md) for the exact scope and terms.

[Maintainer documentation](docs/maintainers/README.md).

## Citation

**Mathematical results.** Cite the authors and full title of the published article or versioned preprint when available. For a working draft, include its commit SHA or release tag, year and permalink. Give the theorem, section or page in that version when relevant.

```bibtex
@unpublished{arakaki-compositional-interaction-i,
  author = {Arakaki, Rin},
  title = {A Theory of Compositional Interaction I: Structure},
  note = {Working draft, commit <full SHA>},
  year = {<year of snapshot>},
  url = {<permalink to the exact manuscript>}
}
```

**Research software.** Cite *Transcendental Syntax*, Rin Arakaki, hosted by Synthetic Research, with the exact version and permalink. See [CITATION.cff](CITATION.cff). For a formal result, include its fully qualified Lean declaration name at that revision. Cite the manuscript separately for its mathematics and credit the original literature where applicable.
