# A Theory of Compositional Interaction

**Rin Arakaki · Synthetic Research**

Can we recognise a proof by the way it interacts with tests? This repository contains four working manuscripts and a Lean 4 library devoted to that question.

The starting point is [Girard’s transcendental syntax](https://girard.perso.math.cnrs.fr/trsy1.pdf#page=4) and [Eng and Seiller’s stellar resolution](https://arxiv.org/abs/2207.08465). The first two papers ask which laws of execution follow from four axioms for *contraction*, the operation of joining complementary positions. Those laws also apply to [relations and tensors](docs/compositional-interaction.md#relations-and-tensors). The last two papers study how tests recognise proofs in the stellar model and what those tests cost.

[Mathematical guide](docs/compositional-interaction.md) · [Manuscripts](#manuscripts-and-sources) · [Lean](#formalisation-and-reproducibility) · [Citation](#citation)

## A test for the identity wire

A wire copies any input to its output. Add a second clause that copies just the constant $c$. Give each clause weight one. Both programmes realise the identity relation, but the second has two ways to copy $c$. Can a test tell them apart?

In a [feedback test](docs/compositional-interaction.md#one-relation-two-verdicts), send $c$ from the output back to the input with weight $3/4$ each time. The total weight is $\log 4$ for the wire and infinite for the modified programme. Asking whether the total is finite separates the two.

The wire also represents the identity axiom of linear logic. Can we rule out **every** alternative, each by some test that the wire passes? Finiteness alone falls short. Adding an independent empty result of weight one leaves every finite total finite. The [closed-wire theorem](docs/compositional-interaction.md#one-wire-and-all-formulas) explains when solving this one problem suffices to recognise proofs throughout unit-free multiplicative linear logic.

## Principal results

Each result links to the [mathematical guide](docs/compositional-interaction.md) for its hypotheses, proof references and relationship to earlier work.

| Result | Statement | Why it matters |
| --- | --- | --- |
| [Contraction](docs/compositional-interaction.md#contraction-and-typed-matchings) | Under the four axioms, the action on typed matchings determines contraction on a fixed family of configurations. | The flattened matching model gives a first comparison with [Kaufmann and Ward’s Feynman categories](https://arxiv.org/abs/1312.1269). |
| [Staging](docs/compositional-interaction.md#execution-in-stages) | Two stages of execution and one stage with marked links give equivalent groupoids. | This preserves symmetries. With fixed obligations, staging is polynomial substitution. |
| [Repeated execution](docs/compositional-interaction.md#when-repetition-matters) | With fixed requirements and realisation, repeating a stage changes its operator exactly when some allowed pair has two optional ends. | The same criterion applies to unification and tensor contraction. |
| [Weighted execution](docs/compositional-interaction.md#counting-connected-interactions) | The weighted execution formula sums connected interactions, dividing each weight by the number of symmetries. | For clauses without variables, pairing all selected positions gives Wick’s Gaussian moments. |
| [Geometry of interaction](docs/compositional-interaction.md#paths-cycles-and-the-determinant) | Merging parallel edges preserves [Seiller’s logarithmic circuit measurement](https://arxiv.org/abs/1205.6558). | Among finite-valued nonnegative functions of circuit weight, this invariance forces the logarithm up to scale. |
| [Contextual equivalence](docs/compositional-interaction.md#what-contexts-can-distinguish) | Two programmes with nonisomorphic symmetry groups can agree in every context on residuals, counts and weights. | Execution can preserve more information than these observations recover. |
| [The closed wire](docs/compositional-interaction.md#one-wire-and-all-formulas) | Suppose the empty list of weight one passes. For interval types, proof-net completeness is then equivalent to isolating the wire. | This reduces a question about all formulas to a test of the identity axiom. |
| [Proof tests](docs/compositional-interaction.md#how-many-tests) | When only the empty list of weight one passes, finitely many tests recognise proof nets for any sequent with equally many atomic and dual leaves. | Some types on a single symbol still need infinitely many tests. |
| [Exponentials](docs/compositional-interaction.md#copying-and-its-limits) | The model interprets copying soundly. If at least one scalar passes, the unprovable sequent $\vdash\,?\alpha$ has a uniform point. | Passing in every interpretation no longer guarantees a proof. |
| [Variable bounds](docs/compositional-interaction.md#the-variable-bound) | Composition preserves a bound of two variables per balanced binary clause. Three permit unbounded growth. | For finite programmes of balanced rules on one symbol, existence jumps from PSPACE-complete to EXPSPACE-complete at three variables. |
| [Equality on points](docs/compositional-interaction.md#equality-on-points) | It is undecidable whether two finite programmes agree on every input point, even between two fixed compatible types. | A single input point and two possible outputs suffice for undecidability. |

The guide closes with [open problems](docs/compositional-interaction.md#open-problems) about which tests characterise proofs and how much symmetry a context needs.

## Manuscripts and sources

1. **[I. Structure](tex/structure/)** develops contraction systems, groupoid-valued execution and contextual equivalence.
2. **[II. Algebra](tex/algebra/)** derives the weighted execution formula and relates it to Gaussian moments, modular operads and determinants.
3. **[III. Logic](tex/logic/)** constructs types from tests and asks when their uniform points are exactly proofs.
4. **[IV. Resources](tex/resources/)** measures the variables, computation and tests needed for an observation.

Two companion studies cover [composition under structural maximality](tex/maximality-supplement/) and [the scope of statements in the stellar resolution literature](tex/sources-note/). See also the [readings of the primary sources](docs/README.md#readings-of-the-sources).

These drafts have not undergone independent peer review. There is no approved PDF release yet. [Build the papers from TeX](tex/README.md) · [Releases](https://github.com/synthetic-research/transcendental-syntax/releases)

## Formalisation and reproducibility

The [core Lean library](transcendental-syntax/README.md) covers terms, unification, interactions and staging. The [Mathlib-dependent library](transcendental-syntax-mathlib/README.md) covers contraction systems, weighted execution, observation and types. Both guides include build instructions.

Formalisation is partial. Check the hypotheses and conclusion of each Lean declaration against the manuscript. The [computational checks](tex/README.md#computational-checks) provide separate evidence.

## Contributing and licensing

Mathematical critiques, corrections, counterexamples and related literature are welcome. See [Contributing](CONTRIBUTING.md).

Original research software is licensed under Apache-2.0 and original papers and exposition under CC BY 4.0. Copyright © 2026 Synthetic LLC. Third-party material is excluded. See the [licence notice](LICENSE.md) for the exact scope and terms.

[Maintainer documentation](docs/maintainers/README.md).

## Citation

**Mathematical results.** Cite the published article or versioned preprint when available. For a draft, give the author, title, year, exact revision and permalink. Identify the theorem, section or page in that version.

<details>
<summary>BibTeX example for a working draft</summary>

```bibtex
@unpublished{arakaki-compositional-interaction-i,
  author = {Arakaki, Rin},
  title = {A Theory of Compositional Interaction I: Structure},
  note = {Working draft, commit <full SHA>},
  year = {<year of snapshot>},
  url = {<permalink to the exact manuscript>}
}
```

</details>

**Research software.** Cite *Transcendental Syntax*, Rin Arakaki, hosted by Synthetic Research, with the exact version and permalink. See [CITATION.cff](CITATION.cff). For a formal result, include its fully qualified Lean declaration name at that revision. Cite the manuscript separately for its mathematics and credit the original literature where applicable.
