# Transcendental Syntax

A Lean 4 library for transcendental syntax.

A programme is a family of clauses. Clauses interact by linking complementary literals and unifying their arguments. Executing a programme collects the results of its complete interactions.

The library studies when execution can be divided into stages and what information is lost in doing so.

Stellar resolution (Eng and Seiller, 2022) serves as a reference calculus. Its definitions and their relationship to the library are studied in `Sources/`, and the statements of the sources that fail in `Audit/`.

The library is written in plain mathematical language. Its core definitions can be read without knowing transcendental syntax: terms and substitution, literals and clauses, interactions between clauses, which interactions are complete, execution, and composition. The vocabulary of Girard and of Eng and Seiller appears only in `Sources/`, which states the sources' definitions in their own words, and in `Audit/`, which checks their statements. The calculus is general: any symbols, any terms, and programmes indexed by any type. Its correspondence target is the objective fragment of Eng and Seiller's 2022 paper (ES2022: *Multiplicative linear logic from a resolution-based tile system*, arXiv:2207.08465v1), where a ray is uncoloured, or a colour applied to uncoloured terms. The library depends on nothing beyond Lean itself. The design, its vocabulary and the decisions it records are in [`docs/reconstruction.md`](docs/reconstruction.md); [its §1](docs/reconstruction.md#1-aim-and-scope) records that transcendental syntax is the programme and stellar resolution its reference calculus, not its boundary.

## The objects

- A **term** is a variable, a symbol, or a pair of terms; lists are notation for nested pairs. A **literal** `+f(t)` or `−f(t)` is a signed symbol applied to a term, and a **clause** is a list of terms and literals. A **programme** is a family of clauses, indexed by any type.
- An **interaction** over a programme is a list of instances of its clauses and a list of links between their literals. It is admissible on a set of symbols A when its links are disjoint, join complementary literals whose symbol is in A, and connect its instances. It is **solvable** when the equations of its links have a common unifier, and its **resolvent** is what its unlinked items become under the principal one.
- An interaction is **complete** when it links every literal its **completion** requires: none, every literal on A (**closure**), or every literal on A that has a complementary literal in the programme (**structural maximality**, ES2022's saturation).
- The **execution** on A is the collection of isomorphism classes of the solvable, admissible and complete interactions, each with its resolvent. **Staging** executes some symbols first and the rest on the resolvents, and **expansion** and **contraction** relate staged and direct interactions.

The table in [`docs/reconstruction.md`, §3](docs/reconstruction.md#3-vocabulary) maps the sources' words to these: a ray is a term, a star a clause, a constellation a programme, a colour a signed symbol, a diagram an interaction, and an actualisation a resolvent.

## Layout

The repository holds two Lake packages, the papers and their documents:

```
transcendental-syntax/           the core package: the library TranscendentalSyntax, with no dependencies
transcendental-syntax-mathlib/   the second package: the library TranscendentalSyntaxMathlib, on Mathlib and the core
tex/                             the four papers of the series, their ledgers and their checks
docs/                            the theory map, the vocabulary, the results map and the readings of the sources
research/                        research records
```

The core library is `transcendental-syntax/TranscendentalSyntax.lean` and the folders below, inside `transcendental-syntax/` ([`docs/reconstruction.md`, §7](docs/reconstruction.md#7-the-final-layout)):

```
TranscendentalSyntax/
  Terms/                 terms, lists as nested pairs, size
    Unification/         substitution, unification and the certified unifier
      Fuel/              the unifier with fuel, and the fuel it needs
  Interactions/          signs, literals, clauses, interactions, isomorphism, resolvents
  Execution/             completion, execution, observations, rigidity
    Labelled/            clauses with labelled items, and their execution
  Staging/               expansion, contraction, staging, and their counts
    Labelled/            staging labelled execution: adequacy, coherence, fibres, rigidity
  Ground/                ground probes, fresh constants and ground witnesses
  Width/
    Chains/              paths of clause copies, their closure, height and pruning
    BinaryClauses/       interactions, executions and residuals of binary clauses
    Patterns/            finite shapes, supports, alphabets and patterns
    Scanner/             the scanner programme and its theorems
    SplitScanner/        the split scanner programme and its theorems
  Cycles/                cyclic words and the loop
    ReverseProbes/       reverse ground probes and the cyclic words they read
    Counters/            counters on cyclic words
  Sources/               ES2022 in its own words, its MLL vehicles, the term bridge, the correspondence
    Tests/               ES2022's tests: orthogonality, ⊥fin, ⊥1, ⊥R, covers, the trefoil
  Examples/
    Tools/               tools that compute the executions of small programmes
    Staging/             counterexamples about staging
    Execution/           examples of labelled execution and instantiation
    Tests/               examples about tests and presentations
    Encodings/           the list encoding
  Audit/                 the statements of ES2022 and of Eng's thesis that fail, with their witnesses
```

A module may import modules of its own folder and of the folders its folder reaches by the permitted edges, which `.github/scripts/check_import_boundary.py` lists and CI checks. So no theory imports `Examples/` or `Audit/`, and `Cycles/` does not depend on `Width/`. Each module's header states what it proves and under which hypotheses. `Terms/Unification/` holds the certified unifier: `TotalExecutableUnifier.solve` returns, with no fuel, either a principal unifier with its certificate or a proof that there is none. `Sources/` relates ES2022's terms, diagrams and execution to the library's, and states ES2022's proof-structures, vehicles and tests for multiplicative linear logic.

## Where the results are

- **The paper's results.** The paper *Compositionality and Information Loss in Transcendental Syntax*, on the branch `paper/compositionality`, cites the library's declarations at `b95839e9` as items F1–F50 and C1–C6 of its Appendix D, numbered as in the results map below. Its version at `347cc8c3`, titled *Compositionality and Information Loss in Stellar Resolution*, cited 50 declarations of the old library, F1–F50, by their names at the archive tag below; the results map and the scope audit compare the library with that version. [`docs/reconstruction.md`, §4.1](docs/reconstruction.md#41-the-papers-results) groups them and names the directory where each group's statements are proved again. What is rebuilt is their statements, not the declarations: one general theorem may replace several of them. The statements of ES2022 and Eng's thesis that fail belong to `Audit/`. Where a comment in the Lean files cites the paper by number, such as "Definition 4.3", or by label, such as `def:conditions`, it means the version at `347cc8c3`: the rewrite renumbered the paper and removed some of those labels.
- **The closure results.** [`docs/reconstruction.md`, §4.2](docs/reconstruction.md#42-the-closure-results) lists six results about closure: structural maximality as closure on the required literals, staging under closure, counting under closure, the failure of ⊥R under staging, witness symmetry under closure, and the agreement of closure and structural maximality on ES2022's MLL vehicles and tests. They belong to `Execution/`, `Staging/` and `Sources/Tests/`, and the design records the failure of ⊥R, now in `Audit/RootsStaging` (§6, decision 4).
- **The results map.** Every item F1–F50 and every closure result is proved. [`docs/results-map.md`](docs/results-map.md) has a row for each: the paper's statement, the modules that prove it, and their main declarations. [`docs/reconstruction.md`, §4.5](docs/reconstruction.md#45-beyond-the-appendix-and-what-is-not-proved) lists what is proved beyond the paper's appendix and what is not proved.

## The archive

The tag [`pre-reconstruction`](https://github.com/synthetic-research/transcendental-syntax/tree/pre-reconstruction), on commit `5991ff9d`, keeps the repository as it was before the reconstruction: 946 modules in three libraries (`TranscendentalSyntax`, `Calibration` and `Experiments`), its documents, its ledgers and its research scripts. The paper's version at `347cc8c3` cites that commit, and everything proved there stays checkable there:

```sh
git checkout pre-reconstruction
lake build
```

The readings of the sources in [`docs/`](docs/README.md) link to the archive for the code and notes they cite.

## Build and check

Install [Lean 4](https://lean-lang.org/) with elan, which selects the toolchain pinned in `transcendental-syntax/lean-toolchain` (Lean v4.37.0). Then build the core library from its folder:

```sh
cd transcendental-syntax
lake build --wfail
```

With `--wfail`, any warning fails the build, including those of Lean's default linters and of its extra linter set (`linter.extra` in `transcendental-syntax/lakefile.toml`). CI runs the same build on every push and pull request, and these checks, here run from `transcendental-syntax/`:

```sh
# Every module is in a listed folder, imports only along the permitted edges, and is reachable from the root.
python3 ../.github/scripts/test_check_import_boundary.py
python3 ../.github/scripts/check_import_boundary.py
# After the build: every project import is used, and the boundaries hold for the imports as Lean read them.
lake env lean --run ../.github/scripts/CheckImports.lean --imports lean-imports.tsv
python3 ../.github/scripts/check_import_boundary.py --lean-imports lean-imports.tsv
# After the build: every declaration depends only on propext, Classical.choice and Quot.sound.
lake env lean --run ../.github/scripts/CheckAxioms.lean
```

The axiom audit finds the modules in the source tree, so it also audits a module that the root does not import, and it fails on `sorry`, `native_decide` or any other axiom. CI also tests the audit: it plants a `sorry`, a `native_decide`, an axiom, a use of it and a use of that use in a new module, and requires the audit to report each of them. The boundary check reads each header itself, so that it can run before the build; after the build, it compares its reading with the imports that Lean read and checks the graph with Lean's, so no spelling of an import passes unchecked. An import needed for a reason the import check cannot see, such as notation, can be kept by ending its line with `-- import-check: keep`.

The directory [`transcendental-syntax-mathlib/`](transcendental-syntax-mathlib/README.md) is a second Lake package, `transcendental-syntax-mathlib`, with the library `TranscendentalSyntaxMathlib` (namespace `Contraction`), which formalises the paper *Execution in Transcendental Syntax as an Algebra of Contraction*. It depends on Mathlib and on this library; this library does not depend on it. CI builds and checks it in a job of its own, with the same scripts pointed at it. Its README shows its folders and how they may import from each other and from this library.

## Language convention

Use UK English in explanatory text and documentation. Existing Lean identifiers, file paths, and external API names keep their spelling for compatibility.

Use Greek Unicode identifiers for mathematical metavariables in Lean proofs and research notation (e.g. `μ`, `ν`, `σ`, `ρ`, `θ`, `ψ`, `η`, `ζ`; hypotheses `hμ`, `hν`). Keep descriptive declaration and public API names unchanged. ASCII transliterations in external identifiers are left intact for compatibility.
