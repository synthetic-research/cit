# Placement plan for the Lean library

This plan gives every Lean module a place, organised by what it depends on mathematically. It covers main with #677 to #680 merged, and the pull requests #673 and #674, which have since been merged as well. The library stays in two packages, split by their software dependencies. Inside each package, folders follow the dependency graph: each folder imports only the folders that an explicit graph permits (Section 5), and a check in CI enforces this.

The move changes file paths and import lines only. Declaration names, namespaces and proofs stay as they are. Renaming follows later, as separate steps, each on the owner's word.

**Status.** The owner approved this plan on 2026-12-16, and with it the order of pull requests in Section 10, each step its own pull request. The approval added two points, both now in the plan:
- the declaration comparison also compares the defining values of definitions and instances (Section 7);
- the namespaces stay apart until the two types of interactions are one (Section 3).

The small code moves, the package's rename and both relocations are merged (Section 10). The core package then moved into its own folder, `transcendental-syntax/` (Section 2). Before each merge, the declarations of both libraries agreed before and after it, by the comparison of Section 7. On main, the check of Section 7 enforces the graphs of both libraries.

The full table of 315 modules is in [`placement-table.md`](placement-table.md).

## 1. What the plan follows

The owner decided on 2026-12-16:
- **Two Lean packages stay.** The core requires nothing, and the second package requires Mathlib and the core. The package boundary is about software dependencies, not mathematical ones.
- **Folders follow mathematical dependency.** They do not follow the papers, the history of the research, or the current packages. Namespaces follow meaning. The papers are an exposition of the mathematics, and a module's place does not depend on the paper that uses it.
- **Moves come apart from renames.** Every module's destination is decided before any file moves.
- **The second package gets a new name,** proposed in Section 3.

## 2. Repository layout

| Folder | Holds | Change |
| --- | --- | --- |
| `transcendental-syntax/`, holding `TranscendentalSyntax/`, `TranscendentalSyntax.lean` and `lakefile.toml` | the core package | moved from the root into its own folder; folders inside move (Section 4) |
| second package folder, today `contraction/` | the second package | renamed (Section 3; #685); folders inside move |
| `tex/` | the four papers, Paper I's two companion documents, the ledger tool | added by its own pull request |
| `docs/` | the theory map, the vocabulary, the results map, the source audits | paths updated |
| `research/` | research records | retired on 2026-12-16: its one folder, `compositional-resources/`, was recorded against Paper IV and the Lean library; two of its scripts moved to `tex/resources/checks/composition/`, and its notes stay in the history |

- **The core package has its own folder.** The plan first kept the core at the root, since a folder of its own would change every CI path, the ledger's two roots, Paper I's link generator and every path in the docs once more. Decided by the owner on 2026-12-16, after the relocations: the core moves into `transcendental-syntax/`, beside `transcendental-syntax-mathlib/`. The two packages are then laid out alike, and the root holds the research project, not one of its implementations. Module roots, declaration names and namespaces stay as they are.
- **The papers keep the folder `tex/`.** Paper I prints `tex/...` paths in its mechanisation appendix, and the generated ledger files name the ledger tool's path. Renaming the folder would need a paper edit and rebuilt ledgers, for no gain.

## 3. The two packages and their names

**The core is unchanged:** package `transcendental-syntax`, library and module root `TranscendentalSyntax`, namespace `TranscendentalSyntax`. All 200 of its modules use that namespace. The name is the repository's.

**The second package** is today the package `contraction`, with module root `Contraction` and namespaces `Contraction`, `Contraction.Logic` and `Contraction.AtOne`. It now holds much more than contraction: general algebra, the rules of execution and Prog, types, the list model of all of these, and observation. Three names were considered:

| Name (module root) | For | Against |
| --- | --- | --- |
| **`TranscendentalSyntaxMathlib`** (chosen) | It names what separates the packages, the dependency on Mathlib. No mathematical word is spent on it. | Long. It is read mostly in import lines. |
| `CompositionalInteraction` | The subject of the series. | It suggests that the core is not about compositional interaction, and it is. |
| `Interaction` | Short; the subject. | "Interaction" is a core word with its own meaning (a set of linked instances) and a core folder, `Interactions/`. |

Decided (2026-12-16): Lake package `transcendental-syntax-mathlib`, in the folder `transcendental-syntax-mathlib/`, with module root `TranscendentalSyntaxMathlib`. The namespaces stay as they are for now (below). The rename is merged, as #685.

**Namespaces, later.** Both packages could share one namespace, `TranscendentalSyntax`, with sub-namespaces named by meaning. Then `open TranscendentalSyntax` reaches both, and no mathematical name carries a package name. This changes every declaration's full name in the second package, so it belongs to the renaming step.

This is not a mechanical rename. Ten capitalised names are declared in both packages. Three of them clash outright under one namespace: `Interaction`, `Interaction.Iso` and `Interaction.Solvable`.
- Each package has its own type of interactions, and `Lists/Translation` translates between them.
- So one namespace needs either one type of interactions, or a sub-namespace for the list model's.
- The other seven (Closed, Free, Full, Linked, Literal, Orthogonal, Variant) sit in different sub-namespaces. They are ambiguous only under `open`.

**Decided (2026-12-16): first one type of interactions, then one namespace.** The three clashes show a duplication in the mathematics, not only in the names. A qualifier added to avoid them would keep a distinction that the restructuring is meant to remove. So the namespaces stay as they are until the two types of interactions are unified (Section 9). The second package and its module root are renamed now all the same (Section 10, step 4).

## 4. The target tree

Counts are today's modules, with the four that the moves of Section 6 add (#684): `Interactions/Sign`, `Terms/Size`, `Algebra/PowerSeries` and `Lists/Execution/Weighted/Colourings`. The lemmas of `Examples/Classes` go into existing modules of `Interactions/`.

Every folder holds between 2 and 25 modules, with two exceptions:
- The second package's `Algebra/` holds `Exponential.lean` and `PowerSeries.lean` directly, beside two sub-folders.
- `Connections/` starts empty.

**Core, `transcendental-syntax/TranscendentalSyntax/` (206):**

```text
Terms/                    3   Term, Lists, Size
  Unification/           12   the certified unifier
    Fuel/                 7   the fuel branch: nothing outside it imports it; to retire (Section 9)
Interactions/            14   as today, less GroundWitness, with Sign
Execution/               12
  Labelled/               4   labelled execution, the four modules that do not use staging
Staging/                 20   today's Composition/
  Labelled/               6   labelled staging: Adequacy, Algebra, Coherence, Fibres, PreExecution, Rigidity
Ground/                  14   every ground module (Execution/Ground*, GroundBasis, GroundMaxima, GroundWitness), less ProbeShape
Width/                        Paper IV's width, from today's Resource* modules
  Chains/                 9   paths, closure, height, overlay, sharpness; Protected*
  BinaryClauses/          6   interactions, executions and residuals of binary clauses; DirectedChain
  Patterns/               5   finite shapes, supports, alphabets and patterns; ProbeShape, from Ground (Section 6)
  Scanner/               13   the scanner programme and its theorems
  SplitScanner/          11   the split scanner
Cycles/                   5   cyclic words; Loop and Cycles, promoted from Examples (the theory uses them)
  ReverseProbes/          8   today's Execution/Quantitative*
  Counters/               4   #674's counters (CounterTuple, UnaryCounter, UnaryCounterIndexed, CounterCyclicWord)
Sources/                  4   ES2022, MLL, ranked terms, the correspondence
  Tests/                  5   today's Testing/ and Roots (ES2022's third test)
Examples/
  Tools/                  3   Classes, Listing, Shapes
  Staging/               13
  Execution/              2
  Tests/                  2
  Encodings/              2
Audit/                   22   the source audit, today's Sources/Audit/, above Examples
```

**Second package (109):**

```text
Algebra/                  2   Exponential (the exponential of a locally nilpotent operator) and PowerSeries (the exponential and logarithm of power series); general algebra, no programmes
  Matrix/                14   traces, determinants, matrices of formal series; 12 from #674
    Boundary/            10   boundary elimination and its full abstraction for matrices, from #674
Analysis/                 3   FibreSum, LogSeries, Tomography: extended-real analysis the theory uses
ContractionSystems/       6   #677: contraction systems and multiplicities [C]
ExecutionRules/           5   #678: the rules of execution and Prog [X]
Types/                    9   #680: polars, scalars, types, intervals, tensor, duals, currying, par [F]
Connections/              0   new: modules that relate two abstract theories and import exactly those two; the first is I3 (Section 9)
Lists/                        the list model of all the above; may import the core
  ConfigurationAlgebra/   8   the configuration algebra of lists, matching, expectation, staging, the unifier
  Families/              13
  Execution/
    Weighted/             5   weighted execution (formerly weighted hiding), Automorphisms and Colourings (Section 6)
    Symmetric/            4   symmetric execution (formerly symmetric hiding)
  AtOne/                  9   #679: series at 1 [L], until the instance of the rules (Section 9)
    Prog/                 5   the instance of the rules for the series at 1, their Prog, its trace and dimensions (I2)
  Observation/            5   observation by zeta functions (today's QuantitativeZeta)
  Cycles/                 5   cyclic words over the list model
    ReverseProbes/        4
    Counters/             6   #674's counter programmes
  Translation/            4   the bridge between two interaction types; to retire (Section 9)
```

Four of the folder names differ from the first inventory:
- `ContractionSystems`, not `Systems`, so the name says which systems.
- `ExecutionRules`, not `Rules`. Paper IV uses "rule" for binary lists on one symbol (IV Def 5.1).
- `Types`, not `Focus`. The vocabulary note dissolves "focus" (Section 5 of `essential-vocabulary.md`), and the code has two unrelated focus notions: #680's `Focus I K` and Paper IV's `ScalarFocus`.
- `Audit`, at the top of the core. Inside `Sources/`, its 30 imports of `Examples/` would close a cycle.

One placement is the owner's choice. The scanner and the split scanner (24 modules) prove theorems about one programme each, and Paper IV cites them as its witnesses (IV Sections 3 and 4). The plan keeps them in `Width/`, with the results they witness. Under a strict reading of "examples are kept apart", they would go to `Examples/Width/` instead.

## 5. The import graph

An arrow A → B means that modules in A import modules in B. Dashed arrows are connections still to be formalised (Section 9); the arrows labelled I1 and I2 are formalised.

```mermaid
flowchart BT
  subgraph core["Core library: no dependencies"]
    Terms
    Interactions --> Terms
    Execution --> Interactions
    Staging --> Execution
    Ground --> Execution
    Width --> Ground
    Cycles --> Execution
    Cycles -->|"Chains, and BinaryClauses for ReverseProbes"| Width
    Sources --> Staging
    Examples --> Sources
    Examples --> Cycles
    Audit --> Examples
  end
  subgraph second["Second package: Mathlib and the core"]
    Algebra
    Analysis
    ContractionSystems --> Algebra
    FeynmanCategories --> ContractionSystems
    ExecutionRules
    Types
    Connections
    Graphs
    ProofNets --> Graphs
    Lists --> Algebra
    Lists --> Analysis
    Lists -->|"AtOne/Logic only"| ProofNets
  end
  ExecutionRules -->|"Sign only"| Interactions
  ProofNets -->|"Sign only"| Interactions
  Lists --> core
  Lists -->|"I1"| ContractionSystems
  Lists -->|"I2, AtOne/Prog only"| ExecutionRules
  Connections -.->|"I3"| ExecutionRules
  Connections -.->|"I3"| Types
```

The picture shows top-level folders only. The check works on the finer graph below, and where the two differ the tables decide. The one labelled edge is an example: `Cycles/` imports only `Width/Chains/` from `Width/`, and only `Cycles/ReverseProbes/` imports `Width/BinaryClauses/`.

**The rule.** The check holds a list of permitted edges between the folders of the tables below. A module may import:
- modules in its own folder;
- modules in any folder that its folder reaches through permitted edges;
- in the second package, Mathlib.

This is a graph, not an order of folders. An order would let every folder import every earlier one. The graph allows only the dependencies the mathematics has. For example, `Cycles/` may import neither `Ground/` nor any of `Width/` but `Width/Chains/`, whose balanced flows Lemma 5.4 of Paper IV uses. Only its sub-folder `Cycles/ReverseProbes/` imports `Width/BinaryClauses/`, for three of Paper IV's results on binary clauses. A new dependency means adding an edge to the list, in a reviewed change.

**How the tables were made.**
- They are computed from today's imports between library modules (825 in the inventory).
- Each module is placed by the table, and Section 6 is applied.
- Each row lists a folder's direct imports, leaving out those implied by the others.
- Today's imports already have no cycle between these folders. Ground and Width, and Cycles and Examples, import each other only as top-level folders.

**Permitted edges, core.**

| Folder | Imports directly from |
| --- | --- |
| Terms | nothing |
| Terms/Unification | Terms |
| Terms/Unification/Fuel | Terms/Unification |
| Interactions | Terms/Unification |
| Execution | Interactions |
| Execution/Labelled | Execution |
| Staging | Execution |
| Staging/Labelled | Staging, Execution/Labelled |
| Ground | Execution |
| Width/Chains | Terms/Unification |
| Width/BinaryClauses | Execution, Width/Chains |
| Width/Patterns | Ground, Width/BinaryClauses |
| Width/Scanner | Width/BinaryClauses |
| Width/SplitScanner | Width/Scanner, Ground |
| Cycles | Execution, Width/Chains |
| Cycles/ReverseProbes | Cycles, Width/BinaryClauses |
| Cycles/Counters | Cycles |
| Sources | Execution |
| Sources/Tests | Staging |
| Examples/Tools | Sources/Tests |
| Examples/Staging | Examples/Tools, Cycles |
| Examples/Execution | Execution/Labelled |
| Examples/Tests | Examples/Tools |
| Examples/Encodings | Interactions |
| Audit | Sources, Examples/Staging, Examples/Tests |

The edge Cycles → Width/Chains was added for Lemma 5.4 of Paper IV, whose second sentence of part (1) is stated for balanced rules (Definition 2.3): the core's balanced flows, `ResourceClosure.balancedFlow`, live in Width/Chains. Only `Cycles/BoundedSteps.lean` uses the edge, through `Width/Chains/Composition.lean`. Width/Chains reaches only Terms/Unification and Terms, so the edge makes no cycle.

**Permitted edges, second package.**

| Folder | Imports directly from |
| --- | --- |
| Algebra | Mathlib |
| Algebra/Matrix | Mathlib |
| Algebra/Matrix/Boundary | Algebra/Matrix |
| Analysis | Mathlib |
| ContractionSystems | Algebra |
| FeynmanCategories | ContractionSystems |
| ExecutionRules | the core module `Interactions/Sign`, and nothing else of the core |
| Types | Mathlib |
| Connections | ExecutionRules, Types (for I3) |
| Graphs | Mathlib |
| ProofNets | Graphs; the core module `Interactions/Sign`, and nothing else of the core |
| UniformPoints | ProofNets |
| Lists/ConfigurationAlgebra | ContractionSystems; core Interactions |
| Lists/Families | Lists/ConfigurationAlgebra, Lists/Execution/Weighted |
| Lists/Classical | Lists/ConfigurationAlgebra, Algebra/Matrix/Boundary, Analysis |
| Lists/Execution/Weighted | Analysis; core Staging/Labelled |
| Lists/Execution/Symmetric | Lists/Execution/Weighted |
| Lists/AtOne | Lists/ConfigurationAlgebra, Lists/Execution/Weighted; core Ground |
| Lists/AtOne/Prog | Lists/AtOne, ExecutionRules (I2) |
| Lists/AtOne/Cfg | Lists/AtOne/Prog |
| Lists/AtOne/Cfg/Logic | Lists/AtOne/Cfg, UniformPoints, Types |
| Lists/AtOne/Logic | Lists/AtOne/Prog, Connections, ProofNets, UniformPoints |
| Lists/AtOne/Graded | Lists/AtOne/Cfg, Lists/Translation |
| Lists/Observation | Lists/Cycles/ReverseProbes; core Width/SplitScanner |
| Lists/Cycles | Lists/Translation, Algebra/Matrix; core Cycles |
| Lists/Cycles/ReverseProbes | Lists/Execution/Weighted; core Cycles/ReverseProbes |
| Lists/Cycles/Counters | Lists/Cycles, Algebra/Matrix/Boundary; core Cycles/Counters |
| Lists/Translation | Lists/Execution/Weighted, Lists/Families |
| Unification | core Terms/Unification |
| Width | core Width/Chains, core Width/Patterns, Unification |

The connection I1 added the edge Lists/ConfigurationAlgebra → ContractionSystems, through which the folder also reaches Algebra, so its row no longer lists Algebra. The connection I2 added the folder Lists/AtOne/Prog, with the edges Lists/AtOne/Prog → Lists/AtOne and Lists/AtOne/Prog → ExecutionRules, in place of the planned edge Lists/AtOne → ExecutionRules: the instance and its Prog need more than two modules, and Lists/AtOne itself keeps not reaching the abstract rules. The folder Lists/AtOne/Logic, with the edges Lists/AtOne/Logic → Lists/AtOne/Prog and Lists/AtOne/Logic → Connections, holds Paper III's logic on the series at 1: it takes the general results on Prog with a focus (Connections), such as the records and the focus F_rec, on the scalars of the series at 1. Neither Lists/AtOne/Prog nor Connections reaches it. The folder Lists/AtOne/Cfg, with the edge Lists/AtOne/Cfg → Lists/AtOne/Prog, holds a second model of the rules: the series at 1 under the product of series, with the expectation as execution, whose Prog is the category Cfg of Paper III's Section 8 (Theorem 8.3). The folder Lists/AtOne/Cfg/Logic, with the edges Lists/AtOne/Cfg/Logic → Lists/AtOne/Cfg and Lists/AtOne/Cfg/Logic → UniformPoints, makes the same series in one set of symbols a model of the rules of UniformPoints, as Lists/AtOne/Logic, through its edge to UniformPoints, does for the series at 1 with their execution; neither Lists/AtOne/Cfg nor UniformPoints reaches it. Its edge Lists/AtOne/Cfg/Logic → Types reads the slack types of formulas there as the slack types of Types over Cfg, whose star-autonomy Types gives; Types reaches no other folder.

The folder Lists/AtOne/Graded was added by #817, with the edges Lists/AtOne/Graded → Lists/AtOne and Lists/AtOne/Graded → Lists/Translation. Its first module, Values, holds Paper III's comparison of the execution of graded series with the execution at 1 (Lemma 2.6, rule (X1)): it computes the coefficients of an execution with Paper II's Theorem "Correspondence", through `Family.coeff_weightedExecution_eq_sum` of Lists/Translation/Execution. It is the bridge's one dependent outside cyclic words and counters (Section 9), and only the root file and the second module of the folder import it. That module, ExponentialFormula, proves Paper III's Lemma 8.2, the exponential formula at 1, through graded series and Values, and with it the composition law of Theorem 8.3 for Cfg; for it the edge Lists/AtOne/Graded → Lists/AtOne/Cfg was added, through which the folder also reaches Lists/AtOne, so its row no longer lists Lists/AtOne. Lists/AtOne/Cfg itself does not reach the bridge.

The folders Graphs and ProofNets were split from Lists/AtOne/Logic on 2026-12-23, with the edges ProofNets → Graphs, ProofNets → the core module `Interactions/Sign` and Lists/AtOne/Logic → ProofNets. Graphs holds generic finite multigraphs, their walks, forests and splitting vertices, and the cherry lemma; ProofNets holds the formulas, switchings, linkings, proof nets, parsing, sequentialization and mix nets. Neither mentions a series or an interpretation, so neither needs the list model; Lists/AtOne/Logic interprets their formulas and linkings on the series at 1.

The folder FeynmanCategories was added after the move, for the restricted flattened typed-matching correspondence towards T5 of Paper II Section 3; the full Feynman-category comparison on families of corollas is not formalised, with the one edge FeynmanCategories → ContractionSystems, through which it also reaches Algebra.

The edge Lists/Families → Lists/Execution/Weighted was not computed from the imports: the owner decided it on 2026-12-16, for step 4's one type of interactions (Section 9). The theory of families is restated on the core's type of interactions, whose isomorphisms on the instances (`InstanceIso`) live in Lists/Execution/Weighted. That folder reaches only Analysis and the core, so the edge makes no cycle.

The folder Lists/Classical holds Paper II's classical cases (Section 7), with the edges Lists/Classical → Lists/ConfigurationAlgebra and Lists/Classical → Algebra/Matrix/Boundary, through which it also reaches Algebra/Matrix, and Lists/Classical → Analysis. Its first module, DeterminantFormula, proves Theorem 7.6 with determinants, their formal logarithms and the boundary elimination of matrices, which Lists/ConfigurationAlgebra does not reach; an edge from Lists/ConfigurationAlgebra to the matrices would widen what every folder above it reaches. Its second module, GradedGraphs, states Seiller's interaction graphs with weights in formal power series (Definition 7.11) on the graphs of Analysis, generalised to any type of weights; Analysis reaches no other folder, so the edge makes no cycle. Its third module, GraphEncodings, encodes families of graded graphs as configurations (Definition 7.12 and Lemma 7.13) and needs no new edge. No other folder reaches Lists/Classical.

What the graph guarantees, checked on the computed graph:
- **The abstract folders never import the list model or the core's term language.**
  - ContractionSystems reaches only Algebra.
  - FeynmanCategories reaches only ContractionSystems and Algebra.
  - ExecutionRules reaches only the module holding `Sign`.
  - Types, Algebra, Algebra/Matrix, Analysis and Graphs reach nothing but Mathlib.
  - ProofNets reaches only Graphs and the module holding `Sign`.
  - So the abstract theory of contraction systems does not depend on unification.
- **Neither ExecutionRules nor Types imports the other.** Their connection lives in Connections/, which imports both.
- **No theory imports Examples or Audit.** No folder outside them reaches them.
- **The theory of cycles depends on width only through balanced flows, and its reverse probes also through binary clauses.** `Cycles/` reaches Execution, Interactions, Terms and, of `Width/`, only `Width/Chains/`; only `Cycles/ReverseProbes/` also reaches `Width/BinaryClauses/`.
- **Inside Lists/,** Paper III's model (`Lists/AtOne/`) does not reach Paper IV's observation.
- **`Width/` extends the core's `Width/Chains/` and `Width/Patterns/`.** It reaches those folders, with what they reach in the core (`Width/BinaryClauses`, `Ground`, `Execution`, `Interactions`, `Terms/Unification` and `Terms`), and the independent `Unification/` folder for principal-unifier height bounds. `Unification/` reaches only core terms and finite unification, not the execution or width model. The edge to `Width/Patterns` serves the finiteness of graded products, through `finite_variants` and `principal_over`. Like `Lists/`, it works on the core's terms, so the first guarantee above is about the folders outside both.

## 6. Small code moves before the relocation

A pure move cannot remove the following imports, and each one breaks a guarantee of Section 5. Each fix moves declarations between files and changes no statement. Item 6 moves no declaration.

#684 makes items 1 to 5. What moves must take along what it uses, so it moves more than the lists below name: item 3 also moves `Reaches.closed`, which `mem_of_closed` uses, and the two simplification lemmas of the `listMap` section; item 4 moves `holes`, `nodes` and the four lemmas about them, into `Terms/Size`. The new modules are `Interactions/Sign`, `Terms/Size`, the second package's `Algebra/PowerSeries`, and `WeightedHiding/Colourings`, which the relocation moves to `Lists/Execution/Weighted/`.

1. **`Sign`.**
   - The rules of execution import `Interactions/Literals` only for `Sign` and `Sign.flip` (Literals lines 24–46, before `Literal` at line 49). Literals imports the term language.
   - Fix: move `Sign` into a module of its own with no imports.
2. **The exponential and logarithm of power series.**
   - #677's multiplicity operators use six facts about exp and log of power series: `seriesExp`, `seriesLog`, their constant coefficients, and the two inverse laws. These sit in `Series.lean` (section `Exp`, lines 38–192, general over `PowerSeries B` for a commutative ℚ-algebra B), beside the list model's configuration algebra. So the abstract theory imports the core.
   - Fix: move that section to a module in `Algebra/`.
3. **Seven general lemmas in `Examples/Classes`.**
   - `Cycles/Cycle` imports `Examples/Classes` for them, so a theory imports an example.
   - Fix: move `Occurrence.eq_mk`, `exists_linked_of_mem_endpoints`, `Linked.eq_of_linked`, `mem_of_closed`, `listMap`, `listMap_of_lt` and `isomorphic_of_instances` into `Interactions/`.
4. **Ground and Width import each other.**
   - `Ground/Basis` uses `holes` and `holes_eq_of_instances` from today's `ResourceOverlay` (lines 22 and 323). Both are facts about terms.
   - `Ground/ProbeShape` uses only `ResourceInteraction.linked_unique` from Width, and nothing imports it.
   - Fix: move the two term facts to `Terms/`, and move ProbeShape to `Width/Patterns/`, beside the finite shapes.
5. **Colourings.**
   - #679's `AtOne/Presentation` imports the observation module (today's QuantitativeZeta) for its sections Colourings (lines 576–783) and CoarseClasses (lines 788–1088). So Paper III's model depends on Paper IV's observation.
   - The two sections use weighted execution, its automorphisms, and one lemma just before them, `coloured_fibre_sum` (line 554), which rests on the fibre sum of `Analysis/`. They use none of the observation module's own definitions.
   - Fix: move `coloured_fibre_sum` and the two sections into a module of their own, `Lists/Execution/Weighted/Colourings`.
6. **The research record is used by the theory.** This item moves no declaration.
   - `ProbeSeries`, `LengthSum` and the observation module use six declarations from the modules that the theory map lists as a research record: `logSeries`, `logSeries_finite_iff`, `logSeries_lt_one`, `rational_threshold_ext`, `finite_offset_threshold` and `weighted_fibre_sum`.
   - So these modules go to `Analysis/` whole. The theory map's plan to keep them apart as a record changes accordingly.
   - Six used declarations do not show that the rest of these modules should stay as they are. The relocation moves the modules whole. Later, the useful mathematics is extracted and the rest is assessed on its own.

## 7. Automated checks

`.github/scripts/check_import_boundary.py` today checks only that each core module lies in one of seven folders and is reachable from the root. It does not check the order: 39 of today's imports go against the order of its own folder list, and CI does not see them.

The plan extends it to both libraries:
- **The graph of Section 5.** The script lists each folder's permitted edges. An import outside them fails CI, with the importing line named.
- **A complete inventory.** Every Lean file under a library's folder must lie in a listed folder and be reachable from the library's root. So no module drops silently out of the build.
- **Tests** in `test_check_import_boundary.py`, for both libraries. Its fixture `Composition/Hiding/Union` and the expected message change with the folders.

The graph check lands in the same pull request as each relocation. A rule is never on in CI before the modules it constrains are in place.

**The core cannot use Mathlib; this needs no new check.** The core's lakefile requires nothing, and CI builds the core on its own, so an import of Mathlib fails that build.

**Each relocation keeps the mathematics.** A successful build could still have lost a theorem that nothing uses. A definition could also keep its name and type and change its value: `def f (n : Nat) : Nat := n + 1` and `def f (n : Nat) : Nat := n + 2` have the same name and type. So each relocation pull request, and the pull request of small moves, compares the declarations before and after. A script lists every declaration of both libraries, with fingerprints of what must be kept (`.github/scripts/ListDeclarations.lean` and `compare_declarations.py`, from #684):

| Kind | Kept |
| --- | --- |
| Theorem | name and statement |
| Definition | name, type and defining value |
| Inductive type, structure | name, parameters, type, and each constructor with its type |
| Axiom | name and type |
| Instance | name, type, defining value, and its registration (class and priority) |

- Proofs of theorems are not compared: the aim is to keep the statements and the definitions that compute.
- Private names are compared without their module part, which changes with the path. Compiler-generated declarations are normalised the same way.
- The lists before and after must agree, and the pull request reports the comparison.
- The script stays in the repository for later restructurings.

## 8. The pull requests #673 and #674, and #659

**#674 includes #673.** Its modules go to three places:

| Kind | Modules | Place |
| --- | --- | --- |
| Counters in the core | CounterTuple, UnaryCounter, UnaryCounterIndexed, CounterCyclicWord | `Cycles/Counters/` (core) |
| General algebra | the formal series of matrices, log determinants, traces, the geometric response, rational prefixes | `Algebra/Matrix/` |
| Boundary elimination | elimination, response, the boundary's full abstraction for matrices, probes | `Algebra/Matrix/Boundary/` |
| Counter programmes | Counter* in today's Translation/ | `Lists/Cycles/Counters/` |

**Both were merged before the relocation,** on 2026-12-16, so that their files move with the rest. Each took main in and passed CI again before it was merged, and none of their declaration names clashes with #677 to #680.

**#659 stays a source.** Its programmes with groups are extracted in step 4 (Section 9).

## 9. After the move: the connections, and the retirements

**Step 4 connects the abstract theory to its models.** Each connection is an explicit deliverable:
- **I1. The list model is a contraction system.** An instance of #677's contraction systems for lists and unification, in `Lists/ConfigurationAlgebra/`. It builds on today's `Unifier` and `Matching`, which define the list model's contraction (pairs, matchings, contracting in stages).
- **I2. Series at 1 satisfy the rules of execution.** An instance of `ExecutionRules` for #679's series. It needs head symbols separate from the symbols inside terms, because the rules relabel the symbols of literals only.
- **I3. Prog carries types.** Prog with a chosen predicate on scalars is an instance of #680's structure. The instance lives in `Connections/`, which imports both theories, so neither theory imports the other.
- **One type of interactions.** Each package has its own type of interactions, `Interaction`, with its own `Interaction.Iso` and `Interaction.Solvable`, and `Lists/Translation` translates between them. Unifying them comes before the namespaces are merged (Section 3), and it retires the bridge (below).
- **One type for one programme.** Three Lean types present the same programme: `TranscendentalSyntax.Programme` (`Execution/Labelled/`), `Family` (`Lists/Families/`) and #679's `Programme` (`Lists/AtOne/`). Theory map I17.
- **#659's programmes with groups,** extracted.

**Two retirements need the owner's word, each on its own:**
- **The fuel branch** (`Terms/Unification/Fuel/`, 7 modules). Nothing outside it imports it. It can go to an archive tag. `ExecutableUnifier` then shrinks to the occurs check, the only part the certified unifier uses.
- **The bridge** (`Lists/Translation/`, 4 modules). It has 10 dependents: 9 in cyclic words and counters, and Lists/AtOne/Graded/Values (#817), which uses `Family.coeff_weightedExecution_eq_sum` of Lists/Translation/Execution, and which Lists/AtOne/Graded/ExponentialFormula imports. It goes once `CyclicWordExecution` is proved for one interaction type and that coefficient formula is restated for it.

**Step 5, renaming, needs the owner's word** for:
- one namespace for both packages, once there is one type of interactions (Section 3);
- the declarations, by the adopted vocabulary;
- programmes that carry their requirement in Lean. Lean's ContextEquivE and ContextEquivN keep their meaning, or the change is proved (#681, 7770072272).

## 10. The order of pull requests

1. **The papers onto main** (#683). Merged.
2. **#673, then #674** (Section 8). Both merged, each after taking main in and passing CI again.
3. **The small code moves** of Section 6, in one pull request with no statement changed. The declaration comparison of Section 7 confirms it. Merged as #684 (0f97b863): the 8551 declarations of the two libraries agree.
4. **The second package's name** (Section 3): folder, Lake package and module root. Only paths and import lines change. Merged as #685 (2eaa7e01): the 8551 declarations agree, with the same names.
5. **The core's relocation**, by the table. It also updates:
   - the root file;
   - the check and its tests (Section 7);
   - the paths in the docs;
   - the four ledgers, rebuilt;
   - Paper I's Lean links, regenerated with their pin moved.

   Merged as #686 (e7b834bb): the 8551 declarations agree. It departs from this step in one point, which it records: Paper I's Lean links stay pinned at 8438f77d, since no section of Paper I calls `\lean`, the table's only user, so the table changes nothing in the PDF.
6. **The second package's relocation**, in the same way. Merged as #687 (31bca60c): the 8551 declarations agree, also from main at 3c19cbaf to #687 across the four pull requests. Paper I's Lean links stay pinned, as in #686.
7. **Later, each reviewed on its own:** step 4, the restructuring of the mathematics, then step 5, the names and namespaces (Section 9).

Each relocation is one pull request. It is built and checked in full before review, and nothing else changes in it.

## 11. Files that name modules

The relocation pull requests update all of these. The lines are from the inventory.
- **Root files:** 83 of the 131 imports in `TranscendentalSyntax.lean`. All 75 in the second package's root change, since its module root is renamed.
- **Lean sources:** 473 import lines in 243 files.
- **The check:** `check_import_boundary.py`, lines 4–7 and 34–35, and its tests.
- **Docs:**
  - `README.md`;
  - `docs/reconstruction.md`, Section 7 among others, which the check cites;
  - `docs/results-map.md` (32 lines);
  - `docs/scope-audit.md` (11 lines);
  - `docs/theory-map.md` and `docs/vocabulary.md` (a few lines each). Both are on #682, not on main. The map's six mentions of moved modules change when #682 takes in the merged relocations. The vocabulary is an inventory dated 2026-12-16 and keeps its paths;
  - the second package's README.
- **Ledgers.** `ledger.py` reads both libraries. With the papers on main, CI checks the ledgers against the moved modules, so each relocation rebuilds them.
- **Paper I's `lean-links.tex`.** Its links are pinned at 8438f77d and stay valid until regenerated. It is regenerated with the pin moved. #686 leaves it pinned instead (Section 10): no section of Paper I calls `\lean`.
- **Unchanged:**
  - pinned records (Paper IV's `record/lean-declarations.md` at 603d9447, Paper III's `record/mechanisation.md` at 8438f77d);
  - the paper sections, which cite declaration names only;
  - the lakefiles, apart from the second package's name;
  - `CheckAxioms`, `CheckImports` and `ledger.py`.

## 12. Naming points for later

These do not block the move.
- **"Focus."** The vocabulary note keeps "category with a focus" as the name of the setting [F] (its Section 2) while its Section 5 dissolves "focus". The setting needs a name, and the folder already avoids the word.
- **The words used for folders.** `Width/Chains` and `Width/BinaryClauses` use the adopted words: "binary clause" for Paper IV's flows, and "the composite of a chain". `Width` is a folder name only. It does not make "width" the word for every count of variables.
- **Words the inventory found in many modules,** for step 5: resolvent (81 modules), instance (51), Resource (39), hiding (32), admissible (32), residual (24), complementary (22), support (20), Quantitative (20), probe (18, two senses), counter (10, three senses).
