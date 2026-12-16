# Placement table

Every Lean module and its proposed place, generated from the inventory of 2026-12-16 (main at 603d9447 plus #677 to #680 and #674), updated for the small code moves of #684. Paths are relative to the library root: `TranscendentalSyntax/` for the core (in `transcendental-syntax/` since 2026-12-16), and the second package's root, today `contraction/Contraction/` (`transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/` after #685). "#674" marks a module that only that pull request adds. Settings: [L] lists and substitution, [C] contraction systems, [X] models of the rules of execution, [F] the setting of #680's types, none for general mathematics. The plan is in `placement-plan.md`.

## Core library (TranscendentalSyntax)

### Audit (22)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Sources/Audit/Adjunction | Audit/Adjunction | [L] | model of the sources |  |
| Sources/Audit/ColourBracketing | Audit/ColourBracketing | [L] | model of the sources |  |
| Sources/Audit/Competition | Audit/Competition | [L] | model of the sources |  |
| Sources/Audit/Constellations | Audit/Constellations | [L] | model of the sources |  |
| Sources/Audit/Consumption | Audit/Consumption | [L] | model of the sources |  |
| Sources/Audit/Diagrams | Audit/Diagrams | [L] | model of the sources |  |
| Sources/Audit/DropOut | Audit/DropOut | [L] | model of the sources |  |
| Sources/Audit/DropOutCycles | Audit/DropOutCycles | [L] | model of the sources |  |
| Sources/Audit/DropOutUncoloured | Audit/DropOutUncoloured | [L] | model of the sources |  |
| Sources/Audit/Linking | Audit/Linking | [L] | model of the sources |  |
| Sources/Audit/Orthogonality | Audit/Orthogonality | [L] | model of the sources |  |
| Sources/PrintedRoots | Audit/PrintedRoots | [L] | model of the sources | the roots as printed; importers are the audit and the two modules below; imports Examples/Tools/Classes |
| Sources/Audit/RayLinking | Audit/RayLinking | [L] | model of the sources |  |
| Sources/RootsPresentation | Audit/RootsPresentation | [L] | model of the sources | a finding about the source (the printed test depends on the presentation); imports Examples/Tests/Presentations |
| Sources/RootsStaging | Audit/RootsStaging | [L] | model of the sources | a finding about the source (the printed test is not invariant under staging); imports Examples/Tools/Listing |
| Sources/Audit/Sharing | Audit/Sharing | [L] | model of the sources |  |
| Sources/Audit/SignedSelections | Audit/SignedSelections | [L] | model of the sources |  |
| Sources/Audit/Staging | Audit/Staging | [L] | model of the sources |  |
| Sources/Audit/Statements | Audit/Statements | [L] | model of the sources |  |
| Sources/Audit/TwoColours | Audit/TwoColours | [L] | model of the sources |  |
| Sources/Audit/WitnessSymmetry | Audit/WitnessSymmetry | [L] | model of the sources |  |
| Sources/Audit/Witnesses | Audit/Witnesses | [L] | model of the sources |  |

### Cycles (5)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Examples/Cycles | Cycles/Cycle | [L] | supporting | promoted: Cycles/Words and Cycles/ReverseProbes/Cycle use cycleAt and isomorphic_cycleAt; no longer imports Examples/Tools/Classes (#684) |
| Examples/Loop | Cycles/Loop | [L] | supporting | promoted: Loop.cycle and cycle_length are used by Cycles/Words, ReverseProbes/Cycle and ReverseProbes/Complete |
| Execution/CyclicWordStates | Cycles/States | [L] | supporting | cited in IV s5 |
| Execution/CyclicWordTruncation | Cycles/Truncation | [L] | supporting | cited in IV s5 |
| Execution/CyclicWord | Cycles/Words | [L] | supporting | cited in IV s5 (solvable_iff_local, accepted_iff_local) |

### Cycles/Counters (4)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Execution/CounterCyclicWord (#674) | Cycles/Counters/CyclicWord | [L] | supporting | imported by nothing |
| Terms/CounterTuple (#674) | Cycles/Counters/Tuple | [L] | supporting | term-level; placed with its only uses (cyclic words of counters) |
| Terms/UnaryCounter (#674) | Cycles/Counters/Unary | [L] | supporting | term-level |
| Terms/UnaryCounterIndexed (#674) | Cycles/Counters/UnaryIndexed | [L] | supporting | term-level |

### Cycles/ReverseProbes (8)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Execution/QuantitativeReverseComplete | Cycles/ReverseProbes/Complete | [L] | supporting |  |
| Execution/QuantitativeCycle | Cycles/ReverseProbes/Cycle | [L] | supporting | indexed cycles and rotation stabilisers |
| Execution/QuantitativeCycleLabels | Cycles/ReverseProbes/CycleLabels | [L] | supporting |  |
| Execution/QuantitativeReverse | Cycles/ReverseProbes/Reverse | [L] | supporting |  |
| Execution/QuantitativeReverseSound | Cycles/ReverseProbes/Sound | [L] | supporting |  |
| Execution/QuantitativeWordClasses | Cycles/ReverseProbes/WordClasses | [L] | supporting |  |
| Execution/QuantitativeWordRotation | Cycles/ReverseProbes/WordRotation | [L] | supporting |  |
| Execution/QuantitativeWords | Cycles/ReverseProbes/Words | [L] | supporting |  |

### Examples/Encodings (2)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Examples/ListEncoding | Examples/Encodings/ListEncoding | [L] | example |  |
| Examples/ListReading | Examples/Encodings/ListReading | [L] | example |  |

### Examples/Execution (2)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Examples/EnrichedLabels | Examples/Execution/EnrichedLabels | [L] | example | example of labelled execution |
| Examples/Instantiation | Examples/Execution/Instantiation | [L] | example | structural maximality ignores solvability |

### Examples/Staging (13)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Examples/ClosedCompetition | Examples/Staging/ClosedCompetition | [L] | example |  |
| Examples/ClosedConsumption | Examples/Staging/ClosedConsumption | [L] | example |  |
| Examples/ClosedDropOut | Examples/Staging/ClosedDropOut | [L] | example |  |
| Examples/Competition | Examples/Staging/Competition | [L] | example |  |
| Examples/Consumption | Examples/Staging/Consumption | [L] | example |  |
| Examples/DropOut | Examples/Staging/DropOut | [L] | example |  |
| Examples/Eligibility | Examples/Staging/Eligibility | [L] | example |  |
| Examples/Irredundance | Examples/Staging/Irredundance | [L] | example |  |
| Examples/OnlyRenames | Examples/Staging/OnlyRenames | [L] | example |  |
| Examples/StagingBySymbols | Examples/Staging/StagingBySymbols | [L] | example |  |
| Examples/Stranding | Examples/Staging/Stranding | [L] | example |  |
| Examples/WitnessSymmetry | Examples/Staging/WitnessSymmetry | [L] | example |  |
| Examples/WitnessSymmetryBySymbols | Examples/Staging/WitnessSymmetryBySymbols | [L] | example |  |

### Examples/Tests (2)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Examples/LocatedLinear | Examples/Tests/LocatedLinear | [L] | example | imports Sources/Tests/Trefoil |
| Examples/Presentations | Examples/Tests/Presentations | [L] | example | imports Sources/Tests/Orthogonality; used by Sources/Audit/RootsPresentation |

### Examples/Tools (3)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Examples/Classes | Examples/Tools/Classes | [L] | infrastructure | tool used by 11 modules; its general interaction lemmas went to Interactions/ (#684) |
| Examples/Listing | Examples/Tools/Listing | [L] | infrastructure | tool used by 13 modules; imports Staging and Sources/Tests/Orthogonality |
| Examples/Shapes | Examples/Tools/Shapes | [L] | infrastructure |  |

### Execution (12)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Execution/Agreement | stays | [L] | core |  |
| Execution/Completion | stays | [L] | core | theory map: completions as obligation sets (I14) |
| Execution/Covers | stays | [L] | core |  |
| Execution/Degree | stays | [L] | core |  |
| Execution/Execution | stays | [L] | core |  |
| Execution/Invariance | stays | [L] | core |  |
| Execution/Maximality | stays | [L] | core |  |
| Execution/Readings | stays | [L] | core |  |
| Execution/Reindexing | stays | [L] | core |  |
| Execution/Rigidity | stays | [L] | core |  |
| Execution/Stuck | stays | [L] | core |  |
| Execution/Trees | stays | [L] | core |  |

### Execution/Labelled (4)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Composition/Hiding/Embedding | Execution/Labelled/Embedding | [L] | core | no Staging import |
| Composition/Hiding/Enriched | Execution/Labelled/Enriched | [L] | core | the labelled-execution definitions; no Staging import |
| Composition/Hiding/Objects | Execution/Labelled/Objects | [L] | core | no Staging import |
| Composition/Hiding/Union | Execution/Labelled/Union | [L] | core | no Staging import |

### Ground (14)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Terms/GroundBasis | Ground/Basis | [L] | supporting | today Terms imports Interactions (Grounding); imports Terms/Size, no longer Width/Chains/Overlay (#684) |
| Execution/GroundClasses | Ground/Classes | [L] | supporting |  |
| Execution/GroundCongruence | Ground/Congruence | [L] | supporting | cited in IV s4 |
| Execution/GroundFlatRank | Ground/FlatRank | [L] | supporting | cited in IV s4; imported by nothing |
| Terms/GroundMaxima | Ground/Maxima | [L] | supporting | term-level (maximal variants); imported by Ground/PairBasis and Width/SplitScanner/OperandRank |
| Execution/GroundPairBasis | Ground/PairBasis | [L] | supporting | imported by 4 Lists/Observation modules and Width/SplitScanner/Rank |
| Execution/GroundProbe | Ground/Probe | [L] | supporting |  |
| Execution/GroundProbeAbstraction | Ground/ProbeAbstraction | [L] | supporting | full abstraction on the two-literal-plus-scalar fragment |
| Execution/GroundProbeContexts | Ground/ProbeContexts | [L] | supporting | cited in IV s4 (contextual_probe_full_abstraction) |
| Execution/GroundProbeMarker | Ground/ProbeMarker | [L] | supporting |  |
| Execution/GroundProbeScalars | Ground/ProbeScalars | [L] | supporting |  |
| Execution/GroundRelabel | Ground/Relabel | [L] | supporting | cited in IV s4; imported by Lists/AtOne/Relabelling |
| Execution/GroundSupport | Ground/Support | [L] | supporting | cited in IV s4 |
| Interactions/GroundWitness | Ground/Witness | [L] | supporting | today Interactions imports Execution (Completion) |

### Interactions (14)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Interactions/Connectivity | stays | [L] | core |  |
| Interactions/Grounding | stays | [L] | core | every importer is in Ground/ or Cycles/; could move to Ground/ |
| Interactions/Interaction | stays | [L] | core |  |
| Interactions/Invariance | stays | [L] | core |  |
| Interactions/Isomorphism | stays | [L] | core | theory map Q17: isomorphisms as bijections of Fin |
| Interactions/Literals | stays | [L] | core | Sign went to Interactions/Sign (#684) |
| Interactions/Occurrences | stays | [L] | core |  |
| Interactions/Renaming | stays | [L] | core |  |
| Interactions/Sign | stays | none | core | new in #684: Sign and flip, with no imports; the only core module that ExecutionRules imports |
| Interactions/Slots | stays | [L] | core |  |
| Interactions/Solvability | stays | [L] | core |  |
| Interactions/Transfer | stays | [L] | core |  |
| Interactions/VariableArguments | stays | [L] | core |  |
| Interactions/Variants | stays | [L] | core |  |

### Sources (4)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Sources/Correspondence | stays | [L] | model of the sources |  |
| Sources/ES2022 | stays | [L] | model of the sources |  |
| Sources/MLL | stays | [L] | model of the sources | imported by nothing |
| Sources/RankedTerms | stays | [L] | model of the sources |  |

### Sources/Tests (5)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Testing/Covers | Sources/Tests/Covers | [L] | model of the sources |  |
| Testing/Orthogonality | Sources/Tests/Orthogonality | [L] | model of the sources | imported by Examples/Tools/Listing and Examples/Tests/Presentations |
| Sources/Roots | Sources/Tests/Roots | [L] | model of the sources | ES2022's third test; imports only Tests/Orthogonality |
| Testing/Staging | Sources/Tests/Staging | [L] | model of the sources |  |
| Testing/Trefoil | Sources/Tests/Trefoil | [L] | model of the sources | theory map: trefoil is fidelity to the sources |

### Staging (20)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Composition/Associativity | Staging/Associativity | [L] | supporting |  |
| Composition/Blocks | Staging/Blocks | [L] | supporting |  |
| Composition/Classification | Staging/Classification | [L] | supporting |  |
| Composition/Completeness | Staging/Completeness | [L] | supporting |  |
| Composition/Conditions | Staging/Conditions | [L] | supporting |  |
| Composition/Contraction | Staging/Contraction | [L] | supporting |  |
| Composition/Counting | Staging/Counting | [L] | supporting |  |
| Composition/Expansion | Staging/Expansion | [L] | supporting |  |
| Composition/Fibres | Staging/Fibres | [L] | supporting | imported by Lists/Execution/Weighted/Frames |
| Composition/FiniteCase | Staging/FiniteCase | [L] | supporting |  |
| Composition/Injectivity | Staging/Injectivity | [L] | supporting |  |
| Composition/Instantiation | Staging/Instantiation | [L] | supporting |  |
| Composition/Locations | Staging/Locations | [L] | supporting |  |
| Composition/MaximalStaging | Staging/MaximalStaging | [L] | supporting |  |
| Composition/Reattachment | Staging/Reattachment | [L] | supporting |  |
| Composition/RenamingStages | Staging/RenamingStages | [L] | supporting |  |
| Composition/Rigidity | Staging/Rigidity | [L] | supporting |  |
| Composition/Staging | Staging/Staging | [L] | supporting | module name Staging.Staging after the move |
| Composition/StagingBySymbols | Staging/StagingBySymbols | [L] | supporting |  |
| Composition/Surjection | Staging/Surjection | [L] | supporting |  |

### Staging/Labelled (6)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Composition/Hiding/Adequacy | Staging/Labelled/Adequacy | [L] | core | imports Staging (Contraction, Surjection, Blocks, Expansion) |
| Composition/Hiding/Algebra | Staging/Labelled/Algebra | [L] | core | above Adequacy |
| Composition/Hiding/Coherence | Staging/Labelled/Coherence | [L] | core | imported by Lists/AtOne/Staging and Lists/Execution/Symmetric/Selection |
| Composition/Hiding/Fibres | Staging/Labelled/Fibres | [L] | core | imports Staging/Fibres |
| Composition/Hiding/PreExecution | Staging/Labelled/PreExecution | [L] | core | above Adequacy |
| Composition/Hiding/Rigidity | Staging/Labelled/Rigidity | [L] | core | imports Staging/Conditions |

### Terms (3)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Terms/Lists | stays | [L] | core |  |
| Terms/Size | stays | [L] | core | new in #684: holes and nodes of a term, from today's ResourceOverlay; imported by Ground/Basis, Width/Chains/Overlay and Width/Chains/ProtectedFork |
| Terms/Term | stays | [L] | core |  |

### Terms/Unification (12)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Terms/ExecutableUnifier | Terms/Unification/ExecutableUnifier | [L] | infrastructure | internal: RecursiveUnification uses only its occurs check (absentB, absentB_iff); its fuelled solver (solveFuel, findMGU) serves only the fuel branch; split before retiring |
| Terms/FiniteUnification | Terms/Unification/FiniteUnification | [L] | infrastructure | certified unifier: used outside Terms |
| Terms/UnificationObstructions | Terms/Unification/Obstructions | [L] | infrastructure | certified unifier: used outside Terms |
| Terms/PrincipalRenaming | Terms/Unification/PrincipalRenaming | [L] | infrastructure | certified unifier: used outside Terms |
| Terms/PrincipalUnifier | Terms/Unification/PrincipalUnifier | [L] | infrastructure | certified unifier: used outside Terms |
| Terms/UnificationProgress | Terms/Unification/Progress | [L] | infrastructure | internal |
| Terms/RecursiveUnification | Terms/Unification/RecursiveUnification | [L] | infrastructure | internal |
| Terms/StagedUnification | Terms/Unification/StagedUnification | [L] | infrastructure | certified unifier: used outside Terms |
| Terms/UnificationTermination | Terms/Unification/Termination | [L] | infrastructure | internal; also imported by the fuel branch (Induction) |
| Terms/TotalExecutableUnifier | Terms/Unification/TotalExecutableUnifier | [L] | infrastructure | certified unifier entry point (solve), no fuel |
| Terms/TotalUnification | Terms/Unification/TotalUnification | [L] | infrastructure | certified unifier: the Result type |
| Terms/UnificationWeight | Terms/Unification/Weight | [L] | infrastructure | internal |

### Terms/Unification/Fuel (7)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Terms/UnificationDecision | Terms/Unification/Fuel/Decision | [L] | retire |  |
| Terms/UnificationFuel | Terms/Unification/Fuel/Fuel | [L] | retire |  |
| Terms/UnificationFuelLifting | Terms/Unification/Fuel/FuelLifting | [L] | retire |  |
| Terms/UnificationFuelStability | Terms/Unification/Fuel/FuelStability | [L] | retire |  |
| Terms/UnificationFuelThreshold | Terms/Unification/Fuel/FuelThreshold | [L] | retire |  |
| Terms/UnificationInduction | Terms/Unification/Fuel/Induction | [L] | retire | only importer is UnificationFuel |
| Terms/UnificationStableStatus | Terms/Unification/Fuel/StableStatus | [L] | retire | top of the branch; imported by nothing |

### Width/BinaryClauses (6)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Execution/DirectedChain | Width/BinaryClauses/DirectedChain | [L] | supporting | only importer is Width/BinaryClauses/Interaction; general graph lemma, could stay in Execution |
| Execution/ResourceExecution | Width/BinaryClauses/Execution | [L] | core | cited in IV s2 |
| Execution/ResourceInteraction | Width/BinaryClauses/Interaction | [L] | core |  |
| Execution/ResourcePathReading | Width/BinaryClauses/PathReading | [L] | core |  |
| Execution/ResourceResidual | Width/BinaryClauses/Residual | [L] | core |  |
| Execution/ResourceSize | Width/BinaryClauses/Size | [L] | core | cited in IV s3 |

### Width/Chains (9)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Terms/ResourceClosure | Width/Chains/Closure | [L] | core | cited in IV s2 |
| Terms/ResourceHeight | Width/Chains/Height | [L] | core |  |
| Terms/ResourceOverlay | Width/Chains/Overlay | [L] | core | the CR1 inequality; its sizes of terms went to Terms/Size (#684) |
| Terms/ResourcePath | Width/Chains/Path | [L] | core |  |
| Terms/ResourcePathClosure | Width/Chains/PathClosure | [L] | core | cited in IV s2, s3 |
| Terms/ProtectedFork | Width/Chains/ProtectedFork | [L] | core |  |
| Terms/ProtectedPruning | Width/Chains/ProtectedPruning | [L] | core | cited in IV s3 |
| Terms/ProtectedSize | Width/Chains/ProtectedSize | [L] | core | cited in IV s3 |
| Terms/ResourceSharpness | Width/Chains/Sharpness | [L] | core | cited in IV s3 |

### Width/Patterns (5)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Terms/ResourceAlphabet | Width/Patterns/Alphabet | [L] | core | imports Ground/Basis |
| Terms/ResourceFinitePatterns | Width/Patterns/FinitePatterns | [L] | core | today Terms imports Execution (ResourceSize) |
| Execution/ResourceFiniteShape | Width/Patterns/FiniteShape | [L] | core |  |
| Execution/ResourceFiniteSupport | Width/Patterns/FiniteSupport | [L] | core | cited in IV s4; imports Ground/Congruence |
| Execution/GroundProbeShape | Width/Patterns/ProbeShape | [L] | supporting | imports Width/BinaryClauses/Interaction; imported by nothing |

### Width/Scanner (13)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Execution/ResourceScannerAccepted | Width/Scanner/Accepted | [L] | core |  |
| Execution/ResourceScannerChain | Width/Scanner/Chain | [L] | core |  |
| Execution/ResourceScannerConservation | Width/Scanner/Conservation | [L] | core | imported by nothing |
| Execution/ResourceScannerExecution | Width/Scanner/Execution | [L] | core | cited in IV s3 |
| Execution/ResourceScannerGuards | Width/Scanner/Guards | [L] | core |  |
| Execution/ResourceScannerObservational | Width/Scanner/Observational | [L] | core |  |
| Execution/ResourceScannerPrincipal | Width/Scanner/Principal | [L] | core | cited in IV s4 |
| Execution/ResourceRepresentation | Width/Scanner/Representation | [L] | core | general template lemma, read on the scanner |
| Execution/ResourceScanner | Width/Scanner/Scanner | [L] | core |  |
| Execution/ResourceScannerSize | Width/Scanner/Size | [L] | core |  |
| Execution/ResourceTraversal | Width/Scanner/Traversal | [L] | core |  |
| Execution/ResourceScannerUnique | Width/Scanner/Unique | [L] | core |  |
| Execution/ResourceScannerWord | Width/Scanner/Word | [L] | core |  |

### Width/SplitScanner (11)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Execution/ResourceSplitClasses | Width/SplitScanner/Classes | [L] | core | imports Ground/Classes |
| Execution/ResourceSplitComposition | Width/SplitScanner/Composition | [L] | core | cited in IV s4; imports Ground/Congruence |
| Execution/ResourceSplitFull | Width/SplitScanner/Full | [L] | core | imported by nothing |
| Execution/ResourceSplitIntrinsic | Width/SplitScanner/Intrinsic | [L] | core | imported by nothing |
| Execution/ResourceSplitOperandRank | Width/SplitScanner/OperandRank | [L] | core | imports Ground/Maxima |
| Execution/ResourceSplitPotential | Width/SplitScanner/Potential | [L] | core |  |
| Execution/ResourceSplitRank | Width/SplitScanner/Rank | [L] | core | cited in IV s4; imports Ground/PairBasis |
| Execution/ResourceSplitRead | Width/SplitScanner/Read | [L] | core | generic word/interaction bridge for two-literal programmes; could sit in Width/BinaryClauses if freed from ScannerSplit |
| Execution/ResourceSplitScalar | Width/SplitScanner/Scalar | [L] | core | imported by Lists/Observation/ScannerTransport |
| Execution/ResourceScannerSplit | Width/SplitScanner/Scanner | [L] | core | cited in IV s3 |
| Execution/ResourceSplitWitness | Width/SplitScanner/Witness | [L] | core |  |

## Second package (today contraction)

### Algebra (2)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Exponential | Algebra/Exponential | none | infrastructure | no core import; used by Systems/MultiplicityOperators and Lists/Algebra/Operator |
| Algebra/PowerSeries | Algebra/PowerSeries | none | infrastructure | new in #684: the exponential and logarithm of power series over any commutative Q-algebra, from today's Series; no core import; used by ContractionSystems/MultiplicityOperators and by Expectation, Copies and Correspondence of Lists/ |

### Algebra/Matrix (14)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Matrix/ControlTrace (#674) | Algebra/Matrix/ControlTrace | none | infrastructure |  |
| Matrix/DegreeCharge (#674) | Algebra/Matrix/DegreeCharge | none | infrastructure |  |
| Matrix/FirstVariation (#674) | Algebra/Matrix/FirstVariation | none | infrastructure |  |
| Matrix/FormalGeometric (#674) | Algebra/Matrix/FormalGeometric | none | infrastructure |  |
| Matrix/FormalHarmonic (#674) | Algebra/Matrix/FormalHarmonic | none | infrastructure |  |
| Matrix/FormalLogDet (#674) | Algebra/Matrix/FormalLogDet | none | infrastructure |  |
| Matrix/HarmonicTrace | Algebra/Matrix/HarmonicTrace | none | infrastructure |  |
| Matrix/IndexedTrace | Algebra/Matrix/IndexedTrace | none | infrastructure |  |
| Matrix/LogLeadingCoefficient (#674) | Algebra/Matrix/LogLeadingCoefficient | none | infrastructure |  |
| Matrix/PolynomialResponse (#674) | Algebra/Matrix/PolynomialResponse | none | infrastructure |  |
| Matrix/RationalPrefix (#674) | Algebra/Matrix/RationalPrefix | none | infrastructure |  |
| Matrix/SeriesEquiv (#674) | Algebra/Matrix/SeriesEquiv | none | infrastructure |  |
| Matrix/SeriesGeometric (#674) | Algebra/Matrix/SeriesGeometric | none | infrastructure |  |
| Matrix/TraceDerivative (#674) | Algebra/Matrix/TraceDerivative | none | infrastructure |  |

### Algebra/Matrix/Boundary (10)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Matrix/BlockFullAbstraction (#674) | Algebra/Matrix/Boundary/BlockFullAbstraction | none | infrastructure |  |
| Matrix/ChargeProbe (#674) | Algebra/Matrix/Boundary/ChargeProbe | none | infrastructure |  |
| Matrix/BoundaryContext (#674) | Algebra/Matrix/Boundary/Context | none | infrastructure |  |
| Matrix/EdgeProbe (#674) | Algebra/Matrix/Boundary/EdgeProbe | none | infrastructure |  |
| Matrix/BoundaryElimination (#674) | Algebra/Matrix/Boundary/Elimination | none | infrastructure |  |
| Matrix/FiniteBoundary (#674) | Algebra/Matrix/Boundary/Finite | none | infrastructure |  |
| Matrix/FiniteChargeProbe (#674) | Algebra/Matrix/Boundary/FiniteChargeProbe | none | infrastructure |  |
| Matrix/BoundaryFullAbstraction (#674) | Algebra/Matrix/Boundary/FullAbstraction | none | infrastructure |  |
| Matrix/BoundaryHarmonic (#674) | Algebra/Matrix/Boundary/Harmonic | none | infrastructure |  |
| Matrix/BoundaryResponse (#674) | Algebra/Matrix/Boundary/Response | none | infrastructure |  |

### Analysis (3)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| QuantitativeFibreSum | Analysis/FibreSum | none | infrastructure | theory map: research record (duplicate fibre sum); but weighted_fibre_sum is used by Lists/Cycles/ReverseProbes/LengthSum and Lists/Observation/Zeta |
| QuantitativeLogSeries | Analysis/LogSeries | none | infrastructure | theory map: research record; but logSeries, logSeries_finite_iff and logSeries_lt_one are used by ProbeSeries and Observation/Focus |
| QuantitativeTomography | Analysis/Tomography | none | infrastructure | theory map: research record; but rational_threshold_ext and finite_offset_threshold are used by ProbeSeries |

### ContractionSystems (6)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Algebra/Classes | ContractionSystems/Classes | [C] | core |  |
| Algebra/ContractionSystem | ContractionSystems/ContractionSystem | [C] | core | no import of the core or the list model |
| Algebra/ExactConditions | ContractionSystems/ExactConditions | [C] | core |  |
| Algebra/ModuleLaw | ContractionSystems/ModuleLaw | [C] | core | imported by nothing |
| Algebra/MultiplicityOperators | ContractionSystems/MultiplicityOperators | [C] | core | imports Algebra/PowerSeries (for seriesExp, seriesLog) and Algebra/Exponential; reaches no core module (#684) |
| Algebra/SelectedContractions | ContractionSystems/SelectedContractions | [C] | core |  |

### ExecutionRules (5)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Logic/Prog/Category | ExecutionRules/Category | [X] | core |  |
| Logic/Prog/Duality | ExecutionRules/Duality | [X] | core |  |
| Logic/Prog/Monoidal | ExecutionRules/Monoidal | [X] | core |  |
| Logic/Prog/Rules | ExecutionRules/Rules | [X] | core | imports only Interactions/Sign from the core (#684) |
| Logic/Prog/Scalars | ExecutionRules/Scalars | [X] | core |  |

### Lists/AtOne (9)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Logic/AtOne/Completeness | Lists/AtOne/Completeness | [L] | core |  |
| Logic/AtOne/Identity | Lists/AtOne/Identity | [L] | core |  |
| Logic/AtOne/Parts | Lists/AtOne/Parts | [L] | core |  |
| Logic/AtOne/Presentation | Lists/AtOne/Presentation | [L] | core | imports Lists/Execution/Weighted/Colourings for its colourings, no longer Lists/Observation/Zeta (#684) |
| Logic/AtOne/Relabelling | Lists/AtOne/Relabelling | [L] | core | imports Ground/Relabel |
| Logic/AtOne/Scalars | Lists/AtOne/Scalars | [L] | core |  |
| Logic/AtOne/Series | Lists/AtOne/Series | [L] | core | a third Lean type for the programme (theory map I17) |
| Logic/AtOne/Staging | Lists/AtOne/Staging | [L] | core |  |
| Logic/AtOne/Support | Lists/AtOne/Support | [L] | core |  |

### Lists/ConfigurationAlgebra (8)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Algebra | Lists/ConfigurationAlgebra/Algebra | [L] | core |  |
| Configuration | Lists/ConfigurationAlgebra/Configuration | [L] | core |  |
| Expectation | Lists/ConfigurationAlgebra/Expectation | [L] | core |  |
| Matching | Lists/ConfigurationAlgebra/Matching | [L] | core |  |
| Operator | Lists/ConfigurationAlgebra/Operator | [L] | core |  |
| Series | Lists/ConfigurationAlgebra/Series | [L] | core | its setting-free first half (seriesExp, seriesLog) went to Algebra/PowerSeries (#684) |
| Staging | Lists/ConfigurationAlgebra/Staging | [L] | core |  |
| Unifier | Lists/ConfigurationAlgebra/Unifier | [L] | core | tidy unifiers (III Fact, Lean twice: I16/I17 duplicates) |

### Lists/Cycles (5)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Translation/CyclicWordExecution | Lists/Cycles/Execution | [L] | supporting | cited in IV s5; imports the bridge (Lists/Translation/Execution) |
| Translation/CyclicWordGrading (#674) | Lists/Cycles/Grading | [L] | supporting |  |
| Translation/CyclicWordMultiplicity | Lists/Cycles/Multiplicity | [L] | supporting | cited in IV s5; imports only the core |
| Translation/CyclicWordTrace | Lists/Cycles/Trace | [L] | supporting | cited in IV s5 |
| Translation/CyclicWord | Lists/Cycles/Words | [L] | supporting | cited in IV s5 |

### Lists/Cycles/Counters (6)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Translation/CounterContexts (#674) | Lists/Cycles/Counters/Contexts | [L] | supporting |  |
| Translation/CounterFullAbstraction (#674) | Lists/Cycles/Counters/FullAbstraction | [L] | supporting | imported by nothing |
| Translation/CounterGluing (#674) | Lists/Cycles/Counters/Gluing | [L] | supporting |  |
| Translation/CounterCyclicWordGrading (#674) | Lists/Cycles/Counters/Grading | [L] | supporting |  |
| Translation/CounterLogDet (#674) | Lists/Cycles/Counters/LogDet | [L] | supporting |  |
| Translation/CounterCyclicWordTrace (#674) | Lists/Cycles/Counters/Trace | [L] | supporting |  |

### Lists/Cycles/ReverseProbes (4)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| QuantitativeCycle | Lists/Cycles/ReverseProbes/Cycle | [L] | supporting | cited in IV s4 (groupoidWeight_cycle) |
| QuantitativeLengthSum | Lists/Cycles/ReverseProbes/LengthSum | [L] | supporting |  |
| QuantitativeProbeSeries | Lists/Cycles/ReverseProbes/ProbeSeries | [L] | supporting | imported by the three Observation modules |
| QuantitativeWordOrbits | Lists/Cycles/ReverseProbes/WordOrbits | [L] | supporting |  |

### Lists/Execution/Symmetric (4)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| SymmetricHiding/Adequacy | Lists/Execution/Symmetric/Adequacy | [L] | core |  |
| SymmetricHiding/Decomposition | Lists/Execution/Symmetric/Decomposition | [L] | core | imported by nothing |
| SymmetricHiding/Isomorphisms | Lists/Execution/Symmetric/Isomorphisms | [L] | core |  |
| SymmetricHiding/Selection | Lists/Execution/Symmetric/Selection | [L] | core | imported by nothing |

### Lists/Execution/Weighted (5)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| WeightedHiding/Adequacy | Lists/Execution/Weighted/Adequacy | [L] | core |  |
| Translation/Automorphisms | Lists/Execution/Weighted/Automorphisms | [L] | core | not a bridge: automorphisms of the core's interactions; Weighted/Frames and Weighted/Weights need it, so it cannot retire with the bridge |
| WeightedHiding/Colourings | Lists/Execution/Weighted/Colourings | [L] | core | new in #684: coloured_fibre_sum and the sections Colourings and CoarseClasses of today's QuantitativeZeta; imported by Lists/AtOne/Presentation and Lists/Observation/Zeta |
| WeightedHiding/Frames | Lists/Execution/Weighted/Frames | [L] | core |  |
| WeightedHiding/Weights | Lists/Execution/Weighted/Weights | [L] | core |  |

### Lists/Families (11)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Components | Lists/Families/Components | [L] | core |  |
| Copies | Lists/Families/Copies | [L] | core |  |
| Correspondence | Lists/Families/Correspondence | [L] | core |  |
| ExponentialFormula | Lists/Families/ExponentialFormula | [L] | core |  |
| Interaction | Lists/Families/Interaction | [L] | core | the package's second interaction type (theory map I17) |
| MatchingOn | Lists/Families/MatchingOn | [L] | core |  |
| Measurement | Lists/Families/Measurement | [L] | core | interaction measurement and the free action |
| Orbits | Lists/Families/Orbits | [L] | core |  |
| Relabelling | Lists/Families/Relabelling | [L] | core |  |
| StagedFamily | Lists/Families/StagedFamily | [L] | core |  |
| StagingOnSets | Lists/Families/StagingOnSets | [L] | core | imported by nothing |

### Lists/Observation (5)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| QuantitativeZeta/Focus | Lists/Observation/Focus | [L] | supporting | normal forms at three foci (finite_focus_all_iff, goi_focus_iff, unit_focus_all_iff); cited in IV s1, s4 |
| QuantitativeZeta/NormalForms | Lists/Observation/NormalForms | [L] | supporting | cited in IV s4 |
| QuantitativeZeta/ScannerObservation | Lists/Observation/ScannerObservation | [L] | supporting | cited in IV s4; imported by nothing |
| QuantitativeZeta/ScannerTransport | Lists/Observation/ScannerTransport | [L] | supporting | cited in IV s4; imports Lists/Execution/Weighted/Adequacy |
| QuantitativeZeta | Lists/Observation/Zeta | [L] | supporting | 1204 lines; cited in IV s4; its Colourings and CoarseClasses sections went to Lists/Execution/Weighted/Colourings (#684) |

### Lists/Translation (3)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Translation/Execution | Lists/Translation/Execution | [L] | retire | executionEquiv; imported by Lists/Cycles/Execution |
| Translation/Interactions | Lists/Translation/Interactions | [L] | retire | ofSequence, residual_ofSequence |
| Translation/Occurrences | Lists/Translation/Occurrences | [L] | retire |  |

### Types (9)

| Module today | Proposed | Setting | Role | Notes |
| --- | --- | --- | --- | --- |
| Logic/Closing | Types/Closing | [F] | core |  |
| Logic/Currying | Types/Currying | [F] | core |  |
| Logic/Duals | Types/Duals | [F] | core |  |
| Logic/Intervals | Types/Intervals | [F] | core |  |
| Logic/Par | Types/Par | [F] | core |  |
| Logic/Polars | Types/Polars | [F] | core |  |
| Logic/Scalars | Types/Scalars | [F] | core |  |
| Logic/Tensor | Types/Tensor | [F] | core |  |
| Logic/Types | Types/Types | [F] | core |  |
