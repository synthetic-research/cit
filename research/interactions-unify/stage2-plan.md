# One type of interactions, stage 2: restating the package's theory over the core's type

Step 4 of the placement plan (Section 9, "One type of interactions"). Stage 1 (branch
`step4/interactions`, module `Lists/Translation/Groupoids.lean`) proved that the two types of
interactions form equivalent groupoids. This note plans stage 2: restating, over the core's type,
everything that uses the package's type `Contraction.Interaction P A`, its isomorphisms or the
bridge. It stops before deleting anything. Deleting the package's type and the bridge (stage 3)
needs the owner's word.

Census at `origin/main` d26d58cd, with stage 1 on top. Paths are relative to
`transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/`. A background survey listed the
modules, and I checked the census with my own searches: imports, the names `isoSetoid`,
`Interaction P A` and `weightedExecution`, and the import edges. Labels: [Lean] is proved,
[checked] I read it in the code, [estimate] is my judgement, [to check] is an expectation not yet
tested.

## 1. The dictionary

Stage 1 gives, for every statement about a package interaction `Γ`, a statement about a core
interaction `δ` whose links match literals on `A` (`h : LinksMatch P.clause (· ∈ A) δ`, an object
of `SequenceInteraction P A`). The two statements are equivalent, by the lemma in the right-hand
column [Lean].

| package | core | by |
|---|---|---|
| `Γ : Contraction.Interaction P A` | `X : SequenceInteraction P A`, `δ = X.obj` | `sequenceEquivalence` |
| `Iso Γ Γ'` | `InstanceIso δ δ'` | `ofSequenceFullyFaithful`, `isoEquiv` |
| the group `Iso Γ Γ` | the group `InstanceIso δ δ` | `autMulEquiv`, `autMulEquivToSequence` |
| `Γ.Connected ∧ Γ.Solvable ∧ Γ.Closed` | `δ.Accepted P.clause (· ∈ A) .closed` | `accepted_iff_ofSequence` |
| `Γ.Connected` | `δ.instances ≠ [] ∧ ∀ n < δ.instances.length, δ.Reaches 0 n` | `connected_ofSequence_iff` |
| `Γ.Solvable` | `δ.Solvable P.clause` | `solvable_ofSequence_iff` |
| `Γ.Closed` | `δ.Complete P.clause (· ∈ A) .closed` | `closed_ofSequence_iff` |
| `Γ.residual`, for solvable `Γ` | `Configuration.mk (δ.resolvent P.clause)` | `residual_ofSequence` |
| `Γ.degree` | `(δ.instances.map P.degree).sum` | `degree_ofSequence` |
| `Γ.weight` | `(δ.instances.map P.weight).prod` | `weight_ofSequence` |
| `Γ.autCard` | `InstanceIso.autCard δ` | `autCard_ofSequence` |
| accepted classes of `isoSetoid P A` | `Execution P.clause (· ∈ A) .closed` | `executionEquiv`, `acceptedEquivalence` |
| `q.out.degree`, `.weight`, `.autCard`, `.residual` | `P.classDegree A κ`, `P.classWeight A κ`, `P.classAutCard A κ`, `Configuration.mk (Execution.resolvent … κ)` | `degree_executionEquiv`, `weight_executionEquiv`, `autCard_executionEquiv`, `residual_executionEquiv` |

The left column needs only the predicates on the instances and the links. So an accepted core
interaction satisfies `LinksMatch` by itself (`linksMatch_of_admissible`), and the accepted
objects need no separate hypothesis `h`.

## 2. Two findings that shape the plan

**The equivalence is downstream of the Families theorems it would transport** [checked]. The
bridge imports Families: `Translation/Interactions` imports `Families/Orbits`, and
`Translation/Execution` imports `Families/Correspondence`. So stage 1's equivalence is available
only in modules that import the bridge. The Families modules prove the base facts on the
package's type: Lemma 6.7 in Orbits, Theorem 6.4 in Correspondence and Lemma 9.2 in
Measurement. They cannot use the equivalence to restate themselves.

**Families cannot name the core's isomorphisms or classes** [checked]. In
`.github/scripts/check_import_boundary.py`, `Lists/Families` may import only
`Lists/ConfigurationAlgebra`, and through it `Algebra`, `core:Interactions` and `core:Terms`. So
Families can name the core's `Interaction`, `Solvable` and `resolvent`, but not:
- `InstanceIso`, which lives in `Lists/Execution/Weighted/Automorphisms`;
- the core's `Accepted`, `Complete` and `Execution`, which live in core `Execution/`.

Restating Families over the core's type needs one new edge, `Lists/Families → Lists/Execution/Weighted`.
That folder reaches `Analysis` and core folders only, so the edge makes no cycle [checked with
`package_reach`]. The edge must also be added to the README's layout and to the placement plan's
table of edges.

There are two routes.

- **Route T, transport.** Put the core-typed statements in new modules downstream of the bridge,
  and prove each from its package statement by the equivalence.
  - It is cheap: most statements are a few lines.
  - But the restated theory then rests on the package's type through its proofs. Stage 3 could
    delete nothing until those proofs are redone natively.
  - Meanwhile the theory would exist twice: in Families, and downstream of the bridge.
- **Route N, native.** Restate in place, in Families, and prove the base facts on the core's type
  (with the new edge):
  - Lemma 6.7, the orbit count, with `InstanceIso` as the stabiliser;
  - Lemma 9.2, the free action, from the core's rigidity.

  The equivalence then serves as the check. While both versions exist, one theorem per restated
  definition in `Translation/` states that the old and the new agree, each proved in a few lines
  by the dictionary. Stage 3 then deletes the package's type, the old definitions and the bridge,
  and nothing else changes.

**Recommendation: Route N** [estimate]. Route T ends where it starts: the package's type is still
needed. Route N is the unification the placement plan asks for, and the bridge's role shrinks to
the agreement theorems before it retires. Section 4 orders it into pull requests.

## 3. The modules

The reverse import closure of `Families/MatchingOn` has 22 modules at main, plus the root and
stage 1's `Translation/Groupoids`. I computed it from the import table that Lean read in the
import check, and it matches the survey. Sections 3.1 to 3.4 list all 23.

### 3.1 Where statements change (5 modules)

**`Lists/Families/Interaction.lean`** (246 lines; it defines the package's type)
- *Uses:* it defines `Interaction P A`, `Iso` (with `ext`, `refl`, `symm`, `trans` and its
  finiteness), the quantities, `autCard`, `isoSetoid` and `Family.weightedExecution`.
- *Restated:* `Family.weightedExecution` becomes a sum over the core's classes. It is the right
  side of the bridge's `Family.coeff_weightedExecution_eq_finsum`:
  ```
  PowerSeries.mk fun d => ∑ᶠ κ : Execution P.clause (· ∈ A) .closed,
    if P.classDegree A κ = d then
      (P.classWeight A κ / P.classAutCard A κ) • single (Configuration.mk (Execution.resolvent … κ)) 1
    else 0
  ```
  The statements of all its users stay as they are: Correspondence, the cycles and the counters
  name only `weightedExecution`.
- *Kept until stage 3:* the type, `Iso`, `isoSetoid` and the quantities.
- `Family` and its own definitions (`programme`, `item`, `occurrences`, `Linked`, `IsConnected`)
  do not depend on the type. In stage 3 they stay, and the type leaves the file.

**`Lists/Families/Orbits.lean`** (634 lines; Lemma 6.7, the main work)
- *The isomorphism lemmas:* `Iso.card_instances`, `degree_eq`, `weight_eq`, `connected_iff`,
  `mem_closedMatchings_iff`, `Iso.mem_closedMatchings`, `Iso.residual_eq`, `Iso.conj`,
  `Iso.autCard_eq` and `autCard_pos`.
  - On the core's side most exist: `InstanceIso.autCard_eq_of_isomorphic`,
    `InstanceIso.autCard_pos`, `InstanceIso.conj`, and the core's invariance lemmas
    (`Interactions/Invariance`: `solvable_iff`; `Execution/Invariance`: `complete_iff`,
    `accepted_iff`) [checked]. The invariance lemmas are stated for the core's own isomorphisms.
    They apply to an `InstanceIso` through `InstanceIso.toIso`, when the links join instances.
  - Degree and weight are new but short: an `InstanceIso` permutes the list of indices.
  - `Iso.ofMap` and `Iso.extend` (with 5 lemmas) have no counterpart. They exist only because
    the package's instances are a finite set of pairs. They go in stage 3.
- *The labelled interactions:* `Labelled I N` is already a list in all but name: `seq : Fin N → I`
  with links on occurrences `((σ t, t), j)`.
  - `toInteraction` becomes a core interaction: `⟨List.ofFn x.seq, the links read as pairs of
    occurrences ⟨t, j⟩⟩`.
  - `classOf` lands in `Execution P.clause (· ∈ A) .closed`.
  - `isoOfPerm` and `permOfIso` become one statement: a permutation `π` with `π • x = y` is the
    bijection of an `InstanceIso`. `InstanceIso.toEquiv` is itself a bijection of `Fin N`, so I
    expect this to be close to definitional [to check]. The risk is the orientation of links: the
    labelled links are ordered pairs, positive end first, while the core's `Linked` is symmetric.
    The bridge's `orientedLinks` handles the same point.
  - `card_stabilizer` becomes `Nat.card (stabilizer x) = InstanceIso.autCard (toCore x)`.
  - `classOf_eq_iff`, `card_fibre_mul_autCard`, `exists_labelled`, `iso_out`,
    `inv_factorial_smul_sequenceSum` and `exists_mem_labelledSet` are restated with the class
    quantities.
  - `finite_classes` is replaced by `Family.finite_classesOfDegree`, which the bridge already
    states on the core's classes.
  - `coeff_weightedExecution` (Lemma 6.7) keeps its statement.
- *Route T instead:* `card_stabilizer` would follow from the package version by
  `autMulEquivToSequence`, and `classOf` by `executionEquiv.symm`.
- *Estimate:* 400–700 changed lines; the largest single piece.

**`Lists/Families/Measurement.lean`** (265 lines; Definition 9.1, Lemma 9.2)
- *The free action* (`Interaction.mem_of_linked`, `Iso.apply_eq_of_linked`,
  `Iso.eq_refl_of_apply_eq`, `Iso.eq_of_apply_eq`, `autCard_le`): restated for
  `f : InstanceIso δ δ` with `δ` admissible.
  - The core already proves the free action for its own isomorphisms:
    `TranscendentalSyntax.Interaction.Iso.toFun_eq_self_of_fixes` (`Execution/Rigidity.lean`, for
    admissible `δ`) [checked]. With `InstanceIso.toIso` and `ofIso` it gives
    `InstanceIso.eq_refl_of_apply_eq` without the bridge. This also removes the duplicate that
    theory map I17 records ("Lean proves it twice").
  - `autCard_le` bounds `InstanceIso.autCard δ` by the number of positions with the index of `t`.
- `Family.weight_nonneg` (on `Interaction (P.sum Q) A`) becomes a statement on lists of indices.
- `coeff_measurement_programme` and `valueAtOne_measurement` become sums over
  `Execution (P.sum Q).clause (· ∈ A) .closed`, with the class quantities.
- *Documents:* these name `Contraction.Interaction.Iso.eq_refl_of_apply_eq` and
  `Contraction.Interaction.autCard_le`, and change with the names:
  - `tex/logic/ledger/results.md` lines 224–225 and 3557–3558, and `results.json`;
  - `tex/logic/record/mechanisation.md` line 12;
  - `tex/logic/sections/s2-interfaces.tex` line 196 and `s8-scope.tex` line 149 (status comments);
  - `docs/theory-map.md` line 616.
- *Estimate:* about 150 lines.

**`Lists/Families/StagedFamily.lean`** (149 lines; Definition 7.1, Theorem 7.2)
- `Family.StagedIndex P A`, a subtype of the quotient, becomes `Execution P.clause (· ∈ A) .closed`.
  The two are in bijection by `executionEquiv`.
- `Family.staged`:
  - `clause κ := Execution.resolvent … κ`. The execution fixes a representative resolvent, so the
    `Quotient.out` on variants may go [to check: `programme_staged` needs only the configuration];
  - `degree := classDegree`, `weight := classWeight / classAutCard`;
  - `one_le_degree` from acceptance, and `finite_degree := finite_classesOfDegree`.
- `Interaction.one_le_degree` and `mk_clause_staged` are restated.
- `programme_staged`, `weightedExecution_staged` and `weightedExecution_staged_sum` keep their
  statements: their proofs go through Theorem 6.4. The names in `tex/algebra/ledger/results.md`
  stay.
- The index type of the staged family changes, so Definition 7.1's ledger entry should say that
  the classes are the core's execution classes.
- *Estimate:* about 100 lines.

**`Lists/Families/StagingOnSets.lean`** (269 lines; Corollary 7.4)
- `residualsOfDegree` and `residuals`: `∃ δ`, accepted, of degree `d`, with
  `Configuration.mk (δ.resolvent P.clause) = C`. Or, the same over the classes `κ`.
- `mem_residualsOfDegree_iff` and `coeff_coeff_weightedExecution` are restated over the classes.
- `weight_pos` becomes a statement on lists of indices.
- In `staged_weight_pos`, `residuals(OfDegree)_staged(_sum)` and
  `residuals_withWeights_staged(_sum)`, the statements change only through `StagedIndex`.
- `residualsOfDegree_withWeights` and `residuals_withWeights` rebuild package interactions inside
  their proofs. They are redone on the core's side.
- *Estimate:* about 200 lines.

### 3.2 The bridge (4 modules)

- **`Lists/Translation/Occurrences.lean`**
  - *Uses:* no package type; it is core-typed already.
  - *Plan:* it stays. The native orbit count will need its comparisons of links that match
    literals (`LinksMatch.solvable_iff`, `isClosedOn_iff`, `residualOn_eq`), so in stage 3 it
    moves to Families rather than retiring [estimate].
- **`Lists/Translation/Interactions.lean`**
  - *Uses:* the bridge proper.
  - *Plan:* no restatement. Until stage 3 it proves the agreement theorems.
- **`Lists/Translation/Execution.lean`**
  - *Uses:* the class quantities and `executionEquiv`.
  - *Plan:* the class quantities are core-typed in their statements already, so they move to
    Families: `classDegree`, `classWeight`, `classAutCard`, `classDegree_mk`, `classWeight_mk`,
    `classAutCard_mk`, `instances_rep_mk`, `indices_eq_of_isomorphic` and
    `finite_classesOfDegree`.
  - `indices_eq_of_isomorphic` needs a native proof: an `InstanceIso` keeps indices, so it
    permutes the list of indices. `finite_classesOfDegree` is native once the orbit count is.
  - `executionEquiv` and its `_executionEquiv` lemmas stay as the bridge.
  - `coeff_weightedExecution_eq_finsum` becomes the unfolding of the new definition.
- **`Lists/Translation/Groupoids.lean`**
  - *Uses:* stage 1.
  - *Plan:* it stays with the bridge.

### 3.3 Dependents whose statements do not change (10 modules)

- **`Lists/Families/Correspondence.lean`** (Theorem 6.4, Corollary 6.5)
  - *What it states:* only `weightedExecution`.
  - *Change:* none; the proofs cite Lemma 6.7.
- **`Lists/Cycles/Execution.lean`**
  - *What it states:* the class quantities, `finite_classesOfDegree` and `weightedExecution`, all
    core-typed already.
  - *Change:* the proof of `coeff_weightedExecution_wordSum` uses `coeff_weightedExecution_eq_sum`,
    which becomes the new definition plus a finite sum. Imports move from `Translation/Execution`
    to the Families module of classes. This is the placement plan's condition for retiring the
    bridge: "`CyclicWordExecution` proved for one interaction type". This module was
    `Translation/CyclicWordExecution`.
- **`Lists/Cycles/Grading.lean`**
  - *What it states:* the same.
  - *Change:* the same.
- **`Lists/Cycles/Trace.lean`**
  - *What it states:* nothing that depends on the type; it depends only in a proof, through
    `valueAtOne_hide_wordSum`.
  - *Change:* none.
- **`Lists/Cycles/Counters/Trace.lean`, `Grading.lean`, `LogDet.lean`, `Gluing.lean` and
  `FullAbstraction.lean`**
  - *What they state:* `weightedExecution`, its augmentation, or `measurement`.
  - *Change:* none.
- **`Lists/Cycles/Counters/Contexts.lean`**
  - *What it states:* nothing that depends on the type; it uses the type only through its imports.
  - *Change:* none.

### 3.4 Modules that use the type only through their imports (4 modules)

`Lists/Families/Relabelling.lean`, `Components.lean`, `Copies.lean` and `ExponentialFormula.lean`
import `Families/Interaction` for `Family` alone. Nothing changes in them. In stage 3 they import
the part of the file that keeps `Family`.

Every other module of the package names the core's type or `InstanceIso`, or neither, and is
untouched. Among them are `Lists/Execution/*`, `Lists/AtOne/*`, `Lists/Observation/*` and
`Lists/Cycles/ReverseProbes/*`. Some declarations there share a name with one above but are
different declarations: `AtOne.executionEquiv`, `AtOne.Programme.classWeight`,
`QuantitativeZeta.classWeight`, and the `weightedExecution` of `EnrichedObject`.

## 4. Order and estimate (Route N)

1. **The edge and the classes in Families** (small) [estimate: about 250 lines moved, 50 new,
   half a session].
   - Add `Lists/Families → Lists/Execution/Weighted` to `PACKAGE_FOLDERS`, the README and the
     placement plan.
   - Move the class quantities and `finite_classesOfDegree` from `Translation/Execution` to a new
     Families module, with a native `indices_eq_of_isomorphic`. No statement changes, so the
     declaration comparison of the placement plan can confirm the move.
2. **The orbit count on the core's type, and `weightedExecution` over the classes** (the largest)
   [estimate: 500–800 changed lines, 1–2 sessions].
   - Orbits' labelled interactions as core interactions, and the stabiliser as `InstanceIso`.
   - Lemma 6.7 for the new definition.
   - Correspondence unchanged; Cycles' proofs adjusted.
   - The old definition stays, under a temporary name, with its agreement theorem in
     `Translation/Execution`. The main risk is the orientation of links: labelled links are
     ordered pairs, positive end first, while the core's `Linked` is symmetric.
3. **Measurement, StagedFamily and StagingOnSets restated** [estimate: about 450 lines, one
   session].
   - The free action from the core's rigidity.
   - `StagedIndex` as the execution classes.
   - The residuals over core interactions.
4. **Agreement theorems and documents** [estimate: about 150 lines plus documents, half a session].
   - One theorem per restated definition, old = new, in `Translation/`, by the dictionary of
     Section 1.
   - Update the README rows, `docs/placement-table.md` (lines 441, 494, 516–518), the ledgers and
     status comments listed under Measurement, and theory map I17 and Q17.

In all, about 1300–1700 changed lines in 3–5 sessions, each with its own CI run [estimate]. For
comparison, stage 1 was one module of about 580 lines.

**Stage 3, on the owner's word.** Delete `Contraction.Interaction` (with its `Iso`, `isoSetoid` and
quantities), the old `weightedExecution`, `Translation/Interactions`, `Translation/Execution`,
`Translation/Groupoids` and the agreement theorems. Move `Translation/Occurrences` into Families,
and retire the folder `Lists/Translation` and its edges. After step 2 nothing outside the bridge
uses the package's type, so stage 3 is deletions and one move.

## 5. Open points for the owner

- **The new edge** `Lists/Families → Lists/Execution/Weighted`. The alternative is to move
  `InstanceIso` into a folder that Families reaches. It cannot go into the core as it stands,
  because it uses Mathlib's `Equiv`. Theory map item 4 ("isomorphisms as bijections of Fin")
  would make it core.
- **The index type of the staged family**: the core's execution classes, in place of the subtype of
  the quotient.
- **Names.** The restated lemmas move from `Contraction.Interaction.Iso.*` to `InstanceIso.*`.
  Step 5 decides the namespaces, and the ledgers follow.
