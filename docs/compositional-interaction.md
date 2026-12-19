# A guide to compositional interaction

Two programmes can have exactly the same input–output relation and disagree on a test. Two programmes can also have different symmetry groups and agree on every test of a given kind. What determines the difference?

This guide follows the question from the weight of one loop to the recognition of proofs. The numbered references are to the four working drafts of [*A Theory of Compositional Interaction*](../README.md#manuscripts-and-sources) by Rin Arakaki. Links to individual results identify the exact source revision. Links to Lean identify particular formal statements.

## One relation, two verdicts

Write $a^-(t)$ for an input and $b^+(t)$ for an output. A clause such as $[a^-(y),b^+(y)]$ passes its input through unchanged because both positions carry the same variable $y$. Each copy of a clause gets fresh variables. A link joins opposite signs on the same symbol and equates their arguments. The equations of all the links must have a common solution.

Consider two programmes and a test, with $a$ and $b$ distinct and $c$ a constant.

$$
\begin{aligned}
u &= [a^-(y),b^+(y)],\\
v &= u+[a^-(c),b^+(c)],\\
x &= \tfrac34[a^+(c),b^-(c)].
\end{aligned}
$$

A *ground* term has no variables. On ground terms both programmes realise exactly the pairs $(t,t)$. At $(c,c)$ the sum of the weights of matching clauses is one for $u$ and two for $v$.

Execute on $a,b$ under **completeness**, which requires every literal on these symbols to be linked. Each connected interaction is an alternating cycle of forward and return steps. All arguments in the cycle become $c$, and the residual is the empty list $[\,]$.

For $m$ matching forward clauses of weight one, there are $m^n$ words of length $n$ describing the choices around a cycle with a marked start. A word with $d$ rotational symmetries occurs in an orbit of size $n/d$. Thus dividing the sum over words by $n$ gives each orbit the weight $1/d$ times the weight of its steps. This is the weighted version of [groupoid cardinality as described by Baez, Hoffnung and Walker](https://arxiv.org/pdf/0908.4305#page=9).

$$
x\circ u=\left(\sum_{n\ge1}\frac{(3/4)^n}{n}\right)[\,]=(\log 4)[\,],
\qquad
x\circ v=\left(\sum_{n\ge1}\frac{(3/2)^n}{n}\right)[\,]=\infty[\,].
$$

A [**focus**](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s3-observation.tex#L72-L101) is a predicate on outcomes. The verdicts depend on it.

| Focus | Passing outcome | Does this test separate the programmes? |
| --- | --- | --- |
| Finiteness | Finite total weight | Yes |
| Geometry of interaction | Positive finite weight at the empty list | Yes |
| Unit total weight | Total weight one | No, both fail |
| Exact | The empty list alone, with weight one | No, both fail |
| Support | The empty list alone, with any positive weight, including infinity | No, both pass |

For the exact focus, change the return weight to $1/2$ and add the clause $(1-\log 2)[\,]$ to the test. The first outcome becomes $[\,]$ and the second still diverges. For the support focus, **no test at all** separates the two programmes. That last claim uses the characterisation of all tests in IV, Theorem 4.12, in the setting with infinitely many symbols.

[IV, Example 1.1](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s1-cost.tex#L48-L104) · [Changing the focus](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s1-cost.tex#L177-L198) · [IV, Proposition 4.4](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s4-focus.tex#L276-L315) · [IV, Theorem 4.12](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s4-focus.tex#L806-L844) · [Lean proof of the threshold for a ground return clause](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Lists/Cycles/ReverseProbes/ProbeSeries.lean#L197-L221)

## Execution in stages

Suppose we run a programme $X$ on a set of symbols $A$, add another programme $W$, then run the result on $B$. Keeping only the unlinked expressions can lose the reason a position was eligible for a link, the requirement that it find a partner, or the symmetries of the run that produced it.

In the enriched programme, a label records a position’s original expression even as its value changes under substitution. Obligations specify which labels require a link. Interactions and their isomorphisms form a groupoid. If no obligation of $W$ is a literal on $A$, then

$$
(X_A+W)_B\simeq (X+W)_{A\cup B}.
$$

**Expansion** replaces each intermediate clause by the interaction that produced it. **Collapse** cuts a direct interaction into its first-stage components. These operations undo each other up to renaming. They preserve residuals up to isomorphism, weights and degrees. In particular, corresponding interactions have isomorphic automorphism groups.

In a programme each label is among the obligations, so complementary labels require each other. Now fix the requirement independently of the programme. A link with neither endpoint required is *free*. On a symbol selected twice, a free link can be formed in either stage. With $r$ such links the total symmetry-weighted contribution of the underlying run is multiplied by $2^r$. Symmetries can identify some choices, so counting isomorphism classes alone can give a different answer.

Keeping the choices as marks gives a law without a condition on the overlap. For fixed obligations $O$, let $m$ count the available stages for each symbol. Execution is represented by a polynomial functor over groupoids, with

$$
P_{m',O}\circ P_{m,O}\simeq P_{m+m',O}.
$$

The shapes are interactions and the input places are their clause instances. Substitution fills each place with another interaction. The draft identifies expansion with this substitution, using [Gambino and Kock’s calculus of polynomials](https://arxiv.org/pdf/0906.4931) and [Kock’s treatment of symmetries](https://arxiv.org/pdf/1210.0828).

[I, Theorems 4.18](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L844-L889), [4.23](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L1093-L1155) and [4.33](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L1796-L1842) · [Counting and exactness](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L1910-L2002) · [I, Theorems 5.11](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s5-polynomial.tex#L458-L483) and [5.15](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s5-polynomial.tex#L621-L660) · [Lean equivalence on classes for the restricted presentation](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Lists/Execution/Symmetric/Selection.lean#L114-L144) and [its scope](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L1221-L1234)

### When repetition matters

The [four contraction axioms](#contraction-and-typed-matchings) give a staging law that makes no reference to terms. A selection specifies the allowed pairs, the marks available to each pair and the positions that must be linked. In two stages a mark records which stage made a link. Expansion and collapse give an equivalence of interaction groupoids between the two stages and one stage with the composite selection. The unmarked programme law above is a special case.

When can we forget the difference between selecting a symbol once and selecting it twice? Fix a set of allowed types and a requirement. For the linear expectation operators over a field of characteristic zero, assume C1, C2 and C4 and **realisation**. This last condition provides a one-position witness for each type and a two-position witness with nonzero contraction for each complementary pair. Then there are exactly three cases.

- If some complementary pair on the symbol has neither endpoint required, every multiplicity gives a different operator. The two-position witness can contract at any stage that selects the symbol.
- If every such pair has a required endpoint and some type on the symbol is required, all positive multiplicities act alike. A required position cannot survive the first selection.
- If the symbol has neither a complementary pair nor a required type, its operator is the identity.

These distinctions concern equality of operators on **all** series over the chosen types. A particular programme can hide the differences. The resulting operators commute, and the three cases give all identities among their finite composites.

[I, Theorem 4.18](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L844-L871) · [II, Corollary 5.8 and witnesses](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s5-composition.tex#L422-L485)

### Structural maximality

The acceptance condition matters. Under structural maximality, with the same symbols selected at both stages, the conditions called *separated*, *keeps partners* and *finds partners* give a surjection from staged classes onto direct classes, preserving plain residuals. The sets of residuals agree. Rigidity suffices to make the map bijective. The [supplement gives the proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/maximality-supplement/body.tex#L436-L483). The [source study](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/sources-note/body.tex#L213-L264) compares the premises of particular statements in [Eng and Seiller’s 2022 text](https://arxiv.org/pdf/2207.08465#page=50) and Eng’s thesis with these conditions.

## Contraction and typed matchings

Contraction also makes sense without terms or equations. Each configuration has a finite set of positions with types. A matching $N$ pairs disjoint positions of complementary types. Contracting $C$ along $N$ removes the pairs. In a structural system the result can be undefined. In a linear system it is a finite linear combination. The structural case is recovered when each result is zero or a single basis configuration with coefficient one, with zero standing for an undefined contraction.

| Law | What it says |
| --- | --- |
| C1. Types | The surviving positions keep their types. |
| C2. Naturality | Renaming positions commutes with contraction. |
| C3. Locality | Contracting entirely inside one factor leaves a disjoint factor untouched. |
| C4. Staging | The empty matching acts as the identity. Contracting disjoint parts successively gives contraction along their union. |

A morphism between two finite sets of typed positions consists of a matching on the source and a type-preserving bijection identifying the survivors with the target. To act on a configuration, contract the matching and then rename the survivors. Conversely, evaluating such an action on the matching with the identity renaming recovers contraction.

With the underlying data fixed, the [Lean construction](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/FeynmanCategories/BasedOps.lean#L11-L41) proves the two round trips [on valid matchings](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/FeynmanCategories/BasedOps.lean#L523-L538) and [on configurations over the source](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/FeynmanCategories/BasedOps.lean#L566-L582). The action respects composition, transport and products on disjoint positions. The symbol map is extra data. A [counterexample to locality](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/ContractionSystems/Independence.lean#L257-L269) shows that the other three laws alone do not imply C3.

**Which category?** In [Kaufmann and Ward’s terminology](https://arxiv.org/pdf/1312.1269#page=25), an operation over a Feynman category is a strong symmetric monoidal functor. The [typed matching model](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/FeynmanCategories/TypedGraphs.lean#L7-L31) flattens a family of vertices to the union of its positions. It forgets which vertex each position came from. The full comparison on families would also have to account for that incidence data. A related construction is [Raynor’s description of nonunital circuit algebras](https://arxiv.org/pdf/2412.20260) using downward Brauer diagrams. Raynor’s colours carry an involution. Here complementarity can be a general symmetric relation.

[I, Definition 4.2](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L58-L102) · [II, Definition 3.1](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s3-contraction.tex#L41-L96) · [Locality and modular operads](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s3-contraction.tex#L1154-L1166)

### Relations and tensors

Consider a table with a finite set of possible values for each column. Pair two columns of the same kind, keep only rows where their entries agree, and project away the pair. On Boolean tables this asks whether a matching row exists. On tables of counts it sums the counts of matching rows. Over a field the same operation contracts tensor indices. The staging axiom holds because finite sums can be taken in either order.

Here is a case where the distinction matters. On the set $\{0,1\}$, take the two relations *identity* and *swap*, both of weight one. Closing a chain into a cycle requires a fixed point of the composite relation. Exactly $2^{k-1}$ of the $2^k$ words of length $k$ contain an even number of swaps. Each of those words has two fixed points, and the others have none.

Weight cycles by their rotational symmetries as in the opening example. Recording the existence of a fixed point gives the first series below. Counting fixed points and taking total mass gives the second.

$$
\sum_{k\ge1}\frac{2^{k-1}z^k}{k}=-\tfrac12\log(1-2z),
\qquad
\sum_{k\ge1}\frac{2^kz^k}{k}=-\log(1-2z).
$$

The second series equals $-\log\det(I-zM)$ for the sum $M$ of the two permutation matrices. The first has no such representation by a finite constant matrix. Its determinant would have to equal $\sqrt{1-2z}$, whereas a finite matrix gives a polynomial.

This example uses the same rules for forming interactions as stellar resolution. It replaces unification by summation over matching indices. The proof-net results below use further properties of the stellar model.

[II, Example 3.13](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s3-contraction.tex#L673-L730) · [II, §7, sets and counts](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L431-L456) · [Spivak on wiring diagrams and relational queries](https://arxiv.org/abs/1305.0297)

## Counting connected interactions

Let $X$ be a groupoid of configurations with finite hom-sets, positive integer degrees, finitely many classes per degree and weights in a field of characteristic zero. Its series $S=\mu(X)$ gives an object $x$ one contribution per isomorphism class, with coefficient $w(x)/|\operatorname{Aut}(x)|$ in degree $n(x)$.

In a linear contraction system satisfying C1–C3, the execution formula is

$$
\log\!\left(\pi_{B,R}\,e^{D_B}e^S\right)
=\sum_{[\Gamma]}
  \frac{w(\Gamma)}{|\operatorname{Aut}(\Gamma)|}
  z^{n(\Gamma)}\operatorname{val}(\Gamma).
$$

The sum runs over connected interactions on symbols $B$ meeting the requirement $R$. The weight of an interaction is the product of its clause weights, and the degree is the sum of their degrees. Four operations explain the left side.

1. The exponential of $S$ supplies finite families of copies, with factorials for permutations of identical copies.
2. $D_B$ contracts one complementary pair on $B$. Its exponential sums over matchings and averages the orders of contraction. Under C4 every order gives the same global contraction.
3. The projection $\pi_{B,R}$ removes results with a required position left over on $B$.
4. By locality, the value of a disjoint union factors over its connected components. The logarithm recovers the connected part.

The assumptions for composition differ. With $R$ fixed, C1, C2 and C4 give the additive law for multiplicities on the operators. Locality enters the connected enumeration above.

[II, Theorem 3.10 and proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s3-contraction.tex#L418-L546) · [Stellar correspondence](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s4-execution.tex#L490-L528) · [II, Theorem 5.6 and Corollary 5.7](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s5-composition.tex#L278-L366) · [Lean operator law](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean#L165-L181)

### Wick’s theorem and modular operads

Under completeness at a ground location, each positive occurrence must meet one negative occurrence. With $a$ positive and $b$ negative occurrences there are $a!$ matchings if $a=b$ and none otherwise. These are exactly the moments of a standard complex Gaussian. Different ground locations pair independently. Shared variables can break that independence. The equations $y=c$ and $y=d$ are individually solvable and jointly inconsistent for distinct constants.

[II, Theorem 7.2](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L136-L195) · [Complex Gaussian moments, Fassino, Pistone and Rogantin, Theorem 1](https://www.mdpi.com/2227-7390/7/3/263)

There is another exponential formula when one records how symmetries permute positions. For a stable symmetric module $V$, [Getzler and Kapranov](https://arxiv.org/pdf/dg-ga/9408003#page=35) compute in Theorem 8.13 the characteristic of the free modular operad by applying a plethystic exponential, a pairing operator and a plethystic logarithm. In [II, Corollary 6.20](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s6-coefficients.tex#L914-L943), the corresponding cycle-index formula also has a requirement projection. On ground lists it pairs cycles of equal length with complementary labels. This excludes the self-pairing term in the [classical operator](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s6-coefficients.tex#L1020-L1059).

## Paths, cycles and the determinant

Take finitely many locations and a weighted directed edge matrix $\Omega$ whose entries are formal power series with zero constant term. Execute under completeness on the internal locations $A$ and write $\partial$ for the boundary. Each connected interaction is a path between boundary locations or a cycle within $A$. Paths give the matrix

$$
\Omega_{\partial\partial}+\Omega_{\partial A}
 (I-\Omega_{AA})^{-1}\Omega_{A\partial}.
$$

Cycles contribute to the coefficient of the empty list. The same rotation count as in the opening example gives

$$
\sum_{n\ge1}\frac{\operatorname{tr}(\Omega_{AA}^{n})}{n}
=-\log\det(I-\Omega_{AA}).
$$

The inverse and logarithm here are formal. For nonnegative numerical matrices the trace sum is finite exactly when the [spectral radius is less than one](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s5-automaton.tex#L369-L396). Under the [encoding of graded graphs without triple vertices](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L572-L603), the two outputs recover the alternating paths and circuit measurement of [Seiller’s interaction graphs](https://arxiv.org/pdf/1205.6558#page=9).

**Why this measurement?** In [Proposition 16](https://arxiv.org/pdf/1205.6558#page=12), Seiller shows that adding the weights of parallel edges and merging them preserves the logarithmic measurement. Now assign any function $m:(0,1)\to[0,\infty]$ to the weight of a primitive alternating circuit, and sum over such circuits up to rotation. Consider a unit return edge facing $k\ge2$ parallel edges of positive weights summing to less than one. If merging preserves the sum for every such choice, then

$$
m\equiv\infty
\quad\text{or}\quad
m(t)=-c\log(1-t)\quad (0<t<1,\quad 0\le c<\infty).
$$

This converse needs no continuity assumption. Nonnegativity gives superadditivity from the two-edge case, and splitting into many equal edges fixes the logarithmic form.

[II, Theorems 7.4](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L271-L310) and [7.11](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L674-L706) · [Seiller, Lemmas 114–115](https://arxiv.org/pdf/1205.6557#page=44) · [II, Proposition 7.16 and proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L941-L1032) · [Lean proof of necessity from the primitive-word identity](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Analysis/ForcedDeterminant.lean#L328-L336)

## What contexts can distinguish

A context is a programme added to an experiment. Give two programmes the same set $H$ of private symbols. Only contexts free of $H$ are allowed. Under completeness, first execute the private symbols and forget the original labels of the residual programmes. **Full abstraction** asks for an invariant whose equality is equivalent to agreement in every such context.

- **Weights.** For residuals whose values are literals, assume each degree and output pattern has only finitely many positive-weight derivations. A derivation uses at least one link to produce that output at that degree. Contexts agree on weights exactly when the series agree after masking. A contribution is masked if another derivation of the same pattern already has infinite weight. [I, Theorem 6.20](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s6-context.tex#L980-L1029) and [proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/app-proofs-context.tex#L824-L876)
- **Counts by degree.** Suppose there are finitely many residual classes in each degree, all values are literals and each symbol has only one sign across both residuals. Contexts agree on counts by degree exactly when the permutation characters agree. For each list and degree, consider all ways to identify that list with a residual, up to isomorphism. The character counts how many such identifications each symmetry of the list fixes. [I, Definition 6.25](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s6-context.tex#L1219-L1236) · [I, Theorem 6.33](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s6-context.tex#L1626-L1652) and [proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/app-proofs-context.tex#L1657-L1707)

**A group can be invisible.** Use a single clause with 16 identical positive literals and weight one. Let $C_4\times C_4$ act regularly on the positions in one programme, and $Q_8\times C_2$ in the other. In each group the numbers of elements of orders $1,2,4$ are $1,3,12$. An element of order $d$ in a regular action has $16/d$ cycles of length $d$. Thus the two subgroups of $S_{16}$ meet every conjugacy class in the same number of elements.

This is Gassmann equivalence. In this example every context gives the same residual sets, counts and weights. Yet the groupoids are inequivalent, since one automorphism group is abelian and the other is nonabelian. The example reverses the lesson of the two copying programmes. A ground relation can forget a distinction visible to a test. A groupoid can remember a distinction all three observations miss.

[I, Corollary 6.30 and Example 6.31](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s6-context.tex#L1476-L1577)

## One wire and all formulas

For unit-free multiplicative linear logic (MLL), a linking pairs each atomic occurrence with a dual occurrence of the same atom. At each par connective, remove one of its two premise edges. [Danos and Regnier’s criterion](https://doi.org/10.1007/BF01622878) says that a linking comes from a proof exactly when every such switching gives a tree. [Girard](https://girard.perso.math.cnrs.fr/trsy1.pdf#page=4) reads the switchings as tests. [Eng and Seiller, Theorem 4.31](https://arxiv.org/pdf/2207.08465#page=43), give a stellar correctness criterion for proof structures.

What if the candidate is an arbitrary weighted series? We have to recover the linking itself, including the weight of each wire.

At $z=1$ with weights in $[0,\infty]$, complete execution on a shared interface composes series. This gives a compact closed category $\mathsf{Prog}$. With $I$ the empty interface, a point $u:I\to R$ and a test $x:R\to I$ compose to a scalar, a series without literals. Fix a focus $q$ and write

$$
u\perp x\quad\Longleftrightarrow\quad q(x\circ u).
$$

For a collection $U$ of points, $U^\perp$ consists of the tests that every point in $U$ passes. Dually, $X^\perp$ consists of the points that pass every test in $X$. A collection is closed when it equals its double polar.

| Kind of type | Conditions on points $U$ and tests $X$ |
| --- | --- |
| Compatible | Every point in $U$ passes every test in $X$. |
| Interval | They are compatible and both sides are closed. Thus $U\subseteq X^\perp$ describes an interval of closed predicates. |
| Tight | $U=X^\perp$ and $X=U^\perp$. The ends of the interval coincide. |

The compatible and tight constructions follow [Hyland and Schalk, Definition 8 and Example 5.1(2), preprint numbering](https://www.cs.man.ac.uk/~schalk/publ/gomll.pdf#page=32). At a fixed interface, tight types are precisely the [formal concepts](https://iccl.inf.tu-dresden.de/w/images/4/49/IntroFCA-RW2019.pdf#page=8) of the passing relation. Interval types correspond to intervals in the concept lattice.

A point is **uniform** for a formula when it belongs to the formula’s type in every interpretation of its atoms. Suppose $q$ accepts $[\,]$, the empty list with coefficient one. The following are equivalent.

1. For interval types, the uniform points of every unit-free MLL formula are exactly the series of its proof nets.
2. The identity wire $w=[a_1^-(y),a_2^+(y)]$ satisfies $\{w\}^{\perp\perp}=\{w\}$.

**Return to the opening example.** Up to the names of its ports, the programme $u$ is exactly the identity wire $w$. At the support focus, $v\ne u$ passes every test that $u$ passes. So $v\in\{u\}^{\perp\perp}$, the wire is not closed, and interval types already admit an extra candidate for the axiom.

The finiteness test distinguishes $u$ from $v$. Isolating $u$ requires more. At the finiteness focus, adding an independent empty list of weight one to $u$ leaves every finite outcome finite. Thus $u+[\,]$ still passes every test that $u$ passes. At the exact focus, [Proposition 5.17](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L1064-L1101) shows that the only point passing all the wire’s tests is the wire itself. Theorem 5.21 then gives the characterisation for every unit-free MLL formula.

Why can one wire decide so much? The axiom formula has just one proof net, and its uniform points form a closed collection containing the wire. This proves necessity. For sufficiency the proof builds maps that take parts of a switching to the two ends of a wire. If every test passed by the wire accepts the image, closure forces the image to be the wire itself. These constraints recover how the leaves are paired and how the pairs connect the switching.

For compatible types, acceptance of $[\,]$ suffices. For tight types the characterisation fails at each of the five foci in the opening table. Even at the exact focus, where the wire is isolated, a larger formula admits **every series** as a uniform point.

[III, Theorems 2.8](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s2-interfaces.tex#L395-L456), [4.3](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s4-types.tex#L228-L278) and [5.7](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L264-L287) · [Theorem 5.21](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L1233-L1275) and [sufficiency proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/app-proofs-proofs.tex#L790-L837) · [The larger formula](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L7-L31) · [Lean category at one](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Calculus.lean#L175-L202), [composition](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Calculus.lean#L267-L294) and [concepts](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Types/Intervals.lean#L179-L231). The closed-wire argument is a manuscript proof.

### Copying and its limits

After splitting idempotents, packing the outputs of each clause into one literal gives a linear exponential comonad. It lifts to all three kinds of types and gives a sound interpretation of multiplicative exponential linear logic (MELL). In every lift to compatible types the points of $!A$ are exactly the packings of the points of $A$.

The converse to soundness fails for a small sequent. For any of the three kinds, if the focus accepts a scalar, that scalar is a uniform point of $\vdash\,?\alpha$. The sequent has no proof in MELL. This obstruction concerns the lifts of this exponential.

[III, Theorem 7.11](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s7-copying.tex#L485-L528) · [Lifts](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s7-copying.tex#L629-L644) · [Point rigidity](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s7-copying.tex#L952-L979) · [Soundness and obstruction](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s7-copying.tex#L1068-L1140)

## How many tests?

At a focus accepting $[\,]$ where the wire is closed, proof tests factor as $z\circ p\circ h$. The map $h$ isolates a block of a switching, $p$ probes that block at the wire interface, and $z$ tests the resulting point against the wire.

At the exact focus a direct construction gives a numerical bound. Take a unit-free MLL sequent with $n\ge1$ atomic leaves, $n$ dual leaves and $p$ par connectives. At most $3n+9$ tests together with the switching tests, hence at most $3n+9+2^p$ tests altogether, single out its proof-net series among all series on the interface.

The polar of those tests defines one tight type. The connectives applied to arbitrary interpretations of the atoms can give a different type. In fact, over an infinite set of symbols, at each of the five foci there is a tight type on one positive symbol whose **least** number of defining tests is $\aleph_0$.

There is also a sharp bound for tensor. Of these five foci, only the support focus preserves finite presentations under tensor in general. For closed predicates on disjoint interfaces with finite test numbers $m,n$, the tensor at that focus needs at most $mn+m+n$ tests. The bound is attained for every $m,n\ge1$. At each other focus two finitely presented tight types can have a tensor with no finite test basis. A finite presentation uses finitely many generating points and finitely many defining tests. A single test can have infinitely many clauses.

[III, Theorem 5.25](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L1492-L1520) · [Corollary 5.29](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L1681-L1694) · [IV, Theorem 8.4](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s8-types.tex#L182-L245) · [Finite presentations](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s8-types.tex#L345-L374) · [Theorem 8.6](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s8-types.tex#L421-L445) and [proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/app-proofs-types.tex#L240-L285)

## The variable bound

A binary clause $[a^-(t),b^+(t')]$, called a *flow* in IV, is balanced if every variable occurs once in each term at the same depth. Its rank is its number of distinct variables. For balanced clauses with disjoint variables and unifiable middle terms, the composite has rank at most

$$
\max(k,\ell,k+\ell-2)
$$

when the ranks $k,\ell$ are positive. If either is zero the composite is ground. These bounds are attained. Thus clauses with at most two variables stay within that bound. For any $D\ge1$, the scanner in IV uses $4D+3$ clauses of rank at most three. Its single accepted interaction leaves a clause of rank $2^D$.

**Representation.** Add the scanner’s result to a more general clause of rank one, with both weights positive and finite. Over infinitely many symbols, how many variables must we allow per clause to pass exactly the same tests? Among points given by finitely many binary clauses and possibly the empty list, the minimum is $2^D$ at the four weighted foci and one at the support focus.

**Decision.** Now take a finite programme of balanced rules $[a^-(t),a^+(t')]$ on one symbol, over an infinite set of symbols. Terms are explicit trees and weights are binary-encoded nonnegative rationals. Execute on $a$ with no external test. The entries are completeness results.

| Maximum variables per rule | Existence | Finite total weight | Positive finite total weight |
| --- | --- | --- | --- |
| 0 | NL | PL | PL |
| 1 | P | PosSLP | PosSLP |
| 2 | PSPACE | PSPACE | PSPACE |
| Fixed $k\ge3$ or unrestricted | EXPSPACE | EXPSPACE | EXPSPACE |

Existence asks whether any interaction is accepted, regardless of its weight. The reductions use logarithmic space for NL, PL and P, and polynomial-time many-one reductions elsewhere. PosSLP asks whether an arithmetic straight-line program outputs a positive integer.

[Aubert, Bagnol, Pistone and Seiller](https://arxiv.org/pdf/1406.2110) relate nilpotence of balanced wirings to acyclicity in a finite graph and characterise logarithmic space using fixed observations on encoded words. Here the whole programme varies. To test finiteness, the draft constructs a finite set of ground terms supporting all solvable cyclic words. For its weighted step matrix $\Omega$, the total weight is finite exactly when $\rho(\Omega)<1$. A symbolic cycle may have several ground witnesses. If $K$ is the finite set of ground terms and $M$ the finite total weight, the determinant therefore gives bounds.

$$
M\le -\log\det(I-\Omega)\le |K|M.
$$

[IV, composition bound](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s3-composition.tex#L31-L69) · [Scanner](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s3-composition.tex#L210-L239) · [Rank at the five foci](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s4-focus.tex#L1591-L1634) · [Spectral criterion](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s5-automaton.tex#L369-L399) · [Theorem 6.6](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s6-deciding.tex#L323-L375) and [proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/app-proofs-deciding.tex#L1216-L1240). Selected steps have Lean proofs. The complexity classification relies on the manuscript argument.

### Equality on points

For two fixed compatible types, one with a single input point and the other with two possible outputs, agreement of maps on every point is already undecidable. A finite programme of unit weights sends the input to the nonzero output exactly when a given deterministic two-counter machine halts. Agreement with the zero map is therefore co-r.e.-hard at every focus. This problem compares the output series of general typed maps. The table above concerns a restricted class of closed computations.

[IV, fixed types and Theorem 8.14](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s8-types.tex#L1007-L1085) · [Proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/app-proofs-types.tex#L1232-L1272)

## Open problems

### Proof recognition beyond stellar resolution

In [relational contraction](#relations-and-tensors) over a shared finite set, the identity wire is the diagonal relation. Each clause is a nonempty table. Within a table we ask whether a matching row exists. Across connected interactions we add weights.

Compare **one table** of all rows $(a,a,b,b)$, where $a$ and $b$ are bits, with **two separate wires** joining the first pair of ports and the second pair. Give each clause weight one. Both descriptions impose the same equalities.

Test each port with a separate clause requiring the value zero. Give the four tests weights $1/2,1,1/2,1$ in order and require every port to be linked. The table gives one connected interaction of weight $1/4$. The wires give two connected interactions, each of weight $1/2$. Accepting only the empty result of weight one therefore accepts the two wires and rejects the table.

This calculation separates one pair of candidates. Under what assumptions on contraction and observation does [the closed-wire criterion](#one-wire-and-all-formulas) extend to arbitrary weighted series of relations? The staging theorem applies to both models. The proof in Paper III also uses properties of terms and unification.

### Tight types

Suppose a focus accepts precisely the scalars $2^n[\,]$ for integers $n\ge0$. The wire is closed there, so interval types characterise the proof nets of unit-free MLL. Do tight types characterise them too? This focus lies outside the five in the opening example.

[III, Proposition 5.17](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L1064-L1101) · [III, §8, tight types](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s8-scope.tex#L293-L315)

### Plain contexts

Fix the private symbols $H$ with infinitely many symbols outside $H$. Suppose two programmes give the same counts and weights after execution on all symbols beside every plain context for $H$. Such a context has ordinary clauses with trivial groups, labelled by themselves. Must counts and weights still agree beside every enriched context for $H$?

[I, plain programmes](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s3-remember.tex#L234-L244) · [I, Question 9.7 and special cases](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s9-conclusion.tex#L329-L353)

[Manuscripts](../README.md#manuscripts-and-sources) · [Citation](../README.md#citation) · [Readings of the sources](README.md#readings-of-the-sources) · [Formalisation and reproducibility](../README.md#formalisation-and-reproducibility)
