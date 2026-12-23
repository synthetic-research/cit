# An Introduction to Compositional Interaction Theory

A wire copies its input. Add a second way to copy one particular value. The input–output relation stays the same. Can a test detect the extra copy?

In a [feedback experiment](#one-relation-two-verdicts), the wire gives a total weight of $\log 4$ and the modified programme gives infinite weight. A different rule for judging outcomes makes the two indistinguishable under *every* test. The wire also represents the identity axiom of linear logic. Which observations suffice to recognise it among **all** programmes?

[Motivation](#motivation) · [Contraction](#contraction) · [Execution](#execution) · [Algebra](#algebra) · [Observation](#observation) · [Logic](#logic) · [Resources](#resources) · [Open problems](#open-problems)

## Motivation

Given a proof system, we can ask whether a proposed arrangement of rules is correct. [Girard’s transcendental syntax](https://girard.perso.math.cnrs.fr/trsy1.pdf#page=4) poses a prior question. Can we start with objects that interact, specify experiments on them, and recover the distinction between proofs and other objects? [Eng and Seiller](https://arxiv.org/abs/2207.08465) develop this idea in *stellar resolution*, where interaction solves equations between terms. [Seiller’s interaction graphs](https://arxiv.org/pdf/1205.6558#page=9) give another way to study execution, through alternating paths and circuits.

The four working manuscripts of [*A Theory of Compositional Interaction*](../README.md#manuscripts-and-sources) by Rin Arakaki ask how much of this mathematics survives when we change what interacts. The guide follows three questions.

| Starting point | What we specify | Question |
| --- | --- | --- |
| [Contraction](#contraction) | Which positions can be joined and what remains after joining them | Does joining in stages give the same result? |
| [Counting](#algebra) | Which copies and links count as the same up to symmetry | What weight should each outcome receive? |
| [Observation](#observation) | Which experiments are allowed and which outcomes pass | Can we recognise proofs, and at what cost? |

Unification, Boolean relations and tensor contraction obey the same law of staging. Whether we ask if a witness exists or how many witnesses exist changes the algebra of cycles. For proof recognition, the manuscripts establish a criterion in stellar resolution. Its scope beyond that model is an [open question](#proof-recognition-beyond-stellar-resolution).

I–IV refer to the manuscripts. Links to theorems point to the exact source revision. Links to Lean indicate the scope of individual formal results.

## Contraction

### Joining two wires

Write $a^-(t)$ for an input on $a$ and $b^+(t)$ for an output on $b$. Each is a *literal*. Its argument is a *term*, built from variables, symbols and pairs. A term with no variables is *ground*. A stellar clause can contain literals and also plain terms, which carry no sign and take part in no link.

Consider two clauses with distinct port names $a,b,d$ and fresh variables $y,z$.

$$
[a^-(y),b^+(y)] \qquad [b^-(z),d^+(z)].
$$

Link the two occurrences of $b$. They have opposite signs, and the link asks for $y=z$. Remove the two linked positions and apply a most general solution to the survivors. The **residual** is $[a^-(y),d^+(y)]$, again a wire. With several links, all their equations must have a common solution. For instance, $y=c$ and $y=d$ are separately solvable and jointly impossible for distinct constants $c,d$.

[III, terms and clauses](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s2-interfaces.tex#L72-L107) · [Links, residuals and execution](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s2-interfaces.tex#L125-L174)

### Relations and tensors

We can also describe a wire by the table of pairs $(x,x)$, one row for each possible value. A general relation has one column per position and one row per allowed tuple. A joining step keeps rows in which the paired entries agree, then projects away those entries. For two diagonal relations the surviving pair is $(x,z)$ precisely when some $y$ satisfies $x=y$ and $y=z$. Again the answer is a wire.

One expression describes several ways to perform this calculation over finite sets of values.

$$
(TU)(x,z)=\sum_y T(x,y)\,U(y,z).
$$

| Entries | How to read the sum | What happens if two choices of $y$ work? |
| --- | --- | --- |
| Booleans | Existential quantification, with conjunction for the product | The pair is present once. |
| Natural numbers | Count witnesses with their multiplicities | Two unit contributions give two. |
| Field elements | Contract a tensor index | The two contributions add and may cancel. |

Here the sum runs **inside one contraction**. Later we will also sum over distinct interactions. Even when entries are Boolean, the interactions themselves can carry numerical weights. The [identity and swap example](#counting-witnesses) shows how the two sums affect a determinant.

[II, Example 3.13](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s3-contraction.tex#L673-L730) · [Spivak on wiring diagrams and relational queries](https://arxiv.org/abs/1305.0297)

### Contraction and typed matchings

What did the two wire calculations have in common? Each **configuration** has a finite set of positions, each with a type. Complementarity is a symmetric relation on types. A **matching** $N$ is a set of disjoint pairs of positions with complementary types. Complementary types carry the same symbol, so we can specify which symbols to execute on. Write $C/N$ for the result of contracting a configuration $C$ along $N$. The unpaired positions survive.

A product places configurations side by side on disjoint positions. For tables this is the Cartesian product of their rows. Transport renames positions. In a **structural** system a contraction gives one configuration or fails. In a **linear** system it can give a finite linear combination of configurations. We can represent a structural contraction linearly by assigning coefficient one to its result and zero to failure.

| Law | What it says |
| --- | --- |
| C1. Types | The surviving positions keep their types. |
| C2. Naturality | Renaming positions commutes with contraction. |
| C3. Locality | Contracting entirely inside one factor leaves a disjoint factor untouched. |
| C4. Staging | The empty matching acts as the identity. Contracting disjoint parts successively gives contraction along their union. |

In the structural case the equalities include agreement on failure. For example, C4 says that for disjoint parts $N,N'$ of a single matching,

$$
(C/N)/N'=C/(N\cup N').
$$

With terms, the first solution constrains all later equations. With tables, projecting one pair and then the next quantifies over the same joint witnesses as projecting both together. C4 concerns **one chosen matching**. The [staging theorem](#execution-in-stages) will compare **all connected ways to choose copies and links**, including their symmetries.

**Categorical formulation.** A morphism between two finite sets of typed positions consists of a matching on the source and a type-preserving bijection identifying the survivors with the target. To act on a configuration, contract the matching and then rename the survivors. Conversely, evaluating such an action on the matching with the identity renaming recovers contraction.

With the underlying data fixed, the [Lean construction](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/FeynmanCategories/BasedOps.lean#L11-L41) proves the two round trips [on valid matchings](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/FeynmanCategories/BasedOps.lean#L523-L538) and [on configurations over the source](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/FeynmanCategories/BasedOps.lean#L566-L582). The action respects composition, transport and products on disjoint positions. The symbol map is extra data. A [counterexample to locality](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/ContractionSystems/Independence.lean#L257-L269) shows that the other three laws alone do not imply C3.

**Which category?** In [Kaufmann and Ward’s terminology](https://arxiv.org/pdf/1312.1269#page=25), an operation over a Feynman category is a strong symmetric monoidal functor. The [typed matching model](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/FeynmanCategories/TypedGraphs.lean#L7-L31) flattens a family of vertices to the union of its positions. It forgets which vertex each position came from. A comparison on families of vertices must also account for that incidence data. A related construction is [Raynor’s description of nonunital circuit algebras](https://arxiv.org/pdf/2412.20260) using downward Brauer diagrams. Raynor’s colours carry an involution. Here complementarity can be a general symmetric relation.

[I, Definition 4.2](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L58-L102) · [The four axioms](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L103-L120) · [II, Definition 3.1](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s3-contraction.tex#L41-L96) · [Locality and modular operads](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s3-contraction.tex#L1154-L1166)

## Execution

A programme supplies clauses that can each be used any finite number of times. Each copy carries a configuration and can have a weight and a degree, which records its contribution to the total size of a run. To execute it, choose a nonempty finite family of copies, form their product and match positions. In the stellar model each copy has fresh variables. A **selection** specifies which pairs may link, the marks available to a link, and which positions must find partners. Under **completeness** every literal on a selected symbol must be linked.

Think of the copies as vertices and their links as edges. An interaction contributes to structural execution if its graph is connected, the matching meets the requirements and contraction succeeds. Different choices can leave the same residual. To compose executions we also keep track of how those choices are related.

### Execution in stages

Two interactions are isomorphic when we can rename their copies and use the allowed symmetries of the copies to carry one matching onto the other, preserving marks. These reversible maps form a **groupoid** with the interactions as objects. A symmetry of a particular interaction is an isomorphism from it to itself.

**Staging theorem (I, Theorem 4.18).** In a structural contraction system satisfying C1–C4, execution in two stages gives a groupoid equivalent to that of a single composite selection. In the composite, each link records its stage of origin. A second-stage mark is possible only when neither endpoint had to be used in the first stage.

Extend the [two wires](#joining-two-wires) by a third wire from $d$ to $e$. Join first on $b$, then on $d$.

| Direction | Operation on the chain | Operation on an arbitrary interaction |
| --- | --- | --- |
| Expansion | Replace the intermediate wire by the two wires and the $b$-link that produced it. | Substitute the first-stage interaction at each intermediate vertex, keeping the outer links. |
| Collapse | Cut the $d$-link. The first two wires form one component and the third stands alone. | Cut all second-stage links. Each remaining connected component becomes one intermediate vertex. |

Each operation undoes the other up to renaming. C3 lets us contract the components independently. C4 identifies the resulting residual with the direct contraction. Corresponding interactions have isomorphic symmetry groups, and expansion preserves weights and degrees.

[I, composite selections](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L342-L367) · [I, Theorem 4.18](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L844-L889) · [Lean equivalence on classes for the restricted presentation](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Lists/Execution/Symmetric/Selection.lean#L114-L144) and [its scope](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L1221-L1234)

**Why keep the symmetries?** Take two copies of $[b^+,b^-,e^+]$, omitting a common constant argument. Link each $b^+$ to the other copy’s $b^-$. Rotating this two-cycle exchanges the two surviving $e^+$ ports. Attach two distinct inputs to them. The two possible assignments differ by that rotation and count as **one** class. Replacing the cycle by a plain clause with two fixed positions would give **two** classes.

[I, the two-cycle and its residual](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s3-remember.tex#L31-L85)

### Adding a context between stages

Write $X_A$ for execution of a stellar programme $X$ on symbols $A$. Suppose we add a programme $W$ to this result and then execute on $B$. Could adding $W$ earlier have changed what the first stage had to do?

In the enriched programmes of Paper I, a literal keeps its original **label** as substitutions change its argument. The programme also carries a **requirement**: a set of literals, closed under renaming, that contains what its labels require. Execution keeps it, so it can outlive the clauses that introduced it. A literal on a selected symbol requires a link when its label lies in the requirement. A context $W$ is *free of* $A$ if its requirement has no literal on $A$.

If $W$ is free of $A$, the enriched programme keeps enough information to drop the stage marks. Writing $+$ for the disjoint union of programmes, we have

$$
(X_A+W)_B\simeq (X+W)_{A\cup B}.
$$

To see why the restriction matters, take $A$ to consist only of $a$ and leave $B$ empty. Suppose $X$ supplies a single output on $a$ that nothing requires. A context's requirement can contain that output without the context supplying a complementary input in a clause. Executing on $a$ before adding the context keeps the output. Adding the context first makes the output compulsory to link and impossible to use.

[I, labels and the requirement](https://github.com/synthetic-research/transcendental-syntax/blob/4183ee317a90b89de07af886f82f630c1dcf3477/tex/structure/sections/s3-remember.tex#L128-L168) · [A context that uses the first stage](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L13-L38) · [I, Theorem 4.23](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L1093-L1155)

### When repetition matters

Fix the requirement independently of the clauses. Suppose we select a symbol twice. A link with **neither** endpoint required is *free* to form in either stage. With $r$ free links on the overlap there are $2^r$ assignments of stage marks. Symmetries can identify some assignments. The total contribution weighted by inverse symmetry orders still increases by the factor $2^r$.

Let $m$ record how many times each symbol is selected. With the requirement $R$ fixed, Paper I represents execution by a polynomial functor over groupoids. Each interaction gives a shape, with one input place for each clause instance. Substitution fills each place with another interaction. Expansion gives the equivalence

$$
P_{m',R}\circ P_{m,R}\simeq P_{m+m',R}.
$$

This is staging expressed in [Gambino and Kock’s calculus of polynomials](https://arxiv.org/pdf/0906.4931), with [Kock’s treatment of symmetries](https://arxiv.org/pdf/1210.0828).

**When can we forget the marks?** Pass to linear operators on series over a field of characteristic zero. The operator for a symbol sums over contractions on that symbol and discards outcomes that leave a required position unmatched. Fix the allowed types and the requirement. Assume C1, C2 and C4, together with *realisation*. This supplies a one-position witness for each type and a two-position witness with nonzero contraction for each complementary pair.

| At the selected symbol | Effect on the operator |
| --- | --- |
| A complementary pair has two optional ends. | Every multiplicity acts differently. |
| No such pair exists and some type is required. | All positive multiplicities act alike. |
| There is neither a complementary pair nor a required type. | The operator is the identity. |

In the first case a two-position witness detects each additional opportunity to contract. In the second, no required position survives the first execution. These operators commute, and the table gives all identities among their finite composites. An individual programme may hide a distinction between the operators.

[I, Theorems 4.18](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L844-L871), [4.33](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L1796-L1842), [5.11](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s5-polynomial.tex#L458-L483) and [5.15](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s5-polynomial.tex#L621-L660) · [Counting and exactness](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s4-staging.tex#L1910-L2002) · [II, Corollary 5.8 and witnesses](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s5-composition.tex#L422-L485)

### Structural maximality

A change in the acceptance condition can change the composition law. In a plain stellar programme under *structural maximality*, a selected literal needs a link if it has a complementary literal somewhere in the programme. Equivalently, the connected interaction must admit no strict connected extension by allowed links, even if the equations of that extension would be inconsistent.

With the same symbols selected twice and the supplement’s hypotheses *separated*, *keeps partners* and *finds partners*, expansion maps staged classes **onto** direct classes and preserves plain residuals. Thus the sets of residuals agree, but several staged classes may give the same direct class. An additional rigidity condition makes the map bijective.

[Structural maximality](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/maximality-supplement/body.tex#L47-L78) · [Proof of the surjection](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/maximality-supplement/body.tex#L436-L483) · [The source study](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/sources-note/body.tex#L213-L264) compares the hypotheses in [Eng and Seiller’s 2022 text](https://arxiv.org/pdf/2207.08465#page=50) and Eng’s thesis.

## Algebra

### Counting connected interactions

A directed cycle of $n$ identical steps has $n$ rotational symmetries. Its contribution to the weighted count is the product of its step weights divided by $n$. [Groupoid cardinality](https://arxiv.org/pdf/0908.4305#page=9) accounts for this by dividing the weight of each class by the order of its symmetry group.

Let $X$ be a groupoid of configurations with finite hom-sets, positive integer degrees, finitely many classes per degree and weights in a field of characteristic zero. Write $S=\mu(X)$ for its formal series. The variable $z$ records degree. Each isomorphism class contributes its configuration with coefficient $w(x)/|\operatorname{Aut}(x)|$ in degree $n(x)$.

For a linear contraction system satisfying C1–C3, the **weighted execution formula** of II, Theorem 3.10, is

$$
\log\!\left(\pi_{B,R}\,e^{D_B}e^S\right)
=\sum_{[\Gamma]}
  \frac{w(\Gamma)}{|\operatorname{Aut}(\Gamma)|}
  z^{n(\Gamma)}\operatorname{val}(\Gamma).
$$

The sum runs over connected interactions on symbols $B$ meeting the requirement $R$. The weight of an interaction is the product of its clause weights, and the degree is the sum of their degrees. Four operations explain the left side.

1. The exponential of $S$ supplies finite families of copies, with factorials for permutations of identical copies.
2. $D_B$ contracts one complementary pair on $B$. Its exponential sums over matchings and averages the orders of contraction.
3. The projection $\pi_{B,R}$ removes results with a required position left over on $B$.
4. By locality, the value of a disjoint union factors over its connected components. The logarithm recovers the connected part.

Averaging gives $\operatorname{val}(\Gamma)$. With C4 all orders agree and the average is simply the global contraction. This separates the assumptions behind two results. C1–C3 suffice to count connected interactions. C1, C2 and C4 give the additive law for the operators with a fixed requirement.

[II, Theorem 3.10 and proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s3-contraction.tex#L418-L546) · [Stellar correspondence](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s4-execution.tex#L490-L528) · [II, Theorem 5.6 and Corollary 5.7](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s5-composition.tex#L278-L366) · [Lean operator law](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/ContractionSystems/MultiplicityOperators.lean#L165-L181)

### Wick’s theorem and modular operads

On ground lists, group occurrences by their symbol and ground argument. At one such location with $a$ positive and $b$ negative occurrences, completeness requires a bijection between the two sets. For a standard complex Gaussian $Z$ normalised by $\mathbb E|Z|^2=1$, the count is exactly

$$
\mathbb E[Z^a\overline Z^{\,b}] =
\begin{cases}
a! & a=b,\\
0 & a\ne b.
\end{cases}
$$

Different ground locations pair independently. The [two incompatible equations](#joining-two-wires) explain why a shared variable can defeat that argument.

[II, Theorem 7.2](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L136-L195) · [Complex Gaussian moments, Fassino, Pistone and Rogantin, Theorem 1](https://www.mdpi.com/2227-7390/7/3/263)

**Comparison with modular operads.** So far we have counted symmetries. A cycle index also records how they permute positions. For a stable symmetric module $V$, [Getzler and Kapranov](https://arxiv.org/pdf/dg-ga/9408003#page=35) compute in Theorem 8.13 the characteristic of the free modular operad by applying a plethystic exponential, a pairing operator and a plethystic logarithm. In [II, Corollary 6.20](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s6-coefficients.tex#L914-L943), the corresponding cycle-index formula also has a requirement projection. On ground lists it pairs cycles of equal length with complementary labels. This excludes the self-pairing term in the [classical operator](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s6-coefficients.tex#L1020-L1059).

### Paths, cycles and the determinant

Take finitely many locations and a weighted directed edge matrix $\Omega$ whose entries are formal power series with zero constant term. Execute under completeness on the internal locations $A$ and write $\partial$ for the boundary. Each connected interaction is a path between boundary locations or a cycle within $A$. Paths give the matrix

$$
\Omega_{\partial\partial}+\Omega_{\partial A}
 (I-\Omega_{AA})^{-1}\Omega_{A\partial}.
$$

A path enters the internal locations, takes any number of internal steps and leaves, or goes directly between boundary locations. For a closed walk of length $n$, the trace counts choices of a starting point. Dividing by $n$ accounts for rotation. The contribution of cycles to the empty list is

$$
\sum_{n\ge1}\frac{\operatorname{tr}(\Omega_{AA}^{n})}{n}
=-\log\det(I-\Omega_{AA}).
$$

The inverse and logarithm here are formal. For nonnegative numerical matrices the trace sum is finite exactly when the [spectral radius is less than one](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s5-automaton.tex#L369-L396). Under the [encoding of graded graphs without triple vertices](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L572-L603), the two outputs recover the alternating paths and circuit measurement of [Seiller’s interaction graphs](https://arxiv.org/pdf/1205.6558#page=9).

**Why this measurement?** In [Proposition 16](https://arxiv.org/pdf/1205.6558#page=12), Seiller shows that adding the weights of parallel edges and merging them preserves the logarithmic measurement. Now assign any function $m:(0,1)\to[0,\infty]$ to the weight of a primitive alternating circuit, and sum over such circuits up to rotation. A primitive circuit is one that is not a repetition of a shorter circuit. Consider a unit return edge facing $k\ge2$ parallel edges of positive weights summing to less than one. If merging preserves the sum for every such choice, then

$$
m\equiv\infty
\quad\text{or}\quad
m(t)=-c\log(1-t)\quad (0<t<1,\quad 0\le c<\infty).
$$

This converse needs no continuity assumption. Nonnegativity gives superadditivity from the two-edge case, and splitting into many equal edges fixes the logarithmic form.

[II, Theorems 7.4](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L271-L310) and [7.11](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L674-L706) · [Seiller, Lemmas 114–115](https://arxiv.org/pdf/1205.6557#page=44) · [II, Proposition 7.16 and proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L941-L1032) · [Lean proof of necessity from the primitive-word identity](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Analysis/ForcedDeterminant.lean#L328-L336)

### Counting witnesses

Return to [relations and tensors](#relations-and-tensors). On the set $\{0,1\}$, take the two relations *identity* and *swap*, both of weight one. Closing a chain into a cycle requires a fixed point of the composite relation. Exactly $2^{k-1}$ of the $2^k$ words of length $k$ contain an even number of swaps. Each of those words has two fixed points, and the others have none.

Recording the existence of a fixed point gives the first series below. Counting the fixed points and taking total mass gives the second. Both use the same division by $k$ for rotation.

$$
\sum_{k\ge1}\frac{2^{k-1}z^k}{k}=-\tfrac12\log(1-2z),
\qquad
\sum_{k\ge1}\frac{2^kz^k}{k}=-\log(1-2z).
$$

The second series equals $-\log\det(I-zM)$ for the sum $M$ of the two permutation matrices. The first cannot have this form for any finite constant matrix. Exponentiating its negative would require the determinant to equal $\sqrt{1-2z}$, whereas a finite matrix gives a polynomial.

Both calculations obey the same staging law. The determinant formula distinguishes the two ways of counting witnesses.

[II, Example 3.13](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s3-contraction.tex#L673-L730) · [II, §7, sets and counts](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/algebra/sections/s7-classical.tex#L431-L456)

## Observation

We can now count interactions. To use them as evidence, we need to decide which differences matter. Paper I compares what happens in every surrounding programme. Paper III turns the outcome of an experiment into a yes or no verdict. The two approaches share a concern with indistinguishability, but ask for different observations.

### One relation, two verdicts

Return to the identity wire. We work here in the stellar model of Papers III and IV, with infinitely many symbols and nonnegative weights that may be infinite. We sum over all degrees, writing $z=1$. This step is justified by nonnegativity, even for a divergent sum.

An **interface** is a finite set of symbols with a sign for each. A **point** is a series of clauses on that interface. A **test** is a series on the same symbols with the signs reversed. Put the programmes together and execute completely on the interface. The outcome is a **scalar**, a series with no literals left. It can still contain plain terms. The empty list $[\,]$ with coefficient one records a successful empty result. The zero series has no positive contribution at all.

Let $u$ be the wire, $v$ the wire with one extra clause, and $x$ a test that sends the constant $c$ back from the output to the input. In a series, $+$ offers separate clauses. The two literals inside a single pair of brackets belong to one clause.

$$
\begin{aligned}
u &= [a^-(y),b^+(y)],\\
v &= u+[a^-(c),b^+(c)],\\
x &= \tfrac34[a^+(c),b^-(c)].
\end{aligned}
$$

On ground terms both programmes realise exactly the pairs $(t,t)$. At $c$ the first programme offers one way to go forward and the second offers two. Completeness forces each forward step to meet a return step. A connected interaction is therefore one alternating cycle, and every argument on it becomes $c$.

With $m$ forward choices, a cycle of $n$ rounds with a marked start has $m^n$ possible words. A word with $d$ rotational symmetries has $n/d$ distinct rotations. Dividing the sum over marked words by $n$ gives each unmarked cycle exactly its weight divided by $d$, as in the [execution formula](#counting-connected-interactions). Hence

$$
\begin{aligned}
x\circ u&=\left(\sum_{n\ge1}\frac{(3/4)^n}{n}\right)[\,]=(\log 4)[\,],\\
x\circ v&=\left(\sum_{n\ge1}\frac{(3/2)^n}{n}\right)[\,]=\infty[\,].
\end{aligned}
$$

The extra clause doubles the choices at **each** round. It moves the series across the threshold for convergence. Whether that matters depends on the [**focus**](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s3-observation.tex#L72-L101), the predicate that decides which scalars pass.

| Focus | Passing outcome | Does this test separate the programmes? |
| --- | --- | --- |
| Finiteness | Finite total weight | Yes |
| Geometry of interaction | Positive finite weight at the empty list | Yes |
| Unit total weight | Total weight one | No, both fail |
| Exact | The empty list alone, with weight one | No, both fail |
| Support | The empty list alone, with any positive weight, including infinity | No, both pass |

A single test can fail to separate the programmes even when another test succeeds. At the exact focus, change the return weight to $1/2$ and add $(1-\log 2)[\,]$ to the test. The first outcome becomes $[\,]$ and the second still diverges. At the support focus **no test at all** separates the two, by IV, Theorem 4.12.

[III, execution at one](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s2-interfaces.tex#L297-L339) · [IV, Example 1.1](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s1-cost.tex#L48-L104) · [Changing the focus](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s1-cost.tex#L177-L198) · [IV, Proposition 4.4](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s4-focus.tex#L276-L315) · [IV, Theorem 4.12](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s4-focus.tex#L806-L844) · [Lean proof of the threshold for a ground return clause](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Lists/Cycles/ReverseProbes/ProbeSeries.lean#L197-L221)

### What contexts can distinguish

The feedback example shows how much a ground relation can forget. Can execution also remember more than any observer can recover?

A **context** is a programme added to an experiment. Give two stellar programmes the same private symbols $H$. A context must be [free of $H$](#adding-a-context-between-stages). Under completeness, execute the private symbols first and forget the original labels of the residual programmes. An invariant is **fully abstract** for an observation if it agrees on two programmes exactly when every allowed context gives the same observation on them.

Two results of Paper I illustrate how the invariant changes with the observation.

- **Weights.** For residuals whose values are literals, assume each degree and output pattern has only finitely many positive-weight derivations. A derivation uses at least one link to produce that output at that degree. Contexts agree on weights exactly when the series agree after masking. A contribution is masked if another derivation of the same pattern already has infinite weight. [I, Theorem 6.20](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s6-context.tex#L980-L1029) and [proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/app-proofs-context.tex#L824-L876)
- **Counts by degree.** Suppose there are finitely many residual classes in each degree, all values are literals and each symbol has only one sign across both residuals. Contexts agree on counts by degree exactly when the permutation characters agree. For each list and degree, consider all ways to identify that list with a residual, up to isomorphism. The character counts how many such identifications each symmetry of the list fixes. [I, Definition 6.25](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s6-context.tex#L1219-L1236) · [I, Theorem 6.33](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s6-context.tex#L1626-L1652) and [proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/app-proofs-context.tex#L1657-L1707)

**A group can be invisible.** Use a single clause with 16 identical positive literals and weight one. Let $C_4\times C_4$ act regularly on the positions in one programme, and $Q_8\times C_2$ in the other. In each group the numbers of elements of orders $1,2,4$ are $1,3,12$. An element of order $d$ in a regular action has $16/d$ cycles of length $d$. Thus the two subgroups of $S_{16}$ meet every conjugacy class in the same number of elements.

This is *Gassmann equivalence*. Every context gives the same residual sets, counts and weights in this example. Yet the groupoids are inequivalent. One automorphism group is abelian and the other is nonabelian. A ground relation lost a distinction visible to the feedback test. Here three families of observations together miss a distinction preserved by the groupoid.

[I, Corollary 6.30 and Example 6.31](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s6-context.tex#L1476-L1577)

### From a verdict to a type

Passing a test only needs composition and a predicate on outcomes. For example, in a category choose objects $I,K$ and a predicate $q$ on maps $I\to K$. A point $u:I\to R$ and a test $x:R\to K$ are **orthogonal** when the composite passes.

$$
u\perp x\quad\Longleftrightarrow\quad q(x\circ u).
$$

In the stellar model, complete execution on a shared interface gives composition in a compact closed category $\mathsf{Prog}$. Both $I$ and $K$ are the empty interface. The [wire acts as an identity](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s2-interfaces.tex#L43-L61) because its fresh variable relays any argument. Here the choice $z=1$ matters. If we kept track of degree, inserting a wire would increase it. Staging alone gives no such identity law.

For a collection $U$ of points, $U^\perp$ consists of the tests that every point in $U$ passes. Dually, $X^\perp$ consists of the points that pass every test in $X$. A collection is closed when it equals its double polar.

The double polar $U^{\perp\perp}$ contains exactly the candidates that pass all tests common to $U$. This gives a way to define types by what we can observe. At a fixed interface, the two sides of a type are a collection $U$ of points and a collection $X$ of tests.

| Kind of type | Conditions on points $U$ and tests $X$ |
| --- | --- |
| Compatible | Every point in $U$ passes every test in $X$. |
| Interval | They are compatible and both sides are closed. Thus $U\subseteq X^\perp$ describes an interval of closed predicates. |
| Tight | $U=X^\perp$ and $X=U^\perp$. The ends of the interval coincide. |

The compatible and tight constructions follow [Hyland and Schalk, Definition 8 and Example 5.1(2), preprint numbering](https://www.cs.man.ac.uk/~schalk/publ/gomll.pdf#page=32). At a fixed interface, tight types are precisely the [formal concepts](https://iccl.inf.tu-dresden.de/w/images/4/49/IntroFCA-RW2019.pdf#page=8) of the passing relation. Interval types correspond to intervals in the concept lattice.

For the wire, closure has a particularly concrete meaning. The singleton $\{u\}$ is closed if **each other programme fails some test that the wire passes**.

[III, the category of interfaces](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s2-interfaces.tex#L395-L456) · [Types and their maps](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s4-types.tex#L34-L51) · [III, Theorem 4.3](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s4-types.tex#L228-L278) · [Lean category at one](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Calculus.lean#L175-L202), [composition](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Lists/AtOne/Prog/Calculus.lean#L267-L294) and [concepts](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/transcendental-syntax-mathlib/TranscendentalSyntaxMathlib/Types/Intervals.lean#L179-L231)

## Logic

### From a proposed linking to a proof

Consider unit-free multiplicative linear logic (MLL) without the Mix rule. A formula is built from atoms $\alpha$, their duals $\alpha^*$, tensor $\otimes$ and par $\wp$. A **linking** pairs every atomic occurrence with a dual occurrence of the same atom. Its series contains one wire clause of weight one per pair.

Draw the syntax tree and add the linking edges. For a **switching**, delete one of the two premise edges at each par. [Danos and Regnier’s criterion](https://doi.org/10.1007/BF01622878) says that a linking comes from a proof exactly when every switching gives a tree. Such a linking is a **proof net**.

Take distinct atoms $\alpha$ and $\beta$. In both formulas below there is only one possible linking.

| Formula | What the switching sees |
| --- | --- |
| $(\alpha^*\wp\beta^*)\wp(\alpha\otimes\beta)$ | Each switching leaves three components. Each wire connects a different component to the one containing the tensor. The result is a tree. |
| $(\alpha^*\otimes\beta^*)\wp(\alpha\otimes\beta)$ | The two wires and the edges from the tensors to their leaves form a cycle. Deleting either premise edge of the outer par leaves it intact. |

[Girard](https://girard.perso.math.cnrs.fr/trsy1.pdf#page=4) reads switchings as tests. [Eng and Seiller, Theorem 4.31](https://arxiv.org/pdf/2207.08465#page=43), give a stellar correctness criterion for proof structures. Paper III asks for a test of an **arbitrary weighted series**. It must recover the linking, including the weight of each wire, before a switching criterion can settle correctness.

[III, formulas and proof nets](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L33-L72)

### One wire and all formulas

Choose a type on a single positive symbol for each atom. Give each occurrence its own copy of that symbol. Duality exchanges points and tests. For interval types, the points of a tensor are the double-polar closure of sums of points from its two factors. A tensor test, applied to any point on either factor, must leave a test on the other. Par is dual to tensor.

A **uniform point** is one series that belongs to the resulting type of the formula for *every* interpretation of the atoms. Every proof net gives a uniform point. The difficult direction is to exclude every other series.

**Closed-wire theorem (III, Theorem 5.21).** Suppose the focus accepts the empty list of weight one. In the stellar model the following are equivalent.

1. For interval types, the uniform points of every unit-free MLL formula are exactly the series of its proof nets.
2. The identity wire $w=[a_1^-(y),a_2^+(y)]$ is isolated by tests, that is, $\{w\}^{\perp\perp}=\{w\}$.

**Why does one axiom suffice?** The formula $\alpha^*\wp\alpha$ has just one proof net, the wire. Its uniform points form a closed collection containing the wire, so the wire must be closed if the first statement holds. In the other direction, the proof cuts a switching into components called blocks. It leaves one block open and probes the result at the two ends of a wire. If that image passes every test of the wire, closure forces the image to be the wire. Combining the constraints from different blocks and interpretations recovers the pairs of leaves, their weights and the tree condition.

The [finiteness test](#one-relation-two-verdicts) separated one pair of programmes. **Isolating the wire** requires a separating test for each alternative. Different alternatives may need different tests.

| Focus | What happens at the identity axiom? |
| --- | --- |
| Support | The extra clause copying $c$ goes undetected by every test. |
| Finiteness | The feedback experiment detects that clause. Adding an independent empty result of weight one to $w$ still leaves every finite total finite. |
| Exact | [Proposition 5.17](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L1064-L1101) rules out every alternative. The theorem then applies to every formula. |

**Why specify interval types?** For compatible types, acceptance of $[\,]$ alone suffices. For tight types the characterisation fails at each of the five foci above. Even at the exact focus, put $D=(\alpha\otimes\alpha^*)\otimes(\beta\otimes\beta^*)$. Every series on the interface of $D^*\wp D$ is a uniform point for tight types, including the zero series. Tightening the conditions on types leaves fewer interpretations available to reject a candidate.

[III, tensor and par](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s4-types.tex#L553-L571) · [Uniform points](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L105-L126) · [Theorem 5.7](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L264-L287) · [Theorem 5.21](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L1233-L1275) and [sufficiency proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/app-proofs-proofs.tex#L790-L837) · [The larger formula](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L7-L31). The closed-wire argument is a manuscript proof.

### Copying and its limits

The multiplicative fragment accounts for using resources together. The exponential modalities $!$ and $?$ let linear logic express repeated use and discarding. Does the same characterisation survive?

Paper III packs the outputs of a clause into one literal. The categorical construction treats each idempotent map $e$ with $e\circ e=e$ as the identity of a new object. After this step, called *splitting idempotents*, packing gives a linear exponential comonad. It lifts to all three kinds of types and interprets multiplicative exponential linear logic (MELL) soundly. In every lift to compatible types the points of $!A$ are exactly the packings of the points of $A$.

The converse fails already at $\vdash\,?\alpha$. This sequent has no proof in MELL. For any of the three kinds of types, if the focus accepts a scalar, that scalar is a uniform point of the sequent. This obstruction concerns the lifts of this particular exponential.

[III, Theorem 7.11](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s7-copying.tex#L485-L528) · [Lifts](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s7-copying.tex#L629-L644) · [Point rigidity](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s7-copying.tex#L952-L979) · [Soundness and obstruction](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s7-copying.tex#L1068-L1140)

## Resources

Finding a family of tests leaves three questions about cost. In the stellar model, **test number** measures how many experiments define a collection of points. **Representational rank** asks how many variables a clause needs if we must preserve the verdicts of all tests. **Decision complexity** measures the work needed to answer a specified question about a finite programme. One test can itself have infinitely many clauses, so a bound on the first cost gives no automatic bound on the other two.

### How many tests?

Suppose the focus accepts $[\,]$ and the wire is closed. Paper III turns the proof of the closed-wire theorem into a family of tests. Each has the form $z\circ p\circ h$.

1. The map $h$ leaves one block of a switching open, possibly after transforming the leaves.
2. The probe $p$ maps the block to the two ends of a wire.
3. The test $z$ accepts the wire. The question is whether it accepts the image of the candidate.

At the exact focus there is also a direct numerical bound. Take a unit-free MLL sequent with $n\ge1$ atomic leaves, $n$ dual leaves and $r$ par connectives. Each par makes one binary choice in a switching. At most $3n+9$ tests together with at most $2^r$ switching tests single out the proof-net series among **all** series at the interface.

How does this fit with the failure of tight types? Taking the polar of this particular family of tests gives one tight type whose points are exactly the proofs. Interpreting a formula with tight connectives and varying its atomic types is a different construction. The two need not agree.

For an arbitrary closed collection of points, the **test number** is the least cardinality of a set of tests whose polar is that collection. With infinitely many symbols available, at each of the five foci there is a tight type on just one positive symbol with test number $\aleph_0$. Even a one-port interface can require infinitely many tests.

**What happens under tensor?** A finite presentation uses finitely many generating points and finitely many defining tests. Of the five foci, only support preserves finite presentations under tensor in general. For closed predicates on disjoint interfaces with finite test numbers $m,n$, their tensor at the support focus needs at most $mn+m+n$ tests. The bound is attained for every $m,n\ge1$. At each other focus two finitely presented tight types can have a tensor with no finite test basis.

[III, Theorem 5.25](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L1492-L1520) · [Corollary 5.29](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L1681-L1694) · [IV, Theorem 8.4](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s8-types.tex#L182-L245) · [Finite presentations](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s8-types.tex#L345-L374) · [Theorem 8.6](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s8-types.tex#L421-L445) and [proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/app-proofs-types.tex#L240-L285)

### The variable bound

A **binary clause** $[a^-(t),b^+(t')]$ (a *flow* in IV) is balanced if each variable occurs once in each term at the same depth. Its rank is the number of distinct variables. Compose two balanced clauses of ranks $k,\ell$ with disjoint variables and unifiable middle terms. The composite is balanced, and for positive $k,\ell$ its rank is at most

$$
\max(k,\ell,k+\ell-2)
$$

If either rank is zero the composite is ground. The bounds are sharp. With two variables per clause we can compose as often as we like and stay within two. With three, even one composition can reach four.

How big can the difference become? Paper IV builds a programme called the *scanner*. For each $D\ge1$ it uses $4D+3$ balanced binary clauses of rank at most three. Its sole accepted interaction up to isomorphism is a path through $5\cdot 2^D-2$ clause instances. The residual has rank $2^D$.

**Could a smaller representation pass exactly the same tests?** Add the residual to a more general rank-one clause of which it is an instance. Give both clauses positive finite weights. The ground relation stays the same, just as it did for the wire with an extra clause. Among presentations by finitely many binary clauses, possibly with an empty list, the least rank preserving all test verdicts is

| Observation | Least rank for the same verdicts |
| --- | --- |
| Finiteness, geometry of interaction, unit total weight or exact | $2^D$ |
| Support | $1$ |

This gives a family in which losing multiplicities changes the size of the smallest observable representation by an exponential factor in $D$.

[IV, composition bound](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s3-composition.tex#L31-L69) · [Scanner](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s3-composition.tex#L210-L239) · [Rank at the five foci](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s4-focus.tex#L1591-L1634)

### The cost of deciding

Now vary the whole input programme. Take a finite list of balanced rules $[a^-(t),a^+(t')]$ on one symbol over an infinite set of symbols. Terms are explicit trees. Weights are nonnegative rationals written in binary. Execute on $a$ without an external test. The entries below give the classes for which the problems are complete.

| Maximum variables per rule | Existence | Finite total weight | Positive finite total weight |
| --- | --- | --- | --- |
| 0 | NL | PL | PL |
| 1 | P | PosSLP | PosSLP |
| 2 | PSPACE | PSPACE | PSPACE |
| Fixed $k\ge3$ or unrestricted | EXPSPACE | EXPSPACE | EXPSPACE |

Existence asks whether any interaction is accepted, regardless of its weight. The reductions use logarithmic space for NL, PL and P, and polynomial-time many-one reductions elsewhere. PosSLP asks whether an arithmetic straight-line program outputs a positive integer.

The jump from two variables to three occurs for all three decisions. The lower bounds from rank two onwards already hold for deterministic programmes with size-preserving rules.

[Aubert, Bagnol, Pistone and Seiller](https://arxiv.org/pdf/1406.2110) relate nilpotence of balanced wirings to acyclicity in a finite graph and characterise logarithmic space using fixed observations on encoded words. Here the whole programme is input. Paper IV constructs a finite set $K$ of ground terms supporting all solvable cyclic words. For its weighted step matrix $\Omega$, the total weight $M$ is finite exactly when the spectral radius $\rho(\Omega)$ is less than one. When it is finite,

$$
M\le -\log\det(I-\Omega)\le |K|M.
$$

Why bounds instead of equality? As in the [identity and swap example](#counting-witnesses), one symbolic cycle can have several ground witnesses. The matrix counts the witnesses. It still detects the threshold for convergence.

[IV, spectral criterion](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s5-automaton.tex#L369-L399) · [Theorem 6.6](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s6-deciding.tex#L323-L375) and [proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/app-proofs-deciding.tex#L1216-L1240). Selected steps have Lean proofs. The complexity classification relies on the manuscript argument.

### Equality on points

The preceding decisions restrict the syntax of the programme. What if we restrict the number of inputs and outputs instead?

For two fixed compatible types, one with a single input point and the other with two possible outputs, agreement of maps on every point is already undecidable. A finite programme of unit weights sends the input to the nonzero output exactly when a given deterministic two-counter machine halts. Equality with the zero map is therefore co-r.e.-hard at every focus. The difficulty here lies in computing a general typed map even on that one input.

[IV, fixed types and Theorem 8.14](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/s8-types.tex#L1007-L1085) · [Proof](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/resources/sections/app-proofs-types.tex#L1232-L1272)

## Open problems

We began with the wire as a term and as a diagonal table. Their contractions obey the same staging law. The determinant calculation showed how a change of coefficients can matter. The closed-wire theorem raises the corresponding question for logic.

### Proof recognition beyond stellar resolution

In [relational contraction](#relations-and-tensors) over a shared finite set, the identity wire is the diagonal relation. Each clause is a nonempty table. Within a table we ask whether a matching row exists. Across connected interactions we add weights.

Compare **one table** of all rows $(a,a,b,b)$, where $a$ and $b$ are bits, with **two separate wires** joining the first pair of ports and the second pair. Give each clause weight one. Both descriptions impose the same equalities.

Test each port with a separate clause requiring the value zero. Give the four clauses weights $1/2,1,1/2,1$ in order and require every port to be linked. The table gives one connected interaction of weight $1/4$. The wires give two connected interactions, each of weight $1/2$. Accepting only the empty result of weight one therefore accepts the two wires and rejects the table.

This experiment distinguishes just two candidates. Under what assumptions would isolating the diagonal wire suffice to recognise exactly the proof nets of **every** unit-free multiplicative formula, as in the [closed-wire theorem](#one-wire-and-all-formulas)? In particular, can one replace the uses of term unification in Paper III by conditions that hold for arbitrary Boolean tables?

### Tight types

Suppose a focus accepts precisely the scalars $2^n[\,]$ for integers $n\ge0$. The wire is closed there, so interval types characterise the proof nets of unit-free MLL. Do tight types characterise them too? This focus lies outside the five in the opening example.

Here the execution model stays fixed. The issue is whether requiring each side of a type to be the full polar of the other still leaves enough interpretations to detect every nonproof.

[III, Proposition 5.17](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s5-proofs.tex#L1064-L1101) · [III, §8, tight types](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s8-scope.tex#L293-L315)

### Finite tests and the logical units

At the support focus, interpret each atom by a tight type whose points are determined by finitely many tests. A unit-free formula preserves this property for every such interpretation if and only if it contains no dualised atom. What changes if we allow the units $1$ of tensor and $\bot$ of par? Paper III singles out two open cases, $\alpha^*\wp 1$ and $\alpha^*\otimes\bot$.

[III, finite tests for tight types](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/logic/sections/s8-scope.tex#L327-L350)

### Plain contexts

Fix the private symbols $H$ with infinitely many symbols outside $H$. Suppose two programmes give the same counts and weights after execution on all symbols beside every plain context for $H$. Such a context has ordinary clauses with trivial groups, labelled by themselves. Must counts and weights still agree beside every enriched context for $H$?

For weights, the plain contexts already suffice under the local finiteness and literal hypotheses of [the full abstraction theorem](#what-contexts-can-distinguish). An answer would tell us whether the extra symmetries available to an enriched context ever give it more power to distinguish programmes by counts and weights together.

[I, plain programmes](https://github.com/synthetic-research/transcendental-syntax/blob/4183ee317a90b89de07af886f82f630c1dcf3477/tex/structure/sections/s3-remember.tex#L243-L254) · [I, Question 9.7 and special cases](https://github.com/synthetic-research/transcendental-syntax/blob/2fd72477da21f934b09355c7b155b30f43776ab4/tex/structure/sections/s9-conclusion.tex#L329-L353)

---

[Manuscripts](../README.md#manuscripts-and-sources) · [Citation](../README.md#citation) · [Readings of the sources](README.md#readings-of-the-sources) · [Formalisation and reproducibility](../README.md#formalisation-and-reproducibility)
