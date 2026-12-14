# C3.1 — Raw comonoids: counit normal forms, group-like points, and coupled examples

Issue #671, 2026-12-14. Hand proofs, not Lean-certified or independently reviewed. Follow-up to [C3](exponential-obstructions.md). Sources: [Prog, identity and at-one laws](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/interfaces.tex), [one-output subcategory K, No right adjoint without splitting, and comonoid examples](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/exponentials.tex). All work is in raw Prog, not Kar(Prog). We classify special classes and give a counterexample to a naive separated classification. The two general raw exponential questions remain open.

## 1. Notation and positivity

Use R for the input interface and R_1,R_2 for the two disjoint output copies, with signs inherited from R (input signs reversed). Write W_i for the generic identity wires from R to R_i; they have coefficient 1. For a port a let

    drop_a = [a^-(x)]
    copy_a = [a^-(x), a_1^+(x), a_2^+(x)]

where displayed signs assume a positive port; reverse as required. All clauses are configurations modulo the manuscript's variants, and positive classes are counted with nonnegative extended weights. No cancellation. A generic unary test has a fresh variable argument and no plain items. At-one aggregation and index splitting are those of the manuscript. A weight-zero clause is ignored.

For any f:X->R, (0 tensor id_R) composed with f (with the appropriate output copies) deletes the clauses meeting the output being closed with no partners, and merely relabels survivors by wires. This follows from the identity and surviving-clauses lemmas. The scalar zero here is the zero series, which is the unit identity, not an absorbing zero arrow.

## 2. Zero weakening: exact form and group-like points

Suppose omega=0. Both counit equations hold iff

    delta = W_1 + W_2 + H,

where every positive clause of H has at least one literal on each output copy. Proof: the two zero-test projections keep exactly the clauses without literals on the discarded copy and relabel the other. Equality with id_R forces exactly the generic wire series in each of the two disjoint one-sided parts. The part missing both outputs must vanish. Conversely the displayed decomposition gives the counit equations. This theorem concerns counitality; H must additionally satisfy symmetry and coassociativity to give a commutative comonoid. It can have arbitrary input multiplicity and plain items subject to these remaining equations.

Let C_X be the canonical cartesian comonoid on X from the one-output category K (zero weakening, independent wire diagonal). For f:X->R to be a comonoid map C_X->(R,0,delta), it is necessary and sufficient that

(i) every positive f clause have exactly one literal on R;
(ii) no positive H clause can have every input literal matched simultaneously to a fresh positive f instance at its sole R-output, with solvable joint equations. For input-free H clauses the empty matching qualifies.

Proof: weakening forces every f clause to have at least one R literal. The RHS of the duplication equation (f tensor f) composed with the canonical diagonal of X is f_1+f_2. Indeed the two source-wire copies are independent on the executed labels and relabel f; this also accounts for source-free f clauses. It has no clause on both R_1 and R_2. A clause of f with at least two R literals can be matched to W_1 and W_2, choosing at least one wire of each, yielding a positive mixed residual (fresh generic wires impose no constraint). Hence f has exactly one output. Now every f instance in a complete interaction on R has degree one. Any connected graph containing a delta instance is a star at one delta clause, because f leaves cannot connect two delta instances. W_1,W_2 contribute exactly f_1+f_2, with the identity law including multiplicities. An H-centred star exists iff the matching in (ii) exists; its residual touches both copies, since they are not selected, and has positive weight. All accepted classes are of these forms, including an input-free H singleton. Nonnegativity and the absence of mixed clauses on the RHS prove the iff. No use of cancellation or subtraction at infinite weights.

For X=I this is the exact group-like point criterion for every zero-counit comonoid, not just the cartesian ones. Group-like points are the one-output points whose support cannot activate H. In particular if H has an input-free clause there are no group-like points at all, and if H is zero all one-output points are group-like. More generally, given a group-like point, any reweighting of its support (including deletion and infinite weights) is group-like, since (ii) is a support condition and the two wire contributions reproduce all weights exactly. This assertion does not extend to an arbitrary nonzero counit.

## 3. A family of genuine noncartesian zero-counit comonoids

Take any morphism B:R->R tensor R whose positive clauses have exactly one input and one output on each copy. It may contain plain items. Set delta=W_1+W_2+B. It is a commutative comonoid with omega=0 iff B is symmetric under output interchange and

    (B tensor id_R) B = (id_R tensor B) B

as three-output morphisms.

Proof: counitality is Section 2; symmetry is equality of disjoint clause-support parts. For coassociativity, execute two stages. Each outer clause (from delta or the other identity) has exactly one literal on the intermediate input. Each connected complete graph is therefore one inner clause with one outer instance per intermediate literal. The surviving output-copy support is nonempty. For a single output copy, the corresponding part on either side is its generic wire series. For exactly two output copies, the corresponding part is B relabelled to that ordered pair: one B stage and the other stage(s) are the uniquely chosen wires. For all three copies, the parts on the two sides are respectively (B tensor id)B and (id tensor B)B. This partition is disjoint by output-copy support, even in the presence of plain items and infinite coefficients. Compare these parts, without subtraction. This proves necessity and sufficiency.

For one port take B=lambda copy_a with any finite lambda>=0. The common three-output part is lambda^2 times the generic four-literal copy clause. Both sides contain three one-output wire clauses of weight 1, three pair-copy clauses of weight lambda, and one triple-copy clause of weight lambda^2. For lambda>0 every nonzero one-output point activates B, so zero is the only group-like point. At lambda=0 this is precisely the cartesian diagonal and all one-output points are group-like. Thus zero weakening alone does not characterize cartesian comonoids.

## 4. Generic unary weakening: exact classification of the counit equations

Fix A subset R, and assume

    omega = sum_{a in A} w_a drop_a,    0<w_a<infinity.

Let N=R minus A. No other omega clauses are permitted in this theorem. Call output copy i of a delta clause live if all its literals on that copy have labels in A (including the case of no literals on that copy).

Closing copy i against omega and leaving the other copy by identity wires has exactly one contributing star per live delta clause: generic unary tests match its selected literals independently, impose no restriction on its own variables, and multiply its weight by the product of the w_a for its occurrences on that copy. Every test instance is a leaf, so distinct delta instances cannot join; a nonlive clause cannot participate because an inactive literal has no partner. A test-only graph cannot close. The wire on the retained copy simply relabels the residual. For a live clause that residual must be precisely one generic input-output wire and no plain items. Nonnegativity makes this necessary for every positive clause, not merely the sum. Conversely these star conditions and the total wire weights suffice.

More explicitly the support has the following three disjoint kinds:
- Live on both copies: the clause is exactly copy_a for an active port a. Its two residual generic wires force the same input variable shared by both output arguments. Its weight is 1/w_a, since no other live clause can contribute that active wire.
- Live on exactly one copy: the clause contains one input literal n^-(x) and one literal n^+_other(x) on the nonlive copy, for an inactive port n. Its live copy may have an arbitrary finite list of active literals with arbitrary terms (including variables shared with x). No plain items. For each inactive n and for each choice of the live copy, the sum over these clauses of their weights times the product of active w_a for their live-side literals must be 1.
- Nonlive on both copies: each copy contains an inactive literal. Such clauses cannot contribute to either counit equation. They are not constrained by these two equations (symmetry and coassociativity still constrain them).

This is an iff for the two counit equations for the specified omega, with no coassociativity assertion for the entire class. The weighted sums include infinite support, but the coefficients of the contributing terms must yield exactly 1. In particular the one-live clauses have finite weight (every w_a positive finite); the neither-live part need not.

## 5. Strong detection forces a weighted copying comonoid

We can also remove the assumption in Section 4 that omega has no other clauses if it contains a generic unary test with positive weight on EVERY port. The previous C3 note already shows these weights are finite. Every delta clause can be matched with just the generic unary tests on either copy, so by the same residual-wire argument it is exactly copy_a for some port a. No input-free or plain-bearing delta clauses are possible. Every a has such a copy clause of positive finite coefficient: otherwise the counit composition cannot yield its wire, since a copy_b has only b input/output. Finiteness follows from its positive finite generic drop weight.

Now consider ANY positive clause E of omega. Its literal-bearing property is from C3 (or singleton survival), and every port has its generic copy available in delta. Attach one corresponding copy instance to each literal of E on the first output copy. The equations bind fresh copy variables to E's arguments, so they are solvable and the connected graph is complete on the selected copy. Its residual has one input and one second-copy literal per literal of E, with terms from E, plus any plain items. Since it contributes to the identity series, E must have exactly one literal, no plain items and a variable argument. Thus omega consists exactly of the generic drops. The coefficient equation is w_a c_a=1 for each a (one tree class, trivial automorphism). We have the exact normal form

    omega=sum_a w_a drop_a,    delta=sum_a (1/w_a) copy_a.

Conversely these are commutative comonoids: the two-stage copies on each port form one tree of weight (1/w_a)^2, and counit and symmetry hold. They are isomorphic as comonoids to ordinary coordinatewise copying/deleting, by the diagonal scaling wire map with coefficients w_a (inverse weights 1/w_a); the equations are respectively w_a=w_a and w_a=w_a^2/w_a. In particular their only group-like point is the zero series. Every nonzero point activates the generic unary test stars, and the zero point satisfies duplication because there are no source-free copy clauses. These comonoids cannot provide promotions of all scalar points.

## 6. Separated mixtures cannot be cofree on the raw unit

Let Q be the tensor of a canonical cartesian comonoid on N and the weighted copying comonoid on A, with disjoint interfaces. Its omega is that of Section 4, and its delta is the sum of the independent wire pair on each n and the scaled generic copy on each a. Then a comonoid map from C_X to Q has exactly one output per positive clause, on N only.

Proof: the weakening equation is zero on the source. Any clause with no inactive output can be fully closed against generic active unary drops, or survives as singleton if it has no output. It contributes positively, so every f clause has an inactive output. If a clause also has any active output, match each active occurrence to its generic copy and each inactive occurrence to independent wires, forming a positive star with residual touching both branches, impossible since the RHS is f_1+f_2. If it has multiple inactive outputs choose wires of both colours for the same contradiction. Hence every clause has exactly one inactive output. Conversely such clauses give the cartesian-map equations; they never activate active copy/drop. These maps are exactly K(X,N) followed by the inclusion i:N->Q of the inactive wires, which is a comonoid map.

Suppose such a separated Q with c:Q->I were cofree on I. For every raw X, cofreeness applied to C_X yields a bijection

    K(X,N) -> Prog(X,I),   h |-> (c i) h.

But Part III's theorem No right adjoint without splitting proves precisely that no raw interface and test can have this universal property at I (its proof only uses the counit at I). Contradiction. This excludes every separated mixture, including weighted copies and canonical cartesian comonoids, as a raw cofree comonoid on the tensor unit. No new proof of the manuscript's no-representability lemma is claimed. The conclusion relies on cofreeness, not merely the monoidal exponential axioms.

## 7. A coupled counterexample: separated mixtures are not exhaustive

One must NOT infer the general raw non-Lafont or no-exponential theorem from Section 6. Here is an explicit coupled commutative comonoid not in the separated clause normal form.

Two positive ports r,a, with a fixed ground term c. Use omega=drop_a, and

    delta =
      [a^-(x),a_1^+(x),a_2^+(x)]
      + [r^-(x),r_1^+(x),a_2^+(c)]
      + [r^-(x),a_1^+(c),r_2^+(x)].

All weights one. Every clause has one input and one output on each copy. The active a copy closes to its generic wire. Of the two r clauses exactly one closes against omega on the chosen copy, producing the generic r wire; the other has an r literal on that copy and is rejected. Thus both counit laws hold. Symmetry interchanges the r clauses. In each three-output association the complete interactions are trees with one original clause and outer unary-input leaves. On input a the unique residual has a(x) in all three output copies. On input r there are exactly three residual clauses: one r(x) in a chosen output copy and a(c) in the other two, all weight one. Both associations give exactly these clauses with the same coefficients; source-index multiplicities are one and all automorphism groups are trivial. This proves coassociativity. It is nonseparated in its displayed raw clause structure (no claim it is not isomorphic to some separated object). Its only group-like point is zero: any positive literal-bearing point clause can be matched to generic-input delta clauses as leaves, giving a positive residual with both output copies, whereas u_1+u_2 has none; scalar-only point clauses are forbidden by weakening. Zero is group-like because delta has no source-free clauses.

This example proves the counit-law intermediate cases are real, rather than merely algebraic possibilities eliminated by coassociativity. A full classification must handle such coupled clauses and the neither-live part. It also clarifies the gap in attempting to prove that all raw comonoids are tensor products of cartesian and copying structures.

## 8. Status, literature, and next gates

Hand proofs using the existing at-one identity, independent-part execution, and nonnegative class-weight conventions; no new Lean verification or computation. Generic unary counits (including all-live and zero-live extremes) have a precise counital classification; full coassociativity and arbitrary nonunary counits remain unresolved. Standard categorical comonoid axioms and no-cloning/no-deleting context are established (Heunen–Vicary, *Categories for Quantum Theory*, chapter 4, [DOI](https://doi.org/10.1093/oso/9780198739623.003.0004)). This is preliminary bibliographic comparison only, not a priority claim or an identification with relational comonoids. The specific target is classification of raw positive weighted stellar clauses. Next: understand coassociativity for coupled comonoids, particularly whether a comonoid admitting all promoted scalar points can be reduced to a representable one-output fragment without assuming generic unary counits. Alternatively verify C3.1 and the preceding hand proofs before further exploration. Both general questions remain open: raw Prog Lafont (even cofree unit) and existence of raw linear exponential comonad. No main/manuscript changes.
