# C1 — No additives in the raw categories, and a branch-sensitive completion

Issue #671, 2026-12-14. Hand proof, not Lean-certified or independently reviewed. Sources: [Prog and series at one, 977e7271](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/interfaces.tex), [types and maps, 50961264](https://github.com/synthetic-research/transcendental-syntax/blob/50961264c06dafa0c87861db46a980c7b78819b6/tex/types-pilot/sections/types.tex), [observation/closed scalars, same pilot](https://github.com/synthetic-research/transcendental-syntax/blob/50961264c06dafa0c87861db46a980c7b78819b6/tex/types-pilot/sections/observation.tex), [Part III open problems](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/limitations.tex). We address categorical additives, not merely lattice connectives on one interface.

## 1. Three scalar facts in Prog

For each interface R, points are ALL nonnegative extended-weight series on R. They have a zero point 0_R and greatest point T_R, assigning infinity to every configuration on R. Infinite support is explicitly allowed by the at-one definition. Write e for the scalar series with coefficient one at the empty configuration and zero elsewhere, viewed as a point on any interface. It is NOT the categorical identity of I (the latter is the zero series).

For a morphism p:P->R and a point u:I->P:
1. p composed with u is monotone in u, coefficientwise, since it sums nonnegative monomials in source weights over accepted matching classes. This is also the monotonicity argument in the proof of the at-one lemma.
2. Every scalar clause of u survives in p composed with u as a singleton accepted interaction: no literal, no link, connected, complete. In particular its empty coefficient is at least u([]).
3. p composed with (u+e) = (p composed with u)+e, by the independent-parts/module law or by retaining an additional scalar source index: its sole possible connected interaction is the singleton. Index aggregation is covered by the at-one lemma.

These hold under fixed-selection closure, including infinite coefficients. Scalar persistence, not just a lack of conventional projection wires, is the key obstruction.

## 2. No binary products, for any pair of interfaces

Suppose P with projections p:P->R, q:P->S were a product in Prog. Apply its universal property to points out of I. There exist f,g:I->P with

    p f = T_R, q f = 0_S;
    p g = 0_R, q g = T_S.

By scalar persistence f([])=0 and g([])=0. Put h=f+g. This is a legitimate point; monotonicity gives

    p h = T_R, q h = T_S,

because each output is at least its corresponding greatest point. Now h'=h+e is distinct from h (their empty coefficients are 1 and 0), but scalar independence and absorption at infinity give

    p h' = T_R+e = T_R, q h' = T_S+e = T_S.

This contradicts uniqueness of the product mediator. R,S were arbitrary (including I). Thus no pair of objects in Prog has a binary product. No terminal object either: from I to any R both 0_R and e are distinct points. By the actual contravariant self-duality, no pair has a coproduct and there is no initial object. In particular the disjoint-interface tensor cannot be an additive product, regardless of the focus.

The theorem uses the greatest point, hence the full category of arbitrary extended nonnegative series, not the finite-programme category or finite-weight-only subcategories. It does not automatically apply to arbitrary quotients, the Karoubi envelope, or restricted classes of morphisms.

## 3. The same obstruction in compatible, interval and tight types

In the manuscript categories a morphism f:(R,U,X)->(S,V,Y) is a Prog map satisfying both fU subset V and Yf subset X. At each of the five foci false is closed on every interface (the pilot's closed-scalars proposition and hypothesis of No best closing). Thus B=(I,false,true) is tight: pol(false)=true and pol(true)=cl(false)=false, hence it is also interval and compatible.

For EVERY type A on R, every Prog point I->R is a map B->A: the point condition is vacuous and the test condition's target predicate is true. Therefore if any two types A,C had a product P in any of the three categories, its projections and mediators out of B would satisfy exactly the equations of Section 2. Both h and h+e are automatically type maps from B, irrespective of the product's predicates. The same contradiction proves that no pair has a binary product. For compatible types alone no focus assumption is needed, since B is always compatible; for interval/tight use false closed on I only. No terminal object by the unrestricted maps from B; duality gives no coproducts or initial object. This is stronger than saying the usual orthogonality-category product construction is unavailable.

Theorem does not contradict complete lattices of closed predicates on a fixed interface: their meet/join universal properties quantify only over inclusions (identity-series arrows), whereas products here quantify over ALL type morphisms.

## 4. A sufficient enlargement, keeping original morphisms distinct

A standard, deliberately nonminimal option is a branch-sensitive matrix completion. For a locally small category C=Prog define Pow(C) with the same objects and hom-sets powersets of C(X,Y). Composition is setwise composition, identity singleton id, zero empty set. Associativity and units follow directly from C. Unions distribute over setwise composition, including empty unions. Crucial: the empty set is NOT the singleton containing the zero programme, which in C may produce nonzero outputs after composition.

Define Mat_fin(Pow(C)): objects finite indexed families (X_i); a morphism X->Y has entry M_{ji} subset C(X_i,Y_j). Composition

    (N M)_{ki} = union_j {g composed with f : f in M_{ji}, g in N_{kj}}.

Identity has singleton identities on diagonal and empty sets elsewhere. Block concatenation gives genuine finite biproducts: projections select the block with singleton identities and empty entries elsewhere, so a mediator is uniquely the stack of its two component matrices. The empty family is both initial and terminal. The embedding C->Mat by singleton family and singleton morphism is faithful, preserves and reflects equality of old arrows and their composition. It is not full. This completion is the familiar powerset enrichment and finite matrix construction, not a novelty or minimality theorem.

If C is symmetric compact closed, as Prog is in the manuscript, tensor of families is indexed by pairs, matrix entry tensor is the set of tensors of entries, dual is dual family and transpose with dual arrows. Interchange follows from base tensor functoriality and distributivity of setwise products over unions. Evaluation/coevaluation select equal family indices with the base evaluation/coevaluation at diagonal and empty entries elsewhere. Triangle identities follow entrywise: only matching diagonal indices contribute, and their singleton composition is the base triangle. Coherence is inherited from the base and canonical family reindexing. Hence this is a compact closed base with finite biproducts and a faithful strong monoidal duality-preserving embedding of Prog. This base embedding does not establish preservation of every logical connective of the original type categories.

## 5. Additives for the new type categories

The base now has a product P=R×S and projections pi_R,pi_S. Any focus on its new scalars gives compatible types as before. For A=(R,U,X), C=(S,V,Y) define their compatible product with point predicate

    W = {w : pi_R w in U and pi_S w in V}

and test predicate Z the ordinary union of {x pi_R : x in X} and {y pi_S : y in Y}. Compatibility follows by associativity. The two projections are maps. If f:H->R and g:H->S are maps, the unique base pairing h:H->P meets the point condition by both components and the test condition by the two kinds of tests; conversely a map to P gives component maps. This proves the universal property in the compatible category (not just an identity on points).

For tight types use the same W, which is closed because U,V are their test polars and W=pol(Z). Its tight test predicate is pol(W). Between tight types the point condition suffices by transfer; thus the product with W is universal. For intervals use componentwise products of the two closed endpoints, again closed by pullback along projections and intersection; the interval map characterization reduces the universal property to its two point conditions. For terminal types take the terminal base object, all its points and their polar (tight), or empty test predicate (compatible). For intervals the diagonal tight terminal suffices. Duality gives coproducts and initial objects. These are categorical additive connectives. No claim that the previously constructed multiplicative tensor, exponential, or full-completeness theorem automatically transports to the new type categories: their required orthogonality conditions must be checked.

For comparing foci, the new scalar endomorphisms of the singleton unit are subsets of old scalars. One possible lifted focus accepts exactly nonempty subsets all of whose members pass the old focus. Another uses existence of a passing member; both agree on singleton scalar arrows, but differ on mixed subsets. With singleton lifts of point/test predicates, old compatible type objects embed and singleton arrows satisfy the old map conditions exactly. New set-valued maps are allowed, so do not claim full faithfulness; and the singleton-lifted predicates need not be closed. Tight/interval embedding, preservation of proof characterizations, new zero semantics and the appropriate focus on mixed subsets remain open. This construction keeps original arrows as distinct singleton entries while changing the space of permissible morphisms, exactly what the obstruction requires.

## 6. Relevance and limits

Part III's existing open additives question has a negative answer if interpreted as products/coproducts in the raw categories: impossible, not merely unknown. It has a positive answer in an enlarged base via the standard matrix construction, with proof-theoretic adequacy not yet established. A more intrinsic goal is a sliced interaction category and a typed observational congruence with products, avoiding unnecessary set-valued nondeterminism. Seiller's *Interaction Graphs: Additives*, Ann. Pure Appl. Logic 167 (2016), 95–154, [arXiv:1205.6557](https://arxiv.org/abs/1205.6557), already constructs additives using sliced graphs and observational equivalence; this is the most relevant comparator, not a claim that lack of products in GoI is unprecedented. Hyland–Schalk, *Glueing and orthogonality for models of linear logic*, TCS 294 (2003), 183–231, [DOI](https://doi.org/10.1016/S0304-3975(01)00241-9), give additive lifting from a base with products/coproducts. Bibliographic/abstract and indexed-excerpt comparisons only; no proof-level priority claim. No Lean certification, no new manuscript or main edits.

Next C2: determine which observational quotient or branch/slice construction preserves the existing five foci and proof characterizations, and compare Seiller's actual congruence. Do not claim MALL reconstruction from finite products alone.
