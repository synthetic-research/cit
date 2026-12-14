# C4 — Infinite test bases in native observational types

Status: hand proof; not independently reviewed or Lean certified. This answers negatively the unrestricted finite-tests question, including for some types built by a unit-free multiplicative connective at the finiteness and GoI foci. It is not a classification of all finitely generated types.

## Pinned sources

Part III at 977e7271efebc8f8e459d84972f76e1eaeb6ff3e:
- [Open problems, Finite tests for types](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/limitations.tex).
- [Syntax, series at 1, execution and Prog](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/interfaces.tex), Definitions Syntax and Series at 1, Lemma Execution at 1, Theorem A compact closed category.
- [Foci and tight types](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/constructions.tex).

Use the full category of series at 1, with coefficients in [0,infinity], 0*infinity=0, and arbitrary support. In particular coefficientwise finite does not imply finite augmentation. The native term grammar has constants and pairing, so c_0=nil, c_(n+1)=(nil,c_n) are distinct ground terms even with a finite symbol set. Fix one positive port a.

## 1. Coordinate tests

Write p_n=[a+(c_n)] and d_n=[a-(c_n)]. For w in [0,infinity]^N let P_w=sum_n w_n p_n. On these points, execution of d_n with P_w has exactly the two-instance class with the matching ground argument when w_n>0, and no class otherwise. It has residual [], trivial automorphism group and weight w_n. There are no accepted singleton literals or larger connected classes: all vertices have degree one. Thus d_n ∘ P_w = w_n[].

At F_fin use t_n=d_n. At F_GoI use t_n=[]+d_n, adding the single independent empty scalar clause. Hence the respective readings are w_n and 1+w_n, and at either focus P_w passes t_n iff w_n is finite.

Let T={t_n | n∈N}, U=T^perp and X=U^perp. By the polarity identities (a polar is closed), (R,U,X) is tight, where R is the one-port interface. Its intersection with the unary slice is exactly the coordinatewise-finite vectors, not merely the finitely supported or summable vectors. The definition permits infinity as a coefficient and admits every finite-coordinate vector, with no uniform bound.

## 2. Nonnegative power-series lemma

Let M(w)=sum_(j in J) b_j product_n w_n^e_(j,n), with b_j>0, finitely supported natural-number exponents, nonnegative extended sum, and zero-coefficient terms omitted. If M(w)<infinity for every vector w with all coordinates finite, then only finitely many distinct coordinates occur in its positive monomials.

Proof: M(1)<infinity implies each b_j is finite. Suppose the union of supports is infinite. Inductively choose j_k with an exponent on a coordinate n_k outside the union of supports of previously chosen monomials; in particular the j_k are distinct. Start with all coordinates 1. At step k increase only coordinate n_k to a finite number >=1 large enough that b_(j_k) w_(n_k)^e_(j_k,n_k)>=1; this is possible since its exponent is positive. All other factors are >=1, and later choices never decrease any coordinate. In the resulting vector, each coordinate is changed at most once, hence finite. Every chosen monomial contributes >=1, so the sum is infinite, contradiction. No countability of J is needed; a countable subsequence suffices. Conversely finite variable support alone need not guarantee finiteness for all finite w, since degree growth can cause divergence. We use necessity only.

## 3. Why this lemma applies to arbitrary native tests

For any fixed test x:R→I, use Lemma Execution at 1(1) to present P_w+x by disjoint source indices (one for each unary p_n and each nonzero configuration of x). Keep all p_n indices, even those assigned coefficient zero, using the zero-weight convention; classes themselves do not depend on w. Each accepted interaction has finitely many instances and a groupoid weight
  (product of fixed test-source weights)/|Aut Γ| * product_n w_n^(number of p_n instances).
Thus the augmentation at F_fin, and the empty-configuration coefficient at F_GoI (restrict to the classes with that residual), are sums of nonnegative monomials with finitely supported exponents. Discard zero coefficients. At w=1, passing requires the selected sum finite, so all its coefficients are finite. No reliance on term-grounding multiplicities, no summing over substitutions, and no assumption that x is a finite programme, unary, plain-free or of bounded arity. Accepted classes and residuals depend on the syntax and links, not on w. In this unary example nontrivial connected interactions are stars centred at a test clause, but no explicit star coefficient enumeration is needed.

If x∈X then x passes every P_w with finite coordinates. The lemma implies its selected measurement depends on at most a finite set D_x of coordinates (including positivity for F_GoI, which is a condition on that same measurement). This statement also holds on extended vectors, since the class formula has no variable outside D_x after zero terms are removed and uses the prescribed extended arithmetic.

## 4. No finite test basis; sharp cardinality

Suppose finite B⊆X satisfies B^perp=U. The union D of the finite D_x for x∈B is finite. Choose k outside D. Compare the all-ones vector w with w' that is all ones except w'_k=infinity. The selected measurement of each x∈B is identical on these two vectors. P_w passes every x∈B; therefore P_w' passes them as well. Yet P_w' fails t_k, so P_w'∉U. Contradiction.

Even if B is not initially required to be a subset of X, equality B^perp=U forces B⊆U^perp=X. Hence no finite family of ANY legal tests generates this U. The countable family T does, so the least generating cardinality is exactly aleph_0 at both foci. This is not a claim about finite proof-net selection.

## 5. The obstruction persists for a formula built by tensor

This addresses the narrower wording of the open problem concerning types constructed from atomic interpretations. Let S be a fresh one-port interface disjoint from R (copies are allowed), and V=cl({0_S}) its tight point predicate generated by the zero programme. The tensor type has points W=cl({u⊗v | u∈U,v∈V}), as in Part III. Use the actual programme f=id_R⊗0_S:R→R⊗S, identifying R⊗I with R. Then f∘u=u⊗0_S.

We claim f^{-1}(W)=U. Inclusion of U follows immediately from the tensor generators. For the reverse, take u∉U. Some t_n fails u. At F_fin this means infinite augmentation. At F_GoI it means infinite empty coefficient, not zero, since t_n includes the independent scalar [] whose weight survives. Let q:S→I be zero at F_fin and [] at F_GoI. By definition of V, q passes every v∈V (it passes 0_S). The test t_n⊗q passes every tensor generator: by independence and the tensor law for scalar composition, the two scalar outcomes add, and both finite augmentations (respectively positive finite empty coefficients) sum to a passing value. So t_n⊗q belongs to W^perp. On u⊗0_S, its chosen reading is infinite, so it fails. This proves the claim.

If W admitted finite tests B, the finite legal tests {b∘f | b∈B} would define U, by associativity and the claim. Contradiction. Thus even the type of a unit-free formula X⊗Y under the specified tight atomic interpretation admits no finite test basis. This does not use additive connectives, a completion, or alternative models.

## 6. Scope and remaining questions

- Full extended series and arbitrary point support are essential to this argument. It does not settle finite test generation relative to finitely supported, finite-total-weight or exclusively finite-coefficient point fragments.
- The exact-one and exact-empty foci impose equality rather than finiteness; the coordinate construction does not answer them. The support focus is also open here.
- The manuscript's result singling out proof nets by finitely many tests is unchanged. Our counterexample concerns semantic types, not proof-net recognizers.
- The diagonal lemma is elementary. No literature priority claim, no independent review, no Lean certification, no changes to manuscripts or main. Next: classify finite testability for specific atomic interpretations and at exact-one/exact-empty; examine whether restricting to finite presentations retains the desired logic.
