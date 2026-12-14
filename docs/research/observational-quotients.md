# A2–A3 — Observational quotients and typed normal forms

Research issue #671, 2026-12-14. Status: hand proof, no new Lean certification. Sources: [Part III interfaces and at-one execution at 977e7271](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/interfaces.tex), [five foci and polars at 50961264](https://github.com/synthetic-research/transcendental-syntax/blob/50961264c06dafa0c87861db46a980c7b78819b6/tex/types-pilot/sections/observation.tex), certified CR3 [Focus.lean](https://github.com/synthetic-research/transcendental-syntax/blob/d93aaf07619fb7430247c8f61ea681e6e82fe396/contraction/Contraction/QuantitativeZeta/Focus.lean) and [contextual_normal_adequacy](https://github.com/synthetic-research/transcendental-syntax/blob/d93aaf07619fb7430247c8f61ea681e6e82fe396/contraction/Contraction/QuantitativeZeta.lean). The manuscript's execution-at-one lemma (1), including arbitrary index types and aggregation, is used as an existing hand theorem, not claimed newly mechanised. No manuscript or main changes.

## 1. Two retractions of execution

For a configuration C (finite list modulo variable renaming and position permutation), let e(C) be the list of its literals, deleting plain items. This operation is well defined on configurations. Write L(C) for the predicate that C has only literals, allowing the empty configuration.

For a series S at one define

    E(S)(B) = sum_{C:e(C)=B} S(C)
    D(S)(B) = S(B) if L(B), and 0 otherwise.

Both are additive and idempotent, with image the plain-item-free series. E is a pushforward, NOT the operation of dropping all plain-bearing clauses. D drops them, not their plain items. They fix wires and commute with port relabelling. All weights lie in [0,infinity] with 0*infinity=0.

**Theorem.** For fixed selection A under closure, E(S_A)=(E S)_A and D(S_A)=(D S)_A. These are equalities of entire residual series, with all selected or unselected literals allowed; not just equalities of scalar observations.

Proof for E: choose a representative list at each source index i. Erase its plain positions and retain its index and weight. The increasing bijection between old literal positions and positions of the erased list transports every link, and its inverse transports back. An interaction's instance set and source-index labelling are unchanged. Every link equation is unchanged after choosing the same scoped variables at each instance; variables appearing only in erased items do not occur in the equations. Solvability, connectivity, and the closure condition that every selected literal is linked are thus invariant. The same tidy principal unifier may be used on both sides; applying it and erasing commute because substitutions preserve item kind. The residual of the transported interaction is exactly e(residual of the original), modulo configuration variants. Isomorphisms are the same permutations of instances: their equality of indices and position-preserving preservation of links are equivalent under the per-index position bijections. Thus automorphism groups are isomorphic and weights unchanged. Sum over the resulting bijection of classes. Several distinct indices may now carry identical or variant erased clauses; keep them distinct during transport, then use Part III's at-one presentation invariance to aggregate their weights. This last step matters, and is not an assertion that class sets of the aggregated presentations are bijective.

Proof for D: a residual contains a plain item iff some source instance contains a plain item, since no plain position is ever linked and substitution retains item kind. Consequently the plain-free residual classes are exactly the classes whose indices lie in the retained plain-free subfamily. Restricting to those indices changes neither admissibility, solvability, connectivity nor closure; closure is independent of availability of alternative partners. Reindex by inclusion, preserving and reflecting isomorphisms and the whole automorphism group. Their residuals and weights are unchanged. All other classes are discarded by D. Sum, or equivalently zero the removed source weights and use 0*infinity=0. This argument does not automatically extend to structural maximality, where discarding a source may change obligations.

The proofs are indexwise and use sums of nonnegative terms; no finiteness of support, finite alphabet, range restriction or depth balance is required. We use the manuscript's trivial internal clause symmetry convention. No assertion about erasure of arbitrary nontrivial internal symmetry groups. Graded positive weights can be handled indexwise by retaining degrees, where formal series and pushforwards are defined; the at-one theorem here is sufficient.

## 2. Categorical consequences

Let Prog0 be the wide subcategory of Prog whose series have no plain items. Execution preserves this condition; tensor is addition and identity wires have no plain items. E and D preserve the fixed signed interface, composition, tensor, identities and the canonical relabelling coherence maps by the preceding theorem. Thus they are two strict retractions to Prog0 in the manuscript's disjoint-interface conventions (or strong monoidal with the explicit coherence identifications). If j is the inclusion, E j = D j = id. These are functors/retractions, not a claim of an adjunction. Their kernels are composition and tensor congruences. As endofunctors through j they satisfy E D=D and D E=E.

When R is fully closed, a scalar consists only of plain items, so E sends it to aug(s)[] and D sends it to s([])[]. For any point u and test x on R,

    aug(x composed with u) = ((Eu+Ex)_R)([])
    (x composed with u)([]) = ((Du+Dx)_R)([]).

F_fin and F_1 factor through E; F_GoI factors through D. In particular when both compared points have no plain items, the separating tests for these three foci can be taken plain-free without changing their entire observational equivalence. The two other foci F_set and F_[] also constrain the presence of nonempty residuals, which cannot be recovered merely by subtracting these two masses (infinity minus infinity is not defined).

## 3. Typed transport of CR3

Fix distinct ports a,b with signs minus and plus on the point interface R. Let U=(P,w,p) and V=(Q,v,q) be finite indexed two-literal presentations on R with arbitrary nonnegative extended weights and an independent empty configuration coefficient p or q. Their series are obtained by aggregating variant clauses. Tests are ALL series at one on R* (may be infinite, contain repeated literals, contain plain items or be scalar-only). Assume the certified fresh-symbol supply for weighted reconstruction. No extra balance or range restriction is needed for the CR3 ground-pair normal-form theorems.

Let W_U(s,t) be the summed matching weight of the flow part (excluding p) at the simultaneous ground pair (s,t); let S_U be its positive support; let N_U be the canonical masked weighted normal form from CR3. N_U=N_V iff W_U=W_V by indexed_normal_iff under freshness. S_U=S_V is independent of the offsets.

Sufficiency: CR3's finite_focus_all_iff, goi_focus_iff, unit_focus_all_iff classify observations for arbitrary indexed contexts and arbitrary selections, hence also plain-free typed contexts with full selection R. Use the E and D identities for all other typed tests. The at-one presentation lemma identifies sums over indexed tests with their series. In the weighted normal-form regimes use contextual_normal_adequacy; at saturation use the relevant CR3 zero-measurement result.

Necessity does NOT simply restrict an arbitrary-context equivalence theorem in the opposite direction. Check its actual separating tests. Scalar-only test d[] with full selection R yields p+d because forward flow clauses cannot close without the opposite signs and no scalar instance connects. This is the same value that CR3 obtains for its empty selection test. The ground reverse test r[a+(s),b-(t)] is correctly signed on R*, and with full R gives p+sum_{n>=1}(r W_U(s,t))^n/n. Adding d[] gives p+d plus this sum; all these tests are plain-free and legal, and r>0 finite. Use the scalar-only and reverse-probe arguments from CR3:
- F_fin: d=0 separates infinite offsets from finite. Finite offsets permit thresholds r W<1 to reconstruct every extended W, including zero and infinity.
- F_GoI: supplement 1[] to ensure positivity and reduce to finite focus. The zero test determines whether a finite p is zero.
- F_1: scalar-only tests distinguish exact p<=1 and collapse p>1. For p<1 and distinct W choose r sufficiently small on the smaller finite coefficient and d=1-p+log(1-r W_small)>=0 so it passes while the larger fails. At p=1 a reverse probe with weight one tests whether W=0. Real nonnegative supplements are allowed; not rational-only exact-unit tests.

Thus typed equivalence in the three foci is EXACTLY the CR3 equivalence on this source fragment; it is not merely one direction. The F_fin/F_1 observation is now the actual augmentation of Part III, not a renamed empty-coefficient focus.

## 4. Marked support lemma: residual information for the two additional foci

For any typed test x define B_U(x) to mean there exists a positive-weight accepted interaction with a nonempty residual. This is equivalent to some positive coefficient at a nonempty configuration (nonnegative sum). On the fully selected interface all residual items are plain, and a nonempty residual is present iff at least one test instance contains a plain item; the source has no plain items. If S_U=S_V, then B_U(x) iff B_V(x), and the positivity of empty-residual mass due to the flow/context part (excluding offset) is also the same.

Proof: take a positive accepted interaction, ground its joint unifier using one constant (free finite term algebra). For each flow instance the resulting ground pair is in S_U. Choose a positively weighted V flow that matches that same pair simultaneously. Replace EVERY source flow instance by an independently fresh instance of the chosen flow; keep all test instances and the links (the two positions match the original negative and positive positions). The ground solution on test variables and the chosen ground instantiations for each new flow solve every link equation. Connectivity and completeness are unchanged. The plain items of test instances survive, and there are still none in the flow instances, so emptiness/nonemptiness of the residual is preserved. Positive finite products of positive extended weights (possibly infinite) divided by a positive finite automorphism cardinal remain positive. This proves existence in the other direction, NOT equality of residual terms or interaction counts. Test-only interactions are unchanged; scalar offset classes are separate singletons. Apply symmetrically. For necessity use the marked ground reverse test m(s,t)=[a+(s),b-(t),c] with one fixed ground plain item c and unit weight. Its only flow-containing classes are alternating cycles, every such cycle contains the marked test, and it exists positively iff W(s,t)>0. The marked test alone has two selected literals of opposite ports and cannot form a closed interaction with itself. Hence B_U(m) iff (s,t) in S_U. Marked tests may be supplemented by [] without changing B.

## 5. All five typed focus classifications on finite flat points

Write equivalence as equality of pass/fail against all typed tests. Complete invariants, with disjoint regimes, are:

| Focus | Regime | Invariant |
| --- | --- | --- |
| F_fin | p=infinity | one class |
| F_fin | p finite | N_U |
| F_GoI | p=infinity | one class |
| F_GoI | p finite | N_U and whether p=0 |
| F_1 | p>1 | one class |
| F_1 | p<1 | p and N_U |
| F_1 | p=1 | S_U |
| F_[] | p>1 | one class |
| F_[] | p<1 | p and N_U |
| F_[] | p=1 | S_U |
| F_set | all p | S_U and whether p=0 |

For F_[] (scalar exactly []), restriction to plain-free tests is F_1, so the same invariants are necessary. Sufficiency below one follows from F_1 typed equivalence and equal B (N equality implies equal ground support). At one the same holds using equal S. Above one no nonnegative contribution can restore acceptance. This gives equality of observational equivalence relations of F_1 and F_[] on this fragment, although the individual tests' outcomes can differ.

For F_set (positive multiple of [], allowing infinity), sufficiency follows from equal B and empty-mass positivity; the latter is offset positivity OR positive flow/context contribution. Necessity: the zero test determines p=0. The marked ground reverse test with supplement [] passes iff W(s,t)=0, regardless of p (even infinity): if no matching flow, only scalar offset and supplement remain; if a match, there is positive nonempty-residual mass. Thus it recovers S_U. No saturation to one class at infinity for this focus. Magnitudes of positive weights are never needed. The marked probe is vital: an unmarked positivity test alone cannot recover S when p>0.

These additional two classifications are new hand arguments relative to the three certified CR3 scalar foci. The infinite-alphabet requirement is used for N, not for the direct support characterization of F_set: its proof only requires a ground constant and the ordinary free term algebra. Similarly all support-regime comparisons can be phrased directly in terms of S without reconstructing a canonical basis. A fixed finite signature may not admit the same minimum symbolic basis theorem.

## 6. A3: principal closures and flat rank

At fixed R and focus f, the existing Galois lemma gives cl_f({U})=cl_f({V}) iff pol_f({U})=pol_f({V}) (apply pol to closure equality; conversely take pol of polar equality). This is exactly typed observational equivalence, hence iff the appropriate invariant in Section 5 agrees, within the specified flat source fragment. Closure here is over ALL points/tests of the manuscript category; only the representatives U,V are flat. We do not claim that every principal closure has a finite flat representative.

Define r_f(K) as the minimum of the maximum per-flow resource (variant-invariant leftHoles, as in CR3) among finite flat representatives of a principal closure K, allowing arbitrary nonnegative empty offsets. For the first three foci the set of such equivalent presentations is exactly that of CR3, so its certified attainment/minimality results transport by Section 3. For F_[] it is the unit rank. For F_set it is the support rank: preserve the zero/nonzero offset flag with 0 or 1, and minimise the finite ground-support presentation using CR3's positive maximal basis under freshness. This applies even for infinite offsets. No bound for nonflat presentations, general representations or runtime is asserted.

This identifies Part IV's intrinsic flat rank as an invariant of Part III's actual principal observational closure, rather than of an externally imposed equivalence. A scanner corollary requires identifying its actual hidden residual series with an appropriate flat representative or directly transporting the existing actual scanner observation theorem; that additional application has not been checked here. No claim about all interval objects, nonprincipal predicates or full completeness.

## 7. Evidence and next gates

A2 erasure/deletion, typed transport, five-focus classification and A3 closure/rank correspondence are hand proofs relying on the pinned manuscript's at-one presentation invariance and the certified CR3 scalar classification/minimality theorems. They are not a new Lean result. Check arbitrary-index aggregation, typed supplement with full selection, marked support substitution and the exact scope of the rank minimality statements independently. Formalisation should first define an indexed literal-position equivalence and prove transport of interactions with the same group action, rather than postulate a quotient or change the existing foci. A1 remains hand-checked. No new complexity work, no main edits. No claim of novelty relative to general categorical retraction or Galois-connection theory.
