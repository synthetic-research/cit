# C2 — Additives without identifying old programmes: finite slices and focus preservation

Issue #671, 2026-12-14. Hand proof, no Lean certification. Follow-up to [C1](additive-obstruction.md), using the pinned [Prog definitions](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/interfaces.tex), [five foci](https://github.com/synthetic-research/transcendental-syntax/blob/50961264c06dafa0c87861db46a980c7b78819b6/tex/types-pilot/sections/observation.tex) and [interval/tight tensors and maps](https://github.com/synthetic-research/transcendental-syntax/blob/50961264c06dafa0c87861db46a980c7b78819b6/tex/types-pilot/sections/types.tex). Two questions: can a quotient alone suffice, and can a smaller completion preserve the old multiplicative semantics?

## 1. No focus-preserving quotient of the raw category has binary products

Let ~ be ANY categorical congruence on Prog (same objects, quotient hom-sets) that preserves truth of F_[] and F_GoI on I->I. No condition on the fineness of the congruence, or its compatibility with addition of programmes, is necessary. These are two of the five original foci.

For a point u on R, write sc(u) for its subseries consisting of configurations with no literals (plain-only configurations, including []). Composition with the zero test of R gives sc(u), by closure. Each such configuration survives composition as a singleton, with its original weight. Thus if sc(p u)=0 then sc(u)=0. Adding e=[] to a point adds exactly e to every postcomposition, by the scalar independence argument in C1. Write T_R for the greatest series on R.

Suppose [p]:P->R,[q]:P->S form a product in the quotient. Representatives f,g:I->P of its two mediators satisfy

    p f ~ T_R, q f ~ 0_S;
    p g ~ 0_R, q g ~ T_S.

Postcompose q f ~ 0_S with the scalar-only test e on S (no literals, weight one at []). The result on the right is e, passing F_[]. Hence sc(q f)+e=e exactly, since F_[] accepts precisely e. Nonnegative coefficients give sc(q f)=0 and thus sc(f)=0. The same argument gives sc(g)=0.

Postcompose p f ~ T_R with the same scalar-only test. The right has infinite empty coefficient, hence fails F_GoI. The left has empty coefficient (p f)([])+1, which is strictly positive. It can fail F_GoI only if (p f)([])=infinity. Likewise (q g)([])=infinity.

Set h=f+g and h'=h+e. These are legitimate points with sc(h)=0, sc(h')=e. The zero test on P distinguishes h,h' by F_[]; therefore [h] != [h']. But by monotonicity (p h)([])=(q h)([])=infinity, so p h'=p h and q h'=q h as actual series, by absorption. Their classes have identical projections, contradicting uniqueness (a product pairing map must be injective, whatever their common image pair is).

Thus no pair of objects has a product in ANY such quotient, including the simultaneous five-focus contextual quotient when it is a categorical congruence. This strengthens C1. The proof does not require congruence to preserve coefficientwise order, nor h to mediate the original top pair, nor equivalence to top to imply equality as series. If the congruence respects duality, coproducts are excluded too. No terminal object: the points 0_R,e on every R remain distinct by the zero test and F_[]. By duality no initial object. These results are for the full extended series category, not finite-only categories. No claim for quotients of typed categories with restricted admissible tests or quotients preserving only one focus. An extension, restricted object/morphism class, or loss of at least one of these global scalar distinctions is necessary.

## 2. Finite formal slices, not arbitrary powersets

For any locally small category C, write N[C](R,S) for the free commutative monoid on C(R,S), i.e. finite multisets of arrows. Use brackets <f> for one slice and 0_bag for the empty multiset. Composition is bilinear:

    (sum_j <g_j>) (sum_i <f_i>) = sum_{i,j} <g_j f_i>.

Identity is <id>. Define D=Mat_fin(N[Prog]), finite families of interfaces, with matrices of finite multisets as arrows. Matrix composition uses sum over intermediate indices and bilinear composition. Tensor is the family tensor indexed by pairs, extending the base tensor bilinearly; unit is the singleton I. Duality extends by transposing the matrix and dualizing entries; cups/caps have singleton base cups/caps on matching family indices and empty off-diagonal entries. The usual matrix triangle calculation yields compact closure. Finite biproducts are concatenation, including the empty family. In particular no new infinite branching is required.

The singleton embedding J:Prog->D preserves and reflects equality, composition, tensor, dual and unit, but is not full. Zero_bag is distinct from <0_Prog> and also from <id_I>=<0_Prog> on I. The distinction is essential: the original zero series is NOT an absorbing zero morphism for composition.

Universal property: for any semiadditive category E (finite biproducts, hence commutative-monoid enriched homs and bilinear composition), every functor C->E extends along J to an additive functor Mat_fin(N[C])->E, uniquely up to the canonical choice of finite biproducts. On bags it adds the images of all slices; on matrices it uses the target biproduct injections/projections. Functoriality follows from bilinearity and the biproduct matrix law, and uniqueness follows by writing each matrix as a sum of elementary injection-arrow-projection maps. This is the ordinary free semiadditive completion of a category, not a new category-theoretic invention. If the target tensor distributes over finite biproducts and the given functor is strong monoidal, the extension is strong monoidal by distributing over the family pairs. No assertion of minimality among arbitrary categories with products but without semiadditivity.

Unlike the powerset alternative in C1, this completion distinguishes repeated slices; a bag with two copies of f differs from a singleton f. Its universal property is for nonidempotent addition. Finite powersets instead give the analogous idempotent completion. No collapse of distinct old arrows in either.

## 3. The universal focus lift and exact polarity

For each original focus F define a new predicate on the scalar bags D(JI,JI) by

    F^all(M) iff every slice s in M satisfies F(s).

This includes the empty bag (vacuous truth). For a predicate U on original points of R let Bag(U) be the finite multisets of points whose entries all satisfy U; similarly for tests. In particular Bag(empty)={0_bag}.

For any U (closed or not), on a singleton interface the polarity identity is exact:

    pol_new(Bag(U)) = Bag(pol_old(U)).
    cl_new(Bag(U)) = Bag(cl_old(U)).

Proof: composing bags of tests and points forms all pairwise outcomes, each as one slice. The universal focus says every such outcome passes. Necessity uses singleton point bags for each old point in U; sufficiency checks every pair. The empty predicates and empty bags cause no exceptions with this convention. Thus closed old predicates lift to genuinely closed predicates, not merely singleton subsets that may fail to be closed.

It follows that for each of the five foci the construction A=(R,U,X) -> J_all(A)=(JR,Bag(U),Bag(X)) sends compatible, interval and tight types to the corresponding kind, and commutes with duality. For a bag f of arrows between singleton lifted objects, f is a new type map iff each of its slices is an old type map: use singleton input points and output tests for necessity; all pairwise compositions for sufficiency. Hence the new hom-set between lifted objects is exactly the free commutative monoid on the old typed hom-set. In particular singleton typed maps are reflected, not merely preserved. This is faithful but not full, and the empty bag is now a map between every pair of lifted types.

## 4. Multiplicatives of tight and interval types are preserved

Use the same focused orthogonality construction over the compact closed category D. For closed point sets U,V write U tensor_cl V for the closure of their simple tensor products. The compatible tensor has simple products of points and the predicate of tests sending the two point predicates to the opposite test predicates, exactly as in the pinned manuscript (replace the base addition of disjoint programmes by base tensor).

For singleton lifted tight types, simple tensor products of two bags need not be every bag of old simple products: they are rectangular cross products. Nevertheless their polar equals Bag(pol_old({u tensor v})), since testing a bag of z's against any such rectangle passes iff every component triple passes, and singleton u,v suffice to check every triple. A second polar gives

    cl_new({a tensor b : a in Bag(U), b in Bag(V)})
      = Bag(cl_old({u tensor v : u in U, v in V})).

This proves tensor preservation for tight types. For closed interval endpoints U<=U', V<=V', the old upper endpoint is (U tensor_cl V') join (U' tensor_cl V). Bag preserves intersections and closed joins: for joins, take polars, using pol_new(union of Bag(U_i))=Bag(intersection_i pol_old(U_i)), then take another polar. This includes empty joins, whose bottom becomes {0_bag}. The new upper endpoint therefore agrees with the lift of the old endpoint. The lower endpoint is the tensor just proved. Unit preservation follows from pol_new(Bag(F))=Bag(pol_old(F)); duality gives par and its unit. Thus both tight and interval embeddings preserve the full multiplicative structures, with the base singleton identifications. The general compatible lift does not preserve its raw (unclosed) tensor point predicate: Bag of simple products can be larger than rectangular products of bags. Do not assert strong monoidality for this compatible lift.

For clarity, the *-autonomous proof over the new base needs no hypothesis on the original focus beyond being a predicate on scalars. In a compact closed base, transfer is associativity, and a test of a tensor is read as a curried map to the dual. The compatible tensor/currying proof from the pinned pilot consists of the same three independent conditions on f,u,v,z, so applies unchanged. For tight types closure is stable under tensor against a fixed point: given a test passing all tensors u tensor v, precompose with u to get a test of v; closure extends to cl(V); then repeat for U. Consequently closing before or after tensor gives the same closure, proving associativity via the base associator. Currying for tight types follows by testing the simple tensor generators against the tests of the target (closedness gives extension to the closure). The unit is pol(F^all), the closure of the identity point, and the same transfer establishes its tensor unit law. Duality and the tensor/par hom adjunction give *-autonomy. The interval tensor endpoint formula follows by taking the two point-to-test conditions as in the pilot; associativity follows by distributing closed tensor over closed joins (same fixed-point transfer), yielding the three upper terms (U tensor V) tensor W' joined with (U tensor V') tensor W and (U' tensor V) tensor W. Each term has exactly one upper and two lower factors. Both associations agree on those three terms. The lower endpoints associate. Currying is again the three conditions from the pilot with the additional endpoint requirements; equivalently the interval map formula and dual interval exchange convert the two endpoint maps to the same three tight maps. Unit and symmetry follow from tight ones. This proves the same interval *-autonomous structure, not just existence of tensor products. No appeal to a tight-glueing theorem without checking its hypotheses is needed.

## 5. Additive structure and its price

D has finite products. By C1's componentwise product proof, all three new type categories have finite products and coproducts by duality. In particular the tight and interval categories are *-autonomous with finite products/coproducts, hence categorical models of MALL (including units in the usual categorical sense). This is a soundness-level construction; no completeness, cut-elimination representation theorem or adequacy for proof nets is claimed. Multiplicative formulas interpreted by lifted old tight/interval atoms yield exactly the lifted original types by Section 4. Each singleton old morphism has the same membership in these types. No new singleton old arrow becomes a proof of such a formula.

But **full completeness over all new arrows fails** whenever the old proof interpretation uses only nonempty slices: the empty bag is a point of every lifted tight or interval type, and the zero morphism is a map between all lifted types. Even the interpretation of a lifted atomic type with no old guaranteed points has the empty bag as a new point. Repeated slices of an accepted arrow also satisfy the universal focus. Do not count them as new cut-free MLL proofs. The construction preserves the old distinctions on singleton arrows but does not solve the proof characterization of the new MALL calculus.

One cannot simply change F^all to require nonemptiness while retaining the polarity identity at arbitrary U. For example when U is empty and its lift is empty, the polar contains every test including the empty bag by vacuity, whereas a nonempty-only lift of the old total predicate excludes the empty bag. If the lift includes empty point bags but the focus rejects empty scalar bags, every test fails against that empty point. This shows why choosing an empty-branch policy is a logical issue, not a mere implementation detail. A focus that accepts mixed bags existentially also changes the universal quantifiers of polarity and generally does not preserve the identity.

## 6. Comparison and status

Seiller, Interaction Graphs: Additives (APAL 167, 2016, 95–154; [published author PDF](https://www.ihes.fr/~seiller/documents/articles/IG-Additives.pdf), §5.3, Props. 80–88 in the published PDF text), addresses a different issue: unchosen slice residues can be observationally invisible against the tests of a behaviour. The extracted text proves compositional congruence via the trefoil adjunction and obtains products/coproducts on a full subcategory of the quotient. This is type-relative and uses graph projects with slice coefficients/wagers, not a congruence on all raw nonnegative Prog arrows preserving our two global scalar foci. Thus Section 1 does not contradict it. We inspected those extracted passages, but screenshot requests for both the author and arXiv PDFs failed; no proof-level reconstruction of his signed-slice calculus or priority claim. Hyland–Schalk (2003), [Glueing and orthogonality](https://doi.org/10.1016/S0304-3975(01)00241-9), provides general context. Free semiadditive completion, pointwise lift of universal predicates, and general orthogonality category constructions are standard. The specific contributions to assess are the quotient obstruction for the two foci, exact transport of the existing singleton types/multiplicatives, and the unavoidable extra maps under this lift.

Next: rather than treating the finite-bag completion as definitive, investigate a type-relative sliced category with a nontrivial success/totality condition that excludes empty and spurious repeated proof slices while supporting additive pairing, or proceed to the existing exponentials/Lafont open problem. No new Lean declarations, no main/manuscript edits. A1–C2 remain hand proofs pending independent review.
