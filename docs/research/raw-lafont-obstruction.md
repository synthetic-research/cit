# C3.2 — No cofree commutative comonoids in raw Prog: a constant-wire obstruction

Issue #671, 2026-12-14. New hand proof, not Lean-certified or independently reviewed. Sources: [Part III, exponentials at 977e7271](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/exponentials.tex), especially Surviving clauses, The exponential is not cofree, and No cofree comonoids; [Prog/identity/at-one laws](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/interfaces.tex). Follow-up to [C3.1](raw-comonoid-normal-forms.md). This replaces the essential infinite-weight witness of the existing Karoubi-only no-cofree proof with an ordinary finite unit-weight copying comonoid endomorphism. It settles the explicitly open raw Lafont question, not the raw linear exponential comonad question.

## 1. Finite witnesses

Work in raw Prog or Kar(Prog); write I for its actual tensor unit with zero-series identity. Choose a one-positive-port interface Y, with fresh copies of the port y as necessary. Let

    d = [y^-(x)] : Y -> I
    Delta = [y^-(x), y_1^+(x), y_2^+(x)] : Y -> Y tensor Y

be the ordinary copying comonoid C from the pinned manuscript, all weights 1. Fix any ground term b (the designated nil suffices). Define

    d_b = [y^-(b)] : Y -> I
    k = [y^-(z), y'^+(b)] : Y -> Y.

Here z is a variable, independent of b. The target copy of k is identified with Y by the usual relabelling. The generic drop d and specialized drop d_b are distinct configuration classes (variable renaming never turns a variable into a constant).

The following equations hold exactly, not just up to observational equivalence:

    d k = d_b k = d,
    Delta k = (k tensor k) Delta,
    k k = k.

For the first equality the complete matching has one k instance and one drop instance; the selected argument of k is b, which unifies both with x and with b. The residual is its fresh input variable. For the duplication equation on the left, one k supplies b to Delta, producing the generic input and two output b literals. On the right, the two k inputs unify independently with Delta's shared variable; their output arguments are both b, and the original generic input stays generic. Each graph is a tree with forced positions, trivial automorphisms, and weight 1. There are no other connected complete graphs because the one-literal endpoints are leaves. The idempotence equation is another one-link tree. Thus k is an endomorphism of the ordinary copying comonoid C in raw Prog, and remains so in Kar(Prog). The idempotence of k need NOT be split and is not needed in the contradiction.

## 2. A support reflection property for constant wires

For any h:Y->Q (where Q has underlying interface W), if the coefficient of d=[y^-(x)] in h k is positive, then h has a positive clause with no W literals.

Indeed compute h k with distinct source indices. Each k instance has exactly one literal on the executed interface, so every positive accepted connected interaction is centred on one h clause E, with one k instance attached to each selected input literal of E. A k-only component cannot close; an E with no selected literal is a singleton. Positive coefficients are nonnegative sums of finite-interaction class weights, so a positive coefficient has a positive contributing class. No W literal is selected, and each survives substitution as a literal on W. No k clause contributes a W literal. Hence a class with residual d has an h centre without W literals. More precisely, E has one input literal and no plain items, because each input consumes one k leaf, and each leaf leaves one input literal; plain items survive. The conclusion does not require all h clauses to be ground-compatible with b, or any injectivity of specialization on term arguments.

If h is a morphism of comonoids C->(Q,omega,delta), the surviving-clauses lemma gives

    omega h = d,
    h(E) <= (omega h)(E) = d(E)

for every E without W literals. Thus any such positive E is exactly the generic drop d (up to variants). Combining with the reflection property, positive d coefficient in h k forces positive d coefficient in h. In fact the coefficient of d in h k equals that in h for a comonoid morphism, since the only possible centre is d, and its one k leaf is uniquely linked with weight 1. The positivity version suffices.

For every morphism c:Q->A, surviving clauses now imply (c h)(d)>0. This works without any assumptions on the comonoid Q, its weakening, the support or size of h, or whether Q is a split idempotent object.

## 3. No cofree object on any object

Let A be any object of raw Prog or Kar(Prog). It has an underlying point a:I->A (raw: the zero series; Kar: e_A composed with the zero series, fixed by e_A). Suppose (Q,omega,delta), c:Q->A were cofree. Only its universal property at the unit comonoid and the ordinary copying comonoid C will be used.

Lift a to a comonoid map u:I->Q with c u=a. Since the counit d:C->I is a comonoid map, g=u d is a comonoid map C->Q. Its underlying series is d+u, as composition over I executes nothing.

Let

    f = a d = a+d,
    f_b = a d_b = a+d_b.

These are distinct arrows Y->A, with f_b(d)=0; the point a contains no y literals (source and target interfaces disjoint). In Kar(Prog) both are well-typed by composition with the fixed point a. Let h:C->Q be the putative unique comonoid lift of f_b, so c h=f_b.

Now c h k=f_b k=a d=f=c g. Both h k and g are comonoid maps from the SAME ordinary copying comonoid C, so uniqueness at C gives

    h k = g = d+u.

In particular (h k)(d)=1. Section 2 forces h(d)>0 and hence (c h)(d)>0. But c h=f_b has d coefficient zero. Contradiction.

**Theorem.** No object of Prog, and no object of Kar(Prog), has a cofree commutative comonoid. Neither is Lafont. The unit and every interface are included. It is enough to demand the universal property at the unit comonoid and one ordinary copying comonoid. The existing infinite-weight comonoid Y_infty of Part III is unnecessary for this result.

All probe maps d, d_b, k, Delta have one clause of weight one, a single ground term is sufficient, and the argument uses no infinite weights, sums, or saturation witnesses as essential ingredients. Candidate lifts themselves are arbitrary extended nonnegative series, and for arbitrary Kar objects the chosen a may have infinite coefficients. The theorem also obstructs a cofree property in any composition-closed finite-weight variant retaining these witnesses, points and positivity/survival laws. We do NOT assert that finite-support or finite-weight programmes by themselves form a category: closure under execution is a separate question. For raw A the original arrows f and f_b can both be chosen to be single unit-weight drop clauses by taking a=0.

## 4. A stronger natural-lift formulation

Let M be a subcategory of commutative comonoids containing the actual unit and C, including the maps d and k and their compositions (e.g. any full such subcategory). Fix Q in M and c:UQ->A, where U forgets the comonoid. Even a natural section of

    Hom_M(-,Q) -> Hom_Prog(U(-),A),   g |-> c g

cannot exist (similarly in Kar(Prog)). A section is a choice of a lifting map for each f, not necessarily a unique lift; naturality means the chosen lift of f composed with any source comonoid map is the lift of the precomposed arrow.

If such a section existed, choose u as its lift of a from I. Naturality along d says the chosen lift of a d is u d. Naturality along k says the chosen lift of f_b k is h k, where h is the chosen lift of f_b. Since f_b k=a d, the same equality h k=u d follows, giving the preceding contradiction. Thus this is an obstruction to natural lifting itself, not just to uniqueness. The manuscript's relative/new-Lafont construction uses the cartesian comonoids, which exclude C (its counit is d, not zero); hence there is no contradiction.

This still does NOT forbid a linear exponential comonad. Such a comonad need only provide the relevant promotion maps and comonoid structure on its coalgebras, not functorial lifting from every raw commutative comonoid, or from the ordinary copying comonoid in particular. Indeed the explicit exponential on Kar(Prog) remains valid. The raw exponential question (without !I iso I) is left open. Do not infer it from the non-Lafont result.

## 5. Typed corollary

In the three categories of the [types pilot at 50961264](https://github.com/synthetic-research/transcendental-syntax/blob/50961264c06dafa0c87861db46a980c7b78819b6/tex/types-pilot/sections/types.tex), at all five foci the raw bottom type on Y is B_Y=(Y,false,true): the [closed-scalars proposition](https://github.com/synthetic-research/transcendental-syntax/blob/50961264c06dafa0c87861db46a980c7b78819b6/tex/types-pilot/sections/observation.tex) makes it tight and hence interval/compatible. Every underlying arrow out of B_Y is a type map, by the two map conditions (point condition vacuous, test condition target true). Consequently d, Delta and k are type maps to the actual multiplicative unit, B_Y tensor B_Y, and B_Y, respectively. Their comonoid equations hold because the forgetful functor is faithful and monoidal. Call this typed comonoid C_B.

Let A be any type admitting at least one typed point a:1->A, where 1 is the multiplicative unit type. If a cofree comonoid on A existed in that type category, use its universal property at the unit comonoid and C_B, with f=a d, f_b=a d_b. Both are type maps: their source is B_Y, and a is typed. Forgetting the resulting lifts to Prog gives exactly the same contradiction as Section 3. In particular A=1 admits the identity typed point, and therefore none of these three categories is Lafont at any of the five foci. This does not establish failure of cofreeness on types having no typed point. The same argument works for tight types over Kar(Prog) whenever the bottom type on raw Y is closed and the monoidal structure and map conditions are the pinned ones (in particular the three original foci). The argument does not need every split interface to have a bottom type. It does not claim typed cofreeness fails on every object of these categories or rule out typed linear exponential comonads.

## 6. Evidence and next gate

The proof is short enough for focused independent review. Falsification targets: (i) k is a comonoid endomorphism under the exact matching and variant conventions, (ii) positive residual d in h k really reflects a positive W-free h clause, (iii) the surviving-clauses inequality under the counit and dereliction, (iv) the type-bottom argument uses the actual tensor unit and map conditions. These are checked against the pinned manuscript in this note but are not newly mechanized. No numerical verification was performed or needed for this exact symbolic proof. No priority claim: this is a new derivation within our research, not an exhaustive comparison with other non-Lafont categories. No main or manuscript edits.

The raw Lafont question can now be marked addressed by hand proof; the existing Kar-only theorem can eventually be strengthened/replaced after verification. Relative cofreeness on the cartesian comonoids and the positive Kar exponential are unchanged. Next priority should be independent verification/formalization of this small obstruction before pursuing the still-open raw linear exponential question; no need to classify all raw comonoids for the Lafont result.
