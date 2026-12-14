# B1 — Changing requirements: an exact schedule algebra

Issue #671. 2026-12-14. Hand proof and finite ground check; not Lean-certified. Source: [Part II at feea235f](https://github.com/synthetic-research/transcendental-syntax/blob/feea235fce2438ee22b35ff4c77b647cba6e9c5a/tex/algebraic-execution/sections/composition.tex), especially "Contractions selected by labels", "Staging adds multiplicities", "Exact conditions", and [contraction laws](https://github.com/synthetic-research/transcendental-syntax/blob/feea235fce2438ee22b35ff4c77b647cba6e9c5a/tex/algebraic-execution/sections/contraction.tex). Part I's privacy proposition supplies the motivating P2 obstruction. No modification of either manuscript.

## 1. Setting

Work on the labelled configuration algebra with fixed label universe L (labels up to the original renaming conventions), over a characteristic-zero field, and formal series coefficientwise. The complementary-label graph has edges e={l,l'} and each edge has a port symbol f(e). Occurrences have an immutable label and a substitutable value. The existing pair contraction laws say that disjoint jointly solvable pairs may be contracted in any order with the same residual; any later solvable pair lifts to a pair disjoint from those already contracted. Contraction removes exactly its two linked occurrences, retaining the labels of all survivors. Plain labels are not contraction endpoints.

For a subset Q of literal labels, let P_Q be the projection keeping exactly configurations with no occurrence of a label in Q. For an edge weight k:E->N define D_k as the sum of elementary pair contractions with coefficient k(e) on each pair having label edge e. This is locally finite on each configuration, locally nilpotent, and preserves the formal degree. We can work with arbitrary Q and k; an ordinary expectation on selected symbols A with requirements R is

    T(Q,k)=P_Q exp(D_k)
    Q={l in R : symbol(l) in A},  k(e)=1 if f(e) in A else 0.

Here R is a requirement set of labels, e.g. Req(O) for obligations O. Distinguish R from the actual selected set Q. The latter is all a projection reads. The following theorem concerns predetermined stages on one algebra, not an adaptive change of labels or the addition of interacting source clauses mid-stage.

## 2. The schedule normal form

For k and Q write (k|avoid Q)(e)=k(e) if both endpoints are outside Q, and 0 otherwise.

**Theorem.** For arbitrary Q1,Q2 and k1,k2,

    T(Q2,k2) T(Q1,k1)
      = T(Q1 union Q2, k1 + (k2|avoid Q1)).

In particular these operators are closed under composition without fixed requirements, covering or full-regime assumptions.

Proof. On the image of P_Q1 every pair meeting Q1 is absent. Since contraction preserves all surviving labels, this image is stable under every contraction and D_k2 restricts there to D_(k2|avoid Q1). Moreover the latter commutes with P_Q1: it cannot remove or create an occurrence of a Q1 label. The existing edge-selected contraction commutation laws (or the ordered disjoint matching argument, with pair weights) give D_k D_h = D_h D_k. Thus

    P_Q2 exp(D_k2) P_Q1 exp(D_k1)
      = P_Q2 P_Q1 exp(D_(k2|avoid Q1)) exp(D_k1)
      = P_(Q1 union Q2) exp(D_(k1 + k2|avoid Q1)).

All exponentials are finite on each basis configuration. No analytic convergence is involved.

With chronological multiplication (Q,k)*(R,h)=(Q union R,k+h|avoid Q), the abstract summary pairs form a monoid. Associativity follows from (h|avoid Q)|avoid R=h|avoid(Q union R) and distribution over addition; identity is (empty,0). The corresponding operators compose in reverse written order (chronological convention). In general the monoid is not commutative.

For the execution of a positive-degree series use Ex_(Q,k)(S)=log T(Q,k)(exp S). Since T fixes the unit and preserves formal degree, logarithm and exponential are inverse in the completed algebra. The same schedule law follows by cancellation. The claim is formal, not an unrestricted identity of numerical exponentials at one.

## 3. Deadlines and counting

For a finite schedule of selections A_j and requirement sets R_j define Q_j as above and d(l)=min{j:l in Q_j}, or infinity if none. Then the entire sequence is summarized by

    Q=union_j Q_j,
    k(e)=#{j : f(e) in A_j and j <= min(d(l),d(l'))}.

This follows by induction using the normal form, or directly: a final jointly solvable matching must remove every occurrence with finite deadline. A link assigned stage j must occur on a selected symbol and must not be later than either endpoint's deadline. Conversely any such stage assignment to the links of a final matching is valid, since disjoint contractions factor jointly solvable equations and the projection at stage j sees no occurrence required then. Choices for different links are independent; the multiplicity of that matching is the product of k(e) over its links. The residual is the ordinary joint residual. This counts stage assignments, not unifiers. A stage at the deadline itself is permitted because the contraction precedes the projection.

The fixed-requirement multiplicity theorem is recovered: a forced edge may be contracted at its first selected stage only, and a free edge at every selected stage. The new formula accommodates arbitrary predetermined changes in requirements, including decrease. Decreasing a requirement does not undo a past projection: the cumulative Q remembers it.

The ground finite check enumerated 20,538 length-three schedules over two labelled four-position ground fixtures (one shared symbol with competing pairs, and two independent symbols), every subset of initial positions, for 328,608 comparisons of sequential matching sums with the normal form. No differences. It treats selected Q as arbitrary subsets of selected labels, more general than Req(O), and keeps occurrence identity. This does not check unification, variable sharing or category/groupoid coherence; those are in the hand proof using the existing contraction laws. See the companion executable check.

## 4. Exactness on the full labelled algebra

On the full algebra over L, Q is observable by a singleton occurrence with label l: T maps it to zero iff l is in Q. For each complementary edge e choose a two-literal configuration with those labels and fresh variants of their literal arguments as values, so the pair is solvable (the same witness used by Part II's exact-conditions proof). The coefficient of the empty configuration in its image is k(e), independently of Q; the uncontracted configuration is nonempty. Over a characteristic-zero field natural coefficients are distinguished.

Hence Q intersect L and k on the realizable complementary edges of L are the exact complete invariants of the operator on that algebra. Conversely equality of these data gives equality by definition. If an abstract model cannot realize every edge or its empty residual has zero coefficient, the necessity argument does not transfer. On a restricted family of programmes further identifications may occur, as in the existing fixed-R theorem.

Two summaries commute iff for each realizable edge

    k1(e) * 1[e meets Q2] = k2(e) * 1[e meets Q1].

Idempotence iff k(e)=0 for all edges disjoint from Q. For an ordinary selection this is exactly the covering criterion.

Minimal noncommutation: one symbol, two complementary ground labels + and -, start K=[+,-]. A free stage Q=empty and a stage forcing + (or both) each have k(e)=1. Free then forced contributes 2[] (the link can occur either stage); forced then free contributes [] (the link must occur in the first). Same selected symbol and same final cumulative Q, different operators. No ordinary union of selections or bare final requirement set records this distinction.

## 5. Late obligations and contexts without new private literals

Let O<=O' be obligations with monotone requirement map Req, A a fixed selection, and Q,Q' their corresponding selected requirements. Then

    T(Q',1_A) = P_Q' T(Q,1_A).

Proof: P_Q' P_Q=P_Q' when Q subset Q'. At connected-series level Ex_(Q',1_A)(S)=P_Q' Ex_(Q,1_A)(S), because P is a unital algebra homomorphism and commutes with exp/log. At the indexed-interaction level the same operation simply restricts previously accepted classes to those with residuals free of Q'; no new links and no change of automorphism groups.

Thus if a context Y has no literal label on A (P1), but adds obligations on A, the earlier partial execution X_A can be repaired for the final obligations by a residual filter. With O'=O_X union O_Y, let F=P_Q' X_A (in weighted series) or the corresponding full subgroupoid of accepted classes (in indexed execution). Then

    (X+Y)_(A,O') = F+Y.

Indeed the final-requirement module law for factors without A literals and the late-filter identity give this. For any B, perform the remaining execution on B minus A under O'; the disjoint tower law gives

    (F+Y)_(B minus A,O') = (X+Y)_(A union B,O').

This removes P2 from the staged algorithm by adding an explicit, necessary operation, not by asserting the old uncorrected identity. It does not remove P1: an arriving A-literal could create previously unavailable links. Filtering cannot restore lost classes if requirements decrease. For example a lone required positive literal with no partner is killed, just as the zero series is; loosening requirements cannot recover which input produced zero. Therefore a functor that simply transports completed output through arbitrary obligation decreases cannot have the desired recovery property. The schedule monoid describes chronological execution, not retrospective recomputation.

An obligation-independent intermediate is the unprojected expectation exp D_A, followed by P_Q at the time the requirements are known. In formal algebra exp D_A is invertible by exp(-D_A), so it is not a compression theorem. This is a useful separation of contraction from acceptance, not a claim that all later additions can be made without recomputation.

## 6. Abstract contraction axioms: sufficient for the schedule theorem

The proof isolates a small operator fragment: a based algebra with finite immutable occurrence labels; commuting locally nilpotent edge operators that remove their endpoint labels and preserve the multiset of all other labels; projections P_Q selecting absence of Q labels (unital algebra homomorphisms, P_Q P_R=P_(Q union R)); finite weighted sums on each basis vector. On Q-free configurations, operators incident to Q vanish; the others commute with P_Q. These are enough for the schedule law and, with exp/log defined on a positive-degree completion, its connected-series form. Realizable two-endpoint witnesses and characteristic-zero coefficients are additionally sufficient for exactness. To recover the full module law one needs separation/locality for products when cross-factor pairs are absent. To recover the combinatorial correspondence to interaction groupoids one needs stronger axioms: position-level residual transport, solvability factorization, disjoint union, and coherent treatment of symmetries. We have not yet axiomatized or proved that whole correspondence from these operator axioms.

Ground matchings and the existing labelled unification model instantiate the schedule fragment (by the manuscript laws). Other models such as tensor networks or higher-dimensional interactions need actual verification, not analogy. No claim of necessity of the entire axiom list, or classification of abstract systems.

## 7. Status

Hand proof of a new exact law for predetermined changing requirements, exact operator normal form on the full labelled algebra, and a late-obligation repair under monotone growth and private-label P1. Existing fixed-requirement multiplicity results are special cases. The finite check is only a corroboration. Next: independent proof review, formalise the schedule algebra using existing Lean contraction operators where possible, and investigate the stronger abstract interaction/groupoid axioms. No manuscript edits or main changes, no priority claim. Prior work on partial actions, semidirect products and conditional projections should be checked before publication.
