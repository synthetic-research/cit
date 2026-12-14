# Quantitative observation and cyclic measurement in syntactic interaction

Working review note consolidating CR3 and CR4.1–6 of [issue #660](https://github.com/synthetic-research/transcendental-syntax/issues/660). No new exploration, authorship decision or submission claim. This note is separate from H4's [balanced-wiring manuscript](https://github.com/synthetic-research/transcendental-syntax/tree/research/balanced-wiring-complexity). The [independent review](https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7692921135) found no counterexample but is not a substitute for external human proof or priority review.

## 1. Observable finite presentations

Fix distinct signed public ports and ordinary free finite binary terms over an infinite alphabet. A finite flat presentation consists of indexed balanced linear two-literal flows with nonnegative extended-real weights, and an independent empty scalar c. Compare orthogonal tests in the existing weighted execution calculus. Tests are arbitrary compatible contexts, with nonnegative weights, not necessarily finite flat flows. Define W(s,t) as the sum of weights of flows admitting the simultaneous ground pair (s,t). The focus conditions are finite, strictly positive finite (GoI), and exactly one (unit).

A reverse ground probe of weight q>0 gives scalar c + sum_{n>=1}(q W(s,t))^n/n. Indeed the contributing nonempty closed interactions are alternating cyclic words; the rooted words in a rotation orbit of length n and stabiliser d number n/d. Dividing their sum by n gives precisely the existing groupoid weight. For finite c the finite focus observes qW<1, and positive rational thresholds distinguish all extended W, including zero and infinity. For the GoI focus add a positive empty scalar to guarantee positivity. These are characterisation arguments, not finite-time exact real recovery.

### Canonical weighted normal form

Aggregate weights of variants. Order patterns by simultaneous pair subsumption, retaining shared variables across both endpoints. Substitute distinct fresh constants for the variables of a pattern f, fresh for the finite union of compared supports. The resulting ground pair is an instance of g exactly when f is an instance of g: decoding the fresh constants gives the reverse implication. The finite weighted zeta transform over this subsumption poset is triangular with diagonal 1, so finite coefficients are uniquely recovered. With infinite weights, keep the maximal infinite-weight patterns and discard every other pattern subsumed by one of these. Keep all remaining positive finite weights unchanged. Denote this canonical weighted family by N_inf. The infinity locus determines the maximal infinite antichain by the same fresh-instance argument; the finite zeta transform then recovers unmasked weights. Thus W_P=W_Q iff N_inf(P)=N_inf(Q), modulo variants. This uses an infinite alphabet.

**Corrected arbitrary-context argument (CR3.C).** In any contributing interaction containing deleted occurrences, replace **every** deleted occurrence by an independently fresh copy of a retained infinite-weight subsumer. Preserve literal positions, signs, ports, matching and connectivity. Compose each subsumer-to-original substitution with the original solution, using independently scoped variables. The resulting interaction is entirely in the retained programme and the same context, remains accepted with empty residual, and has infinite weight: every other contributing factor was positive. Its groupoid denominator is finite positive. Thus whenever a deleted occurrence contributes positively, both original and retained scalar measurements are infinite. Otherwise the contributing interactions are unchanged. Zero-weight contributions do not matter. This proves scalar observational adequacy, not equality of partial residuals. Aggregating duplicate labels and transporting variants require the separate colour-fibre and renaming invariance lemmas of the formalisation.

### Focus classification

| Focus | Regime | Complete invariant |
| --- | --- | --- |
| finite | c=∞ | one collapsed class |
| finite | c<∞ | N_inf |
| GoI | c=∞ | one collapsed class |
| GoI | c<∞ | N_inf and whether c=0 |
| unit | c>1 | one collapsed class |
| unit | c<1 | c and N_inf |
| unit | c=1 | ground support |

For unit, empty scalar tests first determine c when c≤1. For c<1 and unequal W, choose q small enough that the smaller finite weight gives -log(1-qW)<1-c. Supplement it by the nonnegative scalar d=1-c+log(1-qW), making the measurement exactly one. The larger weight cannot give one with the same supplement. **Corrected CR3.D:** this uses arbitrary nonnegative real test weights, not negative weights, and not rational-only exact-unit tests. At c=1 the only issue is whether any additional positive scalar is produced. Grounding preserves existence of accepted positive interactions; any joint ground-pair match can replace an occurrence with an independently fresh matching flow. Thus support suffices. Reverse probes distinguish zero from positive support. Collapsed cases follow from nonnegativity.

The intrinsic rank minimises the maximal variable count over finite flat equivalent presentations in the stated fragment. In nonsaturated regimes it is the maximum variable count of N_inf; at unit c=1 it is the rank of the support's maximal subsumption antichain; collapsed cases have rank zero. The normal form is attainable and any equivalent finite presentation must contain its necessary variants. The formal library uses a variant-invariant resource measure, in the scanner case leftHoles.

### Actual weighted hiding and the scanner

The compensated scanner at depth D has one public fine path carrying 2^D independent variables and no hidden-only cycle. Adjoin the direct broad flow, whose argument focus is one variable. Fine is a strict instance of broad; with finite positive weights both survive in the weighted normal form. Ground support sees only broad, whereas all three nonsaturated foci require rank 2^D. For D≥1 the gap is visible. The source has 4D+3 scanner clauses with at most three variables; exponential is in D, not linear bit-size of the explicit source (the review records Θ(D³ log D) bits for that source encoding). No general lower bound on symbolic compression or observation time follows.

The actual-hidden lower bound, including arbitrary contextual observations and a competing scalar offset, is certified at [c65fb20](https://github.com/synthetic-research/transcendental-syntax/commit/c65fb2022e069c6ca4e8faeb123c041cae7d9283), [strict CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/49254187470): scanner_hidden_canonical, focusRank_minimal, scanner_hidden_presentation_rank_lower_bound. The last assumes an explicit fresh-symbol supply and finite positive broad/source weights, and zero source offset. For explicit ground DAGs a broad/fine probe can be evaluated without expanding the symbolic tree: intern constructors, compare focus IDs, and compute minimum full binary depth bottom-up. This is a polynomial-bit-time matching procedure for the stated explicit-weight, ground-probe fragment, not general weighted execution.

## 2. Exact ground feedback and finite summary automata

With finitely many indexed ground reverse flows (t_i,s_i) of weights q_i, define M_ij=q_i sum_{f matching (s_i,t_j)} w_f. Matching is simultaneous. Scoped substitutions between ground boundaries are independent; expanding tr(M^n) counts precisely rooted alternating indexed words, not ground witnesses. Hence the exact scalar is sum tr(M^n)/n. It is -log det(I-M) when rho(M)<1 and infinite otherwise. Rational (I-M)x=1 with x>0 decides subcriticality; the Neumann series gives necessity, and the weighted sup norm gives sufficiency. A positive closed cycle decides positivity. For rational/algebraic weights and offset p, Hermite–Lindemann implies exact unit iff p=1 and the cycle scalar is zero. This does not extend to arbitrary real tests used in Section 1.

Local existential matches are insufficient with symbolic feedback: X→X followed by Y→pair(Y,Y) has compatible adjacent pairs but no finite closed cycle because size strictly grows. Even fixed skeletons can carry correlations through arbitrarily many edges. In a fixed k-slot skeleton with variable or ground slots, keep a partition of input/output positions with optional ground pins, or bottom. Compose by gluing the middle positions and taking equivalence closure; reject conflicting pins; existentially discard internal components. Diagonal closure decides the entire word, not just adjacency. With m distinct pins, 1+Bell(2k)(m+1)^(2k) bounds the summary state count. A deterministic weighted summary automaton gives a_n=u^T A^n v (not tr(A^n)); trim to positive-weight accessible/coaccessible states for the spectral convergence test. This finite-state argument uses nonnegativity and counts indexed words once.

## 3. Balance, cyclicity and the spectral criterion

For a finite single-selected-port degree-one two-literal programme, let a_n be the total weight of solvable rooted indexed words of length n. Then mu(z)=sum_{n>=1} a_n z^n/n, zeta(z)=exp(mu(z)). The rooted orbit and stabiliser argument applies also to one-instance loops and length-two cycles.

**Power reflection.** A word is solvable iff each positive power is solvable. Repeat a ground solution for one direction. For the other, ground a solution of w^r. Define symmetric consensus H_r on r finite ground terms: retain a common constant; if all are pairs, recurse coordinatewise; otherwise return a fixed constant. It preserves diagonal constants and commutes with pair. Apply it to corresponding scoped variable assignments across copies. Every link equation is preserved; wraparound permutes copy coordinates, which symmetry ignores. No disequalities or equational theories are admitted. Rotation invariance is reindexing. Thus the language is cyclic.

**Finite word-preserving support.** If every occurrence of each variable is at the same depth across the two sides, take H=max explicit term height and an alphabet consisting of source constants and a fallback. Truncate ground terms to height H, preserving pair constructors above the boundary and replacing deeper pairs and outside constants by fallback. For a variable at depth d, use its substitution truncated at H-d on both sides. Structural induction shows truncation commutes with every ground step. Grounding first and truncating every word position yields a finite ground state set S that preserves solvability of every indexed cyclic word. The converse is immediate.

For range-restricted rules, each index i defines a partial function on S, with 0/1 matrix T_i. Let M=sum_i w_i T_i and T_v be the product for a word v. The number of rooted closed witnesses is tr(T_v), between 0 and |S|; it is positive iff the word is solvable. Expanding the matrix product by source index gives

    a_n <= tr(M^n) <= |S| a_n.

Consequently the harmonic word sum is finite iff the harmonic trace sum is finite. This is a comparison, not equality. In general the trace counts multiple ground witnesses for the same word.

For any finite complex matrix B the absolute harmonic trace sum is finite iff every eigenvalue has modulus below one. To see necessity, write trace(B^n)=sum_j lambda_j^n with algebraic multiplicities. If the harmonic sum of the norms converges, their arithmetic averages vanish (split into a fixed prefix and a small harmonic tail). If a maximal-modulus lambda has modulus at least one, the average of trace(B^n)/lambda^n tends to zero by this bound. But the geometric averages of (lambda_j/lambda)^n tend to one for lambda_j=lambda and zero otherwise, giving a positive multiplicity. Contradiction. Sufficiency is geometric comparison. The formal proof uses Jordan–Chevalley decomposition and a semisimple eigenbasis, preserving trace and spectrum under commuting nilpotent perturbations. Nonnegative real traces are norms after complexification.

Thus mu(1)<∞ iff rho(M)<1. For nonnegative finite weights, positivity is positive-support cyclic existence. Certified at [5192190](https://github.com/synthetic-research/transcendental-syntax/commit/5192190dd3d3cc12ea04673423cb0a1bb998a4fc), [strict CI](https://github.com/synthetic-research/transcendental-syntax/actions/runs/49254966096): valueAtOne_hide_finite_iff_spectralRadius, with the explicit Fits, finite ground-state and range-restriction hypotheses. The radius is complex. This theorem is independent of H4's succinct complexity bounds.

### Exact zeta rationality (hand proof)

For general depth-balanced rules, the finite relation-product automaton accepts exactly the solvable cyclic words. Apply Berstel–Reutenauer's regular cyclic language trace theorem with the indexed rational weights to obtain a finite signed product of determinant factors; zeta belongs to Q(z).

For range-restricted rules there is also a direct exterior-power formula. For a partial-function T_v, det(I-T_v)=0 iff it has a periodic point and is 1 otherwise (acyclic partial map is nilpotent). A periodic point gives a solvable power, so power reflection and word-preserving support give a fixed point of T_v. Thus the acceptance indicator is 1-det(I-T_v). Expanding by exterior powers yields

    a_n = sum_{k=1}^{|S|} (-1)^(k+1) tr(M_k^n),
    M_k = sum_i w_i exterior^k(T_i),
    zeta(z) = product_k det(I-z M_k)^((-1)^k).

Exterior powers commute with products; all formal coefficient operations are finite. No individual signed series is assumed convergent at one. Without power reflection the determinant indicator can count periodic rather than fixed points (two-state swap). At finite mu, monotone convergence gives zeta(1)>0 finite; cancel factors at one before evaluating the rational function. For rational offset p, exact unit again iff p=1 and mu=0. This exterior identity and rationality are reviewed hand proofs, not part of the certified spectral theorem.

## 4. Boundaries of analytic and computational behaviour (hand proofs)

The typed one-stack prefix fragment admits first-return matrices E=zN+z² sum_c P_c D Q_c and D=I+ED. The unique formal solution is algebraic for algebraic weights by the implicit polynomial system at zero. Cyclic minimum-height cuts give cyclic excursion lists, with the same rotation stabilisers. Thus zeta=det D=1/det(I-E), potentially nonrational. At one, discard noncyclic excursion edges; finiteness requires finite useful entries and strictly subcritical retained SCCs. A nonnegative finite supersolution of the productive polynomial system and positive strict spectral witnesses gives an existential real decision. No polynomial-time claim. The one-state push/pop example at product uv=1/4 has finite mu=log 2 despite critical exponential growth. This contradicts extending the strict finite-state radius criterion to all symbolic feedback.

For two independent unguarded stacks the accepted rooted length-2n count is binom(2n,n)^2. Its generating function B(x) has a logarithmic singularity at 1/16 by Stirling, incompatible with a Puiseux expansion. Since z zeta'(z)/zeta(z)=B(z²)-1, zeta is not algebraic; B itself is D-finite. This is an analytic expressivity example, not a hardness result.

For a reset-excursion programme with unique ground anchor, intrinsic reset cuts and no reset-free cycles, the primitive weighted series E gives mu=-log(1-E), zeta=1/(1-E). The explicit nine-rule counter of study 4 gives E=sum_{n>=0}2^(-n-2) z^(4*2^n+n-1); E(1)=1/2 and Hadamard gaps give a natural boundary. Its measurement is computable. A different deterministic universal prefix-free machine compiler with clock and erasing reset gives E(1)=Omega_U/2, hence finite noncomputable mu=-log(1-Omega_U/2). These are different examples.

Study 5 replaces erasure/clock by a third history stack with forward recording and backward replay, followed by explicit input cleanup and a ground reset. Strict phase/rank changes rule out reset-free cycles even on malformed finite states; this compiler is a hand construction, not fully instantiated in Lean. For every nonnegative extended left-c.e. real r, enumerate disjoint dyadic intervals of total mass 1-exp(-r) to obtain a c.e. prefix-free domain. Its semidecider gives primitive excursions of weights 2^(-|p|) with stop weight 1. Hence mu=r, even with at most three linear variables, once per side, without depth balance. Conversely finite rational programmes have computable increasing rational partial sums by scoped unification. The uniform classifications follow by FIN/INF reductions: finiteness and finite-positive focus Sigma_2^0, divergence Pi_2^0, exact unit Pi_2^0 (even finite-valued instances), positivity Sigma_1^0, zero Pi_1^0. No lower bound on the minimum number of variables. No implication for H4's depth-balanced hierarchy.

## 5. Complexity status

For finite explicit rational weights, the subcritical test is det B≠0 with all Cramer replacements of the same nonzero sign, B=Q(I-M) and RHS Q1, Q clearing denominators. An implicit matrix with b-bit state codes can be tested in space polynomial in b and input size by on-demand uniform NC² determinant-bit evaluation. This requires a word-preserving support and computable partial-function transitions on those codes.

| Variable cap | Ordinary existence (H4) | Weighted finiteness/GoI |
| --- | --- | --- |
| 0 | NL-complete | PL-complete (logspace reductions; reviewed hand proof) |
| 1 | P-complete | PosSLP-complete candidate, conditional on study 8 compiler |
| 2 | PSPACE-complete | PSPACE upper conditional on polynomial-bit pruning codes; hardness from H4 |
| fixed >=3 / unbounded | EXPSPACE-complete | EXPSPACE upper from depth truncation, hardness from H4 zipper |

H4 remains subject to outside proof-level review. Ground PL membership uses determinant positivity and logspace conjunctive truth-table closure; hardness compiles a fair-coin logspace DAG and reset of weight 2 from the reject sink, so excursion mass is 2(1-p_accept). The weighted one-hole row is not promoted to an established classification here: study 8's canonical compiler, stabiliser transfer and single-query sign reduction require independent proof review. No separation of unresolved adjacent classes, no P versus NP claim. E5 remains unchecked.

## 6. Prior art and evidence ledger

The mathematical tools are not claimed as new. In particular:

- s-semantics: Falaschi, Levi, Martelli and Palamidessi (1989), on computed answer substitutions versus ground semantics; Lassez–Marriott (1987) and Colmerauer (1984), negative constraint independence. Relevant to symbolic versus ground observation and fresh-pattern arguments. Bibliographic details and proof-level comparison still require verification.
- Seiller, [Zeta Functions and the (Linear) Logic of Markov Processes](https://lmcs.episciences.org/14129), and Bowen–Lanford's zeta function of shifts of finite type: classical cycle/log-determinant measurement, not novelty of the matrix identity. Signed exterior/subset formulas are classical sofic-shift techniques.
- [Berstel–Reutenauer, Zeta Functions of Formal Languages](https://doi.org/10.1090/S0002-9947-1990-0998123-X), Theorem 2: regular cyclic language trace theorem. [ABPS](https://arxiv.org/abs/1406.2110): bounded-depth finite support. Our claim concerns the transfer to indexed interaction and existing weighted execution.
- [Krieger–Matsumoto](https://arxiv.org/abs/0706.3262), [neutral periodic points](https://doi.org/10.3934/dcds.2019001), [Béal et al.](https://doi.org/10.1016/j.tcs.2015.09.027): compare stack and Dyck zeta. Flajolet (1987), analytic singularity argument: compare the two-stack logarithmic obstruction. The latter is not a new transcendence criterion.
- [Allender–Ogihara](https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1993/93-43.html), [Hesse–Allender–Barrington](https://doi.org/10.1016/S0022-0000(02)00025-9), [Berkowitz](https://doi.org/10.1016/0020-0190(84)90018-8): determinant sign and arithmetic/space algorithms.
- [Etessami–Yannakakis](https://doi.org/10.1145/1462153.1462154): hierarchical recursive Markov chains and PosSLP. The bounded-height one-hole compiler needs explicit comparison with their acyclic-call setting. [Allender et al.](https://doi.org/10.1137/070697926): PosSLP. No novelty of the numerical problem.

Source proofs and historical finite reproduction records: [CR3](https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7669568078), [CR4.1](https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7687138711), [CR4.2](https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7687235401), [CR4.3](https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7687317505), [CR4.4](https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7687426810), [CR4.5](https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7687573607), [CR4.6](https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7687746064), [CR4.8](https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7687969347). These notes contain detailed rule fixtures and proof dependencies; this review note is not a substitute for fully explicit compiler proofs. No experiments rerun for this consolidation.

Next gates: external H4 reader and priority comparison; independent proof review of the exact exterior identity, power reflection and one-hole compiler; finish CR3 module layout and documentation. Do not reopen exploration while these gates remain.
