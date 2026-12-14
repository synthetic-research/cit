# C4.2 — Exact and support foci: a mixed-ground obstruction to finite test bases

Status: hand proof, not independently reviewed or Lean certified. Together with [C4.1](infinite-test-bases.md), this gives a countably but not finitely generated tight type, and such a tensor formula interpretation, for each of the five native foci. The constructions for different foci need not define the same type. No claim of priority or of classification of all finite test bases.

## Sources and hypotheses

[Part III, 977e7271, Open problems: Finite tests for types](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/limitations.tex); [native syntax, accepted interactions, at-one presentation and composition](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/interfaces.tex); [tight types and tensor](https://github.com/synthetic-research/transcendental-syntax/blob/977e7271efebc8f8e459d84972f76e1eaeb6ff3e/tex/logical-semantics/sections/constructions.tex); [types pilot, 50961264, Definition Outcomes and foci and Transfer](https://github.com/synthetic-research/transcendental-syntax/blob/50961264c06dafa0c87861db46a980c7b78819b6/tex/types-pilot/sections/observation.tex).

Use the full raw Prog of signed interfaces and arbitrary series at one with nonnegative extended weights, closure on the executed interface, and groupoid weights. In particular F_1 accepts augmentation exactly one, F_[] exactly the scalar [], and F_set exactly lambda[] for 0<lambda<=infinity. The point and test literals on a one-positive-port interface have respectively positive and negative signs; all links cross these sides. Plain terms survive contraction and substitution cannot remove an item.

## 1. The tight type

Choose distinct ground terms c_n (e.g. c_0=nil, c_(n+1)=(nil,c_n)) and a positive port a. Set p_n=[a+(c_n)]. At either exact focus set t_n=[]+[a-(c_n)]. At F_set set t_n=[]+[a-(c_n),nil], where nil is one plain term. All displayed coefficients are one. Put U={t_n:n in N}^perp and X=U^perp; then (R,U,X) is tight.

Zero passes all t_n. The point p_n fails t_n (outcome 2[] at either exact focus, or []+[nil] at F_set); it passes every other t_m. Furthermore every single ground clause
  q_(n,m;r,s)=[a+(c_n) repeated r times, a+(c_m) repeated s times]
with n!=m and positive integers r,s, of weight one, is a point of U. Indeed, against any t_k, every linked test literal must have argument c_k. No instance of q can have all its literals linked, because its two arguments are distinct. A connected accepted interaction therefore cannot contain q. The only positive outcome is the singleton scalar clause [] of t_k. This argument uses closure, not structural maximality.

## 2. Arbitrary legal tests and the gluing lemma

Let x:R→I belong to X. Its scalar-only part S_x is the outcome against the zero point: without positive point literals no negative test literal can be linked, so only scalar singleton instances survive. Thus S_x passes the focus.

Call x a detector of n if p_n fails x. Against p_n every non-scalar connected accepted interaction is a star centred at exactly one instance of a negative-literal-bearing clause D of x, with one unary p_n leaf per negative occurrence. To see this, the leaves all have degree one, every link joins a point instance to a test instance, and two distinct centres cannot be connected through any point instance of degree one. The centre has r>=1 negative occurrences, and all their arguments can simultaneously be unified with c_n (not just separately). Positive outcome implies x(D)>0. All residual items of such a star are the substituted plain items of D. This also holds for infinite tests by at-one presentation invariance and the sum of nonnegative groupoid weights.

At F_1 and F_[], a detector must admit at least one such positive star: S_x already passes, so without one its outcome against p_n is unchanged. At F_set a detector must admit a positive star whose centre has at least one plain item: S_x already has positive empty mass and no nonempty mass, and adding arbitrary empty mass (including infinity) cannot cause failure. Nonempty residual mass requires such a star, since all literals are linked.

Suppose x detects two distinct n,m. Choose positive witnessing centres D_n,D_m with arities r,s, respectively. Take a fresh instance of each (even if the source index is the same), and one instance of q_(n,m;r,s). Match the r occurrences of c_n on q to the negative occurrences of D_n and the s occurrences of c_m to those of D_m. This is a complete connected matching. The unification solutions from the two original stars combine: the new centre q is ground, and the two test instances are renamed apart. Thus it is accepted, with strictly positive weight x(D_n)x(D_m)/|Aut|. At the exact foci this gives an extra positive outcome on top of the already passing S_x, whose augmentation is one. At F_set it contributes a nonempty residual, because at least one of the witnessing centres has a plain item, and substitution preserves its presence. In all three cases q fails x, contradicting q in U and x in X.

Consequently every x in X detects at most one n. This is not an assumption about allowable tests: it follows from native execution, for arbitrary support, variable arguments and weights. No negative coefficients are available to cancel the extra contribution.

## 3. Exact cardinality and finite point witnesses

If B^perp=U then B⊆X. Each member of finite B detects at most one n; choose n missed by every member. Then p_n passes B yet is not in U. This proves there is no finite test basis, and the explicit countable family t_n shows the minimum cardinality is aleph_0.

More strongly, the separation and the mixed-clause witnesses used to constrain each test are all finite, unit-weight programmes (including the empty programme). Thus this obstruction also holds when restricting the point universe to finite unit-weight programmes while permitting arbitrary legal tests, with the polar taken relative to that point universe. This is a statement about the restricted testing problem, not a claim that the restricted universe is a categorical submodel. No infinity coefficient or infinite point support is needed for these three foci.

## 4. Unit-free tensor interpretation

Let S be a fresh nonempty one-positive-port interface and V=cl({0_S}), using the full raw point universe for this paragraph. Let W=cl({u⊗v:u in U,v in V}). Take the native morphism f=id_R⊗0_S:R→R⊗S (unit identification). Its action sends u to u⊗0_S. Certainly u in U implies f(u) in W.

For the converse, write q=0:S→I, the zero test. The scalar test [] belongs to V^perp because it passes 0_S. For any v in V, execution against [] gives []+s_v where s_v is the scalar-only part of v (nonempty positive literals cannot link). Hence at either exact focus s_v=0, by nonnegativity and augmentation; at F_set s_v is supported only on [] (possibly zero or infinity). The outcome q∘v is exactly s_v.

For each t_n, the legal test t_n⊗q belongs to W^perp: on tensor generators its outcome is (t_n∘u)+s_v by disjoint execution, which passes since s_v is zero at the exact foci and supported on [] at F_set. At f(u) its outcome is exactly t_n∘u. If u is outside U, some t_n fails, and therefore f(u) is outside W. This establishes f^{-1}(W)=U. The zero test q need not itself pass V; only its sum with the already passing first factor is required, a distinction important at the exact foci.

Any finite test basis for W would pull back along f to one for U by associativity, impossible. So the tight interpretation of a unit-free formula X⊗Y need not admit a finite test basis for any of the five foci (the other two cases are C4.1). The claim about the least countable basis cardinality is for U, not for W; no upper bound on the generating cardinality of W is asserted.

## 5. Limits

This settles the universal finite-testability question negatively for every named focus, including some multiplicatively built types. It does not classify which particular interpretations have finite bases, or answer the different question of full completeness. It uses a family of atomic interpretations with an infinite defining test set; closure under finite testability starting only from finitely based atoms remains open. The proof-net finite tests of Part III remain unchanged. No change to main, manuscripts or calculus. No Lean certification or independent review yet.
