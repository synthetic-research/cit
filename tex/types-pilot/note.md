# Types in Paper III: a verified note on items 0 to 7

This is a mathematics note, not paper prose. Every statement carries one label:

- **[proved here]**: a complete proof follows the statement;
- **[in Paper III, cited: N]**: the statement is Paper III's result N (sometimes re-proved here, which is said);
- **[refuted]**: a counterexample follows;
- **[open]**: neither a proof nor a counterexample is known to me.

## Check (2026-12-14)

Every proof in this note was checked by hand against Paper III at 977e7271, and every example was
recomputed by hand; the star computations of N5.5(e)(ii) and N6.8 also agree with a script (output at the
end). Two sentences claim more than is proved; no result depends on them:

- **N2.6.** The reason that `(I, ∅, {0, [ ]})` has no reflection into `CS` is the argument of N2.5: a
  reflection would give the largest closed subset of `{0, [ ]}`, which would contain the closed sets `{0}` and
  `{[ ]}`, hence all of `{0, [ ]}`, which is not closed. The parenthetical `cl{0,[ ]} = All` shows only that
  the obvious candidate `C(A)` fails.
- **N6.12.** "So no statement about intervals can account for Thm 5.7" is a hypothesis, not a result. What
  is proved: slack types are not determined by their intervals (N3.5), and the slack tensor does not act on
  intervals (N3.7).

Source: Paper III ("A Theory of Compositional Interaction III: Types, Proofs and Exponentials") at
commit 977e7271 of the branch paper/logical-semantics. References `constructions.tex:N` etc. are to the
files in `tex/logical-semantics/sections/` at that commit. The result numbers were checked against the
compiled PDF of that commit.

Hyland and Schalk 2003: I reached no open copy. The author-repository PDF (Manchester research portal)
returned HTTP 403 to automated fetching, and the publisher's copy is paywalled; I tried to get around neither.
Every statement credited to them below is credited through Paper III's citations and is unchecked against
their text. Nothing here depends on them: the parts of Fact 4.7 that are used are re-proved in N1.4.

---

## Notation of this note (not Paper III's)

- `cl U := U°°`. "All" is the set of all points (or all tests) of the interface in question.
- `R∗` is the dual interface (Paper III writes `R^*`). `A^⊥` is the dual object.
- `Slack`, `Tight`, `CS`: the categories of slack types (Def 4.6), of types (Thm 4.3), of slack types with
  closed sides (Thm 4.9). `Slack(A,B)`, `Tight(A,B)`, `CS(A,B)`: their hom-sets, as sets of series.
  `Slack_cp`, `Slack_ct`: the full subcategories of slack types with closed points, with closed tests.
- `[U, U′]`: the closed-sides object determined by closed `U ⊆ U′` (N3.1); `[K]² := [K, K]`.
- `P`, `Q`, `C` (closing points, tests, both: Item 2); `up`, `low`, `D` (Item 4).
- On the interface `I`: `L_a := {s : aug(s) = a}`; `G := {s : s([ ]) < ∞}` (Paper III's 𝒢, Prop 4.4(3));
  `P_d := {d·[ ] : 0 ≤ d ≤ ∞}`.
- A focus is **aug-determined** when it is `{s : aug(s) ∈ J}` for some `J ⊆ [0, ∞]` (any `J`, not only
  intervals).
- `w` = the wire of `X^⊥ ⅋ X`, the series of its only linking. `PN(F)` = the set of the series of the proof
  nets of a formula `F`.
- Paper III writes the tests of a type `X` (Thm 4.3) and of a slack type `T` (Def 4.6); I follow it.

## Definitions used, with references

| item | Paper III | location |
|---|---|---|
| plain term (an item that is a term), `nil` | Def 2.1 | interfaces.tex:19–44 |
| programmes; interactions; accepted = connected, solvable, complete; weight; automorphisms; residual | Def 2.7 | interfaces.tex:147–192 |
| series at 1, clauses, `aug`, scalar, execution `S_A` | Def 2.9 | interfaces.tex:240–256 |
| execution at 1: (1) any programme presentation; (2) `S_∅ = S`, `(S_A + T)_B = (S+T)_{A∪B}` if `T` has no literal on `A`; (3) independent parts | Lemma 2.10 | interfaces.tex:258–272 |
| interfaces, `R∗`, `R ⊗ S`, `Prog(R,S)` = series on `R∗ ⊗ S`, `G∘F = (F+G)_Y`, `id` = wires | Def 2.11 | interfaces.tex:321–342 |
| `Prog` compact closed, `f ⊗ g = f + g`, `I = ∅`, scalars compose by addition, `id_I = 0` | Thm 2.12 | interfaces.tex:355–364 |
| measurement `⟦S,T⟧_A = aug((S+T)_A)` | Def 3.1 | measurement.tex:32–38 |
| tests `⊥^fin`, `⊥^1`, `⊥^R` as conditions on the measurement | Prop 3.2 | measurement.tex:53–62 |
| points, tests, `x∘u = (u+x)_R`, focus, `⊥_F`, polars, `F_fin`, `F_1`, `F_GoI` | Def 4.1 | constructions.tex:19–33 |
| focussed orthogonality and the measurement | text | constructions.tex:35–62 |
| stability `(U+V)° = (U°°+V)°`, `(U ⊸ Y)° = (U°° ⊸ Y)°` | Lemma 4.2 | constructions.tex:64–72 |
| types `(R,U,X)`, `U = X°`, `X = U°`, maps, `⊗`, `⅋`, `^⊥`, `1 = (I,F°,F)`, `⊥ = (I,F,F°)` | Thm 4.3 | constructions.tex:112–129 |
| units for `F_fin`, `F_1`, `F_GoI` | Prop 4.4 | constructions.tex:169–189 |
| slack types `(R,U,T)`, maps (two conditions), `⊗`, `^⊥`, `⅋` | Def 4.6 | constructions.tex:281–294 |
| slack category ∗-autonomous, unit `(I,{0},F)` | Fact 4.7 | constructions.tex:301–306 |
| closed sets, closed sides | text | constructions.tex:317–319 |
| closure and maps | Lemma 4.8 | constructions.tex:335–341 |
| closed sides: `⊗̂`, `⅋̂`, `^⊥`, unit `(I,F°,F)` | Thm 4.9 | constructions.tex:355–369 |
| types = closed sides with `T = U°`, same connectives | Prop 4.10 | constructions.tex:455–460 |
| formulas, leaves, the interface of a formula | text | proofs.tex:24–32 |
| uniform points | Def 5.1 | proofs.tex:34–44 |
| linkings, switchings, proof nets | Def 5.2 | proofs.tex:46–61 |
| `lf(S)` = the clauses of `S` without literals | text | proofs.tex:63–65 |
| mix nets | text | proofs.tex:67–74 |
| `F_set := {c·[ ] : 0 < c ≤ ∞}` | text | proofs.tex:75–84 |
| the type generated by `G`: `(R, G°°, G°)` | text | finite.tex:246–248 |

Three facts from Paper III used throughout:

- **(F1)** For a point `u` of `R` and a scalar `c` (a scalar lies on every interface, so it is a test of every
  `R`): `c∘u = lf(u) + c`; symmetrically for a test and a scalar point. [in Paper III, cited: proof of
  Prop 5.4, "second fact", proofs.tex:358–360; it is Lemma 2.10(3) plus the fact that the literals of a series
  lying on an interface cannot be linked, so `u_R = lf(u)`.]
- **(F2)** `lf(g∘f) ≥ lf(f) + lf(g)` coefficientwise. [in Paper III, cited: "first fact", proofs.tex:356–358.]
- **(F3)** For scalars, `x∘u = u + x`. [in Paper III, cited: Thm 2.12.]

## Dependency order

1. N0.1 (orthogonality) → N0.2 (transfer (T), (T′); Lemma 4.8 is a case of (T′)) → N0.3 (Galois connection)
   → N0.4 (∅ closed) → N0.5 (closed sets on `I`).
2. Item 1 (slack maps) uses (T); N1.4 (currying) uses Lemma 2.10(2).
3. Item 2 uses (T′), N1.4; Theorem N2.5 uses N0.4 and N0.5.
4. Item 3 uses (T) and N0.3. Item 4 uses Item 3 (and, for duals, the elementary dual formula of N5.1).
   Item 5 uses Items 3 and 4, Lemma 4.2, Thm 4.9.
5. Item 6 uses N0.3 (Lemma S), Items 3 and 5, and Paper III's Section 5–6 results.
6. Item 7 uses all of the above.

---

## Item 0. Orthogonality, transfer, polars

**N0.1 How measurement and focus give orthogonality.**
(a) For a point `u : I → R` and a test `x : R → I`, `x∘u = (u + x)_R` is a scalar, and `u ⊥_F x` iff
`x∘u ∈ F`. [in Paper III, cited: Def 4.1]
(b) If `F = {s : aug(s) ∈ J}`, then `u ⊥_F x` iff `aug(x∘u) ∈ J`. When `u = S(1)` and `x = T(1)` are the values
at 1 of graded series with nonnegative real coefficients, `aug(x∘u) = ⟦S,T⟧_R(1)`, the value at 1 of their
measurement. `F_fin` is `J = [0, ∞[` and `F_1` is `J = {1}`; for finite programmes with degrees and weights 1,
`⊥_{F_fin}` and `⊥_{F_1}` are the tests `⊥^fin` and `⊥^1` of Prop 3.2. [in Paper III, cited: Def 3.1, Lemma
2.10(1), measurement.tex:47–51, constructions.tex:35–41]
(c) For `F_GoI`, `F_set` and `{[ ]}`, orthogonality is not a function of `aug(x∘u)`. [proved here]
*Proof.* On `R = I`, let `u = 0` and take the tests `[ ]` and `[nil]`. By (F3), `[ ]∘0 = [ ]` and `[nil]∘0 = [nil]`,
both of augmentation 1. `[ ]` lies in all three foci; `[nil]` lies in none (its coefficient of `[ ]` is 0, and
its only configuration is not `[ ]`). ∎
(d) `⊥^R` is given by no focus. [in Paper III, cited: constructions.tex:46–55]

**N0.2 Transfer.** [proved here] For `f : R → S`, a point `u` of `R` and a test `y` of `S`,
`y∘(f∘u) = (y∘f)∘u` by associativity (Thm 2.12), so `f∘u ⊥ y ⟺ u ⊥ y∘f`. For sets:

- **(T)** `f∘U ⊆ Y° ⟺ Y∘f ⊆ U°`: both say `u ⊥ y∘f` for all `u ∈ U`, `y ∈ Y`.
- **(T′)** `f∘U ⊆ Y° ⟺ f∘U°° ⊆ Y° ⟺ Y°°∘f ⊆ U°`.

*Proof of (T′).* `⇐` holds since `U ⊆ U°°`. `⇒`: by (T), `Y∘f ⊆ U° = (U°°)°`; by (T) for `U°°`, `f∘U°° ⊆ Y°`.
The statement for `Y°°` is symmetric. ∎
Lemma 4.8 is (T′) with `Y := V°`, since a closed `V` is `(V°)°`; its dual half is (T′) with `U := X°`.
Lemma 4.2's second line is (T′) as well. [in Paper III, cited: Lemmas 4.2, 4.8; re-proved here]

**N0.3 Galois connection, closure, lattices.** [proved here; standard]
For sets `U` of points and `X` of tests of `R`: `U ⊆ X° ⟺ U × X ⊆ ⊥_F ⟺ X ⊆ U°`. Hence: polars reverse
inclusion; `U ⊆ U°°`; `U° = U°°°`; `cl` is extensive, monotone and idempotent; the closed sets are exactly
the polars; `(∪ U_i)° = ∩ U_i°`, so an intersection of closed sets `∩ X_i° = (∪ X_i)°` is closed. The closed
sets of points of `R` form a complete lattice: meet `∩`, join `cl(∪)`, top `All = ∅°`, bottom `cl ∅`.
`X ↦ X°` is an order-reversing bijection from closed test sets to closed point sets, with inverse `U ↦ U°`.
A test of `R` is a point of `R∗` and `x∘u = (u + x)_R` is symmetric, so all of this holds with points and
tests exchanged (constructions.tex:321–323).

**N0.4 ∅ is closed at the five foci.** [proved here] At `F_fin`, `F_1`, `F_GoI`, `F_set` and `{[ ]}`, the empty
set is a closed set of points, and of tests, of every interface.
*Proof.* `∅` is closed iff `cl ∅ = (all tests)° = ∅`, i.e. iff no point is orthogonal to every test. By (F1), a
scalar test `s` meets every point `u` in `lf(u) + s`. Take `s = [nil]` for `{[ ]}` and `F_set` (the result has
`[nil]` with a nonzero coefficient), `s = 2·[ ]` for `F_1` (augmentation at least 2), and `s = ∞·[ ]` for `F_fin`
and `F_GoI` (augmentation, resp. coefficient of `[ ]`, is ∞). The same scalars read as points do it for tests. ∎

**N0.5 Closed sets on `I`.** [proved here] Points and tests of `I` are scalars and `x∘u = u + x` (F3); the
relation is symmetric, so closed point sets and closed test sets coincide:

| focus | closed sets on `I` |
|---|---|
| `{[ ]}` | `∅`, All, `{c·[ ]}` for `0 ≤ c ≤ 1` |
| `F_1` | `∅`, All, `L_a` for `0 ≤ a ≤ 1` (`L_0 = {0}`, `L_1 = F_1`) |
| `F_fin` | `∅ ⊂ F_fin ⊂ All` |
| `F_GoI` | `∅ ⊂ F_GoI ⊂ G ⊂ All` |
| `F_set` | `∅ ⊂ F_set ⊂ P_d ⊂ All` |

*Proof.* Coefficients are nonnegative and `aug` is additive.
`{[ ]}`: `u + x = [ ]` iff `u = a·[ ]`, `x = (1−a)·[ ]` with `a ∈ [0,1]`; so `{a·[ ]}° = {(1−a)·[ ]}`, `U° = ∅`
when `U` has two elements or one not of this form, and `∅° = All`.
`F_1`: `u ⊥ x` iff `aug u + aug x = 1`; `U° = L_{1−a}` if `∅ ≠ U ⊆ L_a` with `a ≤ 1`, and `U° = ∅` if `U` meets
two levels or a level above 1.
`F_fin`: `U° = F_fin` if `∅ ≠ U ⊆ F_fin`, `U° = ∅` if `U` has an element of infinite augmentation.
`F_GoI`: `U°` depends on `A := {u([ ]) : u ∈ U}`: it is `∅` if `∞ ∈ A`, `F_GoI` if `0 ∈ A ⊆ [0,∞[`, and `G` if
`∅ ≠ A ⊆ ]0,∞[`.
`F_set`: `U° = ∅` if some `u ∈ U` has a configuration other than `[ ]`; `F_set` if `0 ∈ U ⊆ P_d`; `P_d` if
`∅ ≠ U ⊆ F_set`. ∎

*Consequence.* At `{[ ]}` and `F_1` the closed sets `{0}` and `F` have a union that is not closed: its polar is
`∅` (`u + 0` and `u + [ ]` cannot both be `[ ]`; `aug u` cannot be both 1 and 0), so its closure is All. At
`F_fin`, `F_GoI`, `F_set` the closed sets on `I` form a chain, so every union of closed sets on `I` is closed.

---

## Item 1. Slack types and their maps

**N1.1** A map `(R,U,T) → (S,V,W)` of slack types is a morphism `f : R → S` with `f∘U ⊆ V` **and**
`W∘f ⊆ T`. [in Paper III, cited: Def 4.6, Fact 4.7 (Hyland–Schalk Def 8, unchecked)]

**N1.2 The two conditions are independent.** [proved here] At `{[ ]}`, on `I`, let `A = (I,{0},{[ ]})`,
`B = (I,{0},∅)`, `A′ = (I,∅,{[ ]})`; all are slack types (`0 + [ ] = [ ]`). The morphism `id_I = 0` satisfies
the point condition for `B → A` (`0∘0 = 0`) but not the test condition (`{[ ]}∘0 = {[ ]} ⊄ ∅`); it satisfies
the test condition for `A → A′` but not the point condition (`{0} ⊄ ∅`).

**N1.3 Between types the two conditions are equivalent.** [in Paper III, cited: Thm 4.3, Prop 4.10; proof
here] For types `(R,U,X)`, `(S,V,Y)`: `f∘U ⊆ V = Y° ⟺ Y∘f ⊆ U° = X` by (T).

**N1.4 Descriptions.** [proved here] Let `A = (R,U,T)`, `B = (S,V,W)`, `C = (Q,H,Y)` be slack types.

(a) The tests of `A ⊗ B` (Def 4.6) are `Slack(A, B^⊥)`, a test of `R ⊗ S` (a series on `R∗ ⊗ S∗`) being read
as a morphism `R → S∗`. *Proof.* `(u + z)_R = z∘u`, and `(v + z)_S = v∘z` with `v` a point of `S`, i.e. a test
of `S∗`. Def 4.6's conditions are `z∘U ⊆ W`, the points of `B^⊥ = (S∗, W, V)`, and `V∘z ⊆ T`. ∎

(b) `A ⅋ B = (R⊗S, Slack(A^⊥, B), T + W)` and `A ⊸ B := A^⊥ ⅋ B = (A ⊗ B^⊥)^⊥ = (R∗⊗S, Slack(A,B), U + W)`.
So the maps `A → B` are exactly the points of `A ⊸ B`. (From (a) and `A^⊥⊥ = A`.)

(c) **Currying.** `Slack(A ⊗ B, C) = Slack(A, B ⊸ C)` as sets of series on `R∗ ⊗ S∗ ⊗ Q`.
*Proof.* By (b), `B ⊸ C = (S∗⊗Q, Slack(B,C), V + Y)`. Fix such a series `f`; let `u ∈ U`, `v ∈ V`, `y ∈ Y`.
By Lemma 2.10(2) every scalar or series below is the execution of the sum on the union of the executed
symbols. `f` is a map `A ⊗ B → C` iff (i) `(u+v+f)_{R∪S} ∈ H`, (ii) `(u+f+y)_{R∪Q} ∈ W` and (iii)
`(v+f+y)_{S∪Q} ∈ T`, for all `u, v, y` ((ii) and (iii) say that `(f+y)_Q ∈ Slack(A,B^⊥)`, by (a)). `f`, read as
`g : R → S∗⊗Q`, is a map `A → B ⊸ C` iff `g∘u = (u+f)_R` lies in `Slack(B,C)`, i.e. (i) and (ii), and
`(v+y)∘g = (f+v+y)_{S∪Q} ∈ T`, i.e. (iii). ∎ The identification is the currying of `Prog` (relabelling), hence
natural.

(d) **Unit.** With `1_s := (I,{0},F)` and `⊥_s := 1_s^⊥ = (I,F,{0})`: `A ⊗ 1_s = A`. *Proof.* Points
`U + {0} = U`. Tests `Slack(A, ⊥_s) = {h : h∘U ⊆ F, 0∘h ∈ T} = U° ∩ T = T`, as `0∘h = h`. ∎
(c) and (d) re-prove the parts of Fact 4.7 used below (closedness and the unit), without Hyland and Schalk.

---

## Item 2. Closing points, tests, both

Put `P(R,U,T) := (R, cl U, T)`, `Q(R,U,T) := (R, U, cl T)`, `C := P∘Q`. All act as the identity on series.

**N2.1 `P` is a reflection onto `Slack_cp`.** [proved here]
*Well defined:* `U ⊆ T°` and `T°` is closed, so `cl U ⊆ T°`.
*Functor:* if `f∘U ⊆ V ⊆ cl V`, then `f∘cl U ⊆ cl V` by Lemma 4.8 (`cl V` closed); tests are unchanged.
*Adjunction:* for `A = (R,U,T)` and `B = (S,V,W)` with `V` closed, `Slack(A, B) = Slack(PA, B)`, since
`f∘U ⊆ V ⟺ f∘cl U ⊆ V` by Lemma 4.8. Unit `id_R : A → PA` (`U ⊆ cl U`); counit the identity. The unit is an
isomorphism iff `U` is closed. ∎

**N2.2 `Q` is a coreflection onto `Slack_ct`.** [proved here]
*Well defined:* `cl T ⊆ U°`, as `T ⊆ U°` closed (equivalently `U ⊆ (cl T)° = T°`).
*Functor:* if `W∘f ⊆ T ⊆ cl T`, then `cl W∘f ⊆ cl T` by the dual half of Lemma 4.8.
*Adjunction:* for `A = (R,U,T)` with `T` closed and `B = (S,V,W)`, `Slack(A, B) = Slack(A, QB)`, since
`W∘f ⊆ T ⟺ cl W∘f ⊆ T` (Lemma 4.8). Counit `id_S : QB → B` (`W ⊆ cl W`); unit the identity. The counit is an
isomorphism iff `W` is closed. ∎

**N2.3 Both.** [proved here] `PQ = QP = C`, with `C(R,U,T) = (R, cl U, cl T)` in `CS` (`cl U ⊆ T° = (cl T)°`).
`id_R` is a map `A → C(A)` iff `T` is closed, and a map `C(A) → A` iff `U` is closed (the other condition
holds by `U ⊆ cl U`, `T ⊆ cl T`). `P` restricts to a reflection `Slack_ct → CS`, and `Q` to a coreflection
`Slack_cp → CS` (same proofs).

**N2.4 Relation to Thm 4.9.** [proved here] For `A, B, C` in `CS`:
- `A ⊗̂ B = P(A ⊗ B)`: the tests of the slack tensor of closed-sides objects are already closed, being
  `(U + W°)° ∩ (T° + V)°` [in Paper III, cited: Thm 4.9 proof, constructions.tex:373–380].
- `B ⊸̂ C := (B ⊗̂ C^⊥)^⊥ = Q(B ⊸ C)`: by N1.4(b), `B ⊸ C = (S∗⊗Q, Slack(B,C), V + Y)`, and `Slack(B,C)` is
  closed for closed-sides `B = (S,V,W)`, `C = (Q,H,Y)`: by Lemma 2.10(2) and N0.2 it is
  `(V + H°)° ∩ (W° + Y)°`.
- Hence natural bijections, all identities on series:
  `CS(A ⊗̂ B, C) = Slack(A ⊗ B, C)` (N2.1, `C` has closed points) `= Slack(A, B ⊸ C)` (N1.4(c))
  `= Slack(A, Q(B ⊸ C))` (N2.2, `A` has closed tests) `= CS(A, B ⊸̂ C)`.
  This re-derives the closedness in Thm 4.9 from that of slack types.

**N2.5 Theorem N (no adjoint).** [proved here] Fix a focus for which `∅` is a closed set of points and of
tests on every interface (true at the five foci, N0.4), and let `J : CS → Slack` be the inclusion. If `J` has a
left adjoint or a right adjoint, then on every interface the union of every family of closed sets of tests is
closed (equivalently, by N0.3, of points). At `{[ ]}` and `F_1` this fails on `I` (N0.5), so there `J` has
neither a left nor a right adjoint.

*Proof.* Left adjoint `L ⊣ J`, unit `η`. Let `Y` be any set of tests of `R`, `A := (R, ∅, Y)` (a slack type),
and `LA = (R′, U′, X′)`.
1. *`U′ = ∅`.* For an interface `S`, `B_S := (S,∅,∅)` lies in `CS`. Every morphism `R → S` is a map
   `A → B_S`, so `Slack(A, B_S) ≠ ∅` (it contains `0`); hence `CS(LA, B_S) ≠ ∅`, and a map `g` with
   `g∘U′ ⊆ ∅` forces `U′ = ∅`.
2. *`η : R → R′` is an isomorphism of `Prog`.* As `U′ = ∅`, `CS(LA, B_S) = Prog(R′,S)`, and
   `Slack(A, B_S) = Prog(R,S)`. The adjunction bijection is `g ↦ g∘η`, natural in `B`; every morphism
   `h : S → S′` is a map `B_S → B_{S′}`. So `− ∘ η : Prog(R′, −) → Prog(R, −)` is a natural bijection, and
   `η` is an isomorphism (Yoneda; concretely, surjectivity at `S = R` gives `g` with `g∘η = id_R`, and
   injectivity at `S = R′` gives `η∘g = id_{R′}`).
3. *`X′∘η` contains every closed `W ⊆ Y`.* `B := (R, ∅, W)` lies in `CS`, and `id_R` is a map `A → B`
   (`W ⊆ Y`). So `id_R = g∘η` for a map `g : LA → B`; then `g = η⁻¹`, and its test condition is
   `W∘η⁻¹ ⊆ X′`, i.e. `W ⊆ X′∘η`.
4. *`X′∘η` is closed.* Precomposition with the isomorphism `η` is a bijection on tests, `u ↦ η∘u` a bijection on
   points, and `(x∘η)∘u = x∘(η∘u)`; so `(X′∘η)° = η⁻¹∘X′°` and `(X′∘η)°° = X′°°∘η = X′∘η`.
5. *`X′∘η ⊆ Y`*, since `η : A → LA` is a map.
So `X′∘η` is the largest closed subset of `Y`. If `Y = ∪ Y_i` with each `Y_i` closed, it contains every `Y_i`,
hence equals `Y`, so `Y` is closed.

Right adjoint `J ⊣ G`: then `L(A) := G(A^⊥)^⊥` is a left adjoint, since
`CS(G(A^⊥)^⊥, B) ≅ CS(B^⊥, G(A^⊥)) ≅ Slack(B^⊥, A^⊥) ≅ Slack(A, B)`. Each step is the identity on series: a
morphism is a map `X → Y` iff it is a map `Y^⊥ → X^⊥`, the two conditions being exchanged (Def 4.6;
constructions.tex:417–419). ∎

**N2.6 Answer to "is closing both a reflection or a coreflection onto closed sides?"** [proved here]
Neither at `{[ ]}` and `F_1`, and in the strong sense that no functor is (N2.5). Witnesses at `{[ ]}`:
`A = (I, ∅, {0, [ ]})` has no reflection into `CS` (`cl{0,[ ]} = All ⊄ {0,[ ]}`), and its dual
`A^⊥ = (I, {0,[ ]}, ∅)` has no coreflection. Concretely, `id` is not a map `A → C(A) = (I,∅,All)`, and `id` is
not a map `C(A^⊥) = (I,All,∅) → A^⊥`. At `F_1` use `{0} ∪ F_1` in place of `{0,[ ]}`. `C` restricted to
`Slack_ct` is the reflection `P`, and restricted to `Slack_cp` the coreflection `Q` (N2.3).

**N2.7** Whether `J` has an adjoint at `F_fin`, `F_GoI`, `F_set`. [open] On `I` every union of closed sets is
closed there (N0.5), so N2.5 gives no obstruction on `I`; on larger interfaces I have neither a proof nor a
counterexample. Even if unions of closed sets are closed, so that every `T` has a largest closed subset
`int T`, I do not know that `(R, cl U, int T)` is a left adjoint: the step from `W∘g ⊆ T` to `W∘g ⊆ int T`
(for closed `W`) needs `cl{w∘g} ⊆ T`, which I cannot prove.
A caution for whoever continues: at `F_fin`, the natural attempt `Y_i := cl{[a⁻(c_i)]}` (`i = 0, 1`) on `{a}`
with the separating candidate `½[a⁻(c_0)] + ½[a⁻(c_1)]` fails. That candidate is not in `cl(Y_0 ∪ Y_1)`: the
point `∞·[a⁺(c_0), a⁺(c_1)]` is orthogonal to `Y_0 ∪ Y_1` (each `[a⁻(c_i)]` meets it in `0`, since `c_0` and
`c_1` do not unify, and `(cl{t})° = {t}°`) and not to the candidate (one interaction class, of weight `∞·½·½`).

---

## Item 3. Intervals

**N3.1 Closed sides are intervals.** [proved here] On an interface `R`, `(R,U,T) ↦ (U, T°)` is a bijection
from closed-sides objects to pairs `U ⊆ U′` of closed point sets, with inverse `[U, U′] := (R, U, U′°)`.
*Proof.* If `U`, `T` are closed and `U ⊆ T°`, then `U′ := T°` is closed, `U ⊆ U′` and `U′° = T°° = T`.
Conversely, for closed `U ⊆ U′`, `U′°` is closed and `U ⊆ U′ = (U′°)°`, and `(U′°)° = U′`. ∎

**N3.2 Maps.** [proved here] `f : R → S` is a map `[U,U′] → [V,V′]` iff `f∘U ⊆ V` and `f∘U′ ⊆ V′`.
*Proof.* The test condition `V′°∘f ⊆ U′°` is equivalent by (T) to `f∘U′ ⊆ V′°° = V′`. ∎

**N3.3** Types are the intervals `[U]²` (Prop 4.10, cited). So a closed-sides object on `R` is a pair of types
`(R,U,U°)`, `(R,U′,U′°)` with `U ⊆ U′`, and a map is a morphism that is a map of types on both components.
[proved here, from N3.1, N3.2]

**N3.4 The interval of a slack type, and its fibre.** [proved here] Put `Int(R,U,T) := [cl U, T°]`, the interval
of `C(R,U,T)` (as `cl T = (T°)°`). The slack types with interval `[K, K′]` are exactly the `(R, U, T)` with
`U ⊆ K`, `cl U = K`, `T ⊆ K′°`, `cl T = K′°`.
*Proof.* The first coordinate is `cl U = K`. `T° = K′ ⟺ cl T = K′°` (apply `°`; conversely
`T° = T°°° = K′°° = K′`). The slack condition `U ⊆ T° = K′` holds automatically, as `U ⊆ K ⊆ K′`. ∎
So a slack type is determined by its interval iff neither `K` nor `K′°` has a proper subset with the same
closure.

**N3.5 Smallest examples of non-determination.** [proved here]
(i) At `{[ ]}` on `I`: `(I, ∅, {2·[ ]})` and `(I, ∅, {3·[ ]})` both have the interval `[∅, ∅]`
(`{2·[ ]}° = {3·[ ]}° = ∅`). They are not isomorphic: a map from the first to the second needs `3·[ ] + f = 2·[ ]`,
impossible with nonnegative coefficients. (A map the other way exists, `f = [ ]`.)
(ii) With a point and a test, at `F_1` on `I`: `(I, {0}, {[ ]})` and the slack unit `(I, {0}, F_1)`, both with the
interval `[{0}, {0}]`. No map from the first to the second (points force `f = 0`; then `F_1 ⊄ {[ ]}`).

**N3.6 An example of determination.** [proved here] At the five foci, `(I, ∅, ∅)` is the only slack type with
interval `[∅, All]`: `∅` has no proper subset, and `All° = cl ∅ = ∅` (N0.4).

**N3.7 Closing does not commute with the slack tensor.** [proved here] At `F_1` on `I`, let
`A = (I, {½[ ]}, {½[ ]})` and `B = (I, ∅, {½[nil]})`. Slack `A ⊗ B = (I, ∅, ∅)`: no points, and no `z` has
`z + ½[ ] = ½[nil]`. So `C(A ⊗ B) = (I,∅,∅) = [∅, All]`. But `C(A) = (I, L_{1/2}, L_{1/2})`,
`C(B) = (I, ∅, L_{1/2})`, and by Thm 4.9 `C(A) ⊗̂ C(B) = (I, ∅, (L_1)° ∩ ∅°) = (I, ∅, {0}) = [∅, F_1]`. These are
not isomorphic: there is no map `(I,∅,∅) → (I,∅,{0})`, since `{0}∘f = {f} ⊄ ∅`. So the slack connectives do not
descend to intervals.

---

## Item 4. `up ⊣ D ⊣ low`

Define `D : Tight → CS`, `[U]² ↦ [U]²` (the inclusion of Prop 4.10); `up : CS → Tight`, `[U,U′] ↦ [U′]²`, i.e.
`(R,U,T) ↦ (R, T°, T)`; and `low : CS → Tight`, `[U,U′] ↦ [U]²`, i.e. `(R,U,T) ↦ (R, U, U°)`. All three are the
identity on series.

**N4.1** [proved here] `up`, `low` and `D` are functors; `up ⊣ D ⊣ low`; every unit and counit is an identity of
`Prog`; `D` is fully faithful. So `Tight` is a full subcategory of `CS` that is reflective (via `up`) and
coreflective (via `low`). Moreover `low(A^⊥) = (up A)^⊥` and `up(A^⊥) = (low A)^⊥`.
*Proof.* *Functors:* a map `[U,U′] → [V,V′]` has `f∘U ⊆ V` and `f∘U′ ⊆ V′` (N3.2), so it is a map of types
`[U]² → [V]²` and `[U′]² → [V′]²`.
*`up ⊣ D`:* `CS([U,U′], [V]²) = {f : f∘U ⊆ V, f∘U′ ⊆ V} = {f : f∘U′ ⊆ V} = Tight([U′]², [V]²)`, as `U ⊆ U′`.
Unit `id : [U,U′] → [U′]²` (`U ⊆ U′`, `U′ ⊆ U′`); counit `id : up D [V]² = [V]² → [V]²`.
*`D ⊣ low`:* `CS([V]², [U,U′]) = {f : f∘V ⊆ U, f∘V ⊆ U′} = {f : f∘V ⊆ U} = Tight([V]², [U]²)`. Unit
`id : [V]² → low D [V]²`; counit `id : [U]² → [U,U′]`.
*Fully faithful:* `CS([U]², [V]²) = Tight([U]², [V]²)` (Prop 4.10).
*Duals:* `A^⊥ = [U′°, U°]` (N5.1), so `low(A^⊥) = [U′°]² = ([U′]²)^⊥ = (up A)^⊥`, and likewise for `up`. ∎

---

## Item 5. The connectives in endpoints

**N5.1 Closed sides.** [proved here] For `A = [U,U′]` on `R` and `B = [V,V′]` on `S`:

- `A^⊥ = [U′°, U°]`;
- `A ⊗̂ B = [cl(U+V), cl((U+V′) ∪ (U′+V))]`;
- `A ⅋̂ B = [(U′°+V°)° ∩ (U°+V′°)°, (U′°+V′°)°]`;
- `A ⊸̂ B := A^⊥ ⅋̂ B = [CS(A,B), {f : f∘U ⊆ V′}]` (series on `R∗⊗S` read as morphisms `R → S`);
- `1 = [F°]² = (I, F°, F)` and `⊥ = [F]² = (I, F, F°)`.

*Proof.* Dual: `A^⊥ = (R∗, U′°, U)`; its upper endpoint is the polar `U°` of its tests.
`⊗̂`: Thm 4.9 gives the tests `Z = (U + W°)° ∩ (T° + V)°` with `T = U′°`, `W = V′°`, so `W° = V′` and `T° = U′`;
`Z = ((U+V′) ∪ (U′+V))°`, whose polar is the stated closure.
`⅋̂`: dualise `A^⊥ ⊗̂ B^⊥ = [cl(U′°+V′°), cl((U′°+V°) ∪ (U°+V′°))]` with `[K,K′]^⊥ = [K′°, K°]` and `cl(E)° = E°`.
`⊸̂`: in the `⅋̂` formula put `A^⊥ = [U′°, U°]` for `A`; the polars of its endpoints are `U′` and `U`, so
`A^⊥ ⅋̂ B = [(U + V°)° ∩ (U′ + V′°)°, (U + V′°)°]`. For a morphism `f : R → S` read as a test of `R ⊗ S∗`,
Lemma 2.10(2) gives `f ⊥ (u + y)` iff `y∘f∘u ∈ F`, so `(U + Y)° = {f : f∘U ⊆ Y°}`. This gives
`{f : f∘U ⊆ V, f∘U′ ⊆ V′} = CS(A,B)` (N3.2) and `{f : f∘U ⊆ V′}`.
Units: `1 = (I, F°, F)` (Thm 4.9); `F = {0}°` (`x∘0 = x` for scalars) and `F°` are closed; `⊥ = 1^⊥`. ∎

*Consequences.* (i) The points of `A ⅋̂ B` are `CS(A^⊥, B)`. (ii) For closed-sides `A`, the maps `1 → A` are the
points of `A`, at every focus. *Proof of (ii):* `f` is a map `1 → [U,U′]` iff `f∘F° ⊆ U` (then also `⊆ U′`), and
`f∘c = c + f` for a scalar `c` (Lemma 2.10(2)). As `0 ∈ F°`, this forces `f ∈ U`. Conversely, if `f ∈ U`,
`c ∈ F°` and `x ∈ U°`, then `x∘(f + c) = x∘f + c ∈ F` (Lemma 2.10(3); `c ∈ F°` means `s + c ∈ F` for `s ∈ F`),
so `f + c ∈ cl U = U`. ∎

**N5.2 Tight types.** [in Paper III, cited: Thm 4.3; endpoints proved here] `A ⊗ B = [cl(U+V)]²`,
`A^⊥ = [U°]²`, `A ⅋ B = [(U°+V°)°]²`, `A ⊸ B = [Tight(A,B)]²`, `1 = [F°]²`, `⊥ = [F]²`. These are N5.1 at
`U = U′`, `V = V′` (Prop 4.10).

**N5.3 Slack types, in sides.** [in Paper III, cited: Def 4.6; with N1.4] `A ⊗ B = (R⊗S, U+V, Slack(A,B^⊥))`,
`A^⊥ = (R∗, T, U)`, unit `(I, {0}, F)`, `⊥_s = (I, F, {0})`. For types `A`, `B`, the slack tensor is
`(R⊗S, U+V, (U+V)°)`: the same tests as the tight one, and points not closed.

**N5.4 `F°` and the units.** [proved here; the first three rows in Paper III, cited: Prop 4.4]

| focus | `F°` | unit `(I,F°,F)` of types and closed sides | slack unit `(I,{0},F)` equal to it? |
|---|---|---|---|
| `F_fin` | `F_fin` | `(I, F_fin, F_fin) = ⊥` | no |
| `F_1` | `{0}` | `(I, {0}, F_1)` | yes |
| `F_GoI` | `G` | `(I, G, F_GoI)` | no |
| `F_set` | `P_d` | `(I, P_d, F_set)` | no |
| `{[ ]}` | `{0}` | `(I, {0}, {[ ]})` | yes |

(`F_set` and `{[ ]}` from N0.5.) The slack unit is a type iff `F° = {0}`, since `{0}° = F` always.

**N5.5 How `D`, `low` and `up` treat the connectives.** [proved here] All comparison maps below are identities
of `Prog`, so the coherence diagrams commute.
(a) `D` preserves `⊗`, `⅋`, duals and units on the nose (Prop 4.10).
(b) `low(A ⊗̂ B) = low A ⊗ low B` (both `[cl(U+V)]²`), and `low` preserves both units (they are types). For `⅋`,
only `id : low A ⅋ low B → low(A ⅋̂ B)` is a map, since `(U°+V°)° ⊆ (U′°+V°)° ∩ (U°+V′°)°` (from `U′° ⊆ U°`,
`V′° ⊆ V°`). So `low` is strict for `⊗` and lax for `⅋`.
(c) `up(A ⅋̂ B) = up A ⅋ up B` (both `[(U′°+V′°)°]²`), and `up` preserves the units. For `⊗`, only
`id : up(A ⊗̂ B) → up A ⊗ up B` is a map, since `(U+V′) ∪ (U′+V) ⊆ U′+V′`. So `up` is strict for `⅋` and oplax
for `⊗`.
(d) This is what doctrinal adjunction predicts: `up ⊣ D` with `D` strong makes `up` oplax, and `D ⊣ low` makes
`low` lax.
(e) *The inclusions can be strict.*
(i) Degenerate, at every focus for which `∅` is closed on `I` (so at the five foci). Let `A = (I,∅,∅) = [∅, All]`.
Then `A ⊗̂ A = [∅, ∅] = (I, ∅, All)` (as `∅ + K = ∅`), so `up(A ⊗̂ A) = (I, ∅, All)`, while
`up A ⊗ up A = [All]² = (I, All, ∅)`. There is no map `(I, All, ∅) → (I, ∅, All)`, so these objects are not
isomorphic at all, and `up` is not strong monoidal for `⊗` under any comparison maps. Dually,
`low(A ⅋̂ A) = (I, All, ∅)` and `low A ⅋ low A = (I, ∅, All)`, so `low` is not strong for `⅋`.
(ii) Not degenerate, at `{[ ]}` on `{a}` with the sign `+`: let `c_0 = nil`, `c_1 = (nil, nil)`, `p = [a⁺(c_0)]`,
`q = [a⁺(c_1)]`, and `A = [cl{p}, cl{p,q}]`, with a copy on `{b}`. By Lemma 4.2, the points of `up A ⊗ up A` are
`cl{p_a+p_b, p_a+q_b, q_a+p_b, q_a+q_b}`, and those of `up(A ⊗̂ A)` are `cl{p_a+p_b, p_a+q_b, q_a+p_b}`. The test
`x_sep := [a⁻(c_0), b⁻(y)] + [a⁻(c_1), b⁻(c_0)]` meets each of the last three in `[ ]` and `q_a + q_b` in `0`: by
hand, each clause of `x_sep` has one candidate partner per literal, and `c_0`, `c_1` do not unify; the
computation is also checked by the script at the end (Lemma 6.1). So `q_a + q_b` is not a point of `up(A ⊗̂ A)`, and
the comparison `id` is not invertible.

**N5.6 The slack tensor of two types need not be a type.** [proved here; the first example is Paper III's,
constructions.tex:326–331] At `{[ ]}`, `A = (I, {3/5·[ ]}, {2/5·[ ]})` is a type, and the slack `A ⊗ A` is
`(I, {6/5·[ ]}, ∅)`, not a type (`∅° = All`); its points have closure All, and `A ⊗̂ A = (I, All, ∅)`. At `F_1`,
`A = (I, L_{3/5}, L_{2/5})` is a type, and `A ⊗ A = (I, L_{6/5}, ∅)` (every `s` with `aug s = 6/5` is `½s + ½s`;
no `z` has `z + L_{3/5} ⊆ L_{2/5}`), not a type.

**N5.7 "On types, the last two constructions agree with the first" (constructions.tex:481–482).**
True for closed sides (Prop 4.10). [refuted] for slack types: on types the slack construction agrees with
the tight one on objects (types are slack types), on maps (N1.3) and on duals, but not on `⊗` (N5.6: the slack
tensor of two types need not be a type), nor, at `F_fin`, `F_GoI` and `F_set`, on the unit (N5.4). This also
contradicts constructions.tex:309–312, which says that the tensor products differ.

---

## Item 6. Proofs, uniform points, and what the intervals do and do not say

### N6.0 Restatements (all [in Paper III, cited])

- **Thm 5.3** (proofs.tex:88–93). Focus `F_fin`, `F_GoI` or `F_set`; types. For every unit-free MLL formula, the
  series of a linking is a uniform point iff the linking is a mix net. Scope: for every focus contained in
  `F_1` it fails even for linkings (proofs.tex:96–100).
- **Prop 5.4** (proofs.tex:329–352). Any focus; types. A uniform point need not be a proof-net series:
  (1) if some scalar `c ≠ 0` has `c + F ⊆ F` (e.g. `F_fin`, `F_GoI`, `c = [ ]`), then `S + c` is uniform whenever
  `S` is (e.g. `w + c`); (2) if `F` is closed under lowering coefficients (e.g. `F_fin`, `{0}`), then `0` is a
  uniform point of every formula that has one (e.g. `X^⊥ ⅋ X`); (3) if `F` is empty, or contains a nonzero
  scalar and has `M_C := sup_{s∈F} s(C) < ∞` for every configuration `C` without literals (e.g. `F_1`, `{[ ]}`),
  then every series on the interface of `D^⊥ ⅋ D`, `D := (X ⊗ X^⊥) ⊗ (Y ⊗ Y^⊥)`, is a uniform point.
- **Cor 5.5** (proofs.tex:405–411). Types. A uniform point need not be a proof-net series when
  `F = {s : aug(s) ∈ J}` for an **interval** `J ⊆ [0,∞]`, or when membership in `F` depends only on the
  coefficients `s(C)` for `C` in a finite set `K`.
- **Thm 5.7** (proofs.tex:486–491). Any focus with `[ ] ∈ F`; slack types. The uniform points of a formula are
  exactly the series of its proof nets.
- **Rem 5.10** (proofs.tex:762–772). For a formula with `k` different atoms, the proof of Thm 5.7 uses `8 + k`
  interpretations, and a series that is a point in these is a proof-net series; binary codes reduce this to
  `8 + ⌈log₂ k⌉`.
- **Thm 5.15** (proofs.tex:988–996). Focus `{[ ]}`; closed sides with `⊗̂`, `⅋̂`. The uniform points of a formula
  are exactly the series of its proof nets; the `8 + k` (or `8 + ⌈log₂ k⌉`) interpretations of Rem 5.10 suffice
  (they have closed sides by Prop 5.12, proofs.tex:830–844).
- **Prop 6.4** (finite.tex:141–150). Focus `F_1`; no types involved. For a sequent `Γ` with `n ≥ 1` atom leaves
  and `n` dual leaves, on its interface `R`, there is a set `T_Γ` of at most `3n + 9` tests with rational
  weights such that a point `u` of `R` **without plain terms** is orthogonal to `T_Γ` and to the switching tests
  of all switchings iff `u` is a proof-net series of `Γ`.
- **Prop 6.5** (finite.tex:250–256). Focus `F_1`; types. For `Γ = X_1^⊥, …, X_n^⊥, Y_1 ⊗ … ⊗ Y_m` (`n, m ≥ 1`,
  any brackets), a series **without plain terms** is uniform iff it is a proof-net series.
- **Rem 6.6** (finite.tex:406–419). At `F_1` the plain-term condition cannot be dropped: adding a plain term to
  one index leaves the interactions, links, equations, weights and automorphisms unchanged and changes only
  residuals, so the augmentation of every execution is unchanged.
- **Cor 6.7** (finite.tex:423–441). Focus `{[ ]}`. (1) Prop 6.4 holds with weights in `[0,∞]` and plain terms
  allowed. (2) So the proof-net series of `Γ` form `T°` for a set `T` of at most `3n + 9 + 2^p` tests (`p` pars),
  the points of the type `(R, T°, T°°)`. (3) In Prop 6.5's setting, with types, a series, plain terms allowed, is
  uniform iff it is a proof-net series.

### N6.1 Lemma S. [proved here]
If `{u}° ⊆ {u′}°`, then `u′` lies in every closed set that contains `u`.
*Proof.* If `K` is closed and `u ∈ K`, then `K° ⊆ {u}° ⊆ {u′}°`, so `u′` is orthogonal to `K°`, and
`u′ ∈ K°° = K`. ∎

### N6.2 Operations with `{u}° ⊆ {u′}°` on a fixed interface.
(a) `u′ = u + c` for a scalar `c` with `c + F ⊆ F`: `x∘(u + c) = x∘u + c` (Lemma 2.10(3)). [in Paper III,
cited: Prop 5.4(1) proof]
(b) `u′ ≤ u` coefficientwise, for `F` closed under lowering: each coefficient of `x∘u′` is at most that of
`x∘u` (Lemma 2.10(1)). [in Paper III, cited: Rem 5.6(1)]
(c) `u′ = u` with a plain term added to one clause, for **every aug-determined** `F`: by the argument of
Rem 6.6, `aug(x∘u′) = aug(x∘u)` for every test `x`, so `{u}° = {u′}°`. [proved here, by Rem 6.6's argument,
which Paper III states for `F_1` only]
(d) For `F_set`: changing nonzero weights to nonzero weights, or adding instances of clauses. [in Paper III,
cited: Rem 5.6(3), proofs.tex:466–473, and proofs.tex:79–84]

### N6.3 Uniform points of types and closed sides are closed under these operations. [proved here]
For types and for closed sides, the points of every formula in every interpretation form a closed set:
atoms and duals have closed sides, `cl(U+V)` is closed, and the points of a `⅋` are a polar. So the uniform
points of a formula are an intersection of closed sets, a closed set. By Lemma S, they are closed under every
operation `u ↦ u′` with `{u}° ⊆ {u′}°` on the interface of the formula. (The argument needs closed point
sets, so it does not apply to slack types, whose point sets need not be closed; this is consistent with
Thm 5.7, and is not offered as its explanation.)

### N6.4 Consequences. [proved here]
(a) Proof-net series are uniform points for types and for closed sides at every focus: this is the induction of
Thm 5.3's proof (axiom, `⅋`, `⊗`; proofs.tex:112–142) without its mix step, and for closed sides the induction
of N6.7 without the mix step.
(b) **At every aug-determined focus, neither types nor closed sides characterise the proofs.** For every formula
that has a proof net, add a plain term (e.g. `nil`) to one wire of a proof-net series `u`: by N6.2(c) and N6.3
the result is uniform, and it is not a sum of wires. This covers `F_1`, `F_fin`, `{0}`, `∅`, every `J`-focus
of Cor 5.5, and the power-of-2 focus of Rem 5.9 and the open-problem list.
(c) At `F_fin`, `F_GoI`, `F_set`, closed sides have the uniform point `w + [ ]` of `X^⊥ ⅋ X` (N6.2(a),
`c = [ ]`); at `F_fin` also `0` and `λw` for `λ ≤ 1` (N6.2(b)); at `F_set` also `w` plus an instance of it, and
`2w` (N6.2(d)).
(d) **A necessary condition.** If types, or closed sides, characterise the proofs at `F`, then `PN(F′)` is a
closed set (on the interface of `F′`) for every formula `F′`: the uniform points are closed (N6.3), contain
`PN(F′)` by (a), and equal it by hypothesis. In particular `{w}` must be closed on `{a_1⁻, a_2⁺}`. At `{[ ]}`
this holds, consistently with Cor 6.7(2).

### N6.5 Closed-sides uniform points are tight uniform points. [proved here]
At every focus, every uniform point for closed sides is a uniform point for types. The inclusion is strict at
`{[ ]}`: `0` is tight-uniform on `D^⊥ ⅋ D` (Prop 5.4(3)) but not closed-sides-uniform (Thm 5.15).
*Proof.* Every interpretation by types is one by closed sides (Prop 4.10), and on types `⊗̂`, `⅋̂`, `^⊥` agree with
`⊗`, `⅋`, `^⊥` (Prop 4.10), so the formula denotes the same object. ∎

### N6.6 `X^⊥ ⅋ Y` and `X^⊥ ⅋ X`. [proved here]
At every focus, for `X^⊥ ⅋ Y` (`X ≠ Y`) and for `X^⊥ ⅋ X`, the uniform points for closed sides and for types
coincide.
*Proof.* `⊆` is N6.5. Conversely, let `f` be tight-uniform, and let `A = [U,U′]`, `B = [V,V′]` interpret `X`, `Y`
(with `A = B` for `X^⊥ ⅋ X`). The points of `A^⊥ ⅋̂ B` are `CS(A,B)` (N5.1), i.e. the `f` with `f∘U ⊆ V` and
`f∘U′ ⊆ V′` (N3.2). The first holds because `f` is a map `[U]² → [V]²` (the types `low A`, `low B`), the second
because it is a map `[U′]² → [V′]²` (`up A`, `up B`). ∎
*Corollary.* At `{[ ]}`, the tight-uniform points of `X^⊥ ⅋ X` are exactly `{w}` (Thm 5.15 for this formula plus
N6.6), and `X^⊥ ⅋ Y` has none. So at `{[ ]}` types characterise the proofs of `X^⊥ ⅋ X`, though not of
`D^⊥ ⅋ D`.

### N6.7 Thm 5.3 holds for closed sides. [proved here]
For `F_fin`, `F_GoI`, `F_set`, with closed sides, the series of a linking is a uniform point iff the linking is a
mix net.
*Proof.* *Non-mix linkings:* they are not tight-uniform (Thm 5.3), hence not closed-sides-uniform (N6.5).
*Mix nets:* by Fleury–Retoré (cited by Paper III), induct on a cut-free proof with mix, as in Thm 5.3's proof.
- *Axiom:* the wire is `id`, a map `A → A`, hence a point of `A^⊥ ⅋̂ A` (N5.1).
- *`⅋`:* nothing changes.
- *Mix:* for `Γ = [U,U′]`, `Δ = [V,V′]` and points `p ∈ U`, `q ∈ V`, the points of `Γ ⅋̂ Δ` are the series
  orthogonal to `x + y` with `x ∈ U′° ⊆ U°`, `y ∈ V°`, and to `x′ + y′` with `x′ ∈ U°`, `y′ ∈ V′° ⊆ V°` (N5.1).
  By Lemma 2.10(3), `(x+y)∘(p+q) = x∘p + y∘q ∈ F + F ⊆ F`.
- *`⊗`:* `p ∈ points(Γ ⅋̂ G) = CS(Γ^⊥, G)` and `q ∈ CS(Δ^⊥, H)` (N5.1(i)). By functoriality of `⊗̂` (Thm 4.9,
  "Maps"), `p + q ∈ CS(Γ^⊥ ⊗̂ Δ^⊥, G ⊗̂ H)`, the points of `Γ ⅋̂ Δ ⅋̂ (G ⊗̂ H)`, up to the relabelling
  isomorphisms. If `Γ` is empty, read `Γ^⊥` as `1`: then `p ∈ points(G) = CS(1, G)` (N5.1(ii)) and
  `1 ⊗̂ Δ^⊥ = Δ^⊥` (Thm 4.9, unit). If both are empty, `p + q ∈ U_G + U_H ⊆ cl(U_G + U_H)`.
The focus enters only through `F + F ⊆ F`, which holds for all three foci. ∎

### N6.8 When are the scalars points of `A ⊗̂ A^⊥`? [proved here]
Let `F` be nonempty with `M_C < ∞` for every configuration `C` without literals (as for `F_1`, `{[ ]}`), and let
`A = [U,U′]` on `R`. The points of `A ⊗̂ A^⊥` are `cl(U + U′°) = {z : z∘U ⊆ U′}°`, with `z : R → R` read as a test
of `R ⊗ R∗`. Then `F ⊆ points(A ⊗̂ A^⊥)` iff `lf(z) = 0` for every `z` with `z∘U ⊆ U′`.
*Proof.* The first equality is N5.1 with N0.2. A scalar `c` is a point iff `z∘c = c + lf(z) ∈ F` for all such
`z` (F1). `⇐` is clear. `⇒`: if `F + lf(z) ⊆ F` and `lf(z)(C) > 0`, then for `s ∈ F` the scalars
`s + n·lf(z)` lie in `F` for all `n`, with coefficients of `C` unbounded, contradicting `M_C < ∞`. ∎
- *Types (`U = U′`) with a point and a test:* every map `A → A` has `lf = 0`, so `F ⊆ points(A ⊗ A^⊥)`. [in
  Paper III, cited: Prop 5.4(3), first step, proofs.tex:380–387]
- *The free atom at `{[ ]}`:* `A_free := ({a}, {p}, {x})` with `p = [a⁺(y)]`, `x = [a⁻(y)]` has closed sides
  (Prop 5.12, cited) and is not a type: `[a⁺(c_0)] ∈ {x}° \ {p}`, since `x∘[a⁺(c_0)] = [ ]`. Without Prop 5.12:
  `[a⁺(c_0)] ∉ cl{p}`, since `[a⁻(c_1)] ∈ {p}°` meets `[a⁺(c_0)]` in `0`. With `z := ½·id + ½·[ ]`,
  `z∘p = ½p + ½[ ] ∈ {x}° = U′`, so `z∘U ⊆ U′` (Lemma 4.8), and `lf(z) = ½[ ] ≠ 0`. So `[ ]` is not a point of
  `A_free ⊗̂ A_free^⊥`. Directly: `z` meets the generator `p + x_b` in `[ ]` and the scalar `[ ]` in `3/2·[ ]`
  (hand computation; also by the script at the end). This agrees with Lemma 5.13, which makes `{p + x_b}` the whole
  point set.
So the first step of Prop 5.4(3)'s proof is false for closed sides. This is a fact about one step of a proof, not
an explanation of Thm 5.15.

### N6.9 Non-tight atoms are necessary at `{[ ]}`. [proved here]
At `{[ ]}`, every family of closed-sides interpretations whose common points of `D^⊥ ⅋ D` are exactly
`PN(D^⊥ ⅋ D)` contains an interpretation with a non-tight atom: in an interpretation by types every series is a
point of `D^⊥ ⅋ D` (Prop 5.4(3); the formula denotes the same object, Prop 4.10), including `0 ∉ PN`. The
interpretations of Rem 5.10 have non-tight atoms (Prop 5.12, last sentence). This says that non-tightness is
necessary, not why it suffices.

### N6.10 What each construction recovers, at the five foci

| construction | `F_fin` | `F_GoI` | `F_set` | `F_1` | `{[ ]}` |
|---|---|---|---|---|---|
| types | linkings: mix nets (5.3); non-proofs `w + [ ]`, `0`, `λw` (5.4, 5.6) | linkings: mix nets (5.3); `w + [ ]` (5.4(1)) | linkings: mix nets (5.3); `w + [ ]`, `2w` (5.6(3)) | fails (5.4(3), N6.4(b)); Prop 6.5's class without plain terms | fails on `D^⊥⅋D` (5.4(3)); Cor 6.7(3) class; `X^⊥⅋X` characterised (N6.6) |
| slack | proof nets (5.7) | proof nets (5.7) | proof nets (5.7) | proof nets (5.7) | proof nets (5.7) |
| closed sides | linkings: mix nets (N6.7); `w + [ ]`, `0`, `λw` (N6.4(c)) | linkings: mix nets (N6.7); `w + [ ]` (N6.4(c)) | linkings: mix nets (N6.7); `w + [ ]`, `2w` (N6.4(c)) | fails: `w` plus a plain term (N6.4(b)) | proof nets (5.15) |

### N6.11 What is not known [open]

1. Whether some focus makes types characterise the proofs. Excluded so far: Prop 5.4(1)–(3), Cor 5.5, and now
   every aug-determined focus (N6.4(b)), the power-of-2 focus included. Necessary: `PN(F)` closed for every
   formula (N6.4(d)).
2. Which foci make closed sides characterise the proofs. Known: yes at `{[ ]}` (Thm 5.15); no at `F_fin`,
   `F_GoI`, `F_set`, `F_1` and every aug-determined focus (N6.4).
3. Closed sides at `F_1` among series without plain terms (the analogue of Prop 6.5): unknown, even for
   `D^⊥ ⅋ D` (is `0` closed-sides-uniform there?).
4. Whether `J : CS → Slack` has an adjoint at `F_fin`, `F_GoI`, `F_set` (N2.7).
5. A description of all tight-uniform and closed-sides-uniform points at `F_fin`, `F_GoI`, `F_set` beyond
   linkings; e.g. whether every uniform point of `X^⊥ ⅋ X` arises from `w` by the operations of N6.2.
6. The formulas for which closed-sides-uniform = tight-uniform. Known: `X^⊥ ⅋ Y` and `X^⊥ ⅋ X` at every focus
   (N6.6); not `D^⊥ ⅋ D` at `{[ ]}` (N6.5).
7. Any theorem that derives Thm 5.15, or the failure of Prop 5.4(3) for closed sides, from the interval
   description.

### N6.12 Does interval structure explain why tight types admit non-proof uniform points while slack types and closed sides do not?
No such theorem is known, and the question presupposes something false:

- Closed sides do admit non-proof uniform points at `F_fin`, `F_GoI`, `F_set`, `F_1` and at every aug-determined
  focus (N6.4). Among the five foci, the contrast "types fail, closed sides succeed" holds only at `{[ ]}`.
- Slack types are not determined by intervals (N3.4, N3.5), and closing does not commute with the slack tensor
  (N3.7). So no statement about intervals can account for Thm 5.7.
- What is proved at the level of intervals: closed-sides maps are pairs of tight maps (N3.2, N3.3), hence
  closed-sides-uniform ⊆ tight-uniform with equality on `X^⊥ ⅋ Y` (N6.5, N6.6). The tensor's upper endpoint
  mixes endpoints (`cl((U+V′) ∪ (U′+V))`, N5.1). `low` is strict for `⊗` but only lax for `⅋`, and `up` the
  reverse, with strict examples (N5.5). In a closed-sides interpretation, the leaves `X` and `X^⊥` have lower
  endpoints `low A` and `low(A^⊥) = (up A)^⊥` (N4.1), which are dual types only when `A` is tight. The
  scalar criterion N6.8 says exactly when the first step of Prop 5.4(3) survives. N6.9 says non-tight atoms are
  necessary at `{[ ]}`.
- None of these is a theorem of the form "the uniform points are proof nets because …". Such a statement remains
  open (N6.11.7).

---

## Item 7. Smallest worked examples

**(a) A slack type with non-closed sides.** [proved here]
- At `F_1` on `I`: `(I, {½[ ]}, {½[ ]})`. Orthogonal (augmentation 1); `cl{½[ ]} = L_{1/2}` on both sides.
- At `F_fin`, `F_GoI`, `F_set` on `I`: `(I, {[ ]}, {[ ]})`, with closure `F_fin`, `F_GoI`, `F_set` respectively
  (N0.5).
- At `{[ ]}` no slack type on `I` has both sides non-closed: if both sides are nonempty they are singletons
  `{a·[ ]}`, `{(1−a)·[ ]}`, which are closed, and `∅` is closed. One-sided: `(I, {6/5·[ ]}, ∅)`, with points of
  closure All. (A two-sided example at `{[ ]}` on a larger interface was not attempted.)

**(b) Closing changes a side.** [proved here] For `A = (I, {½[ ]}, {½[ ]})` at `F_1`: `P(A) = (I, L_{1/2}, {½[ ]})`,
`Q(A) = (I, {½[ ]}, L_{1/2})`, `C(A) = (I, L_{1/2}, L_{1/2})`, which is a type (`L_{1/2}° = L_{1/2}`). `id` is a map
`A → P(A)` and `Q(A) → A`, but not `A → Q(A)` or `P(A) → A`.

**(c) A closed-sides object that is not a type.** [proved here]
- At every one of the five foci: `(I, ∅, ∅) = [∅, All]`, since `∅° = All ≠ ∅`.
- With both sides nonempty, on `I`: at `F_GoI`, `(I, F_GoI, F_GoI) = [F_GoI, G]`, whose lower part is `⊥` and
  upper part `1`; at `F_set`, `(I, F_set, F_set) = [F_set, P_d]`. At `F_fin`, `F_1` and `{[ ]}` none exists on
  `I`: there every non-tight interval on `I` has an empty side (N0.5).
- At `{[ ]}` on `{a}`: the free atom `A_free = ({a}, {[a⁺(y)]}, {[a⁻(y)]})` (N6.8). At `F_1` on `{a}`:
  `({a}, cl{[a⁺(y)]}, cl{[a⁻(y)]})`, non-tight by the same two tests (`[a⁻(c_1)]` meets `[a⁺(y)]` with
  augmentation 1 and `[a⁺(c_0)]` with augmentation 0). At `F_fin` on `{a}`: not determined.

**(d) A slack tensor that does not keep closed points.** [proved here; Paper III's example,
constructions.tex:326–331] At `{[ ]}`, `A = (I, {3/5·[ ]}, {2/5·[ ]})`, a type: the slack `A ⊗ A = (I, {6/5·[ ]}, ∅)`
has non-closed points. At `F_1`: `(I, L_{3/5}, L_{2/5})`, with slack square `(I, L_{6/5}, ∅)` (N5.6).

**(e) The units, and the types of identities.** [proved here] I read "identity types" as the objects that
`X^⊥ ⅋ X` denotes, `A ⊸ A`, whose points are the endomorphisms (`id` among them), and also treat the units, which
are the identities for `⊗` and `⅋`.
- Units per focus: N5.4. In every construction the maps `1 → A` are the points of `A` (N5.1(ii); for slack, a
  map `(I,{0},F) → A` is an `f ∈ U`, as `T∘f ⊆ F` then holds). Unit laws: `A ⊗ 1_s = A` (N1.4(d));
  `A ⊗̂ 1 = A`, in endpoints `[cl(U + F°), cl((U+F°) ∪ (U′+F°))] = [U, U′]`, since `(U + F°)° = U°` (Lemma 4.2,
  `F° = cl{0}`) and `U° ∩ U′° = U′°`.
- `A ⊸̂ A = [CS(A,A), {f : f∘U ⊆ U′}]` for closed sides; `[End A]²` for a type; `(R∗⊗R, Slack(A,A), U + T)` for
  slack.
- On `I` at `F_1`, for the type `[L_a]²`: `End = {f : f + L_a ⊆ L_a} = {0}`, so `A ⊸ A = [{0}]² = 1`. Likewise
  at `{[ ]}` for `[{c·[ ]}]²`. For the non-tight `[∅, All]`: `A ⊸̂ A = [All]² = (I, All, ∅)`, not `1`.
- Uniform points of `X^⊥ ⅋ X`: always `w`. At `{[ ]}`, exactly `{w}` in all three constructions (Thm 5.7,
  Thm 5.15, N6.6). At `F_fin`, `F_GoI`, `F_set`, more, for types and closed sides (N6.4(c)). At `F_1`, `w` plus
  a plain term, for types and closed sides (N6.4(b)).

---

## Where Paper III's current text disagrees with this note

**Statements that are false or settled otherwise**

1. constructions.tex:481–482, "On types, the last two constructions agree with the first." False for slack types:
   the slack tensor of two types need not be a type (N5.6; Paper III's own example at constructions.tex:326–331),
   and at `F_fin`, `F_GoI`, `F_set` the slack unit `(I,{0},F)` is not the unit `(I,F°,F)` of types, nor a type
   (N5.4). The sentence also contradicts constructions.tex:309–312. True for closed sides (Prop 4.10). (N5.7)
2. proofs.tex:714–720 (Rem 5.9) and limitations.tex:159–162. The power-of-2 focus is said not to be ruled out,
   and the open problem is posed with it as a candidate. It is ruled out: it is aug-determined, and Rem 6.6's
   argument (finite.tex:406–419), applied to the wire, gives a non-proof uniform point for types at every
   aug-determined focus (N6.4(b)). Cor 5.5's first case holds for every `J ⊆ [0,∞]`, not only intervals.

**Omissions**

3. Table 1 (proofs.tex:1038–1061), the closed-sides bullet of Sec 5.6 (proofs.tex:1083–1087), abstract.tex:20–22
   and introduction.tex:120–124 report closed sides only at `{[ ]}`. At `F_fin`, `F_GoI`, `F_set`, Thm 5.3 holds
   for closed sides (N6.7), and closed sides have non-linking uniform points (`w + [ ]`); at `F_1` and every
   aug-determined focus they do not characterise the proofs (N6.4). Nothing printed is false, but a reader can
   infer the opposite.
4. constructions.tex:309–312 says types and slack types differ in the tensor product. It omits that the units also
   differ at `F_fin`, `F_GoI`, `F_set` (N5.4).
5. Rem 6.6 (finite.tex:406–419) states the plain-term argument at `F_1`, for proof nets in Props 6.4/6.5. The
   argument holds for every aug-determined focus, every point, and closed sides too (N6.2(c), N6.4(b)).

**Imprecise wording**

6. introduction.tex:185–188, "Slack types with closed sides extend their slack category". `CS` is a full
   subcategory of the slack category, with the closed tensor `P(A ⊗ B)` (N2.4) and, at `F_fin`, `F_GoI`, `F_set`,
   another unit (N5.4). At `{[ ]}` and `F_1` it is neither reflective nor coreflective in it (N2.5). "Restrict
   and re-close" is accurate; "extend" is not.
7. Thm 4.9's statement (constructions.tex:365–366) calls `Z = (U + W°)° ∩ (T° + V)°` "the set of the tests of
   `A ⊗ B` in Definition 4.6". This holds because `T` and `W` are closed (as the proof uses). It would be wrong
   for general slack types, but there is no error in context.

Not disagreements, for the record: Def 4.6, Fact 4.7 (as far as re-proved in N1.4), Lemma 4.2, Lemma 4.8,
Thm 4.9, Prop 4.10, the example at constructions.tex:326–331, and Thm 4.9's remark that for `{[ ]}` the unit is
the slack unit (it holds exactly when `F° = {0}`, so also at `F_1`) all agree with this note.

---

## Star computations

A short script executes stars by Paper III's Lemma 6.1 (Stars), with Robinson unification. Its output, in the notation of
N5.5(e)(ii) and N6.8 (`{(): '1'}` is the scalar `[ ]`, `{}` is `0`):

```
x_sep o p_a+p_b = {(): '1'}
x_sep o p_a+q_b = {(): '1'}
x_sep o q_a+p_b = {(): '1'}
x_sep o q_a+q_b = {}
z o (p + x_b) = {(): '1'}
z o [ ] = [ ] + 1/2 [ ] = 3/2 * [ ]
[a-(c1)] o [a+(y)] = {(): '1'}
[a-(c1)] o [a+(c0)] = {}
[a-(y)] o [a+(c0)] = {(): '1'}
```

Every computation there is also done by hand in the note.
