import TranscendentalSyntax.Execution.Agreement
import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Interactions.Interaction
import TranscendentalSyntax.Interactions.Literals
import TranscendentalSyntax.Terms.Term

/-!
# ES2022's proof-structures, vehicles and tests for multiplicative linear logic

Section 4 of Eng and Seiller's 2022 paper (ES2022) translates the proof-structures of
multiplicative linear logic into constellations. This module states, in ES2022's
words and as finite data, what the adequacy check of `docs/reconstruction.md` (§4.2,
item 6, and §4.3) needs:

* proof-structures (Definition 4.1), their conclusions and atoms (Notation 4.4), and
  switchings (Definition 4.23);
* the addresses of atoms (Definitions 4.8 and 4.9, with the shape of Definition 4.11);
* the vehicle `+t.Φax_S`: the constellation of axioms (Definition 4.17) under the full
  colouration by `+t` (Definition 4.16);
* the test `Φtest(φ)_S` of a switching `φ` (Definition 4.27);
* the programme `+t.Φax_S ⊎ Φtest(φ)_S` that ES2022's Theorem 4.31 executes, as a
  programme of this library.

**Terms.** ES2022's terms have function symbols with arities. A ranked term
`f(a₁, …, aₙ)` is the term `pair (symbol f) [a₁, …, aₙ]`, where a list is built with the
symbol `nil` (`docs/reconstruction.md` §2.1). The coloured ray `±k(a)`, written `±k.a`
(Notation 4.12), is the literal `±k([a])`: its colour `±k` is the sign `±` and the
symbol `k`. An uncoloured ray is a term. A star is a clause and a constellation a list
of clauses.

**What is proved.** For every proof-structure that meets Definition 4.1's conditions
(`ProofStructure.WellFormed`) and every switching `φ`:

* the only colours of the programme are `±c` and `±t`, and each of its literals has one
  of five shapes (`ProofStructure.shape_of_mem`, `ProofStructure.symbol_of_mem`);
* every literal of the programme is complementary to a literal of the programme
  (`ProofStructure.partner`): each address `−t.addr_S(v, X)` of the test is the
  complement of the vehicle's `+t.addr_S(v, X)` and conversely
  (`ProofStructure.address_mem`); and each vertex `v` has `+c.p_v(g·X)` in the star of
  the hyperedge whose target it is, and `−c.p_v(g·X)` or `−c.p_v(X)` in the star of the
  hyperedge whose source it is, of the cut it meets, or of its conclusion
  (`ProofStructure.exists_cPos`, `ProofStructure.exists_cNeg`);
* so closure and structural maximality accept the same interactions on the programme,
  on any selection of symbols (`ProofStructure.everyLiteralHasPartner`,
  `ProofStructure.accepted_iff`); their executions correspond class by class with equal
  resolvents (`TranscendentalSyntax.EveryLiteralHasPartner.toMaximal` and the lemmas
  after it), and they have exactly one class, or finitely many, together
  (`ProofStructure.oneClass_iff`, `ProofStructure.finiteClasses_iff`).

This is item 6 of §4.2 of `docs/reconstruction.md`. Theorem 4.31 and Corollary 4.32 are
statements about the execution of these programmes. Structural maximality is the
completion that corresponds to ES2022's saturation (Definition 2.19; the paper's
Fact 2.10), and on these programmes closure keeps the same interactions, so those
statements read the same under either completion. Neither Theorem 4.31 nor the
correspondence between this library's structurally maximal execution and ES2022's `Ex`
is proved here.

The proofs use only some of Definition 4.1's conditions: that sources and targets are
vertices, the numbers of sources and targets of Figure 21c, and that every vertex is the
target of a hyperedge. They use neither the uniqueness conditions, nor the condition on
cuts, nor acyclicity.

**Fixtures.** The constellations of axioms and of cuts of Figure 22's proof-structure are
those of Example 4.20, and its addresses are Example 4.10's (`figure22_axiomStars`,
`figure22_cutStars`, `figure22_address_one`, `figure22_address_three`); Example 4.21's
structure translates as printed (`example421_axiomStars`, `example421_cutStars`), and its
test under `⅋L` is as Definition 4.27 gives it by hand (`example421_test_left`); and
the programme of Figure 29 is the one printed there, with the reading of its second
atom star stated below (`figure29_programme`). The three structures are well formed.

**Readings of ES2022.**

* *Hypergraphs.* `in(e)` and `out(e)` are sets (Definition B.1), ordered left then right
  (Convention 4.2; Notation 4.3 for an axiom's conclusions). Here they are lists of
  distinct vertices.
* *Vertices.* Vertices are natural numbers, as in Figure 22, and the symbol `p_v` is
  indexed by vertices. ES2022's basis (p. 34) lists `p_A` for formulas `A`, but its
  addresses (Definition 4.9, Example 4.10), vehicle and cuts (Definition 4.17) and tests
  (Definition 4.27) index `p` by vertices. The symbols `q_A` are not needed.
* *Addresses.* Definition 4.9 recurses along Remark 4.7's inductive reading of a
  proof-structure, and its third and fourth clauses name the atom `v` where the premise
  above which it lies is meant (Figure 26 and Example 4.10 show the intended address).
  Here the address of an atom `v` is computed by descending from `v` through ⊗ and ⅋
  hyperedges, cuts ignored, to the conclusion `c` of `S` without its cuts, and is
  `p_c(f₁ · (f₂ · (… · (fₙ · X))))`, where `fᵢ` is `l` or `r` as the path from `c` turns
  to a left or a right premise. Definition 4.1 does not exclude a directed cycle of ⊗ and
  ⅋ hyperedges, on which Remark 4.7's induction has no base; there the descent stops
  after as many steps as there are hyperedges. Nothing proved here depends on where it
  stops: the vehicle and the tests use the same address.
* *Full colouration.* Definition 4.16 is garbled ("a colour shift such that µ(x) = c").
  As Example 4.20 and Figure 29 use it, `+t.Φ` colours every ray of `Φ`, all uncoloured,
  with `+t`; `−c.Φcut_S` likewise with `−c`.
* *Tests.* In Definition 4.27, `out(e) = {u, w}` for a ⊗ or ⅋ hyperedge is read as its
  sources `in(e) = {u, w}`, `u` the left one: its target is `v`, and the proof of
  Lemma 4.28 gives a hyperedge's sources as `in(e)`. The ray `−addr_S(v, X)` is read as
  `−t.addr_S(v, X)`, as in Figure 28; Figure 29 prints its second atom star with `+t`,
  read as a misprint for `−t`. The cases of Definition 4.27 add up: a conclusion of `S`
  contributes the star of the hyperedge whose target it is and the star
  `[−c.p_v(g·X), p_v(X)]`, as in Figure 29. The stars a vertex contributes as a target
  are summed over the hyperedges whose target it is; in a well-formed structure there is
  exactly one. Each cut contributes the star `[−c.p_{←e}(X), −c.p_{→e}(X)]` of
  `−c.Φcut_S`.
* *Switchings.* A switching `ϕ : ⅋(S) → {⅋L, ⅋R}` (Definition 4.23) is a function on
  hyperedge names whose values off the ⅋ hyperedges are not used; `⅋L` is `left` and
  `⅋R` is `right`.
* *Sum.* ES2022's disjoint union `⊎` of constellations is the concatenation of lists,
  read as a programme indexed by the positions of the list, so equal stars stay
  distinct.
-/

namespace TranscendentalSyntax.ES2022.MLL

/-! ## Terms -/

/-- The function symbols of ES2022's translation of proof-structures (p. 34): the
symbols `c` and `t` of the colours `±c`, for computation, and `±t`, for testing; the
constants `l`, `r` and `g`; the binary `·`; a unary `p_v` for each vertex `v`; and `nil`,
which ends the lists of the encoding of ranked terms. -/
inductive Symbol where
  | c
  | t
  | l
  | r
  | g
  | dot
  | p (v : Nat)
  | nil
  deriving DecidableEq, Repr

/-- The list `[a₁, …, aₙ]`: `pair a₁ (… (pair aₙ nil))`. -/
def list : List (Term Symbol) → Term Symbol
  | [] => .symbol .nil
  | a :: as => .pair a (list as)

/-- The ranked term `f(a₁, …, aₙ)`, encoded as `pair (symbol f) [a₁, …, aₙ]`. -/
def app (f : Symbol) (as : List (Term Symbol)) : Term Symbol :=
  .pair (.symbol f) (list as)

/-- The variable `X`, the only variable of ES2022's basis here. -/
def X : Term Symbol := .var 0

/-- The term `a · b`. -/
def dot (a b : Term Symbol) : Term Symbol := app .dot [a, b]

/-- The term `g · X`. -/
def gX : Term Symbol := dot (app .g []) X

/-- The term `p_v(a)`. -/
def loc (v : Nat) (a : Term Symbol) : Term Symbol := app (.p v) [a]

/-- The coloured ray `±k.a` (Notation 4.12): the literal `±k([a])`. -/
def colouredRay (s : Sign) (k : Symbol) (a : Term Symbol) : Literal Symbol :=
  ⟨s, k, list [a]⟩

/-- The ray `±t.a`, as an item. -/
def tRay (s : Sign) (a : Term Symbol) : Item Symbol :=
  .literal (colouredRay s .t a)

/-- The ray `±c.p_v(a)`, as an item. -/
def cRay (s : Sign) (v : Nat) (a : Term Symbol) : Item Symbol :=
  .literal (colouredRay s .c (loc v a))

@[simp] theorem subst_list (ρ : Nat → Term Symbol) (as : List (Term Symbol)) :
    (list as).subst ρ = list (as.map (Term.subst ρ)) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [list, ih]

@[simp] theorem subst_app (ρ : Nat → Term Symbol) (f : Symbol) (as : List (Term Symbol)) :
    (app f as).subst ρ = app f (as.map (Term.subst ρ)) := by
  simp [app]

/-- Two coloured rays with the same colour symbol, opposite signs and the same term are
complementary. -/
theorem colouredRay_complementary {s s' : Sign} (hs : s ≠ s') (k : Symbol) (a : Term Symbol) :
    (colouredRay s k a).Complementary (colouredRay s' k a) :=
  ⟨hs, rfl, Term.var, Term.var, rfl⟩

/-- `±c.p_v(g·X)` and `∓c.p_v(X)` are complementary: `X` is renamed to `g·X`. -/
theorem colouredRay_gX_X_complementary {s s' : Sign} (hs : s ≠ s') (v : Nat) :
    (colouredRay s .c (loc v gX)).Complementary (colouredRay s' .c (loc v X)) :=
  ⟨hs, rfl, Term.var, fun _ => gX, rfl⟩

/-! ## Proof-structures -/

/-- A side: left or right. It is a premise's side in a path address (`l` or `r`,
Definition 4.9) and a switching's choice (`⅋L` or `⅋R`, Definition 4.23). -/
inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

/-- The constant of a side in a path address: `l` or `r`. -/
def Side.symbol : Side → Symbol
  | .left => .l
  | .right => .r

/-- The labels of hyperedges (Definition 4.1): `⊗`, `⅋`, `ax` and `cut`. -/
inductive Label where
  | tensor
  | par
  | ax
  | cut
  deriving DecidableEq, Repr

/-- The number of sources of a hyperedge with a label (Figure 21c). -/
def Label.sourceCount : Label → Nat
  | .ax => 0
  | _ => 2

/-- The number of targets of a hyperedge with a label (Figure 21c). -/
def Label.targetCount : Label → Nat
  | .ax => 2
  | .cut => 0
  | _ => 1

/-- A proof-structure `S = (V, E, in, out, ℓE)` (Definition 4.1), as finite data: its
vertices, natural numbers as in Figure 22; its hyperedges, by name; for each hyperedge
its sources `in(e)` and its targets `out(e)`, left then right (Convention 4.2 and
Notation 4.3); and its label `ℓE(e)`. Only the values of `sources`, `targets` and
`label` on hyperedges are used. -/
structure ProofStructure where
  vertices : List Nat
  edges : List Nat
  sources : Nat → List Nat
  targets : Nat → List Nat
  label : Nat → Label

/-- A switching (Definition 4.23): `⅋L` (`left`) or `⅋R` (`right`) for each hyperedge; only
its values on `⅋` hyperedges are used. -/
abbrev Switching := Nat → Side

namespace ProofStructure

variable (S : ProofStructure)

/-- `v` is the target of a hyperedge labelled `k`. -/
def IsTargetOf (k : Label) (v : Nat) : Prop :=
  ∃ e ∈ S.edges, S.label e = k ∧ v ∈ S.targets e

instance (k : Label) (v : Nat) : Decidable (S.IsTargetOf k v) :=
  inferInstanceAs (Decidable (∃ e ∈ S.edges, S.label e = k ∧ v ∈ S.targets e))

/-- `v` is an atom (Notation 4.4): a target of an axiom. -/
def IsAtom (v : Nat) : Prop := S.IsTargetOf .ax v

instance (v : Nat) : Decidable (S.IsAtom v) :=
  inferInstanceAs (Decidable (S.IsTargetOf .ax v))

/-- `v` is a conclusion of `S` (Notation 4.4): no hyperedge has it as a source. -/
def isConclusion (v : Nat) : Bool :=
  S.edges.all fun e => !(S.sources e).contains v

theorem isConclusion_iff {v : Nat} :
    S.isConclusion v = true ↔ ∀ e ∈ S.edges, v ∉ S.sources e := by
  simp [isConclusion]

/-- The vertices a cut connects meet Definition 4.1's condition: the conclusion of a ⅋
hyperedge and that of a ⊗ hyperedge, in either order, or two atoms. -/
def CutCondition : List Nat → Prop
  | [u, w] => (S.IsTargetOf .par u ∧ S.IsTargetOf .tensor w) ∨
      (S.IsTargetOf .tensor u ∧ S.IsTargetOf .par w) ∨ (S.IsAtom u ∧ S.IsAtom w)
  | _ => False

instance : ∀ vs : List Nat, Decidable (S.CutCondition vs)
  | [u, w] => inferInstanceAs (Decidable ((S.IsTargetOf .par u ∧ S.IsTargetOf .tensor w) ∨
      (S.IsTargetOf .tensor u ∧ S.IsTargetOf .par w) ∨ (S.IsAtom u ∧ S.IsAtom w)))
  | [] => isFalse id
  | [_] => isFalse id
  | _ :: _ :: _ :: _ => isFalse id

/-- **Definition 4.1's conditions.** `V` and `E` are sets and `(V, E, in, out)` is a
directed hypergraph whose `in(e)` and `out(e)` are sets of vertices; the hyperedges have
the arities of Figure 21c; each vertex is the target of exactly one hyperedge and the
source of at most one; and each cut connects the conclusion of a ⅋ hyperedge with the
conclusion of a ⊗ hyperedge, or two atoms. -/
structure WellFormed : Prop where
  vertices_nodup : S.vertices.Nodup
  edges_nodup : S.edges.Nodup
  sources_mem : ∀ e ∈ S.edges, ∀ v ∈ S.sources e, v ∈ S.vertices
  targets_mem : ∀ e ∈ S.edges, ∀ v ∈ S.targets e, v ∈ S.vertices
  sources_nodup : ∀ e ∈ S.edges, (S.sources e).Nodup
  targets_nodup : ∀ e ∈ S.edges, (S.targets e).Nodup
  sources_length : ∀ e ∈ S.edges, (S.sources e).length = (S.label e).sourceCount
  targets_length : ∀ e ∈ S.edges, (S.targets e).length = (S.label e).targetCount
  target_exists : ∀ v ∈ S.vertices, ∃ e ∈ S.edges, v ∈ S.targets e
  target_unique : ∀ v ∈ S.vertices, ∀ e ∈ S.edges, ∀ e' ∈ S.edges,
    v ∈ S.targets e → v ∈ S.targets e' → e = e'
  source_unique : ∀ v ∈ S.vertices, ∀ e ∈ S.edges, ∀ e' ∈ S.edges,
    v ∈ S.sources e → v ∈ S.sources e' → e = e'
  cut : ∀ e ∈ S.edges, S.label e = .cut → S.CutCondition (S.sources e)

/-! ## Addresses -/

/-- The ⊗ or ⅋ hyperedge of which `v` is a source, if there is one: its target, and
whether `v` is its left or its right source. Cuts are ignored, since addresses are taken
in `S` without its cuts (Definition 4.9). -/
def below (v : Nat) : Option (Nat × Side) :=
  match S.edges.find? (fun e =>
      (S.label e == .tensor || S.label e == .par) && (S.sources e).contains v) with
  | some e =>
    match S.sources e, S.targets e with
    | [u, _], [w] => some (w, if u == v then .left else .right)
    | _, _ => none
  | none => none

/-- Descend from `v` through ⊗ and ⅋ hyperedges, at most `n` steps, putting the side of
each premise passed in front of the path. -/
def descend : Nat → Nat → List Side → Nat × List Side
  | 0, v, π => (v, π)
  | n + 1, v, π =>
    match S.below v with
    | some (w, s) => descend n w (s :: π)
    | none => (v, π)

/-- The path term `f₁ · (f₂ · (… · (fₙ · X)))` of a path (Definition 4.9). -/
def pathTerm : List Side → Term Symbol
  | [] => X
  | s :: π => dot (app s.symbol []) (pathTerm π)

/-- **The address of an atom** `addr_S(v, X) = p_c(pAddr_S(v, X))` (Definitions 4.8 and
4.9): `c` is the conclusion of `S` without its cuts that `v` lies above, and the path
address records the premises taken from `c` up to `v`. It has the shape
`p_c(f₁ · … · fₙ · X)` of the terms of Definition 4.11. -/
def address (v : Nat) : Term Symbol :=
  match S.descend S.edges.length v [] with
  | (c, π) => loc c (pathTerm π)

/-! ## The vehicle and the tests -/

/-- The full colouration `±k.Φ` (Definition 4.16) of a constellation `Φ` of uncoloured
rays: each ray `a` becomes `±k.a`. -/
def colour (s : Sign) (k : Symbol) (Φ : List (List (Term Symbol))) : List (Clause Symbol) :=
  Φ.map fun star => star.map fun a => .literal (colouredRay s k a)

/-- **The constellation of axioms** `Φax_S` (Definition 4.17): the star
`[addr_S(←e, X), addr_S(→e, X)]` of each axiom `e`, its rays uncoloured. -/
def axiomStars : List (List (Term Symbol)) :=
  S.edges.filterMap fun e =>
    match S.label e, S.targets e with
    | .ax, [u, w] => some [S.address u, S.address w]
    | _, _ => none

/-- **The constellation of cuts** `Φcut_S` (Definition 4.17): the star
`[p_{←e}(X), p_{→e}(X)]` of each cut `e`. -/
def cutStars : List (List (Term Symbol)) :=
  S.edges.filterMap fun e =>
    match S.label e, S.sources e with
    | .cut, [u, w] => some [loc u X, loc w X]
    | _, _ => none

/-- **The vehicle** `+t.Φax_S` (Definitions 4.16 and 4.17, Section 4.3). -/
def vehicle : List (Clause Symbol) :=
  colour .pos .t S.axiomStars

/-- The stars of `v☀` (Definition 4.27) for `v` as the target of the hyperedge `e`: the
atom star `[−t.addr_S(v, X), +c.p_v(g·X)]` of an axiom; the stars
`[−c.p_u(g·X), +c.p_v(g·X)] + [−c.p_w(g·X)]` of a ⅋ hyperedge with sources `u` and `w`
switched `⅋L`, and `[−c.p_u(g·X)] + [−c.p_w(g·X), +c.p_v(g·X)]` switched `⅋R`; and the
star `[−c.p_u(g·X), −c.p_w(g·X), +c.p_v(g·X)]` of a ⊗ hyperedge. -/
def targetStars (φ : Switching) (v e : Nat) : List (Clause Symbol) :=
  match S.label e, S.sources e with
  | .ax, _ => [[tRay .neg (S.address v), cRay .pos v gX]]
  | .par, [u, w] =>
    match φ e with
    | .left => [[cRay .neg u gX, cRay .pos v gX], [cRay .neg w gX]]
    | .right => [[cRay .neg u gX], [cRay .neg w gX, cRay .pos v gX]]
  | .tensor, [u, w] => [[cRay .neg u gX, cRay .neg w gX, cRay .pos v gX]]
  | _, _ => []

/-- The star `[−c.p_v(g·X), p_v(X)]` of a conclusion `v` (Definition 4.27). -/
def conclusionStar (v : Nat) : Clause Symbol :=
  [cRay .neg v gX, .term (loc v X)]

/-- **The translation `v☀` of a vertex** (Definition 4.27): its stars as the target of a
hyperedge, and its conclusion star if it is a conclusion of `S`. -/
def vertexStars (φ : Switching) (v : Nat) : List (Clause Symbol) :=
  (S.edges.filter fun e => (S.targets e).contains v).flatMap (S.targetStars φ v) ++
    if S.isConclusion v then [conclusionStar v] else []

/-- **The test** `Φtest(φ)_S` of a switching (Definition 4.27): the translations of the
vertices, and the star `[−c.p_{←e}(X), −c.p_{→e}(X)]` of each cut, which is
`−c.Φcut_S`. -/
def test (φ : Switching) : List (Clause Symbol) :=
  S.vertices.flatMap (S.vertexStars φ) ++ colour .neg .c S.cutStars

/-- **The programme** `+t.Φax_S ⊎ Φtest(φ)_S` of Lemma 4.28 and Theorem 4.31. -/
def programme (φ : Switching) : List (Clause Symbol) :=
  S.vehicle ++ S.test φ

/-- The programme as a family of clauses, indexed by the positions of the list. -/
def family (φ : Switching) : Fin (S.programme φ).length → Clause Symbol :=
  fun i => (S.programme φ)[i]

/-! ## Where each literal is -/

variable {S}

private theorem eq_pair_of_length_two {vs : List Nat} (h : vs.length = 2) :
    ∃ u w, vs = [u, w] := by
  match vs, h with
  | [u, w], _ => exact ⟨u, w, rfl⟩

private theorem eq_single_of_length_one {vs : List Nat} (h : vs.length = 1) :
    ∃ v, vs = [v] := by
  match vs, h with
  | [v], _ => exact ⟨v, rfl⟩

theorem mem_test_of_targetStars {φ : Switching} {v e : Nat} {C : Clause Symbol}
    (hv : v ∈ S.vertices) (he : e ∈ S.edges) (hve : v ∈ S.targets e)
    (hC : C ∈ S.targetStars φ v e) : C ∈ S.test φ := by
  unfold test vertexStars
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨v, hv, List.mem_append_left _ ?_⟩)
  exact List.mem_flatMap.2 ⟨e, List.mem_filter.2 ⟨he, List.contains_iff_mem.2 hve⟩, hC⟩

theorem conclusionStar_mem_test {φ : Switching} {v : Nat} (hv : v ∈ S.vertices)
    (hc : S.isConclusion v = true) : conclusionStar v ∈ S.test φ := by
  unfold test vertexStars
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨v, hv, List.mem_append_right _ ?_⟩)
  simp [hc]

theorem cutStar_mem_test {φ : Switching} {e u w : Nat} (he : e ∈ S.edges)
    (hl : S.label e = .cut) (hs : S.sources e = [u, w]) :
    [cRay .neg u X, cRay .neg w X] ∈ S.test φ := by
  unfold test colour cutStars
  refine List.mem_append_right _ (List.mem_map.2 ⟨[loc u X, loc w X], ?_, rfl⟩)
  exact List.mem_filterMap.2 ⟨e, he, by simp [hl, hs]⟩

theorem axiomStar_mem_vehicle {e u w : Nat} (he : e ∈ S.edges) (hl : S.label e = .ax)
    (ht : S.targets e = [u, w]) :
    [tRay .pos (S.address u), tRay .pos (S.address w)] ∈ S.vehicle := by
  unfold vehicle colour axiomStars
  refine List.mem_map.2 ⟨[S.address u, S.address w], ?_, rfl⟩
  exact List.mem_filterMap.2 ⟨e, he, by simp [hl, ht]⟩

/-- **The shapes of the literals** of the vehicle and of a test: `+t.addr_S(u, X)` and
`−t.addr_S(u, X)` for an atom `u`, `+c.p_v(g·X)` for a vertex `v`, and `−c.p_v(g·X)` or
`−c.p_v(X)` for a vertex `v`. The only colours are `±c` and `±t`. -/
inductive Shape (S : ProofStructure) : Literal Symbol → Prop
  | tPos {e u : Nat} : e ∈ S.edges → S.label e = .ax → u ∈ S.targets e →
      Shape S (colouredRay .pos .t (S.address u))
  | tNeg {e u : Nat} : e ∈ S.edges → S.label e = .ax → u ∈ S.targets e →
      Shape S (colouredRay .neg .t (S.address u))
  | cPos {v : Nat} : v ∈ S.vertices → Shape S (colouredRay .pos .c (loc v gX))
  | cNeg {v : Nat} {a : Term Symbol} : v ∈ S.vertices → a = gX ∨ a = X →
      Shape S (colouredRay .neg .c (loc v a))

/-- Every literal of the vehicle and of a test has one of the shapes of `Shape`. -/
theorem shape_of_mem (hS : S.WellFormed) {φ : Switching} {C : Clause Symbol}
    (hC : C ∈ S.programme φ) {a : Literal Symbol} (ha : Item.literal a ∈ C) : Shape S a := by
  rcases List.mem_append.1 hC with hC | hC
  · -- the vehicle
    obtain ⟨star, hstar, rfl⟩ := List.mem_map.1 hC
    obtain ⟨e, he, hfe⟩ := List.mem_filterMap.1 hstar
    split at hfe
    · rename_i u w hl ht
      cases hfe
      have hu : u ∈ S.targets e := by simp [ht]
      have hw : w ∈ S.targets e := by simp [ht]
      simp only [List.map_cons, List.map_nil, List.mem_cons, Item.literal.injEq,
        List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact .tPos he hl hu
      · exact .tPos he hl hw
    · cases hfe
  · rcases List.mem_append.1 hC with hC | hC
    · -- the translations of the vertices
      obtain ⟨v, hv, hC⟩ := List.mem_flatMap.1 hC
      rcases List.mem_append.1 hC with hC | hC
      · obtain ⟨e, he, hC⟩ := List.mem_flatMap.1 hC
        obtain ⟨he, hve⟩ := List.mem_filter.1 he
        have hve : v ∈ S.targets e := List.contains_iff_mem.1 hve
        unfold targetStars at hC
        split at hC
        · rename_i hl
          simp only [List.mem_singleton] at hC
          subst hC
          simp only [tRay, cRay, List.mem_cons, Item.literal.injEq, List.not_mem_nil,
            or_false] at ha
          rcases ha with rfl | rfl
          · exact .tNeg he hl hve
          · exact .cPos hv
        · rename_i u w hl hs
          have hu : u ∈ S.vertices := hS.sources_mem e he u (by simp [hs])
          have hw : w ∈ S.vertices := hS.sources_mem e he w (by simp [hs])
          split at hC
          · -- switched `⅋L`: `[−c.p_u(g·X), +c.p_v(g·X)] + [−c.p_w(g·X)]`
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl
            · simp only [cRay, List.mem_cons, Item.literal.injEq, List.not_mem_nil,
                or_false] at ha
              rcases ha with rfl | rfl
              · exact .cNeg hu (Or.inl rfl)
              · exact .cPos hv
            · simp only [cRay, List.mem_singleton, Item.literal.injEq] at ha
              subst ha
              exact .cNeg hw (Or.inl rfl)
          · -- switched `⅋R`: `[−c.p_u(g·X)] + [−c.p_w(g·X), +c.p_v(g·X)]`
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            rcases hC with rfl | rfl
            · simp only [cRay, List.mem_singleton, Item.literal.injEq] at ha
              subst ha
              exact .cNeg hu (Or.inl rfl)
            · simp only [cRay, List.mem_cons, Item.literal.injEq, List.not_mem_nil,
                or_false] at ha
              rcases ha with rfl | rfl
              · exact .cNeg hw (Or.inl rfl)
              · exact .cPos hv
        · rename_i u w hl hs
          have hu : u ∈ S.vertices := hS.sources_mem e he u (by simp [hs])
          have hw : w ∈ S.vertices := hS.sources_mem e he w (by simp [hs])
          simp only [List.mem_singleton] at hC
          subst hC
          simp only [cRay, List.mem_cons, Item.literal.injEq, List.not_mem_nil,
            or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact .cNeg hu (Or.inl rfl)
          · exact .cNeg hw (Or.inl rfl)
          · exact .cPos hv
        · simp at hC
      · -- the conclusion star
        split at hC
        · simp only [List.mem_singleton] at hC
          subst hC
          simp only [conclusionStar, cRay, List.mem_cons, Item.literal.injEq,
            List.not_mem_nil, or_false, reduceCtorEq] at ha
          subst ha
          exact .cNeg hv (Or.inl rfl)
        · simp at hC
    · -- the cut stars
      obtain ⟨star, hstar, rfl⟩ := List.mem_map.1 hC
      obtain ⟨e, he, hfe⟩ := List.mem_filterMap.1 hstar
      split at hfe
      · rename_i u w hl hs
        cases hfe
        have hu : u ∈ S.vertices := hS.sources_mem e he u (by simp [hs])
        have hw : w ∈ S.vertices := hS.sources_mem e he w (by simp [hs])
        simp only [List.map_cons, List.map_nil, List.mem_cons, Item.literal.injEq,
          List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact .cNeg hu (Or.inr rfl)
        · exact .cNeg hw (Or.inr rfl)
      · cases hfe

/-- The colours of the programme are `±c` and `±t`: nothing else is coloured. -/
theorem symbol_of_mem (hS : S.WellFormed) {φ : Switching} {C : Clause Symbol}
    (hC : C ∈ S.programme φ) {a : Literal Symbol} (ha : Item.literal a ∈ C) :
    a.symbol = .c ∨ a.symbol = .t := by
  cases shape_of_mem hS hC ha with
  | tPos => exact Or.inr rfl
  | tNeg => exact Or.inr rfl
  | cPos => exact Or.inl rfl
  | cNeg => exact Or.inl rfl

/-! ## Every literal has a complementary literal -/

/-- Every vertex `v` contributes `+c.p_v(g·X)` to a test: as the target of an axiom, a ⊗
or a ⅋ hyperedge. -/
theorem exists_cPos (hS : S.WellFormed) (φ : Switching) {v : Nat} (hv : v ∈ S.vertices) :
    ∃ C ∈ S.test φ, cRay .pos v gX ∈ C := by
  obtain ⟨e, he, hve⟩ := hS.target_exists v hv
  have hsl := hS.sources_length e he
  have htl := hS.targets_length e he
  cases hl : S.label e with
  | ax =>
    exact ⟨[tRay .neg (S.address v), cRay .pos v gX],
      mem_test_of_targetStars hv he hve (by simp [targetStars, hl]), by simp⟩
  | cut =>
    rw [hl] at htl
    rw [List.length_eq_zero_iff.1 htl] at hve
    cases hve
  | par =>
    rw [hl] at hsl
    obtain ⟨u, w, hs⟩ := eq_pair_of_length_two hsl
    cases hφ : φ e with
    | left =>
      exact ⟨[cRay .neg u gX, cRay .pos v gX],
        mem_test_of_targetStars hv he hve (by simp [targetStars, hl, hs, hφ]), by simp⟩
    | right =>
      exact ⟨[cRay .neg w gX, cRay .pos v gX],
        mem_test_of_targetStars hv he hve (by simp [targetStars, hl, hs, hφ]), by simp⟩
  | tensor =>
    rw [hl] at hsl
    obtain ⟨u, w, hs⟩ := eq_pair_of_length_two hsl
    exact ⟨[cRay .neg u gX, cRay .neg w gX, cRay .pos v gX],
      mem_test_of_targetStars hv he hve (by simp [targetStars, hl, hs]), by simp⟩

/-- Every vertex `v` contributes `−c.p_v(g·X)` or `−c.p_v(X)` to a test: as a source of a ⊗
or a ⅋ hyperedge, as a source of a cut, or as a conclusion of `S`. -/
theorem exists_cNeg (hS : S.WellFormed) (φ : Switching) {v : Nat} (hv : v ∈ S.vertices) :
    ∃ a, (a = gX ∨ a = X) ∧ ∃ C ∈ S.test φ, cRay .neg v a ∈ C := by
  by_cases hsrc : ∃ e ∈ S.edges, v ∈ S.sources e
  · obtain ⟨e, he, hve⟩ := hsrc
    have hsl := hS.sources_length e he
    have htl := hS.targets_length e he
    cases hl : S.label e with
    | ax =>
      rw [hl] at hsl
      rw [List.length_eq_zero_iff.1 hsl] at hve
      cases hve
    | cut =>
      rw [hl] at hsl
      obtain ⟨u, w, hs⟩ := eq_pair_of_length_two hsl
      refine ⟨X, Or.inr rfl, _, cutStar_mem_test (φ := φ) he hl hs, ?_⟩
      rw [hs] at hve
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hve
      rcases hve with rfl | rfl <;> simp
    | par =>
      rw [hl] at hsl htl
      obtain ⟨u, w, hs⟩ := eq_pair_of_length_two hsl
      obtain ⟨t, ht⟩ := eq_single_of_length_one htl
      have htv : t ∈ S.vertices := hS.targets_mem e he t (by simp [ht])
      have hte : t ∈ S.targets e := by simp [ht]
      rw [hs] at hve
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hve
      refine ⟨gX, Or.inl rfl, ?_⟩
      cases hφ : φ e with
      | left =>
        rcases hve with rfl | rfl
        · exact ⟨[cRay .neg v gX, cRay .pos t gX],
            mem_test_of_targetStars htv he hte (by simp [targetStars, hl, hs, hφ]), by simp⟩
        · exact ⟨[cRay .neg v gX],
            mem_test_of_targetStars htv he hte (by simp [targetStars, hl, hs, hφ]), by simp⟩
      | right =>
        rcases hve with rfl | rfl
        · exact ⟨[cRay .neg v gX],
            mem_test_of_targetStars htv he hte (by simp [targetStars, hl, hs, hφ]), by simp⟩
        · exact ⟨[cRay .neg v gX, cRay .pos t gX],
            mem_test_of_targetStars htv he hte (by simp [targetStars, hl, hs, hφ]), by simp⟩
    | tensor =>
      rw [hl] at hsl htl
      obtain ⟨u, w, hs⟩ := eq_pair_of_length_two hsl
      obtain ⟨t, ht⟩ := eq_single_of_length_one htl
      have htv : t ∈ S.vertices := hS.targets_mem e he t (by simp [ht])
      have hte : t ∈ S.targets e := by simp [ht]
      refine ⟨gX, Or.inl rfl, [cRay .neg u gX, cRay .neg w gX, cRay .pos t gX],
        mem_test_of_targetStars htv he hte (by simp [targetStars, hl, hs]), ?_⟩
      rw [hs] at hve
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hve
      rcases hve with rfl | rfl <;> simp
  · have hc : S.isConclusion v = true :=
      (S.isConclusion_iff).2 fun e he hve => hsrc ⟨e, he, hve⟩
    exact ⟨gX, Or.inl rfl, _, conclusionStar_mem_test hv hc, by simp [conclusionStar]⟩

/-- **The addresses match.** For each atom `u`, the vehicle holds `+t.addr_S(u, X)` and
every test holds `−t.addr_S(u, X)`. -/
theorem address_mem (hS : S.WellFormed) (φ : Switching) {u : Nat} (hu : S.IsAtom u) :
    (∃ C ∈ S.vehicle, tRay .pos (S.address u) ∈ C) ∧
      ∃ C ∈ S.test φ, tRay .neg (S.address u) ∈ C := by
  obtain ⟨e, he, hl, hue⟩ := hu
  refine ⟨?_, [tRay .neg (S.address u), cRay .pos u gX],
    mem_test_of_targetStars (hS.targets_mem e he u hue) he hue (by simp [targetStars, hl]),
    by simp⟩
  have htl := hS.targets_length e he
  rw [hl] at htl
  obtain ⟨u₁, w₁, ht⟩ := eq_pair_of_length_two htl
  refine ⟨_, axiomStar_mem_vehicle he hl ht, ?_⟩
  rw [ht] at hue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hue
  rcases hue with rfl | rfl <;> simp

/-- A literal of one of the shapes of `Shape` is complementary to a literal of the
programme. -/
theorem partner_of_shape (hS : S.WellFormed) (φ : Switching) {a : Literal Symbol}
    (ha : Shape S a) :
    ∃ C ∈ S.programme φ, ∃ b, Item.literal b ∈ C ∧ a.Complementary b := by
  cases ha with
  | @tPos e u he hl hu =>
    -- the test's atom star of `u` holds `−t.addr_S(u, X)`
    obtain ⟨C, hC, hmem⟩ := (address_mem hS φ ⟨e, he, hl, hu⟩).2
    exact ⟨C, List.mem_append_right _ hC, colouredRay .neg .t (S.address u), hmem,
      colouredRay_complementary (by decide) _ _⟩
  | @tNeg e u he hl hu =>
    -- the vehicle's star of the axiom `e` holds `+t.addr_S(u, X)`
    obtain ⟨C, hC, hmem⟩ := (address_mem hS φ ⟨e, he, hl, hu⟩).1
    exact ⟨C, List.mem_append_left _ hC, colouredRay .pos .t (S.address u), hmem,
      colouredRay_complementary (by decide) _ _⟩
  | @cPos v hv =>
    obtain ⟨a, ha, C, hC, hmem⟩ := exists_cNeg hS φ hv
    refine ⟨C, List.mem_append_right _ hC, colouredRay .neg .c (loc v a), hmem, ?_⟩
    rcases ha with rfl | rfl
    · exact colouredRay_complementary (by decide) _ _
    · exact colouredRay_gX_X_complementary (by decide) v
  | @cNeg v a hv ha =>
    obtain ⟨C, hC, hmem⟩ := exists_cPos hS φ hv
    refine ⟨C, List.mem_append_right _ hC, colouredRay .pos .c (loc v gX), hmem, ?_⟩
    rcases ha with rfl | rfl
    · exact colouredRay_complementary (by decide) _ _
    · exact (colouredRay_gX_X_complementary (by decide) v).symm

/-- **Every literal of the programme `+t.Φax_S ⊎ Φtest(φ)_S` is complementary to a literal
of the programme**, for every well-formed proof-structure `S` and every switching `φ`. -/
theorem partner (hS : S.WellFormed) (φ : Switching) {C : Clause Symbol}
    (hC : C ∈ S.programme φ) {a : Literal Symbol} (ha : Item.literal a ∈ C) :
    ∃ C' ∈ S.programme φ, ∃ b, Item.literal b ∈ C' ∧ a.Complementary b :=
  partner_of_shape hS φ (shape_of_mem hS hC ha)

/-- The hypothesis of `TranscendentalSyntax.EveryLiteralHasPartner` holds on the
programme, for every selection of symbols. -/
theorem everyLiteralHasPartner (hS : S.WellFormed) (φ : Switching) (A : Symbol → Prop) :
    EveryLiteralHasPartner (S.family φ) A :=
  EveryLiteralHasPartner.of_list fun _ hC _ ha _ => partner hS φ hC ha

/-- **Closure and structural maximality accept the same interactions** on the programme
`+t.Φax_S ⊎ Φtest(φ)_S`, for every well-formed proof-structure `S`, every switching `φ`
and every selection of symbols. -/
theorem accepted_iff (hS : S.WellFormed) (φ : Switching) (A : Symbol → Prop)
    (δ : Interaction (Fin (S.programme φ).length)) :
    δ.Accepted (S.family φ) A .closed ↔ δ.Accepted (S.family φ) A .maximal :=
  (everyLiteralHasPartner hS φ A).accepted_iff δ

/-- On the programme, closure gives exactly one class exactly when structural maximality
does: the observation `|Ex(Φ)| = 1` of Corollary 4.32 and of `⊥1` (Definition 5.1). -/
theorem oneClass_iff (hS : S.WellFormed) (φ : Switching) (A : Symbol → Prop) :
    Execution.OneClass (S.family φ) A .closed ↔ Execution.OneClass (S.family φ) A .maximal :=
  (everyLiteralHasPartner hS φ A).oneClass_iff

/-- On the programme, closure gives finitely many classes exactly when structural
maximality does: the observation `|Ex_A(Φ)| < ∞` of Corollary 4.32 and of `⊥fin`
(Definition 5.1). -/
theorem finiteClasses_iff (hS : S.WellFormed) (φ : Switching) (A : Symbol → Prop) :
    Execution.FiniteClasses (S.family φ) A .closed ↔
      Execution.FiniteClasses (S.family φ) A .maximal :=
  (everyLiteralHasPartner hS φ A).finiteClasses_iff

end ProofStructure

/-! ## Fixtures -/

/-- The proof-structure of Figure 22: axioms on `1, 2`, on `3, 4` and on `5, 6`; a ⅋
hyperedge from `1, 2` to `7`; a ⊗ hyperedge from `4, 5` to `8`; and a cut on `7, 8`. -/
def figure22 : ProofStructure where
  vertices := [1, 2, 3, 4, 5, 6, 7, 8]
  edges := [0, 1, 2, 3, 4, 5]
  sources e := match e with
    | 3 => [1, 2]
    | 4 => [4, 5]
    | 5 => [7, 8]
    | _ => []
  targets e := match e with
    | 0 => [1, 2]
    | 1 => [3, 4]
    | 2 => [5, 6]
    | 3 => [7]
    | 4 => [8]
    | _ => []
  label e := match e with
    | 3 => .par
    | 4 => .tensor
    | 5 => .cut
    | _ => .ax

/-- The path term `l · X`. -/
def lX : Term Symbol := dot (app .l []) X

/-- The path term `r · X`. -/
def rX : Term Symbol := dot (app .r []) X

theorem figure22_wellFormed : figure22.WellFormed where
  vertices_nodup := by decide
  edges_nodup := by decide
  sources_mem := by decide
  targets_mem := by decide
  sources_nodup := by decide
  targets_nodup := by decide
  sources_length := by decide
  targets_length := by decide
  target_exists := by decide
  target_unique := by decide
  source_unique := by decide
  cut := by decide

/-- Example 4.10: the address of the atom `1` of Figure 22 is `p₇(l·X)`. -/
theorem figure22_address_one : figure22.address 1 = loc 7 lX := by decide

/-- Example 4.10: the address of the atom `3` of Figure 22 is `p₃(X)`. -/
theorem figure22_address_three : figure22.address 3 = loc 3 X := by decide

/-- Example 4.20: the constellation of axioms of Figure 22 is
`[p₇(l·X), p₇(r·X)] + [p₃(X), p₈(l·X)] + [p₈(r·X), p₆(X)]`. -/
theorem figure22_axiomStars :
    figure22.axiomStars = [[loc 7 lX, loc 7 rX], [loc 3 X, loc 8 lX], [loc 8 rX, loc 6 X]] := by
  decide

/-- Example 4.20: the constellation of cuts of Figure 22 is `[p₇(X), p₈(X)]`. -/
theorem figure22_cutStars : figure22.cutStars = [[loc 7 X, loc 8 X]] := by
  decide

/-- The proof-structure of Example 4.21: axioms on `1, 3` and on `2, 4`; a ⅋ hyperedge
from `1, 2` to `5`; a ⊗ hyperedge from `3, 4` to `6`; and a cut on `5, 6`. -/
def example421 : ProofStructure where
  vertices := [1, 2, 3, 4, 5, 6]
  edges := [0, 1, 2, 3, 4]
  sources e := match e with
    | 2 => [1, 2]
    | 3 => [3, 4]
    | 4 => [5, 6]
    | _ => []
  targets e := match e with
    | 0 => [1, 3]
    | 1 => [2, 4]
    | 2 => [5]
    | 3 => [6]
    | _ => []
  label e := match e with
    | 2 => .par
    | 3 => .tensor
    | 4 => .cut
    | _ => .ax

theorem example421_wellFormed : example421.WellFormed where
  vertices_nodup := by decide
  edges_nodup := by decide
  sources_mem := by decide
  targets_mem := by decide
  sources_nodup := by decide
  targets_nodup := by decide
  sources_length := by decide
  targets_length := by decide
  target_exists := by decide
  target_unique := by decide
  source_unique := by decide
  cut := by decide

/-- Example 4.21: the constellation of axioms is `[p₅(l·X), p₆(l·X)] + [p₅(r·X), p₆(r·X)]`. -/
theorem example421_axiomStars :
    example421.axiomStars = [[loc 5 lX, loc 6 lX], [loc 5 rX, loc 6 rX]] := by
  decide

/-- Example 4.21: the constellation of cuts is `[p₅(X), p₆(X)]`. -/
theorem example421_cutStars : example421.cutStars = [[loc 5 X, loc 6 X]] := by
  decide

/-- The test of Example 4.21's structure with its ⅋ hyperedge switched `⅋L`, computed by
Definition 4.27 (ES2022 prints no test for it): the atom stars of `1, 2, 3, 4`; the stars
`[−c.p₁(g·X), +c.p₅(g·X)] + [−c.p₂(g·X)]` of the ⅋ hyperedge; the star
`[−c.p₃(g·X), −c.p₄(g·X), +c.p₆(g·X)]` of the ⊗ hyperedge; no conclusion star, since `5`
and `6` are cut; and the cut star `[−c.p₅(X), −c.p₆(X)]`. -/
theorem example421_test_left :
    example421.test (fun _ => .left) =
      [[tRay .neg (loc 5 lX), cRay .pos 1 gX],
        [tRay .neg (loc 5 rX), cRay .pos 2 gX],
        [tRay .neg (loc 6 lX), cRay .pos 3 gX],
        [tRay .neg (loc 6 rX), cRay .pos 4 gX],
        [cRay .neg 1 gX, cRay .pos 5 gX], [cRay .neg 2 gX],
        [cRay .neg 3 gX, cRay .neg 4 gX, cRay .pos 6 gX],
        [cRay .neg 5 X, cRay .neg 6 X]] := by
  rfl

/-- The proof-structure of Figure 29: an axiom on `1, 2` and a ⊗ hyperedge from `1, 2`
to `3`. -/
def figure29 : ProofStructure where
  vertices := [1, 2, 3]
  edges := [0, 1]
  sources e := match e with
    | 1 => [1, 2]
    | _ => []
  targets e := match e with
    | 0 => [1, 2]
    | _ => [3]
  label e := match e with
    | 1 => .tensor
    | _ => .ax

theorem figure29_wellFormed : figure29.WellFormed where
  vertices_nodup := by decide
  edges_nodup := by decide
  sources_mem := by decide
  targets_mem := by decide
  sources_nodup := by decide
  targets_nodup := by decide
  sources_length := by decide
  targets_length := by decide
  target_exists := by decide
  target_unique := by decide
  source_unique := by decide
  cut := by decide

/-- Figure 29: the programme of its proof-structure, under any switching, is
`[+t.p₃(l·X), +t.p₃(r·X)] + [−t.p₃(l·X), +c.p₁(g·X)] + [−t.p₃(r·X), +c.p₂(g·X)] +
[−c.p₁(g·X), −c.p₂(g·X), +c.p₃(g·X)] + [−c.p₃(g·X), p₃(X)]`, as printed there with its
second atom star read with `−t`. -/
theorem figure29_programme (φ : Switching) :
    figure29.programme φ =
      [[tRay .pos (loc 3 lX), tRay .pos (loc 3 rX)],
        [tRay .neg (loc 3 lX), cRay .pos 1 gX],
        [tRay .neg (loc 3 rX), cRay .pos 2 gX],
        [cRay .neg 1 gX, cRay .neg 2 gX, cRay .pos 3 gX],
        [cRay .neg 3 gX, .term (loc 3 X)]] := by
  rfl

end TranscendentalSyntax.ES2022.MLL
