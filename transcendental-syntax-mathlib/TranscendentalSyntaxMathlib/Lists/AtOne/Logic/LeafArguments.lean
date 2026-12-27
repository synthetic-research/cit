import TranscendentalSyntaxMathlib.Lists.AtOne.Logic.UniformChoices

/-!
# The arguments at the leaves `α`: step (d)

Step (d) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper III
(Logic) Section 5.6: "The arguments of a clause of `u` at its leaves `α` are different variables.
In the free interpretation, by (c), every choice with the leaf parts `[a_i^-(c_0)]` at all leaves
`α` is solvable, and so is every choice with `[a_i^-(c_1)]`; as only variables unify with both
`c_0 = nil` and `c_1 = (nil, nil)`, every argument of a clause of `u` at a leaf `α` is a variable.
With `[a_i^-(c_0)]` and `[a_{i'}^-(c_1)]` at two leaves `α` of a clause, a variable occurs at one of
them at most."

The leaves `α` are those with the sign `+` (`s a = .pos`): there the points of the free
interpretation are generated, and the leaf part is a literal with the sign `-`. Here `nil` is the
symbol `n` of the shifts `[nil]` (`n ≠ m`), so `c_0` is `.symbol n` and `c_1` is
`.pair (.symbol n) (.symbol n)`.

* **Ground arguments at a symbol** (`ArgumentAt`, `Configuration.ArgumentAt`): every literal at
  `a` has the argument `t`, for a term `t` without variables; variants and products keep it
  (`ArgumentAt.of_variant`, `Configuration.ArgumentAt.mul`, `Configuration.ArgumentAt.prod`). A
  leaf part has literals only at its leaf (`literalCount_kindMain_of_ne`), so the main clause of a
  block has, at a generated leaf, the argument of its leaf part (`argumentAt_mainClause`).
* **What a solution does at a leaf** (`subst_arg_eq_of_argumentAt`), for any series with steps (a)
  and (b) as hypotheses (`ChoiceHypotheses`): in an accepted interaction with one instance of each
  main clause, the literal at a leaf of an instance of a clause of `ρ` is linked to the literal of
  the main clause at that leaf (`exists_leafLink`, `LeafLink.eq_point`), so every solution sends
  its argument, renamed by its instance, to the argument of the main clause there, when that is
  ground.
* **Ground leaf parts in the free interpretation** (`groundKind`, `groundKind_facts`): `A_y` at
  every atom, with the leaf part `[a^-(g a)]` at each leaf with the sign `+`; they are valid and
  single, so by step (c) every choice is accepted, and an instance of a clause of `u` in it is sent
  by the solution to `g` at its leaves with the sign `+` (`exists_solution_groundKind`).
* **Step (d)** (`leafArguments_freePoint`, `leafArguments_free`, `leafArguments_tight`): with `g`
  constant `c_0`, then `c_1`, every argument at a leaf with the sign `+` is a variable; with `c_1`
  at one leaf and `c_0` at the others, two such arguments of a clause differ.

Package declarations used: `ChoiceHypotheses`, `IsChoiceOf`, `IsChoiceOf.exists_main`,
`exists_choice_eq`, `Choice`, `choiceIndex` (from `Choices`); `acceptedChoice_blockTests`,
`choiceHypotheses_blockTests`, `choices_freePoint`, `Switching.nonempty_blocks` (from
`UniformChoices`); `exists_leafLink`, `LeafLink`, `LeafLink.eq_point`, `literal_of_label_none`,
`literal_of_label_some`, `countAt_pos_of_getElem?`, `eq_of_countAt_le_one`, `countProgramme_clause`,
`pointAndAux_of_isSingle`, `LeafKind.IsSingle` (from `LeafLinks`); `countAt`, `countAt_singleton`,
`literalAt`, `Configuration.literalCount_mk`, `Configuration.literalCount_eq_countAt_out` (from
`AtOne.Series`); `Switching.leftmost` (from `Switchings`);
`leafPartition_freePoint`, `eq_literal_of_rename`,
`Configuration.leafSet` (from `LeafPartition`); `kindMain`, `kindGenerators`, `LeafKind`,
`LeafKind.Valid`, `LeafKind.valid_single_var` (from `RecordedBlockTests`); `signedShape` (from
`ShapeTests`); `points_shapeInterpretation`, `shapeInterpretation`, `shapeInterpretation_mem`,
`LeafKind.shapes`, `LeafKind.IsGenerated`, `mainClause` (from `UniformRecords`); `uniformPoints`,
`tightInterpretations` (from `Interpretations`); `Configuration.mk_out`, `Configuration.mk_eq_mk`,
`Configuration.mk_mul_mk`, `mulRep`, `Variant`. Core declarations used:
`Interaction.argument_eq_some`, `Interaction.mem_equations_of_mem_links`, `Interaction.Accepted`,
`Interaction.literal_eq_some`, `Interaction.item_eq_some`, `FiniteUnification.Solves`,
`Term.rename`, `Term.subst`, `Literal.rename`, `Item.rename`, `slot`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.ProofNets

universe u v

variable {Sym : Type u}

/-! ## Literals at one symbol with one ground argument -/

/-- **Every literal at `a` of the list has the argument `t`.** -/
def ArgumentAt (a : Sym) (t : Term Sym) (L : Clause Sym) : Prop :=
  ∀ y : Literal Sym, Item.literal y ∈ L → y.symbol = a → y.arg = t

variable {a : Sym} {t : Term Sym}

theorem ArgumentAt.map_rename {L : Clause Sym} (h : ArgumentAt a t L)
    (ht : ∀ θ : ℕ → Term Sym, t.subst θ = t) (f : ℕ → ℕ) :
    ArgumentAt a t (L.map (Item.rename f)) := by
  intro y hy hya
  obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hy
  obtain ⟨z, rfl, rfl⟩ := eq_literal_of_rename hxy
  show z.arg.rename f = t
  rw [h z hx hya]
  exact ht _

theorem ArgumentAt.perm {L L' : Clause Sym} (h : ArgumentAt a t L) (hp : L.Perm L') :
    ArgumentAt a t L' :=
  fun y hy hya => h y (hp.symm.subset hy) hya

/-- **Variants keep ground arguments.** -/
theorem ArgumentAt.of_variant {L L' : Clause Sym} (h : ArgumentAt a t L)
    (ht : ∀ θ : ℕ → Term Sym, t.subst θ = t) (hv : Variant L L') : ArgumentAt a t L' := by
  obtain ⟨σ, hσ⟩ := hv
  exact (h.map_rename ht σ).perm hσ

theorem ArgumentAt.append {L L' : Clause Sym} (h : ArgumentAt a t L) (h' : ArgumentAt a t L') :
    ArgumentAt a t (L ++ L') := by
  intro y hy hya
  rcases List.mem_append.1 hy with hy | hy
  · exact h y hy hya
  · exact h' y hy hya

namespace Configuration

/-- **Every literal at `a` of the configuration has the argument `t`**, read on any of its lists
when `t` has no variable. -/
def ArgumentAt (a : Sym) (t : Term Sym) (C : Configuration Sym) : Prop :=
  Contraction.ArgumentAt a t (out C)

theorem argumentAt_mk (ht : ∀ θ : ℕ → Term Sym, t.subst θ = t) {L : Clause Sym} :
    (mk L).ArgumentAt a t ↔ Contraction.ArgumentAt a t L :=
  ⟨fun h => h.of_variant ht (mk_eq_mk.1 (mk_out (mk L))),
    fun h => h.of_variant ht (mk_eq_mk.1 (mk_out (mk L))).symm⟩

theorem argumentAt_one (ht : ∀ θ : ℕ → Term Sym, t.subst θ = t) :
    (1 : Configuration Sym).ArgumentAt a t :=
  (argumentAt_mk ht).2 fun _ hy => absurd hy List.not_mem_nil

/-- **A product of configurations with the argument `t` at `a` has it.** -/
theorem ArgumentAt.mul (ht : ∀ θ : ℕ → Term Sym, t.subst θ = t) {C D : Configuration Sym}
    (hC : C.ArgumentAt a t) (hD : D.ArgumentAt a t) : (C * D).ArgumentAt a t := by
  rw [← mk_out C, ← mk_out D, mk_mul_mk, argumentAt_mk ht, mulRep]
  exact Contraction.ArgumentAt.append hC (Contraction.ArgumentAt.map_rename hD ht _)

theorem ArgumentAt.prod (ht : ∀ θ : ℕ → Term Sym, t.subst θ = t) {ι : Type*} (b : Finset ι)
    (f : ι → Configuration Sym) (h : ∀ i ∈ b, (f i).ArgumentAt a t) :
    (∏ i ∈ b, f i).ArgumentAt a t := by
  classical
  induction b using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact argumentAt_one ht
  | insert j b hj ih =>
    rw [Finset.prod_insert hj]
    exact ArgumentAt.mul ht (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [DecidableEq Sym]

/-- A configuration without literals at `a` has every argument there. -/
theorem argumentAt_of_literalCount_eq_zero {C : Configuration Sym} (h : C.literalCount a = 0) :
    C.ArgumentAt a t := by
  intro y hy hya
  rw [literalCount_eq_countAt_out] at h
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hy
  have := countAt_pos_of_getElem? hq hya
  omega

end Configuration

namespace AtOne

variable [DecidableEq Sym]

/-! ## The leaf parts at one leaf -/

theorem countAt_signedShape (a b : Sym) (σ : Sign) (Q : List (Term Sym)) :
    countAt a (signedShape b σ Q) = if b = a then Q.length else 0 := by
  unfold countAt signedShape
  rw [List.countP_map]
  by_cases h : b = a
  · simp [h, literalAt]
  · simp [h, literalAt]

/-- **A leaf part has literals only at its leaf.** -/
theorem literalCount_kindMain_of_ne {s : Sym → Sign} {κ : Sym → LeafKind Sym} {a b : Sym}
    (h : b ≠ a) : (kindMain s κ b).literalCount a = 0 := by
  unfold kindMain
  cases κ b with
  | single t t' => simp [countAt_singleton, h]
  | count c₀ c₁ => simp [countAt_singleton, h]
  | polarSingle t => simp [countAt_signedShape, h]
  | polarCount c₀ c₁ k => simp [countAt_signedShape, h]

omit [DecidableEq Sym] in
/-- The leaf part `[a^{(s a).flip}(t')]` of a generated leaf has the argument `t'` at `a`. -/
theorem argumentAt_kindMain {s : Sym → Sign} {κ : Sym → LeafKind Sym} {t' : Term Sym}
    (hκ : κ a = .single t t') (ht' : ∀ θ : ℕ → Term Sym, t'.subst θ = t') :
    (kindMain s κ a).ArgumentAt a t' := by
  have hmain : kindMain s κ a = Configuration.mk [.literal ⟨(s a).flip, a, t'⟩] := by
    unfold kindMain
    rw [hκ]
  rw [hmain, Configuration.argumentAt_mk ht']
  intro y hy _
  rw [List.mem_singleton, Item.literal.injEq] at hy
  rw [hy]

omit [DecidableEq Sym] in
/-- **The main clause of a block has, at a generated leaf with a ground leaf part, the argument
of that leaf part.** -/
theorem argumentAt_mainClause {s : Sym → Sign} {κ : Sym → LeafKind Sym} (b : Finset Sym)
    {t' : Term Sym} (hκ : κ a = .single t t') (ht' : ∀ θ : ℕ → Term Sym, t'.subst θ = t') :
    (∏ i ∈ b, kindMain s κ i).ArgumentAt a t' :=
  Configuration.ArgumentAt.prod ht' b _ fun i _ => by
    classical
    by_cases hia : i = a
    · subst hia
      exact argumentAt_kindMain hκ ht'
    · exact Configuration.argumentAt_of_literalCount_eq_zero (literalCount_kindMain_of_ne hia)

/-! ## What a solution does at a leaf -/

section Solutions

variable {J : Type u} [DecidableEq J] {ρ : Series Sym} {τ : J → Series Sym} {R : Set Sym}
  {s : Sym → Sign} {C : J → Configuration Sym}

/-- **A solution sends the argument at a leaf to the ground argument of the main clauses
there.** In an accepted interaction with one instance of each main clause, for any series under
`ChoiceHypotheses`, the literal at the leaf `a` of an instance of a clause of `ρ` is linked to the
literal at `a` of a main clause; when every main clause has the ground argument `t` at `a`, every
solution sends its argument, renamed by its instance, to `t`. -/
theorem subst_arg_eq_of_argumentAt (hD : ChoiceHypotheses ρ τ R s C)
    {δ : TranscendentalSyntax.Interaction (CountIndex ρ τ)}
    (hδ : δ.Accepted (countProgramme ρ τ).clause (· ∈ R) .closed)
    (h1 : ∀ j, labelCount (countLabel ρ τ) j δ = 1) {σ : ℕ → Term Sym}
    (hσ : FiniteUnification.Solves (δ.equations (countProgramme ρ τ).clause) σ)
    (ha : a ∈ R) (ht : ∀ θ : ℕ → Term Sym, t.subst θ = t) (hCa : ∀ j, (C j).ArgumentAt a t)
    {o : Occurrence} {x : Literal Sym} (hx : δ.literal (countProgramme ρ τ).clause o = some x)
    (hxa : x.symbol = a) {i : CountIndex ρ τ} (hi : δ.instances[o.inst]? = some i)
    (hl : countLabel ρ τ i = none) :
    (x.arg.rename (slot o.inst)).subst σ = t := by
  obtain ⟨l, main, point, hL⟩ := exists_leafLink hD.liesOn hD.single hD.heads hD.one hδ h1 ha
  have hop : o = point := LeafLink.eq_point hD.liesOn hδ hL hx hxa hi hl
  obtain ⟨y, hy, hya, -⟩ := hL.main_literal
  obtain ⟨i', j, hi', hj⟩ := hL.main_label
  obtain ⟨-, -, -, hq⟩ := literal_of_label_some hD.single hD.heads hy hi' hj
  have hyt : y.arg = t := hCa j y (List.mem_of_getElem? hq) hya
  have hargo : δ.argument (countProgramme ρ τ).clause point =
      some (x.arg.rename (slot o.inst)) := by
    rw [← hop]
    exact Interaction.argument_eq_some.2 ⟨x, hx, rfl⟩
  have hargm : δ.argument (countProgramme ρ τ).clause main =
      some (y.arg.rename (slot main.inst)) :=
    Interaction.argument_eq_some.2 ⟨y, hy, rfl⟩
  have hground : (y.arg.rename (slot main.inst)).subst σ = t := by
    rw [hyt]
    have hr : t.rename (slot main.inst) = t := ht _
    rw [hr, ht]
  rcases hL.ends with ⟨hm, hp⟩ | ⟨hm, hp⟩
  · have heq := hσ _ (Interaction.mem_equations_of_mem_links hL.mem
      (by rw [← hm]; exact hargm) (by rw [← hp]; exact hargo))
    rw [← heq]
    exact hground
  · have heq := hσ _ (Interaction.mem_equations_of_mem_links hL.mem
      (by rw [← hp]; exact hargo) (by rw [← hm]; exact hargm))
    rw [heq]
    exact hground

end Solutions

/-! ## Step (d) at the record focus -/

section RecordFocus

variable {m n : Sym} {F : Formula Sym}

/-- **The free interpretation with ground leaf parts**: `A_y` at every atom; at a leaf with the
sign `+`, the generated leaf part `[a^-(g a)]`; at a leaf with the sign `-`, the polar shape
`[a(y)]`. -/
def groundKind (s : Sym → Sign) (y : ℕ) (g : Sym → Term Sym) (a : Sym) : LeafKind Sym :=
  if s a = .pos then .single (.var y) (g a) else .polarSingle (.var y)

/-- The ground leaf parts are valid and single, and they match the free interpretation. -/
theorem groundKind_facts (s : Sym → Sign) (y : ℕ) (g : Sym → Term Sym) :
    (∀ a ∈ F.leaves, (groundKind s y g a).Valid) ∧ (∀ a ∈ F.leaves, (groundKind s y g a).IsSingle) ∧
      (∀ a ∈ F.leaves, (groundKind s y g a).shapes = {[.var y]}) ∧
      ∀ a ∈ F.leaves, ((groundKind s y g a).IsGenerated ↔ s a = .pos) := by
  refine ⟨fun a _ => ?_, fun a _ => ?_, fun a _ => ?_, fun a _ => ?_⟩ <;> unfold groundKind <;>
    split_ifs with h
  · exact LeafKind.valid_single_var _ y
  · trivial
  · trivial
  · trivial
  · rfl
  · rfl
  · exact ⟨fun _ => h, fun _ => trivial⟩
  · exact ⟨fun h' => False.elim h', fun h' => absurd h' h⟩

variable {Atom : Type v} {atom : Sym → Atom} {o : Sym}

/-- **A solution of an accepted choice with ground leaf parts** (step (d), from step (c)): in the
free interpretation, for a point `u` of the type of `F` and ground leaf parts `[a^-(g a)]` at the
leaves with the sign `+`, a clause `E` of `u` with literals has an instance in an accepted
interaction, and a solution of it sends the argument of each literal of `E` at a leaf with the
sign `+`, renamed by that instance, to `g` at its leaf. -/
theorem exists_solution_groundKind (y : ℕ) (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}))))
    {g : Sym → Term Sym} (hg : ∀ (b : Sym) (θ : ℕ → Term Sym), (g b).subst θ = g b)
    {E : Configuration Sym} (hE : u E ≠ 0) (hne : E.leafSet.Nonempty) :
    ∃ (k : ℕ) (σ : ℕ → Term Sym), ∀ (q : ℕ) (x : Literal Sym),
      (Configuration.out E)[q]? = some (.literal x) → s x.symbol = .pos →
        (x.arg.rename (slot k)).subst σ = g x.symbol := by
  classical
  obtain ⟨hκ, hsingle, hshape, hgen⟩ := groundKind_facts (F := F) s y g
  have hpts : u ∈ F.points (RecAccepts m) s (kindGenerators m s (groundKind s y g)) := by
    rw [← points_shapeInterpretation (m := m) (o := o) (atom := atom) (s := s)
      (σ := fun _ : Atom => Sign.pos) (𝒬 := fun _ : Atom => ({[.var y]} : Set (List (Term Sym))))
      (κ := groundKind s y g) (F := F) hshape hgen]
    exact hu
  obtain ⟨hb₁, -, hb₂, -⟩ := leafPartition_freePoint y hn s hF hu
  obtain ⟨hprod, -⟩ := choices_freePoint y hn s hF hu
  have hρu := pointAndAux_of_isSingle (s := s) (Switching.leftmost F) hF hsingle u
  have hD : ChoiceHypotheses u
      (fun j : (Switching.leftmost F).blocks => mainClause (kindMain s (groundKind s y g)) j.1)
      (↑F.leaves : Set Sym) s
      (fun j : (Switching.leftmost F).blocks => ∏ i ∈ j.1, kindMain s (groundKind s y g) i) := by
    have h := choiceHypotheses_blockTests hn s (Switching.leftmost F) hF hκ hsingle hpts hb₁ hb₂
    rwa [hρu] at h
  have := Switching.nonempty_blocks (Switching.leftmost F)
  obtain ⟨c, hc⟩ := exists_choice_eq hE hne
  obtain ⟨δ, hδ, hδc⟩ := acceptedChoice_blockTests hn s (Switching.leftmost F) hF hκ hsingle hpts
    hb₁ hb₂ hprod c
  have h1 := hD.stepA δ hδ (hδc.exists_main hD)
  obtain ⟨σ, hσ⟩ := hδ.solvable
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1
    ((hδc.2 _).2 (Or.inr ⟨⟨E.leafSet, E, hE, rfl, hne⟩, rfl⟩))
  refine ⟨k, σ, fun q x hq hpos => ?_⟩
  have hx : δ.literal (countProgramme u fun j : (Switching.leftmost F).blocks =>
      mainClause (kindMain s (groundKind s y g)) j.1).clause ⟨k, q⟩ = some x := by
    refine Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨_, hk, ?_⟩)
    rw [countProgramme_clause]
    show (Configuration.out (c _).1)[q]? = _
    rw [hc]
    exact hq
  obtain ⟨hxR, -⟩ := literal_of_label_none hD.liesOn hx hk rfl
  have hκx : groundKind s y g x.symbol = .single (.var y) (g x.symbol) := by
    unfold groundKind
    rw [ite_eq_left hpos]
  exact subst_arg_eq_of_argumentAt hD hδ h1 hσ hxR (hg _)
    (fun j => argumentAt_mainClause j.1 hκx (hg _)) hx rfl hk rfl

/-- **Step (d) in the free interpretation** (the theorem "Tight types at F_rec" (LOG-154), being
placed in Paper III (Logic) Section 5.6, step (d) of its proof): for a point `u` of the type of `F`
at `F_rec` in the free interpretation, the argument of every literal of a clause of `u` at a leaf
with the sign `+` is a variable, and two such literals of a clause at different positions have
different arguments. -/
theorem leafArguments_freePoint (y : ℕ) (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {u : Series Sym}
    (hu : u ∈ F.points (RecAccepts m) s (leafGenerators (RecAccepts m) o atom s
      (shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]})))) :
    ∀ E, u E ≠ 0 → ∀ (q : ℕ) (x : Literal Sym), (Configuration.out E)[q]? = some (.literal x) →
      s x.symbol = .pos → (∃ z, x.arg = .var z) ∧
        ∀ (q' : ℕ) (x' : Literal Sym), (Configuration.out E)[q']? = some (.literal x') →
          s x'.symbol = .pos → q' ≠ q → x'.arg ≠ x.arg := by
  classical
  intro E hE q x hq hpos
  have hxE : x.symbol ∈ E.leafSet := by
    show 0 < E.literalCount x.symbol
    rw [Configuration.literalCount_eq_countAt_out]
    exact countAt_pos_of_getElem? hq rfl
  have hne : E.leafSet.Nonempty := ⟨_, hxE⟩
  refine ⟨?_, fun q' x' hq' hpos' hqq h => ?_⟩
  · -- `c_0 = nil` and `c_1 = (nil, nil)` at every leaf with the sign `+`
    obtain ⟨k₀, σ₀, h₀⟩ := exists_solution_groundKind y hn s hF hu
      (g := fun _ => .symbol n) (fun _ _ => rfl) hE hne
    obtain ⟨k₁, σ₁, h₁⟩ := exists_solution_groundKind y hn s hF hu
      (g := fun _ => .pair (.symbol n) (.symbol n)) (fun _ _ => rfl) hE hne
    have e₀ := h₀ q x hq hpos
    have e₁ := h₁ q x hq hpos
    cases hxa : x.arg with
    | var z => exact ⟨z, rfl⟩
    | symbol b =>
      rw [hxa] at e₁
      have e : (Term.symbol b : Term Sym) = .pair (.symbol n) (.symbol n) := e₁
      cases e
    | pair t₁ t₂ =>
      rw [hxa] at e₀
      have e : Term.pair ((t₁.rename (slot k₀)).subst σ₀) ((t₂.rename (slot k₀)).subst σ₀) =
          (Term.symbol n : Term Sym) := e₀
      cases e
  · -- `c_1` at the leaf of `x'` and `c_0` at the others
    obtain ⟨hb₁, -, -, -⟩ := leafPartition_freePoint y hn s hF hu
    have hsym : x'.symbol ≠ x.symbol := by
      intro he
      have hc1 : countAt x.symbol (Configuration.out E) ≤ 1 := by
        rw [← Configuration.literalCount_eq_countAt_out, hb₁ E hE _ hxE]
      exact hqq (eq_of_countAt_le_one hc1 hq' he hq rfl)
    obtain ⟨k, σ, hks⟩ := exists_solution_groundKind y hn s hF hu
      (g := fun b => if b = x'.symbol then .pair (.symbol n) (.symbol n) else .symbol n)
      (fun b θ => by split_ifs <;> rfl) hE hne
    have e := hks q x hq hpos
    have e' := hks q' x' hq' hpos'
    rw [ite_eq_right (Ne.symm hsym)] at e
    rw [ite_eq_left rfl, h, e] at e'
    cases e'

/-- **Step (d) for uniform points**: for a uniform point `u` of `F` for a class of interpretations
that contains the free interpretation, the arguments of a clause of `u` at its leaves with the
sign `+` are different variables. -/
theorem leafArguments_free {Cl : Set (Interpretation Atom Sym)} (y : ℕ)
    (hCl : shapeInterpretation m o (fun _ => .pos) (fun _ => {[.var y]}) ∈ Cl) (hn : n ≠ m)
    (s : Sym → Sign) (hF : F.DistinctLeaves) {u : Series Sym}
    (hu : u ∈ uniformPoints (RecAccepts m) o atom s Cl F) :
    ∀ E, u E ≠ 0 → ∀ (q : ℕ) (x : Literal Sym), (Configuration.out E)[q]? = some (.literal x) →
      s x.symbol = .pos → (∃ z, x.arg = .var z) ∧
        ∀ (q' : ℕ) (x' : Literal Sym), (Configuration.out E)[q']? = some (.literal x') →
          s x'.symbol = .pos → q' ≠ q → x'.arg ≠ x.arg :=
  leafArguments_freePoint y hn s hF (hu.2 _ hCl)

/-- **Step (d) for the uniform points of the theorem "Tight types at F_rec"** (LOG-154), being
placed in Paper III (Logic) Section 5.6, with the tight interpretations. -/
theorem leafArguments_tight (hn : n ≠ m) (s : Sym → Sign) (hF : F.DistinctLeaves)
    {u : Series Sym} (hu : u ∈ uniformPoints (RecAccepts m) o atom s (tightInterpretations o) F) :
    ∀ E, u E ≠ 0 → ∀ (q : ℕ) (x : Literal Sym), (Configuration.out E)[q]? = some (.literal x) →
      s x.symbol = .pos → (∃ z, x.arg = .var z) ∧
        ∀ (q' : ℕ) (x' : Literal Sym), (Configuration.out E)[q']? = some (.literal x') →
          s x'.symbol = .pos → q' ≠ q → x'.arg ≠ x.arg :=
  leafArguments_free 0 (shapeInterpretation_mem m o _ _) hn s hF hu

end RecordFocus

end AtOne

end Contraction
