import TranscendentalSyntax.Examples.Encodings.ListEncoding
import TranscendentalSyntax.Terms.Unification.FiniteUnification
import TranscendentalSyntax.Terms.Unification.TotalExecutableUnifier
import TranscendentalSyntax.Interactions.Interaction
import TranscendentalSyntax.Interactions.Solvability
import TranscendentalSyntax.Interactions.Variants
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Slots
import TranscendentalSyntax.Interactions.Invariance

/-!
# The list reading of interactions

The interaction case of the list encoding of `Examples/Encodings/ListEncoding`. A programme `P` is encoded
clause by clause (`encodeProgramme`); the encoded programme has the same occurrences
(`occurrences_encodeProgramme`). The *list reading* of an interaction over it is:

* `ListAdmissible`: admissibility, except that each link joins two pattern-linkable terms, the
  first of which encodes a literal whose symbol is in `A`;
* `patternEquations`: link number `k`, joining the terms `s` and `s'`, gives the equations
  `s = [x, y]` and `s' = [y, x]`, where `x` and `y` are fresh: the variables `0` and `1` of
  instance `N + k`, beyond the `N` instances of the interaction (`freshX`, `freshY`,
  `freshX_ne_slot`). `PatternSolvable` asks for a common unifier;
* `listResolvent`: the resolvent over the encoded programme with the principal unifier of the
  pattern equations, computed by the certified unifier.

Proved:

* Under the side condition, an interaction is admissible on `A` over `P` exactly when it is
  admissible on `A` for the list reading (`admissible_iff_listAdmissible`). The side condition is
  needed only in the direction from the list reading (`listAdmissible_of_admissible`,
  `ListAdmissible.admissible`).
* For an interaction whose links join literals with opposite signs and the same symbol
  (`LinksOpposite`), admissible ones in particular, with no side condition: it is solvable exactly
  when its pattern equations are (`solvable_iff_patternSolvable`), and the encoding of its
  resolvent and the resolvent of its list reading are instances of each other, in the same order
  (`resolvent_instances`), so they are variants (`resolvent_variant`). A unifier of the pattern
  equations is a unifier of the equations for every interaction
  (`solves_equations_of_solves_patternEquations`); a unifier of the equations extends to the fresh
  variables (`solves_patternEquations_extendFresh`).
* Together (`listAdmissible_correspondence`): under the side condition the two calculi have the
  same admissible interactions, and on these the same solvability and, up to variants, the same
  resolvents.

**Counterexamples.** Without the side condition the correspondence fails: in `[+c(X), Y]` the bare
variable `Y` lets the list reading link `+c(X)` to `Y` (`loop_listAdmissible_varClause`), which is
not admissible over the clause (`loop_not_admissible_varClause`). Without opposite signs
solvability differs: linking the two literals of `[+c(X), +c(Y)]` is solvable
(`loop_solvable_sameSignClause`), but its pattern equations are not
(`loop_not_patternSolvable_sameSignClause`).

No source statement is proved here: the list calculus is the simplification series' encoding as
docs/reconstruction.md, §2.2, describes it.
-/

namespace TranscendentalSyntax

namespace Examples

namespace ListEncoding

universe u v

variable {Symbol : Type v}

/-! ## The list reading of an interaction -/

section ListReading

open Interaction FiniteUnification

variable {ι : Type u}

/-- The term at an occurrence of an interaction over `Q`, if the occurrence exists and holds a
term. -/
def termAt (Q : ι → Clause Symbol) (δ : Interaction ι) (o : Occurrence) : Option (Term Symbol) :=
  (δ.item Q o).bind fun
    | .term t => some t
    | .literal _ => none

/-- The term `s` encodes a literal whose symbol is in `A`. -/
def Selected (nil : Symbol) (A : Symbol → Prop) (s : Term Symbol) : Prop :=
  ∃ a : Literal Symbol, encodeLiteral nil a = s ∧ A a.symbol

/-- **The list reading of admissibility on `A`**, for an interaction over a programme `Q`: at
least one instance; each link joins two pattern-linkable terms, the first of which encodes a
literal whose symbol is in `A`; no occurrence is in two links and no link joins an occurrence to
itself; and every instance is reachable from the first. Only the condition on links differs from
`Interaction.Admissible`. -/
structure ListAdmissible (nil : Symbol) (Q : ι → Clause Symbol) (A : Symbol → Prop)
    (δ : Interaction ι) : Prop where
  nonempty : δ.instances ≠ []
  linkable : ∀ l ∈ δ.links, ∃ s s', termAt Q δ l.1 = some s ∧ termAt Q δ l.2 = some s' ∧
    Selected nil A s ∧ PatternLinkable nil s s'
  disjoint : δ.endpoints.Nodup
  connected : ∀ n < δ.instances.length, δ.Reaches 0 n

/-- The fresh variable `x` of link number `k` of `δ`: the variable `0` of instance `N + k`, where
`N` is the number of instances of `δ`. No instance of `δ` uses it. -/
def freshX (δ : Interaction ι) (k : Nat) : Nat :=
  slot (δ.instances.length + k) 0

/-- The fresh variable `y` of link number `k` of `δ`: the variable `1` of instance `N + k`. -/
def freshY (δ : Interaction ι) (k : Nat) : Nat :=
  slot (δ.instances.length + k) 1

/-- The term at an occurrence, with its variables renamed by its instance, as the arguments of
`Interaction.argument` are. -/
def renamedTerm (Q : ι → Clause Symbol) (δ : Interaction ι) (o : Occurrence) :
    Option (Term Symbol) :=
  (termAt Q δ o).map fun s => s.rename (slot o.inst)

/-- The pattern equations of link number `k`, joining the terms `s` and `s'`: `s = [x, y]` and
`s' = [y, x]`, with the fresh variables `x` and `y` of the link. A link whose ends hold no terms
gives none. -/
def linkEquations (nil : Symbol) (Q : ι → Clause Symbol) (δ : Interaction ι) (k : Nat)
    (l : Link) : List (Equation Symbol) :=
  match renamedTerm Q δ l.1, renamedTerm Q δ l.2 with
  | some s, some s' =>
      [(s, Term.list nil [.var (freshX δ k), .var (freshY δ k)]),
        (s', Term.list nil [.var (freshY δ k), .var (freshX δ k)])]
  | _, _ => []

/-- **The pattern equations of an interaction**: those of each of its links, numbered in order. -/
def patternEquations (nil : Symbol) (Q : ι → Clause Symbol) (δ : Interaction ι) :
    List (Equation Symbol) :=
  (List.range δ.links.length).flatMap fun k => (δ.links[k]?).elim [] (linkEquations nil Q δ k)

/-- **The list reading of solvability**: the pattern equations have a common unifier. -/
def PatternSolvable (nil : Symbol) (Q : ι → Clause Symbol) (δ : Interaction ι) : Prop :=
  ∃ θ : Nat → Term Symbol, Solves (patternEquations nil Q δ) θ

/-- The principal unifier of the pattern equations, if they have a unifier, computed by the
certified unifier. -/
def patternUnifier [DecidableEq Symbol] (nil : Symbol) (Q : ι → Clause Symbol)
    (δ : Interaction ι) : Option (Nat → Term Symbol) :=
  match TotalExecutableUnifier.solve (patternEquations nil Q δ) with
  | .solved μ _ => some μ
  | .impossible _ => none

/-- **The list reading of the resolvent**: the unlinked items over `Q`, renamed by their instance,
with the principal unifier of the pattern equations applied. When the pattern equations have no
unifier it is a placeholder, with the identity substitution, as `Interaction.resolvent` is. -/
def listResolvent [DecidableEq Symbol] (nil : Symbol) (Q : ι → Clause Symbol)
    (δ : Interaction ι) : Clause Symbol :=
  δ.resolventWith Q ((patternUnifier nil Q δ).getD Term.var)

/-- Each link of `δ` joins two literals with opposite signs and the same symbol. Admissible
interactions have this property (`linksOpposite_of_admissible`). -/
def LinksOpposite (P : ι → Clause Symbol) (δ : Interaction ι) : Prop :=
  ∀ l ∈ δ.links, ∃ a b, δ.literal P l.1 = some a ∧ δ.literal P l.2 = some b ∧
    a.sign ≠ b.sign ∧ a.symbol = b.symbol

/-- The first element of a list: `firstElement [u, w] = u`. -/
def firstElement : Term Symbol → Term Symbol
  | .pair u _ => u
  | t => t

/-- The second element of a list: `secondElement [u, w] = w`. -/
def secondElement : Term Symbol → Term Symbol
  | .pair _ (.pair w _) => w
  | t => t

/-- Extend a substitution `θ` to the fresh variables of the links of `δ`: the fresh variables `x`
and `y` of link number `k` take the first and the second element of the instance by `θ` of the
term at the link's first end. Every other variable keeps its value. -/
def extendFresh (Q : ι → Clause Symbol) (δ : Interaction ι) (θ : Nat → Term Symbol) (v : Nat) :
    Term Symbol :=
  match unslot v with
  | some (m, j) =>
      if δ.instances.length ≤ m then
        match (δ.links[m - δ.instances.length]?).bind fun l => renamedTerm Q δ l.1 with
        | some s =>
            if j = 0 then firstElement (s.subst θ)
            else if j = 1 then secondElement (s.subst θ)
            else θ v
        | none => θ v
      else θ v
  | none => θ v

variable {nil : Symbol} {P : ι → Clause Symbol} {A : Symbol → Prop} {δ : Interaction ι}

/-! ### The pattern equations and the principal unifier -/

/-- The fresh variables of the links are not variables of the instances. -/
theorem freshX_ne_slot (k : Nat) {n : Nat} (hn : n < δ.instances.length) (x : Nat) :
    freshX δ k ≠ slot n x := by
  intro h
  have := (slot_inj.mp h).1
  omega

theorem freshY_ne_slot (k : Nat) {n : Nat} (hn : n < δ.instances.length) (x : Nat) :
    freshY δ k ≠ slot n x := by
  intro h
  have := (slot_inj.mp h).1
  omega

theorem mem_patternEquations {Q : ι → Clause Symbol} {q : Equation Symbol} :
    q ∈ patternEquations nil Q δ ↔
      ∃ k l, δ.links[k]? = some l ∧ q ∈ linkEquations nil Q δ k l := by
  unfold patternEquations
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, -, hq⟩
    cases h : δ.links[k]? with
    | none =>
        rw [h] at hq
        cases hq
    | some l =>
        rw [h] at hq
        exact ⟨k, l, h, hq⟩
  · rintro ⟨k, l, h, hq⟩
    refine ⟨k, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1, ?_⟩
    rw [h]
    exact hq

theorem patternUnifier_principal [DecidableEq Symbol] {Q : ι → Clause Symbol}
    {μ : Nat → Term Symbol} (h : patternUnifier nil Q δ = some μ) :
    Principal (patternEquations nil Q δ) μ := by
  unfold patternUnifier at h
  split at h
  · rename_i ν d _
    cases h
    exact d.principal
  · cases h

theorem patternSolvable_iff_patternUnifier [DecidableEq Symbol] {Q : ι → Clause Symbol} :
    PatternSolvable nil Q δ ↔ ∃ μ, patternUnifier nil Q δ = some μ := by
  constructor
  · rintro ⟨ρ, hρ⟩
    unfold patternUnifier
    split
    · exact ⟨_, rfl⟩
    · rename_i r _
      exact absurd hρ (r ρ)
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, (patternUnifier_principal hμ).1⟩

/-! ### The encoded programme -/

theorem item_encodeProgramme (o : Occurrence) :
    δ.item (encodeProgramme nil P) o = (δ.item P o).map fun x => .term (encodeItem nil x) := by
  simp [Interaction.item, encodeProgramme, encodeClause, Option.map_bind, Function.comp_def]

theorem termAt_encodeProgramme (o : Occurrence) :
    termAt (encodeProgramme nil P) δ o = (δ.item P o).map (encodeItem nil) := by
  rw [termAt, item_encodeProgramme]
  cases δ.item P o <;> rfl

theorem termAt_encodeProgramme_of_literal {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal P o = some a) :
    termAt (encodeProgramme nil P) δ o = some (encodeLiteral nil a) := by
  rw [termAt_encodeProgramme, literal_eq_some.mp h]
  rfl

theorem renamedTerm_encodeProgramme_of_literal {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal P o = some a) :
    renamedTerm (encodeProgramme nil P) δ o =
      some (encodeLiteral nil (a.rename (slot o.inst))) := by
  rw [renamedTerm, termAt_encodeProgramme_of_literal h, encodeLiteral_rename]
  rfl

theorem occurrences_encodeProgramme :
    δ.occurrences (encodeProgramme nil P) = δ.occurrences P := by
  unfold Interaction.occurrences
  congr 1
  funext n
  cases δ.instances[n]? <;> simp [encodeProgramme, encodeClause]

theorem unlinked_encodeProgramme : δ.unlinked (encodeProgramme nil P) = δ.unlinked P := by
  unfold Interaction.unlinked
  rw [occurrences_encodeProgramme]

/-- The resolvent of the encoded programme with a substitution is the encoding of the resolvent
with that substitution. -/
theorem resolventWith_encodeProgramme (μ : Nat → Term Symbol) :
    δ.resolventWith (encodeProgramme nil P) μ = encodeClause nil (δ.resolventWith P μ) := by
  unfold Interaction.resolventWith encodeClause
  rw [unlinked_encodeProgramme, List.map_filterMap]
  congr 1
  funext o
  rw [item_encodeProgramme]
  cases δ.item P o with
  | none => rfl
  | some x =>
      simp only [Option.map_some, Item.rename, Option.some.injEq]
      rw [encodeItem_subst, encodeItem_subst]
      rfl

private theorem filterMap_congr' {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
        filterMap_congr' fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- A resolvent depends only on the values of the substitution at the variables of the
instances. -/
theorem resolventWith_congr {Q : ι → Clause Symbol} {μ ν : Nat → Term Symbol}
    (h : ∀ n < δ.instances.length, ∀ x, μ (slot n x) = ν (slot n x)) :
    δ.resolventWith Q μ = δ.resolventWith Q ν := by
  unfold Interaction.resolventWith
  apply filterMap_congr'
  intro o ho
  have hlt := inst_lt_of_mem_unlinked ho
  cases δ.item Q o with
  | none => rfl
  | some x =>
      simp only [Option.map_some, Item.rename, Item.subst_comp, Term.subst_var]
      congr 2
      funext y
      exact h _ hlt y

/-! ### Extending a unifier to the fresh variables -/

theorem extendFresh_slot (Q : ι → Clause Symbol) (θ : Nat → Term Symbol) {n : Nat}
    (hn : n < δ.instances.length) (x : Nat) : extendFresh Q δ θ (slot n x) = θ (slot n x) := by
  simp [extendFresh, unslot_slot, Nat.not_le.mpr hn]

theorem extendFresh_freshX {Q : ι → Clause Symbol} (θ : Nat → Term Symbol) {k : Nat} {l : Link}
    {s : Term Symbol} (hl : δ.links[k]? = some l) (hs : renamedTerm Q δ l.1 = some s) :
    extendFresh Q δ θ (freshX δ k) = firstElement (s.subst θ) := by
  simp [extendFresh, freshX, unslot_slot, hl, hs]

theorem extendFresh_freshY {Q : ι → Clause Symbol} (θ : Nat → Term Symbol) {k : Nat} {l : Link}
    {s : Term Symbol} (hl : δ.links[k]? = some l) (hs : renamedTerm Q δ l.1 = some s) :
    extendFresh Q δ θ (freshY δ k) = secondElement (s.subst θ) := by
  simp [extendFresh, freshY, unslot_slot, hl, hs]

/-! ### Solvability -/

theorem linksOpposite_of_admissible (h : δ.Admissible P A) : LinksOpposite P δ := by
  intro l hl
  obtain ⟨a, b, ha, hb, -, hs, hc, -⟩ := h.complementary l hl
  exact ⟨a, b, ha, hb, hs, hc⟩

/-- **A unifier of the pattern equations decodes.** Under it, two literals joined by a link have
opposite signs, the same symbol, and arguments made equal. -/
theorem linked_of_solves_patternEquations {θ : Nat → Term Symbol}
    (h : Solves (patternEquations nil (encodeProgramme nil P) δ) θ) {l : Link}
    (hl : l ∈ δ.links) {a b : Literal Symbol} (ha : δ.literal P l.1 = some a)
    (hb : δ.literal P l.2 = some b) :
    a.sign ≠ b.sign ∧ a.symbol = b.symbol ∧
      (a.arg.rename (slot l.1.inst)).subst θ = (b.arg.rename (slot l.2.inst)).subst θ := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
  have hs₁ := renamedTerm_encodeProgramme_of_literal (nil := nil) ha
  have hs₂ := renamedTerm_encodeProgramme_of_literal (nil := nil) hb
  have hlink : linkEquations nil (encodeProgramme nil P) δ k l =
      [(encodeLiteral nil (a.rename (slot l.1.inst)),
          Term.list nil [.var (freshX δ k), .var (freshY δ k)]),
        (encodeLiteral nil (b.rename (slot l.2.inst)),
          Term.list nil [.var (freshY δ k), .var (freshX δ k)])] := by
    simp only [linkEquations, hs₁, hs₂]
  have e₁ := h _ (mem_patternEquations.mpr ⟨k, l, hk, by rw [hlink]; exact List.mem_cons_self⟩)
  have e₂ := h _ (mem_patternEquations.mpr
    ⟨k, l, hk, by rw [hlink]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)
  simp only [Term.subst_list, List.map_cons, List.map_nil, Term.subst_var] at e₁ e₂
  rw [← encodeLiteral_subst] at e₁ e₂
  exact encodeLiteral_swap_iff.mp ⟨_, _, e₁, e₂⟩

/-- **A unifier of the pattern equations is a unifier of the equations**, for every interaction:
no side condition is needed. -/
theorem solves_equations_of_solves_patternEquations {θ : Nat → Term Symbol}
    (h : Solves (patternEquations nil (encodeProgramme nil P) δ) θ) :
    Solves (δ.equations P) θ := by
  intro q hq
  obtain ⟨l, hl, h₁, h₂⟩ := mem_equations.mp hq
  obtain ⟨a, ha, h₁'⟩ := argument_eq_some.mp h₁
  obtain ⟨b, hb, h₂'⟩ := argument_eq_some.mp h₂
  rw [← h₁', ← h₂']
  exact (linked_of_solves_patternEquations h hl ha hb).2.2

/-- **A unifier of the equations extends to the pattern equations.** For an interaction whose
links join literals with opposite signs and the same symbol, a unifier `θ` of its equations,
extended to the fresh variables (`extendFresh`), is a unifier of the pattern equations. -/
theorem solves_patternEquations_extendFresh (hδ : LinksOpposite P δ) {θ : Nat → Term Symbol}
    (h : Solves (δ.equations P) θ) :
    Solves (patternEquations nil (encodeProgramme nil P) δ)
      (extendFresh (encodeProgramme nil P) δ θ) := by
  intro q hq
  obtain ⟨k, l, hk, hq⟩ := mem_patternEquations.mp hq
  have hl := List.mem_of_getElem? hk
  obtain ⟨a, b, ha, hb, hsign, hsym⟩ := hδ l hl
  have hs₁ := renamedTerm_encodeProgramme_of_literal (nil := nil) ha
  have hs₂ := renamedTerm_encodeProgramme_of_literal (nil := nil) hb
  -- The equation of the link, under `θ`.
  have he : (a.arg.rename (slot l.1.inst)).subst θ = (b.arg.rename (slot l.2.inst)).subst θ :=
    h _ (mem_equations_of_mem_links hl (by rw [argument, ha]; rfl) (by rw [argument, hb]; rfl))
  -- On the terms of the instances, the extension is `θ`.
  have hagree : ∀ {o : Occurrence} {c : Literal Symbol}, δ.literal P o = some c →
      (encodeLiteral nil (c.rename (slot o.inst))).subst (extendFresh (encodeProgramme nil P) δ θ) =
        encodeLiteral nil ((c.rename (slot o.inst)).subst θ) := by
    intro o c hc
    have hlt := inst_lt_of_literal_eq_some hc
    rw [encodeLiteral_subst, encodeLiteral_rename, Term.subst_rename, Term.subst_rename]
    congr 1
    funext y
    exact extendFresh_slot _ θ hlt y
  -- The two encoded literals, under `θ`, are `[u, w]` and `[w, u]`.
  obtain ⟨u, w, hu, hw⟩ := (encodeLiteral_swap_iff (nil := nil)
    (a := (a.rename (slot l.1.inst)).subst θ) (b := (b.rename (slot l.2.inst)).subst θ)).mpr
    ⟨hsign, hsym, he⟩
  have hx : extendFresh (encodeProgramme nil P) δ θ (freshX δ k) = u := by
    rw [extendFresh_freshX θ hk hs₁, ← encodeLiteral_subst, hu]
    rfl
  have hy : extendFresh (encodeProgramme nil P) δ θ (freshY δ k) = w := by
    rw [extendFresh_freshY θ hk hs₁, ← encodeLiteral_subst, hu]
    rfl
  simp only [linkEquations, hs₁, hs₂, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · simp only [Term.subst_list, List.map_cons, List.map_nil, Term.subst_var, hx, hy]
    rw [hagree ha, hu]
  · simp only [Term.subst_list, List.map_cons, List.map_nil, Term.subst_var, hx, hy]
    rw [hagree hb, hw]

/-- **Solvability.** For an interaction whose links join literals with opposite signs and the
same symbol, admissible ones in particular, solvability over `P` is solvability of the pattern
equations over the encoded programme. No side condition is needed. -/
theorem solvable_iff_patternSolvable (hδ : LinksOpposite P δ) :
    δ.Solvable P ↔ PatternSolvable nil (encodeProgramme nil P) δ :=
  ⟨fun ⟨_, h⟩ => ⟨_, solves_patternEquations_extendFresh hδ h⟩,
    fun ⟨θ, h⟩ => ⟨θ, solves_equations_of_solves_patternEquations h⟩⟩

/-! ### Resolvents -/

/-- **Resolvents.** For an interaction whose links join literals with opposite signs and the same
symbol, admissible ones in particular, the encoding of its resolvent and the resolvent of its list
reading are instances of each other, item by item in the same order. No side condition is
needed. -/
theorem resolvent_instances [DecidableEq Symbol] (hδ : LinksOpposite P δ) :
    (∃ θ : Nat → Term Symbol, (encodeClause nil (δ.resolvent P)).subst θ =
        listResolvent nil (encodeProgramme nil P) δ) ∧
      ∃ κ : Nat → Term Symbol, (listResolvent nil (encodeProgramme nil P) δ).subst κ =
        encodeClause nil (δ.resolvent P) := by
  unfold Interaction.resolvent listResolvent
  cases hμ : δ.unifier P with
  | none =>
      -- Neither the equations nor the pattern equations have a unifier.
      have hμ' : patternUnifier nil (encodeProgramme nil P) δ = none := by
        cases h' : patternUnifier nil (encodeProgramme nil P) δ with
        | none => rfl
        | some μ' =>
            obtain ⟨μ, h⟩ := solvable_iff_unifier.mp
              ⟨μ', solves_equations_of_solves_patternEquations (patternUnifier_principal h').1⟩
            rw [hμ] at h
            cases h
      rw [hμ']
      simp only [Option.getD_none]
      rw [resolventWith_encodeProgramme]
      exact ⟨⟨Term.var, Clause.subst_var _⟩, ⟨Term.var, Clause.subst_var _⟩⟩
  | some μ =>
      obtain ⟨μ', hμ'⟩ := patternSolvable_iff_patternUnifier.mp
        ((solvable_iff_patternSolvable hδ).mp (solvable_iff_unifier.mpr ⟨μ, hμ⟩))
      rw [hμ']
      simp only [Option.getD_some]
      rw [← resolventWith_encodeProgramme]
      have hp := unifier_principal hμ
      have hp' := patternUnifier_principal hμ'
      constructor
      · -- `μ'` solves the equations, so it factors through `μ`.
        obtain ⟨θ, hθ⟩ := hp.2 μ' (solves_equations_of_solves_patternEquations hp'.1)
        refine ⟨θ, ?_⟩
        rw [resolventWith_subst]
        exact congrArg _ (funext fun v => (hθ v).symm)
      · -- `μ`, extended to the fresh variables, solves the pattern equations, so it factors
        -- through `μ'` on the variables of the instances.
        obtain ⟨κ, hκ⟩ := hp'.2 _ (solves_patternEquations_extendFresh hδ hp.1)
        refine ⟨κ, ?_⟩
        rw [resolventWith_subst]
        apply resolventWith_congr
        intro n hn x
        rw [← hκ (slot n x), extendFresh_slot _ μ hn x]

/-- **Resolvents, as variants.** For an interaction whose links join literals with opposite signs
and the same symbol, admissible ones in particular, the encoding of its resolvent is a variant of
the resolvent of its list reading. -/
theorem resolvent_variant [DecidableEq Symbol] (hδ : LinksOpposite P δ) :
    Clause.Variant (encodeClause nil (δ.resolvent P))
      (listResolvent nil (encodeProgramme nil P) δ) := by
  obtain ⟨⟨θ, hθ⟩, ⟨κ, hκ⟩⟩ := resolvent_instances (nil := nil) hδ
  exact ⟨⟨θ, List.Perm.of_eq hθ⟩, ⟨κ, List.Perm.of_eq hκ⟩⟩

/-! ### Admissibility -/

/-- An admissible interaction over `P` is admissible for the list reading over the encoded
programme. No side condition is needed. -/
theorem listAdmissible_of_admissible (h : δ.Admissible P A) :
    ListAdmissible nil (encodeProgramme nil P) A δ where
  nonempty := h.nonempty
  linkable := by
    intro l hl
    obtain ⟨a, b, ha, hb, hA, hab⟩ := h.complementary l hl
    exact ⟨encodeLiteral nil a, encodeLiteral nil b, termAt_encodeProgramme_of_literal ha,
      termAt_encodeProgramme_of_literal hb, ⟨a, rfl, hA⟩, complementary_iff_patternLinkable.mp hab⟩
  disjoint := h.disjoint
  connected := h.connected

/-- Under the side condition, a term item of `P` is not `TwoListShaped`. -/
theorem not_twoListShaped_of_item (hP : ∀ i, SideCondition nil (P i)) {o : Occurrence}
    {t : Term Symbol} (h : δ.item P o = some (.term t)) : ¬ TwoListShaped nil t := by
  obtain ⟨i, -, hi⟩ := item_eq_some.mp h
  exact hP i t (List.mem_of_getElem? hi)

/-- Under the side condition, an interaction admissible for the list reading over the encoded
programme is admissible over `P`. The side condition is used at both ends of a link: a term item
at the first end would be a two-element list, since it encodes a literal, and a term item at the
second end would be pattern-linkable. -/
theorem ListAdmissible.admissible (hP : ∀ i, SideCondition nil (P i))
    (h : ListAdmissible nil (encodeProgramme nil P) A δ) : δ.Admissible P A where
  nonempty := h.nonempty
  complementary := by
    intro l hl
    obtain ⟨s, s', hs, hs', ⟨a, rfl, hA⟩, hlink⟩ := h.linkable l hl
    rw [termAt_encodeProgramme] at hs hs'
    obtain ⟨x, hx, hxa⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨y, hy, hys⟩ := Option.map_eq_some_iff.mp hs'
    cases x with
    | term t =>
        have ht : t = encodeLiteral nil a := hxa
        exact absurd (ht ▸ twoListShaped_encodeLiteral a) (not_twoListShaped_of_item hP hx)
    | literal a' =>
        have haa : a' = a := encodeLiteral_injective hxa
        subst haa
        cases y with
        | term t =>
            have hshape : TwoListShaped nil t :=
              exists_patternLinkable_iff.mp ⟨_, (hys ▸ hlink).symm⟩
            exact absurd hshape (not_twoListShaped_of_item hP hy)
        | literal b =>
            exact ⟨a', b, literal_eq_some.mpr hx, literal_eq_some.mpr hy, hA,
              complementary_iff_patternLinkable.mpr (hys ▸ hlink)⟩
  disjoint := h.disjoint
  connected := h.connected

/-- **Admissibility.** Under the side condition, an interaction is admissible on `A` over `P`
exactly when it is admissible on `A` for the list reading over the encoded programme. -/
theorem admissible_iff_listAdmissible (hP : ∀ i, SideCondition nil (P i)) :
    δ.Admissible P A ↔ ListAdmissible nil (encodeProgramme nil P) A δ :=
  ⟨listAdmissible_of_admissible, ListAdmissible.admissible hP⟩

/-- **The two calculi agree.** Under the side condition, for an interaction admissible for the
list reading over the encoded programme: it is admissible over `P`, it is solvable over `P`
exactly when its pattern equations are solvable, and the encoding of its resolvent is a variant of
the resolvent of its list reading. -/
theorem listAdmissible_correspondence [DecidableEq Symbol] (hP : ∀ i, SideCondition nil (P i))
    (h : ListAdmissible nil (encodeProgramme nil P) A δ) :
    δ.Admissible P A ∧ (δ.Solvable P ↔ PatternSolvable nil (encodeProgramme nil P) δ) ∧
      Clause.Variant (encodeClause nil (δ.resolvent P))
        (listResolvent nil (encodeProgramme nil P) δ) :=
  have hδ := h.admissible hP
  ⟨hδ, solvable_iff_patternSolvable (linksOpposite_of_admissible hδ),
    resolvent_variant (linksOpposite_of_admissible hδ)⟩

end ListReading

/-! ## Without the side condition, or without opposite signs -/

section Counterexamples

open Interaction FiniteUnification

/-- The clause `[+c(X), Y]`: its term item `Y` is a bare variable. -/
def varClause (c : Symbol) : Clause Symbol :=
  [.literal ⟨.pos, c, .var 0⟩, .term (.var 1)]

/-- The clause `[+c(X), +c(Y)]`: two literals with the same sign. -/
def sameSignClause (c : Symbol) : Clause Symbol :=
  [.literal ⟨.pos, c, .var 0⟩, .literal ⟨.pos, c, .var 1⟩]

/-- One instance of a one-clause programme, its position `0` linked to its position `1`. -/
def loop : Interaction Unit :=
  ⟨[()], [(⟨0, 0⟩, ⟨0, 1⟩)]⟩

variable {nil c : Symbol} {A : Symbol → Prop}

theorem not_sideCondition_varClause : ¬ SideCondition nil (varClause c) :=
  fun h => h (.var 1) (by simp [varClause]) trivial

/-- **A bare variable item lets the list reading link where the programme cannot.** Over the
encoding of `[+c(X), Y]`, linking `+c(X)` to `Y` is admissible for the list reading on any `A`
containing `c`: a variable is pattern-linkable with every encoded literal. -/
theorem loop_listAdmissible_varClause (hc : A c) :
    ListAdmissible nil (encodeProgramme nil fun _ : Unit => varClause c) A loop where
  nonempty := by simp [loop]
  linkable := by
    intro l hl
    simp only [loop, List.mem_singleton] at hl
    subst hl
    exact ⟨encodeLiteral nil ⟨.pos, c, .var 0⟩, .var 1, rfl, rfl, ⟨_, rfl, hc⟩,
      (patternLinkable_var_encodeLiteral 1 _).symm⟩
  disjoint := by decide
  connected := by
    intro n hn
    simp only [loop, List.length_cons, List.length_nil] at hn
    obtain rfl : n = 0 := by omega
    exact .refl 0

/-- Over `[+c(X), Y]` itself the same interaction is not admissible: `Y` is not a literal. -/
theorem loop_not_admissible_varClause : ¬ loop.Admissible (fun _ : Unit => varClause c) A := by
  intro h
  obtain ⟨a, b, -, hb, -⟩ := h.complementary _ (List.mem_singleton.mpr rfl)
  simp [loop, Interaction.literal, Interaction.item, varClause, Item.literal?] at hb

/-- **Opposite signs are needed for solvability.** Over `[+c(X), +c(Y)]`, linking the two
literals gives the equation `X = Y`, which is solvable. -/
theorem loop_solvable_sameSignClause : loop.Solvable (fun _ : Unit => sameSignClause c) := by
  refine ⟨fun _ => .var 0, ?_⟩
  have heq : loop.equations (fun _ : Unit => sameSignClause c) =
      [(.var (slot 0 0), .var (slot 0 1))] := rfl
  rw [heq]
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  rfl

/-- But its pattern equations are not: two literals with the same sign are never
pattern-linkable (`linked_of_solves_patternEquations`). -/
theorem loop_not_patternSolvable_sameSignClause :
    ¬ PatternSolvable nil (encodeProgramme nil fun _ : Unit => sameSignClause c) loop := by
  rintro ⟨θ, hθ⟩
  exact (linked_of_solves_patternEquations hθ (List.mem_singleton.mpr rfl) rfl rfl).1 rfl

end Counterexamples

end ListEncoding

end Examples

end TranscendentalSyntax
