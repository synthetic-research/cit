import TranscendentalSyntax.Audit.Constellations
import TranscendentalSyntax.Audit.Sharing
import TranscendentalSyntax.Sources.Correspondence
import TranscendentalSyntax.Sources.ES2022
import TranscendentalSyntax.Audit.PrintedRoots
import TranscendentalSyntax.Terms.Unification.Obstructions

/-!
# Witnesses: constellations of the examples, and the premises they meet

The witnesses of the audit are the programmes of `Examples/`, read as ES2022's constellations
(`constellation`, of `Sources/Correspondence`): each clause is the star of the rays of its items.
This module proves the facts about them that the audit uses.

* **No variables.** The constellation of a programme whose clauses no substitution changes has no
  variable (`ground_constellation`), and a union of constellations without variables has none
  (`Ground.union`). Such constellations share no variable (`noSharedVariables_of_ground`), which
  is the paper's reading that every ground witness meets ES2022's premises (Section `sec:audit`,
  *Premises read by hand*). No substitution changes a term without variables
  (`subst_eq_self_of_not_occurs`), so the translated programme of a constellation without variables
  has ground terms (`Ground.groundTerms`). On constellations with ground terms, ⊥R with the roots
  as printed is ⊥R with the roots renamed apart (`orthogonal_printedRoots_iff_roots`, in
  `Audit/Orthogonality`).
* **Parts that link nothing.** When no ray of a part has a colour opposite to the colour of a ray
  of the constellation (`Ray.opposite`, checked by `decide`), the part links nothing outside
  itself (`separated_of_isolated`), and two constellations with no such pair across them have no
  link across (`noLinkAcross_of_isolated`).
* **All colours.** Every colour is selected (`allColours`): this selection and its union with
  itself are closed under `op` and have every symbol as underlying symbol
  (`underlyingSymbols_allColours`, `underlyingSymbols_allColours_union`).
-/

namespace TranscendentalSyntax

namespace ES2022

universe u v v'

variable {Symbol : Type u}

/-! ## No variables -/

theorem not_occurs_subst_symbol (s : Symbol) (x : Nat) :
    ∀ t : Term Symbol, ¬ UnificationObstructions.Occurs x (t.subst fun _ => .symbol s)
  | .var _ => nofun
  | .symbol _ => nofun
  | .pair a b => fun h => h.elim (not_occurs_subst_symbol s x a) (not_occurs_subst_symbol s x b)

/-- **The constellation of a programme that no substitution changes has no variable.** -/
theorem ground_constellation {ι : Type v} (s : Symbol) {P : ι → Clause Symbol}
    (h : ∀ i ρ, (P i).subst ρ = P i) : Ground (constellation P) := by
  intro i j r hr x hx
  have hr' : (P i)[j]?.map Ray.ofItem = some r := by
    simpa [constellation] using hr
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hr'
  have hsub : y.subst (fun _ => .symbol s) = y := by
    have h' := congrArg (·[j]?) (h i (fun _ => .symbol s))
    simp only [Clause.subst, List.getElem?_map, hy, Option.map_some, Option.some.injEq] at h'
    exact h'
  rw [← hsub] at hx
  cases y with
  | term t => exact not_occurs_subst_symbol s x t hx
  | literal a => exact hx.elim nofun (not_occurs_subst_symbol s x a.arg)

theorem Ground.union {ι : Type v} {ι' : Type v'} {Φ : ι → Star Symbol} {Φ' : ι' → Star Symbol}
    (h : Ground Φ) (h' : Ground Φ') : Ground (union Φ Φ') := by
  rintro (i | i) j r hr x
  · exact h i j r hr x
  · exact h' i j r hr x

/-- No substitution changes a term in which no variable occurs. -/
theorem subst_eq_self_of_not_occurs (ρ : Nat → Term Symbol) :
    ∀ t : Term Symbol, (∀ x, ¬ UnificationObstructions.Occurs x t) → t.subst ρ = t
  | .var y, h => absurd rfl (h y)
  | .symbol _, _ => rfl
  | .pair a b, h => by
    rw [Term.subst_pair, subst_eq_self_of_not_occurs ρ a fun x hx => h x (Or.inl hx),
      subst_eq_self_of_not_occurs ρ b fun x hx => h x (Or.inr hx)]

/-- **A constellation without variables has ground terms**: no substitution changes a term of its
translated programme. -/
theorem Ground.groundTerms {ι : Type v} {Φ : ι → Star Symbol} (h : Ground Φ) :
    GroundTerms (programme Φ) := by
  intro i x hx ρ
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hx).1
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hr
  have hs := subst_eq_self_of_not_occurs ρ r.underlying (h i j r hj)
  rw [← Ray.toItem_subst]
  congr 1
  cases r with
  | uncoloured t => exact congrArg Ray.uncoloured hs
  | coloured c t =>
    simp only [Ray.underlying, Term.subst_pair, Term.subst_symbol, Term.pair.injEq,
      true_and] at hs
    exact congrArg (Ray.coloured c) hs

/-! ## All colours -/

theorem underlyingSymbols_of_forall {A : Colour Symbol → Prop} (h : ∀ c, A c) :
    underlyingSymbols A = fun _ => True :=
  funext fun f => propext ⟨fun _ => trivial, fun _ => ⟨⟨.pos, f⟩, h _, rfl⟩⟩

theorem underlyingSymbols_allColours :
    underlyingSymbols (allColours (Symbol := Symbol)) = fun _ => True :=
  underlyingSymbols_of_forall fun _ => trivial

theorem underlyingSymbols_allColours_union :
    underlyingSymbols (Colour.union (allColours (Symbol := Symbol)) allColours) = fun _ => True :=
  underlyingSymbols_of_forall fun _ => Or.inl trivial

theorem allColours_union_opClosed :
    OpClosed (Colour.union (allColours (Symbol := Symbol)) allColours) :=
  OpClosed.union allColours_opClosed allColours_opClosed

/-! ## Parts that link nothing -/

/-- The colour of a ray, if it has one. -/
def Ray.colour? : Ray Symbol → Option (Colour Symbol)
  | .uncoloured _ => none
  | .coloured c _ => some c

variable [DecidableEq Symbol]

/-- Two rays have opposite colours. -/
def Ray.opposite (r r' : Ray Symbol) : Bool :=
  match r.colour?, r'.colour? with
  | some c, some c' => decide (c = c'.op)
  | _, _ => false

/-- Rays whose colours are not opposite are not dual, for any selection. -/
theorem not_dual_of_opposite {A : Colour Symbol → Prop} {r r' : Ray Symbol}
    (h : r.opposite r' = false) : ¬ Dual A r r' := by
  cases r with
  | uncoloured _ => exact nofun
  | coloured c t =>
      cases r' with
      | uncoloured _ => exact nofun
      | coloured c' t' =>
          rintro ⟨-, -, hop, -⟩
          simp [Ray.opposite, Ray.colour?, hop] at h

/-- **A part links nothing** when no ray of it has a colour opposite to that of a ray of the
constellation. -/
theorem separated_of_isolated {ι : Type v} {Φ : ι → Star Symbol} {A : Colour Symbol → Prop}
    {P : ι → Prop}
    (h : ∀ i, P i → ∀ r ∈ Φ i, ∀ i', ∀ r' ∈ Φ i', r.opposite r' = false) :
    Separated Φ A P := by
  rintro i j i' j' ⟨r, r', hr, hr', hd⟩
  constructor
  · intro hi
    exact absurd hd (not_dual_of_opposite (h i hi r (List.mem_of_getElem? hr) i' r'
      (List.mem_of_getElem? hr')))
  · intro hi'
    exact absurd hd.symm (not_dual_of_opposite (h i' hi' r' (List.mem_of_getElem? hr') i r
      (List.mem_of_getElem? hr)))

/-- **No link across** two constellations when no ray of the first has a colour opposite to that of
a ray of the second. -/
theorem noLinkAcross_of_isolated {ι : Type v} {ι' : Type v'} {Φ : ι → Star Symbol}
    {Φ' : ι' → Star Symbol} {A : Colour Symbol → Prop}
    (h : ∀ i, ∀ r ∈ Φ i, ∀ i', ∀ r' ∈ Φ' i', r.opposite r' = false) :
    NoLinkAcross Φ Φ' A := by
  rintro i j i' j' ⟨r, r', hr, hr', hd⟩
  exact not_dual_of_opposite (h i r (List.mem_of_getElem? hr) i' r'
    (List.mem_of_getElem? hr')) hd

end ES2022

end TranscendentalSyntax
