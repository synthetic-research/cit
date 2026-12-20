import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Terms.Unification.FreshVariables

/-!
# Links that each bind a fresh variable

An interaction is solvable when a set `S` of its instances meets every link at exactly one end,
and in the clause of each instance of `S` every literal has a variable as its argument, which
occurs in the argument of no other literal of that clause (`solvable_of_freshEnds`). Turn each
link so that its second end is in `S` (`orient`): its equation then binds the variable of that
end, renamed by its instance, which occurs in no first side, as those are at instances outside
`S`, and in no other second side, as no occurrence is in two links. The equations are then
solvable by `FiniteUnification.solves_append_fresh`.

This is the step "each of its equations binds a variable of a block test that occurs once, so it is
complete and solvable" of step (c) of the proof of Theorem 5.7(3) (LOG-052) in Paper III (Logic)
at main 1bc4e5e9, which the proof of the theorem "Tight types at F_rec" (LOG-154), being placed
in Paper III Section 5.6, follows. No source states it separately.

Declarations used: `FiniteUnification.solves_append_fresh`, `Interaction.equations`,
`Interaction.mem_equations`, `Interaction.argument`, `Interaction.argument_eq_some`,
`Interaction.literal_eq_some`, `Interaction.item_eq_some`, `Interaction.link_eq_of_mem`,
`Term.absent_subst_var`, `slot`, `slot_inj`.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

open FiniteUnification

variable {ι : Type u} {Symbol : Type v}

/-- The links of `δ`, each with its two ends exchanged when its first end is at an instance of
`S`. The instances stay. -/
def orient (S : Nat → Prop) [DecidablePred S] (δ : Interaction ι) : Interaction ι where
  instances := δ.instances
  links := δ.links.map fun l => if S l.1.inst then (l.2, l.1) else l

theorem argument_orient (S : Nat → Prop) [DecidablePred S] (P : ι → Clause Symbol)
    (δ : Interaction ι) (o : Occurrence) : (δ.orient S).argument P o = δ.argument P o :=
  rfl

/-- The argument of a literal of a clause of `S` is a variable, renamed by its instance. -/
private theorem argument_var {P : ι → Clause Symbol} {δ : Interaction ι} {S : Nat → Prop}
    (hfresh : ∀ n, S n → ∀ i, δ.instances[n]? = some i → ∀ (q : Nat) (a : Literal Symbol),
      (P i)[q]? = some (.literal a) → ∃ x, a.arg = .var x ∧
        ∀ (q' : Nat) (b : Literal Symbol), (P i)[q']? = some (.literal b) → q' ≠ q → Term.Absent x b.arg)
    {o : Occurrence} (ho : S o.inst) {t : Term Symbol} (ht : δ.argument P o = some t) :
    ∃ (i : ι) (a : Literal Symbol) (x : Nat), δ.instances[o.inst]? = some i ∧
      (P i)[o.pos]? = some (.literal a) ∧ a.arg = .var x ∧ t = .var (slot o.inst x) ∧
      ∀ (q' : Nat) (b : Literal Symbol), (P i)[q']? = some (.literal b) → q' ≠ o.pos →
        Term.Absent x b.arg := by
  obtain ⟨a, ha, rfl⟩ := argument_eq_some.1 ht
  obtain ⟨i, hi, hq⟩ := item_eq_some.1 (literal_eq_some.1 ha)
  obtain ⟨x, hx, habs⟩ := hfresh _ ho i hi _ a hq
  refine ⟨i, a, x, hi, hq, hx, ?_, habs⟩
  rw [hx]
  rfl

/-- **Links that each bind a fresh variable give a solvable interaction.** Let no occurrence be in
two links, let every link have exactly one end at an instance of `S`, and let the clause of each
instance of `S` have a variable as the argument of each literal, which occurs in the argument of
no other literal of it. Then the interaction is solvable. -/
theorem solvable_of_freshEnds {P : ι → Clause Symbol} {δ : Interaction ι} (S : Nat → Prop)
    (hnd : δ.endpoints.Nodup)
    (hS : ∀ l ∈ δ.links, (S l.1.inst ∧ ¬ S l.2.inst) ∨ (S l.2.inst ∧ ¬ S l.1.inst))
    (hfresh : ∀ n, S n → ∀ i, δ.instances[n]? = some i → ∀ (q : Nat) (a : Literal Symbol),
      (P i)[q]? = some (.literal a) → ∃ x, a.arg = .var x ∧
        ∀ (q' : Nat) (b : Literal Symbol), (P i)[q']? = some (.literal b) → q' ≠ q →
          Term.Absent x b.arg) :
    δ.Solvable P := by
  classical
  let f : Link → Link := fun l => if S l.1.inst then (l.2, l.1) else l
  have hf : ∀ l ∈ δ.links, S (f l).2.inst ∧ ¬ S (f l).1.inst ∧
      ((f l).1 = l.1 ∨ (f l).1 = l.2) ∧ ((f l).2 = l.1 ∨ (f l).2 = l.2) := by
    intro l hl
    by_cases h : S l.1.inst
    · have hfl : f l = (l.2, l.1) := ite_eq_left h
      rw [hfl]
      rcases hS l hl with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact ⟨h, h2, Or.inr rfl, Or.inl rfl⟩
      · exact absurd h h2
    · have hfl : f l = l := ite_eq_right h
      rw [hfl]
      rcases hS l hl with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 h
      · exact ⟨h1, h, Or.inl rfl, Or.inr rfl⟩
  have hlinks : (δ.orient S).links = δ.links.map f := rfl
  -- each oriented equation binds the variable of its second end
  have h₁ : ∀ e ∈ (δ.orient S).equations P, ∃ x, e.2 = .var x ∧
      (∀ e' ∈ ([] : List (Equation Symbol)), Term.Absent x e'.1 ∧ Term.Absent x e'.2) ∧
      ∀ e' ∈ (δ.orient S).equations P, Term.Absent x e'.1 ∧ (e'.2 = .var x → e'.1 = e.1) := by
    intro e he
    obtain ⟨l', hl', h1, h2⟩ := mem_equations.1 he
    rw [hlinks] at hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨hS2, -, -, hend⟩ := hf l hl
    rw [argument_orient] at h1 h2
    obtain ⟨i, a, x, hi, hq, hx, he2, habs⟩ := argument_var hfresh hS2 h2
    refine ⟨slot (f l).2.inst x, he2, fun _ h => absurd h List.not_mem_nil, fun e' he' => ?_⟩
    obtain ⟨l₃', hl₃', g1, g2⟩ := mem_equations.1 he'
    rw [hlinks] at hl₃'
    obtain ⟨l₃, hl₃, rfl⟩ := List.mem_map.1 hl₃'
    obtain ⟨gS2, gS1, -, gend⟩ := hf l₃ hl₃
    rw [argument_orient] at g1 g2
    refine ⟨?_, fun hvar => ?_⟩
    · -- the first side is at an instance outside `S`
      obtain ⟨b, -, hb⟩ := argument_eq_some.1 g1
      rw [← hb]
      refine Term.absent_subst_var fun z _ hz => ?_
      have := (slot_inj.1 hz).1
      rw [this] at gS1
      exact gS1 hS2
    · -- the same variable is bound only at the same occurrence, so by the same link
      obtain ⟨i', a', x', hi', hq', hx', he2', -⟩ := argument_var hfresh gS2 g2
      rw [he2', Term.var.injEq] at hvar
      obtain ⟨hn, hxx⟩ := slot_inj.1 hvar
      have hii : i' = i := by
        rw [hn] at hi'
        rw [hi] at hi'
        exact (Option.some.inj hi').symm
      subst hii
      have hpos : (f l₃).2.pos = (f l).2.pos := by
        refine Classical.byContradiction fun hne => ?_
        have hab := habs _ a' hq' hne
        rw [hx', hxx] at hab
        exact hab rfl
      have hocc : (f l₃).2 = (f l).2 := Occurrence.eq_mk hn hpos
      have hll : l₃ = l := link_eq_of_mem hnd hl₃ hl (by rw [← hocc]; exact gend) hend
      subst hll
      rw [h1, Option.some.injEq] at g1
      exact g1.symm
  obtain ⟨θ, hθ⟩ := solves_append_fresh (E₀ := []) (θ := Term.var)
    (fun _ h => absurd h List.not_mem_nil) h₁
  refine ⟨θ, fun e he => ?_⟩
  obtain ⟨l, hl, h1, h2⟩ := mem_equations.1 he
  have hfmem : f l ∈ (δ.orient S).links := by
    rw [hlinks]
    exact List.mem_map.2 ⟨l, hl, rfl⟩
  by_cases h : S l.1.inst
  · have hfl : f l = (l.2, l.1) := ite_eq_left h
    have hmem : (e.2, e.1) ∈ (δ.orient S).equations P :=
      mem_equations.2 ⟨f l, hfmem, by rw [hfl]; exact h2, by rw [hfl]; exact h1⟩
    exact (hθ _ (List.mem_append_right _ hmem)).symm
  · have hfl : f l = l := ite_eq_right h
    have hmem : (e.1, e.2) ∈ (δ.orient S).equations P :=
      mem_equations.2 ⟨f l, hfmem, by rw [hfl]; exact h1, by rw [hfl]; exact h2⟩
    exact hθ _ (List.mem_append_right _ hmem)

end Interaction

end TranscendentalSyntax
