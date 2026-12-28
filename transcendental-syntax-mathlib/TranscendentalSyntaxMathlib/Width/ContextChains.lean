import TranscendentalSyntax.Interactions.Transfer

/-!
# Chains of copies of a context

Proposition 7.18 "Repeating one context" (RES-121) of Paper IV (Resources) at main c21fa109,
Section 7.8 ("Reductions"), with its proof in Appendix A.6 ("Cycle rank one"), solves a matching
part by part: `A`, then `n` copies of a context `C`, then `B`, each part joined to the next by one
link. This module builds such chains of any interactions and proves what the proof needs of their
solutions. The matchings `G_n` of the proposition, and its first claim, are in
`Width/RepeatingContexts.lean`.

* **Parts and joins** (`Part`, `Part.join`): a part is an interaction with an optional entry and
  an optional exit, the occurrences linked to the parts before and after it. Two parts in a row
  have the instances of the first and then those of the second; the links of both, those of the
  second moved past the instances of the first (`Part.shiftLink`); and a link from the exit of the
  first to the entry of the second when both are given (`Part.joinLinks`).
* **The equations of a join** (`Part.solves_join_iff`): a substitution solves them exactly when it
  solves those of the first part, its values at the variables of the instances of the second part
  solve those of the second, and the arguments at the two ends of the link between them take one
  value.
* **Values at the ends** (`Part.Values`): `x` and `z` are the values at the entry and at the exit
  of a part under one unifier of its equations. A join has the values `x` and `z` exactly when its
  parts have the values `x, y` and `y, z` for some `y` (`Part.values_join`): a unifier of the join
  gives one to each part, and unifiers of the parts glue into one (`Part.glue`), which gives each
  argument of each part its value under the unifier of that part (`Part.exists_unifier_join`).
  Values are terms, and the variables of each instance are its own (`slot`), so nothing needs
  renaming apart.
* **Chains** (`Part.chain`, `Part.copyValues`): a part followed by `n` copies of another. Its
  values are those of the first part followed by `n` steps of those of the copied part
  (`Part.values_chain`).
* **Ends not given** (`Part.ValuesAt`): a part with no entry, or no exit, has the values of its
  other end alone (`Part.values_entry_none`, `Part.values_exit_none`).

Uses, from the core: `Interaction` with `instances`, `links`, `endpoints`, `item`, `literal`,
`argument`, `equations`, `mem_endpoints`, `argument_eq_some`, `inst_lt_of_literal_eq_some` and
`solves_equations_iff`; `Occurrence` with `inst`, `relabel`, `relabel_inst`, `relabel_pos` and
`mk.injEq`; `Link`; `Clause`; `slot`, `unslot`, `renameSlots`, `renameSlots_slot`; `Term` with
`subst`, `rename`, `subst_var`, `subst_comp` and `subst_rename`;
`FiniteUnification.Solves`. From Lean's library, besides the rules of equality and of the
connectives: `Function.Injective`, `Function.comp_apply`, `Option.map`, `Option.map_map`,
`Option.map_eq_some_iff`, `Option.mem_def`, `Option.some.inj`, `List.map`, `List.flatMap`,
`List.length_append`, `List.getElem?_append_left`, `List.getElem?_append_right`,
`List.mem_append`, `List.mem_map`, `List.map_cons`, `List.map_nil`, `List.map_flatMap`,
`List.flatMap_map`, `List.flatMap_append`, `List.forall_mem_append`, `List.forall_mem_map`,
`Nat.add_sub_cancel_left`, `Nat.le_add_right`, `forall₂_congr`, `forall_congr'`,
`imp_congr_right`, `and_congr`, `funext`.
-/

namespace Contraction
namespace Matchings

open TranscendentalSyntax FiniteUnification

universe u v
variable {ι : Type u} {Symbol : Type v}

/-! ## Parts and joins -/

/-- **A part of a chain**: an interaction with an optional entry and an optional exit, the
occurrences linked to the parts before and after it. -/
structure Part (ι : Type u) where
  /-- The interaction. -/
  body : TranscendentalSyntax.Interaction ι
  /-- The occurrence linked to the part before it, if any. -/
  entry : Option Occurrence
  /-- The occurrence linked to the part after it, if any. -/
  exit : Option Occurrence

namespace Part

/-- A link moved past `k` instances: both its ends move `k` instances on. -/
def shiftLink (k : Nat) (l : Link) : Link :=
  (l.1.relabel (k + ·), l.2.relabel (k + ·))

/-- The link from the exit `e` of a part with `k` instances to the entry `f` of the part after
it, moved past those instances, when both are given. -/
def joinLinks (k : Nat) : Option Occurrence → Option Occurrence → List Link
  | some e, some f => [(e, f.relabel (k + ·))]
  | _, _ => []

/-- **Two parts in a row**: the instances of `p` and then those of `q`; the links of `p`, those of
`q` moved past the instances of `p`, and the link from the exit of `p` to the entry of `q` when
both are given. The entry is that of `p`, and the exit that of `q`, moved. -/
def join (p q : Part ι) : Part ι where
  body :=
    { instances := p.body.instances ++ q.body.instances
      links := p.body.links ++ (q.body.links.map (shiftLink p.body.instances.length) ++
        joinLinks p.body.instances.length p.exit q.entry) }
  entry := p.entry
  exit := q.exit.map fun e => e.relabel (p.body.instances.length + ·)

/-- The instances of a join: those of the first part, then those of the second. -/
@[simp] theorem join_instances (p q : Part ι) :
    (p.join q).body.instances = p.body.instances ++ q.body.instances := rfl

/-- The links of a join: those of the first part, those of the second moved, and the link between
them. -/
theorem join_links (p q : Part ι) :
    (p.join q).body.links = p.body.links ++ (q.body.links.map (shiftLink p.body.instances.length) ++
      joinLinks p.body.instances.length p.exit q.entry) := rfl

/-- The entry of a join is that of its first part. -/
@[simp] theorem join_entry (p q : Part ι) : (p.join q).entry = p.entry := rfl

/-- The exit of a join is that of its second part, moved. -/
@[simp] theorem join_exit (p q : Part ι) :
    (p.join q).exit = q.exit.map fun e => e.relabel (p.body.instances.length + ·) := rfl

/-- The link between two parts joins the exit of the first to the entry of the second, moved. -/
theorem mem_joinLinks {k : Nat} {e f : Option Occurrence} {l : Link} :
    l ∈ joinLinks k e f ↔ ∃ e' ∈ e, ∃ f' ∈ f, l = (e', f'.relabel (k + ·)) := by
  cases e <;> cases f <;> simp [joinLinks]

/-- No link joins a part with no exit to the part after it. -/
theorem joinLinks_none_left (k : Nat) (f : Option Occurrence) : joinLinks k none f = [] := rfl

/-- No link joins a part to a part after it with no entry. -/
theorem joinLinks_none_right (k : Nat) (e : Option Occurrence) : joinLinks k e none = [] := by
  cases e <;> rfl

/-- Moving occurrences past `k` instances is injective. -/
theorem relabel_add_injective (k : Nat) :
    Function.Injective fun o : Occurrence => o.relabel (k + ·) := by
  intro o o' h
  obtain ⟨n, i⟩ := o
  obtain ⟨n', i'⟩ := o'
  simp only [Occurrence.relabel, Occurrence.mk.injEq] at h ⊢
  exact ⟨by omega, h.2⟩

variable {P : ι → Clause Symbol}

/-- An occurrence of the first part of a join holds the item it holds in that part. -/
theorem item_join_of_lt {p q : Part ι} {o : Occurrence} (h : o.inst < p.body.instances.length) :
    (p.join q).body.item P o = p.body.item P o := by
  simp only [Interaction.item, join_instances, List.getElem?_append_left h]

/-- An occurrence of the second part of a join, moved past the first, holds the item it holds in
the second part. -/
theorem item_join_shift (p q : Part ι) (o : Occurrence) :
    (p.join q).body.item P (o.relabel (p.body.instances.length + ·)) = q.body.item P o := by
  have h : (p.body.instances ++ q.body.instances)[p.body.instances.length + o.inst]? =
      q.body.instances[o.inst]? := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  simp only [Interaction.item, join_instances, Occurrence.relabel_inst, Occurrence.relabel_pos, h]

/-- An occurrence of the first part of a join holds the literal it holds in that part. -/
theorem literal_join_of_lt {p q : Part ι} {o : Occurrence}
    (h : o.inst < p.body.instances.length) :
    (p.join q).body.literal P o = p.body.literal P o := by
  simp only [Interaction.literal, item_join_of_lt h]

/-- An occurrence of the second part of a join, moved past the first, holds the literal it holds
in the second part. -/
theorem literal_join_shift (p q : Part ι) (o : Occurrence) :
    (p.join q).body.literal P (o.relabel (p.body.instances.length + ·)) =
      q.body.literal P o := by
  simp only [Interaction.literal, item_join_shift]

/-- The argument at an occurrence of the first part of a join is its argument in that part. -/
theorem argument_join_of_lt {p q : Part ι} {o : Occurrence}
    (h : o.inst < p.body.instances.length) :
    (p.join q).body.argument P o = p.body.argument P o := by
  simp only [Interaction.argument, literal_join_of_lt h]

/-- The argument at an occurrence of the second part of a join, moved past the first, is its
argument in the second part with the variables of instance `i` renamed to those of instance
`k + i`. -/
theorem argument_join_shift (p q : Part ι) (o : Occurrence) :
    (p.join q).body.argument P (o.relabel (p.body.instances.length + ·)) =
      (q.body.argument P o).map (Term.rename (renameSlots (p.body.instances.length + ·))) := by
  simp only [Interaction.argument, literal_join_shift, Option.map_map, Occurrence.relabel_inst]
  congr 1
  funext a
  simp only [Function.comp_apply, Term.rename, Term.subst_comp, Term.subst_var, renameSlots_slot]

/-! ## Values at the ends -/

/-- **The links and the ends of a part lie at its instances.** The parts of the setting of
Proposition 7.18 have this (`RepeatSetting.inRange`, `Width/RepeatingContexts.lean`). It keeps the
links of the first part of a join off the instances of the second. -/
def InRange (p : Part ι) : Prop :=
  (∀ o ∈ p.body.endpoints, o.inst < p.body.instances.length) ∧
    (∀ e ∈ p.entry, e.inst < p.body.instances.length) ∧
      ∀ e ∈ p.exit, e.inst < p.body.instances.length

/-- **The value of an end** under `ρ`: the argument at the end, with `ρ` applied, is `x`. An end
that is not given, or that holds no literal, puts no condition. -/
def EndValue (P : ι → Clause Symbol) (Γ : TranscendentalSyntax.Interaction ι)
    (o : Option Occurrence) (ρ : Nat → Term Symbol) (x : Term Symbol) : Prop :=
  ∀ e ∈ o, ∀ s, Γ.argument P e = some s → s.subst ρ = x

/-- **The values of a part at its ends**: `x` and `z` are the values at the entry and at the exit
of `p` under one unifier of its equations. -/
def Values (P : ι → Clause Symbol) (p : Part ι) (x z : Term Symbol) : Prop :=
  ∃ ρ, Solves (p.body.equations P) ρ ∧ EndValue P p.body p.entry ρ x ∧
    EndValue P p.body p.exit ρ z

/-- **Two substitutions side by side**: the variables of the first `k` instances take their values
under `ρ₁`, and the variables of instance `k + i` those of instance `i` under `ρ₂`. -/
def glue (k : Nat) (ρ₁ ρ₂ : Nat → Term Symbol) (v : Nat) : Term Symbol :=
  match unslot v with
  | some (n, x) => if n < k then ρ₁ v else ρ₂ (slot (n - k) x)
  | none => ρ₁ v

/-- Under `glue k ρ₁ ρ₂`, the variables of an instance `n < k` take their values under `ρ₁`. -/
theorem glue_slot_of_lt {k n : Nat} (ρ₁ ρ₂ : Nat → Term Symbol) (x : Nat) (h : n < k) :
    glue k ρ₁ ρ₂ (slot n x) = ρ₁ (slot n x) := by
  simp [glue, h]

/-- Under `glue k ρ₁ ρ₂`, the variables of instance `k + i` take the values of those of instance
`i` under `ρ₂`. -/
theorem glue_renameSlots (k : Nat) (ρ₁ ρ₂ : Nat → Term Symbol) (i x : Nat) :
    glue k ρ₁ ρ₂ (renameSlots (k + ·) (slot i x)) = ρ₂ (slot i x) := by
  have h : ¬ k + i < k := by omega
  simp [glue, h]

/-- The value under `glue k ρ₁ ρ₂` of an argument of an interaction with `k` instances is its value
under `ρ₁`. -/
theorem subst_glue_left {Γ : TranscendentalSyntax.Interaction ι} {o : Occurrence}
    {s : Term Symbol} (hs : Γ.argument P o = some s) (ρ₁ ρ₂ : Nat → Term Symbol) :
    s.subst (glue Γ.instances.length ρ₁ ρ₂) = s.subst ρ₁ := by
  obtain ⟨a, ha, rfl⟩ := Interaction.argument_eq_some.mp hs
  have h := Interaction.inst_lt_of_literal_eq_some ha
  rw [Term.subst_rename, Term.subst_rename]
  congr 1
  funext x
  exact glue_slot_of_lt ρ₁ ρ₂ x h

/-- The value of an argument under the values that `glue k ρ₁ ρ₂` gives the instances after the
first `k` is its value under `ρ₂`. -/
theorem subst_glue_right {Γ : TranscendentalSyntax.Interaction ι} {o : Occurrence}
    {s : Term Symbol} (hs : Γ.argument P o = some s) (k : Nat) (ρ₁ ρ₂ : Nat → Term Symbol) :
    s.subst (fun v => glue k ρ₁ ρ₂ (renameSlots (k + ·) v)) = s.subst ρ₂ := by
  obtain ⟨a, -, rfl⟩ := Interaction.argument_eq_some.mp hs
  rw [Term.subst_rename, Term.subst_rename]
  congr 1
  funext x
  exact glue_renameSlots k ρ₁ ρ₂ o.inst x

/-- Substitutions that agree on the arguments of an interaction solve its equations together. -/
theorem solves_congr {Γ : TranscendentalSyntax.Interaction ι} {ρ ρ' : Nat → Term Symbol}
    (h : ∀ o s, Γ.argument P o = some s → s.subst ρ = s.subst ρ') :
    Solves (Γ.equations P) ρ ↔ Solves (Γ.equations P) ρ' := by
  simp only [Interaction.solves_equations_iff]
  refine forall₂_congr fun l _ => forall₂_congr fun s t => ?_
  exact imp_congr_right fun hs => imp_congr_right fun ht => by rw [h _ _ hs, h _ _ ht]

/-- Substitutions that agree on the arguments of an interaction give its ends the same values. -/
theorem endValue_congr {Γ : TranscendentalSyntax.Interaction ι} {o : Option Occurrence}
    {ρ ρ' : Nat → Term Symbol} (h : ∀ o s, Γ.argument P o = some s → s.subst ρ = s.subst ρ')
    {x : Term Symbol} : EndValue P Γ o ρ x ↔ EndValue P Γ o ρ' x :=
  forall₂_congr fun _ _ => forall_congr' fun _ => imp_congr_right fun hs => by rw [h _ _ hs]

/-- **A common value of two ends**: if the arguments at the two ends take one value, under `ρ₁`
and under `ρ₂`, the ends have a common value. -/
theorem exists_endValue {Γ Δ : TranscendentalSyntax.Interaction ι} {e f : Option Occurrence}
    {ρ₁ ρ₂ : Nat → Term Symbol}
    (h : ∀ e' ∈ e, ∀ f' ∈ f, ∀ s t, Γ.argument P e' = some s → Δ.argument P f' = some t →
      s.subst ρ₁ = t.subst ρ₂) :
    ∃ y, EndValue P Γ e ρ₁ y ∧ EndValue P Δ f ρ₂ y := by
  by_cases hl : ∃ e' ∈ e, ∃ s, Γ.argument P e' = some s
  · obtain ⟨e', he', s, hs⟩ := hl
    refine ⟨s.subst ρ₁, fun e'' he'' s' hs' => ?_,
      fun f' hf' t ht => (h e' he' f' hf' s t hs ht).symm⟩
    cases Option.some.inj ((Option.mem_def.mp he'').symm.trans (Option.mem_def.mp he'))
    cases Option.some.inj (hs'.symm.trans hs)
    rfl
  · have hl' : ∀ y, EndValue P Γ e ρ₁ y := fun y e' he' s hs => absurd ⟨e', he', s, hs⟩ hl
    by_cases hr : ∃ f' ∈ f, ∃ t, Δ.argument P f' = some t
    · obtain ⟨f', hf', t, ht⟩ := hr
      refine ⟨t.subst ρ₂, hl' _, fun f'' hf'' t' ht' => ?_⟩
      cases Option.some.inj ((Option.mem_def.mp hf'').symm.trans (Option.mem_def.mp hf'))
      cases Option.some.inj (ht'.symm.trans ht)
      rfl
    · exact ⟨.var 0, hl' _, fun f' hf' t ht => absurd ⟨f', hf', t, ht⟩ hr⟩

/-- **The equations of a join**: a substitution solves them exactly when it solves those of the
first part, its values at the variables of instance `k + i` solve those of the second part as the
values of instance `i`, and the arguments at the two ends of the link between the parts take one
value. -/
theorem solves_join_iff {p q : Part ι} (hp : p.InRange) {ρ : Nat → Term Symbol} :
    Solves ((p.join q).body.equations P) ρ ↔
      Solves (p.body.equations P) ρ ∧
        Solves (q.body.equations P) (fun v => ρ (renameSlots (p.body.instances.length + ·) v)) ∧
          ∀ e ∈ p.exit, ∀ f ∈ q.entry, ∀ s t, p.body.argument P e = some s →
            q.body.argument P f = some t →
              s.subst ρ = t.subst (fun v => ρ (renameSlots (p.body.instances.length + ·) v)) := by
  simp only [Interaction.solves_equations_iff, join_links, List.forall_mem_append,
    List.forall_mem_map]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall₂_congr fun l hl => ?_
    rw [argument_join_of_lt (hp.1 _ (Interaction.mem_endpoints.mpr ⟨l, hl, Or.inl rfl⟩)),
      argument_join_of_lt (hp.1 _ (Interaction.mem_endpoints.mpr ⟨l, hl, Or.inr rfl⟩))]
  · refine forall₂_congr fun l _ => ?_
    simp only [shiftLink, argument_join_shift]
    constructor
    · intro h s t hs ht
      have := h _ _ (by rw [hs]; rfl) (by rw [ht]; rfl)
      rwa [Term.subst_rename, Term.subst_rename] at this
    · intro h s t hs ht
      obtain ⟨s₀, hs₀, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨t₀, ht₀, rfl⟩ := Option.map_eq_some_iff.mp ht
      rw [Term.subst_rename, Term.subst_rename]
      exact h s₀ t₀ hs₀ ht₀
  · constructor
    · intro h e he f hf s t hs ht
      have := h _ (mem_joinLinks.mpr ⟨e, he, f, hf, rfl⟩) s (t.rename _)
        (by rw [argument_join_of_lt (hp.2.2 e he), hs])
        (by rw [argument_join_shift, ht]; rfl)
      rwa [Term.subst_rename] at this
    · intro h l hl s t hs ht
      obtain ⟨e, he, f, hf, rfl⟩ := mem_joinLinks.mp hl
      rw [argument_join_of_lt (hp.2.2 e he)] at hs
      rw [argument_join_shift] at ht
      obtain ⟨t₀, ht₀, rfl⟩ := Option.map_eq_some_iff.mp ht
      rw [Term.subst_rename]
      exact h e he f hf s t₀ hs ht₀

/-- The values at the entry of a join are those at the entry of its first part. -/
theorem endValue_join_entry {p q : Part ι} (hp : p.InRange) {ρ : Nat → Term Symbol}
    {x : Term Symbol} :
    EndValue P (p.join q).body (p.join q).entry ρ x ↔ EndValue P p.body p.entry ρ x := by
  rw [join_entry]
  refine forall₂_congr fun e he => ?_
  rw [argument_join_of_lt (hp.2.1 e he)]

/-- The values at the exit of a join are those at the exit of its second part, under the values
that the substitution gives the instances of the second part. -/
theorem endValue_join_exit {p q : Part ι} {ρ : Nat → Term Symbol} {z : Term Symbol} :
    EndValue P (p.join q).body (p.join q).exit ρ z ↔
      EndValue P q.body q.exit (fun v => ρ (renameSlots (p.body.instances.length + ·) v)) z := by
  rw [join_exit]
  constructor
  · intro h e he s hs
    have := h _ (Option.mem_def.mpr (by rw [Option.mem_def.mp he]; rfl)) (s.rename _)
      (by rw [argument_join_shift, hs]; rfl)
    rwa [Term.subst_rename] at this
  · intro h e' he' s hs
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp he')
    rw [argument_join_shift] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := Option.map_eq_some_iff.mp hs
    rw [Term.subst_rename]
    exact h e he s₀ hs₀

/-- **Unifiers of two parts glue into one of their join** (`glue`): when the value at the exit of
`p` under `ρ₁` is that at the entry of `q` under `ρ₂`, the glued substitution solves the equations
of the join, has the values of the parts at its ends, and gives each argument of each part its
value under the unifier of that part. -/
theorem exists_unifier_join {p q : Part ι} (hp : p.InRange) {ρ₁ ρ₂ : Nat → Term Symbol}
    {x y z : Term Symbol} (h₁ : Solves (p.body.equations P) ρ₁)
    (hx : EndValue P p.body p.entry ρ₁ x) (hy₁ : EndValue P p.body p.exit ρ₁ y)
    (h₂ : Solves (q.body.equations P) ρ₂) (hy₂ : EndValue P q.body q.entry ρ₂ y)
    (hz : EndValue P q.body q.exit ρ₂ z) :
    ∃ σ, Solves ((p.join q).body.equations P) σ ∧
      EndValue P (p.join q).body (p.join q).entry σ x ∧
        EndValue P (p.join q).body (p.join q).exit σ z ∧
          (∀ o s, p.body.argument P o = some s → s.subst σ = s.subst ρ₁) ∧
            ∀ o s, q.body.argument P o = some s →
              s.subst (fun v => σ (renameSlots (p.body.instances.length + ·) v)) =
                s.subst ρ₂ := by
  have e₁ : ∀ o s, p.body.argument P o = some s →
      s.subst (glue p.body.instances.length ρ₁ ρ₂) = s.subst ρ₁ :=
    fun _ _ hs => subst_glue_left hs ρ₁ ρ₂
  have e₂ : ∀ o s, q.body.argument P o = some s →
      s.subst (fun v => glue p.body.instances.length ρ₁ ρ₂
        (renameSlots (p.body.instances.length + ·) v)) = s.subst ρ₂ :=
    fun _ _ hs => subst_glue_right hs _ ρ₁ ρ₂
  refine ⟨glue p.body.instances.length ρ₁ ρ₂, (solves_join_iff hp).mpr
    ⟨(solves_congr e₁).mpr h₁, (solves_congr e₂).mpr h₂, fun e he f hf s t hs ht => ?_⟩,
    (endValue_join_entry hp).mpr ((endValue_congr e₁).mpr hx),
    endValue_join_exit.mpr ((endValue_congr e₂).mpr hz), e₁, e₂⟩
  rw [e₁ _ _ hs, e₂ _ _ ht, hy₁ e he s hs, hy₂ f hf t ht]

/-- **The values of a join**: `p.join q` has the values `x` and `z` exactly when `p` has the
values `x` and `y`, and `q` the values `y` and `z`, for some `y`. A unifier of the join gives one
to each part; unifiers of the parts glue into one (`exists_unifier_join`). -/
theorem values_join {p q : Part ι} (hp : p.InRange) {x z : Term Symbol} :
    Values P (p.join q) x z ↔ ∃ y, Values P p x y ∧ Values P q y z := by
  constructor
  · rintro ⟨ρ, hρ, hx, hz⟩
    obtain ⟨h₁, h₂, h₃⟩ := (solves_join_iff hp).mp hρ
    obtain ⟨y, hy₁, hy₂⟩ := exists_endValue h₃
    exact ⟨y, ⟨ρ, h₁, (endValue_join_entry hp).mp hx, hy₁⟩,
      ⟨_, h₂, hy₂, endValue_join_exit.mp hz⟩⟩
  · rintro ⟨y, ⟨ρ₁, h₁, hx, hy₁⟩, ρ₂, h₂, hy₂, hz⟩
    obtain ⟨σ, hσ, hx', hz', -⟩ := exists_unifier_join hp h₁ hx hy₁ h₂ hy₂ hz
    exact ⟨σ, hσ, hx', hz'⟩

/-- **A join of parts whose links and ends lie at their instances** has its links and ends at its
instances. -/
theorem inRange_join {p q : Part ι} (hp : p.InRange) (hq : q.InRange) : (p.join q).InRange := by
  have hlt : ∀ i, i < p.body.instances.length → i < (p.join q).body.instances.length := by
    intro i hi
    simp only [join_instances, List.length_append]
    omega
  have hadd : ∀ i, i < q.body.instances.length →
      p.body.instances.length + i < (p.join q).body.instances.length := by
    intro i hi
    simp only [join_instances, List.length_append]
    omega
  refine ⟨fun o ho => ?_, fun e he => hlt _ (hp.2.1 e he), fun e' he' => ?_⟩
  · obtain ⟨l, hl, ho⟩ := Interaction.mem_endpoints.mp ho
    rw [join_links, List.mem_append, List.mem_append, List.mem_map] at hl
    rcases hl with hl | ⟨l₀, hl₀, rfl⟩ | hl
    · exact hlt _ (hp.1 _ (Interaction.mem_endpoints.mpr ⟨l, hl, ho⟩))
    · rcases ho with rfl | rfl
      · exact hadd _ (hq.1 _ (Interaction.mem_endpoints.mpr ⟨l₀, hl₀, Or.inl rfl⟩))
      · exact hadd _ (hq.1 _ (Interaction.mem_endpoints.mpr ⟨l₀, hl₀, Or.inr rfl⟩))
    · obtain ⟨e, he, f, hf, rfl⟩ := mem_joinLinks.mp hl
      rcases ho with rfl | rfl
      · exact hlt _ (hp.2.2 _ he)
      · exact hadd _ (hq.2.1 _ hf)
  · rw [join_exit] at he'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_def.mp he')
    exact hadd _ (hq.2.2 e he)

/-! ## Chains -/

/-- **A chain**: the part `a`, followed by `n` copies of the part `c`, each joined to the one
before it. -/
def chain (a c : Part ι) : Nat → Part ι
  | 0 => a
  | n + 1 => (chain a c n).join c

/-- **The values at the ends of `n` copies of a part in a row**: there are values `x = y₀, …,
y_n = z` such that `c` has the values `y_{i-1}` and `y_i` for each `i ≥ 1`. -/
def copyValues (P : ι → Clause Symbol) (c : Part ι) : Nat → Term Symbol → Term Symbol → Prop
  | 0, x, z => x = z
  | n + 1, x, z => ∃ y, Values P c x y ∧ copyValues P c n y z

/-- The values of `n + 1` copies are those of `n` copies followed by those of one more. -/
theorem copyValues_succ' {c : Part ι} {n : Nat} {x z : Term Symbol} :
    copyValues P c (n + 1) x z ↔ ∃ y, copyValues P c n x y ∧ Values P c y z := by
  induction n generalizing x with
  | zero => simp [copyValues]
  | succ n ih =>
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨w, hw, hwz⟩ := ih.mp h
      exact ⟨w, ⟨y, hy, hw⟩, hwz⟩
    · rintro ⟨w, ⟨y, hy, hw⟩, hwz⟩
      exact ⟨y, hy, ih.mpr ⟨w, hw, hwz⟩⟩

/-- The links and ends of a chain lie at its instances when those of its parts do. -/
theorem inRange_chain {a c : Part ι} (ha : a.InRange) (hc : c.InRange) :
    ∀ n, (chain a c n).InRange
  | 0 => ha
  | n + 1 => inRange_join (inRange_chain ha hc n) hc

/-- **The values of a chain** are those of its first part followed by those of `n` copies. -/
theorem values_chain {a c : Part ι} (ha : a.InRange) (hc : c.InRange) (n : Nat)
    {w z : Term Symbol} :
    Values P (chain a c n) w z ↔ ∃ x, Values P a w x ∧ copyValues P c n x z := by
  induction n generalizing z with
  | zero => simp [chain, copyValues]
  | succ n ih =>
    rw [chain, values_join (inRange_chain ha hc n)]
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨x, hx, hxy⟩ := ih.mp hy
      exact ⟨x, hx, copyValues_succ'.mpr ⟨y, hxy, hyz⟩⟩
    · rintro ⟨x, hx, h⟩
      obtain ⟨y, hxy, hyz⟩ := copyValues_succ'.mp h
      exact ⟨y, ih.mpr ⟨x, hx, hxy⟩, hyz⟩

/-- The entry of a chain is that of its first part. -/
theorem chain_entry (a c : Part ι) : ∀ n, (chain a c n).entry = a.entry
  | 0 => rfl
  | n + 1 => chain_entry a c n

/-- **The values of an interaction at one end**: `x` is the value at `o` under a unifier of its
equations. -/
def ValuesAt (P : ι → Clause Symbol) (Γ : TranscendentalSyntax.Interaction ι)
    (o : Option Occurrence) (x : Term Symbol) : Prop :=
  ∃ ρ, Solves (Γ.equations P) ρ ∧ EndValue P Γ o ρ x

/-- A part with no entry has the values of its exit, whatever is asked at the entry. -/
theorem values_entry_none {Γ : TranscendentalSyntax.Interaction ι} {o : Option Occurrence}
    {w x : Term Symbol} : Values P ⟨Γ, none, o⟩ w x ↔ ValuesAt P Γ o x :=
  ⟨fun ⟨ρ, hρ, _, hx⟩ => ⟨ρ, hρ, hx⟩, fun ⟨ρ, hρ, hx⟩ => ⟨ρ, hρ, (fun _ he => nomatch he), hx⟩⟩

/-- A part with no exit has the values of its entry, whatever is asked at the exit. -/
theorem values_exit_none {Γ : TranscendentalSyntax.Interaction ι} {o : Option Occurrence}
    {x z : Term Symbol} : Values P ⟨Γ, o, none⟩ x z ↔ ValuesAt P Γ o x :=
  ⟨fun ⟨ρ, hρ, hx, _⟩ => ⟨ρ, hρ, hx⟩, fun ⟨ρ, hρ, hx⟩ => ⟨ρ, hρ, hx, fun _ he => nomatch he⟩⟩

/-- The occurrences on the links of a join: those of the first part, those of the second moved,
and the two ends of the link between them. -/
theorem endpoints_join (p q : Part ι) :
    (p.join q).body.endpoints = p.body.endpoints ++
      (q.body.endpoints.map (fun o => o.relabel (p.body.instances.length + ·)) ++
        (joinLinks p.body.instances.length p.exit q.entry).flatMap fun l => [l.1, l.2]) := by
  simp only [Interaction.endpoints, join_links, List.flatMap_append, List.flatMap_map,
    List.map_flatMap, List.map_cons, List.map_nil, shiftLink]

end Part

end Matchings
end Contraction
