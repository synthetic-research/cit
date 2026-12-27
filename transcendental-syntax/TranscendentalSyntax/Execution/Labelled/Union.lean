import TranscendentalSyntax.Execution.Labelled.Programmes
import TranscendentalSyntax.Execution.Reindexing
import TranscendentalSyntax.Execution.Invariance

/-!
# Union with disjoint private symbols

This module proves that two modules whose private symbols stay inside them can be hidden
separately: the execution of their union, as a programme, is the union of their executions
(`Programme.ofModule_union`).

* **An interaction lies in one module.** Each link of an admissible interaction over the union,
  on the union of the private symbols, joins two literals with a private symbol, and the
  symbols private to one module occur in no literal of the other; so the link joins two
  instances of one module, and a connected interaction has all its instances in one module.
  Its acceptance over the union is its acceptance over that module, since the other module
  holds no partner for a private literal.
* **A bijection of classes.** `Programme.unionClass` sends a class of either module to the
  class of the union it gives. It is injective (`Programme.unionClass_injective`): an
  isomorphism keeps the clause of each instance, so it relates two interactions of the same
  module, and it is then an isomorphism over that module. It is surjective
  (`Programme.unionClass_surjective`), because each accepted interaction lies in one
  module.
* **Residuals and requirements.** The labelled clause of each class is a variant of the
  labelled clause of its image (`Programme.ofModule_union_clauses`), so the two have the same
  labels, and the requirements are equal (`Programme.ofModule_union_requirement`).

* **Reindexing.** Along a bijection of indices, the classes of the reindexed programme and of the
  programme are in bijection, with the same resolvents (`Programme.countsAgree_reindex`).

The conclusion is stated with `Programme.Isomorphic`: a bijection of the indices carrying
each labelled clause to a variant, with equal requirements.

Source: the paper's Proposition `prop:union` (Section 5), which the paper proves by hand; its
appendix of Lean declarations has no item for it. The bijection along a reindexing serves the
congruence for union of the paper's Theorem `thm:algebra`, item (ii) (F47), in
`Staging/Labelled/Algebra.lean`.

Deviations from the paper's statement:
* The paper assumes that the private symbols `P₁` and `P₂` are disjoint, that no symbol of `P₂`
  occurs in `Ψ₁`, and none of `P₁` in `Ψ₂`. Only the last two are assumed here, read on the
  symbols of literals (`h₁` and `h₂`); together they give disjointness on every symbol that
  occurs in a literal of the union.
* The paper's equality is read as `Programme.Isomorphic`, which is finer than the paper's
  `≈` (Definition `def:ctx-equiv`, item 3): the labels are kept rather than renamed, and the
  requirements are equal, where the paper compares obligations up to inert literals.
-/

namespace TranscendentalSyntax

universe u v

variable {Symbol : Type v}

/-! ## Interactions along a map of indices -/

namespace Interaction

variable {ι κ : Type u} {f : ι → κ} {δ δ' : Interaction ι}

private theorem length_reindex : (δ.reindex f).instances.length = δ.instances.length :=
  List.length_map _

private theorem getElem?_reindex (n : Nat) :
    (δ.reindex f).instances[n]? = δ.instances[n]?.map f :=
  List.getElem?_map

/-- Along an injective map of indices, reindexing reflects isomorphisms. -/
private def Iso.ofReindex (hf : Function.Injective f) (e : Iso (δ.reindex f) (δ'.reindex f)) :
    Iso δ δ' where
  toFun := e.toFun
  invFun := e.invFun
  toFun_lt n hn := by simpa using e.toFun_lt n (by simpa using hn)
  invFun_lt m hm := by simpa using e.invFun_lt m (by simpa using hm)
  left_inv n hn := e.left_inv n (by simpa using hn)
  right_inv m hm := e.right_inv m (by simpa using hm)
  label n hn := by
    have h := e.label n (by simpa using hn)
    rw [getElem?_reindex, getElem?_reindex] at h
    cases h1 : δ'.instances[e.toFun n]? <;> cases h2 : δ.instances[n]? <;>
      simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h ⊢
    exact hf h
  links_fwd := e.links_fwd
  links_bwd := e.links_bwd

end Interaction

/-! ## Acceptance along a map of indices -/

namespace Interaction

variable {ι κ : Type u} {f : ι → κ} {δ : Interaction ι} {P : κ → Clause Symbol}

private theorem literal_mem {Q : ι → Clause Symbol} {o : Occurrence} {a : Literal Symbol}
    (h : δ.literal Q o = some a) :
    ∃ i, δ.instances[o.inst]? = some i ∧ Item.literal a ∈ Q i := by
  obtain ⟨x, hx, hxa⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i, hi, hk⟩ := item_eq_some.mp hx
  cases x with
  | term t => cases hxa
  | literal b =>
      cases hxa
      exact ⟨i, hi, List.mem_of_getElem? hk⟩

/-- Changing the selected symbols on the literals an interaction holds does not change its
admissibility. -/
private theorem admissible_congr {Q : ι → Clause Symbol} {A B : Symbol → Prop}
    (h : ∀ o a, δ.literal Q o = some a → (A a.symbol ↔ B a.symbol)) :
    δ.Admissible Q A ↔ δ.Admissible Q B := by
  constructor
  · intro hδ
    refine ⟨hδ.nonempty, fun l hl => ?_, hδ.disjoint, hδ.connected⟩
    obtain ⟨a, b, ha, hb, hA, hab⟩ := hδ.complementary l hl
    exact ⟨a, b, ha, hb, (h _ _ ha).mp hA, hab⟩
  · intro hδ
    refine ⟨hδ.nonempty, fun l hl => ?_, hδ.disjoint, hδ.connected⟩
    obtain ⟨a, b, ha, hb, hB, hab⟩ := hδ.complementary l hl
    exact ⟨a, b, ha, hb, (h _ _ ha).mpr hB, hab⟩

/-- **Acceptance along a map of indices.** Suppose that on the literals of the clauses
`P (f i)` the selections `A` and `B` agree, and that every literal of `P` with the symbol of
a selected literal of a clause `P (f i)` lies in a clause `P (f i')`. Then an interaction is
accepted over `P (f ·)` on `B` with structural maximality exactly when its reindexing is
accepted over `P` on `A`. -/
private theorem accepted_reindex {A B : Symbol → Prop}
    (hAB : ∀ i a, Item.literal a ∈ P (f i) → (A a.symbol ↔ B a.symbol))
    (hpart : ∀ i a k b, Item.literal a ∈ P (f i) → B a.symbol → Item.literal b ∈ P k →
      b.symbol = a.symbol → ∃ i', k = f i') :
    (δ.reindex f).Accepted P A .maximal ↔ δ.Accepted (fun i => P (f i)) B .maximal := by
  have hsel : ∀ o a, δ.literal (fun i => P (f i)) o = some a → (A a.symbol ↔ B a.symbol) :=
    fun o a ha => by
      obtain ⟨i, -, hi⟩ := literal_mem ha
      exact hAB i a hi
  have hreq : ∀ o a, δ.literal (fun i => P (f i)) o = some a →
      (Completion.maximal.Requires P A a ↔
        Completion.maximal.Requires (fun i => P (f i)) B a) := by
    intro o a ha
    obtain ⟨i, -, hi⟩ := literal_mem ha
    simp only [Completion.Requires, HasPartner]
    constructor
    · rintro ⟨hA, k, n, b, hb, hab⟩
      have hB := (hAB i a hi).mp hA
      obtain ⟨i', rfl⟩ := hpart i a k b hi hB (List.mem_of_getElem? hb) hab.2.1.symm
      exact ⟨hB, i', n, b, hb, hab⟩
    · rintro ⟨hB, k, n, b, hb, hab⟩
      exact ⟨(hAB i a hi).mpr hB, f k, n, b, hb, hab⟩
  have hadm := admissible_reindex_iff (P := fun i => P (f i)) (Q := P) (e := f) (fun _ => rfl) A δ
  have hsol := solvable_reindex_iff (P := fun i => P (f i)) (Q := P) (e := f) (fun _ => rfl) δ
  have hlit := literal_reindex (P := fun i => P (f i)) (Q := P) (e := f) (fun _ => rfl) δ
  constructor
  · intro h
    refine ⟨(admissible_congr hsel).mp (hadm.mp h.admissible), hsol.mp h.solvable,
      fun o a ha hr => ?_⟩
    exact h.complete o a (by rw [hlit]; exact ha) ((hreq o a ha).mpr hr)
  · intro h
    refine ⟨hadm.mpr ((admissible_congr hsel).mpr h.admissible), hsol.mpr h.solvable,
      fun o a ha hr => ?_⟩
    rw [hlit] at ha
    exact h.complete o a ha ((hreq o a ha).mp hr)

end Interaction

namespace Programme

variable {ι κ : Type u}

/-- The programme over the indices `ι` that reads the clauses of `X` along `f`, with the same
requirement. -/
def reindex (X : Programme κ Symbol) (f : ι → κ) : Programme ι Symbol where
  clauses i := X.clauses (f i)
  requirement := X.requirement
  closedUnderRenaming := X.closedUnderRenaming
  representationInvariant i := X.representationInvariant (f i)

/-- Reindexing keeps the requirement. -/
theorem requirement_reindex {X : Programme κ Symbol} {f : ι → κ} {a : Literal Symbol} :
    (X.reindex f).requirement a ↔ X.requirement a :=
  Iff.rfl

/-- The labelled item at an occurrence of a reindexed interaction is the one at that occurrence
over the reindexed programme. -/
theorem labelledAt_reindex (X : Programme κ Symbol) (f : ι → κ) (δ : Interaction ι)
    (o : Occurrence) : X.labelledAt (δ.reindex f) o = (X.reindex f).labelledAt δ o := by
  unfold labelledAt
  rw [Interaction.getElem?_reindex]
  cases δ.instances[o.inst]? <;> rfl

/-- The residual of a reindexed interaction is the residual over the reindexed programme. -/
theorem residual_reindex [DecidableEq Symbol] (X : Programme κ Symbol) (f : ι → κ)
    (δ : Interaction ι) : X.residual (δ.reindex f) = (X.reindex f).residual δ := by
  unfold residual residualWith
  rw [Interaction.unifier_reindex (P := (X.reindex f).values) (Q := X.values) (fun _ => rfl) δ,
    Interaction.unlinked_reindex (P := (X.reindex f).values) (Q := X.values) (fun _ => rfl) δ]
  congr 1
  funext o
  rw [labelledAt_reindex]

/-- A reindexed embedding has the residuals of the embedding of the reindexed plain programme,
since residuals read only the labelled clauses. The two programmes may differ in their
requirements when `f` is not onto. -/
theorem residual_embed_reindex [DecidableEq Symbol] (P : κ → Clause Symbol) (f : ι → κ)
    (δ : Interaction ι) : ((embed P).reindex f).residual δ = (embed fun i => P (f i)).residual δ :=
  residual_congr rfl δ

end Programme

/-! ## Classes along a bijection of indices -/

namespace Programme

variable {ι κ : Type u} {X : Programme κ Symbol} {f : ι → κ} {g : κ → ι}

/-- Along a map of indices, an interaction is accepted over the reindexed programme exactly when
its reindexing is accepted over the programme, since reindexing keeps the requirement. -/
theorem accepted_reindex_iff {A : Symbol → Prop} {δ : Interaction ι} :
    (X.reindex f).Accepted A δ ↔ X.Accepted A (δ.reindex f) := by
  have hlink : ∀ a, (X.reindex f).Required A a ↔ X.Required A a := fun _ => Iff.rfl
  have hadm := Interaction.admissible_reindex_iff (P := (X.reindex f).values) (Q := X.values)
    (e := f) (fun _ => rfl) A δ
  have hsol := Interaction.solvable_reindex_iff (P := (X.reindex f).values) (Q := X.values)
    (e := f) (fun _ => rfl) δ
  have hlab := Interaction.literal_reindex (P := (X.reindex f).labels) (Q := X.labels) (e := f)
    (fun _ => rfl) δ
  constructor
  · intro h
    refine ⟨hadm.mpr h.admissible, hsol.mpr h.solvable, fun o a ha hl => ?_⟩
    rw [hlab] at ha
    exact h.complete o a ha ((hlink a).mpr hl)
  · intro h
    refine ⟨hadm.mp h.admissible, hsol.mp h.solvable, fun o a ha hl => ?_⟩
    exact h.complete o a (by rw [hlab]; exact ha) ((hlink a).mp hl)

/-- The class map along a map of indices: the class of an interaction over `X.reindex f` goes
to the class of its reindexing over `X`. -/
def reindexClass (A : Symbol → Prop) :
    ProgrammeExecution (X.reindex f) A → ProgrammeExecution X A :=
  Quotient.lift
    (fun δ => ProgrammeExecution.mk X A (δ.1.reindex f) (accepted_reindex_iff.mp δ.2))
    (fun δ δ' (h : Interaction.Isomorphic δ.1 δ'.1) =>
      Quotient.sound (show Interaction.Isomorphic _ _ from h.elim fun e => ⟨e.reindex f⟩))

/-- The class map sends the class of an accepted interaction to the class of its reindexing. -/
theorem reindexClass_mk {A : Symbol → Prop}
    (δ : Interaction ι) (h : (X.reindex f).Accepted A δ) :
    reindexClass A (ProgrammeExecution.mk _ A δ h) =
      ProgrammeExecution.mk X A (δ.reindex f) (accepted_reindex_iff.mp h) :=
  rfl

theorem reindexClass_injective (hgf : ∀ i, g (f i) = i)
    (A : Symbol → Prop) : Function.Injective (reindexClass (X := X) (f := f) A) := by
  intro c c' hcc
  obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk _ A c
  obtain ⟨δ', h', rfl⟩ := ProgrammeExecution.exists_mk _ A c'
  rw [reindexClass_mk, reindexClass_mk, ProgrammeExecution.mk_eq_mk] at hcc
  refine (ProgrammeExecution.mk_eq_mk _ A).mpr (hcc.elim fun e => ⟨Interaction.Iso.ofReindex ?_ e⟩)
  intro a b hab
  rw [← hgf a, ← hgf b, hab]

theorem reindexClass_surjective (hfg : ∀ k, f (g k) = k) (A : Symbol → Prop) :
    Function.Surjective (reindexClass (X := X) (f := f) A) := by
  intro d
  obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk X A d
  have hδ : (δ.reindex g).reindex f = δ := by
    cases δ with
    | mk instances links =>
        show Interaction.mk ((instances.map g).map f) links = Interaction.mk instances links
        rw [List.map_map]
        congr 1
        exact (List.map_congr_left fun k _ => hfg k).trans (List.map_id instances)
  refine ⟨ProgrammeExecution.mk _ A (δ.reindex g)
    (accepted_reindex_iff.mpr (by rw [hδ]; exact h)), ?_⟩
  rw [reindexClass_mk]
  refine (ProgrammeExecution.mk_eq_mk X A).mpr ?_
  rw [hδ]
  exact Interaction.Isomorphic.refl δ

theorem resolvent_reindexClass [DecidableEq Symbol]
    {A : Symbol → Prop} (c : ProgrammeExecution (X.reindex f) A) :
    Clause.Variant (ProgrammeExecution.resolvent (X.reindex f) A c)
      (ProgrammeExecution.resolvent X A (reindexClass A c)) := by
  obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk _ A c
  have h1 := ProgrammeExecution.resolvent_mk (X.reindex f) A δ h
  have h2 := ProgrammeExecution.resolvent_mk X A (δ.reindex f) (accepted_reindex_iff.mp h)
  rw [← residual_values, residual_reindex, residual_values] at h2
  exact h1.symm.trans h2

/-- Reindexing keeps the residual of each class, up to variants. -/
theorem residual_reindexClass [DecidableEq Symbol]
    {A : Symbol → Prop} (c : ProgrammeExecution (X.reindex f) A) :
    LabelledClause.Variant (ProgrammeExecution.residual (X.reindex f) A c)
      (ProgrammeExecution.residual X A (reindexClass A c)) := by
  obtain ⟨δ, h, rfl⟩ := ProgrammeExecution.exists_mk _ A c
  have h1 := ProgrammeExecution.residual_mk (X.reindex f) A δ h
  have h2 := ProgrammeExecution.residual_mk X A (δ.reindex f) (accepted_reindex_iff.mp h)
  rw [residual_reindex] at h2
  exact h1.symm.trans h2

/-- **Classes along a bijection of indices.** When `g` is inverse to `f`, the classes of
`X.reindex f` and of `X` are in bijection, by reindexing, with resolvents that agree up to
permutation and renaming. -/
theorem countsAgree_reindex [DecidableEq Symbol] (hfg : ∀ k, f (g k) = k)
    (hgf : ∀ i, g (f i) = i) (A : Symbol → Prop) : CountsAgree (X.reindex f) A X A := by
  intro η
  refine ⟨fun c => ⟨reindexClass A c.1, (resolvent_reindexClass c.1).symm.trans c.2⟩,
    fun c c' h => Subtype.ext (reindexClass_injective hgf A (congrArg Subtype.val h)),
    fun d => ?_⟩
  obtain ⟨c, hc⟩ := reindexClass_surjective hfg A d.1
  have hv := resolvent_reindexClass c
  rw [hc] at hv
  exact ⟨⟨c, hv.trans d.2⟩, Subtype.ext hc⟩

end Programme

/-! ## Union with disjoint private symbols -/

namespace Programme

variable {ι₁ ι₂ : Type u} {Ψ₁ : ι₁ → Clause Symbol} {Ψ₂ : ι₂ → Clause Symbol}
  {P₁ P₂ : Symbol → Prop}

/-- The interactions of the first module are those of the union that lie in it. -/
theorem accepted_union_inl (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) {δ : Interaction ι₁} :
    (δ.reindex Sum.inl).Accepted (Sum.elim Ψ₁ Ψ₂) (fun s => P₁ s ∨ P₂ s) .maximal ↔
      δ.Accepted Ψ₁ P₁ .maximal := by
  refine Interaction.accepted_reindex (fun i a ha => ?_) (fun i a k b ha hB hb hba => ?_)
  · have h := h₁ i a ha
    exact ⟨fun h' => h'.resolve_right h, Or.inl⟩
  · cases k with
    | inl i' => exact ⟨i', rfl⟩
    | inr j => exact absurd (hba ▸ hB) (h₂ j b hb)

/-- The interactions of the second module are those of the union that lie in it. -/
theorem accepted_union_inr (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) {δ : Interaction ι₂} :
    (δ.reindex Sum.inr).Accepted (Sum.elim Ψ₁ Ψ₂) (fun s => P₁ s ∨ P₂ s) .maximal ↔
      δ.Accepted Ψ₂ P₂ .maximal := by
  refine Interaction.accepted_reindex (fun j a ha => ?_) (fun j a k b ha hB hb hba => ?_)
  · have h := h₂ j a ha
    exact ⟨fun h' => h'.resolve_left h, Or.inr⟩
  · cases k with
    | inl i => exact absurd (hba ▸ hB) (h₁ i b hb)
    | inr j' => exact ⟨j', rfl⟩

/-- A link of an admissible interaction over the union joins two instances of one module. -/
private theorem link_sides (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) {δ : Interaction (ι₁ ⊕ ι₂)}
    (hδ : δ.Admissible (Sum.elim Ψ₁ Ψ₂) (fun s => P₁ s ∨ P₂ s)) {l : Link}
    (hl : l ∈ δ.links) :
    ∃ s s', δ.instances[l.1.inst]? = some s ∧ δ.instances[l.2.inst]? = some s' ∧
      s.isLeft = s'.isLeft := by
  obtain ⟨a, b, ha, hb, hA, hab⟩ := hδ.complementary l hl
  obtain ⟨s, hs, has⟩ := Interaction.literal_mem ha
  obtain ⟨s', hs', hbs⟩ := Interaction.literal_mem hb
  refine ⟨s, s', hs, hs', ?_⟩
  have hsym : a.symbol = b.symbol := hab.2.1
  cases s with
  | inl i =>
      cases s' with
      | inl i' => rfl
      | inr j' =>
          have ha' := h₁ i a has
          have hb' := h₂ j' b hbs
          rw [← hsym] at hb'
          exact absurd hA (fun h => h.elim hb' ha')
  | inr j =>
      cases s' with
      | inl i' =>
          have ha' := h₂ j a has
          have hb' := h₁ i' b hbs
          rw [← hsym] at hb'
          exact absurd hA (fun h => h.elim ha' hb')
      | inr j' => rfl

private theorem reaches_side (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) {δ : Interaction (ι₁ ⊕ ι₂)}
    (hδ : δ.Admissible (Sum.elim Ψ₁ Ψ₂) (fun s => P₁ s ∨ P₂ s)) {z n : Nat}
    (hr : δ.Reaches z n) :
    ∀ s, δ.instances[z]? = some s → ∃ s', δ.instances[n]? = some s' ∧ s'.isLeft = s.isLeft := by
  induction hr with
  | refl => exact fun s hs => ⟨s, hs, rfl⟩
  | tail _ hadj ih =>
      intro s hs
      obtain ⟨sm, hsm, hside⟩ := ih s hs
      obtain ⟨l, hl, hlk⟩ := hadj
      obtain ⟨t, t', ht, ht', htt⟩ := link_sides h₁ h₂ hδ hl
      rcases hlk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, hsm] at ht
        cases ht
        rw [h2] at ht'
        exact ⟨t', ht', htt.symm.trans hside⟩
      · rw [h2, hsm] at ht'
        cases ht'
        rw [h1] at ht
        exact ⟨t, ht, htt.trans hside⟩

private theorem exists_map_inl {α β : Type u} :
    ∀ {l : List (α ⊕ β)}, (∀ x ∈ l, x.isLeft = true) → ∃ l₁ : List α, l = l₁.map Sum.inl
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
      obtain ⟨l₁, hl₁⟩ := exists_map_inl fun y hy => h y (List.mem_cons_of_mem _ hy)
      cases x with
      | inl a => exact ⟨a :: l₁, by rw [hl₁]; rfl⟩
      | inr b => exact absurd (h _ (List.mem_cons_self ..)) (by simp)

private theorem exists_map_inr {α β : Type u} :
    ∀ {l : List (α ⊕ β)}, (∀ x ∈ l, x.isLeft = false) → ∃ l₂ : List β, l = l₂.map Sum.inr
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
      obtain ⟨l₂, hl₂⟩ := exists_map_inr fun y hy => h y (List.mem_cons_of_mem _ hy)
      cases x with
      | inl a => exact absurd (h _ (List.mem_cons_self ..)) (by simp)
      | inr b => exact ⟨b :: l₂, by rw [hl₂]; rfl⟩

/-- **An interaction over the union lies in one module.** An admissible interaction over the
union of two modules, on the union of their private symbols, is the reindexing of an
interaction over one of them: its links have private symbols, and a private symbol of one
module occurs in no literal of the other. -/
private theorem lies_in_one_module (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) {δ : Interaction (ι₁ ⊕ ι₂)}
    (hδ : δ.Admissible (Sum.elim Ψ₁ Ψ₂) (fun s => P₁ s ∨ P₂ s)) :
    (∃ δ₁ : Interaction ι₁, δ = δ₁.reindex Sum.inl) ∨
      (∃ δ₂ : Interaction ι₂, δ = δ₂.reindex Sum.inr) := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, δ.instances[0]? = some s₀ := by
    cases h : δ.instances with
    | nil => exact absurd h hδ.nonempty
    | cons x l => exact ⟨x, rfl⟩
  have hall : ∀ x ∈ δ.instances, x.isLeft = s₀.isLeft := by
    intro x hx
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨s', hs', hside⟩ :=
      reaches_side h₁ h₂ hδ (hδ.connected n (List.getElem?_eq_some_iff.mp hn).1) s₀ hs₀
    rw [hn] at hs'
    cases hs'
    exact hside
  obtain ⟨insts, links⟩ := δ
  cases s₀ with
  | inl i₀ =>
      obtain ⟨l₁, rfl⟩ := exists_map_inl fun x hx => (hall x hx).trans rfl
      exact Or.inl ⟨⟨l₁, links⟩, rfl⟩
  | inr j₀ =>
      obtain ⟨l₂, rfl⟩ := exists_map_inr fun x hx => (hall x hx).trans rfl
      exact Or.inr ⟨⟨l₂, links⟩, rfl⟩

private theorem exists_execution_mk {ι : Type u} {P : ι → Clause Symbol} {A : Symbol → Prop}
    {c : Completion} (κ : Execution P A c) : ∃ δ h, Execution.mk P A c δ h = κ := by
  obtain ⟨⟨δ, h⟩, hκ⟩ := Quotient.exists_rep κ
  exact ⟨δ, h, hκ⟩

/-- The class map of the union: the classes of the two modules, as classes of their union. -/
def unionClass (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) :
    Execution Ψ₁ P₁ .maximal ⊕ Execution Ψ₂ P₂ .maximal →
      Execution (Sum.elim Ψ₁ Ψ₂) (fun s => P₁ s ∨ P₂ s) .maximal
  | .inl c => Quotient.lift
      (fun δ => Execution.mk _ _ _ (δ.1.reindex Sum.inl) ((accepted_union_inl h₁ h₂).mpr δ.2))
      (fun δ δ' (h : Interaction.Isomorphic δ.1 δ'.1) =>
        Quotient.sound (show Interaction.Isomorphic _ _ from
          h.elim fun e => ⟨e.reindex (Sum.inl : ι₁ → ι₁ ⊕ ι₂)⟩)) c
  | .inr c => Quotient.lift
      (fun δ => Execution.mk _ _ _ (δ.1.reindex Sum.inr) ((accepted_union_inr h₁ h₂).mpr δ.2))
      (fun δ δ' (h : Interaction.Isomorphic δ.1 δ'.1) =>
        Quotient.sound (show Interaction.Isomorphic _ _ from
          h.elim fun e => ⟨e.reindex (Sum.inr : ι₂ → ι₁ ⊕ ι₂)⟩)) c

theorem unionClass_inl
    (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) {δ : Interaction ι₁}
    (h : δ.Accepted Ψ₁ P₁ .maximal) :
    unionClass h₁ h₂ (.inl (Execution.mk Ψ₁ P₁ .maximal δ h)) =
      Execution.mk _ _ _ (δ.reindex Sum.inl) ((accepted_union_inl h₁ h₂).mpr h) :=
  rfl

theorem unionClass_inr
    (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) {δ : Interaction ι₂}
    (h : δ.Accepted Ψ₂ P₂ .maximal) :
    unionClass h₁ h₂ (.inr (Execution.mk Ψ₂ P₂ .maximal δ h)) =
      Execution.mk _ _ _ (δ.reindex Sum.inr) ((accepted_union_inr h₁ h₂).mpr h) :=
  rfl

private theorem not_iso_inl_inr {δ : Interaction ι₁} {δ' : Interaction ι₂}
    (hne : δ.instances ≠ [])
    (e : Interaction.Iso (δ.reindex (Sum.inl : ι₁ → ι₁ ⊕ ι₂))
      (δ'.reindex (Sum.inr : ι₂ → ι₁ ⊕ ι₂))) :
    False := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, δ.instances[0]? = some i₀ := by
    cases h : δ.instances with
    | nil => exact absurd h hne
    | cons x l => exact ⟨x, rfl⟩
  have h0 : 0 < (δ.reindex (Sum.inl : ι₁ → ι₁ ⊕ ι₂)).instances.length := by
    rw [Interaction.length_reindex]
    exact (List.getElem?_eq_some_iff.mp hi₀).1
  have := e.label 0 h0
  rw [Interaction.getElem?_reindex, Interaction.getElem?_reindex, hi₀] at this
  cases h' : δ'.instances[e.toFun 0]? <;> simp [h'] at this

theorem unionClass_injective
    (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) :
    Function.Injective (unionClass h₁ h₂) := by
  intro s t hst
  cases s with
  | inl c =>
      obtain ⟨δ, hδ, rfl⟩ := exists_execution_mk c
      cases t with
      | inl c' =>
          obtain ⟨δ', hδ', rfl⟩ := exists_execution_mk c'
          rw [unionClass_inl, unionClass_inl, Execution.mk_eq_mk_iff] at hst
          refine congrArg Sum.inl ((Execution.mk_eq_mk_iff hδ hδ').mpr ?_)
          exact hst.elim fun e => ⟨Interaction.Iso.ofReindex (fun _ _ h => Sum.inl.inj h) e⟩
      | inr c' =>
          obtain ⟨δ', hδ', rfl⟩ := exists_execution_mk c'
          rw [unionClass_inl, unionClass_inr, Execution.mk_eq_mk_iff] at hst
          exact hst.elim fun e => (not_iso_inl_inr hδ.admissible.nonempty e).elim
  | inr c =>
      obtain ⟨δ, hδ, rfl⟩ := exists_execution_mk c
      cases t with
      | inl c' =>
          obtain ⟨δ', hδ', rfl⟩ := exists_execution_mk c'
          rw [unionClass_inr, unionClass_inl, Execution.mk_eq_mk_iff] at hst
          exact hst.elim fun e => (not_iso_inl_inr hδ'.admissible.nonempty e.symm).elim
      | inr c' =>
          obtain ⟨δ', hδ', rfl⟩ := exists_execution_mk c'
          rw [unionClass_inr, unionClass_inr, Execution.mk_eq_mk_iff] at hst
          refine congrArg Sum.inr ((Execution.mk_eq_mk_iff hδ hδ').mpr ?_)
          exact hst.elim fun e => ⟨Interaction.Iso.ofReindex (fun _ _ h => Sum.inr.inj h) e⟩

theorem unionClass_surjective (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) :
    Function.Surjective (unionClass h₁ h₂) := by
  intro c
  obtain ⟨δ, hδ, rfl⟩ := exists_execution_mk c
  rcases lies_in_one_module h₁ h₂ hδ.admissible with ⟨δ₁, rfl⟩ | ⟨δ₂, rfl⟩
  · exact ⟨.inl (Execution.mk Ψ₁ P₁ .maximal δ₁ ((accepted_union_inl h₁ h₂).mp hδ)),
      unionClass_inl h₁ h₂ _⟩
  · exact ⟨.inr (Execution.mk Ψ₂ P₂ .maximal δ₂ ((accepted_union_inr h₁ h₂).mp hδ)),
      unionClass_inr h₁ h₂ _⟩

/-- The labelled clause of `Exh_P(Ψ)` at a class is a variant of the residual of each accepted
interaction of the class. -/
theorem ofModule_clauses_mk [DecidableEq Symbol] {ι : Type u} {Ψ : ι → Clause Symbol}
    {P : Symbol → Prop} {δ : Interaction ι} (h : δ.Accepted Ψ P .maximal) :
    LabelledClause.Variant ((embed Ψ).residual δ)
      ((ofModule Ψ P).clauses (Execution.mk Ψ P .maximal δ h)) := by
  obtain ⟨e⟩ := Execution.isomorphic_rep Ψ P .maximal δ h
  have hs : δ.Solvable (embed Ψ).values := by
    rw [embed_values]
    exact h.solvable
  exact residual_variant e hs

theorem ofModule_union_clauses [DecidableEq Symbol]
    (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol)
    (s : Execution Ψ₁ P₁ .maximal ⊕ Execution Ψ₂ P₂ .maximal) :
    LabelledClause.Variant (((ofModule Ψ₁ P₁).union (ofModule Ψ₂ P₂)).clauses s)
      ((ofModule (Sum.elim Ψ₁ Ψ₂) (fun s => P₁ s ∨ P₂ s)).clauses (unionClass h₁ h₂ s)) := by
  cases s with
  | inl c =>
      obtain ⟨δ, hδ, rfl⟩ := exists_execution_mk c
      have h1 := (ofModule_clauses_mk hδ).symm
      have h2 := ofModule_clauses_mk ((accepted_union_inl h₁ h₂).mpr hδ)
      rw [residual_reindex, residual_embed_reindex] at h2
      rw [unionClass_inl]
      exact h1.trans h2
  | inr c =>
      obtain ⟨δ, hδ, rfl⟩ := exists_execution_mk c
      have h1 := (ofModule_clauses_mk hδ).symm
      have h2 := ofModule_clauses_mk ((accepted_union_inr h₁ h₂).mpr hδ)
      rw [residual_reindex, residual_embed_reindex] at h2
      rw [unionClass_inr]
      exact h1.trans h2

/-- The union of the two executions has the labels of the execution of the union: the labelled
clauses correspond by `unionClass`, as variants. -/
theorem ofModule_union_isLabel [DecidableEq Symbol]
    (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) {b : Literal Symbol} :
    ((ofModule Ψ₁ P₁).union (ofModule Ψ₂ P₂)).IsLabel b ↔
      (ofModule (Sum.elim Ψ₁ Ψ₂) (fun s => P₁ s ∨ P₂ s)).IsLabel b := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨unionClass h₁ h₂ s, (ofModule_union_clauses h₁ h₂ s).1.labels.subset hs⟩
  · rintro ⟨d, hd⟩
    obtain ⟨s, rfl⟩ := unionClass_surjective h₁ h₂ d
    exact ⟨s, (ofModule_union_clauses h₁ h₂ s).2.labels.subset hd⟩

/-- A literal of one module with a symbol public in it is a literal of the union with a symbol
public in both, and conversely, since no literal of one module has a symbol private to the
other. -/
private theorem ofModule_union_public
    (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) {b : Literal Symbol} :
    (¬ P₁ b.symbol ∧ ∃ i, Item.literal b ∈ Ψ₁ i) ∨ (¬ P₂ b.symbol ∧ ∃ j, Item.literal b ∈ Ψ₂ j) ↔
      ¬ (P₁ b.symbol ∨ P₂ b.symbol) ∧ ∃ s, Item.literal b ∈ Sum.elim Ψ₁ Ψ₂ s := by
  constructor
  · rintro (⟨hP, i, hi⟩ | ⟨hP, j, hj⟩)
    · exact ⟨fun h => h.elim hP (h₁ i b hi), .inl i, hi⟩
    · exact ⟨fun h => h.elim (h₂ j b hj) hP, .inr j, hj⟩
  · rintro ⟨hP, s, hs⟩
    cases s with
    | inl i => exact Or.inl ⟨fun h => hP (Or.inl h), i, hs⟩
    | inr j => exact Or.inr ⟨fun h => hP (Or.inr h), j, hs⟩

/-- The union of the two executions has the requirement of the execution of the union: both are
presented by the same labels and the same public literals. -/
theorem ofModule_union_requirement [DecidableEq Symbol]
    (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) (a : Literal Symbol) :
    ((ofModule Ψ₁ P₁).union (ofModule Ψ₂ P₂)).requirement a ↔
      (ofModule (Sum.elim Ψ₁ Ψ₂) (fun s => P₁ s ∨ P₂ s)).requirement a := by
  rw [requirement_union, requirement_ofModule, requirement_ofModule, requirement_ofModule]
  constructor
  · rintro (⟨b, hb | hb, hab⟩ | ⟨b, hb | hb, hab⟩)
    · exact ⟨b, Or.inl ((ofModule_union_isLabel h₁ h₂).mp (isLabel_union.mpr (Or.inl hb))), hab⟩
    · exact ⟨b, Or.inr ((ofModule_union_public h₁ h₂).mp (Or.inl hb)), hab⟩
    · exact ⟨b, Or.inl ((ofModule_union_isLabel h₁ h₂).mp (isLabel_union.mpr (Or.inr hb))), hab⟩
    · exact ⟨b, Or.inr ((ofModule_union_public h₁ h₂).mp (Or.inr hb)), hab⟩
  · rintro ⟨b, hb | hb, hab⟩
    · rcases isLabel_union.mp ((ofModule_union_isLabel h₁ h₂).mpr hb) with hb' | hb'
      · exact Or.inl ⟨b, Or.inl hb', hab⟩
      · exact Or.inr ⟨b, Or.inl hb', hab⟩
    · rcases (ofModule_union_public h₁ h₂).mpr hb with hb' | hb'
      · exact Or.inl ⟨b, Or.inr hb', hab⟩
      · exact Or.inr ⟨b, Or.inr hb', hab⟩

/-- **Union with disjoint private symbols (the paper's Proposition `prop:union`).** Let `Ψ₁`
and `Ψ₂` be modules with private symbols `P₁` and `P₂`, such that no literal of `Ψ₁` has a
symbol in `P₂` and no literal of `Ψ₂` has a symbol in `P₁`. Then the execution of the
union on `P₁ ∪ P₂`, as a programme, is the union of the executions: a bijection of classes
(`unionClass`) carries each labelled clause of the union of the two to a variant of the
labelled clause of the union's class, and the requirements are equal. The public links,
inside each module and between the two, are not executed. -/
theorem ofModule_union [DecidableEq Symbol]
    (h₁ : ∀ i a, Item.literal a ∈ Ψ₁ i → ¬ P₂ a.symbol)
    (h₂ : ∀ j a, Item.literal a ∈ Ψ₂ j → ¬ P₁ a.symbol) :
    Isomorphic ((ofModule Ψ₁ P₁).union (ofModule Ψ₂ P₂))
      (ofModule (Sum.elim Ψ₁ Ψ₂) (fun s => P₁ s ∨ P₂ s)) :=
  ⟨unionClass h₁ h₂, unionClass_injective h₁ h₂, unionClass_surjective h₁ h₂,
    ofModule_union_clauses h₁ h₂, ofModule_union_requirement h₁ h₂⟩

end Programme

end TranscendentalSyntax
