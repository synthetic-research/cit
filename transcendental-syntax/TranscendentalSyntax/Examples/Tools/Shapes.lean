import TranscendentalSyntax.Examples.Tools.Classes

/-!
# Small shapes of interactions

Three shapes of interactions recur in the worked examples, and each is characterised here by
conditions on labels, positions and links alone, with no programme. Each theorem says: an
interaction whose links have the shape's kinds, whose listed occurrences are all linked, whose links
are disjoint and which is connected, is isomorphic to the shape.

* **A pair** (`Interaction.pair u v pu pv`, from `Examples/Tools/Listing.lean`): an instance of `u` and
  an instance of `v`, position `pu` of the first linked to position `pv` of the second
  (`isomorphic_pair`).
* **A capped 2-cycle** (`cappedPair z p q`): two instances of `z`, each linking its position `0` to
  the other's position `1`, the position `2` of the first linked to position `0` of an instance of
  `p`, and that of the second to position `0` of an instance of `q` (`isomorphic_cappedPair`).
  Exchanging the two instances of `z` caps them the other way round
  (`isomorphic_cappedPairSwap`).
* **A capped piece** (`capped w p q`): an instance of `w`, its position `0` linked to position `0`
  of an instance of `p` and its position `1` to position `0` of an instance of `q`
  (`isomorphic_capped`). The two ways of capping one piece are not isomorphic
  (`capped_not_isomorphic`): an isomorphism keeps positions.

No source statement is proved here; `Examples/Staging/Eligibility.lean`, `Examples/Staging/WitnessSymmetry.lean`
and `Examples/Staging/StagingBySymbols.lean` use these shapes for the paper's examples.
-/

namespace TranscendentalSyntax

universe u

namespace Examples

namespace Shapes

open Interaction

variable {ι : Type u}

/-- Two instances with different labels are different. -/
theorem ne_of_label {δ : Interaction ι} {m m' : Nat} {s s' : ι} (hss' : s ≠ s')
    (h : δ.instances[m]? = some s) (h' : δ.instances[m']? = some s') : m ≠ m' := by
  rintro rfl
  rw [h] at h'
  exact hss' (Option.some.inj h')

theorem lt_of_label {δ : Interaction ι} {m : Nat} {s : ι} (h : δ.instances[m]? = some s) :
    m < δ.instances.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-! ## Pairs -/

/-- The occurrence `o` is position `pu` of an instance of `u`, and `o'` position `pv` of an
instance of `v`. -/
def PairLink (δ : Interaction ι) (u v : ι) (pu pv : Nat) (o o' : Occurrence) : Prop :=
  δ.instances[o.inst]? = some u ∧ o.pos = pu ∧ δ.instances[o'.inst]? = some v ∧ o'.pos = pv

/-- **Pairs.** An interaction whose instances are labelled `u` or `v`, whose links each join
position `pu` of an instance of `u` to position `pv` of an instance of `v`, in which those
positions are all linked, with disjoint links and connected, is isomorphic to the pair. -/
theorem isomorphic_pair {δ : Interaction ι} {u v : ι} {pu pv : Nat} (huv : u ≠ v)
    (hne : δ.instances ≠ [])
    (hlabel : ∀ m < δ.instances.length, δ.instances[m]? = some u ∨ δ.instances[m]? = some v)
    (hlink : ∀ l ∈ δ.links, PairLink δ u v pu pv l.1 l.2 ∨ PairLink δ u v pu pv l.2 l.1)
    (hcov : ∀ m, (δ.instances[m]? = some u → (⟨m, pu⟩ : Occurrence) ∈ δ.endpoints) ∧
      (δ.instances[m]? = some v → (⟨m, pv⟩ : Occurrence) ∈ δ.endpoints))
    (hnd : δ.endpoints.Nodup) (hc : ∀ m < δ.instances.length, δ.Reaches 0 m) :
    Isomorphic (pair u v pu pv) δ := by
  have shape : ∀ {o o' : Occurrence}, δ.Linked o o' →
      PairLink δ u v pu pv o o' ∨ PairLink δ u v pu pv o' o := by
    intro o o' h
    rcases h with h | h
    · exact hlink _ h
    · exact (hlink _ h).symm
  -- an instance of `u` linked to an instance of `v`
  have hpos := List.length_pos_iff.2 hne
  obtain ⟨mu, mv, hmu, hmv, hlk⟩ : ∃ mu mv, δ.instances[mu]? = some u ∧
      δ.instances[mv]? = some v ∧ δ.Linked ⟨mu, pu⟩ ⟨mv, pv⟩ := by
    rcases hlabel 0 hpos with h0 | h0
    · obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints ((hcov 0).1 h0)
      rcases shape ho' with ⟨-, -, h₁, h₂⟩ | ⟨-, -, h₁, -⟩
      · exact ⟨0, o'.inst, h0, h₁, Occurrence.eq_mk rfl h₂ ▸ ho'⟩
      · rw [h0] at h₁
        exact absurd (Option.some.inj h₁) huv
    · obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints ((hcov 0).2 h0)
      rcases shape ho' with ⟨h₁, -, -, -⟩ | ⟨h₁, h₂, -, -⟩
      · rw [h0] at h₁
        exact absurd (Option.some.inj h₁).symm huv
      · exact ⟨o'.inst, 0, h₁, h0, (Occurrence.eq_mk rfl h₂ ▸ ho').symm⟩
  have hne' : mu ≠ mv := ne_of_label huv hmu hmv
  -- a link at an instance of `u` or `v` among `mu`, `mv` joins `mu` and `mv`
  have ends : ∀ {o o' : Occurrence}, δ.Linked o o' → PairLink δ u v pu pv o o' →
      (o.inst = mu ∨ o.inst = mv ∨ o'.inst = mu ∨ o'.inst = mv) →
      o = ⟨mu, pu⟩ ∧ o' = ⟨mv, pv⟩ := by
    intro o o' h ⟨h₁, h₂, h₃, h₄⟩ hin
    have hou : o.inst ≠ mv := fun e => huv (Option.some.inj (h₁.symm.trans (e ▸ hmv)))
    have hov : o'.inst ≠ mu := fun e => huv (Option.some.inj ((e ▸ hmu).symm.trans h₃))
    rcases hin with e | e | e | e
    · have ho := Occurrence.eq_mk e h₂
      subst ho
      exact ⟨rfl, Linked.eq_of_linked hnd h hlk⟩
    · exact absurd e hou
    · exact absurd e hov
    · have ho' := Occurrence.eq_mk e h₄
      subst ho'
      exact ⟨Linked.eq_of_linked hnd h.symm hlk.symm, rfl⟩
  -- every instance is `mu` or `mv`
  have hall : ∀ m < δ.instances.length, m = mu ∨ m = mv := by
    intro m hm
    refine mem_of_closed hc (S := fun m => m = mu ∨ m = mv) ?_ (lt_of_label hmu) (Or.inl rfl) hm
    intro l hl
    rcases shape (Or.inl hl : δ.Linked l.1 l.2) with h | h
    · constructor
      · intro hS
        have := ends (Or.inl hl) h (by rcases hS with e | e <;> simp [e])
        exact Or.inr (by rw [this.2])
      · intro hS
        have := ends (Or.inl hl) h (by rcases hS with e | e <;> simp [e])
        exact Or.inl (by rw [this.1])
    · constructor
      · intro hS
        have := ends (Or.inr hl) h (by rcases hS with e | e <;> simp [e])
        exact Or.inl (by rw [this.1])
      · intro hS
        have := ends (Or.inr hl) h (by rcases hS with e | e <;> simp [e])
        exact Or.inr (by rw [this.2])
  refine isomorphic_of_instances [mu, mv] rfl (by simp [hne']) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rcases hall m hm with rfl | rfl <;> simp
  · intro i hi
    match i, hi with
    | 0, _ => exact hmu
    | 1, _ => exact hmv
  · intro l hl
    simp only [pair, List.mem_singleton] at hl
    subst hl
    constructor <;> simp
  · intro l hl
    simp only [pair, List.mem_singleton] at hl
    subst hl
    exact hlk
  · intro l hl
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rcases shape (Or.inl hl : δ.Linked l.1 l.2) with h | h
    · have hl1 := (hall _ (lt_of_label h.1))
      have := ends (Or.inl hl) h (by rcases hl1 with e | e <;> simp [e])
      exact Or.inl ⟨this.1, this.2⟩
    · have hl1 := (hall _ (lt_of_label h.1))
      have := ends (Or.inr hl) h (by rcases hl1 with e | e <;> simp [e])
      exact Or.inr ⟨this.2, this.1⟩

/-! ## Capped 2-cycles -/

/-- **A capped 2-cycle**: two instances of `z`, each linking its position `0` to the other's
position `1`; position `2` of the first is linked to position `0` of an instance of `p`, and
position `2` of the second to position `0` of an instance of `q`. -/
def cappedPair (z p q : ι) : Interaction ι :=
  ⟨[z, z, p, q], [(⟨0, 0⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩), (⟨0, 2⟩, ⟨2, 0⟩), (⟨1, 2⟩, ⟨3, 0⟩)]⟩

/-- The capped 2-cycle with the caps exchanged: `p` caps the second instance of `z` and `q` the
first. -/
def cappedPairSwap (z p q : ι) : Interaction ι :=
  ⟨[z, z, p, q], [(⟨0, 0⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 2⟩, ⟨2, 0⟩), (⟨0, 2⟩, ⟨3, 0⟩)]⟩

/-- **Exchanging the two instances of `z`** is an isomorphism from the capped 2-cycle to the one
with its caps exchanged. -/
theorem isomorphic_cappedPairSwap (z p q : ι) :
    Isomorphic (cappedPair z p q) (cappedPairSwap z p q) := by
  refine isomorphic_of_instances [1, 0, 2, 3] rfl (by decide) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [cappedPairSwap, List.length_cons, List.length_nil] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · intro i hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  · intro l hl
    simp only [cappedPair, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp
  · intro l hl
    simp only [cappedPair, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;>
      simp [cappedPairSwap, Linked, Occurrence.relabel]
  · intro l hl
    simp only [cappedPairSwap, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨(⟨1, 0⟩, ⟨0, 1⟩), by simp [cappedPair], Or.inl (by simp [Occurrence.relabel])⟩
    · exact ⟨(⟨0, 0⟩, ⟨1, 1⟩), by simp [cappedPair], Or.inl (by simp [Occurrence.relabel])⟩
    · exact ⟨(⟨0, 2⟩, ⟨2, 0⟩), by simp [cappedPair], Or.inl (by simp [Occurrence.relabel])⟩
    · exact ⟨(⟨1, 2⟩, ⟨3, 0⟩), by simp [cappedPair], Or.inl (by simp [Occurrence.relabel])⟩

/-- The links of a capped cycle: position `0` of an instance of `z` with position `1` of one, or
position `2` of an instance of `z` with position `0` of an instance of `p` or `q`. -/
def CappedKind (δ : Interaction ι) (z p q : ι) (o o' : Occurrence) : Prop :=
  (δ.instances[o.inst]? = some z ∧ o.pos = 0 ∧ δ.instances[o'.inst]? = some z ∧ o'.pos = 1) ∨
    (δ.instances[o.inst]? = some z ∧ o.pos = 2 ∧
      (δ.instances[o'.inst]? = some p ∨ δ.instances[o'.inst]? = some q) ∧ o'.pos = 0)

/-- **Capped 2-cycles.** Let the links of `δ` join position `0` of an instance of `z` to position
`1` of one, or position `2` of an instance of `z` to position `0` of an instance of `p` or `q`.
If positions `0`, `1` and `2` of every instance of `z` and position `0` of every instance of `p`
or `q` are linked, `p` and `q` have one instance each, and the links are disjoint and connected,
then `δ` is isomorphic to the capped 2-cycle. -/
theorem isomorphic_cappedPair {δ : Interaction ι} {z p q : ι} (hzp : z ≠ p) (hzq : z ≠ q)
    (hpq : p ≠ q)
    (hlink : ∀ l ∈ δ.links, CappedKind δ z p q l.1 l.2 ∨ CappedKind δ z p q l.2 l.1)
    (hcovz : ∀ m, δ.instances[m]? = some z → ∀ j < 3, (⟨m, j⟩ : Occurrence) ∈ δ.endpoints)
    (hcovc : ∀ m, δ.instances[m]? = some p ∨ δ.instances[m]? = some q →
      (⟨m, 0⟩ : Occurrence) ∈ δ.endpoints)
    {mp mq : Nat} (hmp : δ.instances[mp]? = some p) (hmq : δ.instances[mq]? = some q)
    (hup : ∀ m, δ.instances[m]? = some p → m = mp) (huq : ∀ m, δ.instances[m]? = some q → m = mq)
    (hinδ : ∀ l ∈ δ.links, l.1.inst < δ.instances.length)
    (hnd : δ.endpoints.Nodup) (hc : ∀ m < δ.instances.length, δ.Reaches 0 m) :
    Isomorphic (cappedPair z p q) δ := by
  have kind : ∀ {o o' : Occurrence}, δ.Linked o o' →
      CappedKind δ z p q o o' ∨ CappedKind δ z p q o' o := by
    intro o o' h
    rcases h with h | h
    · exact hlink _ h
    · exact (hlink _ h).symm
  have hzc : ∀ {m : Nat}, δ.instances[m]? = some z →
      (δ.instances[m]? = some p ∨ δ.instances[m]? = some q) → False := by
    intro m hz hc'
    rcases hc' with hc' | hc' <;> rw [hz, Option.some.injEq] at hc'
    · exact hzp hc'
    · exact hzq hc'
  -- Ends at instances of `z` are at positions `0`, `1` or `2`; ends at caps at position `0`.
  have pos_z : ∀ {n k : Nat} {o' : Occurrence}, δ.Linked ⟨n, k⟩ o' →
      δ.instances[n]? = some z → k = 0 ∨ k = 1 ∨ k = 2 := by
    intro n k o' h hz
    rcases kind h with (⟨-, h0, -, -⟩ | ⟨-, h2, -, -⟩) | (⟨-, -, -, h1⟩ | ⟨-, -, hc', -⟩)
    · exact Or.inl h0
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)
    · exact (hzc hz hc').elim
  have pos_c : ∀ {n k : Nat} {o' : Occurrence}, δ.Linked ⟨n, k⟩ o' →
      (δ.instances[n]? = some p ∨ δ.instances[n]? = some q) → k = 0 := by
    intro n k o' h hc'
    rcases kind h with (⟨hz, -, -, -⟩ | ⟨hz, -, -, -⟩) | (⟨-, -, hz, -⟩ | ⟨-, -, -, h0⟩)
    · exact (hzc hz hc').elim
    · exact (hzc hz hc').elim
    · exact (hzc hz hc').elim
    · exact h0
  -- The partner of a cap is position `2` of an instance of `z`.
  have hcap : ∀ {m : Nat}, (δ.instances[m]? = some p ∨ δ.instances[m]? = some q) →
      ∃ x, δ.instances[x]? = some z ∧ δ.Linked ⟨x, 2⟩ ⟨m, 0⟩ := by
    intro m hm
    obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints (hcovc m hm)
    rcases kind ho' with (⟨hz, -, -, -⟩ | ⟨hz, -, -, -⟩) | (⟨-, -, hz, -⟩ | ⟨hz, h2, -, -⟩)
    · exact (hzc hz hm).elim
    · exact (hzc hz hm).elim
    · exact (hzc hz hm).elim
    · exact ⟨o'.inst, hz, (Occurrence.eq_mk rfl h2 ▸ ho').symm⟩
  obtain ⟨xp, hxp, hlp⟩ := hcap (Or.inl hmp)
  obtain ⟨xq, hxq, hlq⟩ := hcap (Or.inr hmq)
  have hmpq : mp ≠ mq := ne_of_label hpq hmp hmq
  have hxpq : xp ≠ xq := by
    rintro rfl
    exact hmpq (congrArg Occurrence.inst (Linked.eq_of_linked hnd hlp hlq))
  -- Each instance of `z` is `xp` or `xq`.
  have hzs : ∀ {m : Nat}, δ.instances[m]? = some z → m = xp ∨ m = xq := by
    intro m hm
    obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints (hcovz m hm 2 (by omega))
    rcases kind ho' with (⟨-, h0, -, -⟩ | ⟨-, -, hc', h0⟩) | (⟨-, -, -, h1⟩ | ⟨-, -, -, h0⟩)
    · exact absurd h0 (by simp)
    · rcases hc' with hc' | hc'
      · have e : o' = ⟨mp, 0⟩ := Occurrence.eq_mk (hup _ hc') h0
        subst e
        exact Or.inl (congrArg Occurrence.inst (Linked.eq_of_linked hnd ho'.symm hlp.symm))
      · have e : o' = ⟨mq, 0⟩ := Occurrence.eq_mk (huq _ hc') h0
        subst e
        exact Or.inr (congrArg Occurrence.inst (Linked.eq_of_linked hnd ho'.symm hlq.symm))
    · exact absurd h1 (by simp)
    · exact absurd h0 (by simp)
  -- Position `0` of an instance of `z` is linked to position `1` of an instance of `z`.
  have hb : ∀ {x : Nat}, δ.instances[x]? = some z →
      ∃ y, δ.instances[y]? = some z ∧ δ.Linked ⟨x, 0⟩ ⟨y, 1⟩ := by
    intro x hx
    obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints (hcovz x hx 0 (by omega))
    rcases kind ho' with (⟨-, -, hz', h1⟩ | ⟨-, h2, -, -⟩) | (⟨-, -, -, h1⟩ | ⟨-, -, hc', -⟩)
    · exact ⟨o'.inst, hz', Occurrence.eq_mk rfl h1 ▸ ho'⟩
    · exact absurd h2 (by simp)
    · exact absurd h1 (by simp)
    · exact (hzc hx hc').elim
  -- An instance of `z` linked to itself, with its cap, would be all of `δ`.
  have noloop : ∀ {x x' mx : Nat}, δ.instances[x]? = some z →
      (δ.instances[mx]? = some p ∨ δ.instances[mx]? = some q) → δ.Linked ⟨x, 2⟩ ⟨mx, 0⟩ →
      δ.instances[x']? = some z → x' ≠ x → ¬ δ.Linked ⟨x, 0⟩ ⟨x, 1⟩ := by
    intro x x' mx hx hmx hl hx' hne hloop
    have hall := mem_of_local [x, mx] [(⟨0, 0⟩, ⟨0, 1⟩), (⟨0, 2⟩, ⟨1, 0⟩)] (by simp)
      (by
        intro l hl'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl
        · simpa [Occurrence.relabel] using hloop
        · simpa [Occurrence.relabel] using hl)
      (by
        intro o o' h ho
        rcases o with ⟨n, k⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · rcases pos_z h hx with rfl | rfl | rfl
          · exact ⟨_, List.mem_cons_self .., Or.inl (by simp [Occurrence.relabel])⟩
          · exact ⟨_, List.mem_cons_self .., Or.inr (by simp [Occurrence.relabel])⟩
          · exact ⟨(⟨0, 2⟩, ⟨1, 0⟩), by simp, Or.inl (by simp [Occurrence.relabel])⟩
        · rcases pos_c h hmx with rfl
          exact ⟨(⟨0, 2⟩, ⟨1, 0⟩), by simp, Or.inr (by simp [Occurrence.relabel])⟩)
      hnd hc (a := x) (by simp) (lt_of_label hx)
    have := hall x' (lt_of_label hx')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h
    · exact hne h
    · subst h
      exact hzc hx' hmx
  have hpq_link : δ.Linked ⟨xp, 0⟩ ⟨xq, 1⟩ := by
    obtain ⟨y, hy, hly⟩ := hb hxp
    rcases hzs hy with rfl | rfl
    · exact (noloop hxp (Or.inl hmp) hlp hxq (Ne.symm hxpq) hly).elim
    · exact hly
  have hqp_link : δ.Linked ⟨xq, 0⟩ ⟨xp, 1⟩ := by
    obtain ⟨y, hy, hly⟩ := hb hxq
    rcases hzs hy with rfl | rfl
    · exact hly
    · exact (noloop hxq (Or.inr hmq) hlq hxp hxpq hly).elim
  have h₁ : xp ≠ mp := ne_of_label hzp hxp hmp
  have h₂ : xp ≠ mq := ne_of_label hzq hxp hmq
  have h₃ : xq ≠ mp := ne_of_label hzp hxq hmp
  have h₄ : xq ≠ mq := ne_of_label hzq hxq hmq
  refine isomorphic_of_local [xp, xq, mp, mq] rfl ?_ (by simp) ?_ ?_ ?_ ?_ hinδ hnd hc
  · simp [h₁, h₂, h₃, h₄, hxpq, hmpq]
  · intro i hi
    match i, hi with
    | 0, _ => simpa [cappedPair] using hxp
    | 1, _ => simpa [cappedPair] using hxq
    | 2, _ => simpa [cappedPair] using hmp
    | 3, _ => simpa [cappedPair] using hmq
  · intro l hl
    simp only [cappedPair, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp
  · intro l hl
    simp only [cappedPair, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · simpa [Occurrence.relabel] using hpq_link
    · simpa [Occurrence.relabel] using hqp_link
    · simpa [Occurrence.relabel] using hlp
    · simpa [Occurrence.relabel] using hlq
  · intro o o' h ho
    rcases o with ⟨n, k⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · rcases pos_z h hxp with rfl | rfl | rfl
      · exact ⟨(⟨0, 0⟩, ⟨1, 1⟩), by simp [cappedPair], Or.inl (by simp [Occurrence.relabel])⟩
      · exact ⟨(⟨1, 0⟩, ⟨0, 1⟩), by simp [cappedPair], Or.inr (by simp [Occurrence.relabel])⟩
      · exact ⟨(⟨0, 2⟩, ⟨2, 0⟩), by simp [cappedPair], Or.inl (by simp [Occurrence.relabel])⟩
    · rcases pos_z h hxq with rfl | rfl | rfl
      · exact ⟨(⟨1, 0⟩, ⟨0, 1⟩), by simp [cappedPair], Or.inl (by simp [Occurrence.relabel])⟩
      · exact ⟨(⟨0, 0⟩, ⟨1, 1⟩), by simp [cappedPair], Or.inr (by simp [Occurrence.relabel])⟩
      · exact ⟨(⟨1, 2⟩, ⟨3, 0⟩), by simp [cappedPair], Or.inl (by simp [Occurrence.relabel])⟩
    · rcases pos_c h (Or.inl hmp) with rfl
      exact ⟨(⟨0, 2⟩, ⟨2, 0⟩), by simp [cappedPair], Or.inr (by simp [Occurrence.relabel])⟩
    · rcases pos_c h (Or.inr hmq) with rfl
      exact ⟨(⟨1, 2⟩, ⟨3, 0⟩), by simp [cappedPair], Or.inr (by simp [Occurrence.relabel])⟩

/-! ## Capped pieces -/

/-- **A capped piece**: an instance of `w`, its position `0` linked to position `0` of an instance
of `p` and its position `1` to position `0` of an instance of `q`. -/
def capped (w p q : ι) : Interaction ι :=
  ⟨[w, p, q], [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩)]⟩

/-- **The two ways of capping a piece are not isomorphic**: an isomorphism keeps labels and
positions, so it would send the link at position `0` of the piece to a link from position `0` of
the piece to the instance of `p`. -/
theorem capped_not_isomorphic {w p q : ι} (hwp : w ≠ p) (hwq : w ≠ q) (hpq : p ≠ q) :
    ¬ Isomorphic (capped w p q) (capped w q p) := by
  rintro ⟨e⟩
  have hl0 := e.label 0 (by simp [capped])
  have hl1 := e.label 1 (by simp [capped])
  have ht0 := e.toFun_lt 0 (by simp [capped])
  have ht1 := e.toFun_lt 1 (by simp [capped])
  simp only [capped, List.length_cons, List.length_nil] at ht0 ht1
  have hf0 : e.toFun 0 = 0 := by
    have : e.toFun 0 = 0 ∨ e.toFun 0 = 1 ∨ e.toFun 0 = 2 := by omega
    rcases this with h | h | h <;> rw [h] at hl0 <;> simp [capped] at hl0
    · exact h
    · exact absurd hl0.symm hwq
    · exact absurd hl0.symm hwp
  have hf1 : e.toFun 1 = 2 := by
    have : e.toFun 1 = 0 ∨ e.toFun 1 = 1 ∨ e.toFun 1 = 2 := by omega
    rcases this with h | h | h <;> rw [h] at hl1 <;> simp [capped] at hl1
    · exact absurd hl1 hwp
    · exact absurd hl1 hpq.symm
    · exact h
  have := e.links_fwd (⟨0, 0⟩, ⟨1, 0⟩) (by simp [capped])
  simp [capped, Linked, Occurrence.relabel, hf0, hf1] at this

/-- The links of a capped piece: a position below its width of an instance of a piece, with
position `0` of an instance of `p` or `q`. -/
def PieceKind (δ : Interaction ι) (Piece : ι → Prop) (width : ι → Nat) (p q : ι)
    (o o' : Occurrence) : Prop :=
  (∃ s, δ.instances[o.inst]? = some s ∧ Piece s ∧ o.pos < width s) ∧
    (δ.instances[o'.inst]? = some p ∨ δ.instances[o'.inst]? = some q) ∧ o'.pos = 0

/-- **Capped pieces.** Let the instances of `δ` be pieces, each with a width, and instances of `p`
and `q`, which are not pieces. Let the links of `δ` join a position below its width of a piece to
position `0` of an instance of `p` or `q`. If every position below its width of every piece and
position `0` of every instance of `p` or `q` are linked, `p` and `q` have one instance each, and
the links are disjoint and connected, then `δ` has one piece, of width `2`, capped by `p` and `q`
in one order or the other. -/
theorem isomorphic_capped {δ : Interaction ι} {p q : ι} {Piece : ι → Prop} {width : ι → Nat}
    (hp : ¬ Piece p) (hq : ¬ Piece q) (hpq : p ≠ q)
    (hlink : ∀ l ∈ δ.links,
      PieceKind δ Piece width p q l.1 l.2 ∨ PieceKind δ Piece width p q l.2 l.1)
    (hcovw : ∀ m s, δ.instances[m]? = some s → Piece s → ∀ j < width s,
      (⟨m, j⟩ : Occurrence) ∈ δ.endpoints)
    (hcovc : ∀ m, δ.instances[m]? = some p ∨ δ.instances[m]? = some q →
      (⟨m, 0⟩ : Occurrence) ∈ δ.endpoints)
    {mp mq : Nat} (hmp : δ.instances[mp]? = some p) (hmq : δ.instances[mq]? = some q)
    (hup : ∀ m, δ.instances[m]? = some p → m = mp) (huq : ∀ m, δ.instances[m]? = some q → m = mq)
    (hinδ : ∀ l ∈ δ.links, l.1.inst < δ.instances.length)
    (hnd : δ.endpoints.Nodup) (hc : ∀ m < δ.instances.length, δ.Reaches 0 m) :
    ∃ w, Piece w ∧ width w = 2 ∧
      (Isomorphic (capped w p q) δ ∨ Isomorphic (capped w q p) δ) := by
  have kind : ∀ {o o' : Occurrence}, δ.Linked o o' →
      PieceKind δ Piece width p q o o' ∨ PieceKind δ Piece width p q o' o := by
    intro o o' h
    rcases h with h | h
    · exact hlink _ h
    · exact (hlink _ h).symm
  have notcap : ∀ {m : Nat} {s : ι}, δ.instances[m]? = some s → Piece s →
      (δ.instances[m]? = some p ∨ δ.instances[m]? = some q) → False := by
    intro m s hs hP hc'
    rcases hc' with hc' | hc' <;> rw [hs, Option.some.injEq] at hc' <;> subst hc'
    · exact hp hP
    · exact hq hP
  -- The partner of a cap is a position of a piece.
  have hcap : ∀ {m : Nat}, (δ.instances[m]? = some p ∨ δ.instances[m]? = some q) →
      ∃ x j s, δ.instances[x]? = some s ∧ Piece s ∧ j < width s ∧ δ.Linked ⟨x, j⟩ ⟨m, 0⟩ := by
    intro m hm
    obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints (hcovc m hm)
    rcases kind ho' with ⟨⟨s, hs, hP, -⟩, -, -⟩ | ⟨⟨s, hs, hP, hj⟩, -, -⟩
    · exact (notcap hs hP hm).elim
    · exact ⟨o'.inst, o'.pos, s, hs, hP, hj, ho'.symm⟩
  -- An end at a piece is linked to a cap; an end at a cap is at position `0`.
  have piece_end : ∀ {n k : Nat} {o' : Occurrence} {s : ι}, δ.Linked ⟨n, k⟩ o' →
      δ.instances[n]? = some s → Piece s →
      k < width s ∧ (o' = ⟨mp, 0⟩ ∨ o' = ⟨mq, 0⟩) := by
    intro n k o' s h hs hP
    rcases kind h with ⟨⟨s', hs', -, hk⟩, hc', h0⟩ | ⟨-, hc', -⟩
    · have hss : s = s' := Option.some.inj (hs.symm.trans hs')
      subst hss
      refine ⟨hk, ?_⟩
      rcases hc' with hc' | hc'
      · exact Or.inl (Occurrence.eq_mk (hup _ hc') h0)
      · exact Or.inr (Occurrence.eq_mk (huq _ hc') h0)
    · exact (notcap hs hP hc').elim
  have cap_end : ∀ {n k : Nat} {o' : Occurrence}, δ.Linked ⟨n, k⟩ o' →
      (δ.instances[n]? = some p ∨ δ.instances[n]? = some q) → k = 0 := by
    intro n k o' h hc'
    rcases kind h with ⟨⟨s, hs, hP, -⟩, -, -⟩ | ⟨-, -, h0⟩
    · exact (notcap hs hP hc').elim
    · exact h0
  obtain ⟨xp, jp, sp, hxp, hsp, hjp, hlp⟩ := hcap (Or.inl hmp)
  obtain ⟨xq, jq, sq, hxq, hsq, hjq, hlq⟩ := hcap (Or.inr hmq)
  have hmpq : mp ≠ mq := ne_of_label hpq hmp hmq
  -- Both caps are on one piece: otherwise the piece of `p` and `p` would be all of `δ`.
  have hx : xp = xq := by
    refine Classical.byContradiction fun hne => ?_
    have hall := mem_of_local [xp, mp] [(⟨0, jp⟩, ⟨1, 0⟩)] (by simp)
      (by
        intro l hl'
        rw [List.mem_singleton] at hl'
        subst hl'
        simpa [Occurrence.relabel] using hlp)
      (by
        intro o o' h ho
        rcases o with ⟨n, k⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · obtain ⟨-, h' | h'⟩ := piece_end h hxp hsp
          · subst h'
            have e := Linked.eq_of_linked hnd h.symm hlp.symm
            exact ⟨_, List.mem_singleton_self _, Or.inl (by simpa [Occurrence.relabel] using e)⟩
          · subst h'
            exact (hne (congrArg Occurrence.inst (Linked.eq_of_linked hnd h.symm hlq.symm))).elim
        · rcases cap_end h (Or.inl hmp) with rfl
          exact ⟨_, List.mem_singleton_self _, Or.inr (by simp [Occurrence.relabel])⟩)
      hnd hc (a := xp) (by simp) (lt_of_label hxp)
    have := hall mq (lt_of_label hmq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h
    · subst h
      exact notcap hxp hsp (Or.inr hmq)
    · exact hmpq h.symm
  subst hx
  have hss : sp = sq := Option.some.inj (hxp.symm.trans hxq)
  subst hss
  have hjpq : jp ≠ jq := by
    rintro rfl
    exact hmpq (congrArg Occurrence.inst (Linked.eq_of_linked hnd hlp hlq))
  -- Every position of the piece is `jp` or `jq`, so its width is `2`.
  have hpos : ∀ j < width sp, j = jp ∨ j = jq := by
    intro j hj
    obtain ⟨o', ho'⟩ := exists_linked_of_mem_endpoints (hcovw _ _ hxp hsp j hj)
    obtain ⟨-, h' | h'⟩ := piece_end ho' hxp hsp
    · subst h'
      exact Or.inl (congrArg Occurrence.pos (Linked.eq_of_linked hnd ho'.symm hlp.symm))
    · subst h'
      exact Or.inr (congrArg Occurrence.pos (Linked.eq_of_linked hnd ho'.symm hlq.symm))
  have hw : width sp = 2 := by
    rcases Nat.lt_or_ge (width sp) 3 with h | h
    · omega
    · have h0 := hpos 0 (by omega)
      have h1 := hpos 1 (by omega)
      have h2 := hpos 2 (by omega)
      omega
  -- The isomorphism, for either order of the caps.
  have final : ∀ {u v : ι} {m₁ m₂ : Nat}, δ.instances[m₁]? = some u →
      δ.instances[m₂]? = some v → u ≠ v →
      (δ.instances[m₁]? = some p ∨ δ.instances[m₁]? = some q) →
      (δ.instances[m₂]? = some p ∨ δ.instances[m₂]? = some q) →
      δ.Linked ⟨xp, 0⟩ ⟨m₁, 0⟩ → δ.Linked ⟨xp, 1⟩ ⟨m₂, 0⟩ → Isomorphic (capped sp u v) δ := by
    intro u v m₁ m₂ hm₁ hm₂ huv hc₁ hc₂ hl₁ hl₂
    have n₁ : xp ≠ m₁ := by
      rintro rfl
      exact notcap hxp hsp hc₁
    have n₂ : xp ≠ m₂ := by
      rintro rfl
      exact notcap hxp hsp hc₂
    have n₃ : m₁ ≠ m₂ := ne_of_label huv hm₁ hm₂
    refine isomorphic_of_local [xp, m₁, m₂] rfl ?_ (by simp) ?_ ?_ ?_ ?_ hinδ hnd hc
    · simp [n₁, n₂, n₃]
    · intro i hi
      match i, hi with
      | 0, _ => simpa [capped] using hxp
      | 1, _ => simpa [capped] using hm₁
      | 2, _ => simpa [capped] using hm₂
    · intro l hl
      simp only [capped, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp
    · intro l hl
      simp only [capped, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simpa [Occurrence.relabel] using hl₁
      · simpa [Occurrence.relabel] using hl₂
    · intro o o' h ho
      rcases o with ⟨n, k⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · have hk := (piece_end h hxp hsp).1
        rw [hw] at hk
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact ⟨(⟨0, 0⟩, ⟨1, 0⟩), by simp [capped], Or.inl (by simp [Occurrence.relabel])⟩
        · exact ⟨(⟨0, 1⟩, ⟨2, 0⟩), by simp [capped], Or.inl (by simp [Occurrence.relabel])⟩
      · rcases cap_end h hc₁ with rfl
        exact ⟨(⟨0, 0⟩, ⟨1, 0⟩), by simp [capped], Or.inr (by simp [Occurrence.relabel])⟩
      · rcases cap_end h hc₂ with rfl
        exact ⟨(⟨0, 1⟩, ⟨2, 0⟩), by simp [capped], Or.inr (by simp [Occurrence.relabel])⟩
  refine ⟨sp, hsp, hw, ?_⟩
  rcases (by omega : (jp = 0 ∧ jq = 1) ∨ (jp = 1 ∧ jq = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (final hmp hmq hpq (Or.inl hmp) (Or.inr hmq) hlp hlq)
  · exact Or.inr (final hmq hmp (Ne.symm hpq) (Or.inr hmq) (Or.inl hmp) hlq hlp)

end Shapes

end Examples

end TranscendentalSyntax
