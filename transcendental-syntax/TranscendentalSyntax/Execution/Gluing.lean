import TranscendentalSyntax.Execution.Restriction
import TranscendentalSyntax.Terms.Unification.FreshVariables

/-!
# Gluing copies of the sides of cut links to the literals of a clause

Let `δ` be an accepted interaction and `e` an index of the programme. For each position `p` of
the clause of `e` that holds a literal, cut a bridge `cut p` of `δ`, keep the side of one of its
ends, the *target* `target p`, and link the literal at `p` to a copy of the target. When each
target holds a literal of the other sign whose argument is a variable that occurs at no other
literal of its instance (`GlueAt`), the result is accepted (`glue_accepted`): each new equation
binds a variable that occurs nowhere else.

* **The copies** (`Interaction.copies`): instance `0` is an instance of `e`, and instance `m` of
  copy `p`, for each position `p < L`, is instance `copyInst N p m = 1 + N * p + m`, where `N` is
  the number of instances of `δ`. Copy `p` has every link of `δ` other than `cut p`, and position
  `p` of instance `0` is linked to copy `p` of `target p`, when there is one.
* **The glued interaction** (`Interaction.glue`) is the restriction of the copies
  (`Interaction.restrict`, in `Execution/Restriction.lean`) to instance `0` and, in each copy
  `p` with a target, the side of the target without `cut p` (`GlueSide`). This set is closed
  under the links of the copies, and the cut link of copy `p` is the only link of `δ` that leaves
  its side, so every literal kept is linked.
* **Solvability** is the lemma on equations that bind fresh variables
  (`FiniteUnification.solves_append_fresh`): the copies of the equations of `δ` are solved by a
  solution of `δ` read back along the copies, and each new equation binds the variable of its
  target, renamed into its copy.
* **Instances** (`glue_mem_cases`, `glue_getElem?_copy`, `countP_glue_pos`,
  `two_le_countP_glue`): the glued interaction holds `e` and, for each copy with a target, the
  instances of the side of the target; an instance of `δ` on the sides of two copies appears
  twice.

This is the interaction of the proof of Theorem 5.7(3) (LOG-052), step (b), in Paper III (Logic)
at main 1bc4e5e9: "Link a copy of `Γ_i` to each literal of `E`, where `i` is its leaf. The result
is accepted, as each new equation binds a variable of a block test that occurs nowhere else"; and
of step (b) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed in Paper
III Section 5.6. No source states the construction separately.

Core declarations used: `Interaction.restrict`, `Interaction.accepted_restrict`,
`Interaction.restrict_getElem?`, `Interaction.exists_rank_eq_of_lt_restrict`,
`Interaction.LinkClosed`, `Interaction.reaches_removeLink_iff`,
`Interaction.IsBridge.not_reaches_removeLink`, `rank`, `rank_injective` (from `Restriction`);
`FiniteUnification.solves_append_fresh` (from `FreshVariables`); `Interaction.endpoints_nodup_iff`,
`Interaction.link_eq_of_mem`, `Interaction.mem_equations`, `Interaction.Admissible`,
`Term.absent_subst_var`, `Term.subst_rename`, `renameSlots_slot`, `slot_inj`.
-/

namespace TranscendentalSyntax

universe u v

/-- **Two different indices that hold entries with a property make the count at least `2`.** -/
theorem two_le_countP {α : Type u} {f : α → Bool} :
    ∀ {l : List α} {k k' : Nat} {x x' : α}, k ≠ k' → l[k]? = some x → l[k']? = some x' →
      f x = true → f x' = true → 2 ≤ l.countP f
  | [], _, _, _, _, _, hk, _, _, _ => by simp at hk
  | y :: l, k, k', x, x', hne, hk, hk', hx, hx' => by
    rw [List.countP_cons]
    cases k with
    | zero =>
      cases k' with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        simp only [List.getElem?_cons_succ] at hk'
        have := List.countP_pos_iff.2 ⟨x', List.mem_of_getElem? hk', hx'⟩
        simp only [hx, ↓reduceIte]
        omega
    | succ j =>
      cases k' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk'
        subst hk'
        simp only [List.getElem?_cons_succ] at hk
        have := List.countP_pos_iff.2 ⟨x, List.mem_of_getElem? hk, hx⟩
        simp only [hx', ↓reduceIte]
        omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hk hk'
        have := two_le_countP (fun h => hne (by rw [h])) hk hk' hx hx'
        omega

namespace Interaction

variable {ι : Type u} {Symbol : Type v}

/-! ## Copies -/

/-- Instance `m` of copy `p`, after one instance and `p` copies of `N` instances. -/
def copyInst (N p m : Nat) : Nat := 1 + N * p + m

theorem copyInst_ne_zero (N p m : Nat) : copyInst N p m ≠ 0 := by
  unfold copyInst
  omega

theorem copyInst_inj {N p p' m m' : Nat} (hm : m < N) (hm' : m' < N)
    (h : copyInst N p m = copyInst N p' m') : p = p' ∧ m = m' := by
  unfold copyInst at h
  rcases Nat.lt_trichotomy p p' with hp | rfl | hp
  · have := Nat.mul_le_mul_left N hp
    rw [Nat.mul_succ] at this
    omega
  · exact ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_left N hp
    rw [Nat.mul_succ] at this
    omega

theorem relabel_copyInst_inj {N p p' : Nat} {o o' : Occurrence} (ho : o.inst < N)
    (ho' : o'.inst < N) (h : o.relabel (copyInst N p) = o'.relabel (copyInst N p')) :
    p = p' ∧ o = o' := by
  cases o
  cases o'
  simp only [Occurrence.relabel, Occurrence.mk.injEq] at h ho ho' ⊢
  obtain ⟨hp, hm⟩ := copyInst_inj ho ho' h.1
  exact ⟨hp, hm, h.2⟩

/-- Copy `p` of a link. -/
def copyLink (N p : Nat) (l : Link) : Link :=
  (l.1.relabel (copyInst N p), l.2.relabel (copyInst N p))

/-- The links of the copies of `δ`: in copy `p`, every link of `δ` other than `cut p`. -/
def copyLinks (δ : Interaction ι) (L : Nat) (cut : Nat → Link) : List Link :=
  (List.range L).flatMap fun p =>
    (δ.links.filter fun l => decide (l ≠ cut p)).map (copyLink δ.instances.length p)

/-- The new links: position `p` of instance `0` to copy `p` of `target p`. -/
def newLinks (δ : Interaction ι) (L : Nat) (target : Nat → Option Occurrence) : List Link :=
  (List.range L).filterMap fun p =>
    (target p).map fun o => (⟨0, p⟩, o.relabel (copyInst δ.instances.length p))

/-- **Copies of `δ` hung on an instance of `e`**: instance `0` is an instance of `e`, and instance
`m` of copy `p`, for `p < L`, is instance `copyInst N p m`. Copy `p` has every link of `δ` but
`cut p`, and position `p` of instance `0` is linked to copy `p` of `target p`, if any. -/
def copies (δ : Interaction ι) (e : ι) (L : Nat) (cut : Nat → Link)
    (target : Nat → Option Occurrence) : Interaction ι where
  instances := e :: (List.range L).flatMap fun _ => δ.instances
  links := δ.copyLinks L cut ++ δ.newLinks L target

/-- The instances kept from the copies: instance `0`, and in each copy `p` with a target, the
side of the target without `cut p`. -/
def GlueSide (δ : Interaction ι) (L : Nat) (cut : Nat → Link) (target : Nat → Option Occurrence)
    (n : Nat) : Prop :=
  n = 0 ∨ ∃ p < L, ∃ o, target p = some o ∧ ∃ m < δ.instances.length,
    n = copyInst δ.instances.length p m ∧ (δ.removeLink (cut p)).Reaches o.inst m

open Classical in
/-- **The glued interaction**: the copies of `δ` hung on an instance of `e`, restricted to
instance `0` and the sides of the targets (`GlueSide`). -/
noncomputable def glue (δ : Interaction ι) (e : ι) (L : Nat) (cut : Nat → Link)
    (target : Nat → Option Occurrence) : Interaction ι :=
  (δ.copies e L cut target).restrict (GlueSide δ L cut target)

section Copies

variable {δ : Interaction ι} {e : ι} {L : Nat} {cut : Nat → Link}
  {target : Nat → Option Occurrence}

private theorem length_flatMap_range_const {α : Type u} (l : List α) (n : Nat) :
    ((List.range n).flatMap fun _ => l).length = l.length * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
      Nat.mul_succ]

private theorem getElem?_flatMap_range_const {α : Type u} (l : List α) {n c m : Nat}
    (hc : c < n) (hm : m < l.length) :
    ((List.range n).flatMap fun _ => l)[l.length * c + m]? = l[m]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases h : c < n
    · have hle : l.length * (c + 1) ≤ l.length * n := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at hle
      rw [List.getElem?_append_left (by rw [length_flatMap_range_const]; omega), ih h]
    · have hcn : c = n := by omega
      subst hcn
      rw [List.getElem?_append_right (by rw [length_flatMap_range_const]; omega),
        length_flatMap_range_const, show l.length * c + m - l.length * c = m by omega]

theorem copies_length :
    (δ.copies e L cut target).instances.length = 1 + δ.instances.length * L := by
  simp only [copies, List.length_cons, length_flatMap_range_const]
  omega

theorem copies_getElem?_zero : (δ.copies e L cut target).instances[0]? = some e := rfl

theorem copies_getElem?_copy {p m : Nat} (hp : p < L) (hm : m < δ.instances.length) :
    (δ.copies e L cut target).instances[copyInst δ.instances.length p m]? = δ.instances[m]? := by
  show (e :: (List.range L).flatMap fun _ => δ.instances)[1 + δ.instances.length * p + m]? = _
  rw [show 1 + δ.instances.length * p + m = (δ.instances.length * p + m) + 1 by omega,
    List.getElem?_cons_succ, getElem?_flatMap_range_const _ hp hm]

/-- An instance of the copies is `e`, at `0`, or an instance of `δ`, in some copy. -/
theorem copies_getElem?_cases {n : Nat} {i : ι}
    (h : (δ.copies e L cut target).instances[n]? = some i) :
    (n = 0 ∧ i = e) ∨ ∃ p < L, ∃ m < δ.instances.length, n = copyInst δ.instances.length p m ∧
      δ.instances[m]? = some i := by
  cases n with
  | zero =>
    rw [copies_getElem?_zero, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | succ k =>
    right
    have hlt : k < δ.instances.length * L := by
      have := (List.getElem?_eq_some_iff.1 h).1
      rw [copies_length] at this
      omega
    have hN : 0 < δ.instances.length := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.zero_mul] at hlt
      exact Nat.not_lt_zero _ hlt
    have hq : k / δ.instances.length < L :=
      (Nat.div_lt_iff_lt_mul hN).2 (by rw [Nat.mul_comm]; exact hlt)
    have hm : k % δ.instances.length < δ.instances.length := Nat.mod_lt _ hN
    have hk : k + 1 = copyInst δ.instances.length (k / δ.instances.length)
        (k % δ.instances.length) := by
      unfold copyInst
      have := Nat.div_add_mod k δ.instances.length
      omega
    refine ⟨_, hq, _, hm, hk, ?_⟩
    rw [← copies_getElem?_copy (e := e) (cut := cut) (target := target) hq hm, ← hk]
    exact h

theorem item_copies_copy (P : ι → Clause Symbol) {p : Nat} (hp : p < L) {o : Occurrence}
    (ho : o.inst < δ.instances.length) :
    (δ.copies e L cut target).item P (o.relabel (copyInst δ.instances.length p)) =
      δ.item P o := by
  simp only [item, Occurrence.relabel_inst, Occurrence.relabel_pos, copies_getElem?_copy hp ho]

theorem literal_copies_copy (P : ι → Clause Symbol) {p : Nat} (hp : p < L) {o : Occurrence}
    (ho : o.inst < δ.instances.length) :
    (δ.copies e L cut target).literal P (o.relabel (copyInst δ.instances.length p)) =
      δ.literal P o := by
  simp only [literal, item_copies_copy P hp ho]

theorem literal_copies_zero (P : ι → Clause Symbol) (q : Nat) :
    (δ.copies e L cut target).literal P ⟨0, q⟩ = ((P e)[q]?).bind Item.literal? := by
  simp only [literal, item]
  rfl

theorem mem_copyLinks {l' : Link} :
    l' ∈ δ.copyLinks L cut ↔
      ∃ p < L, ∃ l ∈ δ.links, l ≠ cut p ∧ copyLink δ.instances.length p l = l' := by
  simp only [copyLinks, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, l, ⟨hl, hne⟩, rfl⟩
    exact ⟨p, hp, l, hl, hne, rfl⟩
  · rintro ⟨p, hp, l, hl, hne, rfl⟩
    exact ⟨p, hp, l, ⟨hl, hne⟩, rfl⟩

theorem mem_newLinks {l' : Link} :
    l' ∈ δ.newLinks L target ↔
      ∃ p < L, ∃ o, target p = some o ∧ (⟨0, p⟩, o.relabel (copyInst δ.instances.length p)) = l' := by
  simp only [newLinks, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]

theorem mem_copies_links {l' : Link} :
    l' ∈ (δ.copies e L cut target).links ↔ l' ∈ δ.copyLinks L cut ∨ l' ∈ δ.newLinks L target :=
  List.mem_append

/-- **The kept instances of a copy**: `copyInst N p m` is kept exactly when `p` has a target and
`m` lies on its side. -/
theorem glueSide_copyInst {p m : Nat} (hp : p < L) (hm : m < δ.instances.length) :
    GlueSide δ L cut target (copyInst δ.instances.length p m) ↔
      ∃ o, target p = some o ∧ (δ.removeLink (cut p)).Reaches o.inst m := by
  constructor
  · rintro (h | ⟨p', -, o, ho, m', hm', h, hr⟩)
    · exact absurd h (copyInst_ne_zero _ _ _)
    · obtain ⟨rfl, rfl⟩ := copyInst_inj hm hm' h
      exact ⟨o, ho, hr⟩
  · rintro ⟨o, ho, hr⟩
    exact Or.inr ⟨p, hp, o, ho, m, hm, rfl, hr⟩

end Copies

/-! ## The glued interaction is accepted -/

/-- **What gluing needs at a position `p` of `e`**, with the cut link `l` and the target `o`: `l`
is a bridge of `δ` with the end `o`; position `p` of `e` holds a literal `a` whose symbol is
selected, with the symbol of the literal `b` at `o` and the other sign; and the argument of `b` is
a variable `y` that occurs at no other literal of the instance of `o`. -/
structure GlueAt (P : ι → Clause Symbol) (A : Symbol → Prop) (δ : Interaction ι) (e : ι)
    (p : Nat) (l : Link) (o : Occurrence) : Prop where
  mem : l ∈ δ.links
  bridge : δ.IsBridge l
  end_eq : o = l.1 ∨ o = l.2
  literal : ∃ a b y, (P e)[p]? = some (.literal a) ∧ δ.literal P o = some b ∧ A a.symbol ∧
    a.sign ≠ b.sign ∧ a.symbol = b.symbol ∧ b.arg = .var y ∧
    ∀ q, q ≠ o.pos → ∀ b', δ.literal P ⟨o.inst, q⟩ = some b' → Term.Absent y b'.arg

section Accepted

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion} {δ : Interaction ι}
  {e : ι} {L : Nat} {cut : Nat → Link} {target : Nat → Option Occurrence}

theorem GlueAt.inst_lt {p : Nat} {l : Link} {o : Occurrence} (hδ : δ.Admissible P A)
    (h : GlueAt P A δ e p l o) : o.inst < δ.instances.length := by
  have := hδ.inst_lt_of_mem_links h.mem
  rcases h.end_eq with rfl | rfl
  · exact this.1
  · exact this.2

/-- In a copy `p` with a target, a kept instance lies on the side of the target. -/
theorem copies_linkClosed (hδ : δ.Admissible P A)
    (hat : ∀ p < L, ∀ o, target p = some o → GlueAt P A δ e p (cut p) o) :
    (δ.copies e L cut target).LinkClosed (GlueSide δ L cut target) := by
  intro l' hl'
  rcases mem_copies_links.1 hl' with hl' | hl'
  · obtain ⟨p, hp, l, hl, hne, rfl⟩ := mem_copyLinks.1 hl'
    have hlt := hδ.inst_lt_of_mem_links hl
    simp only [copyLink, Occurrence.relabel_inst]
    rw [glueSide_copyInst hp hlt.1, glueSide_copyInst hp hlt.2]
    constructor
    · rintro ⟨o, ho, hr⟩
      exact ⟨o, ho, (reaches_removeLink_iff hl hne).1 hr⟩
    · rintro ⟨o, ho, hr⟩
      exact ⟨o, ho, (reaches_removeLink_iff hl hne).2 hr⟩
  · obtain ⟨p, hp, o, ho, rfl⟩ := mem_newLinks.1 hl'
    have hlt := (hat p hp o ho).inst_lt hδ
    simp only [Occurrence.relabel_inst]
    rw [glueSide_copyInst hp hlt]
    exact ⟨fun _ => ⟨o, ho, .refl _⟩, fun _ => Or.inl rfl⟩

/-- Every kept instance is reached from instance `0` in the copies. -/
theorem copies_reaches :
    ∀ n < (δ.copies e L cut target).instances.length, GlueSide δ L cut target n →
      (δ.copies e L cut target).Reaches 0 n := by
  rintro n - (rfl | ⟨p, hp, o, ho, m, -, rfl, hr⟩)
  · exact .refl _
  · have h0 : (δ.copies e L cut target).Reaches 0 (copyInst δ.instances.length p o.inst) :=
      .single ⟨_, mem_copies_links.2 (Or.inr (mem_newLinks.2 ⟨p, hp, o, ho, rfl⟩)),
        Or.inl ⟨rfl, rfl⟩⟩
    refine h0.trans (hr.map (copyInst δ.instances.length p) fun {a b} hab => ?_)
    obtain ⟨l, hl, hne, hj⟩ := adjacent_removeLink.1 hab
    refine ⟨copyLink δ.instances.length p l,
      mem_copies_links.2 (Or.inl (mem_copyLinks.2 ⟨p, hp, l, hl, hne, rfl⟩)), ?_⟩
    simp only [copyLink, Occurrence.relabel_inst]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- The links of the copies join complementary literals whose symbol is selected. -/
theorem copies_complementary (hδ : δ.Admissible P A)
    (hat : ∀ p < L, ∀ o, target p = some o → GlueAt P A δ e p (cut p) o) :
    ∀ l ∈ (δ.copies e L cut target).links, ∃ a b,
      (δ.copies e L cut target).literal P l.1 = some a ∧
      (δ.copies e L cut target).literal P l.2 = some b ∧ A a.symbol ∧ a.Complementary b := by
  intro l' hl'
  rcases mem_copies_links.1 hl' with hl' | hl'
  · obtain ⟨p, hp, l, hl, -, rfl⟩ := mem_copyLinks.1 hl'
    have hlt := hδ.inst_lt_of_mem_links hl
    obtain ⟨a, b, ha, hb, hA, hab⟩ := hδ.complementary l hl
    exact ⟨a, b, by rw [copyLink, literal_copies_copy P hp hlt.1]; exact ha,
      by rw [copyLink, literal_copies_copy P hp hlt.2]; exact hb, hA, hab⟩
  · obtain ⟨p, hp, o, ho, rfl⟩ := mem_newLinks.1 hl'
    have hg := hat p hp o ho
    obtain ⟨a, b, y, ha, hb, hA, hs, hsym, hy, -⟩ := hg.literal
    refine ⟨a, b, ?_, ?_, hA, hs, hsym, Term.var, fun _ => a.arg, ?_⟩
    · rw [literal_copies_zero, ha]
      rfl
    · rw [literal_copies_copy P hp (hg.inst_lt hδ), hb]
    · rw [hy, Term.subst_id]
      rfl

/-- The links of the copies are disjoint. -/
theorem copies_disjoint (hδ : δ.Admissible P A)
    (hat : ∀ p < L, ∀ o, target p = some o → GlueAt P A δ e p (cut p) o) :
    (δ.copies e L cut target).endpoints.Nodup := by
  have hlt : ∀ l ∈ δ.links, l.1.inst < δ.instances.length ∧ l.2.inst < δ.instances.length :=
    fun l hl => hδ.inst_lt_of_mem_links hl
  have hnd := endpoints_nodup_iff.1 hδ.disjoint
  rw [endpoints_nodup_iff]
  constructor
  · intro l' hl'
    rcases mem_copies_links.1 hl' with hl' | hl'
    · obtain ⟨p, -, l, hl, -, rfl⟩ := mem_copyLinks.1 hl'
      exact fun h => hnd.1 l hl (relabel_copyInst_inj (hlt l hl).1 (hlt l hl).2 h).2
    · obtain ⟨p, -, o, -, rfl⟩ := mem_newLinks.1 hl'
      intro h
      have := congrArg Occurrence.inst h
      exact copyInst_ne_zero _ _ _ this.symm
  · show (δ.copyLinks L cut ++ δ.newLinks L target).Pairwise _
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · -- inside the copies
      rw [copyLinks, List.pairwise_flatMap]
      refine ⟨fun p _ => ?_, ?_⟩
      · rw [List.pairwise_map]
        refine (hnd.2.sublist List.filter_sublist).imp_of_mem fun {l l'} hl hl' hd => ?_
        have h₁ := hlt l (List.mem_filter.1 hl).1
        have h₂ := hlt l' (List.mem_filter.1 hl').1
        simp only [copyLink]
        exact ⟨fun h => hd.1 (relabel_copyInst_inj h₁.1 h₂.1 h).2,
          fun h => hd.2.1 (relabel_copyInst_inj h₁.1 h₂.2 h).2,
          fun h => hd.2.2.1 (relabel_copyInst_inj h₁.2 h₂.1 h).2,
          fun h => hd.2.2.2 (relabel_copyInst_inj h₁.2 h₂.2 h).2⟩
      · refine List.pairwise_lt_range.imp_of_mem fun {p p'} _ _ hpp' => ?_
        intro x hx y hy
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx hy
        obtain ⟨l, ⟨hl, -⟩, rfl⟩ := hx
        obtain ⟨l', ⟨hl', -⟩, rfl⟩ := hy
        have h₁ := hlt l hl
        have h₂ := hlt l' hl'
        simp only [copyLink]
        exact ⟨fun h => Nat.ne_of_lt hpp' (relabel_copyInst_inj h₁.1 h₂.1 h).1,
          fun h => Nat.ne_of_lt hpp' (relabel_copyInst_inj h₁.1 h₂.2 h).1,
          fun h => Nat.ne_of_lt hpp' (relabel_copyInst_inj h₁.2 h₂.1 h).1,
          fun h => Nat.ne_of_lt hpp' (relabel_copyInst_inj h₁.2 h₂.2 h).1⟩
    · -- among the new links
      rw [newLinks, List.pairwise_filterMap]
      refine List.pairwise_lt_range.imp_of_mem fun {p p'} hp hp' hpp' => ?_
      intro x hx y hy
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hx
      obtain ⟨o', ho', rfl⟩ := Option.map_eq_some_iff.1 hy
      have h₁ := (hat p (List.mem_range.1 hp) o ho).inst_lt hδ
      have h₂ := (hat p' (List.mem_range.1 hp') o' ho').inst_lt hδ
      refine ⟨fun h => Nat.ne_of_lt hpp' (Occurrence.mk.inj h).2, fun h => ?_, fun h => ?_,
        fun h => Nat.ne_of_lt hpp' (relabel_copyInst_inj h₁ h₂ h).1⟩
      · exact copyInst_ne_zero _ _ _ (congrArg Occurrence.inst h).symm
      · exact copyInst_ne_zero _ _ _ (congrArg Occurrence.inst h)
    · -- the copies against the new links
      intro x hx y hy
      obtain ⟨p, -, l, hl, hne, rfl⟩ := mem_copyLinks.1 hx
      obtain ⟨p', hp', o, ho, rfl⟩ := mem_newLinks.1 hy
      have hg := hat p' hp' o ho
      have h₁ := hlt l hl
      have h₂ := hg.inst_lt hδ
      have hcut : ∀ x : Occurrence, x.inst < δ.instances.length → (x = l.1 ∨ x = l.2) →
          x.relabel (copyInst δ.instances.length p) ≠
            o.relabel (copyInst δ.instances.length p') := by
        intro x hx hxl h
        obtain ⟨rfl, rfl⟩ := relabel_copyInst_inj hx h₂ h
        exact hne (link_eq_of_mem hδ.disjoint hl hg.mem hxl hg.end_eq)
      simp only [copyLink]
      refine ⟨fun h => copyInst_ne_zero _ _ _ (congrArg Occurrence.inst h),
        hcut _ h₁.1 (Or.inl rfl), fun h => copyInst_ne_zero _ _ _ (congrArg Occurrence.inst h),
        hcut _ h₁.2 (Or.inr rfl)⟩

/-- **The copies are solvable**: the copies of the equations of `δ` are solved by a solution of
`δ` read back along the copies, and each new equation binds the variable of its target, renamed
into its copy, which occurs nowhere else. -/
theorem copies_solvable (hδ : δ.Accepted P A c)
    (hat : ∀ p < L, ∀ o, target p = some o → GlueAt P A δ e p (cut p) o) :
    (δ.copies e L cut target).Solvable P := by
  obtain ⟨θ, hθ⟩ := hδ.solvable
  have had := hδ.admissible
  have hθ₀ : ∀ (t : Term Symbol) (p m : Nat), m < δ.instances.length →
      (t.rename (slot (copyInst δ.instances.length p m))).subst
          (fun v => θ (renameSlots (fun n => (n - 1) % δ.instances.length) v)) =
        (t.rename (slot m)).subst θ := by
    intro t p m hm
    rw [Term.subst_rename, Term.subst_rename]
    have hmod : (copyInst δ.instances.length p m - 1) % δ.instances.length = m := by
      unfold copyInst
      rw [show 1 + δ.instances.length * p + m - 1 = m + δ.instances.length * p by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
    simp only [renameSlots_slot, hmod]
  have hcopyArg : ∀ p < L, ∀ o : Occurrence, o.inst < δ.instances.length →
      (δ.copies e L cut target).argument P (o.relabel (copyInst δ.instances.length p)) =
        (δ.literal P o).map fun a => a.arg.rename (slot (copyInst δ.instances.length p o.inst)) := by
    intro p hp o ho
    simp only [argument, literal_copies_copy P hp ho, Occurrence.relabel_inst]
  have heq : (δ.copies e L cut target).equations P =
      ({ δ.copies e L cut target with links := δ.copyLinks L cut } : Interaction ι).equations P ++
        ({ δ.copies e L cut target with links := δ.newLinks L target } :
          Interaction ι).equations P := by
    unfold equations
    rw [show (δ.copies e L cut target).links = δ.copyLinks L cut ++ δ.newLinks L target from rfl,
      List.filterMap_append]
    rfl
  -- the old equations, copied
  have h₀ : FiniteUnification.Solves
      (({ δ.copies e L cut target with links := δ.copyLinks L cut } : Interaction ι).equations P)
      (fun v => θ (renameSlots (fun n => (n - 1) % δ.instances.length) v)) := by
    rintro ⟨s, t⟩ he
    obtain ⟨l', hl', h1, h2⟩ := mem_equations.1 he
    obtain ⟨p, hp, l, hl, -, rfl⟩ := mem_copyLinks.1 hl'
    have hlt := had.inst_lt_of_mem_links hl
    have h1' : (δ.copies e L cut target).argument P _ = _ := h1
    have h2' : (δ.copies e L cut target).argument P _ = _ := h2
    rw [copyLink, hcopyArg p hp _ hlt.1] at h1'
    rw [copyLink, hcopyArg p hp _ hlt.2] at h2'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h1'
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h2'
    show Term.subst _ _ = Term.subst _ _
    rw [hθ₀ _ _ _ hlt.1, hθ₀ _ _ _ hlt.2]
    exact hθ _ (mem_equations_of_mem_links hl (by rw [argument, ha]; rfl)
      (by rw [argument, hb]; rfl))
  -- the new equations bind fresh variables
  have hnew : ∀ q ∈ ({ δ.copies e L cut target with links := δ.newLinks L target } :
      Interaction ι).equations P,
      ∃ p < L, ∃ o, target p = some o ∧ ∃ a b y, (P e)[p]? = some (.literal a) ∧
        δ.literal P o = some b ∧ b.arg = .var y ∧
        (∀ q', q' ≠ o.pos → ∀ b', δ.literal P ⟨o.inst, q'⟩ = some b' → Term.Absent y b'.arg) ∧
        q = (a.arg.rename (slot 0), .var (slot (copyInst δ.instances.length p o.inst) y)) := by
    rintro ⟨s, t⟩ he
    obtain ⟨l', hl', h1, h2⟩ := mem_equations.1 he
    obtain ⟨p, hp, o, ho, rfl⟩ := mem_newLinks.1 hl'
    have hg := hat p hp o ho
    obtain ⟨a, b, y, ha, hb, -, -, -, hy, hfresh⟩ := hg.literal
    refine ⟨p, hp, o, ho, a, b, y, ha, hb, hy, hfresh, ?_⟩
    have e1 : (δ.copies e L cut target).argument P ⟨0, p⟩ = some (a.arg.rename (slot 0)) := by
      simp only [argument, literal_copies_zero, ha]
      rfl
    have e2 : (δ.copies e L cut target).argument P (o.relabel (copyInst δ.instances.length p)) =
        some (.var (slot (copyInst δ.instances.length p o.inst) y)) := by
      rw [hcopyArg p hp o (hg.inst_lt had), hb, Option.map_some, hy]
      rfl
    have h1' : (δ.copies e L cut target).argument P _ = _ := h1
    have h2' : (δ.copies e L cut target).argument P _ = _ := h2
    rw [e1, Option.some.injEq] at h1'
    rw [e2, Option.some.injEq] at h2'
    simp only at h1' h2'
    subst h1' h2'
    rfl
  show ∃ ρ : Nat → Term Symbol, FiniteUnification.Solves ((δ.copies e L cut target).equations P) ρ
  rw [heq]
  refine FiniteUnification.solves_append_fresh h₀ fun q hq => ?_
  obtain ⟨p, hp, o, ho, a, b, y, ha, hb, hy, hfresh, rfl⟩ := hnew q hq
  have hgo := (hat p hp o ho).inst_lt had
  refine ⟨slot (copyInst δ.instances.length p o.inst) y, rfl, ?_, ?_⟩
  · -- the bound variable occurs in no old equation
    rintro ⟨s, t⟩ he
    obtain ⟨l', hl', h1, h2⟩ := mem_equations.1 he
    obtain ⟨p', hp', l, hl, hne, rfl⟩ := mem_copyLinks.1 hl'
    have hlt := had.inst_lt_of_mem_links hl
    have key : ∀ x : Occurrence, (x = l.1 ∨ x = l.2) → x.inst < δ.instances.length → ∀ r,
        (δ.copies e L cut target).argument P (x.relabel (copyInst δ.instances.length p')) =
          some r → Term.Absent (slot (copyInst δ.instances.length p o.inst) y) r := by
      intro x hx hxN r hr
      rw [hcopyArg p' hp' x hxN] at hr
      obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hr
      refine Term.absent_subst_var fun z hz hzs => ?_
      obtain ⟨hpp, hzy⟩ := slot_inj.1 hzs
      obtain ⟨hpp', hm⟩ := copyInst_inj hxN hgo hpp
      have hpos : x.pos ≠ o.pos := by
        intro hpos'
        have hxo : x = o := Occurrence.eq_mk hm hpos'
        rw [hpp'] at hne
        exact hne (link_eq_of_mem had.disjoint hl (hat p hp o ho).mem (hxo ▸ hx)
          (hat p hp o ho).end_eq)
      have hx' : (⟨o.inst, x.pos⟩ : Occurrence) = x := (Occurrence.eq_mk hm rfl).symm
      rw [hzy] at hz
      exact hz (hfresh x.pos hpos b' (hx' ▸ hb'))
    exact ⟨key _ (Or.inl rfl) hlt.1 _ h1, key _ (Or.inr rfl) hlt.2 _ h2⟩
  · -- nor in the left side of a new equation; and it is bound by one equation only
    intro q' hq'
    obtain ⟨p', hp', o', ho', a', b', y', ha', -, -, -, rfl⟩ := hnew q' hq'
    have hgo' := (hat p' hp' o' ho').inst_lt had
    refine ⟨Term.absent_subst_var fun z _ hzs =>
      copyInst_ne_zero δ.instances.length p o.inst (slot_inj.1 hzs).1.symm, fun h2 => ?_⟩
    have hv := Term.var.inj h2
    obtain ⟨hpp, -⟩ := slot_inj.1 hv
    obtain ⟨hpp', -⟩ := copyInst_inj hgo' hgo hpp
    subst hpp'
    rw [ha, Option.some.injEq, Item.literal.injEq] at ha'
    rw [ha']

/-- Every literal kept is linked whenever the completion requires it. -/
theorem copies_complete (hδ : δ.Accepted P A c)
    (hat : ∀ p < L, ∀ o, target p = some o → GlueAt P A δ e p (cut p) o)
    (hreq : ∀ p a, (P e)[p]? = some (.literal a) → c.Requires P A a → p < L ∧ target p ≠ none) :
    ∀ o a, (δ.copies e L cut target).literal P o = some a → GlueSide δ L cut target o.inst →
      c.Requires P A a → o ∈ (δ.copies e L cut target).endpoints := by
  rintro ⟨n, q⟩ a ho hS hr
  rcases hS with h0 | ⟨p, hp, ot, hot, m, hm, hn, hside⟩
  · -- a literal of the clause `e`
    simp only at h0
    subst h0
    rw [literal_copies_zero] at ho
    obtain ⟨x, hx, hxa⟩ := Option.bind_eq_some_iff.1 ho
    have hxl : x = .literal a := by
      cases x with
      | term t => simp at hxa
      | literal b =>
        simp only [Item.literal?_literal, Option.some.injEq] at hxa
        rw [hxa]
    rw [hxl] at hx
    obtain ⟨hpL, htarget⟩ := hreq q a hx hr
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 htarget
    exact mem_endpoints.2 ⟨_, mem_copies_links.2 (Or.inr (mem_newLinks.2 ⟨q, hpL, o, ho, rfl⟩)),
      Or.inl rfl⟩
  · -- a literal of a copy
    simp only at hn
    subst hn
    have hrel : (⟨copyInst δ.instances.length p m, q⟩ : Occurrence) =
        (⟨m, q⟩ : Occurrence).relabel (copyInst δ.instances.length p) := rfl
    rw [hrel, literal_copies_copy P hp hm] at ho
    obtain ⟨l, hl, hol⟩ := mem_endpoints.1 (hδ.complete _ a ho hr)
    rw [hrel]
    by_cases hne : l = cut p
    · -- the cut link: the literal is the target, linked to the clause
      subst hne
      have hg := hat p hp ot hot
      have hnot := hg.bridge.not_reaches_removeLink hδ.admissible.connected
      have hmo : (⟨m, q⟩ : Occurrence) = ot := by
        rcases hol with h1 | h1 <;> rcases hg.end_eq with h2 | h2
        · rw [h1, h2]
        · have hm1 : m = (cut p).1.inst := congrArg Occurrence.inst h1
          rw [h2, hm1] at hside
          exact absurd hside.symm hnot
        · have hm1 : m = (cut p).2.inst := congrArg Occurrence.inst h1
          rw [h2, hm1] at hside
          exact absurd hside hnot
        · rw [h1, h2]
      rw [hmo]
      exact mem_endpoints.2 ⟨_, mem_copies_links.2 (Or.inr (mem_newLinks.2 ⟨p, hp, ot, hot, rfl⟩)),
        Or.inr rfl⟩
    · refine mem_endpoints.2 ⟨copyLink δ.instances.length p l,
        mem_copies_links.2 (Or.inl (mem_copyLinks.2 ⟨p, hp, l, hl, hne, rfl⟩)), ?_⟩
      rcases hol with h | h
      · exact Or.inl (by rw [copyLink, ← h])
      · exact Or.inr (by rw [copyLink, ← h])

/-- **The glued interaction is accepted.** Let `δ` be accepted on `A` for the completion `c`. For
each position `p < L` of `e` with a target `o`, let `cut p` be a bridge of `δ` with the end `o`,
let `p` hold a literal of `e` whose symbol is selected, with the symbol of the literal at `o` and
the other sign, and let the argument at `o` be a variable that occurs at no other literal of its
instance (`GlueAt`); and let every literal of `e` that the completion requires have a target.
Then the copies of the sides of the targets, each linked to its position of an instance of `e`,
form an accepted interaction. -/
theorem glue_accepted (hδ : δ.Accepted P A c)
    (hat : ∀ p < L, ∀ o, target p = some o → GlueAt P A δ e p (cut p) o)
    (hreq : ∀ p a, (P e)[p]? = some (.literal a) → c.Requires P A a → p < L ∧ target p ≠ none) :
    (δ.glue e L cut target).Accepted P A c := by
  classical
  exact accepted_restrict (copies_complementary hδ.admissible hat)
    (copies_disjoint hδ.admissible hat) (copies_solvable hδ hat)
    (copies_linkClosed hδ.admissible hat) (Or.inl rfl)
    (by rw [copies_length]; omega) copies_reaches
    (copies_complete hδ hat hreq)

end Accepted

/-! ## The instances of the glued interaction -/

section Instances

variable {δ : Interaction ι} {e : ι} {L : Nat} {cut : Nat → Link}
  {target : Nat → Option Occurrence}

/-- **An instance of the glued interaction is `e` or an instance on the side of a target.** -/
theorem glue_mem_cases {i : ι} (hi : i ∈ (δ.glue e L cut target).instances) :
    i = e ∨ ∃ p < L, ∃ o, target p = some o ∧ ∃ m < δ.instances.length,
      (δ.removeLink (cut p)).Reaches o.inst m ∧ δ.instances[m]? = some i := by
  classical
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hi
  obtain ⟨n, -, hS, rfl⟩ := exists_rank_eq_of_lt_restrict (List.getElem?_eq_some_iff.1 hk).1
  have h := (restrict_getElem? (δ := δ.copies e L cut target) hS).symm.trans hk
  rcases copies_getElem?_cases h with ⟨-, rfl⟩ | ⟨p, hp, m, hm, rfl, hmi⟩
  · exact Or.inl rfl
  · obtain ⟨o, ho, hr⟩ := (glueSide_copyInst hp hm).1 hS
    exact Or.inr ⟨p, hp, o, ho, m, hm, hr, hmi⟩

/-- **The instances on the side of a target are in the glued interaction**, at the ranks of
their copies. -/
theorem glue_getElem?_copy {p m : Nat} (hp : p < L) (hm : m < δ.instances.length) {o : Occurrence}
    (ho : target p = some o) (hr : (δ.removeLink (cut p)).Reaches o.inst m) :
    open Classical in
    (δ.glue e L cut target).instances[rank (GlueSide δ L cut target)
      (copyInst δ.instances.length p m)]? = δ.instances[m]? := by
  classical
  rw [glue, restrict_getElem? ((glueSide_copyInst hp hm).2 ⟨o, ho, hr⟩), copies_getElem?_copy hp hm]

/-- An instance on the side of a target that has a property makes the count positive. -/
theorem countP_glue_pos {f : ι → Bool} {p m : Nat} (hp : p < L) (hm : m < δ.instances.length)
    {o : Occurrence} (ho : target p = some o) (hr : (δ.removeLink (cut p)).Reaches o.inst m)
    {i : ι} (hi : δ.instances[m]? = some i) (hf : f i = true) :
    0 < (δ.glue e L cut target).instances.countP f :=
  List.countP_pos_iff.2 ⟨i, List.mem_of_getElem? ((glue_getElem?_copy hp hm ho hr).trans hi), hf⟩

/-- **An instance on the sides of two targets appears twice.** -/
theorem two_le_countP_glue {f : ι → Bool} {p p' m : Nat} (hp : p < L) (hp' : p' < L)
    (hne : p ≠ p') (hm : m < δ.instances.length) {o o' : Occurrence} (ho : target p = some o)
    (ho' : target p' = some o') (hr : (δ.removeLink (cut p)).Reaches o.inst m)
    (hr' : (δ.removeLink (cut p')).Reaches o'.inst m) {i : ι} (hi : δ.instances[m]? = some i)
    (hf : f i = true) :
    2 ≤ (δ.glue e L cut target).instances.countP f := by
  classical
  refine two_le_countP (fun h => hne ?_) ((glue_getElem?_copy hp hm ho hr).trans hi)
    ((glue_getElem?_copy hp' hm ho' hr').trans hi) hf hf
  exact (copyInst_inj hm hm (rank_injective ((glueSide_copyInst hp hm).2 ⟨o, ho, hr⟩)
    ((glueSide_copyInst hp' hm).2 ⟨o', ho', hr'⟩) h)).1

end Instances

end Interaction

end TranscendentalSyntax
