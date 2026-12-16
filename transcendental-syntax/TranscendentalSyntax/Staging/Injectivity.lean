import TranscendentalSyntax.Staging.Surjection

/-!
# Expansion is injective under rigidity

This module proves the injectivity half of the paper's Theorem 4.7 (`thm:surjection`, item F37
of its appendix on Lean declarations): under (Rig), interactions over the staged programme
with isomorphic expansions are isomorphic, so expansion on classes is one-to-one, and with
`Staging/Surjection.lean` a bijection. Under structural maximality the injectivity uses
(L1) and (L2) but not (Sep), as item 2 of the paper's Proposition 4.10 (`prop:split`) says:
this is the injectivity under (Rig) in that item, part of item F39.

The proof follows the paper's.

* **Isomorphisms keep units.** An isomorphism of interactions over the direct programme
  carries inner links to inner links, so it carries units to units (`Same.relabel`).
* **The units of an expansion are its copies.** Take pieces admissible on `A`, whose
  unlinked occurrences with a symbol of `A` have no complementary literal in `Ψ`
  (`ExposedPieces`). Pieces accepted for closure or structural maximality on `A`, such as
  the representatives of the classes of an execution, have this property
  (`ExposedPieces.of_accepted`, the paper's Fact 2.10, `fact:sat`, as its Corollary 2.18,
  `cor:exposed`, uses it). Then the links of an expansion that come from the staged
  interaction are not inner (`not_inner_image`), and its inner links are the links of its
  copies (`mem_copyLinks_of_inner`, `inner_of_mem_copyLinks`). So two instances in one unit
  of an expansion lie in one copy (`copyOf_eq_of_same`), and the instances of the copy of a
  piece are in one unit (`same_of_copy`).
* **An isomorphism of expansions descends.** Let `e` be an isomorphism from the expansion of
  `ε₁` to the expansion of `ε₂`. It maps the copy at each instance `n` of `ε₁` into the copy
  at one instance `copyImage e n` of `ε₂` (`toFun_offset_add`), and `copyImage e.symm` undoes
  `copyImage e` (`copyImage_symm`). On the copy of a piece it restricts to an isomorphism
  `pieceIso` from the piece to the piece of the copy at `copyImage e n`. When distinct
  pieces are not isomorphic, as for the representatives of the classes of an execution
  (`eq_of_isomorphic_rep`), the two pieces are equal, so `copyImage e` keeps labels
  (`label_copyImage`). When the restrictions fix the instance of every unlinked occurrence
  of each piece, `copyImage e` carries links to links (`links_copyImage`), and it is an
  isomorphism from `ε₁` to `ε₂` (`isomorphic_of_expand_fix`). (Rig) says that the
  restrictions, automorphisms of the pieces, fix these instances (`isomorphic_of_expand`).

For executions, (Rig) is `Rigid`. Expansion on classes is one-to-one:

* under closure (`expandClosed_injective`, and `expandClosed_bijective` with
  `expandClosed_surjective`);
* under structural maximality (`expandMaximal_injective`, and `expandMaximal_bijective` with
  `expandMaximal_surjective`).

The latter is Theorem 4.7 for the paper's star bracketing, where `A` and `C` are all
symbols.
-/

namespace TranscendentalSyntax

universe u u' w v

namespace Staging

open Interaction

variable {ι : Type u} {ι' : Type u'} {K : Type w} {Symbol : Type v}

/-! ### Isomorphisms keep units -/

section Units

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {A C : Symbol → Prop}
  {δ δ' : Interaction (ι' ⊕ ι)}

/-- An isomorphism keeps instances of the first part. -/
theorem isInr_toFun_iff (e : Iso δ δ') {n : Nat} (hn : n < δ.instances.length) :
    IsInr δ' (e.toFun n) ↔ IsInr δ n := by
  simp only [IsInr, e.label n hn]

/-- An isomorphism keeps inner links. -/
theorem inner_relabel_iff (e : Iso δ δ') {l : Link} (h₁ : l.1.inst < δ.instances.length)
    (h₂ : l.2.inst < δ.instances.length) :
    Inner Ψ' Ψ A δ' (l.1.relabel e.toFun, l.2.relabel e.toFun) ↔ Inner Ψ' Ψ A δ l := by
  simp only [Inner, Occurrence.relabel_inst, isInr_toFun_iff e h₁, isInr_toFun_iff e h₂,
    e.literal_relabel (direct Ψ' Ψ) h₁]

/-- Whether a link of an admissible interaction is inner does not depend on its direction:
its two literals have one symbol. -/
theorem inner_swap_iff (hδ : δ.Admissible (direct Ψ' Ψ) C) {l : Link} (hl : l ∈ δ.links) :
    Inner Ψ' Ψ A δ (l.2, l.1) ↔ Inner Ψ' Ψ A δ l := by
  obtain ⟨a, b, ha, hb, -, hab⟩ := hδ.complementary l hl
  simp only [Inner]
  constructor
  · rintro ⟨h2, h1, a', ha', hA⟩
    rw [hb] at ha'
    cases ha'
    refine ⟨h1, h2, a, ha, ?_⟩
    rw [hab.2.1]
    exact hA
  · rintro ⟨h1, h2, a', ha', hA⟩
    rw [ha] at ha'
    cases ha'
    refine ⟨h2, h1, b, hb, ?_⟩
    rw [← hab.2.1]
    exact hA

/-- An isomorphism carries an inner link to an inner link, in one direction or the other. -/
theorem linked_inner (e : Iso δ δ') (hδ : δ.Admissible (direct Ψ' Ψ) C)
    (hδ' : δ'.Admissible (direct Ψ' Ψ) C) {l : Link} (hl : l ∈ δ.links)
    (hi : Inner Ψ' Ψ A δ l) :
    (innerPart Ψ' Ψ A δ').Linked (l.1.relabel e.toFun) (l.2.relabel e.toFun) := by
  have h₁ := hδ.inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
  have h₂ := hδ.inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
  have hi' := (inner_relabel_iff (Ψ' := Ψ') (Ψ := Ψ) (A := A) e h₁ h₂).2 hi
  rcases e.links_fwd l hl with h | h
  · exact Or.inl (mem_innerPart_links.2 ⟨h, hi'⟩)
  · exact Or.inr (mem_innerPart_links.2 ⟨h, (inner_swap_iff hδ' h).1 hi'⟩)

/-- An isomorphism keeps units. -/
theorem Same.relabel (e : Iso δ δ') (hδ : δ.Admissible (direct Ψ' Ψ) C)
    (hδ' : δ'.Admissible (direct Ψ' Ψ) C) {n m : Nat} (h : Same Ψ' Ψ A δ n m) :
    Same Ψ' Ψ A δ' (e.toFun n) (e.toFun m) := by
  refine Reaches.lift (δ := innerPart Ψ' Ψ A δ) e.toFun (fun a b hab => ?_) h
  obtain ⟨l, hl, hends⟩ := hab
  obtain ⟨hl, hi⟩ := mem_innerPart_links.1 hl
  refine Reaches.single ?_
  rcases linked_inner e hδ hδ' hl hi with h' | h'
  · refine ⟨_, h', ?_⟩
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · refine ⟨_, h', ?_⟩
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

end Units

/-! ### The units of an expansion -/

section Expansion

variable {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol} {rep : K → Interaction ι}
  {A C : Symbol → Prop} {ε : Interaction (ι' ⊕ K)}

/-- Pieces as the injectivity uses them: admissible on `A`, with no unlinked occurrence whose
literal has a symbol of `A` and a complementary literal in `Ψ`. Accepted pieces have this
property (`ExposedPieces.of_accepted`): this is the paper's Fact 2.10 (`fact:sat`), as its
Corollary 2.18 (`cor:exposed`) uses it. -/
structure ExposedPieces (Ψ : ι → Clause Symbol) (rep : K → Interaction ι)
    (A : Symbol → Prop) : Prop where
  admissible : ∀ k, (rep k).Admissible Ψ A
  no_partner : ∀ k u r, u ∈ (rep k).unlinked Ψ → (rep k).literal Ψ u = some r → A r.symbol →
    ¬ HasPartner Ψ r

/-- Pieces accepted for closure or for structural maximality on `A` are exposed. -/
theorem ExposedPieces.of_accepted {c : Completion} (hc : c ≠ .all)
    (hrep : ∀ k, (rep k).Accepted Ψ A c) : ExposedPieces Ψ rep A where
  admissible k := (hrep k).admissible
  no_partner k u r hu hr hA hpart := by
    have hu' := (mem_unlinked.1 hu).2
    cases c with
    | all => exact hc rfl
    | closed => exact hu' ((hrep k).complete u r hr hA)
    | maximal => exact hu' ((hrep k).complete u r hr ⟨hA, hpart⟩)

/-- The copy of the expansion that instance `N` lies in. -/
def copyOf (rep : K → Interaction ι) (ε : Interaction (ι' ⊕ K)) (N : Nat) : Nat :=
  (locate (widths rep ε) N).1

theorem copyOf_offset_add {n m : Nat} {s : ι' ⊕ K} (hs : ε.instances[n]? = some s)
    (hm : m < width rep s) : copyOf rep ε (offset rep ε n + m) = n := by
  simp [copyOf, locate_offset rep hs hm]

/-- The links of the copies are inner. -/
theorem inner_of_mem_copyLinks (hrep : ∀ k, (rep k).Admissible Ψ A) {l : Link}
    (hl : l ∈ copyLinks rep ε) : Inner Ψ' Ψ A (expand Ψ rep ε) l := by
  obtain ⟨n, k, hk, l', hl', rfl⟩ := mem_copyLinks.1 hl
  have h1 := (hrep k).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l', hl', Or.inl rfl⟩)
  have h2 := (hrep k).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l', hl', Or.inr rfl⟩)
  obtain ⟨a, -, ha, -, hA, -⟩ := (hrep k).complementary l' hl'
  refine ⟨?_, ?_, a, ?_, hA⟩
  · refine ⟨(rep k).instances[l'.1.inst], ?_⟩
    show (expand Ψ rep ε).instances[offset rep ε n + l'.1.inst]? = _
    rw [getElem?_expand_inr hk h1, List.getElem?_eq_getElem h1]
    rfl
  · refine ⟨(rep k).instances[l'.2.inst], ?_⟩
    show (expand Ψ rep ε).instances[offset rep ε n + l'.2.inst]? = _
    rw [getElem?_expand_inr hk h2, List.getElem?_eq_getElem h2]
    rfl
  · show (expand Ψ rep ε).literal (direct Ψ' Ψ) (l'.1.relabel (offset rep ε n + ·)) = some a
    rw [literal_expand_inr hk h1]
    exact ha

/-- The instances of the copy of a piece are in one unit of the expansion. -/
theorem same_of_copy (hrep : ∀ k, (rep k).Admissible Ψ A) {n : Nat} {k : K}
    (hk : ε.instances[n]? = some (.inr k)) {m : Nat} (hm : m < (rep k).instances.length) :
    Same Ψ' Ψ A (expand Ψ rep ε) (offset rep ε n) (offset rep ε n + m) := by
  have h := ((hrep k).connected m hm).lift (δ' := innerPart Ψ' Ψ A (expand Ψ rep ε))
    (offset rep ε n + ·) (fun a b hab => by
      obtain ⟨l, hl, hl'⟩ := hab
      have hc : shiftLink (offset rep ε n) l ∈ copyLinks rep ε :=
        mem_copyLinks.2 ⟨n, k, hk, l, hl, rfl⟩
      refine Reaches.single ⟨shiftLink (offset rep ε n) l,
        mem_innerPart_links.2 ⟨List.mem_append_left _ hc, inner_of_mem_copyLinks hrep hc⟩, ?_⟩
      simp only [shiftLink, Occurrence.relabel_inst]
      omega)
  have h' : (innerPart Ψ' Ψ A (expand Ψ rep ε)).Reaches (offset rep ε n)
      (offset rep ε n + m) := by simpa using h
  exact h'

variable [DecidableEq Symbol]

/-- An occurrence whose image lies at an instance of the first part is an occurrence of a
piece. -/
theorem inr_of_isInr_image {o : Occurrence} {x : Item Symbol}
    (hx : ε.item (staged Ψ' Ψ rep) o = some x)
    (h : IsInr (expand Ψ rep ε) (image Ψ rep ε o).inst) :
    ∃ k, ε.instances[o.inst]? = some (.inr k) := by
  obtain ⟨n, p⟩ := o
  obtain ⟨s, hs, -⟩ := item_eq_some.1 hx
  cases s with
  | inl j =>
      obtain ⟨i, hi⟩ := h
      rw [image_inl hs p] at hi
      dsimp only at hi
      rw [getElem?_expand_inl hs] at hi
      cases hi
  | inr k => exact ⟨k, hs⟩

/-- An occurrence of a piece goes to the copy of an unlinked occurrence of the piece. -/
theorem exists_image_inr {o : Occurrence} {k : K} (hs : ε.instances[o.inst]? = some (.inr k))
    {x : Item Symbol} (hx : ε.item (staged Ψ' Ψ rep) o = some x) :
    ∃ u, ((rep k).unlinked Ψ)[o.pos]? = some u ∧
      image Ψ rep ε o = u.relabel (offset rep ε o.inst + ·) := by
  obtain ⟨n, p⟩ := o
  obtain ⟨u, hu, -⟩ := exists_unlinked_of_item hs hx
  exact ⟨u, hu, image_inr hs hu⟩

/-- The images of the links of the staged interaction are not inner. The literals at the
ends of such an image are instances of complementary literals, hence complementary
(the paper's Fact 2.3, `fact:F1`); but the literal of an unlinked occurrence of a piece with a
symbol of `A` has no complementary literal in `Ψ` (its Corollary 2.18, `cor:exposed`). -/
theorem not_inner_image (hε : ε.Admissible (staged Ψ' Ψ rep) C)
    (hx : ∀ k u r, u ∈ (rep k).unlinked Ψ → (rep k).literal Ψ u = some r → A r.symbol →
      ¬ HasPartner Ψ r)
    {l : Link} (hl : l ∈ ε.links) :
    ¬ Inner Ψ' Ψ A (expand Ψ rep ε) (image Ψ rep ε l.1, image Ψ rep ε l.2) := by
  rintro ⟨h1, ⟨i₂, hi₂⟩, r, hr, hA⟩
  dsimp only at h1 hi₂ hr
  obtain ⟨a, b, ha, hb, -, hab⟩ := hε.complementary l hl
  obtain ⟨a', σ, ha', rfl⟩ := literal_image ha
  obtain ⟨b', τ, hb', rfl⟩ := literal_image hb
  rw [hr] at ha'
  cases ha'
  obtain ⟨x₁, hx₁⟩ := hε.exists_item (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
  obtain ⟨k₁, hk₁⟩ := inr_of_isInr_image hx₁ h1
  obtain ⟨u, hu, himg⟩ := exists_image_inr hk₁ hx₁
  have hmem := List.mem_of_getElem? hu
  rw [himg, literal_expand_inr hk₁ (inst_lt_of_mem_unlinked hmem)] at hr
  obtain ⟨i, hi, hb''⟩ := item_eq_some.1 (literal_eq_some.1 hb')
  rw [hi₂] at hi
  cases hi
  exact hx k₁ u r hmem hr hA ⟨i₂, _, b', hb'', Literal.Complementary.of_subst hab⟩

/-- The inner links of an expansion are links of its copies. -/
theorem mem_copyLinks_of_inner (hε : ε.Admissible (staged Ψ' Ψ rep) C)
    (hx : ∀ k u r, u ∈ (rep k).unlinked Ψ → (rep k).literal Ψ u = some r → A r.symbol →
      ¬ HasPartner Ψ r)
    {L : Link} (hL : L ∈ (expand Ψ rep ε).links) (hi : Inner Ψ' Ψ A (expand Ψ rep ε) L) :
    L ∈ copyLinks rep ε := by
  rcases List.mem_append.1 hL with h | h
  · exact h
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    exact absurd hi (not_inner_image hε hx hl)

/-- Instances in one unit of an expansion lie in one copy. -/
theorem copyOf_eq_of_same (hε : ε.Admissible (staged Ψ' Ψ rep) C) (hp : ExposedPieces Ψ rep A)
    {N M : Nat} (h : Same Ψ' Ψ A (expand Ψ rep ε) N M) : copyOf rep ε N = copyOf rep ε M := by
  induction h with
  | refl => rfl
  | @tail M M' _ hadj ih =>
      rw [ih]
      obtain ⟨L, hL, hends⟩ := hadj
      obtain ⟨hL, hi⟩ := mem_innerPart_links.1 hL
      obtain ⟨n, k, hk, l, hl, rfl⟩ :=
        mem_copyLinks.1 (mem_copyLinks_of_inner hε hp.no_partner hL hi)
      have h1 := (hp.admissible k).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
      have h2 := (hp.admissible k).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
      have e1 := copyOf_offset_add (rep := rep) hk (m := l.1.inst) (by simpa using h1)
      have e2 := copyOf_offset_add (rep := rep) hk (m := l.2.inst) (by simpa using h2)
      simp only [shiftLink, Occurrence.relabel_inst] at hends
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [e1, e2]
      · rw [e1, e2]

/-- A link of an expansion between two instances of the copy of a piece, if inner, is a link
of the piece, moved to the copy. -/
theorem mem_links_of_inner_copy (hε : ε.Admissible (staged Ψ' Ψ rep) C)
    (hp : ExposedPieces Ψ rep A) {n : Nat} {k : K} (hk : ε.instances[n]? = some (.inr k))
    {a b p q : Nat} (ha : a < (rep k).instances.length)
    (hL : ((⟨offset rep ε n + a, p⟩ : Occurrence), (⟨offset rep ε n + b, q⟩ : Occurrence)) ∈
      (expand Ψ rep ε).links)
    (hi : Inner Ψ' Ψ A (expand Ψ rep ε)
      ((⟨offset rep ε n + a, p⟩ : Occurrence), (⟨offset rep ε n + b, q⟩ : Occurrence))) :
    ((⟨a, p⟩ : Occurrence), (⟨b, q⟩ : Occurrence)) ∈ (rep k).links := by
  obtain ⟨n₂, k₂, hk₂, l₂, hl₂, heq⟩ :=
    mem_copyLinks.1 (mem_copyLinks_of_inner hε hp.no_partner hL hi)
  have h1 := (hp.admissible k₂).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l₂, hl₂, Or.inl rfl⟩)
  simp only [shiftLink, Occurrence.relabel, Prod.mk.injEq, Occurrence.mk.injEq] at heq
  obtain ⟨⟨e1, ep⟩, ⟨e2, eq⟩⟩ := heq
  obtain ⟨rfl, rfl⟩ := offset_add_inj rep hk (by simpa using ha) hk₂ (by simpa using h1) e1
  rw [hk] at hk₂
  cases hk₂
  have hb : b = l₂.2.inst := by omega
  obtain ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ := l₂
  simp only at ep eq hb hl₂ ⊢
  rw [ep, eq, hb]
  exact hl₂

end Expansion

/-! ### Isomorphisms of expansions descend -/

section Descent

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → Interaction ι} {A C : Symbol → Prop} {ε₁ ε₂ : Interaction (ι' ⊕ K)}

/-- The instance of `ε₂` whose copy contains the image of the start of the copy at instance
`n` of `ε₁`. -/
def copyImage (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) (n : Nat) : Nat :=
  copyOf rep ε₂ (e.toFun (offset rep ε₁ n))

/-- The map that `e` induces from the instances of the copy at instance `n` of `ε₁` to those
of the copy at `copyImage e n`. -/
def pieceFun (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) (n m : Nat) : Nat :=
  (locate (widths rep ε₂) (e.toFun (offset rep ε₁ n + m))).2

omit [DecidableEq Symbol] in
theorem width_pos (hp : ExposedPieces Ψ rep A) (s : ι' ⊕ K) : 0 < width rep s := by
  cases s with
  | inl j => simp
  | inr k => simpa using List.length_pos_iff.2 (hp.admissible k).nonempty

/-- **An isomorphism of expansions maps copies onto copies.** -/
theorem toFun_offset_add (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {n m : Nat} {s : ι' ⊕ K}
    (hs : ε₁.instances[n]? = some s) (hm : m < width rep s) :
    ∃ s', ε₂.instances[copyImage e n]? = some s' ∧ pieceFun e n m < width rep s' ∧
      e.toFun (offset rep ε₁ n + m) = offset rep ε₂ (copyImage e n) + pieceFun e n m := by
  have hN := offset_add_lt_length (Ψ := Ψ) hs hm
  obtain ⟨n₂, s₂, hs₂, m₂, hm₂, he⟩ := exists_block (e.toFun_lt _ hN)
  have hcopy : copyImage e n = n₂ := by
    cases s with
    | inl j =>
        have h0 : m = 0 := by simpa using hm
        subst h0
        have he' : e.toFun (offset rep ε₁ n) = offset rep ε₂ n₂ + m₂ := by simpa using he
        unfold copyImage
        rw [he', copyOf_offset_add hs₂ hm₂]
    | inr k =>
        have hsame := same_of_copy (Ψ' := Ψ') hp.admissible hs (m := m) (by simpa using hm)
        have h' := hsame.relabel e (admissible_expand hAC hε₁ hp.admissible)
          (admissible_expand hAC hε₂ hp.admissible)
        have := copyOf_eq_of_same hε₂ hp h'
        unfold copyImage
        rw [this, he, copyOf_offset_add hs₂ hm₂]
  have hpiece : pieceFun e n m = m₂ := by
    unfold pieceFun
    rw [he, locate_offset rep hs₂ hm₂]
  rw [hcopy, hpiece]
  exact ⟨s₂, hs₂, hm₂, he⟩

theorem copyImage_lt (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {n : Nat} (hn : n < ε₁.instances.length) :
    copyImage e n < ε₂.instances.length := by
  obtain ⟨s', hs', -⟩ := toFun_offset_add hp hAC hε₁ hε₂ e (List.getElem?_eq_getElem hn)
    (width_pos hp _)
  exact (List.getElem?_eq_some_iff.1 hs').1

/-- The map that the inverse isomorphism induces undoes `copyImage e`. -/
theorem copyImage_symm (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {n : Nat} (hn : n < ε₁.instances.length) :
    copyImage e.symm (copyImage e n) = n := by
  have hs := List.getElem?_eq_getElem hn
  obtain ⟨s', hs', hm', he⟩ := toFun_offset_add hp hAC hε₁ hε₂ e hs (width_pos hp _)
  obtain ⟨s'', hs'', hm'', he'⟩ := toFun_offset_add hp hAC hε₂ hε₁ e.symm hs' hm'
  rw [← he, Iso.symm_toFun, e.left_inv _ (offset_add_lt_length hs (width_pos hp _))] at he'
  exact (offset_add_inj rep hs (width_pos hp _) hs'' hm'' he').1.symm

/-- `pieceFun e n` and `pieceFun e.symm (copyImage e n)` are inverse on the copy. -/
theorem pieceFun_symm (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {n m : Nat} {s : ι' ⊕ K}
    (hs : ε₁.instances[n]? = some s) (hm : m < width rep s) :
    pieceFun e.symm (copyImage e n) (pieceFun e n m) = m := by
  obtain ⟨s', hs', hm', he⟩ := toFun_offset_add hp hAC hε₁ hε₂ e hs hm
  show (locate (widths rep ε₁)
    (e.symm.toFun (offset rep ε₂ (copyImage e n) + pieceFun e n m))).2 = m
  rw [← he, Iso.symm_toFun, e.left_inv _ (offset_add_lt_length hs hm), locate_offset rep hs hm]

/-- The labels of the copies agree, as the restriction of `e` to a copy shows. -/
theorem copy_label (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {n m : Nat} {s s' : ι' ⊕ K}
    (hs : ε₁.instances[n]? = some s) (hs' : ε₂.instances[copyImage e n]? = some s')
    (hm : m < width rep s) :
    (block rep s')[pieceFun e n m]? = (block rep s)[m]? := by
  obtain ⟨s'', hs'', hm', he⟩ := toFun_offset_add hp hAC hε₁ hε₂ e hs hm
  rw [hs'] at hs''
  cases hs''
  have hlab := e.label _ (offset_add_lt_length (Ψ := Ψ) hs hm)
  rwa [he, getElem?_expand hs' hm', getElem?_expand hs hm] at hlab

/-- The restriction of `e` to the copy at instance `n` carries the links of the piece of that
copy to links of the piece of the copy at `copyImage e n`: their images are inner links of
the expansion of `ε₂`, hence links of a copy. -/
theorem pieceFun_links (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {n : Nat} {k k' : K}
    (hn : ε₁.instances[n]? = some (.inr k)) (hn' : ε₂.instances[copyImage e n]? = some (.inr k'))
    {l : Link} (hl : l ∈ (rep k).links) :
    (rep k').Linked (l.1.relabel (pieceFun e n)) (l.2.relabel (pieceFun e n)) := by
  have hc : shiftLink (offset rep ε₁ n) l ∈ copyLinks rep ε₁ :=
    mem_copyLinks.2 ⟨n, k, hn, l, hl, rfl⟩
  have hd₁ := admissible_expand hAC hε₁ hp.admissible
  have hd₂ := admissible_expand hAC hε₂ hp.admissible
  have h1 := (hp.admissible k).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
  have h2 := (hp.admissible k).inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
  obtain ⟨s₁, hs₁, hm₁, he₁⟩ :=
    toFun_offset_add hp hAC hε₁ hε₂ e hn (m := l.1.inst) (by simpa using h1)
  obtain ⟨s₂, hs₂, hm₂, he₂⟩ :=
    toFun_offset_add hp hAC hε₁ hε₂ e hn (m := l.2.inst) (by simpa using h2)
  rw [hn'] at hs₁ hs₂
  cases hs₁
  cases hs₂
  have hX₁ : (shiftLink (offset rep ε₁ n) l).1.relabel e.toFun =
      ⟨offset rep ε₂ (copyImage e n) + pieceFun e n l.1.inst, l.1.pos⟩ := by
    show (⟨e.toFun (offset rep ε₁ n + l.1.inst), l.1.pos⟩ : Occurrence) = _
    rw [he₁]
  have hX₂ : (shiftLink (offset rep ε₁ n) l).2.relabel e.toFun =
      ⟨offset rep ε₂ (copyImage e n) + pieceFun e n l.2.inst, l.2.pos⟩ := by
    show (⟨e.toFun (offset rep ε₁ n + l.2.inst), l.2.pos⟩ : Occurrence) = _
    rw [he₂]
  have hlink := linked_inner e hd₁ hd₂ (List.mem_append_left _ hc)
    (inner_of_mem_copyLinks hp.admissible hc)
  rw [hX₁, hX₂] at hlink
  rcases hlink with h | h
  · obtain ⟨hL, hi⟩ := mem_innerPart_links.1 h
    exact Or.inl (mem_links_of_inner_copy hε₂ hp hn' (by simpa using hm₁) hL hi)
  · obtain ⟨hL, hi⟩ := mem_innerPart_links.1 h
    exact Or.inr (mem_links_of_inner_copy hε₂ hp hn' (by simpa using hm₂) hL hi)

/-- **The restriction of an isomorphism of expansions to a copy**, an isomorphism between
the pieces of the two copies. -/
def pieceIso (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {n : Nat} {k k' : K}
    (hn : ε₁.instances[n]? = some (.inr k)) (hn' : ε₂.instances[copyImage e n]? = some (.inr k')) :
    Iso (rep k) (rep k') where
  toFun := pieceFun e n
  invFun := pieceFun e.symm (copyImage e n)
  toFun_lt m hm := by
    obtain ⟨s', hs', hm', -⟩ := toFun_offset_add hp hAC hε₁ hε₂ e hn (m := m) (by simpa using hm)
    rw [hn'] at hs'
    cases hs'
    simpa using hm'
  invFun_lt m hm := by
    have hback := copyImage_symm hp hAC hε₁ hε₂ e (List.getElem?_eq_some_iff.1 hn).1
    obtain ⟨s', hs', hm', -⟩ := toFun_offset_add hp hAC hε₂ hε₁ e.symm hn' (m := m)
      (by simpa using hm)
    rw [hback, hn] at hs'
    cases hs'
    simpa using hm'
  left_inv m hm := pieceFun_symm hp hAC hε₁ hε₂ e hn (by simpa using hm)
  right_inv m hm := by
    have hback := copyImage_symm hp hAC hε₁ hε₂ e (List.getElem?_eq_some_iff.1 hn).1
    have := pieceFun_symm hp hAC hε₂ hε₁ e.symm hn' (m := m) (by simpa using hm)
    rwa [hback] at this
  label m hm := by
    have := copy_label hp hAC hε₁ hε₂ e hn hn' (m := m) (by simpa using hm)
    simp only [block, List.getElem?_map] at this
    cases h₁ : (rep k').instances[pieceFun e n m]? <;>
      cases h₂ : (rep k).instances[m]? <;> simp_all
  links_fwd l hl := pieceFun_links hp hAC hε₁ hε₂ e hn hn' hl
  links_bwd l hl := by
    have hback := copyImage_symm hp hAC hε₁ hε₂ e (List.getElem?_eq_some_iff.1 hn).1
    have hn'' : ε₁.instances[copyImage e.symm (copyImage e n)]? = some (.inr k) := by
      rw [hback]
      exact hn
    exact pieceFun_links hp hAC hε₂ hε₁ e.symm hn' hn'' hl

/-- **`copyImage e` keeps labels**, when distinct pieces are not isomorphic: the restriction
of `e` to a copy is an isomorphism between the two pieces. -/
theorem label_copyImage (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {n : Nat} (hn : n < ε₁.instances.length) :
    ε₂.instances[copyImage e n]? = ε₁.instances[n]? := by
  obtain ⟨s, hs⟩ : ∃ s, ε₁.instances[n]? = some s := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨s', hs', hm', -⟩ := toFun_offset_add hp hAC hε₁ hε₂ e hs (width_pos hp _)
  have hlab := copy_label hp hAC hε₁ hε₂ e hs hs' (width_pos hp _)
  rw [hs', hs]
  cases s with
  | inl j =>
      cases s' with
      | inl j' =>
          have h0 : pieceFun e n 0 = 0 := by simpa using hm'
          rw [h0] at hlab
          simp only [block, List.getElem?_cons_zero, Option.some.injEq, Sum.inl.injEq] at hlab
          rw [hlab]
      | inr k' => simp [block, List.getElem?_map] at hlab
  | inr k =>
      cases s' with
      | inl j' =>
          have h0 : pieceFun e n 0 = 0 := by simpa using hm'
          rw [h0] at hlab
          cases h : (rep k).instances[0]? <;> simp [block, List.getElem?_map, h] at hlab
      | inr k' => rw [hinj k k' ⟨pieceIso hp hAC hε₁ hε₂ e hs hs'⟩]

/-- `copyImage e` keeps items. -/
theorem item_relabel_copyImage (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂)) {o : Occurrence}
    (ho : o.inst < ε₁.instances.length) :
    ε₂.item (staged Ψ' Ψ rep) (o.relabel (copyImage e)) = ε₁.item (staged Ψ' Ψ rep) o := by
  simp only [Interaction.item, Occurrence.relabel_inst, Occurrence.relabel_pos,
    label_copyImage hp hAC hε₁ hε₂ hinj e ho]

/-- Where `e` sends the image of an occurrence of `ε₁`, when its restrictions to the copies
fix the instances of the unlinked occurrences of the pieces: to the image of the occurrence
of `ε₂` at the same position of `copyImage e`. -/
theorem relabel_image_copyImage (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂))
    (hfix : ∀ (n : Nat) (k : K), ε₁.instances[n]? = some (.inr k) →
      ∀ u ∈ (rep k).unlinked Ψ, pieceFun e n u.inst = u.inst)
    {o : Occurrence} {x : Item Symbol} (hx : ε₁.item (staged Ψ' Ψ rep) o = some x) :
    (image Ψ rep ε₁ o).relabel e.toFun = image Ψ rep ε₂ (o.relabel (copyImage e)) := by
  obtain ⟨n, p⟩ := o
  obtain ⟨s, hs, -⟩ := item_eq_some.1 hx
  have hn : n < ε₁.instances.length := (List.getElem?_eq_some_iff.1 hs).1
  have hlab := label_copyImage hp hAC hε₁ hε₂ hinj e hn
  rw [hs] at hlab
  show _ = image Ψ rep ε₂ ⟨copyImage e n, p⟩
  cases s with
  | inl j =>
      obtain ⟨s', hs', hm', he⟩ := toFun_offset_add hp hAC hε₁ hε₂ e hs (m := 0) (by simp)
      rw [hlab] at hs'
      cases hs'
      have h0 : pieceFun e n 0 = 0 := by simpa using hm'
      rw [image_inl hs p, image_inl hlab p]
      simp only [Occurrence.relabel, Nat.add_zero] at he ⊢
      rw [he, h0, Nat.add_zero]
  | inr k =>
      obtain ⟨u, hu, -⟩ := exists_unlinked_of_item hs hx
      have hmem := List.mem_of_getElem? hu
      have hlt := inst_lt_of_mem_unlinked hmem
      obtain ⟨s', -, -, he⟩ :=
        toFun_offset_add hp hAC hε₁ hε₂ e hs (m := u.inst) (by simpa using hlt)
      rw [image_inr hs hu, image_inr hlab hu]
      simp only [Occurrence.relabel]
      rw [he, hfix n k hs u hmem]

/-- **`copyImage e` carries links to links**, when the restrictions of `e` to the copies fix
the instances of the unlinked occurrences of the pieces. The image of a link of `ε₁` in its
expansion is not inner, so `e` carries it to a link of the expansion of `ε₂` that is not
inner: the image of a link of `ε₂`. -/
theorem links_copyImage (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂))
    (hfix : ∀ (n : Nat) (k : K), ε₁.instances[n]? = some (.inr k) →
      ∀ u ∈ (rep k).unlinked Ψ, pieceFun e n u.inst = u.inst)
    {l : Link} (hl : l ∈ ε₁.links) :
    ε₂.Linked (l.1.relabel (copyImage e)) (l.2.relabel (copyImage e)) := by
  obtain ⟨x₁, hx₁⟩ := hε₁.exists_item (mem_endpoints.2 ⟨l, hl, Or.inl rfl⟩)
  obtain ⟨x₂, hx₂⟩ := hε₁.exists_item (mem_endpoints.2 ⟨l, hl, Or.inr rfl⟩)
  have hX : (image Ψ rep ε₁ l.1, image Ψ rep ε₁ l.2) ∈ (expand Ψ rep ε₁).links :=
    List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  have hd₁ := admissible_expand hAC hε₁ hp.admissible
  have hd₂ := admissible_expand hAC hε₂ hp.admissible
  have h1 := hd₁.inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨_, hX, Or.inl rfl⟩)
  have h2 := hd₁.inst_lt_of_mem_endpoints (mem_endpoints.2 ⟨_, hX, Or.inr rfl⟩)
  have hni : ¬ Inner Ψ' Ψ A (expand Ψ rep ε₂)
      ((image Ψ rep ε₁ l.1).relabel e.toFun, (image Ψ rep ε₁ l.2).relabel e.toFun) :=
    fun h => not_inner_image hε₁ hp.no_partner hl ((inner_relabel_iff e h1 h2).1 h)
  have hlink := e.links_fwd _ hX
  have r₁ := relabel_image_copyImage hp hAC hε₁ hε₂ hinj e hfix hx₁
  have r₂ := relabel_image_copyImage hp hAC hε₁ hε₂ hinj e hfix hx₂
  dsimp only at hlink
  rw [r₁, r₂] at hni hlink
  have hy₁ := item_relabel_copyImage hp hAC hε₁ hε₂ hinj e (inst_lt_of_item_eq_some hx₁)
  have hy₂ := item_relabel_copyImage hp hAC hε₁ hε₂ hinj e (inst_lt_of_item_eq_some hx₂)
  rw [hx₁] at hy₁
  rw [hx₂] at hy₂
  rcases hlink with h | h
  · rcases List.mem_append.1 h with h | h
    · exact absurd (inner_of_mem_copyLinks hp.admissible h) hni
    · obtain ⟨l₂, hl₂, heq⟩ := List.mem_map.1 h
      obtain ⟨z₁, hz₁⟩ := hε₂.exists_item (mem_endpoints.2 ⟨l₂, hl₂, Or.inl rfl⟩)
      obtain ⟨z₂, hz₂⟩ := hε₂.exists_item (mem_endpoints.2 ⟨l₂, hl₂, Or.inr rfl⟩)
      simp only [Prod.mk.injEq] at heq
      have e1 := image_injective hz₁ hy₁ heq.1
      have e2 := image_injective hz₂ hy₂ heq.2
      refine Or.inl ?_
      rw [← e1, ← e2]
      exact hl₂
  · rcases List.mem_append.1 h with h | h
    · exact absurd ((inner_swap_iff hd₂ (List.mem_append_left _ h)).2
        (inner_of_mem_copyLinks hp.admissible h)) hni
    · obtain ⟨l₂, hl₂, heq⟩ := List.mem_map.1 h
      obtain ⟨z₁, hz₁⟩ := hε₂.exists_item (mem_endpoints.2 ⟨l₂, hl₂, Or.inl rfl⟩)
      obtain ⟨z₂, hz₂⟩ := hε₂.exists_item (mem_endpoints.2 ⟨l₂, hl₂, Or.inr rfl⟩)
      simp only [Prod.mk.injEq] at heq
      have e1 := image_injective hz₁ hy₂ heq.1
      have e2 := image_injective hz₂ hy₁ heq.2
      refine Or.inr ?_
      rw [← e1, ← e2]
      exact hl₂

/-- **Isomorphic expansions with fixed restrictions.** If the restrictions of an isomorphism
of expansions to the copies fix the instances of the unlinked occurrences of the pieces,
and distinct pieces are not isomorphic, then the staged interactions are isomorphic. -/
theorem isomorphic_of_expand_fix (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (e : Iso (expand Ψ rep ε₁) (expand Ψ rep ε₂))
    (hfix : ∀ (n : Nat) (k : K), ε₁.instances[n]? = some (.inr k) →
      ∀ u ∈ (rep k).unlinked Ψ, pieceFun e n u.inst = u.inst) :
    Isomorphic ε₁ ε₂ := by
  have hfix' : ∀ (n : Nat) (k : K), ε₂.instances[n]? = some (.inr k) →
      ∀ u ∈ (rep k).unlinked Ψ, pieceFun e.symm n u.inst = u.inst := by
    intro n' k hn' u hu
    have hn'lt := (List.getElem?_eq_some_iff.1 hn').1
    obtain ⟨n, hnd⟩ : ∃ n, copyImage e.symm n' = n := ⟨_, rfl⟩
    have hback : copyImage e n = n' := by
      have := copyImage_symm hp hAC hε₂ hε₁ e.symm hn'lt
      rw [hnd] at this
      exact this
    have hn : ε₁.instances[n]? = some (.inr k) := by
      rw [← hnd, label_copyImage hp hAC hε₂ hε₁ hinj e.symm hn'lt]
      exact hn'
    have h := hfix n k hn u hu
    have := pieceFun_symm hp hAC hε₁ hε₂ e hn (m := u.inst)
      (by simpa using inst_lt_of_mem_unlinked hu)
    rw [h, hback] at this
    exact this
  exact ⟨{
    toFun := copyImage e
    invFun := copyImage e.symm
    toFun_lt := fun _ hn => copyImage_lt hp hAC hε₁ hε₂ e hn
    invFun_lt := fun _ hn => copyImage_lt hp hAC hε₂ hε₁ e.symm hn
    left_inv := fun _ hn => copyImage_symm hp hAC hε₁ hε₂ e hn
    right_inv := fun _ hn => copyImage_symm hp hAC hε₂ hε₁ e.symm hn
    label := fun _ hn => label_copyImage hp hAC hε₁ hε₂ hinj e hn
    links_fwd := fun _ hl => links_copyImage hp hAC hε₁ hε₂ hinj e hfix hl
    links_bwd := fun _ hl => links_copyImage hp hAC hε₂ hε₁ hinj e.symm hfix' hl }⟩

/-- **Theorem 4.7, injectivity, on interactions.** Suppose every self-isomorphism of the
piece at each instance of `ε₁` fixes the instances of its unlinked occurrences, as (Rig)
says, and distinct pieces are not isomorphic. Then interactions with isomorphic expansions
are isomorphic. -/
theorem isomorphic_of_expand (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hε₁ : ε₁.Admissible (staged Ψ' Ψ rep) C) (hε₂ : ε₂.Admissible (staged Ψ' Ψ rep) C)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k')
    (hrig : ∀ (n : Nat) (k : K), ε₁.instances[n]? = some (.inr k) →
      ∀ (f : Iso (rep k) (rep k)) u, u ∈ (rep k).unlinked Ψ → f.toFun u.inst = u.inst)
    (h : Isomorphic (expand Ψ rep ε₁) (expand Ψ rep ε₂)) : Isomorphic ε₁ ε₂ := by
  obtain ⟨e⟩ := h
  refine isomorphic_of_expand_fix hp hAC hε₁ hε₂ hinj e fun n k hn u hu => ?_
  have hlab := label_copyImage hp hAC hε₁ hε₂ hinj e (List.getElem?_eq_some_iff.1 hn).1
  rw [hn] at hlab
  exact hrig n k hn (pieceIso hp hAC hε₁ hε₂ e hn hlab) u hu

end Descent

/-! ### Expansion on classes is one-to-one -/

section Classes

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {rep : K → Interaction ι} {A C : Symbol → Prop} {c : Completion}

/-- Under (Rig), expansion on classes is one-to-one, when the pieces are exposed and distinct
pieces are not isomorphic. -/
theorem expandClass_injective (hrep : ∀ k, (rep k).Admissible Ψ A)
    (hexp : ∀ ε : Interaction (ι' ⊕ K), ε.Accepted (staged Ψ' Ψ rep) C c →
      (expand Ψ rep ε).Accepted (direct Ψ' Ψ) C c)
    (hp : ExposedPieces Ψ rep A) (hAC : ∀ x, A x → C x)
    (hinj : ∀ k k', Isomorphic (rep k) (rep k') → k = k') (hrig : Rigid Ψ' Ψ rep C c) :
    Function.Injective (expandClass hrep hexp) := by
  intro κ₁ κ₂
  refine Quotient.inductionOn₂ (motive := fun κ₁ κ₂ =>
    expandClass hrep hexp κ₁ = expandClass hrep hexp κ₂ → κ₁ = κ₂) κ₁ κ₂ ?_
  rintro ⟨ε₁, hε₁⟩ ⟨ε₂, hε₂⟩ h
  have h' : Isomorphic (expand Ψ rep ε₁) (expand Ψ rep ε₂) :=
    (Execution.mk_eq_mk_iff (hexp ε₁ hε₁) (hexp ε₂ hε₂)).1 h
  exact (Execution.mk_eq_mk_iff hε₁ hε₂).2 (isomorphic_of_expand hp hAC hε₁.admissible
    hε₂.admissible hinj (fun _ k hn => hrig k ⟨ε₁, hε₁, List.mem_of_getElem? hn⟩) h')

end Classes

/-! ### Executions -/

section Executions

variable [DecidableEq Symbol] {Ψ' : ι' → Clause Symbol} {Ψ : ι → Clause Symbol}
  {A C : Symbol → Prop}

omit [DecidableEq Symbol] in
/-- The representatives of distinct classes are not isomorphic. -/
theorem eq_of_isomorphic_rep {P : ι → Clause Symbol} {c : Completion} {κ κ' : Execution P A c}
    (h : Isomorphic (Execution.rep P A c κ) (Execution.rep P A c κ')) : κ = κ' := by
  have h₁ : Execution.mk P A c _ (Execution.rep_accepted P A c κ) = κ := Execution.mk_out P A c κ
  have h₂ : Execution.mk P A c _ (Execution.rep_accepted P A c κ') = κ' :=
    Execution.mk_out P A c κ'
  rw [← h₁, ← h₂]
  exact (Execution.mk_eq_mk_iff _ _).2 h

/-- **Theorem 4.7, closure: one-to-one under (Rig).** -/
theorem expandClosed_injective (hAC : ∀ x, A x → C x)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .closed) C .closed) :
    Function.Injective (expandClosed (Ψ' := Ψ') (Ψ := Ψ) hAC) :=
  expandClass_injective _ _
    (ExposedPieces.of_accepted (by intro h; cases h) (Execution.rep_accepted Ψ A .closed)) hAC
    (fun _ _ => eq_of_isomorphic_rep) hrig

/-- **Theorem 4.7, closure.** When no literal of `Ψ'` has a symbol of `A`, expansion on
classes is onto; under (Rig) it is a bijection. -/
theorem expandClosed_bijective (hAC : ∀ x, A x → C x) (hpriv : Private Ψ' A)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .closed) C .closed) :
    Function.Injective (expandClosed (Ψ' := Ψ') (Ψ := Ψ) hAC) ∧
      Function.Surjective (expandClosed (Ψ' := Ψ') (Ψ := Ψ) hAC) :=
  ⟨expandClosed_injective hAC hrig, expandClosed_surjective hAC hpriv⟩

/-- **Theorem 4.7, structural maximality: one-to-one under (Rig).** -/
theorem expandMaximal_injective (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .maximal) A .maximal) :
    Function.Injective (expandMaximal hL1 hL2) :=
  expandClass_injective _ _
    (ExposedPieces.of_accepted (by intro h; cases h) (Execution.rep_accepted Ψ A .maximal))
    (fun _ h => h) (fun _ _ => eq_of_isomorphic_rep) hrig

/-- **Theorem 4.7, structural maximality.** Under (Sep), (L1) and (L2), expansion on classes
is onto; under (Rig) as well, it is a bijection. This is the paper's Theorem 4.7 for its
star bracketing, with `A` all symbols. -/
theorem expandMaximal_bijective (hsep : Separated Ψ' Ψ A)
    (hL1 : KeepsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hL2 : FindsPartners Ψ' Ψ (Execution.rep Ψ A .maximal) A)
    (hrig : Rigid Ψ' Ψ (Execution.rep Ψ A .maximal) A .maximal) :
    Function.Injective (expandMaximal hL1 hL2) ∧ Function.Surjective (expandMaximal hL1 hL2) :=
  ⟨expandMaximal_injective hL1 hL2 hrig, expandMaximal_surjective hsep hL1 hL2⟩

end Executions

end Staging

end TranscendentalSyntax
