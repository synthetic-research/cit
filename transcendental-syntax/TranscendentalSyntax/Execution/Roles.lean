import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Interactions.Isomorphism
import TranscendentalSyntax.Interactions.Occurrences

/-!
# Isomorphisms from roles

Two accepted interactions, closed on the same symbols, are isomorphic when their instances carry
roles in the same way (`Interaction.isomorphic_of_roles`):

* each instance has exactly one role, and different instances have different roles
  (`Interaction.RoleAssignment`);
* both interactions have the same roles, and the role of an instance fixes its index;
* the role and position at the other end of each link are determined by the role and position at
  the first end, through one relation for both interactions.

The isomorphism sends each instance to the instance of the other interaction with the same role.
It carries every link to a link (`Interaction.linked_relabel_of_roles`): the first end keeps its
item, so it is linked in the other interaction, which is complete, and the relation fixes the
role and position of the other end. Counting the classes of accepted interactions through such
roles needs this when the indices of the instances repeat, so that an instance is not determined
by its index.

No source states this lemma separately. The classification in step (f) of the proof of the
theorem "Tight types at F_rec" (LOG-154), being placed in Paper III (Logic) Section 5.6, uses it
with the slots of the main clauses as roles.

Declarations used: `Interaction.Isomorphic`, `Interaction.Accepted`,
`Interaction.Admissible.complementary`, `Interaction.Linked`, `Interaction.item`,
`Interaction.literal`, `Interaction.inst_lt_of_literal_eq_some`,
`Interaction.exists_linked_of_mem_endpoints`, `Occurrence.relabel`, `Occurrence.eq_mk`.
-/

namespace TranscendentalSyntax

universe u v w

namespace Interaction

variable {ι : Type u} {Symbol : Type v} {X : Type w}

/-- **Roles of the instances of an interaction**: a relation between instance numbers and roles
in which each instance has exactly one role, different instances have different roles, and only
instances of the interaction have roles. -/
structure RoleAssignment (δ : Interaction ι) (role : Nat → X → Prop) : Prop where
  lt : ∀ n r, role n r → n < δ.instances.length
  exists_role : ∀ n < δ.instances.length, ∃ r, role n r
  unique : ∀ n r r', role n r → role n r' → r = r'
  injective : ∀ n n' r, role n r → role n' r → n = n'

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {δ δ' : Interaction ι}
  {role role' : Nat → X → Prop}

/-- An occurrence of an instance with the role `r` holds the same item as the occurrence at the
same position of an instance with the same role in another interaction. -/
theorem item_eq_of_roles {lab : X → Option ι} (hlab : ∀ n r, role n r → δ.instances[n]? = lab r)
    (hlab' : ∀ n r, role' n r → δ'.instances[n]? = lab r) {n n' : Nat} {r : X}
    (hn : role n r) (hn' : role' n' r) (p : Nat) :
    δ'.item P ⟨n', p⟩ = δ.item P ⟨n, p⟩ := by
  simp only [item, hlab n r hn, hlab' n' r hn']

/-- **Links go to links**: when the instances of `δ` and `δ'` carry roles as in
`isomorphic_of_roles`, and `φ` sends each instance of `δ` to an instance of `δ'` with the same
role, every link of `δ` becomes a link of `δ'`. -/
theorem linked_relabel_of_roles (hδ : δ.Accepted P A .closed) (hδ' : δ'.Accepted P A .closed)
    (hr : RoleAssignment δ role) (hr' : RoleAssignment δ' role')
    {lab : X → Option ι} (hlab : ∀ n r, role n r → δ.instances[n]? = lab r)
    (hlab' : ∀ n r, role' n r → δ'.instances[n]? = lab r)
    {link : X × Nat → X × Nat → Prop} (hlink : ∀ a b c, link a b → link a c → b = c)
    (hlinks : ∀ l ∈ δ.links, ∀ r₁ r₂, role l.1.inst r₁ → role l.2.inst r₂ →
      link (r₁, l.1.pos) (r₂, l.2.pos) ∧ link (r₂, l.2.pos) (r₁, l.1.pos))
    (hlinks' : ∀ l ∈ δ'.links, ∀ r₁ r₂, role' l.1.inst r₁ → role' l.2.inst r₂ →
      link (r₁, l.1.pos) (r₂, l.2.pos) ∧ link (r₂, l.2.pos) (r₁, l.1.pos))
    {φ : Nat → Nat} (hφ : ∀ n r, role n r → role' (φ n) r) {l : Link} (hl : l ∈ δ.links) :
    δ'.Linked (l.1.relabel φ) (l.2.relabel φ) := by
  obtain ⟨x, y, hx, hy, hA, -⟩ := hδ.admissible.complementary l hl
  obtain ⟨r₁, hr₁⟩ := hr.exists_role _ (inst_lt_of_literal_eq_some hx)
  obtain ⟨r₂, hr₂⟩ := hr.exists_role _ (inst_lt_of_literal_eq_some hy)
  have hlr := (hlinks l hl r₁ r₂ hr₁ hr₂).1
  -- the first end keeps its literal, so it is linked in `δ'`
  have hx' : δ'.literal P (l.1.relabel φ) = some x := by
    have h := item_eq_of_roles (P := P) hlab hlab' hr₁ (hφ _ _ hr₁) l.1.pos
    simp only [literal, Occurrence.relabel] at hx ⊢
    rw [h]
    exact hx
  obtain ⟨o, ho⟩ := exists_linked_of_mem_endpoints (hδ'.complete _ x hx' hA)
  -- the other end has the role and position that the relation gives
  have hlink' : ∃ r, role' o.inst r ∧ link (r₁, l.1.pos) (r, o.pos) := by
    rcases ho with ho | ho
    · obtain ⟨-, y', -, hy', -, -⟩ := hδ'.admissible.complementary _ ho
      obtain ⟨r, hr⟩ := hr'.exists_role _ (inst_lt_of_literal_eq_some hy')
      exact ⟨r, hr, (hlinks' _ ho r₁ r (hφ _ _ hr₁) hr).1⟩
    · obtain ⟨y', -, hy', -, -, -⟩ := hδ'.admissible.complementary _ ho
      obtain ⟨r, hr⟩ := hr'.exists_role _ (inst_lt_of_literal_eq_some hy')
      exact ⟨r, hr, (hlinks' _ ho r r₁ hr (hφ _ _ hr₁)).2⟩
  obtain ⟨r, hr, hlo⟩ := hlink'
  obtain ⟨hrr, hpos⟩ := Prod.mk.inj (hlink _ _ _ hlo hlr)
  subst hrr
  have hinst : o.inst = φ l.2.inst := hr'.injective _ _ _ hr (hφ _ _ hr₂)
  have : o = l.2.relabel φ := Occurrence.eq_mk hinst hpos
  rw [← this]
  exact ho

/-- **Interactions whose instances carry the same roles are isomorphic**: let `δ` and `δ'` be
accepted interactions, closed on the same symbols, with role assignments that have the same roles;
let the role of an instance fix its index; and let the role and position at the other end of
each link be determined by those at its first end, through one relation for both. Then `δ` and
`δ'` are isomorphic, by the map that keeps roles. -/
theorem isomorphic_of_roles (hδ : δ.Accepted P A .closed) (hδ' : δ'.Accepted P A .closed)
    (hr : RoleAssignment δ role) (hr' : RoleAssignment δ' role')
    (hsame : ∀ r, (∃ n, role n r) ↔ ∃ n, role' n r)
    (lab : X → Option ι) (hlab : ∀ n r, role n r → δ.instances[n]? = lab r)
    (hlab' : ∀ n r, role' n r → δ'.instances[n]? = lab r)
    (link : X × Nat → X × Nat → Prop) (hlink : ∀ a b c, link a b → link a c → b = c)
    (hlinks : ∀ l ∈ δ.links, ∀ r₁ r₂, role l.1.inst r₁ → role l.2.inst r₂ →
      link (r₁, l.1.pos) (r₂, l.2.pos) ∧ link (r₂, l.2.pos) (r₁, l.1.pos))
    (hlinks' : ∀ l ∈ δ'.links, ∀ r₁ r₂, role' l.1.inst r₁ → role' l.2.inst r₂ →
      link (r₁, l.1.pos) (r₂, l.2.pos) ∧ link (r₂, l.2.pos) (r₁, l.1.pos)) :
    δ.Isomorphic δ' := by
  classical
  -- the instance of the other interaction with the same role
  let φ : Nat → Nat := fun n => if h : ∃ n' r, role n r ∧ role' n' r then h.choose else 0
  let ψ : Nat → Nat := fun n => if h : ∃ n' r, role' n r ∧ role n' r then h.choose else 0
  have hφ : ∀ n r, role n r → role' (φ n) r := by
    intro n r hn
    obtain ⟨n', hn'⟩ := (hsame r).1 ⟨n, hn⟩
    have h : ∃ n' r, role n r ∧ role' n' r := ⟨n', r, hn, hn'⟩
    obtain ⟨r', h₁, h₂⟩ := h.choose_spec
    have hφn : φ n = h.choose := dite_eq_left h
    rw [hφn, hr.unique _ _ _ hn h₁]
    exact h₂
  have hψ : ∀ n r, role' n r → role (ψ n) r := by
    intro n r hn
    obtain ⟨n', hn'⟩ := (hsame r).2 ⟨n, hn⟩
    have h : ∃ n' r, role' n r ∧ role n' r := ⟨n', r, hn, hn'⟩
    obtain ⟨r', h₁, h₂⟩ := h.choose_spec
    have hψn : ψ n = h.choose := dite_eq_left h
    rw [hψn, hr'.unique _ _ _ hn h₁]
    exact h₂
  refine ⟨{
    toFun := φ
    invFun := ψ
    toFun_lt := fun n hn => ?_
    invFun_lt := fun n hn => ?_
    left_inv := fun n hn => ?_
    right_inv := fun n hn => ?_
    label := fun n hn => ?_
    links_fwd := fun l hl => ?_
    links_bwd := fun l hl => ?_ }⟩
  · obtain ⟨r, h⟩ := hr.exists_role n hn
    exact hr'.lt _ _ (hφ n r h)
  · obtain ⟨r, h⟩ := hr'.exists_role n hn
    exact hr.lt _ _ (hψ n r h)
  · obtain ⟨r, h⟩ := hr.exists_role n hn
    exact hr.injective _ _ _ (hψ _ _ (hφ n r h)) h
  · obtain ⟨r, h⟩ := hr'.exists_role n hn
    exact hr'.injective _ _ _ (hφ _ _ (hψ n r h)) h
  · obtain ⟨r, h⟩ := hr.exists_role n hn
    rw [hlab _ _ h, hlab' _ _ (hφ n r h)]
  · exact linked_relabel_of_roles hδ hδ' hr hr' hlab hlab' hlink hlinks hlinks' hφ hl
  · exact linked_relabel_of_roles hδ' hδ hr' hr hlab' hlab hlink hlinks' hlinks hψ hl

end Interaction

end TranscendentalSyntax
