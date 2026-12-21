import TranscendentalSyntax.Interactions.Interaction

/-!
# Interactions from lists of roles

An interaction can be given by roles: a list `roles` of distinct roles, an index `lab r` for each
role, and a list `rl` of links between roles and positions. Its instances are the indices of the
roles, in order, and each link `((r, p), (r', p'))` joins position `p` of the instance of `r` to
position `p'` of the instance of `r'` (`Interaction.ofRoles`). The instance of a role is its place
in the list (`Interaction.roleOcc`), so reasoning about the interaction comes down to reasoning
about roles:

* the instance of a role has its index, and every instance is the instance of a role
  (`Interaction.ofRoles_getElem?_idxOf`, `Interaction.exists_role_of_lt`);
* two role occurrences are linked exactly when `rl` joins them, in one order or the other
  (`Interaction.linked_roleOcc_iff`);
* the ends of the links are distinct when those of `rl` are (`Interaction.ofRoles_endpoints_nodup`),
  and an occurrence is an end of a link exactly when its role and position are an end of `rl`
  (`Interaction.roleOcc_mem_endpoints_iff`);
* a link of `rl` makes the instances of its roles adjacent (`Interaction.ofRoles_adjacent`).

The converse in step (f) of the proof of the theorem "Tight types at F_rec" (LOG-154), being placed
in Paper III (Logic) Section 5.6, builds the interaction of given data this way, with the main
clauses, the clauses at the slots and the auxiliary clauses as roles. No source states this
construction separately.

Declarations used: `Interaction.Linked`, `Interaction.Adjacent`, `Interaction.endpoints`,
`Interaction.item`, `Occurrence` (from `Interactions.Interaction`).
-/

namespace TranscendentalSyntax

universe u v w

namespace Interaction

variable {ι : Type u} {Symbol : Type v} {X : Type w}

/-- **The list of a map is free of repetitions** when the list is and the map is injective on
it. -/
theorem nodup_map_of_injOn {α : Type w} {β : Type v} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hf, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_injOn (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) h.2⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.1 hm
    exact h.1 (hf a (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) hfy.symm ▸ hy)

variable [DecidableEq X]

/-- **The interaction of a list of roles**: instance `k` has the index of the `k`-th role, and
each link `((r, p), (r', p'))` of `rl` joins position `p` of the instance of `r` to position `p'`
of the instance of `r'`. -/
def ofRoles (roles : List X) (lab : X → ι) (rl : List ((X × Nat) × (X × Nat))) :
    Interaction ι where
  instances := roles.map lab
  links := rl.map fun l => (⟨roles.idxOf l.1.1, l.1.2⟩, ⟨roles.idxOf l.2.1, l.2.2⟩)

/-- The occurrence of a role and a position: the position in the instance of the role. -/
def roleOcc (roles : List X) (p : X × Nat) : Occurrence :=
  ⟨roles.idxOf p.1, p.2⟩

variable {roles : List X} {lab : X → ι} {rl : List ((X × Nat) × (X × Nat))}

theorem getElem?_idxOf_of_mem {r : X} (hr : r ∈ roles) : roles[roles.idxOf r]? = some r := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hr), List.getElem_idxOf]

/-- Roles of the list have different places. -/
theorem idxOf_inj {r r' : X} (hr : r ∈ roles) (hr' : r' ∈ roles)
    (h : roles.idxOf r = roles.idxOf r') : r = r' := by
  have e := getElem?_idxOf_of_mem hr
  rw [h, getElem?_idxOf_of_mem hr', Option.some.injEq] at e
  exact e.symm

theorem roleOcc_inj {p p' : X × Nat} (hp : p.1 ∈ roles) (hp' : p'.1 ∈ roles)
    (h : roleOcc roles p = roleOcc roles p') : p = p' := by
  simp only [roleOcc, Occurrence.mk.injEq] at h
  exact Prod.ext (idxOf_inj hp hp' h.1) h.2

theorem ofRoles_length : (ofRoles roles lab rl).instances.length = roles.length :=
  List.length_map _

/-- **The instance of a role has its index.** -/
theorem ofRoles_getElem?_idxOf {r : X} (hr : r ∈ roles) :
    (ofRoles roles lab rl).instances[roles.idxOf r]? = some (lab r) := by
  show (roles.map lab)[roles.idxOf r]? = some (lab r)
  rw [List.getElem?_map, getElem?_idxOf_of_mem hr]
  rfl

/-- **Every instance is the instance of a role**, when the roles are distinct. -/
theorem exists_role_of_lt (hnd : roles.Nodup) {m : Nat}
    (hm : m < (ofRoles roles lab rl).instances.length) : ∃ r ∈ roles, m = roles.idxOf r := by
  rw [ofRoles_length] at hm
  exact ⟨roles[m], List.getElem_mem hm, (hnd.idxOf_getElem m hm).symm⟩

/-- The item at a position of the instance of a role is that of its clause. -/
theorem ofRoles_item {P : ι → Clause Symbol} {r : X} (hr : r ∈ roles) (p : Nat) :
    (ofRoles roles lab rl).item P (roleOcc roles (r, p)) = (P (lab r))[p]? := by
  simp only [item, roleOcc, ofRoles_getElem?_idxOf hr, Option.bind_some]

theorem mem_ofRoles_links {o o' : Occurrence} :
    (o, o') ∈ (ofRoles roles lab rl).links ↔
      ∃ l ∈ rl, roleOcc roles l.1 = o ∧ roleOcc roles l.2 = o' := by
  show (o, o') ∈ rl.map _ ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨l, hl, e⟩
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact ⟨l, hl, e₁, e₂⟩
  · rintro ⟨l, hl, e₁, e₂⟩
    exact ⟨l, hl, Prod.ext e₁ e₂⟩

/-- **A link of `rl` links the occurrences of its roles.** -/
theorem linked_roleOcc_of_mem {p p' : X × Nat} (h : (p, p') ∈ rl) :
    (ofRoles roles lab rl).Linked (roleOcc roles p) (roleOcc roles p') :=
  Or.inl (mem_ofRoles_links.2 ⟨_, h, rfl, rfl⟩)

/-- **Two role occurrences are linked exactly when `rl` joins them**, in one order or the
other. -/
theorem linked_roleOcc_iff (hrl : ∀ l ∈ rl, l.1.1 ∈ roles ∧ l.2.1 ∈ roles) {p p' : X × Nat}
    (hp : p.1 ∈ roles) (hp' : p'.1 ∈ roles) :
    (ofRoles roles lab rl).Linked (roleOcc roles p) (roleOcc roles p') ↔
      (p, p') ∈ rl ∨ (p', p) ∈ rl := by
  constructor
  · rintro (h | h)
    · obtain ⟨l, hl, e₁, e₂⟩ := mem_ofRoles_links.1 h
      have h₁ := roleOcc_inj (hrl l hl).1 hp e₁
      have h₂ := roleOcc_inj (hrl l hl).2 hp' e₂
      exact Or.inl (h₁ ▸ h₂ ▸ hl)
    · obtain ⟨l, hl, e₁, e₂⟩ := mem_ofRoles_links.1 h
      have h₁ := roleOcc_inj (hrl l hl).1 hp' e₁
      have h₂ := roleOcc_inj (hrl l hl).2 hp e₂
      exact Or.inr (h₁ ▸ h₂ ▸ hl)
  · rintro (h | h)
    · exact linked_roleOcc_of_mem h
    · exact (linked_roleOcc_of_mem h).symm

theorem ofRoles_endpoints :
    (ofRoles roles lab rl).endpoints =
      (rl.flatMap fun l => [l.1, l.2]).map (roleOcc roles) := by
  show (rl.map _).flatMap _ = _
  rw [List.flatMap_map, List.map_flatMap]
  rfl

/-- **The ends of the links are distinct** when those of `rl` are. -/
theorem ofRoles_endpoints_nodup (hrl : ∀ l ∈ rl, l.1.1 ∈ roles ∧ l.2.1 ∈ roles)
    (hnd : (rl.flatMap fun l => [l.1, l.2]).Nodup) : (ofRoles roles lab rl).endpoints.Nodup := by
  rw [ofRoles_endpoints]
  refine nodup_map_of_injOn (fun p hp p' hp' e => ?_) hnd
  have mem : ∀ q ∈ rl.flatMap (fun l => [l.1, l.2]), q.1 ∈ roles := by
    intro q hq
    obtain ⟨l, hl, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (hrl l hl).1
    · rw [List.mem_singleton] at hq
      subst hq
      exact (hrl l hl).2
  exact roleOcc_inj (mem p hp) (mem p' hp') e

/-- **An occurrence of a role is an end of a link** exactly when its role and position are an end
of `rl`. -/
theorem roleOcc_mem_endpoints_iff (hrl : ∀ l ∈ rl, l.1.1 ∈ roles ∧ l.2.1 ∈ roles)
    {p : X × Nat} (hp : p.1 ∈ roles) :
    roleOcc roles p ∈ (ofRoles roles lab rl).endpoints ↔ ∃ l ∈ rl, l.1 = p ∨ l.2 = p := by
  rw [ofRoles_endpoints, List.mem_map]
  constructor
  · rintro ⟨q, hq, e⟩
    obtain ⟨l, hl, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨l, hl, Or.inl (roleOcc_inj (hrl l hl).1 hp e)⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨l, hl, Or.inr (roleOcc_inj (hrl l hl).2 hp e)⟩
  · rintro ⟨l, hl, h | h⟩
    · exact ⟨p, List.mem_flatMap.2 ⟨l, hl, h ▸ List.mem_cons_self ..⟩, rfl⟩
    · exact ⟨p, List.mem_flatMap.2 ⟨l, hl, h ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩,
        rfl⟩

/-- **A link of `rl` makes the instances of its roles adjacent.** -/
theorem ofRoles_adjacent {l : (X × Nat) × (X × Nat)} (hl : l ∈ rl) :
    (ofRoles roles lab rl).Adjacent (roles.idxOf l.1.1) (roles.idxOf l.2.1) :=
  ⟨(roleOcc roles l.1, roleOcc roles l.2), mem_ofRoles_links.2 ⟨l, hl, rfl, rfl⟩,
    Or.inl ⟨rfl, rfl⟩⟩

end Interaction

end TranscendentalSyntax
