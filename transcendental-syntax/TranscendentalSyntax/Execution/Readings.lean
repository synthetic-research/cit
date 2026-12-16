import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Execution.Invariance
import TranscendentalSyntax.Interactions.Variants

/-!
# Two readings of an equality of executions

An execution has two presentations: its classes, each with the resolvent of a fixed
representative, and the set of its resolvents, each up to variants (`Clause.Variant`: up to
permutation and renaming). Comparing two executions in each presentation gives two readings of an
equality between them.

* **The same resolvents** (`Execution.SameResolvents`): each class of either execution has a class
  of the other with a variant resolvent.
* **The same counts** (`Execution.SameCounts`): mutually inverse maps between the classes of the two
  executions under which corresponding classes have variant resolvents. The two executions then have
  the same resolvents with the same multiplicities.

The two executions may be of different programmes, on different symbols and with different
completions. An execution is the family of its resolvents, indexed by its classes, and both readings
compare any two families of clauses; they are defined for families first, so that they also compare
programmes:

* the same clauses (`Readings.SameClauses`): each clause of either family is a variant of a clause of
  the other;
* a matching (`Readings.Matching`): mutually inverse maps between the indices of the two families
  under which corresponding clauses are variants; the same counts (`Readings.SameCounts`) when one
  exists.

What is proved:

* both readings are equivalence relations (`refl`, `symm` and `trans`, for families and for
  executions), and the same counts give the same clauses (`Readings.SameCounts.sameClauses`), hence
  the same resolvents (`Execution.SameCounts.sameResolvents`);
* the same resolvents, stated with accepted interactions instead of classes
  (`Execution.sameResolvents_iff`);
* the same counts are a bijection of classes that preserves resolvents up to variants
  (`Readings.Matching.ofBijective`, `Execution.sameCounts_iff_exists_bijective`);
* **counts per clause** (`Readings.ExactlyWith`, `Execution.ExactlyWith`): exactly `n` classes have a
  resolvent that is a variant of a given clause. The number is unique
  (`Readings.ExactlyWith.unique`) and a matching preserves it (`Readings.Matching.exactlyWith`,
  `Execution.SameCounts.exactlyWith_iff`). So two executions in which some clause occurs a different
  number of times do not have the same counts (`Execution.not_sameCounts_of_exactlyWith`).

Sources. The paper's Definition 2.13 (`def:readings`): "`Φ ≃_E Φ′` when they have the same set of
entries; `Φ ≃_# Φ′` when there is a bijection between their stars that preserves entries, that is,
when they have the same entries with the same multiplicities. Thus `Ex(Φ) ≃_# Ex(Φ′)` means that there
is an entry-preserving bijection from `Cl(Φ)` to `Cl(Φ′)`." An entry is a star up to renaming of
variables and reordering of rays (the paper's Definition 2.11, `def:execution`, item 2, F8), here a
clause up to `Clause.Variant`; a star of the execution as a constellation is the resolvent of a class
(item 1, F7). `≃_E` is `Readings.SameClauses`, and `≃_#` is `Readings.SameCounts`; on executions they
are `Execution.SameResolvents` and `Execution.SameCounts`. The paper's Example 2.14 (`ex:readings`)
shows that the readings differ, with `[+c] + [−c]` and `[+c] + [−c] + [−c]`; that computation is not
in this module.
-/

namespace TranscendentalSyntax

universe u u' u'' v w w' w''

variable {Symbol : Type v}

namespace Readings

variable {κ : Type w} {κ' : Type w'} {κ'' : Type w''}

/-! ## Families of clauses -/

/-- The same clauses: each clause of either family is a variant of a clause of the other. This is
the paper's `≃_E` (Definition 2.13, `def:readings`). -/
def SameClauses (F : κ → Clause Symbol) (F' : κ' → Clause Symbol) : Prop :=
  (∀ k, ∃ k', Clause.Variant (F k) (F' k')) ∧ ∀ k', ∃ k, Clause.Variant (F' k') (F k)

/-- A matching of two families of clauses: mutually inverse maps between their indices under which
corresponding clauses are variants. -/
structure Matching (F : κ → Clause Symbol) (F' : κ' → Clause Symbol) where
  toFun : κ → κ'
  invFun : κ' → κ
  left_inv : ∀ k, invFun (toFun k) = k
  right_inv : ∀ k', toFun (invFun k') = k'
  variant : ∀ k, Clause.Variant (F k) (F' (toFun k))

/-- The same counts: the two families have a matching. Each clause of either family is then, up to
variants, a clause of the other, as many times. This is the paper's `≃_#` (Definition 2.13,
`def:readings`). -/
def SameCounts (F : κ → Clause Symbol) (F' : κ' → Clause Symbol) : Prop :=
  Nonempty (Matching F F')

namespace SameClauses

theorem refl (F : κ → Clause Symbol) : SameClauses F F :=
  ⟨fun k => ⟨k, Clause.Variant.refl _⟩, fun k => ⟨k, Clause.Variant.refl _⟩⟩

theorem symm {F : κ → Clause Symbol} {F' : κ' → Clause Symbol} (h : SameClauses F F') :
    SameClauses F' F :=
  ⟨h.2, h.1⟩

theorem trans {F : κ → Clause Symbol} {F' : κ' → Clause Symbol} {F'' : κ'' → Clause Symbol}
    (h : SameClauses F F') (h' : SameClauses F' F'') : SameClauses F F'' := by
  refine ⟨fun k => ?_, fun k'' => ?_⟩
  · obtain ⟨k', hk'⟩ := h.1 k
    obtain ⟨k'', hk''⟩ := h'.1 k'
    exact ⟨k'', hk'.trans hk''⟩
  · obtain ⟨k', hk'⟩ := h'.2 k''
    obtain ⟨k, hk⟩ := h.2 k'
    exact ⟨k, hk'.trans hk⟩

end SameClauses

namespace Matching

variable {F : κ → Clause Symbol} {F' : κ' → Clause Symbol} {F'' : κ'' → Clause Symbol}

/-- The identity matching. -/
def refl (F : κ → Clause Symbol) : Matching F F where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  variant k := Clause.Variant.refl (F k)

/-- The inverse matching. -/
def symm (m : Matching F F') : Matching F' F where
  toFun := m.invFun
  invFun := m.toFun
  left_inv := m.right_inv
  right_inv := m.left_inv
  variant k' := by
    have h := m.variant (m.invFun k')
    rw [m.right_inv k'] at h
    exact h.symm

/-- The composite of two matchings. -/
def trans (m : Matching F F') (m' : Matching F' F'') : Matching F F'' where
  toFun k := m'.toFun (m.toFun k)
  invFun k'' := m.invFun (m'.invFun k'')
  left_inv k := by rw [m'.left_inv, m.left_inv]
  right_inv k'' := by rw [m.right_inv, m'.right_inv]
  variant k := (m.variant k).trans (m'.variant (m.toFun k))

theorem toFun_injective (m : Matching F F') : Function.Injective m.toFun := fun a b h => by
  rw [← m.left_inv a, h, m.left_inv b]

theorem toFun_surjective (m : Matching F F') : Function.Surjective m.toFun :=
  fun k' => ⟨m.invFun k', m.right_inv k'⟩

/-- A bijection between the indices under which corresponding clauses are variants is a
matching. -/
noncomputable def ofBijective (f : κ → κ') (hinj : Function.Injective f)
    (hsurj : Function.Surjective f) (hv : ∀ k, Clause.Variant (F k) (F' (f k))) :
    Matching F F' where
  toFun := f
  invFun k' := Classical.choose (hsurj k')
  left_inv k := hinj (Classical.choose_spec (hsurj (f k)))
  right_inv k' := Classical.choose_spec (hsurj k')
  variant := hv

end Matching

namespace SameCounts

theorem refl (F : κ → Clause Symbol) : SameCounts F F :=
  ⟨Matching.refl F⟩

theorem symm {F : κ → Clause Symbol} {F' : κ' → Clause Symbol} (h : SameCounts F F') :
    SameCounts F' F :=
  h.elim fun m => ⟨m.symm⟩

theorem trans {F : κ → Clause Symbol} {F' : κ' → Clause Symbol} {F'' : κ'' → Clause Symbol}
    (h : SameCounts F F') (h' : SameCounts F' F'') : SameCounts F F'' :=
  h.elim fun m => h'.elim fun m' => ⟨m.trans m'⟩

/-- The same counts give the same clauses. -/
theorem sameClauses {F : κ → Clause Symbol} {F' : κ' → Clause Symbol} (h : SameCounts F F') :
    SameClauses F F' := by
  obtain ⟨m⟩ := h
  exact ⟨fun k => ⟨m.toFun k, m.variant k⟩, fun k' => ⟨m.invFun k', m.symm.variant k'⟩⟩

/-- The same counts are a bijection between the indices under which corresponding clauses are
variants. -/
theorem iff_exists_bijective {F : κ → Clause Symbol} {F' : κ' → Clause Symbol} :
    SameCounts F F' ↔ ∃ f : κ → κ', Function.Injective f ∧ Function.Surjective f ∧
      ∀ k, Clause.Variant (F k) (F' (f k)) := by
  constructor
  · rintro ⟨m⟩
    exact ⟨m.toFun, m.toFun_injective, m.toFun_surjective, m.variant⟩
  · rintro ⟨f, hinj, hsurj, hv⟩
    exact ⟨Matching.ofBijective f hinj hsurj hv⟩

end SameCounts

/-! ## Counts per clause -/

/-- Exactly `n` indices of the family carry a variant of the clause `η`: a list without repetition
names them all, and it has length `n`. -/
def ExactlyWith (F : κ → Clause Symbol) (η : Clause Symbol) (n : Nat) : Prop :=
  ∃ L : List κ, L.Nodup ∧ L.length = n ∧ ∀ k, Clause.Variant (F k) η ↔ k ∈ L

/-- The number of indices that carry a variant of a clause is unique. -/
theorem ExactlyWith.unique {F : κ → Clause Symbol} {η : Clause Symbol} {n m : Nat}
    (h : ExactlyWith F η n) (h' : ExactlyWith F η m) : n = m := by
  obtain ⟨L, hL, rfl, hmem⟩ := h
  obtain ⟨L', hL', rfl, hmem'⟩ := h'
  exact ((List.perm_ext_iff_of_nodup hL hL').mpr
    fun k => (hmem k).symm.trans (hmem' k)).length_eq

/-- No index carries a variant of `η` exactly when the count is zero. -/
theorem exactlyWith_zero_iff {F : κ → Clause Symbol} {η : Clause Symbol} :
    ExactlyWith F η 0 ↔ ∀ k, ¬ Clause.Variant (F k) η := by
  constructor
  · rintro ⟨L, -, hlen, hmem⟩ k hk
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    exact List.not_mem_nil ((hmem k).mp hk)
  · intro h
    exact ⟨[], List.nodup_nil, rfl, fun k => ⟨fun hk => absurd hk (h k), fun hk => absurd hk
      List.not_mem_nil⟩⟩

/-- A matching preserves the number of indices that carry a variant of each clause. -/
theorem Matching.exactlyWith {F : κ → Clause Symbol} {F' : κ' → Clause Symbol}
    (m : Matching F F') {η : Clause Symbol} {n : Nat} (h : ExactlyWith F η n) :
    ExactlyWith F' η n := by
  obtain ⟨L, hL, hlen, hmem⟩ := h
  refine ⟨L.map m.toFun, ?_, by rw [List.length_map, hlen], fun k' => ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact hL.imp fun hab e => hab (m.toFun_injective e)
  · constructor
    · intro hk'
      have hk : Clause.Variant (F (m.invFun k')) η := (m.symm.variant k').symm.trans hk'
      exact List.mem_map.mpr ⟨m.invFun k', (hmem _).mp hk, m.right_inv k'⟩
    · intro hk'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk'
      exact (m.variant k).symm.trans ((hmem k).mpr hk)

/-- With the same counts, each clause is carried by as many indices on either side. -/
theorem SameCounts.exactlyWith_iff {F : κ → Clause Symbol} {F' : κ' → Clause Symbol}
    (h : SameCounts F F') {η : Clause Symbol} {n : Nat} :
    ExactlyWith F η n ↔ ExactlyWith F' η n := by
  obtain ⟨m⟩ := h
  exact ⟨m.exactlyWith, m.symm.exactlyWith⟩

/-- Two families in which a clause is carried by different numbers of indices do not have the same
counts. -/
theorem not_sameCounts_of_exactlyWith {F : κ → Clause Symbol} {F' : κ' → Clause Symbol}
    {η : Clause Symbol} {n n' : Nat} (h : ExactlyWith F η n) (h' : ExactlyWith F' η n')
    (hne : n ≠ n') : ¬ SameCounts F F' :=
  fun hs => hne ((hs.exactlyWith_iff.mp h).unique h')

end Readings

/-! ## Executions -/

namespace Execution

variable {ι : Type u} {ι' : Type u'} {ι'' : Type u''} [DecidableEq Symbol]

/-- The same resolvents: each class of either execution has a class of the other with a variant
resolvent. The paper's `≃_E` (Definition 2.13, `def:readings`) between executions. -/
def SameResolvents (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion)
    (P' : ι' → Clause Symbol) (A' : Symbol → Prop) (c' : Completion) : Prop :=
  Readings.SameClauses (resolvent P A c) (resolvent P' A' c')

/-- The same counts: mutually inverse maps between the classes of the two executions under which
corresponding classes have variant resolvents. The paper's `≃_#` (Definition 2.13,
`def:readings`) between executions. -/
def SameCounts (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion)
    (P' : ι' → Clause Symbol) (A' : Symbol → Prop) (c' : Completion) : Prop :=
  Readings.SameCounts (resolvent P A c) (resolvent P' A' c')

/-- Exactly `n` classes of the execution have a resolvent that is a variant of `η`. -/
def ExactlyWith (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion) (η : Clause Symbol)
    (n : Nat) : Prop :=
  Readings.ExactlyWith (resolvent P A c) η n

variable {P : ι → Clause Symbol} {A : Symbol → Prop} {c : Completion}
  {P' : ι' → Clause Symbol} {A' : Symbol → Prop} {c' : Completion}
  {P'' : ι'' → Clause Symbol} {A'' : Symbol → Prop} {c'' : Completion}

namespace SameResolvents

theorem refl (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion) :
    SameResolvents P A c P A c :=
  Readings.SameClauses.refl _

theorem symm (h : SameResolvents P A c P' A' c') : SameResolvents P' A' c' P A c :=
  Readings.SameClauses.symm h

theorem trans (h : SameResolvents P A c P' A' c') (h' : SameResolvents P' A' c' P'' A'' c'') :
    SameResolvents P A c P'' A'' c'' :=
  Readings.SameClauses.trans h h'

end SameResolvents

namespace SameCounts

theorem refl (P : ι → Clause Symbol) (A : Symbol → Prop) (c : Completion) :
    SameCounts P A c P A c :=
  Readings.SameCounts.refl _

theorem symm (h : SameCounts P A c P' A' c') : SameCounts P' A' c' P A c :=
  Readings.SameCounts.symm h

theorem trans (h : SameCounts P A c P' A' c') (h' : SameCounts P' A' c' P'' A'' c'') :
    SameCounts P A c P'' A'' c'' :=
  Readings.SameCounts.trans h h'

/-- The same counts give the same resolvents. -/
theorem sameResolvents (h : SameCounts P A c P' A' c') : SameResolvents P A c P' A' c' :=
  Readings.SameCounts.sameClauses h

/-- With the same counts, each clause is the resolvent of as many classes on either side, up to
variants. -/
theorem exactlyWith_iff (h : SameCounts P A c P' A' c') {η : Clause Symbol} {n : Nat} :
    ExactlyWith P A c η n ↔ ExactlyWith P' A' c' η n :=
  Readings.SameCounts.exactlyWith_iff h

end SameCounts

/-- The same counts are a bijection between the classes that preserves resolvents up to
variants. -/
theorem sameCounts_iff_exists_bijective :
    SameCounts P A c P' A' c' ↔
      ∃ F : Execution P A c → Execution P' A' c', Function.Injective F ∧ Function.Surjective F ∧
        ∀ κ, Clause.Variant (resolvent P A c κ) (resolvent P' A' c' (F κ)) :=
  Readings.SameCounts.iff_exists_bijective

/-- The number of classes whose resolvent is a variant of a clause is unique. -/
theorem ExactlyWith.unique {η : Clause Symbol} {n m : Nat} (h : ExactlyWith P A c η n)
    (h' : ExactlyWith P A c η m) : n = m :=
  Readings.ExactlyWith.unique h h'

/-- Two executions in which some clause is, up to variants, the resolvent of different numbers of
classes do not have the same counts. -/
theorem not_sameCounts_of_exactlyWith {η : Clause Symbol} {n n' : Nat}
    (h : ExactlyWith P A c η n) (h' : ExactlyWith P' A' c' η n') (hne : n ≠ n') :
    ¬ SameCounts P A c P' A' c' :=
  Readings.not_sameCounts_of_exactlyWith h h' hne

/-- The same resolvents, with accepted interactions: each accepted interaction of either execution
has a variant resolvent to that of an accepted interaction of the other. -/
theorem sameResolvents_iff :
    SameResolvents P A c P' A' c' ↔
      (∀ δ : Interaction ι, δ.Accepted P A c →
        ∃ δ' : Interaction ι', δ'.Accepted P' A' c' ∧
          Clause.Variant (δ.resolvent P) (δ'.resolvent P')) ∧
      ∀ δ' : Interaction ι', δ'.Accepted P' A' c' →
        ∃ δ : Interaction ι, δ.Accepted P A c ∧
          Clause.Variant (δ'.resolvent P') (δ.resolvent P) := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨fun δ hδ => ?_, fun δ' hδ' => ?_⟩
    · obtain ⟨κ', hκ'⟩ := h (mk P A c δ hδ)
      exact ⟨rep P' A' c' κ', rep_accepted P' A' c' κ', (resolvent_mk_variant hδ).symm.trans hκ'⟩
    · obtain ⟨κ, hκ⟩ := h' (mk P' A' c' δ' hδ')
      exact ⟨rep P A c κ, rep_accepted P A c κ, (resolvent_mk_variant hδ').symm.trans hκ⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun κ => ?_, fun κ' => ?_⟩
    · obtain ⟨δ', hδ', hv⟩ := h (rep P A c κ) (rep_accepted P A c κ)
      exact ⟨mk P' A' c' δ' hδ', hv.trans (resolvent_mk_variant hδ').symm⟩
    · obtain ⟨δ, hδ, hv⟩ := h' (rep P' A' c' κ') (rep_accepted P' A' c' κ')
      exact ⟨mk P A c δ hδ, hv.trans (resolvent_mk_variant hδ).symm⟩

end Execution

end TranscendentalSyntax
