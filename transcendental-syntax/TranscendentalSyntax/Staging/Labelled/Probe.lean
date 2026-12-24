import TranscendentalSyntax.Staging.Labelled.Coherence
import TranscendentalSyntax.Execution.Trees

/-!
# Hiding adequacy: rigidity is necessary

Paper I (Structure) at main 0e8f3800, Theorem 6.8(3) (STR-108), the necessity of
`rig_pub(A, B)`, for programmes whose clauses carry no groups and `A ⊆ B`. `rig_pub(A, B)` holds
for `X` exactly when the comparison `q` is injective for every programme `W` free of `A`
(`Programme.rigidPub_iff`), and plain programmes free of `A` suffice to detect its failure
(`Programme.rigidPub_iff_embed`). Sufficiency is `Programme.expansionClass_injective_of_rigidPub`
(`Staging/Labelled/Fibres.lean`).

The proof is the paper's probe (the proof of Theorem 6.8(3), in the appendix of Paper I).
Suppose that a self-isomorphism `e` of the representative `δ_c` of a class `c` of `X` on `A`
moves an unlinked occurrence `u` whose label is a literal on `B ∖ A`.

* **The probe** (`Programme.probe`): the plain programme with one clause for each position `t`
  of the residual of `c` whose label is a literal on `B ∖ A`, namely `[opp(e_t)]`, `e_t` being the
  value at `t` and `opp(e_t)` its flip (`Programme.probeClause`), indexed by the positions. Its
  literals have the symbols of these labels, so it is free of `A` (`Programme.probe_avoids`).
* **The probed interaction** (`Programme.probeInteraction`): one instance of the residual of
  `c`, and one instance of the probe clause of each such position `t`, linked at `t`
  (`Interaction.probed`). It is accepted over the probe and `X_A` on `B`
  (`Programme.accepted_probeInteraction`, an instance of `Programme.accepted_probed`): each link
  joins `e_t` to its flip on a symbol of `B`; a common unifier sends the variables of every
  instance to those of the residual instance; and it is complete, since a required label of the
  residual is not on `A`, the labels of `X_A` being required on no symbol of `A`
  (`Programme.labelsNotRequired_hide`) and the probe being free of `A`, so it is on `B ∖ A` and
  linked to its probe.
* **A reattachment that is not isomorphic** (`Programme.not_rigidAt_probeInteraction`): the
  reattachment by `e` at the residual instance moves the end of the probe link at the position
  `t` of `u` to the position of the image of `u`, which differs from `t`. An isomorphism of
  interactions keeps the index of each instance, and the indices of the probed interaction are
  distinct, so it fixes every instance and would carry the moved link to a link of the probed
  interaction at the residual position it moved to, where there is none.

By `Programme.expansionClass_injectiveAt_iff`, `q` is then not injective at the class of the
probed interaction (`Programme.not_injective_expansionClass_probe`).

The paper reads the colour of a port on its ray; here, as in `Staging/Labelled/Rigidity.lean`, it
is the symbol of the label, which is the symbol of the value.
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u}

/-- **A clause probed at some of its positions**: instance `0` is an instance of `e`; the `k`-th
position `q` of the list `T` is linked to position `0` of instance `k + 1`, an instance of
`cap q`. -/
def probed (e : ι) (cap : Nat → ι) (T : List Nat) : Interaction ι where
  instances := e :: T.map cap
  links := (List.range T.length).map fun k => (⟨0, T.getD k 0⟩, ⟨k + 1, 0⟩)

variable {e : ι} {cap : Nat → ι} {T : List Nat}

theorem probed_getElem?_zero : (probed e cap T).instances[0]? = some e := rfl

theorem probed_getElem?_succ {k : Nat} :
    (probed e cap T).instances[k + 1]? = T[k]?.map cap := by
  simp [probed, List.getElem?_map]

theorem probed_length : (probed e cap T).instances.length = T.length + 1 := by
  simp [probed]

theorem mem_probed_links {l : Link} :
    l ∈ (probed e cap T).links ↔ ∃ k < T.length, l = (⟨0, T.getD k 0⟩, ⟨k + 1, 0⟩) := by
  simp only [probed, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

/-- **No occurrence of a probed clause is in two links**, when the positions are distinct. -/
theorem probed_endpoints_nodup (hT : T.Nodup) : (probed e cap T).endpoints.Nodup := by
  rw [endpoints_nodup_iff]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := mem_probed_links.1 hl
    intro h
    have := congrArg Occurrence.inst h
    simp at this
  · simp only [probed]
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range).imp_of_mem fun {k k'} hk hk' hlt => ?_
    rw [List.mem_range] at hk hk'
    have hne : T.getD k 0 ≠ T.getD k' 0 := by
      intro h
      have := (List.Nodup.getD_inj hk hk' hT).1 h
      omega
    refine ⟨fun h => hne (congrArg Occurrence.pos h), fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := congrArg Occurrence.inst h
      simp at this
    · have := congrArg Occurrence.inst h
      simp at this
    · have := congrArg Occurrence.inst h
      simp at this
      omega

/-- Every instance of a probed clause is reached from instance `0`. -/
theorem probed_reaches {n : Nat} (hn : n < (probed e cap T).instances.length) :
    (probed e cap T).Reaches 0 n := by
  cases n with
  | zero => exact .refl 0
  | succ k =>
    have hk : k < T.length := by
      rw [probed_length] at hn
      omega
    exact Reaches.single ⟨_, mem_probed_links.2 ⟨k, hk, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

private theorem getD_eq_getElem_of_lt {k : Nat} (hk : k < T.length) : T.getD k 0 = T[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- The link at the `k`-th position. -/
theorem probed_link_mem {k : Nat} (hk : k < T.length) :
    ((⟨0, T[k]⟩, ⟨k + 1, 0⟩) : Link) ∈ (probed e cap T).links :=
  mem_probed_links.2 ⟨k, hk, by rw [getD_eq_getElem_of_lt hk]⟩

/-- The instances of a probed clause are distinct when the positions are distinct, `cap` is
injective and never `e`. -/
theorem probed_instances_nodup (hT : T.Nodup) (hcap : ∀ q q', cap q = cap q' → q = q')
    (he : ∀ q, cap q ≠ e) : (probed e cap T).instances.Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, hT.map cap fun q q' hqq' h => hqq' (hcap q q' h)⟩
  obtain ⟨q, -, hq⟩ := List.mem_map.1 h
  exact he q hq

end Interaction

namespace Programme

open Staging

variable {Symbol : Type v}

/-! ## The probe -/

section Probe

variable (A B : Symbol → Prop) (R : LabelledClause Symbol)

open Classical in
/-- **The probe clause** at a position `q` of a labelled clause `R`: the flip of the value there
when the label there is a literal on `B ∖ A`, and nothing otherwise. -/
noncomputable def probeClause (q : Nat) : Clause Symbol :=
  match R.labels[q]?, R.values[q]? with
  | some (.literal b), some (.literal a) =>
      if B b.symbol ∧ ¬ A b.symbol then [.literal a.flip] else []
  | _, _ => []

/-- **The probe** of `R` (Paper I, proof of Theorem 6.8(3)): the plain programme with the probe
clause of each position of `R`, indexed by the positions. -/
noncomputable def probe : Programme (ULift.{u} Nat) Symbol :=
  embed fun q => probeClause A B R q.down

/-- The positions of `R` with a probe clause: those whose label is a literal on `B ∖ A`. -/
noncomputable def probePositions : List Nat :=
  (List.range R.length).filter fun q => !(probeClause A B R q).isEmpty

variable {A B R}

/-- The value at a position whose label is a literal is a literal with the same symbol. -/
theorem exists_values_of_labels {q : Nat} {b : Literal Symbol}
    (hb : R.labels[q]? = some (.literal b)) :
    ∃ a, R.values[q]? = some (.literal a) ∧ a.symbol = b.symbol := by
  unfold LabelledClause.labels at hb
  rw [List.getElem?_map] at hb
  obtain ⟨l, hl, hlb⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨σ, hσ⟩ := LabelledItem.value_of_label hlb
  refine ⟨b.subst σ, ?_, rfl⟩
  unfold LabelledClause.values
  rw [List.getElem?_map, hl]
  simp [hσ]

/-- **What a probe clause holds**: the flip of the value at a position whose label is a literal on
`B ∖ A`, with the symbol of the label. -/
theorem mem_probeClause {q : Nat} {y : Item Symbol} (hy : y ∈ probeClause A B R q) :
    ∃ b a, R.labels[q]? = some (.literal b) ∧ R.values[q]? = some (.literal a) ∧
      B b.symbol ∧ ¬ A b.symbol ∧ a.symbol = b.symbol ∧ y = .literal a.flip := by
  unfold probeClause at hy
  split at hy
  · rename_i b a hb ha
    by_cases hBA : B b.symbol ∧ ¬ A b.symbol
    · rw [ite_eq_left hBA] at hy
      obtain ⟨a', ha', hsym⟩ := exists_values_of_labels hb
      rw [ha] at ha'
      cases ha'
      exact ⟨b, a, hb, ha, hBA.1, hBA.2, hsym, List.mem_singleton.1 hy⟩
    · rw [ite_eq_right hBA] at hy
      simp at hy
  · simp at hy

/-- **The probe clause at a position whose label is a literal on `B ∖ A`** is the flip of the
value there. -/
theorem probeClause_eq {q : Nat} {b : Literal Symbol} (hb : R.labels[q]? = some (.literal b))
    (hB : B b.symbol) (hA : ¬ A b.symbol) :
    ∃ a, R.values[q]? = some (.literal a) ∧ a.symbol = b.symbol ∧
      probeClause A B R q = [.literal a.flip] := by
  obtain ⟨a, ha, hsym⟩ := exists_values_of_labels hb
  refine ⟨a, ha, hsym, ?_⟩
  unfold probeClause
  rw [hb, ha]
  simp only [hB, hA, not_false_eq_true, and_self, ite_true]

/-- A probe clause has at most one item. -/
theorem length_probeClause_le (q : Nat) : (probeClause A B R q).length ≤ 1 := by
  unfold probeClause
  split
  · split <;> simp
  · simp

theorem mem_probePositions {q : Nat} :
    q ∈ probePositions A B R ↔ q < R.length ∧ probeClause A B R q ≠ [] := by
  unfold probePositions
  rw [List.mem_filter, List.mem_range]
  simp

theorem probePositions_nodup : (probePositions A B R).Nodup :=
  List.nodup_range.filter _

/-- **The probe is free of `A`**: a literal it requires is complementary to one of its literals,
the flip of a value whose label is on `B ∖ A`, so it has the symbol of that label. -/
theorem probe_avoids : (probe A B R : Programme (ULift.{u} Nat) Symbol).Avoids A := by
  intro a ha hA
  unfold probe at ha
  rw [requirement_embed] at ha
  obtain ⟨b', ⟨q, hq⟩, hab⟩ := ha
  obtain ⟨b, a', -, -, -, hAb, hsym, hy⟩ := mem_probeClause hq
  cases hy
  apply hAb
  rw [← hsym]
  rw [hab.2.1] at hA
  exact hA

end Probe

/-! ## The probed interaction -/

section Probed

variable {A B : Symbol → Prop} {κ : Type u}

/-- The values of the probe of `R` and `Z` at an instance of `Z`: the values of `Z`. -/
theorem values_probe_union_inr (R : LabelledClause Symbol) (Z : Programme κ Symbol) (k : κ) :
    ((probe A B R).union Z).values (.inr k) = Z.values k :=
  rfl

/-- The labels of the probe of `R` and `Z` at an instance of `Z`: the labels of `Z`. -/
theorem labels_probe_union_inr (R : LabelledClause Symbol) (Z : Programme κ Symbol) (k : κ) :
    ((probe A B R).union Z).labels (.inr k) = Z.labels k :=
  rfl

/-- The values of the probe of `R` and `Z` at a probe clause: the probe clause. -/
theorem values_probe_union_inl (R : LabelledClause Symbol) (Z : Programme κ Symbol)
    (q : ULift.{u} Nat) :
    ((probe A B R).union Z).values (.inl q) = probeClause A B R q.down := by
  rw [union_values]
  show (probe A B R).values q = _
  rw [probe, embed_values]

/-- The labels of the probe of `R` and `Z` at a probe clause: the probe clause. -/
theorem labels_probe_union_inl (R : LabelledClause Symbol) (Z : Programme κ Symbol)
    (q : ULift.{u} Nat) :
    ((probe A B R).union Z).labels (.inl q) = probeClause A B R q.down := by
  rw [union_labels]
  show (probe A B R).labels q = _
  rw [probe, embed_labels]

/-- **The probed interaction is accepted.** Let `Z` be a programme whose labels are required on
no symbol of `A`, and `k` an index of `Z`. The interaction with one instance of the clause of `Z`
at `k` and one instance of each probe clause of it, linked at its position, is accepted over the
probe and `Z` on `B`. -/
theorem accepted_probed (Z : Programme κ Symbol) (hZ : Z.LabelsNotRequired A) (k : κ) :
    ((probe A B (Z.clauses k)).union Z).Accepted B
      (Interaction.probed (.inr k) (fun q => .inl ⟨q⟩) (probePositions A B (Z.clauses k))) := by
  generalize hR : Z.clauses k = R
  have hmemT : ∀ t, t ∈ probePositions A B R ↔ t < R.length ∧ probeClause A B R t ≠ [] :=
    fun _ => mem_probePositions
  have hnodup : (probePositions A B R).Nodup := probePositions_nodup
  generalize probePositions A B R = T at hmemT hnodup ⊢
  -- the link at the `j`-th position joins the value there to its flip, on a symbol of `B`
  have hlink : ∀ j (hj : j < T.length), ∃ a,
      (Interaction.probed (.inr k) (fun q => .inl ⟨q⟩) T).literal
        ((probe A B R).union Z).values ⟨0, T[j]⟩ = some a ∧
      (Interaction.probed (.inr k) (fun q => .inl ⟨q⟩) T).literal
        ((probe A B R).union Z).values ⟨j + 1, 0⟩ = some a.flip ∧ B a.symbol := by
    intro j hj
    obtain ⟨-, hne⟩ := (hmemT _).1 (List.getElem_mem hj)
    obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hne
    have hy : y ∈ probeClause A B R T[j] := by
      rw [hys]
      simp
    obtain ⟨b, a, hb, ha, hB, hA, hsym, -⟩ := mem_probeClause hy
    obtain ⟨a', ha', -, heq⟩ := probeClause_eq hb hB hA
    rw [ha] at ha'
    cases ha'
    refine ⟨a, ?_, ?_, by rw [hsym]; exact hB⟩
    · refine Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inr k, rfl, ?_⟩)
      show (Z.clauses k).values[T[j]]? = _
      rw [hR]
      exact ha
    · refine Interaction.literal_eq_some.2 (Interaction.item_eq_some.2 ⟨.inl ⟨T[j]⟩, ?_, ?_⟩)
      · rw [Interaction.probed_getElem?_succ, List.getElem?_eq_getElem hj]
        rfl
      · rw [values_probe_union_inl]
        show (probeClause A B R T[j])[0]? = _
        rw [heq]
        rfl
  refine ⟨⟨by simp [Interaction.probed], fun l hl => ?_, Interaction.probed_endpoints_nodup hnodup,
    fun n hn => Interaction.probed_reaches hn⟩, ?_, ?_⟩
  · -- each link joins complementary literals on `B`
    obtain ⟨j, hj, rfl⟩ := Interaction.mem_probed_links.1 hl
    obtain ⟨a, ha, ha', hB⟩ := hlink j hj
    refine ⟨a, a.flip, ?_, ha', hB, Literal.complementary_flip a⟩
    rw [Interaction.getD_eq_getElem_of_lt hj]
    exact ha
  · -- solvable: every variable goes to the variable of the residual instance
    refine ⟨fun v => Term.var (renameSlots (fun _ => 0) v), ?_⟩
    rintro ⟨s, s'⟩ hE
    obtain ⟨l, hl, h1, h2⟩ := Interaction.mem_equations.1 hE
    obtain ⟨j, hj, rfl⟩ := Interaction.mem_probed_links.1 hl
    dsimp only at h1 h2
    obtain ⟨a, ha, ha', -⟩ := hlink j hj
    obtain ⟨a₁, ha₁, rfl⟩ := Interaction.argument_eq_some.1 h1
    obtain ⟨a₂, ha₂, rfl⟩ := Interaction.argument_eq_some.1 h2
    rw [Interaction.getD_eq_getElem_of_lt hj, ha] at ha₁
    rw [ha'] at ha₂
    cases ha₁
    cases ha₂
    simp only [Term.subst_rename, renameSlots_slot, Literal.flip]
  · -- complete: every required label is linked
    intro o a ho hreq
    obtain ⟨n, p⟩ := o
    have hitem := Interaction.literal_eq_some.1 ho
    obtain ⟨i, hi, hq⟩ := Interaction.item_eq_some.1 hitem
    cases n with
    | zero =>
      have hi' : (some (.inr k) : Option (ULift.{u} Nat ⊕ κ)) = some i := hi
      cases hi'
      have hq' : R.labels[p]? = some (.literal a) := by
        have h : (Z.clauses k).labels[p]? = some (.literal a) := hq
        rwa [hR] at h
      have hnA : ¬ A a.symbol := by
        intro hA
        have hlab : ((probe A B R).union Z).IsLabel a :=
          isLabel_union.2 (Or.inr ⟨k, List.mem_of_getElem? hq⟩)
        exact (LabelsNotRequired.union probe_avoids hZ) a hlab ⟨hA, hreq.2⟩
      obtain ⟨a', -, -, heq⟩ := probeClause_eq hq' hreq.1 hnA
      have hpT : p ∈ T := by
        refine (hmemT p).2 ⟨?_, by rw [heq]; simp⟩
        have := (List.getElem?_eq_some_iff.1 hq').1
        simpa [LabelledClause.labels] using this
      obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hpT
      refine Interaction.mem_endpoints.2 ⟨_, Interaction.probed_link_mem hj, Or.inl ?_⟩
      rw [hjp]
    | succ j =>
      have hj : j < T.length := by
        have h : j + 1 < T.length + 1 := by
          have := Interaction.inst_lt_of_item_eq_some hitem
          rwa [Interaction.probed_length] at this
        omega
      rw [Interaction.probed_getElem?_succ, List.getElem?_eq_getElem hj] at hi
      have hi' : (Sum.inl ⟨T[j]⟩ : ULift.{u} Nat ⊕ κ) = i := Option.some.inj hi
      subst hi'
      have hq' : (probeClause A B R T[j])[p]? = some (.literal a) := by
        rw [← labels_probe_union_inl R Z ⟨T[j]⟩]
        exact hq
      have hp : p = 0 := by
        have hlt := (List.getElem?_eq_some_iff.1 hq').1
        have hle := length_probeClause_le (A := A) (B := B) (R := R) T[j]
        omega
      subst hp
      exact Interaction.mem_endpoints.2 ⟨_, Interaction.probed_link_mem hj, Or.inr rfl⟩

end Probed

/-! ## Rigidity is necessary -/

section Necessity

variable [DecidableEq Symbol] {ι : Type u} {X : Programme ι Symbol} {A B : Symbol → Prop}

variable (X A B) in
/-- **The probed interaction** of a class `c` of `X` on `A` (Paper I, proof of Theorem 6.8(3)):
one instance of the residual of `c`, and one instance of the probe clause of each position of the
residual whose label is a literal on `B ∖ A`, linked at that position. -/
noncomputable def probeInteraction (c : ProgrammeExecution X A) :
    Interaction (ULift.{u} Nat ⊕ ProgrammeExecution X A) :=
  Interaction.probed (.inr c) (fun q => .inl ⟨q⟩)
    (probePositions A B (ProgrammeExecution.residual X A c))

/-- **The probed interaction is accepted** over the probe and `X_A` on `B`. -/
theorem accepted_probeInteraction (c : ProgrammeExecution X A) :
    ((probe A B (ProgrammeExecution.residual X A c)).union (X.hide A)).Accepted B
      (probeInteraction X A B c) :=
  accepted_probed (X.hide A) (labelsNotRequired_hide X A) c

open Classical in
/-- **A moved port makes the probed interaction not rigid.** When a self-isomorphism `e` of the
representative of `c` moves an unlinked occurrence `u` whose label is a literal on `B ∖ A`, the
reattachment of the probed interaction by `e` is not isomorphic to it. -/
theorem not_rigidAt_probeInteraction {c : ProgrammeExecution X A}
    {e : Interaction.Iso (ProgrammeExecution.rep X A c) (ProgrammeExecution.rep X A c)}
    {u : Occurrence} {b : Literal Symbol}
    (hu : u ∈ (ProgrammeExecution.rep X A c).unlinked X.values)
    (hb : (ProgrammeExecution.rep X A c).literal X.labels u = some b) (hB : B b.symbol)
    (hA : ¬ A b.symbol) (he : e.toFun u.inst ≠ u.inst) :
    ¬ RigidAt X.values (ProgrammeExecution.rep X A) (probeInteraction X A B c) := by
  -- the position `t` of `u` among the unlinked occurrences, which is its position in the residual
  obtain ⟨t, ht, htu⟩ := List.getElem_of_mem hu
  have hut : ((ProgrammeExecution.rep X A c).unlinked X.values)[t]? = some u := by
    rw [List.getElem?_eq_getElem ht, htu]
  have hlab : (ProgrammeExecution.residual X A c).labels[t]? = some (.literal b) := by
    show (X.residualWith (ProgrammeExecution.rep X A c) _).labels[t]? = _
    rw [getElem?_labels_residualWith, hut, Option.bind_some]
    exact Interaction.literal_eq_some.1 hb
  obtain ⟨a, -, -, heq⟩ := probeClause_eq hlab hB hA
  have htT : t ∈ probePositions A B (ProgrammeExecution.residual X A c) := by
    refine mem_probePositions.2 ⟨?_, by rw [heq]; simp⟩
    have := (List.getElem?_eq_some_iff.1 hlab).1
    simpa [LabelledClause.labels] using this
  have hnodup := probePositions_nodup (A := A) (B := B) (R := ProgrammeExecution.residual X A c)
  -- the reattachment by `e` at instances of `c`
  obtain ⟨α, hα⟩ : ∃ α : Nat → ∀ c', Interaction.Iso (ProgrammeExecution.rep X A c')
      (ProgrammeExecution.rep X A c'), α 0 c = e :=
    ⟨fun _ c' => if h : c = c' then h ▸ e else Interaction.Iso.refl _, dite_eq_left rfl⟩
  unfold probeInteraction
  generalize probePositions A B (ProgrammeExecution.residual X A c) = T at htT hnodup ⊢
  obtain ⟨k, hk, hkt⟩ := List.getElem_of_mem htT
  intro hrig
  obtain ⟨f⟩ := hrig α
  have hs0 : (Interaction.probed (Sum.inr c) (fun q => Sum.inl (ULift.up.{u} q)) T).instances[0]? =
      some (.inr c) := rfl
  have hsk : (Interaction.probed (Sum.inr c) (fun q => Sum.inl (ULift.up.{u} q)) T).instances[
      k + 1]? = some (.inl ⟨t⟩) := by
    rw [Interaction.probed_getElem?_succ, List.getElem?_eq_getElem hk, hkt]
    rfl
  -- the probe link at `t`, and where the reattachment moves it
  have h3 : ((⟨0, t⟩, ⟨k + 1, 0⟩) : Link) ∈
      (Interaction.probed (Sum.inr c) (fun q => Sum.inl (ULift.up.{u} q)) T).links := by
    have := Interaction.probed_link_mem (e := Sum.inr c)
      (cap := fun q => Sum.inl (ULift.up.{u} q)) hk
    rwa [hkt] at this
  have h4 : ((⟨0, movePosition X.values e t⟩, ⟨k + 1, 0⟩) : Link) ∈
      (reattach X.values (ProgrammeExecution.rep X A)
        (Interaction.probed (Sum.inr c) (fun q => Sum.inl (ULift.up.{u} q)) T) α).links := by
    refine List.mem_map.2 ⟨_, h3, ?_⟩
    show (reattachOccurrence X.values (ProgrammeExecution.rep X A)
        (Interaction.probed (Sum.inr c) (fun q => Sum.inl (ULift.up.{u} q)) T) α ⟨0, t⟩,
      reattachOccurrence X.values (ProgrammeExecution.rep X A)
        (Interaction.probed (Sum.inr c) (fun q => Sum.inl (ULift.up.{u} q)) T) α ⟨k + 1, 0⟩) = _
    rw [reattachOccurrence_inr hs0, reattachOccurrence_inl hsk, hα]
  -- an isomorphism onto the probed interaction fixes every instance, whose indices are distinct
  have hinst := Interaction.probed_instances_nodup
    (e := (Sum.inr c : ULift.{u} Nat ⊕ ProgrammeExecution X A))
    (cap := fun q => Sum.inl (ULift.up.{u} q)) hnodup (fun q q' h => by simpa using h)
    (fun _ => Sum.inl_ne_inr)
  have hfix : ∀ n, n < T.length + 1 → f.toFun n = n := by
    intro n hn
    have hn' : n <
        (Interaction.probed (Sum.inr c) (fun q => Sum.inl (ULift.up.{u} q)) T).instances.length := by
      rw [Interaction.probed_length]
      exact hn
    exact (hinst.getElem?_inj (f.toFun_lt n hn')).1 (f.label n hn')
  have hlink : (Interaction.probed (Sum.inr c) (fun q => Sum.inl (ULift.up.{u} q)) T).Linked
      ⟨0, movePosition X.values e t⟩ ⟨k + 1, 0⟩ := by
    have h := f.links_fwd _ h4
    have e1 : (⟨0, movePosition X.values e t⟩ : Occurrence).relabel f.toFun =
        ⟨0, movePosition X.values e t⟩ := by
      show (⟨f.toFun 0, _⟩ : Occurrence) = _
      rw [hfix 0 (by omega)]
    have e2 : (⟨k + 1, 0⟩ : Occurrence).relabel f.toFun = ⟨k + 1, 0⟩ := by
      show (⟨f.toFun (k + 1), 0⟩ : Occurrence) = _
      rw [hfix (k + 1) (by omega)]
    rw [← e1, ← e2]
    exact h
  -- so the moved end is at `t`
  have hmove : movePosition X.values e t = t := by
    rcases hlink with h | h
    · obtain ⟨j, hj, hjeq⟩ := Interaction.mem_probed_links.1 h
      have e1 : movePosition X.values e t = T.getD j 0 := congrArg (fun l : Link => l.1.pos) hjeq
      have e2 : k + 1 = j + 1 := congrArg (fun l : Link => l.2.inst) hjeq
      have hjk : j = k := by omega
      rw [e1, hjk, Interaction.getD_eq_getElem_of_lt hk, hkt]
    · obtain ⟨j, hj, hjeq⟩ := Interaction.mem_probed_links.1 h
      have e2 : k + 1 = 0 := congrArg (fun l : Link => l.1.inst) hjeq
      omega
  -- but `e` moves `u`
  have hmv := getElem?_movePosition (Ψ := X.values) e hut
  rw [hmove, hut] at hmv
  exact he (congrArg Occurrence.inst (Option.some.inj hmv).symm)

/-- **`q` is not injective for the probe** when a self-isomorphism of the representative of a
class moves an unlinked occurrence whose label is a literal on `B ∖ A`. -/
theorem not_injective_expansionClass_probe (hAB : ∀ s, A s → B s) {c : ProgrammeExecution X A}
    {e : Interaction.Iso (ProgrammeExecution.rep X A c) (ProgrammeExecution.rep X A c)}
    {u : Occurrence} {b : Literal Symbol}
    (hu : u ∈ (ProgrammeExecution.rep X A c).unlinked X.values)
    (hb : (ProgrammeExecution.rep X A c).literal X.labels u = some b) (hB : B b.symbol)
    (hA : ¬ A b.symbol) (he : e.toFun u.inst ≠ u.inst) :
    ¬ Function.Injective
      (expansionClass X A (probe A B (ProgrammeExecution.residual X A c)) B hAB) := by
  intro hinj
  exact not_rigidAt_probeInteraction hu hb hB hA he
    ((expansionClass_injectiveAt_iff hAB (accepted_probeInteraction c)).1 fun _ h => hinj h)

/-- **Theorem 6.8(3) of Paper I, rigidity is necessary and sufficient**: for `A ⊆ B`,
`rig_pub(A, B)` holds exactly when `q` is injective for every programme `W` free of `A`. -/
theorem rigidPub_iff (hAB : ∀ s, A s → B s) :
    RigidPub X A B ↔ ∀ (κ : Type u) (W : Programme κ Symbol), W.Avoids A →
      Function.Injective (expansionClass X A W B hAB) := by
  refine ⟨fun h _ _ hW => expansionClass_injective_of_rigidPub hAB hW h, fun h => ?_⟩
  intro c e u b hu hb hB hA
  refine Classical.byContradiction fun he => ?_
  exact not_injective_expansionClass_probe hAB hu hb hB hA he (h _ _ probe_avoids)

/-- **Theorem 6.8(3) of Paper I, plain programmes suffice**: for `A ⊆ B`, `rig_pub(A, B)` holds
exactly when `q` is injective for every plain programme free of `A`. -/
theorem rigidPub_iff_embed (hAB : ∀ s, A s → B s) :
    RigidPub X A B ↔ ∀ (κ : Type u) (P : κ → Clause Symbol), (embed P).Avoids A →
      Function.Injective (expansionClass X A (embed P) B hAB) := by
  refine ⟨fun h _ _ hP => expansionClass_injective_of_rigidPub hAB hP h, fun h => ?_⟩
  intro c e u b hu hb hB hA
  refine Classical.byContradiction fun he => ?_
  exact not_injective_expansionClass_probe hAB hu hb hB hA he (h _ _ probe_avoids)

end Necessity

end Programme

end TranscendentalSyntax
