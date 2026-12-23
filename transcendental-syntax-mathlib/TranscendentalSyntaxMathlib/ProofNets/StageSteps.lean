import TranscendentalSyntaxMathlib.ProofNets.ParsingStages

/-!
# The steps keep parsing stages

The tensor step and the par step of `FormulaSteps` keep the stages of `ParsingStages`, the
invariant of a bottom-up reading of a proof net.

* **The tensor step** (`ParsingStage.tensorStep`): when the two leaves `a` and `b` of a tensor of
  leaves lie in two boxes `X` and `Y`, the step merges the boxes, without `b`, into one box whose
  proof ends with the tensor rule, and `a` then stands for `μ a ⊗ μ b`. At each switching after
  the step, the incidence multigraph is the one before it with `X` and `Y` merged and the edge
  `b` dropped: the edges `a` and `b` both start at the block that holds `a` and `b`.
* **The par step** (`ParsingStage.parStep`): when the two leaves `a` and `b` of a par of leaves
  lie in one box `X`, the step drops `b` from the box, whose proof ends with the par rule, and
  `a` then stands for `μ a ⅋ μ b`. At each switching after the step, the incidence multigraph is
  the one before it, at the switching that keeps `a` at that par, without the pendant block
  `{b}`, and with the box renamed.
* **Lists, blocks and boxes** (`exists_perm_cons`, `map_update_of_notMem`,
  `Switching.mem_partOf_blocks`, `ParsingStage.mem_partOf_boxes`): a list of the leaves of a box
  can start with any of them, so that exchange brings the premises of a rule to the front; and a
  leaf lies in its block and in its box.

The proof of sequentialization uses both steps. In `Sequentialization.lean`,
`ParsingStage.exists_next` proves that one applies whenever the skeleton is not a leaf.

Core declarations used: `Sign`. Package declarations used: `Formula`, `Formula.leaves`,
`Formula.DistinctLeaves`, `Switching`, `Switching.blocks`, `Switching.biUnion_blocks`,
`Switching.wellFormed`, `Switching.WellFormed.disjoint`, `Switching.WellFormed.nonempty`
(from `Switchings`);
`ProofLinking`, `ProofLinking.tensor`, `ProofLinking.par`, `ProofLinking.exchange`
(from `Linkings`); `Formula.TensorStep`, `Formula.TensorStep.ne`, `Formula.TensorStep.leaves`,
`Formula.TensorStep.distinctLeaves`, `Formula.TensorStep.subst`,
`Formula.TensorStep.exists_switching`, `Formula.TensorStep.mem_leaves`, `Formula.ParStep`,
`Formula.ParStep.ne`, `Formula.ParStep.leaves`, `Formula.ParStep.distinctLeaves`,
`Formula.ParStep.subst`, `Formula.ParStep.exists_switching`, `Formula.ParStep.mem_leaves`,
`Formula.ReplaceAt.subterm`, `Formula.Subterm.exists_block` (from `FormulaSteps`);
`Multigraph.eraseEdge_verts`, `Multigraph.eraseEdge_edges`, `Multigraph.eraseEdge_ends`,
`Multigraph.eraseVert_verts`, `Multigraph.eraseVert_edges`, `Multigraph.eraseVert_ends`,
`Multigraph.mapVerts_verts`, `Multigraph.mapVerts_edges`, `Multigraph.mapVerts_ends`,
`Multigraph.IsTree.congr`, `Multigraph.IsTree.mapVerts`, `Multigraph.IsTree.erasePendant`,
`Multigraph.IsTree.merge` (from `Multigraphs`); `partOf`, `partOf_eq`, `incidence_verts`,
`incidence_edges`, `incidence_ends`, `ParsingStage` (from `ParsingStages`).
-/

namespace TranscendentalSyntax.ProofNets

open TranscendentalSyntax.Graphs

universe u v

variable {Sym : Type u} [DecidableEq Sym]

/-! ## Lists of boxes -/

/-- **A list of the leaves of a box can start with any of them.** -/
theorem exists_perm_cons {l : List Sym} {X : Finset Sym} (hl : l.Nodup) (hlX : l.toFinset = X)
    {a : Sym} (ha : a ∈ X) : ∃ l', l.Perm (a :: l') ∧ l'.Nodup ∧ l'.toFinset = X.erase a := by
  have ha' : a ∈ l := List.mem_toFinset.1 (by rw [hlX]; exact ha)
  have hp := List.perm_cons_erase ha'
  have hna : a ∉ l.erase a := (List.nodup_cons.1 (hp.nodup_iff.1 hl)).1
  refine ⟨l.erase a, hp, hl.erase a, ?_⟩
  have h1 := List.toFinset_eq_of_perm _ _ hp
  rw [hlX, List.toFinset_cons] at h1
  rw [h1, Finset.erase_insert fun h => hna (List.mem_toFinset.1 h)]

/-- Changing the formula of a symbol that is not in a list does not change the list's formulas. -/
theorem map_update_of_notMem {l : List Sym} {μ : Sym → Formula Sym} {a : Sym} {G : Formula Sym}
    (ha : a ∉ l) : l.map (Function.update μ a G) = l.map μ :=
  List.map_congr_left fun x hx => Function.update_of_ne (fun e : x = a => ha (e ▸ hx)) _ _

/-- With distinct leaves, a leaf lies in its block, which is a block of the switching. -/
theorem Switching.mem_partOf_blocks {F : Formula Sym} (w : Switching F) (hF : F.DistinctLeaves)
    {y : Sym} (hy : y ∈ F.leaves) : y ∈ partOf w.blocks y ∧ partOf w.blocks y ∈ w.blocks := by
  rw [← Switching.biUnion_blocks w, Finset.mem_biUnion] at hy
  obtain ⟨K, hK, hyK⟩ := hy
  rw [partOf_eq (Switching.wellFormed w hF).disjoint hK hyK]
  exact ⟨hyK, hK⟩

namespace ParsingStage

variable {Atom : Type v} {atom : Sym → Atom} {s : Sym → Sign} {F : Formula Sym}
  {L : Finset (Sym × Sym)} {S S' : Formula Sym} {μ : Sym → Formula Sym}
  {B : Finset (Finset Sym)} {link : Finset Sym → Finset (Sym × Sym)} {a b : Sym}

/-- At a stage, a leaf of the skeleton lies in its box, which is a box of the stage. -/
theorem mem_partOf_boxes (hσ : ParsingStage atom s F L S μ B link) {y : Sym}
    (hy : y ∈ S.leaves) : y ∈ partOf B y ∧ partOf B y ∈ B := by
  rw [← hσ.cover, Finset.mem_biUnion] at hy
  obtain ⟨X, hX, hyX⟩ := hy
  rw [partOf_eq hσ.disjoint hX hyX]
  exact ⟨hyX, hX⟩

/-- **A tensor step keeps a stage.** When the two leaves `a` and `b` of the tensor lie in two
boxes `X` and `Y`, the step merges the two boxes, without `b`, into one box, the conclusions of
the tensor rule; the leaf `a` then stands for `μ a ⊗ μ b`. -/
theorem tensorStep (hσ : ParsingStage atom s F L S μ B link) (h : Formula.TensorStep a b S S')
    {X Y : Finset Sym} (hX : X ∈ B) (hY : Y ∈ B) (ha : a ∈ X) (hb : b ∈ Y) (hXY : X ≠ Y) :
    ParsingStage atom s F L S' (Function.update μ a (.tensor (μ a) (μ b)))
      (insert ((X ∪ Y).erase b) ((B.erase X).erase Y))
      (Function.update link ((X ∪ Y).erase b) (link X ∪ link Y)) := by
  have hS := hσ.distinctLeaves
  have hab : a ≠ b := h.ne hS
  have hdXY := hσ.disjoint X hX Y hY hXY
  have hbX : b ∉ X := fun hbX => Finset.disjoint_left.1 hdXY hbX hb
  have haY : a ∉ Y := fun haY => Finset.disjoint_left.1 hdXY ha haY
  -- the other boxes
  have hO : ∀ W, W ∈ (B.erase X).erase Y ↔ W ∈ B ∧ W ≠ X ∧ W ≠ Y := by
    intro W
    simp only [Finset.mem_erase]
    tauto
  have hOX : ∀ W ∈ (B.erase X).erase Y, Disjoint W X := fun W hW =>
    hσ.disjoint W ((hO W).1 hW).1 X hX ((hO W).1 hW).2.1
  have hOY : ∀ W ∈ (B.erase X).erase Y, Disjoint W Y := fun W hW =>
    hσ.disjoint W ((hO W).1 hW).1 Y hY ((hO W).1 hW).2.2
  have haO : ∀ W ∈ (B.erase X).erase Y, a ∉ W := fun W hW haW =>
    Finset.disjoint_left.1 (hOX W hW) haW ha
  have hbO : ∀ W ∈ (B.erase X).erase Y, b ∉ W := fun W hW hbW =>
    Finset.disjoint_left.1 (hOY W hW) hbW hb
  have haZ : a ∈ (X ∪ Y).erase b := Finset.mem_erase.2 ⟨hab, Finset.mem_union_left _ ha⟩
  have hZW : ∀ W ∈ (B.erase X).erase Y, W ≠ (X ∪ Y).erase b := fun W hW e =>
    haO W hW (e ▸ haZ)
  have hmem : ∀ W, W ∈ insert ((X ∪ Y).erase b) ((B.erase X).erase Y) ↔
      W = (X ∪ Y).erase b ∨ (W ∈ B ∧ W ≠ X ∧ W ≠ Y) := by
    intro W
    rw [Finset.mem_insert, hO]
  have hdisj : ∀ W ∈ insert ((X ∪ Y).erase b) ((B.erase X).erase Y),
      ∀ W' ∈ insert ((X ∪ Y).erase b) ((B.erase X).erase Y), W ≠ W' → Disjoint W W' := by
    have hZ : ∀ W ∈ (B.erase X).erase Y, Disjoint ((X ∪ Y).erase b) W := fun W hW =>
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        (Finset.disjoint_union_left.2 ⟨(hOX W hW).symm, (hOY W hW).symm⟩)
    intro W hW W' hW' hne
    rcases Finset.mem_insert.1 hW with rfl | hW <;> rcases Finset.mem_insert.1 hW' with rfl | hW'
    · exact absurd rfl hne
    · exact hZ W' hW'
    · exact (hZ W hW).symm
    · exact hσ.disjoint W ((hO W).1 hW).1 W' ((hO W').1 hW').1 hne
  have hleaves : S'.leaves = S.leaves.erase b := h.leaves hS
  refine ⟨(h.subst hS μ).trans hσ.subst_eq, h.distinctLeaves hS, ?_, hdisj, ?_, ?_, ?_, ?_⟩
  · -- the boxes are nonempty
    intro W hW
    rcases (hmem W).1 hW with rfl | ⟨hWB, _, _⟩
    · exact ⟨a, haZ⟩
    · exact hσ.nonempty W hWB
  · -- the boxes cover the leaves
    rw [hleaves, ← hσ.cover]
    ext z
    rw [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_biUnion]
    constructor
    · rintro ⟨W, hW, hz⟩
      rcases (hmem W).1 hW with rfl | ⟨hWB, _, _⟩
      · obtain ⟨hzb, hz⟩ := Finset.mem_erase.1 hz
        exact ⟨hzb, (Finset.mem_union.1 hz).elim (fun hz => ⟨X, hX, hz⟩) fun hz => ⟨Y, hY, hz⟩⟩
      · exact ⟨fun e => hbO W (Finset.mem_insert.1 hW |>.resolve_left (hZW W
          ((hO W).2 ⟨hWB, ‹_›, ‹_›⟩))) (e ▸ hz), W, hWB, hz⟩
    · rintro ⟨hzb, W, hWB, hz⟩
      by_cases hWX : W = X
      · rw [hWX] at hz
        exact ⟨_, Finset.mem_insert_self _ _,
          Finset.mem_erase.2 ⟨hzb, Finset.mem_union_left _ hz⟩⟩
      by_cases hWY : W = Y
      · rw [hWY] at hz
        exact ⟨_, Finset.mem_insert_self _ _,
          Finset.mem_erase.2 ⟨hzb, Finset.mem_union_right _ hz⟩⟩
      exact ⟨W, Finset.mem_insert_of_mem ((hO W).2 ⟨hWB, hWX, hWY⟩), hz⟩
  · -- each box is the conclusion of a proof
    intro W hW
    rcases (hmem W).1 hW with rfl | ⟨hWB, hWX, hWY⟩
    · obtain ⟨lX, hlX, hlXX, pX⟩ := hσ.proof X hX
      obtain ⟨lY, hlY, hlYY, pY⟩ := hσ.proof Y hY
      obtain ⟨l₁, hp₁, hl₁, hl₁X⟩ := exists_perm_cons hlX hlXX ha
      obtain ⟨l₂, hp₂, hl₂, hl₂Y⟩ := exists_perm_cons hlY hlYY hb
      have hm₁ : ∀ x ∈ l₁, x ∈ X.erase a := fun x hx => hl₁X ▸ List.mem_toFinset.2 hx
      have hm₂ : ∀ x ∈ l₂, x ∈ Y.erase b := fun x hx => hl₂Y ▸ List.mem_toFinset.2 hx
      have ha₁ : a ∉ l₁ := fun h' => Finset.notMem_erase a X (hm₁ a h')
      have ha₂ : a ∉ l₂ := fun h' => haY (Finset.mem_of_mem_erase (hm₂ a h'))
      refine ⟨a :: (l₁ ++ l₂), ?_, ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨fun h' => (List.mem_append.1 h').elim ha₁ ha₂,
          List.nodup_append.2 ⟨hl₁, hl₂, fun x hx y hy hxy => ?_⟩⟩
        exact Finset.disjoint_left.1 hdXY (Finset.mem_of_mem_erase (hm₁ x hx))
          (hxy ▸ Finset.mem_of_mem_erase (hm₂ y hy))
      · rw [List.toFinset_cons, List.toFinset_append, hl₁X, hl₂Y]
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hz⟩ | ⟨hzb, hz⟩)
          · exact ⟨hab, Or.inl ha⟩
          · exact ⟨fun e => hbX (e ▸ hz), Or.inl hz⟩
          · exact ⟨hzb, Or.inr hz⟩
        · rintro ⟨hzb, hz | hz⟩
          · by_cases hza : z = a
            · exact Or.inl hza
            · exact Or.inr (Or.inl ⟨hza, hz⟩)
          · exact Or.inr (Or.inr ⟨hzb, hz⟩)
      · rw [List.map_cons, List.map_append, Function.update_self, Function.update_self,
          map_update_of_notMem ha₁, map_update_of_notMem ha₂]
        exact ProofLinking.tensor (ProofLinking.exchange (hp₁.map μ) pX)
          (ProofLinking.exchange (hp₂.map μ) pY)
    · have hW' : W ∈ (B.erase X).erase Y := (hO W).2 ⟨hWB, hWX, hWY⟩
      obtain ⟨l, hl, hlW, p⟩ := hσ.proof W hWB
      refine ⟨l, hl, hlW, ?_⟩
      rw [Function.update_of_ne (hZW W hW'),
        map_update_of_notMem fun h' => haO W hW' (hlW ▸ List.mem_toFinset.2 h')]
      exact p
  · -- the linkings make up `L`
    have hB : B = insert X (insert Y ((B.erase X).erase Y)) := by
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hXY, hY⟩), Finset.insert_erase hX]
    have hrest : ((B.erase X).erase Y).biUnion
        (Function.update link ((X ∪ Y).erase b) (link X ∪ link Y)) =
        ((B.erase X).erase Y).biUnion link :=
      Finset.biUnion_congr rfl fun W hW => Function.update_of_ne (hZW W hW) _ _
    rw [hσ.linking_eq]
    conv_lhs => rw [hB]
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert, Function.update_self,
      hrest, Finset.union_assoc]
  · -- the incidence multigraphs are trees: merge `X` and `Y`, and drop the edge `b`
    intro w'
    have hS' := h.distinctLeaves hS
    obtain ⟨w, hww'⟩ := h.exists_switching hS w'
    obtain ⟨K, hK, haK, hbK⟩ := h.subterm.exists_block w
    have hW := Switching.wellFormed w hS
    have hW' := Switching.wellFormed w' hS'
    have hKa : partOf w.blocks a = K := partOf_eq hW.disjoint hK haK
    have hKb : partOf w.blocks b = K := partOf_eq hW.disjoint hK hbK
    have hXa : partOf B a = X := partOf_eq hσ.disjoint hX ha
    have hYb : partOf B b = Y := partOf_eq hσ.disjoint hY hb
    let φ : Finset Sym ⊕ Finset Sym → Finset Sym ⊕ Finset Sym :=
      Sum.map (fun K => K.erase b) fun W => if W = X ∨ W = Y then (X ∪ Y).erase b else W
    have hT := (hσ.tree w).merge (a := a) (b := b) (h.mem_leaves).1 (h.mem_leaves).2 hab
      (K := .inl K) (X := .inr X) (Y := .inr Y) (by rw [incidence_ends, hKa, hXa])
      (by rw [incidence_ends, hKb, hYb]) (φ := φ) (by simp [φ]) ?_
    · refine hT.congr ?_ ?_ ?_
      · -- the vertices
        rw [Multigraph.eraseEdge_verts, Multigraph.mapVerts_verts, incidence_verts,
          incidence_verts, hww']
        ext v
        rcases v with K' | W'
        · simp only [Finset.mem_image, Finset.inl_mem_disjSum]
          constructor
          · rintro ⟨x, hx, hxv⟩
            rcases x with K₁ | W₁
            · simp only [φ, Sum.map_inl, Sum.inl.injEq] at hxv
              exact ⟨K₁, Finset.inl_mem_disjSum.1 hx, hxv⟩
            · simp [φ] at hxv
          · rintro ⟨K₁, hK₁, rfl⟩
            exact ⟨.inl K₁, Finset.inl_mem_disjSum.2 hK₁, rfl⟩
        · simp only [Finset.mem_image, Finset.inr_mem_disjSum, hmem]
          constructor
          · rintro ⟨x, hx, hxv⟩
            rcases x with K₁ | W₁
            · simp [φ] at hxv
            · simp only [φ, Sum.map_inr, Sum.inr.injEq] at hxv
              have hW₁ := Finset.inr_mem_disjSum.1 hx
              by_cases h₁ : W₁ = X ∨ W₁ = Y
              · rw [ite_eq_left h₁] at hxv
                exact Or.inl hxv.symm
              · rw [ite_eq_right h₁] at hxv
                rw [← hxv]
                exact Or.inr ⟨hW₁, (not_or.1 h₁).1, (not_or.1 h₁).2⟩
          · rintro (rfl | ⟨hW'B, hW'X, hW'Y⟩)
            · exact ⟨.inr X, Finset.inr_mem_disjSum.2 hX, by simp [φ]⟩
            · exact ⟨.inr W', Finset.inr_mem_disjSum.2 hW'B, by simp [φ, hW'X, hW'Y]⟩
      · -- the edges
        rw [Multigraph.eraseEdge_edges, Multigraph.mapVerts_edges, incidence_edges,
          incidence_edges, hleaves]
      · -- the ends
        intro y hy
        rw [Multigraph.eraseEdge_edges, Multigraph.mapVerts_edges, incidence_edges,
          Finset.mem_erase] at hy
        obtain ⟨hyb, hyS⟩ := hy
        obtain ⟨hyK, hKy⟩ := w.mem_partOf_blocks hS hyS
        obtain ⟨hyW, hWy⟩ := hσ.mem_partOf_boxes hyS
        have e₁ : partOf w'.blocks y = (partOf w.blocks y).erase b :=
          partOf_eq hW'.disjoint (by rw [hww']; exact Finset.mem_image_of_mem _ hKy)
            (Finset.mem_erase.2 ⟨hyb, hyK⟩)
        have e₂ : partOf (insert ((X ∪ Y).erase b) ((B.erase X).erase Y)) y =
            if partOf B y = X ∨ partOf B y = Y then (X ∪ Y).erase b else partOf B y := by
          split_ifs with hc
          · refine partOf_eq hdisj (Finset.mem_insert_self _ _) (Finset.mem_erase.2 ⟨hyb, ?_⟩)
            rcases hc with e | e
            · exact Finset.mem_union_left _ (e ▸ hyW)
            · exact Finset.mem_union_right _ (e ▸ hyW)
          · exact partOf_eq hdisj
              (Finset.mem_insert_of_mem ((hO _).2 ⟨hWy, (not_or.1 hc).1, (not_or.1 hc).2⟩)) hyW
        simp only [Multigraph.eraseEdge_ends, Multigraph.mapVerts_ends, incidence_ends, φ,
          Sum.map_inl, Sum.map_inr, e₁, e₂]
    · -- `φ` is one to one, except on `X` and `Y`
      intro x hx y hy hxy
      rw [incidence_verts] at hx hy
      rcases x with K₁ | W₁ <;> rcases y with K₂ | W₂
      · left
        have hK₁ := Finset.inl_mem_disjSum.1 hx
        have hK₂ := Finset.inl_mem_disjSum.1 hy
        simp only [φ, Sum.map_inl, Sum.inl.injEq] at hxy
        have hkeep : ∀ K' ∈ w.blocks, ∃ z ∈ K', z ≠ b := by
          intro K' hK'
          by_cases hbK' : b ∈ K'
          · have hKK : K' = K := by
              by_contra hne
              exact Finset.disjoint_left.1 (hW.disjoint K' hK' K hK hne) hbK' hbK
            exact ⟨a, hKK ▸ haK, hab⟩
          · obtain ⟨z, hz⟩ := hW.nonempty K' hK'
            exact ⟨z, hz, fun e => hbK' (e ▸ hz)⟩
        obtain ⟨z, hz, hzb⟩ := hkeep K₁ hK₁
        have hz₂ : z ∈ K₂ := Finset.mem_of_mem_erase (hxy ▸ Finset.mem_erase.2 ⟨hzb, hz⟩)
        by_contra hne
        exact Finset.disjoint_left.1
          (hW.disjoint K₁ hK₁ K₂ hK₂ fun e => hne (congrArg Sum.inl e)) hz hz₂
      · simp [φ] at hxy
      · simp [φ] at hxy
      · have hW₁ := Finset.inr_mem_disjSum.1 hx
        have hW₂ := Finset.inr_mem_disjSum.1 hy
        simp only [φ, Sum.map_inr, Sum.inr.injEq] at hxy
        by_cases h₁ : W₁ = X ∨ W₁ = Y <;> by_cases h₂ : W₂ = X ∨ W₂ = Y
        · exact Or.inr ⟨h₁.imp (congrArg Sum.inr) (congrArg Sum.inr),
            h₂.imp (congrArg Sum.inr) (congrArg Sum.inr)⟩
        · rw [ite_eq_left h₁, ite_eq_right h₂] at hxy
          exact absurd (hxy ▸ haZ)
            (haO W₂ ((hO W₂).2 ⟨hW₂, (not_or.1 h₂).1, (not_or.1 h₂).2⟩))
        · rw [ite_eq_right h₁, ite_eq_left h₂] at hxy
          exact absurd (hxy.symm ▸ haZ)
            (haO W₁ ((hO W₁).2 ⟨hW₁, (not_or.1 h₁).1, (not_or.1 h₁).2⟩))
        · rw [ite_eq_right h₁, ite_eq_right h₂] at hxy
          exact Or.inl (congrArg Sum.inr hxy)

/-- **A par step keeps a stage.** When the two leaves `a` and `b` of the par lie in one box `X`,
the step drops `b` from the box, whose proof ends with the par rule; the leaf `a` then stands
for `μ a ⅋ μ b`. -/
theorem parStep (hσ : ParsingStage atom s F L S μ B link) (h : Formula.ParStep a b S S')
    {X : Finset Sym} (hX : X ∈ B) (ha : a ∈ X) (hb : b ∈ X) :
    ParsingStage atom s F L S' (Function.update μ a (.par (μ a) (μ b)))
      (insert (X.erase b) (B.erase X)) (Function.update link (X.erase b) (link X)) := by
  have hS := hσ.distinctLeaves
  have hab : a ≠ b := h.ne hS
  have hO : ∀ W, W ∈ B.erase X ↔ W ∈ B ∧ W ≠ X := fun W => by
    rw [Finset.mem_erase, and_comm]
  have hOX : ∀ W ∈ B.erase X, Disjoint W X := fun W hW =>
    hσ.disjoint W ((hO W).1 hW).1 X hX ((hO W).1 hW).2
  have haO : ∀ W ∈ B.erase X, a ∉ W := fun W hW haW => Finset.disjoint_left.1 (hOX W hW) haW ha
  have hbO : ∀ W ∈ B.erase X, b ∉ W := fun W hW hbW => Finset.disjoint_left.1 (hOX W hW) hbW hb
  have haZ : a ∈ X.erase b := Finset.mem_erase.2 ⟨hab, ha⟩
  have hZW : ∀ W ∈ B.erase X, W ≠ X.erase b := fun W hW e => haO W hW (e ▸ haZ)
  have hmem : ∀ W, W ∈ insert (X.erase b) (B.erase X) ↔ W = X.erase b ∨ (W ∈ B ∧ W ≠ X) := by
    intro W
    rw [Finset.mem_insert, hO]
  have hdisj : ∀ W ∈ insert (X.erase b) (B.erase X), ∀ W' ∈ insert (X.erase b) (B.erase X),
      W ≠ W' → Disjoint W W' := by
    have hZ : ∀ W ∈ B.erase X, Disjoint (X.erase b) W := fun W hW =>
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (hOX W hW).symm
    intro W hW W' hW' hne
    rcases Finset.mem_insert.1 hW with rfl | hW <;> rcases Finset.mem_insert.1 hW' with rfl | hW'
    · exact absurd rfl hne
    · exact hZ W' hW'
    · exact (hZ W hW).symm
    · exact hσ.disjoint W ((hO W).1 hW).1 W' ((hO W').1 hW').1 hne
  have hleaves : S'.leaves = S.leaves.erase b := h.leaves hS
  refine ⟨(h.subst hS μ).trans hσ.subst_eq, h.distinctLeaves hS, ?_, hdisj, ?_, ?_, ?_, ?_⟩
  · -- the boxes are nonempty
    intro W hW
    rcases (hmem W).1 hW with rfl | ⟨hWB, _⟩
    · exact ⟨a, haZ⟩
    · exact hσ.nonempty W hWB
  · -- the boxes cover the leaves
    rw [hleaves, ← hσ.cover]
    ext z
    rw [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_biUnion]
    constructor
    · rintro ⟨W, hW, hz⟩
      rcases (hmem W).1 hW with rfl | ⟨hWB, hWX⟩
      · obtain ⟨hzb, hz⟩ := Finset.mem_erase.1 hz
        exact ⟨hzb, X, hX, hz⟩
      · exact ⟨fun e => hbO W ((hO W).2 ⟨hWB, hWX⟩) (e ▸ hz), W, hWB, hz⟩
    · rintro ⟨hzb, W, hWB, hz⟩
      by_cases hWX : W = X
      · rw [hWX] at hz
        exact ⟨_, Finset.mem_insert_self _ _, Finset.mem_erase.2 ⟨hzb, hz⟩⟩
      exact ⟨W, Finset.mem_insert_of_mem ((hO W).2 ⟨hWB, hWX⟩), hz⟩
  · -- each box is the conclusion of a proof
    intro W hW
    rcases (hmem W).1 hW with rfl | ⟨hWB, hWX⟩
    · obtain ⟨lX, hlX, hlXX, pX⟩ := hσ.proof X hX
      obtain ⟨l₁, hp₁, hl₁, hl₁X⟩ := exists_perm_cons hlX hlXX ha
      obtain ⟨l₂, hp₂, hl₂, hl₂X⟩ :=
        exists_perm_cons hl₁ hl₁X (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩)
      have hm₂ : ∀ x ∈ l₂, x ∈ (X.erase a).erase b := fun x hx =>
        hl₂X ▸ List.mem_toFinset.2 hx
      have ha₂ : a ∉ l₂ := fun h' =>
        Finset.notMem_erase a X (Finset.mem_of_mem_erase (hm₂ a h'))
      refine ⟨a :: l₂, List.nodup_cons.2 ⟨ha₂, hl₂⟩, ?_, ?_⟩
      · rw [List.toFinset_cons, hl₂X]
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hzb, _, hz⟩)
          · exact ⟨hab, ha⟩
          · exact ⟨hzb, hz⟩
        · rintro ⟨hzb, hz⟩
          by_cases hza : z = a
          · exact Or.inl hza
          · exact Or.inr ⟨hzb, hza, hz⟩
      · rw [List.map_cons, Function.update_self, Function.update_self, map_update_of_notMem ha₂]
        exact ProofLinking.par (ProofLinking.exchange ((hp₁.trans (hp₂.cons a)).map μ) pX)
    · have hW' : W ∈ B.erase X := (hO W).2 ⟨hWB, hWX⟩
      obtain ⟨l, hl, hlW, p⟩ := hσ.proof W hWB
      refine ⟨l, hl, hlW, ?_⟩
      rw [Function.update_of_ne (hZW W hW'),
        map_update_of_notMem fun h' => haO W hW' (hlW ▸ List.mem_toFinset.2 h')]
      exact p
  · -- the linkings make up `L`
    have hrest : (B.erase X).biUnion (Function.update link (X.erase b) (link X)) =
        (B.erase X).biUnion link :=
      Finset.biUnion_congr rfl fun W hW => Function.update_of_ne (hZW W hW) _ _
    rw [hσ.linking_eq]
    conv_lhs => rw [← Finset.insert_erase hX]
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Function.update_self, hrest]
  · -- the incidence multigraphs are trees: drop the pendant block `{b}`, and rename `X`
    intro w'
    have hS' := h.distinctLeaves hS
    obtain ⟨w, hww', hbw'⟩ := h.exists_switching hS w'
    have hW := Switching.wellFormed w hS
    have hW' := Switching.wellFormed w' hS'
    have hb₁ : partOf w.blocks b = {b} := by
      rw [hww']
      exact partOf_eq (hww' ▸ hW.disjoint) (Finset.mem_insert_self _ _)
        (Finset.mem_singleton_self b)
    have hXb : partOf B b = X := partOf_eq hσ.disjoint hX hb
    have hT₁ := (hσ.tree w).erasePendant (e := b) (h.mem_leaves).2 (p := .inl {b}) (q := .inr X)
      (Or.inl (by rw [incidence_ends, hb₁, hXb])) ?_
    · let ψ : Finset Sym ⊕ Finset Sym → Finset Sym ⊕ Finset Sym :=
        Sum.map id fun W => if W = X then X.erase b else W
      have hT₂ := hT₁.mapVerts ψ ?_
      · refine hT₂.congr ?_ ?_ ?_
        · -- the vertices
          rw [Multigraph.mapVerts_verts, Multigraph.eraseVert_verts, incidence_verts,
            incidence_verts]
          ext v
          rcases v with K' | W'
          · simp only [Finset.mem_image, Finset.mem_erase, Finset.inl_mem_disjSum]
            constructor
            · rintro ⟨x, ⟨hx₁, hx₂⟩, hxv⟩
              rcases x with K₁ | W₁
              · simp only [ψ, Sum.map_inl, Sum.inl.injEq, id] at hxv
                rw [← hxv]
                have hK₁ := Finset.inl_mem_disjSum.1 hx₂
                rw [hww'] at hK₁
                rcases Finset.mem_insert.1 hK₁ with e | hK₁
                · exact absurd (congrArg Sum.inl e) hx₁
                · exact hK₁
              · simp [ψ] at hxv
            · intro hK'
              refine ⟨.inl K', ⟨fun e => hbw' ?_, ?_⟩, rfl⟩
              · rw [← Sum.inl.inj e]
                exact hK'
              · rw [Finset.inl_mem_disjSum, hww']
                exact Finset.mem_insert_of_mem hK'
          · simp only [Finset.mem_image, Finset.mem_erase, Finset.inr_mem_disjSum, hmem]
            constructor
            · rintro ⟨x, ⟨_, hx₂⟩, hxv⟩
              rcases x with K₁ | W₁
              · simp [ψ] at hxv
              · simp only [ψ, Sum.map_inr, Sum.inr.injEq] at hxv
                have hW₁ := Finset.inr_mem_disjSum.1 hx₂
                by_cases h₁ : W₁ = X
                · rw [ite_eq_left h₁] at hxv
                  exact Or.inl hxv.symm
                · rw [ite_eq_right h₁] at hxv
                  rw [← hxv]
                  exact Or.inr ⟨hW₁, h₁⟩
            · rintro (rfl | ⟨hW'B, hW'X⟩)
              · exact ⟨.inr X, ⟨by simp, Finset.inr_mem_disjSum.2 hX⟩, by simp [ψ]⟩
              · exact ⟨.inr W', ⟨by simp, Finset.inr_mem_disjSum.2 hW'B⟩, by simp [ψ, hW'X]⟩
        · -- the edges
          rw [Multigraph.mapVerts_edges, Multigraph.eraseVert_edges, incidence_edges,
            incidence_edges, hleaves]
        · -- the ends
          intro y hy
          rw [Multigraph.mapVerts_edges, Multigraph.eraseVert_edges, incidence_edges,
            Finset.mem_erase] at hy
          obtain ⟨hyb, hyS⟩ := hy
          obtain ⟨hyK, hKy⟩ := w.mem_partOf_blocks hS hyS
          obtain ⟨hyW, hWy⟩ := hσ.mem_partOf_boxes hyS
          have e₁ : partOf w'.blocks y = partOf w.blocks y := by
            refine partOf_eq hW'.disjoint ?_ hyK
            have hKy' : partOf w.blocks y ∈ insert {b} w'.blocks := by
              rw [← hww']
              exact hKy
            rcases Finset.mem_insert.1 hKy' with e | hKy
            · rw [e] at hyK
              exact absurd (Finset.mem_singleton.1 hyK) hyb
            · exact hKy
          have e₂ : partOf (insert (X.erase b) (B.erase X)) y =
              if partOf B y = X then X.erase b else partOf B y := by
            split_ifs with hc
            · exact partOf_eq hdisj (Finset.mem_insert_self _ _)
                (Finset.mem_erase.2 ⟨hyb, hc ▸ hyW⟩)
            · exact partOf_eq hdisj (Finset.mem_insert_of_mem ((hO _).2 ⟨hWy, hc⟩)) hyW
          simp only [Multigraph.mapVerts_ends, Multigraph.eraseVert_ends, incidence_ends, ψ,
            Sum.map_inl, Sum.map_inr, id, e₁, e₂]
      · -- `ψ` is one to one
        intro x hx y hy hxy
        simp only [Finset.coe_erase, Multigraph.eraseVert_verts, incidence_verts, Set.mem_sdiff,
          Finset.mem_coe, Set.mem_singleton_iff] at hx hy
        rcases x with K₁ | W₁ <;> rcases y with K₂ | W₂
        · simpa [ψ] using hxy
        · simp [ψ] at hxy
        · simp [ψ] at hxy
        · have hW₁ := Finset.inr_mem_disjSum.1 hx.1
          have hW₂ := Finset.inr_mem_disjSum.1 hy.1
          simp only [ψ, Sum.map_inr, Sum.inr.injEq] at hxy
          congr 1
          by_cases h₁ : W₁ = X <;> by_cases h₂ : W₂ = X
          · rw [h₁, h₂]
          · rw [ite_eq_left h₁, ite_eq_right h₂] at hxy
            exact absurd (hxy ▸ haZ) (haO W₂ ((hO W₂).2 ⟨hW₂, h₂⟩))
          · rw [ite_eq_right h₁, ite_eq_left h₂] at hxy
            exact absurd (hxy.symm ▸ haZ) (haO W₁ ((hO W₁).2 ⟨hW₁, h₁⟩))
          · rwa [ite_eq_right h₁, ite_eq_right h₂] at hxy
    · -- the block `{b}` has no other edge
      intro f hf hfb
      refine ⟨fun e => hfb ?_, by simp⟩
      rw [incidence_ends] at e
      have hfK := (w.mem_partOf_blocks hS hf).1
      rw [Sum.inl.inj e] at hfK
      exact Finset.mem_singleton.1 hfK

end ParsingStage

end TranscendentalSyntax.ProofNets
