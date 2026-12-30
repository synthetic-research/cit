import TranscendentalSyntaxMathlib.Width.OrbitPumping
import TranscendentalSyntaxMathlib.Width.RecordLows
import TranscendentalSyntaxMathlib.Width.WordHeights

/-!
# One orbit: the shared variables at bounded depths, and `UH`

Proposition 7.24 "One orbit" (RES-132) of Paper IV (Resources), Section 7.9 ("Two positions per
index"), with its proof (Appendix A.6): part (2), and the second sentence of part (1), for the
one-symbol programmes. This is the third of three modules, after `Width/WordTracks.lean` (the
tracks along words, and the first sentence of part (1) for every programme) and
`Width/OrbitPumping.lean` (no track returns with a positive weight).

* **The shared variables stay at bounded depths** (`shared_depth_le`): "If the p_w were unbounded,
  so would be the weights of such paths; as weights are at most B, some path would hold more edges
  of positive weight than the graph has vertices, and so a closed walk of positive weight". Over
  the words whose flows close, when one list `C` covers the marked flows `[z, R_w]`, for the
  variables `z` of `R_w`, up to renaming, and `B` bounds the pairs of `R_w` and of the `t_i` (so
  the weights of the steps), every variable of `L_w` that `R_w` shares sits at a depth at most
  `h + B·|C|`, where `h` bounds the heights of the `t_i`.
* **The left arguments have bounded height** (`left_height_le_of_shared_depth`): "every L_w has
  height at most max(h, p + B), by induction on w"; here `h + p + B`.
* **Finitely many terms** (`exists_cover_of_height_le`): over finitely many indices, the pairs of
  terms of bounded height over the symbols of a flow of a word are finitely many, up to renaming;
  so are the marked flows of (R1), and the flows of the words once their heights are bounded.
* **Part (2), ⇐, on words** (`flows_cover_of_right_args`): over finitely many indices, when the
  flows of the words close and their right arguments are finitely many, up to renaming, so are the
  flows.
* **Part (2)** (`OneSymbol.uniformHeight_iff_right_args`), for a programme `P` with `OneSymbol`,
  a finite index type (`Fintype ι`), `SatisfiesH` on `R`, and all partners (every negative
  position a partner of every positive one): `P` satisfies `UH` on `R` exactly when the right
  arguments of the flows of its words are finitely many, up to renaming.
* **Part (1), its second sentence** (`OneSymbol.uniformHeight_iff_route_args`), for a programme
  `P` with `OneSymbol`, `Fintype ι` and `SatisfiesH` on `R`: `P` satisfies `UH` on `R` exactly
  when the right and the left arguments of the flows of its words are finitely many, up to
  renaming.

Readings.

* (R1) The vertices of the depth graph, "the pairs of a state and one of its marked variables",
  are read as the marked flows `[z, R_w]`, up to renaming, as for the tracks of
  `Width/WordTracks.lean`; one list covers them, as they are over the symbols of the programme and
  of bounded height. The proof follows a shared variable of `L_w` back along `w`
  (`exists_trackStep_of_flowOf_append`) and keeps the marked flows at which a step of positive
  weight starts. One of them met again would close a track of positive weight, which
  `weight_eq_zero_of_return` rules out; so their cover elements in `C` are distinct, they are at
  most `|C|`, and each adds at most `B` to the depth. Of the two bounds of the proof on the
  largest depth, this uses the upper one.
* (R2) The weights are those of the steps of `Width/WordTracks.lean`, at most the pairs of `R_w`
  and of `t_i`; here `B` is `2^d` plus the largest number of pairs of a `t_i`, where `d` bounds the
  heights of the right arguments. The proof's `B` bounds the heights of the terms `z[σ]` instead;
  either bounds the weights.
* (R3) In part (1) the routes of a one-symbol programme are read as the words and the words read
  backwards, as in `Width/WordTracks.lean` (R1): the flow of a word read backwards is the flow of
  the word with its arguments exchanged, so the right arguments of the flows of the routes are the
  right and the left arguments of the flows of the words. The last steps are finitely many, so
  the pairs of the right argument of the flow of a route and of its last step are finitely many,
  up to renaming, exactly when these right arguments are.
* The finite programme of the proposition is read as finitely many indices (`Fintype ι`); the
  theorems do not use the infinitely many symbols of Paper III.
* [Lean] The printed proof of part (2) starts from "let the R_w be finitely many, up to
  renaming" and proves ⇐; its one citation of Theorem 7.20(3), "By the proof of Theorem 7.20(3),
  P satisfies UH", is the last step of ⇐. Lean takes ⇒ from the proof of Theorem 7.20(3): under
  `UH` the flows of the words are finitely many, up to renaming
  (`OneSymbol.uniformHeight_iff_words`), and so are their right arguments.

Not proved here: the second sentence of part (1) for the other programmes of the proposition,
for which there are no matchings in the package for UH to bound; it stays by hand.

Uses, from the core: `GroundBasis.Variant`, `GroundBasis.symbols`; `ProtectedFork.height`;
`Term` with `pair` and `var`, `Term.Absent`; `Clause`; `ResourceAlphabet.enumerate` and
`ResourceAlphabet.finite_variants`. From this package: `Width/OrbitPumping.lean`
(`weight_eq_zero_of_return`), `Width/WordTracks.lean` (`TrackChain` with `nil` and `snoc`,
`TrackStep.of_variant`, `exists_trackStep_of_flowOf_append`), `Width/WordHeights.lean`
(`OneSymbol.uniformHeight_iff_words`), `Width/RouteFlows.lean` (`OneSymbol`, `HasPosition`,
`OneSymbol.satisfiesH_iff_words`), `Width/Matchings.lean` (`SatisfiesH`, `UniformHeight`),
`Width/ProgrammeWords.lean` (`pathOfWord`, `Partners`), `Width/SharedValues.lean` (`FlowOf`,
`variant_of_flowOf`), `Width/ClosingRotation.lean` (`Closes`, `closes_iff_of_flowOf`),
`Width/DisjointProducts.lean` (`realizes_one_iff`, `variant_left`, `variant_right`),
`Width/DisjointFlows.lean` (`variant_symm`, `variant_trans`, `height_of_variant`),
`Width/Rounds.lean` (`Address`, `subtermAt`, `child?`, `length_add_height_le`),
`Width/WordStates.lean` (`over_of_flowOf_rules`), `Width/RecordLows.lean`
(`allRules_pathOfWord`), `Width/GradedFiniteness.lean` (`nodes_pair_le`),
`Unification/UnifierHeight.lean` (`Unifiers.pairNodes`, `Unifiers.length_pairNodes_lt_pow`). From
Mathlib: `List.reverseRecOn`, `List.Nodup.subperm`, `List.Subperm.length_le`,
`List.le_sum_of_mem`, `Finset.le_sup`.
-/

namespace Contraction
namespace GradedFlows

open TranscendentalSyntax ResourcePath FiniteUnification GroundBasis ProtectedFork Matchings
  ResourceAlphabet ResourceOverlay

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## The shared variables stay at bounded depths -/

/-- **The shared variables stay at bounded depths** (proof of Proposition 7.24(2), "If the p_w
were unbounded, ..., and so a closed walk of positive weight"; reading (R1)): let the flows of the
words over the indices in `J` close, let one list `C` cover, up to renaming, the marked flows
`[z, R]`, for every variable `z` of `R`, of the flows `[L, R]` of these words, let `B` bound the
pairs of `R` and of the left argument of `E i`, and `h` the heights of these left arguments. Then
every variable of `L` that `R` shares sits at a depth at most `h + B·|C|`. -/
theorem shared_depth_le {E : ι → Term Symbol × Term Symbol} {J : ι → Prop}
    (hcl : ∀ j js, J j → (∀ j' ∈ js, J j') → ∀ a b : Term Symbol,
      FlowOf (pathOfWord E j js) a b → Closes a b)
    {C : List (Term Symbol)}
    (hC : ∀ j js, J j → (∀ j' ∈ js, J j') → ∀ L R : Term Symbol,
      FlowOf (pathOfWord E j js) L R → ∀ z : Nat, ¬ Term.Absent z R →
        ∃ g ∈ C, Variant (.pair (.var z) R) g)
    {B h : Nat}
    (hB : ∀ j js i, J j → (∀ j' ∈ js, J j') → J i → ∀ L R : Term Symbol,
      FlowOf (pathOfWord E j js) L R →
        (Unifiers.pairNodes R).length + (Unifiers.pairNodes (E i).1).length ≤ B)
    (hh : ∀ i, J i → height (E i).1 ≤ h) :
    ∀ j js, J j → (∀ j' ∈ js, J j') → ∀ L R : Term Symbol, FlowOf (pathOfWord E j js) L R →
      ∀ (γ : Address) (z : Nat), subtermAt L γ = some (.var z) → ¬ Term.Absent z R →
        γ.length ≤ h + B * C.length := by
  intro j js₀ hj
  suffices key : ∀ js : List ι, (∀ j' ∈ js, J j') → ∀ L R : Term Symbol,
      FlowOf (pathOfWord E j js) L R → ∀ (γ : Address) (z : Nat),
        subtermAt L γ = some (.var z) → ¬ Term.Absent z R →
        ∃ S : List (Term Symbol), S.Nodup ∧ S ⊆ C ∧ γ.length ≤ h + B * S.length ∧
          ∀ g ∈ S, ∃ (js₁ : List ι) (i : ι) (us : List ι) (L₁ R₁ : Term Symbol) (γ₁ : Address)
            (y n y' : Nat) (Q : Term Symbol), js = js₁ ++ i :: us ∧
            FlowOf (pathOfWord E j js₁) L₁ R₁ ∧ subtermAt L₁ γ₁ = some (.var y) ∧
            Variant (.pair (.var y) R₁) g ∧ TrackChain E y R₁ (i :: us) n y' Q ∧ 0 < n ∧
            Variant (.pair (.var y') Q) (.pair (.var z) R) by
    intro hjs L R hf γ z hγ hz
    obtain ⟨S, hnd, hSC, hlen, -⟩ := key js₀ hjs L R hf γ z hγ hz
    exact hlen.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left B (hnd.subperm hSC).length_le) h)
  intro js
  induction js using List.reverseRecOn with
  | nil =>
    intro _ L R hf γ z hγ _
    have hq : FlowOf (pathOfWord E j []) (E j).1 (E j).2 := fun x y =>
      (realizes_one_iff _ _ x y).symm
    have h₁ := length_add_height_le hγ
    rw [height_of_variant (variant_left (variant_of_flowOf hf hq))] at h₁
    have h₂ := hh j hj
    refine ⟨[], List.nodup_nil, List.nil_subset _, ?_, fun g hg => nomatch hg⟩
    rw [List.length_nil, Nat.mul_zero, Nat.add_zero]
    omega
  | append_singleton js i ih =>
    intro hjs L' R' hf' γ' z' hγ' hz'
    have hjs₀ : ∀ j' ∈ js, J j' := fun j' h' => hjs j' (List.mem_append_left _ h')
    have hi : J i := hjs i (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨L, R, hf, -, hstep⟩ := exists_trackStep_of_flowOf_append hf'
    obtain ⟨γ, z, k, z₁, R₁, hγ, hz, hs, hv₁, hlen, hk⟩ := hstep γ' z' hγ' hz'
    obtain ⟨S, hnd, hSC, hlenS, hwit⟩ := ih hjs₀ L R hf γ z hγ hz
    have hkB : k ≤ B := hk.trans (hB j js i hj hjs₀ hi L R hf)
    -- every track kept so far goes on with the step
    have hext : ∀ g ∈ S, ∃ (js₁ : List ι) (i₁ : ι) (us : List ι) (L₁ R₂ : Term Symbol)
        (γ₁ : Address) (y n y' : Nat) (Q : Term Symbol), js ++ [i] = js₁ ++ i₁ :: us ∧
        FlowOf (pathOfWord E j js₁) L₁ R₂ ∧ subtermAt L₁ γ₁ = some (.var y) ∧
        Variant (.pair (.var y) R₂) g ∧ TrackChain E y R₂ (i₁ :: us) n y' Q ∧ 0 < n ∧
        Variant (.pair (.var y') Q) (.pair (.var z') R') := by
      intro g hg
      obtain ⟨js₁, i₁, us, L₁, R₂, γ₁, y, n, y', Q, rfl, hf₁, hγ₁, hvy, hc, hn, hv⟩ :=
        hwit g hg
      exact ⟨js₁, i₁, us ++ [i], L₁, R₂, γ₁, y, n + k, z₁, R₁, by simp, hf₁, hγ₁, hvy,
        hc.snoc (hs.of_variant (variant_symm hv)), by omega, hv₁⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨S, hnd, hSC, by rw [hlen, Nat.zero_add]; exact hlenS, hext⟩
    · -- a step of positive weight starts at `[z, R]`, which no kept marked flow renames
      obtain ⟨g, hgC, hvg⟩ := hC j js hj hjs₀ L R hf z hz
      have hgS : g ∉ S := by
        intro hgS
        obtain ⟨js₁, i₁, us, L₁, R₂, γ₁, y, n, y', Q, hsplit, hf₁, hγ₁, hvy, hc, hn, hv⟩ :=
          hwit g hgS
        have hmem : ∀ x ∈ i₁ :: us, J x := fun x hx => hjs₀ x (by
          rw [hsplit]
          exact List.mem_append_right _ hx)
        have h₀ := weight_eq_zero_of_return
          (hcl i₁ us (hmem i₁ List.mem_cons_self) fun x hx => hmem x (List.mem_cons_of_mem _ hx))
          hf₁ hγ₁ hc (variant_trans hv (variant_trans hvg (variant_symm hvy)))
        omega
      refine ⟨g :: S, List.nodup_cons.mpr ⟨hgS, hnd⟩, List.cons_subset.mpr ⟨hgC, hSC⟩, ?_, ?_⟩
      · rw [List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
      · intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact ⟨js, i, [], L, R, γ, z, 0 + k, z₁, R₁, rfl, hf, hγ, hvg,
            TrackChain.nil.snoc hs, by omega, hv₁⟩
        · exact hext g' hg'

/-- **The left arguments have bounded height** (proof of Proposition 7.24(2), "every L_w has
height at most max(h, p + B), by induction on w"): when every shared variable of the left
argument `L` of a flow `[L, R]` of a word over the indices in `J` sits at a depth at most `p`, `B`
bounds the pairs of `R` and of the left argument of `E i`, and `h` the heights of these left
arguments, every such `L` has height at most `h + p + B`. -/
theorem left_height_le_of_shared_depth {E : ι → Term Symbol × Term Symbol} {J : ι → Prop}
    {B h p : Nat}
    (hB : ∀ j js i, J j → (∀ j' ∈ js, J j') → J i → ∀ L R : Term Symbol,
      FlowOf (pathOfWord E j js) L R →
        (Unifiers.pairNodes R).length + (Unifiers.pairNodes (E i).1).length ≤ B)
    (hh : ∀ i, J i → height (E i).1 ≤ h)
    (hp : ∀ j js, J j → (∀ j' ∈ js, J j') → ∀ L R : Term Symbol,
      FlowOf (pathOfWord E j js) L R → ∀ (γ : Address) (z : Nat),
        subtermAt L γ = some (.var z) → ¬ Term.Absent z R → γ.length ≤ p) :
    ∀ j js, J j → (∀ j' ∈ js, J j') → ∀ L R : Term Symbol, FlowOf (pathOfWord E j js) L R →
      height L ≤ h + p + B := by
  intro j js hj
  induction js using List.reverseRecOn with
  | nil =>
    intro _ L R hf
    have hq : FlowOf (pathOfWord E j []) (E j).1 (E j).2 := fun x y =>
      (realizes_one_iff _ _ x y).symm
    rw [height_of_variant (variant_left (variant_of_flowOf hf hq))]
    have := hh j hj
    omega
  | append_singleton js i ih =>
    intro hjs L' R' hf'
    have hjs₀ : ∀ j' ∈ js, J j' := fun j' h' => hjs j' (List.mem_append_left _ h')
    obtain ⟨L, R, hf, hD, -⟩ := exists_trackStep_of_flowOf_append hf'
    refine hD _ (fun γ z hγ hz => ?_) (ih hjs₀ L R hf)
    have h₁ := hp j js hj hjs₀ L R hf γ z hγ hz
    have h₂ := hB j js i hj hjs₀ (hjs i (List.mem_append_right _ List.mem_cons_self)) L R hf
    omega

/-! ## Finitely many flows -/

/-- **Finitely many terms** (proof of Proposition 7.24(2), "the states are finitely many" and
"the flows of the words are finitely many, up to renaming"): over finitely many indices, the pairs
`[x, y]` of terms of height at most `D` whose symbols all occur in a flow of a word are, up to
renaming, members of one list. -/
theorem exists_cover_of_height_le [Fintype ι] (E : ι → Term Symbol × Term Symbol) (D : Nat) :
    ∃ M : List (Term Symbol), ∀ (j : ι) (js : List ι) (a b x y : Term Symbol),
      FlowOf (pathOfWord E j js) a b → (∀ s ∈ symbols x, s ∈ symbols a ∨ s ∈ symbols b) →
        (∀ s ∈ symbols y, s ∈ symbols a ∨ s ∈ symbols b) → height x ≤ D → height y ≤ D →
          ∃ G ∈ M, Variant (.pair x y) G := by
  let S : List Symbol := (Finset.univ : Finset ι).toList.flatMap fun i =>
    symbols (E i).1 ++ symbols (E i).2
  refine ⟨enumerate S (2 ^ (D + 2)) (2 ^ (D + 2)), fun j js a b x y hf hx hy hxD hyD => ?_⟩
  have hover := over_of_flowOf_rules (S := S) (allRules_pathOfWord E j js fun i _ =>
    ⟨fun s hs => List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i),
      List.mem_append_left _ hs⟩,
    fun s hs => List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i),
      List.mem_append_right _ hs⟩⟩) hf
  have hab : ∀ s, s ∈ symbols a ∨ s ∈ symbols b → s ∈ S := fun s h =>
    h.elim (hover.1 s) (hover.2 s)
  exact finite_variants S _ (.pair x y)
    (fun s hs => (List.mem_append.mp hs).elim (fun h => hab s (hx s h)) (fun h => hab s (hy s h)))
    (nodes_pair_le (Nat.max_le.mpr ⟨hxD, hyD⟩))

/-- **Part (2), ⇐, on words** (proof of Proposition 7.24(2), "let the R_w be finitely many, up to
renaming", to "the flows of the words are finitely many, up to renaming"): over finitely many
indices, when the flows of the words over the indices in `J` close and their right arguments are
finitely many, up to renaming, so are these flows. -/
theorem flows_cover_of_right_args [Fintype ι] {E : ι → Term Symbol × Term Symbol} {J : ι → Prop}
    (hcl : ∀ j js, J j → (∀ j' ∈ js, J j') → ∀ a b : Term Symbol,
      FlowOf (pathOfWord E j js) a b → Closes a b)
    {M : List (Term Symbol)}
    (hM : ∀ j js, J j → (∀ j' ∈ js, J j') → ∀ a b : Term Symbol,
      FlowOf (pathOfWord E j js) a b → ∃ G ∈ M, Variant b G) :
    ∃ M' : List (Term Symbol), ∀ j js, J j → (∀ j' ∈ js, J j') → ∀ a b : Term Symbol,
      FlowOf (pathOfWord E j js) a b → ∃ G ∈ M', Variant (.pair a b) G := by
  have hr : ∀ j js, J j → (∀ j' ∈ js, J j') → ∀ a b : Term Symbol,
      FlowOf (pathOfWord E j js) a b → height b ≤ (M.map height).sum := by
    intro j js hj hjs a b hf
    obtain ⟨G, hG, hv⟩ := hM j js hj hjs a b hf
    rw [height_of_variant hv]
    exact List.le_sum_of_mem (List.mem_map_of_mem hG)
  obtain ⟨C, hC⟩ := exists_cover_of_height_le E (M.map height).sum
  obtain ⟨B, hB⟩ : ∃ B : Nat, ∀ j js i, J j → (∀ j' ∈ js, J j') → J i → ∀ L R : Term Symbol,
      FlowOf (pathOfWord E j js) L R →
        (Unifiers.pairNodes R).length + (Unifiers.pairNodes (E i).1).length ≤ B := by
    refine ⟨2 ^ (M.map height).sum + Finset.univ.sup fun i => (Unifiers.pairNodes (E i).1).length,
      fun j js i hj hjs _ L R hf => ?_⟩
    have h₁ := Unifiers.length_pairNodes_lt_pow R
    have h₂ := Nat.pow_le_pow_right (n := 2) (by omega) (hr j js hj hjs L R hf)
    have h₃ : (Unifiers.pairNodes (E i).1).length ≤ _ :=
      Finset.le_sup (f := fun i => (Unifiers.pairNodes (E i).1).length) (Finset.mem_univ i)
    omega
  obtain ⟨h, hh⟩ : ∃ h : Nat, ∀ i, J i → height (E i).1 ≤ h :=
    ⟨_, fun i _ => Finset.le_sup (f := fun i => height (E i).1) (Finset.mem_univ i)⟩
  have hp := shared_depth_le hcl (fun j js hj hjs L R hf z _ =>
    hC j js L R (.var z) R hf (fun s hs => nomatch hs) (fun s hs => Or.inr hs) (Nat.zero_le _)
      (hr j js hj hjs L R hf)) hB hh
  obtain ⟨D, hD⟩ : ∃ D : Nat, ∀ j js, J j → (∀ j' ∈ js, J j') → ∀ a b : Term Symbol,
      FlowOf (pathOfWord E j js) a b → height a ≤ D :=
    ⟨_, left_height_le_of_shared_depth hB hh hp⟩
  obtain ⟨M', hM'⟩ := exists_cover_of_height_le E (D + (M.map height).sum)
  exact ⟨M', fun j js hj hjs a b hf => hM' j js a b a b hf (fun s hs => Or.inl hs)
    (fun s hs => Or.inr hs) ((hD j js hj hjs a b hf).trans (Nat.le_add_right _ _))
    ((hr j js hj hjs a b hf).trans (Nat.le_add_left _ _))⟩

end GradedFlows

namespace Matchings

open TranscendentalSyntax ResourcePath GroundBasis ProtectedFork GradedFlows

universe u v
variable {Symbol : Type u} {ι : Type v}

/-! ## `UH` -/

/-- **Proposition 7.24(2)** (RES-132, Paper IV (Resources), Section 7.9; [Lean] ⇒ from the proof
of Theorem 7.20(3)): let `P` be a one-symbol programme with finitely many indices that satisfies
(H) on `R`, in which every negative position is a partner of every positive one. Then `P`
satisfies `UH` on `R` exactly when the right arguments of the flows of its words are finitely
many, up to renaming. -/
theorem OneSymbol.uniformHeight_iff_right_args [Fintype ι] {P : ι → Clause Symbol}
    {R : Symbol → Prop} {b : Symbol} {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt) (hH : SatisfiesH P R)
    (hpart : ∀ i i', HasPosition P R i → HasPosition P R i' → Partners E i i') :
    UniformHeight P R ↔ ∃ M : List (Term Symbol), ∀ j js, HasPosition P R j →
      (∀ j' ∈ js, HasPosition P R j') → ∀ a a', FlowOf (pathOfWord E j js) a a' →
        ∃ G ∈ M, Variant a' G := by
  rw [hP.uniformHeight_iff_words hH]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M.filterMap (child? true), fun j js hj hjs a a' hf => ?_⟩
    obtain ⟨G, hG, hv⟩ := hM j js hj hjs a a' hf
    obtain ⟨σ, rfl⟩ := hv.2
    exact ⟨_, List.mem_filterMap.mpr ⟨_, hG, rfl⟩, variant_right hv⟩
  · rintro ⟨M, hM⟩
    refine flows_cover_of_right_args (fun j js hj hjs a a' hf => ?_) hM
    obtain ⟨a₀, b₀, hf₀, hc₀⟩ := (hP.satisfiesH_iff_words hpart).mp hH j js hj hjs
    exact (closes_iff_of_flowOf hf).mpr ((closes_iff_of_flowOf hf₀).mp hc₀)

/-- **Proposition 7.24(1), its second sentence, for the one-symbol programmes** (RES-132, Paper IV
(Resources), Section 7.9; reading (R3), the routes as the words and the words read backwards): a
one-symbol programme with finitely many indices that satisfies (H) on `R` satisfies `UH` on `R`
exactly when the right and the left arguments of the flows of its words are finitely many, up to
renaming. -/
theorem OneSymbol.uniformHeight_iff_route_args [Fintype ι] {P : ι → Clause Symbol}
    {R : Symbol → Prop} {b : Symbol} {E : ι → Term Symbol × Term Symbol} {negAt posAt : ι → Nat}
    (hP : OneSymbol P R b E negAt posAt) (hH : SatisfiesH P R) :
    UniformHeight P R ↔ ∃ M : List (Term Symbol), ∀ j js, HasPosition P R j →
      (∀ j' ∈ js, HasPosition P R j') → ∀ a a', FlowOf (pathOfWord E j js) a a' →
        (∃ G ∈ M, Variant a' G) ∧ ∃ G ∈ M, Variant a G := by
  rw [hP.uniformHeight_iff_words hH]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M.filterMap (child? true) ++ M.filterMap (child? false),
      fun j js hj hjs a a' hf => ?_⟩
    obtain ⟨G, hG, hv⟩ := hM j js hj hjs a a' hf
    obtain ⟨σ, rfl⟩ := hv.2
    exact ⟨⟨_, List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hG, rfl⟩), variant_right hv⟩,
      ⟨_, List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hG, rfl⟩), variant_left hv⟩⟩
  · rintro ⟨M, hM⟩
    have hle : ∀ t : Term Symbol, (∃ G ∈ M, Variant t G) → height t ≤ (M.map height).sum := by
      rintro t ⟨G, hG, hv⟩
      rw [height_of_variant hv]
      exact List.le_sum_of_mem (List.mem_map_of_mem hG)
    obtain ⟨M', hM'⟩ := exists_cover_of_height_le E (M.map height).sum
    exact ⟨M', fun j js hj hjs a a' hf => hM' j js a a' a a' hf (fun s hs => Or.inl hs)
      (fun s hs => Or.inr hs) (hle a (hM j js hj hjs a a' hf).2)
      (hle a' (hM j js hj hjs a a' hf).1)⟩

end Matchings
end Contraction
