import TranscendentalSyntax.Width.Scanner.Codes

/-!
# Ground codes: part (3), and size preservation in case (b)

Theorem 3.5 "Ground codes" (RES-210) of Paper IV (Resources), Section 3.3, with its proof
(Appendix A.2): the counts of part (3), and size preservation in case (b) of part (1), which the
proof takes from the count of (3). The construction and the rest of part (1) are in
`Width/Scanner/Codes.lean`.

* **The new records** (`nodes_recode`): "The code of a phase symbol at the level i has 2i + 3
  nodes, so a new record of the state (t, t') at the level i has
  3 + (2i + 3) + |β_i| + 2(2D + i) + 2(2D - 2i) + |t| + |t'|" nodes, that is
  `8D + 6 + |β_i| + |t| + |t'|`, for every family of ballasts and every level `i ≤ D`.
* **The nodes in all** (`codeNodes`): `N_D`, the number of nodes of the arguments of the `4D + 3`
  new flows, for every family of ballasts.
* **Case (a)** (`nodes_level_short`, `levels_codeNodes_short`, `codeNodes_short`): "the arguments
  at the level i have 8D + 11 and 8D + 6i + 15 ≤ 14D + 9 nodes, and the flows have
  N_D := 4 Σ_{i<D} (16D + 6i + 26) + 3(16D + 18) = 76D² + 140D + 54 nodes".
* **Case (b)** (`nodes_recode_long`, `flowSum_shift`, `codeNodes_long`): every record grows by
  `2D + 2` nodes, as the ballast `pad^{(D-i)(3D+3i+1)/2}(pad)` has `2(D - i)` more nodes than
  `bl_i` and the code `2i + 2` more than the phase symbol. So the flows stay size-preserving, each
  argument has at most `3D² + 7D + 9 + 2D + 2 = 3D² + 9D + 11` nodes, and, as a sum over the
  flows grows by `c` for each flow when each summand grows by `c` (`flowSum_shift`), the flows
  have `16D³ + 76D² + 112D + 42 + 2(4D + 3)(2D + 2) = 16D³ + 92D² + 140D + 54` nodes, from the
  exact count of the scanner (`scannerNodes_eq`). The proof sums `Q_i + 4` over the levels
  instead, with `Σ_{i<D} (D - i)(3D + 3i + 1) = 2D²(D + 1)`; the two counts agree.
* **The size** (`codeBits`, `codeBits_four`): "One bit for each node, four for each leaf, four
  for the symbol of each of the 2(4D + 3) literals and one for each weight make
  N_D + 2(N_D + 8D + 6) + 8(4D + 3) + (4D + 3) = 3N_D + 52D + 39 bits", for every family of
  ballasts.
* **Part (3)** (`codes_size`): the counts and the bounds of both cases, the sizes
  `228D² + 472D + 201` and `48D³ + 276D² + 472D + 201`, and size preservation in case (b).

Readings.

* (R1) As in `Width/Scanner/Codes.lean`: the three new symbols are `nm enter`, `nm turn` and
  `nm done`; the counts hold for every `nm`, as a code has `2i + 3` nodes whatever its symbol.
* (R4) The size is counted as for the scanner (`bits`, after Paper IV, Definition 6.1 (*The
  problems*)): a bit for each node of an argument, an identifier of four bits for each leaf of an
  argument and for the symbol of each literal, and a bit for each weight `1`; four bits name the
  ten symbols and the three variables. The proof counts the same bits and notes that they are at
  least the size of Definition 6.1; the size bounds "at most" of part (3) are proved as equalities
  for this count, and the bounds on the nodes of each argument as inequalities.
* (R6) The counts hold for every `D`, `D = 0` included, where the flows are the leaf, the entry
  and the exit.

Uses, from the core: the term constructor `pair`; `ResourceOverlay.nodes`;
`ResourceInteraction.Flow` with `left` and `right`; from the scanner (`ResourceScanner`): `Phase`,
`Sym`, `T`, `padN`, `ballast`, `record`, `splitSource`, `leftTarget`, `rightTarget`, `downL`,
`upL`, `downR`, `upR`, `leaf`, `entry`, `exit`, `source`, `source_length`, `nodes_pad`,
`nodes_ballast_exact`, `nodes_record_exact`, `argumentBound`, `nodes_frameL`, `nodes_frameR`,
`scanner_flows`,
`levelFlows`, `source_levels`, `flowSum`, `flowSum_append`, `flowSum_range_succ`,
`argumentNodes`, `argumentLeaves`, `scannerNodes`, `scannerNodes_eq`, `square_succ`,
`square_eq_mul`, `flowSum_leaves`; and from `Width/Scanner/Codes.lean`: `phaseCode`,
`shortBallast`, `longBallast`, `recode`, `codeFlow`, `source_records`.
-/

namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceOverlay ResourceInteraction

/-! ## The new records -/

/-- **The nodes of a new record** (proof of Theorem 3.5(3)): the code of a phase symbol at the
level `i` has `2i + 3` nodes, so a new record of the state `(t, t')` at a level `i ≤ D` has
`3 + (2i + 3) + |β_i| + 2(2D + i) + 2(2D - 2i) + |t| + |t'| = 8D + 6 + |β_i| + |t| + |t'|` nodes,
for every family `β` of ballasts. -/
theorem nodes_recode (nm : Phase → Sym) (β : Nat → T) {D i : Nat} (hi : i ≤ D) (q : Phase)
    (F C : T) :
    nodes (recode nm β (record D i q F C)) = 8*D + 6 + nodes (β i) + nodes F + nodes C := by
  have hr : recode nm β (record D i q F C) =
      .pair (phaseCode nm q i) (.pair (β i) (.pair (padN (2*D+i) F) (padN (2*D-2*i) C))) := rfl
  rw [hr]
  simp only [nodes, phaseCode, nodes_pad]
  omega

/-- **Case (b): every record grows by `2D + 2` nodes** (proof of Theorem 3.5(3)): at a level
`i ≤ D`, the ballast `pad^{(D-i)(3D+3i+1)/2}(pad)` has `2(D - i)` more nodes than `bl_i`, and the
code `2i + 2` more than the phase symbol. -/
theorem nodes_recode_long (nm : Phase → Sym) {D i : Nat} (hi : i ≤ D) (q : Phase) (F C : T) :
    nodes (recode nm (longBallast D) (record D i q F C)) = nodes (record D i q F C) + 2*D + 2 := by
  rw [nodes_recode nm _ hi]
  have hr := nodes_record_exact D i hi q F C
  have hb := nodes_ballast_exact D i hi
  have hb' : nodes (ballast D i) = 2*((3*D*D+i-(D+3*i*i))/2) + 1 := by
    simp only [ballast, nodes_pad, nodes]
  have hl : nodes (longBallast D i) = 2*((D-i)*(3*D+3*i+1)/2) + 1 := by
    simp only [longBallast, nodes_pad, nodes]
  -- the exponent `(D - i)(3D + 3i + 1)`, in the products `D*D`, `D*i` and `i*i`
  have hP : (D-i)*(3*D+3*i+1) + i*(3*D+3*i+1) = D*(3*D+3*i+1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hi]
  have e₁ : D*(3*D+3*i+1) = 3*(D*D) + 3*(D*i) + D := by
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm D 3]
  have e₂ : i*(3*D+3*i+1) = 3*(D*i) + 3*(i*i) + i := by
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm i 3, Nat.mul_comm i D]
  have e₃ : 3*D*D = 3*(D*D) := Nat.mul_assoc 3 D D
  have e₄ : 3*i*i = 3*(i*i) := Nat.mul_assoc 3 i i
  omega

/-- **Case (a): the arguments at a level** (proof of Theorem 3.5(3)): at a level `i < D`, the new
arguments have `8D + 11` nodes on the side of `((y_0, y_1), y_2)`, and `8D + 6i + 15` nodes on the
side of a frame. -/
theorem nodes_level_short (nm : Phase → Sym) {D i : Nat} (hi : i < D) :
    (∀ q, nodes (recode nm shortBallast (splitSource D i q)) = 8*D + 11) ∧
    (∀ q, nodes (recode nm shortBallast (leftTarget D i q)) = 8*D + 6*i + 15) ∧
    (∀ q, nodes (recode nm shortBallast (rightTarget D i q)) = 8*D + 6*i + 15) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · rw [splitSource, nodes_recode nm _ (Nat.le_of_lt hi)]
    simp only [shortBallast, nodes]
  · rw [leftTarget, nodes_recode nm _ (by omega : i + 1 ≤ D), nodes_frameL]
    simp only [shortBallast, nodes]
    omega
  · rw [rightTarget, nodes_recode nm _ (by omega : i + 1 ≤ D), nodes_frameR]
    simp only [shortBallast, nodes]
    omega

/-! ## The nodes in all -/

/-- A sum over flows grows by `c` for each flow when each summand grows by `c`. -/
theorem flowSum_shift {g g' : Flow Sym → Nat} {c : Nat} (L : List (Flow Sym))
    (h : ∀ f ∈ L, g' f = g f + c) : flowSum g' L = flowSum g L + c * L.length := by
  induction L with
  | nil => simp [flowSum]
  | cons f L ih =>
    have h₁ := h f List.mem_cons_self
    have h₂ := ih (fun f' hf' => h f' (List.mem_cons_of_mem _ hf'))
    simp only [flowSum, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add,
      Nat.mul_one] at h₂ ⊢
    omega

/-- **The nodes of the new flows**, in all (`N_D` in the proof of Theorem 3.5(3)): the nodes of the
arguments of the `4D + 3` new flows. -/
def codeNodes (nm : Phase → Sym) (β : Nat → T) (D : Nat) : Nat :=
  flowSum (fun f => argumentNodes (codeFlow nm β f)) (source D)

/-- **Case (a): the levels below `k`** (proof of Theorem 3.5(3)): the four new flows at a level
`i < D` have `4(16D + 6i + 26)` nodes, so those at the levels below `k ≤ D` have
`64Dk + 12k² + 92k`. -/
theorem levels_codeNodes_short (nm : Phase → Sym) (D k : Nat) (hk : k ≤ D) :
    flowSum (fun f => argumentNodes (codeFlow nm shortBallast f))
      ((List.range k).flatMap (levelFlows D)) = 64*(D*k) + 12*(k*k) + 92*k := by
  induction k with
  | zero => simp [flowSum]
  | succ k ih =>
    rw [flowSum_range_succ, ih (by omega), square_succ, Nat.mul_add D k 1, Nat.mul_one]
    obtain ⟨hs, hl, hr⟩ := nodes_level_short nm (D := D) (i := k) (by omega)
    simp only [flowSum, levelFlows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      argumentNodes, codeFlow, downL, upL, downR, upR, hs, hl, hr]
    omega

/-- **Case (a): `76D² + 140D + 54` nodes** (proof of Theorem 3.5(3)):
`N_D = 4 Σ_{i<D} (16D + 6i + 26) + 3(16D + 18)`. -/
theorem codeNodes_short (nm : Phase → Sym) (D : Nat) :
    codeNodes nm shortBallast D = 76*D^2 + 140*D + 54 := by
  have h := levels_codeNodes_short nm D D (Nat.le_refl _)
  have ht : flowSum (fun f => argumentNodes (codeFlow nm shortBallast f))
      [leaf D, entry D, exit D] = 48*D + 54 := by
    simp only [flowSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, argumentNodes,
      codeFlow, leaf, entry, exit, nodes_recode nm shortBallast (Nat.le_refl D),
      nodes_recode nm shortBallast (Nat.zero_le D), shortBallast, nodes]
    omega
  unfold codeNodes
  rw [source_levels, flowSum_append, h, ht, square_eq_mul]
  omega

/-- **Case (b): `16D³ + 92D² + 140D + 54` nodes** (proof of Theorem 3.5(3)): each of the
`2(4D + 3)` arguments grows by `2D + 2` nodes, from the `16D³ + 76D² + 112D + 42` nodes of the
scanner. -/
theorem codeNodes_long (nm : Phase → Sym) (D : Nat) :
    codeNodes nm (longBallast D) D = 16*D^3 + 92*D^2 + 140*D + 54 := by
  have h := flowSum_shift (g := argumentNodes)
    (g' := fun f => argumentNodes (codeFlow nm (longBallast D) f)) (c := 4*D + 4) (source D)
    (fun f hf => by
      obtain ⟨-, -, ⟨i, q, F, C, hi, hl, -⟩, ⟨i', q', F', C', hi', hl', -⟩⟩ := source_records hf
      show nodes (recode nm (longBallast D) f.left) + nodes (recode nm (longBallast D) f.right) =
        nodes f.left + nodes f.right + (4*D + 4)
      rw [hl, hl', nodes_recode_long nm hi, nodes_recode_long nm hi']
      omega)
  have e := scannerNodes_eq D
  have e₂ : (4*D + 4)*(4*D + 3) = 16*(D*D) + 28*D + 12 := by
    rw [Nat.add_mul, Nat.mul_add (4*D), Nat.mul_mul_mul_comm]
    omega
  unfold scannerNodes at e
  unfold codeNodes
  rw [h, e, source_length, e₂, square_eq_mul]
  omega

/-! ## The size, and part (3) -/

/-- **The size of the new flows** with identifiers of `w` bits, counted as for the scanner
(`bits`): a bit for each node of an argument, an identifier for each leaf of an argument and for
the symbol of each literal, and a bit for each weight `1`. -/
def codeBits (nm : Phase → Sym) (β : Nat → T) (D w : Nat) : Nat :=
  codeNodes nm β D + w*(flowSum (fun f => argumentLeaves (codeFlow nm β f)) (source D) +
    2*(source D).length) + (source D).length

/-- **The size with identifiers of four bits** (proof of Theorem 3.5(3)): a term of `s` nodes has
`(s + 1)/2` leaves, so the size is `N_D + 2(N_D + 8D + 6) + 8(4D + 3) + (4D + 3) = 3N_D + 52D + 39`,
for every family of ballasts. -/
theorem codeBits_four (nm : Phase → Sym) (β : Nat → T) (D : Nat) :
    codeBits nm β D 4 = 3*codeNodes nm β D + 52*D + 39 := by
  have h := flowSum_leaves ((source D).map (codeFlow nm β))
  simp only [flowSum, List.map_map, Function.comp_def, List.length_map] at h
  unfold codeBits codeNodes flowSum
  rw [source_length] at h ⊢
  omega

/-- **Theorem 3.5(3) of Paper IV** (*Ground codes*, RES-210), with size preservation in case (b)
of part (1), for every choice `nm` of the three new symbols (reading (R1)). In case (a) the new
flows have `76D² + 140D + 54` nodes in all, each argument has at most `14D + 9`, and their size
with identifiers of four bits is `228D² + 472D + 201`; in case (b) they are size-preserving, with
`16D³ + 92D² + 140D + 54` nodes in all, each argument has at most `3D² + 9D + 11`, and their size
is `48D³ + 276D² + 472D + 201`. The sizes, which the theorem bounds, are equalities for this count
(reading (R4)). -/
theorem codes_size (nm : Phase → Sym) (D : Nat) :
    (codeNodes nm shortBallast D = 76*D^2 + 140*D + 54 ∧
      (∀ f ∈ source D, nodes (codeFlow nm shortBallast f).left ≤ 14*D + 9 ∧
        nodes (codeFlow nm shortBallast f).right ≤ 14*D + 9) ∧
      codeBits nm shortBallast D 4 = 228*D^2 + 472*D + 201) ∧
    (codeNodes nm (longBallast D) D = 16*D^3 + 92*D^2 + 140*D + 54 ∧
      (∀ f ∈ source D, nodes (codeFlow nm (longBallast D) f).left =
          nodes (codeFlow nm (longBallast D) f).right ∧
        nodes (codeFlow nm (longBallast D) f).left ≤ 3*D^2 + 9*D + 11 ∧
        nodes (codeFlow nm (longBallast D) f).right ≤ 3*D^2 + 9*D + 11) ∧
      codeBits nm (longBallast D) D 4 = 48*D^3 + 276*D^2 + 472*D + 201) := by
  refine ⟨⟨codeNodes_short nm D, fun f hf => ?_, ?_⟩, ⟨codeNodes_long nm D, fun f hf => ?_, ?_⟩⟩
  · -- case (a): the arguments
    rw [source, List.mem_append, List.mem_flatMap] at hf
    rcases hf with ⟨i, hi, hf⟩ | hf
    · rw [List.mem_range] at hi
      obtain ⟨hs, hl, hr⟩ := nodes_level_short nm hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;>
        simp only [codeFlow, downL, upL, downR, upR, hs, hl, hr] <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;>
        simp only [codeFlow, leaf, entry, exit, nodes_recode nm shortBallast (Nat.le_refl D),
          nodes_recode nm shortBallast (Nat.zero_le D), shortBallast, nodes] <;> omega
  · rw [codeBits_four, codeNodes_short]
    omega
  · -- case (b): size preservation and the arguments
    obtain ⟨-, -, ⟨i, q, F, C, hi, hl, -⟩, ⟨i', q', F', C', hi', hl', -⟩⟩ := source_records hf
    obtain ⟨-, -, -, hn, -, hbl, hbr⟩ := (scanner_flows D).2.1 f hf
    have e := square_eq_mul D
    have e' : 3*D*D = 3*(D*D) := Nat.mul_assoc 3 D D
    unfold argumentBound at hbl hbr
    rw [hl] at hbl
    rw [hl'] at hbr
    rw [hl, hl'] at hn
    change nodes (recode nm (longBallast D) f.left) = nodes (recode nm (longBallast D) f.right) ∧
      nodes (recode nm (longBallast D) f.left) ≤ 3*D^2 + 9*D + 11 ∧
      nodes (recode nm (longBallast D) f.right) ≤ 3*D^2 + 9*D + 11
    rw [hl, hl', nodes_recode_long nm hi, nodes_recode_long nm hi']
    omega
  · rw [codeBits_four, codeNodes_long]
    omega

end ResourceScanner
end TranscendentalSyntax
