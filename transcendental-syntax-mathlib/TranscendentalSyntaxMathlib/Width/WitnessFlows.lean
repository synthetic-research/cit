import TranscendentalSyntaxMathlib.Width.BranchingDepths
import TranscendentalSyntaxMathlib.Width.ResidualWitness

/-!
# The flows of the witness of the largest residuals are distinct

Theorem 3.12 (RES-213) of Paper IV (Resources), "Largest residuals", reaches its bound with a path
of `h(h + 1)/2` *distinct* flows. The witness path of `Width/ResidualWitness.lean`
(`witnessPath`) has `h(h + 1)/2` flows (`residual_witness`), and here no one of them is a renaming
of another, not even for renamings that are not one-to-one (`IsRenaming`, from
`Width/BranchingDepths.lean`); the same holds for the reversed path (`witness_flows_distinct`).

The depths of the occurrences of variables in the right argument, read from left to right
(`varDepths`), tell the flows apart, and a renaming does not change them
(`varDepths_subst_of_renames`): they are `[k + 1, k + 1]` for `F_k` (`openFlow_depths`),
`[k + 1, k + e + 2]` for `C_{k,k+1+e}` (`hangFlow_depths`), `[k + 1]` for `J_k`
(`closeFlow_depths`) and `[]` for `Z`. The flows of the block `k` all start with `k + 1`, and the
later blocks with larger numbers (`blocks_depths`).

Uses, from the core: `ResourcePath.Path`, `Term.subst`, `Term.Absent`. From this package:
`Width/ResidualWitness.lean` (`witnessPath`, `blocks`, `block`, `hangFlows`, `prepend`,
`flowCount`, `atDepth`, `openFlow`, `hangFlow`, `closeFlow`, `lastPath`, `residual_witness`),
`Width/Regions.lean` (`flows`, `flows_addLast`), `Width/PathReversal.lean` (`reversePath`,
`addLast`), `Width/Potential.lean` (`Renames`) and `Width/BranchingDepths.lean` (`IsRenaming`).
-/

namespace Contraction
namespace Residuals

open TranscendentalSyntax ResourcePath

variable {Symbol : Type*}

/-! ## The depths of the variables of a term -/

/-- The depths of the occurrences of variables of a term, read from the depth `d`, from left to
right. -/
def varDepths : ℕ → Term Symbol → List ℕ
  | d, .var _ => [d]
  | _, .symbol _ => []
  | d, .pair a b => varDepths (d + 1) a ++ varDepths (d + 1) b

/-- A substitution that sends the variables of `t` to variables keeps their depths. -/
theorem varDepths_subst_of_renames {θ : ℕ → Term Symbol} :
    ∀ {t : Term Symbol} (d : ℕ), Renames θ t → varDepths d (t.subst θ) = varDepths d t
  | .var x, d, hr => by
    obtain ⟨y, hy⟩ := hr x fun h => h rfl
    change varDepths d (θ x) = _
    rw [hy]
    rfl
  | .symbol _, _, _ => rfl
  | .pair a b, d, hr => by
    have ha : Renames θ a := fun x hx => hr x fun h => hx h.1
    have hb : Renames θ b := fun x hx => hr x fun h => hx h.2
    change varDepths (d + 1) (a.subst θ) ++ varDepths (d + 1) (b.subst θ) = _
    rw [varDepths_subst_of_renames (d + 1) ha, varDepths_subst_of_renames (d + 1) hb]
    rfl

/-- Two flows of which one is a renaming of the other have the same depths of variables in their
right arguments. -/
theorem varDepths_eq_of_isRenaming {ab cd : Term Symbol × Term Symbol} (h : IsRenaming ab cd) :
    varDepths 0 ab.2 = varDepths 0 cd.2 := by
  obtain ⟨θ, -, h₂, -, he⟩ := h
  rw [he]
  exact varDepths_subst_of_renames 0 h₂

theorem isRenaming_swap {ab cd : Term Symbol × Term Symbol} (h : IsRenaming ab.swap cd.swap) :
    IsRenaming ab cd := by
  obtain ⟨θ, h₁, h₂, e₁, e₂⟩ := h
  exact ⟨θ, h₂, h₁, e₂, e₁⟩

theorem varDepths_atDepth (c : Symbol) : ∀ (k d : ℕ) (z : Term Symbol),
    varDepths d (atDepth c k z) = varDepths (d + k) z
  | 0, _, _ => rfl
  | k + 1, d, z => by
    change varDepths (d + 1) (atDepth c k z) ++ [] = _
    rw [varDepths_atDepth c k (d + 1) z, List.append_nil, show d + 1 + k = d + (k + 1) by omega]

/-! ## The flows of the witness -/

theorem openFlow_depths (c : Symbol) (k y₀ y₁ : ℕ) :
    varDepths 0 (openFlow c k y₀ y₁).2 = [k + 1, k + 1] := by
  simp [openFlow, varDepths_atDepth, varDepths]

theorem hangFlow_depths (c : Symbol) (m h k e y₀ y₁ : ℕ) :
    varDepths 0 (hangFlow c m h k e y₀ y₁).2 = [k + 1, k + e + 2] := by
  simp [hangFlow, varDepths_atDepth, varDepths]
  omega

theorem closeFlow_depths (c : Symbol) (h k y₀ y₁ : ℕ) :
    varDepths 0 (closeFlow c h k y₀ y₁).2 = [k + 1] := by
  simp [closeFlow, varDepths_atDepth, varDepths]

theorem flows_prepend (f : ℕ → ℕ → Term Symbol × Term Symbol) (p : Path Symbol) :
    flows (prepend f p) = f (2 * flowCount p) (2 * flowCount p + 1) :: flows p := rfl

theorem length_flows : ∀ p : Path Symbol, (flows p).length = flowCount p
  | .one _ _ => rfl
  | .cons _ _ p => by
    change (flows p).length + 1 = flowCount p + 1
    rw [length_flows p]

theorem flows_reversePath : ∀ p : Path Symbol,
    flows (reversePath p) = ((flows p).map Prod.swap).reverse
  | .one _ _ => rfl
  | .cons a b p => by
    change flows (addLast (reversePath p) b a) = _
    rw [flows_addLast, flows_reversePath p]
    simp [flows]

theorem hangFlows_depths (c : Symbol) (m h k : ℕ) : ∀ (e n : ℕ) (q : Path Symbol),
    (flows (hangFlows c m h k e n q)).map (fun ab => varDepths 0 ab.2) =
      (List.range' (k + e + 2) n).map (fun b => [k + 1, b]) ++
        (flows q).map (fun ab => varDepths 0 ab.2)
  | _, 0, _ => rfl
  | e, n + 1, q => by
    have ih := hangFlows_depths c m h k (e + 1) n q
    rw [show k + (e + 1) + 2 = k + e + 2 + 1 by omega] at ih
    simp only [hangFlows, flows_prepend, List.map_cons, hangFlow_depths, ih, List.range'_succ,
      List.cons_append]

theorem block_depths (c : Symbol) (m h k : ℕ) (q : Path Symbol) :
    (flows (block c m h k q)).map (fun ab => varDepths 0 ab.2) =
      [k + 1, k + 1] :: ((List.range' (k + 2) (h - 2 - k)).map (fun b => [k + 1, b]) ++
        [k + 1] :: (flows q).map (fun ab => varDepths 0 ab.2)) := by
  simp only [block, flows_prepend, List.map_cons, openFlow_depths, hangFlows_depths,
    closeFlow_depths, Nat.add_zero]

/-- The depths in the right arguments of the flows of `blocks c m h n`, the blocks
`k = h - 1 - n, …, h - 2` and then `Z`, are distinct, and each is `[]` or starts with at least
`h - n`. -/
theorem blocks_depths (c : Symbol) (m h : ℕ) : ∀ n : ℕ, n ≤ h - 1 →
    ((flows (blocks c m h n)).map (fun ab => varDepths 0 ab.2)).Nodup ∧
      ∀ L ∈ (flows (blocks c m h n)).map (fun ab => varDepths 0 ab.2),
        L = [] ∨ ∃ a t, L = a :: t ∧ h - n ≤ a
  | 0, _ => by
    refine ⟨List.nodup_singleton _, fun L hL => Or.inl ?_⟩
    simpa [blocks, lastPath, flows, varDepths] using hL
  | n + 1, hn => by
    obtain ⟨hnd, hhead⟩ := blocks_depths c m h n (by omega)
    have hblocks : blocks c m h (n + 1) = block c m h (h - 2 - n) (blocks c m h n) := rfl
    rw [hblocks, block_depths]
    have hD : ∀ L ∈ (flows (blocks c m h n)).map (fun ab => varDepths 0 ab.2),
        ∀ t, L ≠ (h - 2 - n + 1) :: t := by
      intro L hL t he
      rcases hhead L hL with h0 | ⟨a, t', ha, hle⟩
      · rw [h0] at he
        cases he
      · rw [ha] at he
        have := (List.cons.inj he).1
        omega
    refine ⟨?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_append, List.nodup_cons]
      refine ⟨?_, List.Nodup.map ?_ List.nodup_range', ⟨fun hmem => hD _ hmem [] rfl, hnd⟩, ?_⟩
      · intro hmem
        rcases List.mem_append.mp hmem with hB | hCD
        · obtain ⟨b, hb, he⟩ := List.mem_map.mp hB
          rw [List.mem_range'_1] at hb
          have := (List.cons.inj (List.cons.inj he).2).1
          omega
        · rcases List.mem_cons.mp hCD with hC | hD'
          · simp at hC
          · exact hD _ hD' [h - 2 - n + 1] rfl
      · intro b b' he
        exact (List.cons.inj (List.cons.inj he).2).1
      · intro L hL L' hL' he
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hL
        rcases List.mem_cons.mp hL' with hC | hD'
        · rw [hC] at he
          simp at he
        · exact hD L' hD' [b] he.symm
    · intro L hL
      rcases List.mem_cons.mp hL with hA | hL
      · exact Or.inr ⟨_, _, hA, by omega⟩
      · rcases List.mem_append.mp hL with hB | hCD
        · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hB
          exact Or.inr ⟨_, _, rfl, by omega⟩
        · rcases List.mem_cons.mp hCD with hC | hD'
          · exact Or.inr ⟨_, _, hC, by omega⟩
          · rcases hhead L hD' with h0 | ⟨a, t, ha, hle⟩
            · exact Or.inl h0
            · exact Or.inr ⟨a, t, ha, by omega⟩

/-- The depths in the right arguments of the flows of the witness are distinct. -/
theorem witness_depths_nodup (c : Symbol) (m h : ℕ) :
    ((flows (witnessPath c m h)).map fun ab => varDepths 0 ab.2).Nodup :=
  (blocks_depths c m h (h - 1) le_rfl).1

/-- **Theorem 3.12 (RES-213) of Paper IV, the witness has `h(h + 1)/2` distinct flows**: for
`h ≥ 1` and `m ≥ 2h + 1`, the witness path of `residual_witness` has `h(h + 1)/2` flows, no one of
them is a renaming of another, not even for a substitution that sends the variables to variables
without being one-to-one (`IsRenaming`), and the same holds for the flows of the reversed path. -/
theorem witness_flows_distinct (c : Symbol) {m h : ℕ} (hh : 1 ≤ h) (hm : 2 * h + 1 ≤ m) :
    2 * (flows (witnessPath c m h)).length = h * (h + 1) ∧
      (flows (witnessPath c m h)).Pairwise
        (fun ab cd => ¬ IsRenaming ab cd ∧ ¬ IsRenaming cd ab) ∧
      (flows (reversePath (witnessPath c m h))).Pairwise
        (fun ab cd => ¬ IsRenaming ab cd ∧ ¬ IsRenaming cd ab) := by
  have hnd := witness_depths_nodup c m h
  unfold List.Nodup at hnd
  rw [List.pairwise_map] at hnd
  have hw : (flows (witnessPath c m h)).Pairwise
      (fun ab cd => ¬ IsRenaming ab cd ∧ ¬ IsRenaming cd ab) :=
    hnd.imp fun hne => ⟨fun hr => hne (varDepths_eq_of_isRenaming hr),
      fun hr => hne (varDepths_eq_of_isRenaming hr).symm⟩
  refine ⟨?_, hw, ?_⟩
  · rw [length_flows]
    exact (residual_witness c hh hm).2.2.1
  · rw [flows_reversePath, List.pairwise_reverse, List.pairwise_map]
    exact hw.imp fun hne => ⟨fun hr => hne.2 (isRenaming_swap hr),
      fun hr => hne.1 (isRenaming_swap hr)⟩

end Residuals
end Contraction
