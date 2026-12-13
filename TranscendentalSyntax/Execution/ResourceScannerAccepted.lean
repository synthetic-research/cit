import TranscendentalSyntax.Execution.ResourceScannerChain
import TranscendentalSyntax.Execution.ResourceExecution

/-!
# Accepted public scanner interaction

The source index type is the subtype of flows in the finite source.
The traversal list chooses instances of those indices.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourcePath ResourceInteraction ResourceOverlay ResourceClosure FiniteUnification

def Hidden (f : Flow Sym) : Prop := f.input = .p ∧ f.output = .p

theorem scan_hidden (D i h : Nat) (f : Flow Sym) (hf : f ∈ scanWord D i h) :
    Hidden f := by
  induction h generalizing i with
  | zero =>
    simp only [scanWord,List.mem_singleton] at hf
    subst f
    exact ⟨rfl,rfl⟩
  | succ h ih =>
    simp only [scanWord,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | hf | (rfl | rfl) | hf | rfl
    · exact ⟨rfl,rfl⟩
    · exact ih _ hf
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ih _ hf
    · exact ⟨rfl,rfl⟩

theorem public_ports (D n : Nat) (f : Flow Sym)
    (h : (publicWord D)[n]? = some f) :
    f.input = (if n = 0 then .a else .p) ∧
      f.output = (if n+1 = (publicWord D).length then .b else .p) := by
  have hn := (List.getElem?_eq_some_iff.mp h).1
  have hlen : (publicWord D).length = (scanWord D 0 D).length+2 := by
    simp [publicWord]
  cases n with
  | zero =>
    have hf : entry D = f := Option.some.inj h
    subst f
    simp [entry,hlen]
  | succ n =>
    change (scanWord D 0 D ++ [exit D])[n]? = some f at h
    by_cases hs : n < (scanWord D 0 D).length
    · rw [List.getElem?_append_left hs] at h
      have hmem : f ∈ scanWord D 0 D := List.mem_of_getElem? h
      obtain ⟨hi,ho⟩ := scan_hidden D 0 D f hmem
      refine ⟨by simpa using hi,?_⟩
      rw [ite_eq_right (by omega)]
      exact ho
    · have he : n = (scanWord D 0 D).length := by omega
      rw [List.getElem?_append_right (by omega),he,Nat.sub_self] at h
      have hf : exit D = f := Option.some.inj h
      subst f
      simp [exit,hlen,he]

abbrev Source (D : Nat) := {f : Flow Sym // f ∈ source D}

def publicIndices (D : Nat) : List (Source D) :=
  (publicWord D).attach.map fun f => ⟨f.1,public_mem D f.1 f.2⟩

theorem indices_map (D : Nat) :
    (publicIndices D).map Subtype.val = publicWord D := by
  simp [publicIndices,List.map_map]

def publicInteraction (D : Nat) : Interaction (Source D) := chain (publicIndices D)

def selected (s : Sym) : Prop := s = .p

theorem public_nonempty (D : Nat) : publicIndices D ≠ [] := by
  intro he
  have h := indices_map D
  rw [he] at h
  cases h

theorem indices_length (D : Nat) : (publicIndices D).length = (publicWord D).length := by
  have h := congrArg List.length (indices_map D)
  simpa only [List.length_map] using h

theorem indices_ports (D n : Nat) (i : Source D) (hi : (publicIndices D)[n]? = some i) :
    i.1.input = (if n = 0 then .a else .p) ∧
      i.1.output = (if n+1 = (publicIndices D).length then .b else .p) := by
  have he := congrArg (fun l : List (Flow Sym) => l[n]?) (indices_map D)
  rw [List.getElem?_map,hi,Option.map_some] at he
  rw [indices_length]
  exact public_ports D n i.1 he.symm

theorem public_read (D : Nat) :
    readPath (leftArg Subtype.val (publicInteraction D)) (rightArg Subtype.val (publicInteraction D))
      id 0 ((publicIndices D).length-1) = publicPath D :=
  chain_read Subtype.val (publicIndices D) (entry D) _ (indices_map D)

theorem public_solves (D : Nat) : (publicInteraction D).Solvable (programme Subtype.val) := by
  obtain ⟨μ,hm,_,_,_,_⟩ := publicPath_principal D
  refine ⟨μ,?_⟩
  intro q hq
  obtain ⟨l,hl,ha,hb⟩ := Interaction.mem_equations.mp hq
  obtain ⟨j,hj,rfl⟩ := chain_link.mp hl
  have ha' := argument_rightArg (F := Subtype.val) (δ := publicInteraction D) (n := j)
    (by change j < (publicIndices D).length; omega)
  have hb' := argument_leftArg (F := Subtype.val) (δ := publicInteraction D) (n := j+1)
    (by change j+1 < (publicIndices D).length; omega)
  rw [ha] at ha'
  rw [hb] at hb'
  have hmem : (rightArg Subtype.val (publicInteraction D) j,leftArg Subtype.val (publicInteraction D) (j+1)) ∈
      (publicPath D).equations := by
    rw [← public_read D]
    exact (read_equations _ _ id 0 _ _).mpr ⟨j,by omega,by omega,rfl⟩
  have he := hm.1 _ hmem
  rw [← Option.some.inj ha',← Option.some.inj hb'] at he
  exact he

theorem public_admissible (D : Nat) :
    (publicInteraction D).Admissible (programme Subtype.val) selected := by
  obtain ⟨ρ,hρ⟩ := public_solves D
  refine ⟨public_nonempty D,?_,chain_disjoint _,chain_connected _⟩
  intro l hl
  obtain ⟨j,hj,rfl⟩ := chain_link.mp hl
  have h₁ : j < (publicIndices D).length := by omega
  have h₂ : j+1 < (publicIndices D).length := by omega
  let i := (publicIndices D)[j]
  let k := (publicIndices D)[j+1]
  have hi : (publicIndices D)[j]? = some i := List.getElem?_eq_getElem h₁
  have hk : (publicIndices D)[j+1]? = some k := List.getElem?_eq_getElem h₂
  have hip := (indices_ports D j i hi).2
  have hkp := (indices_ports D (j+1) k hk).1
  rw [ite_eq_right (by omega)] at hip
  rw [ite_eq_right (by omega)] at hkp
  let a : Literal Sym := ⟨.pos,i.1.output,i.1.right⟩
  let b : Literal Sym := ⟨.neg,k.1.input,k.1.left⟩
  have hla : (publicInteraction D).literal (programme Subtype.val) (pos j) = some a :=
    Interaction.literal_eq_some.mpr (pos_item (F := Subtype.val) hi)
  have hlb : (publicInteraction D).literal (programme Subtype.val) (neg (j+1)) = some b :=
    Interaction.literal_eq_some.mpr (neg_item (F := Subtype.val) hk)
  refine ⟨a,b,hla,hlb,hip,by change Sign.pos ≠ Sign.neg; decide,hip.trans hkp.symm,?_⟩
  have har := right_argument (F := Subtype.val) (δ := publicInteraction D) hi
  have hbr := left_argument (F := Subtype.val) (δ := publicInteraction D) hk
  have he := hρ _ (Interaction.mem_equations_of_mem_links hl har hbr)
  change (i.1.right.rename (slot j)).subst ρ = (k.1.left.rename (slot (j+1))).subst ρ at he
  rw [Term.subst_rename,Term.subst_rename] at he
  exact ⟨fun x => ρ (slot j x),fun x => ρ (slot (j+1) x),he⟩

theorem public_complete (D : Nat) :
    (publicInteraction D).Complete (programme Subtype.val) selected .closed := by
  intro o a ho hs
  have ha := public_admissible D
  have hn := Interaction.inst_lt_of_literal_eq_some ho
  change o.inst < (publicIndices D).length at hn
  let i := (publicIndices D)[o.inst]
  have hi : (publicIndices D)[o.inst]? = some i := List.getElem?_eq_getElem hn
  obtain hp | hp := literal_shape ho
  · have he : o = neg o.inst := by cases o; simp_all [neg]
    have hl := Interaction.literal_eq_some.mpr (neg_item (F := Subtype.val) (δ := publicInteraction D) hi)
    rw [← he,ho] at hl
    have hsym := congrArg Literal.symbol (Option.some.inj hl)
    change a.symbol = i.1.input at hsym
    have hport := (indices_ports D o.inst i hi).1
    have hpos : 0 < o.inst := by
      by_cases hz : o.inst = 0
      · rw [hz,ite_eq_left rfl] at hport
        change a.symbol = .p at hs
        rw [hs,hport] at hsym
        cases hsym
      · omega
    rw [he,neg_linked_iff ha]
    exact ⟨o.inst-1,chain_edge.mpr ⟨by omega,by omega⟩⟩
  · have he : o = pos o.inst := by cases o; simp_all [pos]
    have hl := Interaction.literal_eq_some.mpr (pos_item (F := Subtype.val) (δ := publicInteraction D) hi)
    rw [← he,ho] at hl
    have hsym := congrArg Literal.symbol (Option.some.inj hl)
    change a.symbol = i.1.output at hsym
    have hport := (indices_ports D o.inst i hi).2
    have hlt : o.inst < (publicIndices D).length-1 := by
      by_cases hz : o.inst+1 = (publicIndices D).length
      · rw [ite_eq_left hz] at hport
        change a.symbol = .p at hs
        rw [hs,hport] at hsym
        cases hsym
      · omega
    rw [he,pos_linked_iff ha]
    exact ⟨o.inst+1,chain_edge.mpr ⟨hlt,rfl⟩⟩

theorem public_accepted (D : Nat) :
    (publicInteraction D).Accepted (programme Subtype.val) selected .closed :=
  ⟨public_admissible D,public_solves D,public_complete D⟩

/-- The actual certified principal unifier produces two residual
arguments with exactly the exponentially many independent variables. -/
theorem public_resolvent (D : Nat) :
    ∃ a b : Literal Sym, a.sign = .neg ∧ b.sign = .pos ∧
      holes a.arg = 2^D ∧ holes b.arg = 2^D ∧ Linear a.arg ∧ Linear b.arg ∧
      ((publicInteraction D).resolvent (programme Subtype.val)).Perm [.literal a,.literal b] := by
  have ho := chain_order (publicIndices D) (public_nonempty D)
  have hc := chain_open (publicIndices D)
  have ha := public_admissible D
  obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp (public_solves D)
  have hm := read_principal ho ha hc (Interaction.unifier_principal hμ)
  change Principal (readPath (leftArg Subtype.val (publicInteraction D)) (rightArg Subtype.val (publicInteraction D)) id 0 ((publicIndices D).length-1)).equations μ at hm
  rw [public_read D] at hm
  have hcounts := principal_template_counts D _ (publicPath_fresh D) (publicPath_realizes D) hm
  have hread := public_read D
  rw [← hread] at hcounts
  simp only [read_first,read_last,id_eq,Nat.zero_add] at hcounts
  obtain ⟨a,b,han,hbp,harg,hbr,hperm⟩ := open_resolventWith_perm ho ha hc μ
  refine ⟨a,b,han,hbp,?_,?_,?_,?_,?_⟩
  · rw [harg]; exact hcounts.1
  · rw [hbr]; exact hcounts.2.1
  · rw [harg]; exact hcounts.2.2.1
  · rw [hbr]; exact hcounts.2.2.2
  · rw [Interaction.resolvent,hμ,Option.getD_some]
    exact hperm

end ResourceScanner
end TranscendentalSyntax
