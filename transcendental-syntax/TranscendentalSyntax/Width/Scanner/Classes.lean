import TranscendentalSyntax.Width.Scanner.Cycles
import TranscendentalSyntax.Width.Scanner.Sizes
import TranscendentalSyntax.Execution.Covers
import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Execution.Rigidity
import TranscendentalSyntax.Interactions.Invariance

/-!
# The execution of the scanner: one class, a path, the residual `E_fine`

Paper IV, Theorem 3.3(2) (*The scanner*, RES-013): executed on `{e}`, under
completeness, the scanner `σ_D` has exactly one class of accepted
interactions; that class is a path through `5 · 2^D - 2` instances, from the
entry to the exit; and `(σ_D)_{e} = E_fine`, a balanced flow of rank `2^D`,
with the weight `1`. The hidden symbol `e` of the paper is `Sym.p` here, the
scanner is the family `Subtype.val` of its flows `source D`, and completeness
on `{e}` is the closed completion on `selected`, as in Paper IV, Section 2.5.

* Every accepted interaction reads, along an order of its instances, the
  public word of the scanner, and that order is open: there is no hidden
  cycle (`no_hidden_cycle`, by the potential), and `actual_open_word` reads
  the word of every open order (`accepted_word`).
* So every accepted interaction is isomorphic to the chain of the public word
  (`public_isomorphic`): send the `j`-th instance of the chain to the `j`-th
  instance of the order. Hence exactly one class (`scanner_one_class`).
* The chain is a path from the entry to the exit through
  `(publicWord D).length = 5 · 2^D - 2` instances (`accepted_path`).
* Its resolvent is a variant of `E_fine` (`public_resolvent_variant`), by the
  principal endpoints of the public word (`principal_template`); so is the
  resolvent of every class (`class_resolvent_variant`).
* An automorphism of an accepted interaction fixes its first instance, the
  only one into which no link enters, and so fixes every instance
  (`accepted_rigid`). All flows of the scanner have the weight `1`, so the
  weight of the class, `w(Γ)/|Aut Γ|`, is `1`.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceInteraction ResourcePath ResourceOverlay ResourceClosure FiniteUnification

/-- `E_fine` is a balanced flow of rank `2^D`: its two arguments are linear,
have the same variables at the same depths, and have `2^D` occurrences of
variables each. -/
theorem fineFlow_balanced (D : Nat) :
    Linear (fineFlow D).left ∧ Linear (fineFlow D).right ∧
      Profile (fineFlow D).left (fineFlow D).right ∧
      holes (fineFlow D).left = 2^D ∧ holes (fineFlow D).right = 2^D := by
  refine ⟨template_linear D .enter,template_linear D .done,?_,template_holes D .enter,
    template_holes D .done⟩
  intro f
  simp only [fineFlow,template,measure_record]

/-- `E_fine` has `2^D` distinct variables: its rank (Paper IV, Definition
2.3) is `2^D`. -/
theorem fineFlow_rank (D : Nat) : flowRank (fineFlow D) = 2^D :=
  (balanced_rank _ (fineFlow_balanced D).1 (fineFlow_balanced D).2.2.1).trans
    (fineFlow_balanced D).2.2.2.1

/-! ## Reading an accepted interaction -/

theorem wordFrom_length (f : Nat → Flow Sym) (s d : Nat) : (wordFrom f s d).length = d+1 := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => simp only [wordFrom,List.length_cons,ih]

theorem wordFrom_getElem (f : Nat → Flow Sym) (s d i : Nat) (hi : i ≤ d) :
    (wordFrom f s d)[i]? = some (f (s+i)) := by
  induction d generalizing s i with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rfl
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [wordFrom,List.getElem?_cons_succ]
      rw [ih (s+1) i (by omega),show s+1+i = s+(i+1) by omega]

/-- Every accepted interaction of the scanner has an open order of its
instances, along which it reads the public word. -/
theorem accepted_word (D : Nat) (δ : Interaction (Source D))
    (ha : δ.Accepted (programme Subtype.val) selected .closed) :
    ∃ d x, Order δ d x ∧ ¬ Edge δ (x d) (x 0) ∧
      wordFrom (fun j => readFlow δ (x j)) 0 d = publicWord D := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  have hc := no_hidden_cycle ho ha.admissible ha.solvable
  obtain ⟨ρ,hρ⟩ := ha.solvable
  exact ⟨d,x,ho,hc,(actual_open_word ho ha hc ρ hρ).1⟩

/-- An isomorphism carries edges back to edges. -/
theorem edge_invFun {ι : Type} {δ δ' : Interaction ι} (e : Interaction.Iso δ δ') {a b : Nat}
    (h : Edge δ' a b) : Edge δ (e.invFun a) (e.invFun b) := by
  rcases h with h | h
  · exact e.links_bwd _ h
  · exact (e.links_bwd _ h).symm

/-! ## One class -/

/-- **An admissible interaction with an open order is isomorphic to the
chain of the instances that it reads along that order**: the `j`-th instance
of the chain goes to the `j`-th instance of the order. -/
theorem chain_isomorphic {ι : Type} {F₀ : ι → Flow Sym} {A : Sym → Prop}
    {δ : Interaction ι} {d : Nat} {x : Nat → Nat} (ho : Order δ d x)
    (had : δ.Admissible (programme F₀) A) (hc : ¬ Edge δ (x d) (x 0))
    (is : List ι) (hilen : is.length = d+1)
    (hinst : ∀ i, i ≤ d → δ.instances[x i]? = is[i]?) :
    Interaction.Isomorphic (chain is) δ := by
  let xs := (List.range (d+1)).map x
  have hxlen : xs.length = d+1 := by simp [xs]
  have hxs : ∀ i, i < d+1 → Interaction.listMap xs i = x i := by
    intro i hi
    rw [Interaction.listMap_of_lt (by omega)]
    simp [xs]
  have hci : (chain is).instances = is := rfl
  have hlinks : ∀ l, l ∈ (chain is).links ↔
      ∃ j < is.length-1, l = (pos j,neg (j+1)) := fun _ => chain_link
  apply Interaction.isomorphic_of_instances xs
  · rw [hxlen,hci,hilen]
  · change List.Pairwise _ _
    rw [List.pairwise_map]
    exact List.nodup_range.imp_of_mem fun ha' hb' hne he =>
      hne (ho.1.2.1 _ (by have := List.mem_range.mp ha'; omega) _
        (by have := List.mem_range.mp hb'; omega) he)
  · intro m hm
    obtain ⟨i,hi,rfl⟩ := ho.2.1 m hm
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  · intro i hi
    rw [hxlen] at hi
    rw [hxs i hi,hci]
    exact hinst i (by omega)
  · intro l hl
    obtain ⟨j,hj,rfl⟩ := (hlinks l).mp hl
    rw [hxlen]
    change j < d+1 ∧ j+1 < d+1
    omega
  · intro l hl
    obtain ⟨j,hj,rfl⟩ := (hlinks l).mp hl
    change Edge δ (Interaction.listMap xs j) (Interaction.listMap xs (j+1))
    rw [hxs j (by omega),hxs (j+1) (by omega)]
    exact ho.1.2.2 j (by omega)
  · intro l hl
    rcases link_shape had hl with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have he : Edge δ l.1.inst l.2.inst := Or.inl (by rw [← h₁,← h₂]; exact hl)
      have hb := edge_bound had he
      obtain ⟨i,hi,hxi⟩ := ho.2.1 _ hb.1
      obtain ⟨j,hj,hxj⟩ := ho.2.1 _ hb.2
      rw [← hxi,← hxj] at he
      rcases ho.2.2 i hi j hj he with ⟨hid,rfl⟩ | ⟨rfl,rfl⟩
      · refine ⟨(pos i,neg (i+1)),(hlinks _).mpr ⟨i,by omega,rfl⟩,Or.inl ⟨?_,?_⟩⟩
        · change l.1 = pos (Interaction.listMap xs i)
          rw [hxs i (by omega),hxi]
          exact h₁
        · change l.2 = neg (Interaction.listMap xs (i+1))
          rw [hxs (i+1) (by omega),hxj]
          exact h₂
      · exact False.elim (hc he)
    · have he : Edge δ l.2.inst l.1.inst := Or.inr (by rw [← h₁,← h₂]; exact hl)
      have hb := edge_bound had he
      obtain ⟨i,hi,hxi⟩ := ho.2.1 _ hb.1
      obtain ⟨j,hj,hxj⟩ := ho.2.1 _ hb.2
      rw [← hxi,← hxj] at he
      rcases ho.2.2 i hi j hj he with ⟨hid,rfl⟩ | ⟨rfl,rfl⟩
      · refine ⟨(pos i,neg (i+1)),(hlinks _).mpr ⟨i,by omega,rfl⟩,Or.inr ⟨?_,?_⟩⟩
        · change l.1 = neg (Interaction.listMap xs (i+1))
          rw [hxs (i+1) (by omega),hxj]
          exact h₁
        · change l.2 = pos (Interaction.listMap xs i)
          rw [hxs i (by omega),hxi]
          exact h₂
      · exact False.elim (hc he)

/-- **Every accepted interaction of the scanner is isomorphic to the chain of
the public word**: the `j`-th instance of the chain goes to the `j`-th
instance of an open order of the interaction. -/
theorem public_isomorphic (D : Nat) (δ : Interaction (Source D))
    (ha : δ.Accepted (programme Subtype.val) selected .closed) :
    Interaction.Isomorphic (publicInteraction D) δ := by
  obtain ⟨d,x,ho,hc,hw⟩ := accepted_word D δ ha
  have hlen : (publicWord D).length = d+1 := by
    rw [← hw,wordFrom_length]
  have hilen : (publicIndices D).length = d+1 := (indices_length D).trans hlen
  apply chain_isomorphic ho ha.admissible hc (publicIndices D) hilen
  intro i hi
  have hb := ho.1.1 i hi
  have hpi : i < (publicIndices D).length := by omega
  rw [List.getElem?_eq_getElem hb,List.getElem?_eq_getElem hpi]
  congr 1
  apply Subtype.ext
  have hm := congrArg (fun L : List (Flow Sym) => L[i]?) (indices_map D)
  rw [List.getElem?_map,List.getElem?_eq_getElem hpi,← hw,
    wordFrom_getElem _ 0 d i hi,Nat.zero_add,Option.map_some] at hm
  rw [Option.some.inj hm,readFlow_eq hb]

/-- **Exactly one class** (Paper IV, Theorem 3.3(2)): executed on `{p}`,
under completeness, the scanner has exactly one class of accepted
interactions, the class of the chain of its public word. -/
theorem scanner_one_class (D : Nat) :
    Execution.OneClass (programme (Subtype.val : Source D → Flow Sym)) selected .closed :=
  ⟨publicInteraction D,public_accepted D,fun δ h => public_isomorphic D δ h⟩

/-! ## A path from the entry to the exit -/

theorem publicWord_first (D : Nat) : (publicWord D)[0]? = some (entry D) := rfl

theorem publicWord_last (D : Nat) :
    (publicWord D)[(publicWord D).length-1]? = some (exit D) := by
  have he : publicWord D = (entry D :: scanWord D 0 D) ++ [exit D] := by
    simp [publicWord]
  rw [he,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  exact List.getElem?_concat_length

/-- **The class is a path through `5 · 2^D - 2` instances, from the entry to
the exit** (Paper IV, Theorem 3.3(2)): every accepted interaction has an
order of its instances whose links are exactly those from each instance to
the next, with no closing link; it reads the public word, starting with the
entry and ending with the exit; and it has `5 · 2^D - 2` instances. -/
theorem accepted_path (D : Nat) (δ : Interaction (Source D))
    (ha : δ.Accepted (programme Subtype.val) selected .closed) :
    ∃ d x, Order δ d x ∧ ¬ Edge δ (x d) (x 0) ∧
      wordFrom (fun j => readFlow δ (x j)) 0 d = publicWord D ∧
      readFlow δ (x 0) = entry D ∧ readFlow δ (x d) = exit D ∧
      δ.instances.length + 2 = 5 * 2^D := by
  obtain ⟨d,x,ho,hc,hw⟩ := accepted_word D δ ha
  have hlen : (publicWord D).length = d+1 := by
    rw [← hw,wordFrom_length]
  have h₀ := wordFrom_getElem (fun j => readFlow δ (x j)) 0 d 0 (Nat.zero_le _)
  have hd := wordFrom_getElem (fun j => readFlow δ (x j)) 0 d d (Nat.le_refl _)
  rw [hw,publicWord_first] at h₀
  rw [hw,show d = (publicWord D).length-1 by omega,publicWord_last] at hd
  obtain ⟨e⟩ := public_isomorphic D δ ha
  have hn := e.instances_length_eq
  have hp := public_length D
  have hi : (publicInteraction D).instances.length = (publicWord D).length := indices_length D
  refine ⟨d,x,ho,hc,hw,(Option.some.inj h₀).symm,?_,by omega⟩
  have hd' := (Option.some.inj hd).symm
  rw [show (publicWord D).length-1 = d by omega] at hd'
  simpa only [Nat.zero_add] using hd'

/-! ## The residual -/

/-- The resolvent of an accepted interaction of the scanner, with an open
order, is the flow from the public symbol `a` to `b` between the two outer
arguments, under any substitution. -/
theorem resolventWith_pair {D d : Nat} {δ : Interaction (Source D)} {x : Nat → Nat}
    (ho : Order δ d x) (ha : δ.Accepted (programme Subtype.val) selected .closed)
    (hc : ¬ Edge δ (x d) (x 0)) (ρ : Nat → T) :
    (δ.resolventWith (programme Subtype.val) ρ).Perm
      (Flow.clause ⟨.a,.b,(leftArg Subtype.val δ (x 0)).subst ρ,
        (rightArg Subtype.val δ (x d)).subst ρ⟩) := by
  have hp := open_resolventWith_ports ho ha.admissible hc ρ
  obtain ⟨hin,hout⟩ := open_ports ho ha hc
  rw [readFlow_eq (ho.1.1 0 (Nat.zero_le _))] at hin
  rw [readFlow_eq (ho.1.1 d (Nat.le_refl _))] at hout
  rw [hin,hout] at hp
  exact hp

theorem flow_clause_subst (f : Flow Sym) (σ : Nat → T) :
    f.clause.subst σ = Flow.clause ⟨f.input,f.output,f.left.subst σ,f.right.subst σ⟩ := rfl

/-- **The resolvent of the public chain is `E_fine`**, up to variants. -/
theorem public_resolvent_variant (D : Nat) :
    Clause.Variant ((publicInteraction D).resolvent (programme Subtype.val)) (fineFlow D).clause := by
  have ho : Order (publicInteraction D) ((publicIndices D).length-1) id :=
    chain_order (publicIndices D) (public_nonempty D)
  have hc : ¬ Edge (publicInteraction D) ((publicIndices D).length-1) 0 :=
    chain_open (publicIndices D)
  have ha := public_accepted D
  obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp (public_solves D)
  have hm := read_principal ho ha.admissible hc (Interaction.unifier_principal hμ)
  change Principal (readPath (leftArg Subtype.val (publicInteraction D))
    (rightArg Subtype.val (publicInteraction D)) id 0
    ((publicIndices D).length-1)).equations μ at hm
  rw [public_read D] at hm
  obtain ⟨ρ,θ,hf,hl,hf',hl'⟩ :=
    principal_template D (publicPath D) (publicPath_fresh D) (publicPath_realizes D) hm
  have hfirst : (publicPath D).first = leftArg Subtype.val (publicInteraction D) 0 := by
    rw [← public_read D,read_first]
    rfl
  have hlast : (publicPath D).last =
      rightArg Subtype.val (publicInteraction D) ((publicIndices D).length-1) := by
    rw [← public_read D,read_last]
    simp only [id_eq,Nat.zero_add]
  rw [hfirst] at hf hf'
  rw [hlast] at hl hl'
  have hp := resolventWith_pair ho ha hc μ
  simp only [id_eq] at hp
  rw [Interaction.resolvent,hμ,Option.getD_some]
  refine ⟨⟨θ,?_⟩,⟨ρ,?_⟩⟩
  · refine (hp.map (Item.subst θ)).trans ?_
    change (Clause.subst θ (Flow.clause _)).Perm _
    rw [flow_clause_subst]
    simp only [fineFlow]
    rw [hf',hl']
  · rw [flow_clause_subst]
    simp only [fineFlow]
    rw [hf,hl]
    exact hp.symm

/-- **The residual of every class is `E_fine`** (Paper IV, Theorem 3.3(2)):
the resolvent of the representative of every class of the execution of the
scanner on `{p}` is a variant of `E_fine`. -/
theorem class_resolvent_variant (D : Nat)
    (κ : Execution (programme (Subtype.val : Source D → Flow Sym)) selected .closed) :
    Clause.Variant (Execution.resolvent (programme Subtype.val) selected .closed κ)
      (fineFlow D).clause := by
  obtain ⟨e⟩ := public_isomorphic D _ (Execution.rep_accepted _ selected .closed κ)
  exact (e.resolvent_variant (programme Subtype.val)).symm.trans (public_resolvent_variant D)

/-! ## The weight -/

/-- **An interaction with an open order has no automorphism but the
identity**: an isomorphism of the interaction with itself fixes the first
instance of the order, the only instance into which no link enters, and so
every instance (`Interaction.Iso.toFun_eq_self_of_fixes`). -/
theorem ordered_rigid {ι : Type} {F₀ : ι → Flow Sym} {A : Sym → Prop}
    {δ : Interaction ι} {d : Nat} {x : Nat → Nat} (ho : Order δ d x)
    (had : δ.Admissible (programme F₀) A) (hc : ¬ Edge δ (x d) (x 0))
    (e : Interaction.Iso δ δ) : ∀ n < δ.instances.length, e.toFun n = n := by
  have h₀ := ho.1.1 0 (Nat.zero_le _)
  apply Interaction.Iso.toFun_eq_self_of_fixes had e h₀
  obtain ⟨k,hk,hxk⟩ := ho.2.1 (e.toFun (x 0)) (e.toFun_lt _ h₀)
  cases k with
  | zero => exact hxk.symm
  | succ k =>
    exfalso
    have hE := edge_invFun e (ho.1.2.2 k (by omega))
    rw [hxk,e.left_inv _ h₀] at hE
    have hv := start_incoming ho had hE
    rw [hv] at hE
    exact hc hE

/-- **No automorphism but the identity**: every isomorphism of an accepted
interaction of the scanner with itself fixes every instance, as the
interaction has an open order (`ordered_rigid`). As every flow of the
scanner has the weight `1`, the weight `w(Γ)/|Aut Γ|` of the class is `1`. -/
theorem accepted_rigid (D : Nat) (δ : Interaction (Source D))
    (ha : δ.Accepted (programme Subtype.val) selected .closed)
    (e : Interaction.Iso δ δ) : ∀ n < δ.instances.length, e.toFun n = n := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  exact ordered_rigid ho ha.admissible (no_hidden_cycle ho ha.admissible ha.solvable) e

/-- **Theorem 3.3(2) of Paper IV** (*The scanner*, RES-013). Executed on
`{p}`, the hidden symbol `e` of the paper, under completeness, the scanner
has exactly one class of accepted interactions. Every accepted interaction
is a path through `5 · 2^D - 2` instances from the entry to the exit, along
the public word, and has no automorphism but the identity, so that its
weight is `1`; the residual of the class is `E_fine`, up to variants, a
balanced flow of rank `2^D`. -/
theorem scanner_execution (D : Nat) :
    Execution.OneClass (programme (Subtype.val : Source D → Flow Sym)) selected .closed ∧
    (∀ δ : Interaction (Source D), δ.Accepted (programme Subtype.val) selected .closed →
      (∃ d x, Order δ d x ∧ ¬ Edge δ (x d) (x 0) ∧
        wordFrom (fun j => readFlow δ (x j)) 0 d = publicWord D ∧
        readFlow δ (x 0) = entry D ∧ readFlow δ (x d) = exit D ∧
        δ.instances.length + 2 = 5 * 2^D) ∧
      ∀ e : Interaction.Iso δ δ, ∀ n < δ.instances.length, e.toFun n = n) ∧
    (∀ κ : Execution (programme (Subtype.val : Source D → Flow Sym)) selected .closed,
      Clause.Variant (Execution.resolvent (programme Subtype.val) selected .closed κ)
        (fineFlow D).clause) ∧
    Linear (fineFlow D).left ∧ Linear (fineFlow D).right ∧
      Profile (fineFlow D).left (fineFlow D).right ∧ flowRank (fineFlow D) = 2^D :=
  ⟨scanner_one_class D,fun δ h => ⟨accepted_path D δ h,accepted_rigid D δ h⟩,
    class_resolvent_variant D,(fineFlow_balanced D).1,(fineFlow_balanced D).2.1,
    (fineFlow_balanced D).2.2.1,fineFlow_rank D⟩

end ResourceScanner
end TranscendentalSyntax
