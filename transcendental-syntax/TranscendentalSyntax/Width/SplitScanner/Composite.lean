import TranscendentalSyntax.Width.SplitScanner.Scalar
import TranscendentalSyntax.Width.SplitScanner.Rank
import TranscendentalSyntax.Width.Scanner.Classes

/-!
# The scanner as a composite

Paper IV, Proposition 3.8 (*The scanner as a composite*, RES-015). Splitting
the hidden symbol `e` of the scanner (`p` here) into `e` and a relabelled
copy `e'` (`q` here, the symbol `Sym.p'`, which occurs in no argument) makes
the scanner a composite. `f_D` (`F D`) consists of the entry and of the flows
down, up and leaf, with their negative literal moved from `e` to `e'`; `g_D`
(`G D`) consists of the wire `[e⁻(y), e'⁺(y)]` and the exit; all have the
weight `1`. With `S = {e, e'}`, the composite `g_D ∘ f_D = (f_D + g_D)_S` is
the execution of the flows of both (`combined D`, indexed by `SplitSource D`)
on `S` (`selected`), under completeness (the closed completion).

* `F_ranks`, `G_ranks`: the flows of `f_D` are balanced, of rank at most `3`,
  and one has rank `3` when `D ≥ 1`; those of `g_D` are balanced of rank
  `1`. So `rk f_D = 3` and `rk g_D = 1`, the rank of a flow being its number
  of distinct variables (`flowRank`).
* The split public word `expand (publicWord D)` is the public word of the
  scanner with a wire before each flow down, up and leaf. Its instances of the
  wire are `5 · 2^D - 4` copies of the wire (`split_word_wires`); its other
  instances are, in order, the `5 · 2^D - 2` flows of the public word with
  their literals split (`split_word_others`).
* Every accepted interaction reads the split public word along an open order
  (`split_accepted_word`), so it is isomorphic to the chain of that word
  (`split_isomorphic`): exactly one class (`split_one_class`). It is a path
  from the entry to the exit (`split_accepted_path`) with no automorphism but
  the identity (`split_rigid`), so the weight of the class is the product of
  the weights of its instances.
* The residual of every accepted interaction is `E_fine`, up to variants
  (`split_resolvent_variant`).
* `split_composite` collects these. The weights in `(0, ∞)` are in the second
  package (`Contraction.QuantitativeZeta.split_scanner_coefficient`).
-/
namespace TranscendentalSyntax
namespace ResourceScanner
namespace Split

open ResourceInteraction ResourceOverlay ResourceClosure FiniteUnification

/-! ## The ranks of `f_D` and `g_D` -/

theorem flowRank_splitFlow (f : Flow Sym) : flowRank (splitFlow f) = flowRank f := by
  simp only [flowRank,split_left,split_right]

theorem split_output (f : Flow Sym) : (splitFlow f).output = f.output := by
  unfold splitFlow
  split <;> rfl

/-- The wire is a balanced flow of rank `1`. -/
theorem wire_balanced :
    Linear wire.left ∧ Linear wire.right ∧ Profile wire.left wire.right ∧ flowRank wire = 1 :=
  ⟨trivial,trivial,fun _ => rfl,rfl⟩

/-- **`rk f_D = 3`** (Paper IV, Proposition 3.8): the flows of `f_D` are
balanced, of rank at most `3`, and for `D ≥ 1` one of them has rank `3`. -/
theorem F_ranks (D : Nat) (hD : 1 ≤ D) :
    (∀ f ∈ F D, Linear f.left ∧ Linear f.right ∧ Profile f.left f.right ∧ flowRank f ≤ 3) ∧
    ∃ f ∈ F D, flowRank f = 3 := by
  obtain ⟨_,hall,hdown,_⟩ := scanner_flows D
  constructor
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨h₁,h₂,h₃,_,h₅,_⟩ := hall g (List.mem_filter.mp hg).1
    rw [split_left,split_right,flowRank_splitFlow]
    exact ⟨h₁,h₂,h₃,h₅⟩
  · have hmem : downL D 0 ∈ source D := by
      simp only [source,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_cons,
        List.not_mem_nil,or_false]
      exact Or.inl ⟨0,by omega,Or.inl rfl⟩
    refine ⟨splitFlow (downL D 0),List.mem_map.mpr ⟨downL D 0,
      List.mem_filter.mpr ⟨hmem,by simp [downL]⟩,rfl⟩,?_⟩
    rw [flowRank_splitFlow]
    exact (hdown 0 (by omega)).1

/-- **`rk g_D = 1`** (Paper IV, Proposition 3.8): the wire and the exit are
balanced flows of rank `1`. -/
theorem G_ranks (D : Nat) :
    ∀ f ∈ G D, Linear f.left ∧ Linear f.right ∧ Profile f.left f.right ∧ flowRank f = 1 := by
  obtain ⟨_,hall,_,_,_,hexit⟩ := scanner_flows D
  intro f hf
  simp only [G,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · exact wire_balanced
  · obtain ⟨h₁,h₂,h₃,_⟩ := hall (exit D) (by simp [source])
    exact ⟨h₁,h₂,h₃,hexit⟩

/-! ## The split public word -/

theorem scanWord_internal (D i h : Nat) :
    ∀ f ∈ scanWord D i h, f.input = .p ∧ f.output = .p := by
  induction h generalizing i with
  | zero =>
    intro f hf
    simp only [scanWord,List.mem_singleton] at hf
    subst hf
    exact ⟨rfl,rfl⟩
  | succ h ih =>
    intro f hf
    simp only [scanWord,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | hf | (rfl | rfl) | hf | rfl
    · exact ⟨rfl,rfl⟩
    · exact ih (i+1) f hf
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ih (i+1) f hf
    · exact ⟨rfl,rfl⟩

theorem expand_append (v w : List (Flow Sym)) : expand (v ++ w) = expand v ++ expand w := by
  induction v with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.cons_append,expand]
    split <;> simp [ih]

theorem expand_internal (w : List (Flow Sym)) (hw : ∀ f ∈ w, f.input = .p ∧ f.output = .p) :
    expand w = w.flatMap fun f => [wire,splitFlow f] := by
  induction w with
  | nil => rfl
  | cons f fs ih =>
    have hf := hw f List.mem_cons_self
    rw [expand,ite_eq_left hf,ih fun g hg => hw g (List.mem_cons_of_mem _ hg),List.flatMap_cons]
    rfl

/-- The split public word: the entry, a wire before each flow of the public
word down, up and leaf, and the exit. -/
theorem expand_public (D : Nat) :
    expand (publicWord D) =
      (entry D :: (scanWord D 0 D).flatMap fun f => [wire,splitFlow f]) ++ [exit D] := by
  rw [publicWord,expand_append,expand_append,expand_internal _ (scanWord_internal D 0 D)]
  simp [expand,entry,exit,splitFlow]

theorem filter_wires (L : List (Flow Sym)) (hL : ∀ f ∈ L, f.output = .p) :
    (L.flatMap fun f => [wire,splitFlow f]).filter (fun g => decide (g.output = q)) =
      List.replicate L.length wire := by
  induction L with
  | nil => rfl
  | cons f fs ih =>
    have hf := hL f List.mem_cons_self
    rw [List.flatMap_cons,List.filter_append,ih fun g hg => hL g (List.mem_cons_of_mem _ hg)]
    simp [wire,q,split_output,hf,List.replicate_succ]

theorem filter_others (L : List (Flow Sym)) (hL : ∀ f ∈ L, f.output = .p) :
    (L.flatMap fun f => [wire,splitFlow f]).filter (fun g => !decide (g.output = q)) =
      L.map splitFlow := by
  induction L with
  | nil => rfl
  | cons f fs ih =>
    have hf := hL f List.mem_cons_self
    rw [List.flatMap_cons,List.filter_append,ih fun g hg => hL g (List.mem_cons_of_mem _ hg)]
    simp [wire,q,split_output,hf]

/-- **The instances of the wire** in the split public word are `5 · 2^D - 4`
copies of the wire. -/
theorem split_word_wires (D : Nat) :
    (expand (publicWord D)).filter (fun g => decide (g.output = q)) =
      List.replicate (5*2^D-4) wire := by
  have hint := scanWord_internal D 0 D
  have hl := scanWord_length D 0 D
  rw [expand_public,List.filter_append,List.filter_cons,
    filter_wires _ fun f hf => (hint f hf).2]
  simp [entry,exit,q]
  omega

/-- **The other instances** of the split public word are, in order, the
flows of the public word with their literals split; there are
`5 · 2^D - 2` of them (`public_length`), and none is the wire. -/
theorem split_word_others (D : Nat) :
    (expand (publicWord D)).filter (fun g => !decide (g.output = q)) =
      (publicWord D).map splitFlow := by
  have hint := scanWord_internal D 0 D
  rw [expand_public,List.filter_append,List.filter_cons,
    filter_others _ fun f hf => (hint f hf).2]
  simp [publicWord,entry,exit,q,splitFlow]

theorem split_others_not_wire (D : Nat) : ∀ g ∈ (publicWord D).map splitFlow, g ≠ wire := by
  intro g hg he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  have ho := congrArg Flow.output he
  rw [split_output] at ho
  rcases source_output_cases D f (public_mem D f hf) with hb | hp
  · rw [hb] at ho
    cases ho
  · rw [hp] at ho
    cases ho

theorem length_wired (L : List (Flow Sym)) :
    (L.flatMap fun f => [wire,splitFlow f]).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp only [List.length_cons,List.length_nil]
    omega

theorem split_word_length (D : Nat) : (expand (publicWord D)).length + 6 = 10*2^D := by
  have hl := scanWord_length D 0 D
  rw [expand_public,List.length_append,List.length_cons,length_wired,List.length_singleton]
  omega

theorem split_word_first (D : Nat) : (expand (publicWord D))[0]? = some (entry D) := by
  rw [expand_public]
  rfl

theorem split_word_last (D : Nat) :
    (expand (publicWord D))[(expand (publicWord D)).length-1]? = some (exit D) := by
  rw [expand_public,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  exact List.getElem?_concat_length

/-! ## One class -/

theorem split_word_mem (D : Nat) : ∀ f ∈ expand (publicWord D), f ∈ combined D :=
  fun f hf => expand_mem D _ (public_mem D) f hf

/-- The chain of the split public word. -/
def splitInteraction (D : Nat) : Interaction (SplitSource D) :=
  chain (splitIndices D (expand (publicWord D)) (split_word_mem D))

theorem splitInteraction_accepted (D : Nat) :
    (splitInteraction D).Accepted (programme Subtype.val) selected .closed := by
  have he := splitIndices_map D (expand (publicWord D)) (split_word_mem D)
  have hrun : PortRun ((splitIndices D (expand (publicWord D)) (split_word_mem D)).map
      Subtype.val) .a (record D 0 .enter (fullTree D 0) (.symbol .stop)) .b
      (record D 0 .done (fullTree D 0) (.symbol .stop)) := by
    rw [he]
    exact expand_run _ _ _ _ _ (original_public_portRun D _ _ (public_symbolic D))
  exact chain_run_accepted _ _ _ hrun
    (fun i _ => (combined_ports D i.val i.property).1)
    (fun i _ => (combined_ports D i.val i.property).2)

/-- The instances of the chain of the split public word are, in order, the
flows of the split public word. -/
theorem splitInteraction_instances (D : Nat) :
    (splitInteraction D).instances.map Subtype.val = expand (publicWord D) :=
  splitIndices_map D (expand (publicWord D)) (split_word_mem D)

/-- Every accepted interaction of the split scanner has an open order of its
instances, along which it reads the split public word. -/
theorem split_accepted_word (D : Nat) (δ : Interaction (SplitSource D))
    (ha : δ.Accepted (programme Subtype.val) selected .closed) :
    ∃ d x, Order δ d x ∧ ¬ Edge δ (x d) (x 0) ∧
      wordFrom (fun j => flowAt Subtype.val δ (entry D) (x j)) 0 d = expand (publicWord D) := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  have hc := no_closed_cycle ho ha
  obtain ⟨ρ,hρ⟩ := ha.solvable
  exact ⟨d,x,ho,hc,split_open_word_exact ho ha hc ρ hρ⟩

/-- **Every accepted interaction of the split scanner is isomorphic to the
chain of the split public word.** -/
theorem split_isomorphic (D : Nat) (δ : Interaction (SplitSource D))
    (ha : δ.Accepted (programme Subtype.val) selected .closed) :
    Interaction.Isomorphic (splitInteraction D) δ := by
  obtain ⟨d,x,ho,hc,hw⟩ := split_accepted_word D δ ha
  have key : ∀ is : List (SplitSource D), is.map Subtype.val = expand (publicWord D) →
      Interaction.Isomorphic (chain is) δ := by
    intro is hmap
    have hlen : is.length = d+1 := by
      have h := congrArg List.length hmap
      rw [List.length_map] at h
      rw [h,← hw,wordFrom_length]
    apply chain_isomorphic ho ha.admissible hc is hlen
    intro i hi
    have hb := ho.1.1 i hi
    have hpi : i < is.length := by omega
    rw [List.getElem?_eq_getElem hb,List.getElem?_eq_getElem hpi]
    congr 1
    apply Subtype.ext
    have hm := congrArg (fun L : List (Flow Sym) => L[i]?) hmap
    rw [List.getElem?_map,List.getElem?_eq_getElem hpi,← hw,
      wordFrom_getElem _ 0 d i hi,Nat.zero_add,Option.map_some] at hm
    rw [Option.some.inj hm,flowAt_eq _ hb]
  exact key _ (splitIndices_map D (expand (publicWord D)) (split_word_mem D))

/-- **Exactly one class** (Paper IV, Proposition 3.8): executed on
`S = {e, e'}`, under completeness, `f_D + g_D` has exactly one class of
accepted interactions, the class of the chain of the split public word. -/
theorem split_one_class (D : Nat) :
    Execution.OneClass (programme (Subtype.val : SplitSource D → Flow Sym)) selected .closed :=
  ⟨splitInteraction D,splitInteraction_accepted D,fun δ h => split_isomorphic D δ h⟩

/-- **The class is a path from the entry to the exit** (Paper IV,
Proposition 3.8): every accepted interaction has an open order along which it
reads the split public word, from the entry to the exit, and it has
`10 · 2^D - 6` instances. -/
theorem split_accepted_path (D : Nat) (δ : Interaction (SplitSource D))
    (ha : δ.Accepted (programme Subtype.val) selected .closed) :
    ∃ d x, Order δ d x ∧ ¬ Edge δ (x d) (x 0) ∧
      wordFrom (fun j => flowAt Subtype.val δ (entry D) (x j)) 0 d = expand (publicWord D) ∧
      flowAt Subtype.val δ (entry D) (x 0) = entry D ∧
      flowAt Subtype.val δ (entry D) (x d) = exit D ∧
      δ.instances.length + 6 = 10*2^D := by
  obtain ⟨d,x,ho,hc,hw⟩ := split_accepted_word D δ ha
  have hlen : (expand (publicWord D)).length = d+1 := by
    rw [← hw,wordFrom_length]
  have h₀ := wordFrom_getElem (fun j => flowAt Subtype.val δ (entry D) (x j)) 0 d 0
    (Nat.zero_le _)
  have hd := wordFrom_getElem (fun j => flowAt Subtype.val δ (entry D) (x j)) 0 d d
    (Nat.le_refl _)
  rw [hw,split_word_first] at h₀
  rw [hw,show d = (expand (publicWord D)).length-1 by omega,split_word_last] at hd
  obtain ⟨e⟩ := split_isomorphic D δ ha
  have hn := e.instances_length_eq
  have hi : (splitInteraction D).instances.length = (expand (publicWord D)).length := by
    have h := congrArg List.length (splitIndices_map D (expand (publicWord D)) (split_word_mem D))
    rw [List.length_map] at h
    exact h
  have hL := split_word_length D
  refine ⟨d,x,ho,hc,hw,(Option.some.inj h₀).symm,?_,by omega⟩
  have hd' := (Option.some.inj hd).symm
  rw [show (expand (publicWord D)).length-1 = d by omega] at hd'
  simpa only [Nat.zero_add] using hd'

/-- **No automorphism but the identity**: every isomorphism of an accepted
interaction of the split scanner with itself fixes every instance; so the
weight of the class is the product of the weights of its instances. -/
theorem split_rigid (D : Nat) (δ : Interaction (SplitSource D))
    (ha : δ.Accepted (programme Subtype.val) selected .closed)
    (e : Interaction.Iso δ δ) : ∀ n < δ.instances.length, e.toFun n = n := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  exact ordered_rigid ho ha.admissible (no_closed_cycle ho ha) e

/-! ## The residual -/

/-- **The residual is `E_fine`** (Paper IV, Proposition 3.8): the resolvent
of every accepted interaction of the split scanner is a variant of
`E_fine`. The principal values of the endpoints are the entry and exit
records of a full tree (`split_open_run`, `public_exact`), an instance of
the templates (`fullTree_instance`); conversely the symbolic run of the
public word (`public_symbolic`) solves the chain, so its resolvent is an
instance of `E_fine`, and every accepted interaction is isomorphic to it. -/
theorem split_resolvent_variant (D : Nat) (δ : Interaction (SplitSource D))
    (ha : δ.Accepted (programme Subtype.val) selected .closed) :
    Clause.Variant (δ.resolvent (programme Subtype.val)) (fineFlow D).clause := by
  obtain ⟨d,x,ho⟩ := order_exists ha.admissible
  have hc := no_closed_cycle ho ha
  obtain ⟨μ,hμ⟩ := Interaction.solvable_iff_unifier.mp ha.solvable
  have hm := Interaction.unifier_principal hμ
  have hr := split_open_run ho ha hc μ hm.1
  obtain ⟨F,hF,hx,hy⟩ := (public_exact D _ _).mp hr
  obtain ⟨σ,hσ⟩ := fullTree_instance D 0 F hF
  have hp := split_resolventWith_pair ho ha hc μ
  have hforward : Clause.InstanceOf (fineFlow D).clause (δ.resolvent (programme Subtype.val)) := by
    refine ⟨σ,?_⟩
    change δ.unifier (programme Subtype.val) = some μ at hμ
    rw [Interaction.resolvent,hμ,Option.getD_some]
    have hleft : (template D .enter).subst σ = (leftArg Subtype.val δ (x 0)).subst μ := by
      rw [template,subst_record,hσ,Term.subst_symbol]
      exact hx.symm
    have hright : (template D .done).subst σ = (rightArg Subtype.val δ (x d)).subst μ := by
      rw [template,subst_record,hσ,Term.subst_symbol]
      exact hy.symm
    simpa only [fineFlow,Flow.clause,GroundProbe.flowClause,Clause.subst,List.map_cons,
      List.map_nil,Item.subst,Literal.subst,hleft,hright] using hp.symm
  obtain ⟨γ,e,y,ν,hg,hb,hd,hn,hleft,hright⟩ := split_word_witness D _ _ (public_symbolic D)
  obtain ⟨τ,hτ⟩ := Interaction.solvable_iff_unifier.mp hb.solvable
  have ht := Interaction.unifier_principal hτ
  have hfactor := Interaction.resolventWith_instanceOf ht hn
  have hpair := split_resolventWith_pair hg hb hd ν
  rw [hleft,hright] at hpair
  have hγ : Clause.InstanceOf (γ.resolvent (programme Subtype.val)) (fineFlow D).clause := by
    change γ.unifier (programme Subtype.val) = some τ at hτ
    rw [Interaction.resolvent,hτ,Option.getD_some]
    exact hfactor.trans (Clause.InstanceOf.of_perm hpair)
  obtain ⟨iso⟩ := (split_isomorphic D δ ha).symm.trans (split_isomorphic D γ hb)
  exact ⟨(iso.resolvent_variant (programme Subtype.val)).1.trans hγ,hforward⟩

/-- The residual of every class of the execution of `f_D + g_D` on `S` is
`E_fine`, up to variants. -/
theorem split_class_resolvent_variant (D : Nat)
    (κ : Execution (programme (Subtype.val : SplitSource D → Flow Sym)) selected .closed) :
    Clause.Variant (Execution.resolvent (programme Subtype.val) selected .closed κ)
      (fineFlow D).clause :=
  split_resolvent_variant D _ (Execution.rep_accepted _ selected .closed κ)

/-- **Proposition 3.8 of Paper IV** (*The scanner as a composite*, RES-015),
for `D ≥ 1`, with all weights `1`.
* `rk f_D = 3`: the flows of `f_D` are balanced, of rank at most `3`, one of
  rank `3`; `rk g_D = 1`: the flows of `g_D` are balanced of rank `1`.
* `g_D ∘ f_D = (f_D + g_D)_S` has exactly one class of accepted interactions.
* Each accepted interaction is a path, along an open order, through the split
  public word, from the entry to the exit, and has no automorphism but the
  identity, so that the weight of the class is `1`.
* The split public word has `5 · 2^D - 4` instances of the wire, and its
  other instances are the `5 · 2^D - 2` flows of the public word with their
  literals split, none of which is the wire.
* The residual of the class is `E_fine`, up to variants. -/
theorem split_composite (D : Nat) (hD : 1 ≤ D) :
    ((∀ f ∈ F D, Linear f.left ∧ Linear f.right ∧ Profile f.left f.right ∧ flowRank f ≤ 3) ∧
      ∃ f ∈ F D, flowRank f = 3) ∧
    (∀ f ∈ G D, Linear f.left ∧ Linear f.right ∧ Profile f.left f.right ∧ flowRank f = 1) ∧
    Execution.OneClass (programme (Subtype.val : SplitSource D → Flow Sym)) selected .closed ∧
    (∀ δ : Interaction (SplitSource D), δ.Accepted (programme Subtype.val) selected .closed →
      (∃ d x, Order δ d x ∧ ¬ Edge δ (x d) (x 0) ∧
        wordFrom (fun j => flowAt Subtype.val δ (entry D) (x j)) 0 d = expand (publicWord D) ∧
        flowAt Subtype.val δ (entry D) (x 0) = entry D ∧
        flowAt Subtype.val δ (entry D) (x d) = exit D ∧
        δ.instances.length + 6 = 10*2^D) ∧
      ∀ e : Interaction.Iso δ δ, ∀ n < δ.instances.length, e.toFun n = n) ∧
    (expand (publicWord D)).filter (fun g => decide (g.output = q)) =
      List.replicate (5*2^D-4) wire ∧
    (expand (publicWord D)).filter (fun g => !decide (g.output = q)) =
      (publicWord D).map splitFlow ∧
    ((publicWord D).map splitFlow).length + 2 = 5*2^D ∧
    (∀ g ∈ (publicWord D).map splitFlow, g ≠ wire) ∧
    (∀ κ : Execution (programme (Subtype.val : SplitSource D → Flow Sym)) selected .closed,
      Clause.Variant (Execution.resolvent (programme Subtype.val) selected .closed κ)
        (fineFlow D).clause) := by
  refine ⟨F_ranks D hD,G_ranks D,split_one_class D,fun δ ha => ⟨split_accepted_path D δ ha,
    split_rigid D δ ha⟩,split_word_wires D,split_word_others D,?_,split_others_not_wire D,
    split_class_resolvent_variant D⟩
  rw [List.length_map]
  exact public_length D

end Split
end ResourceScanner
end TranscendentalSyntax
