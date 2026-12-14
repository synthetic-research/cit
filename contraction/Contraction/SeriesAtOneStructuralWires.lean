import Contraction.SeriesAtOneWireClass

/-!
# Structural wire programmes

Structural maps are sign-preserving bijections of the actual finite
port sets. Their wires carry the original variable, with coefficient
one. This module does not yet assert that these maps compose as
bijections or that they form categorical isomorphisms.
-/

namespace Contraction
open TranscendentalSyntax
open scoped ENNReal

namespace SeriesAtOne

universe v
variable {B : Type v}

/-- A bijection of finite signed ports, with no action on term symbols. -/
structure PortIso (X Y : SignedInterface B) where
  equiv : {b // b ∈ X.ports} ≃ {b // b ∈ Y.ports}
  sign_eq : ∀ b, Y.sign (equiv b) = X.sign b

namespace PortIso

variable {X Y Z : SignedInterface B}

def refl (X : SignedInterface B) : PortIso X X :=
  ⟨Equiv.refl _, fun _ => rfl⟩

def symm (e : PortIso X Y) : PortIso Y X :=
  ⟨e.equiv.symm, fun b => by
    have h := e.sign_eq (e.equiv.symm b)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm⟩

def trans (e : PortIso X Y) (f : PortIso Y Z) : PortIso X Z :=
  ⟨e.equiv.trans f.equiv, fun b =>
    (f.sign_eq (e.equiv b)).trans (e.sign_eq b)⟩

/-- One wire per source port, targeting the corresponding port of Y. -/
def clause (e : PortIso X Y) (i j : ℕ) (b : {b // b ∈ X.ports}) :
    Clause (ℕ × B) :=
  [.literal ⟨(X.sign b).flip, (i, b.1), .var 0⟩,
   .literal ⟨X.sign b, (j, (e.equiv b).1), .var 0⟩]

noncomputable def series (e : PortIso X Y) (i j : ℕ) : SeriesAtOne (ℕ × B) :=
  present (e.clause i j) (fun _ => 1)

theorem clause_bound (e : PortIso X Y) (i j : ℕ)
    (b : {b // b ∈ X.ports}) (a : Literal (ℕ × B))
    (ha : Item.literal a ∈ e.clause i j b) :
    SignedInterface.HomBound (X.tagged i) (Y.tagged j) a.symbol a.sign := by
  apply (SignedInterface.tagged_homBound_iff X Y i j a.symbol a.sign).2
  simp only [clause, List.mem_cons, List.not_mem_nil, or_false, Item.literal.injEq] at ha
  rcases ha with rfl | rfl
  · exact Or.inl ⟨rfl, b.2, rfl⟩
  · exact Or.inr ⟨rfl, (e.equiv b).2, e.sign_eq b⟩

theorem series_bound (e : PortIso X Y) (i j : ℕ) :
    SignedSupport (e.series i j) (SignedInterface.HomBound (X.tagged i) (Y.tagged j)) := by
  classical
  intro C hC a ha
  have hb : ∃ b : {b // b ∈ X.ports}, Configuration.mk (e.clause i j b) = C := by
    by_contra hn
    apply hC
    unfold series present
    exact ENNReal.tsum_eq_zero.2 fun b => False.elim (hn ⟨b.1, b.2⟩)
  obtain ⟨b, hb⟩ := hb
  have hv := configuration_eq_iff_clauseVariant.1 ((mk_representative C).trans hb.symm)
  obtain ⟨d, hd, hs, ht⟩ := instanceOf_signed_symbol hv.1 ha
  have h := e.clause_bound i j b d hd
  rw [hs, ht] at h
  exact h

noncomputable def program (e : PortIso X Y) (i j : ℕ) :
    SignedInterface.Program (X.tagged i) (Y.tagged j) :=
  ⟨e.series i j, e.series_bound i j⟩

noncomputable def arrow (e : PortIso X Y) : Tagged.Arrow X Y :=
  e.program 0 1

theorem refl_arrow (X : SignedInterface B) :
    (refl X).arrow = Tagged.identity X := rfl

theorem clause_tag (e : PortIso X Y) (i j : ℕ) (p : Equiv.Perm ℕ)
    (b : {b // b ∈ X.ports}) :
    portClause (Tagged.tagPerm p) (e.clause i j b) =
      e.clause (p i) (p j) b := rfl

theorem series_tag (e : PortIso X Y) (i j : ℕ) (p : Equiv.Perm ℕ) :
    portSeries (Tagged.tagPerm p) (e.series i j) = e.series (p i) (p j) := by
  unfold series
  rw [← present_port]
  have he : portClause (Tagged.tagPerm p) ∘ e.clause i j =
      e.clause (p i) (p j) := funext (e.clause_tag i j p)
  rw [he]

/-- Realize a structural bijection by relabelling only the output
heads of an ordinary identity wire family. The ambient permutation
fixes every symbol outside the union of the old and new output
interfaces, so it also fixes the entire input tag. -/
theorem series_eq_transport (e : PortIso X Y) (i j : ℕ) (hij : i ≠ j) :
    ∃ p : Equiv.Perm (ℕ × B),
      (∀ b : {b // b ∈ X.ports}, p (j,b.1) = (j,(e.equiv b).1)) ∧
      (∀ (n : ℕ) (b : B), n ≠ j → p (n,b) = (n,b)) ∧
      e.series i j = portSeries p (Tagged.wireSeries X i j) := by
  classical
  let S := (X.tagged j).ports
  let V := S ∪ (Y.tagged j).ports
  let f : ℕ × B → ℕ × B := fun s =>
    if h : s.2 ∈ X.ports then (j,(e.equiv ⟨s.2,h⟩).1) else s
  have hfV : ∀ s ∈ S, f s ∈ V := by
    intro s hs
    have hm := (SignedInterface.mem_tagged_ports X j s).1 hs
    have he : f s = (j,(e.equiv ⟨s.2,hm.2⟩).1) := by simp [f, hm.2]
    rw [he]
    exact Finset.mem_union.2 (Or.inr ((SignedInterface.mem_tagged_ports Y j _).2
      ⟨rfl,(e.equiv ⟨s.2,hm.2⟩).2⟩))
  have hf : Set.InjOn f S := by
    intro s hs t ht h
    have hm := (SignedInterface.mem_tagged_ports X j s).1 hs
    have hn := (SignedInterface.mem_tagged_ports X j t).1 ht
    have he : (j,(e.equiv ⟨s.2,hm.2⟩).1) =
        (j,(e.equiv ⟨t.2,hn.2⟩).1) := by simpa [f, hm.2, hn.2] using h
    have hval := congrArg (fun x : ℕ × B => x.2) he
    have hsub := e.equiv.injective (Subtype.ext hval)
    exact Prod.ext (hm.1.trans hn.1.symm) (congrArg Subtype.val hsub)
  obtain ⟨p,hp,hfix⟩ := exists_portPerm_extend
    (S := S) (V := V) (f := f) Finset.subset_union_left hfV hf
  have hout (b : {b // b ∈ X.ports}) : p (j,b.1) = (j,(e.equiv b).1) := by
    rw [hp _ ((SignedInterface.mem_tagged_ports X j _).2 ⟨rfl,b.2⟩)]
    simp [f,b.2]
  have hother (n : ℕ) (b : B) (hn : n ≠ j) : p (n,b) = (n,b) := by
    apply hfix
    intro h
    rcases Finset.mem_union.1 h with hx | hy
    · exact hn ((SignedInterface.mem_tagged_ports X j _).1 hx).1
    · exact hn ((SignedInterface.mem_tagged_ports Y j _).1 hy).1
  have hin (b : B) : p (i,b) = (i,b) := hother i b hij
  refine ⟨p,hout,hother,?_⟩
  unfold series Tagged.wireSeries
  rw [← present_port]
  have hcl : portClause p ∘ Tagged.wireClause X i j = e.clause i j := by
    funext b
    simp only [Function.comp_apply, Tagged.wireClause, clause, portClause,
      List.map_cons, List.map_nil, portItem, portLiteral, hin, hout]
  rw [hcl]


/-- Postcomposition with a structural wire is ordinary identity
execution followed by a relabelling on the surviving output tag.
This holds for arbitrary typed series, not just wire programmes. -/
theorem execute_right [DecidableEq B] (e : PortIso Y Z)
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (F : SignedInterface.Program (X.tagged i) (Y.tagged j)) :
    ∃ p : Equiv.Perm (ℕ × B),
      (∀ b : {b // b ∈ Y.ports}, p (k,b.1) = (k,(e.equiv b).1)) ∧
      (∀ (n : ℕ) (b : B), n ≠ k → p (n,b) = (n,b)) ∧
      execute (F.1 + e.series j k) (fun s => s ∈ (Y.tagged j).ports) =
        portSeries p (portSeries (Tagged.tagPerm (Equiv.swap j k)) F.1) := by
  obtain ⟨p,hout,hfix,he⟩ := e.series_eq_transport j k hjk
  have hF : portSeries p F.1 = F.1 := by
    calc
      _ = portSeries (Equiv.refl _) F.1 := by
        apply portSeries_congr_of_signedSupport p (Equiv.refl _) F.1 _ F.2
        intro s t hs
        rcases (SignedInterface.tagged_homBound_iff X Y i j s t).1 hs with
          ⟨ht,_⟩ | ⟨ht,_⟩
        · exact hfix s.1 s.2 (fun hh => hik (ht.symm.trans hh))
        · exact hfix s.1 s.2 (fun hh => hjk (ht.symm.trans hh))
      _ = _ := portSeries_refl _
  have hcut : (fun s => p.symm s ∈ (Y.tagged j).ports) =
      (fun s => s ∈ (Y.tagged j).ports) := by
    funext s
    apply propext
    constructor
    · intro hs
      have ht := ((SignedInterface.mem_tagged_ports Y j _).1 hs).1
      have hf := hfix (p.symm s).1 (p.symm s).2 (fun hh => hjk (ht.symm.trans hh))
      change p (p.symm s) = p.symm s at hf
      rw [p.apply_symm_apply] at hf
      simpa only [← hf] using hs
    · intro hs
      have ht := ((SignedInterface.mem_tagged_ports Y j _).1 hs).1
      have hf : p s = s := hfix s.1 s.2 (fun hh => hjk (ht.symm.trans hh))
      have heq : p.symm s = s := by
        calc
          p.symm s = p.symm (p s) := congrArg p.symm hf.symm
          _ = s := p.symm_apply_apply s
      rwa [heq]
  refine ⟨p,hout,hfix,?_⟩
  calc
    _ = execute (portSeries p (F.1 + Tagged.wireSeries Y j k))
        (fun s => p.symm s ∈ (Y.tagged j).ports) := by
      rw [portSeries_add, hF, hcut, ← he]
    _ = _ := by
      rw [execute_port, Tagged.execute_wire_input X Y hij hjk hik F]

/-- Structural wires compose by composing their port bijections.
The proof reduces the cut to the already certified ordinary
wire identity, preserving exact extended coefficients. -/
theorem execute_trans [DecidableEq B] (e : PortIso X Y) (f : PortIso Y Z)
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    execute (e.series i j + f.series j k) (fun s => s ∈ (Y.tagged j).ports) =
      (e.trans f).series i k := by
  obtain ⟨p,hout,hfix,h⟩ := f.execute_right hij hjk hik (e.program i j)
  change execute (e.series i j + f.series j k) _ =
    portSeries p (portSeries (Tagged.tagPerm (Equiv.swap j k)) (e.series i j)) at h
  rw [h, e.series_tag, Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left]
  unfold series
  rw [← present_port]
  have he : portClause p ∘ e.clause i k = (e.trans f).clause i k := by
    funext b
    have hi := hfix i b.1 hik
    have hk := hout (e.equiv b)
    simp only [Function.comp_apply, clause, portClause, List.map_cons, List.map_nil,
      portItem, portLiteral, hi, hk]
    rfl
  rw [he]

theorem arrow_trans [DecidableEq B] (e : PortIso X Y) (f : PortIso Y Z) :
    Tagged.compose e.arrow f.arrow = (e.trans f).arrow := by
  apply Subtype.ext
  change portSeries (Tagged.tagPerm Tagged.returnPerm)
    (execute (e.series 0 1 + portSeries (Tagged.tagPerm Tagged.stepPerm) (f.series 0 1))
      (fun s => s ∈ (Y.tagged 1).ports)) = (e.trans f).series 0 1
  rw [f.series_tag, Tagged.stepPerm_zero, Tagged.stepPerm_one,
    e.execute_trans f (by decide) (by decide) (by decide),
    (e.trans f).series_tag, Tagged.returnPerm_zero, Tagged.returnPerm_two]



/-- Proof fields are irrelevant: a structural map is determined
by the underlying map on source ports. -/
theorem ext_equiv (e f : PortIso X Y) (h : ∀ b, e.equiv b = f.equiv b) : e = f := by
  cases e with
  | mk e he =>
    cases f with
    | mk f hf =>
      have hh : e = f := Equiv.ext h
      cases hh
      rfl

theorem trans_symm (e : PortIso X Y) : e.trans e.symm = refl X := by
  apply ext_equiv
  intro b
  exact e.equiv.symm_apply_apply b

theorem symm_trans (e : PortIso X Y) : e.symm.trans e = refl Y := by
  apply ext_equiv
  intro b
  exact e.equiv.apply_symm_apply b

theorem arrow_trans_symm [DecidableEq B] (e : PortIso X Y) :
    Tagged.compose e.arrow e.symm.arrow = Tagged.identity X := by
  rw [arrow_trans, trans_symm, refl_arrow]

theorem arrow_symm_trans [DecidableEq B] (e : PortIso X Y) :
    Tagged.compose e.symm.arrow e.arrow = Tagged.identity Y := by
  rw [arrow_trans, symm_trans, refl_arrow]


end PortIso
end SeriesAtOne
end Contraction
