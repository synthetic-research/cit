import TranscendentalSyntaxMathlib.Lists.ModuloTheories.Pins

/-!
# The pin identity

Paper II (Algebra) at main c21fa109, the proof of Theorem 3.42 (*The indicator rule*, ALG-192) by
one identity under (C3), (C4) and (H1), for a linear contraction system `K` with the types,
configurations, transports and products of ranked lists modulo `E`
(`LinearContractionSystem.OnRankedLists`). For a ranked list `C` with a matching
`N`, a finite set `V` of variables and a ground substitution `η` on `V`, let `C⁺` be `C` followed
by the half-pins `f^+(x)` at new positions `r x`, and pin each `x ∈ V` by `f^-(xη)` at a further
new position `r' x`. Then

  `[Cη]/N = Σ_D (C⁺/N)(D) (D [pins])/Q`,

for the pairs `Q` of the pins and the half-pins (`contract_inst_eq_sum`).

* `exists_injective_notMem`, `PinPlaces` and `exists_pinPlaces`: places for the half-pins and the
  pins, with infinitely many positions.
* `RankedList.literals`, `RankedList.halfPins` and `RankedList.pins`: the literals `f^s(g x)` at
  the positions `r x`, for `x ∈ V`; `pinPairs`: the pairs of the pins and the half-pins, a matching
  of a list that holds them (`OnRankedLists.isMatching_pinPairs`).
* `contract_sdiff_halfPins`: Lemma A.13(1) (ALG-203), once for each half-pin of a set.
* `contract_of_groundPairs`: Lemma A.12 (ALG-199), once for each pair, by (C4): along a matching of
  pairs of literals with ground arguments, a list contracts to the list of its other positions if
  the arguments of each pair are equal modulo `E`, and to `0` otherwise.
* `contract_pinPairs`: the pins against the half-pins of variables put `xη` for each `x ∈ V`, by
  (H1), once for each pair.
* `contract_inst_eq_sum`: the identity. Contracting the pins first gives `[Cη]`, and then
  `[Cη]/N`; contracting `N` first gives `(C⁺/N) [pins]`, by (C3), and then the right side. By (C4)
  the two orders agree.

Paper II takes new symbols for the half-pins and the pins. Here new positions tell them apart: they
all take one symbol `f`, any symbol, and places for them exist when there are infinitely many
positions (`exists_pinPlaces`).

Theorem 3.42(1) and (2) come from this identity at each ground substitution, with the half-pins of
all the variables at once (`GroundMatching.lean`, `IndicatorRule.lean`). Paper II proves (1)
instead by induction on the number of variables, one half-pin at a time, through Lemma A.13(2).

Uses, from the core: from `Interactions/Sign.lean`, `Sign` with `pos`, `neg` and `flip`; from
`Sources/RankedTerms.lean`, `RankedTerm` with `var`, `subst` with `subst_var`, and
`RespectsArity`. From this package: from `ContractionSystems/ContractionSystem.lean`,
`LinearContractionSystem` with `positions`, `typ`, `mul`, `contract`, `IsMatching` with
`IsMatching.subset`, `Local` and `Staged`, and `pairSupport` with `mem_pairSupport`; from
`EquationalTheories/Terms.lean`, `vars`, `subst_congr`, `subst_subst` and `subst_var_self`; from
`EquationalTheories/Theories.lean`, `EquationalTheory`, and `Eqv` with `Eqv.refl` and `Eqv.symm`;
from `EquationalTheories/Substitutions.lean`, `RankedSubst` with `respectsArity`, and
`EquationalTheory.Ground` and `EquationalTheory.rep` with `rep_of_not_mem` and `vars_rep`; from
`EquationalTheories/Elimination.lean`, `RankedSubst.single` with `single_apply_self` and
`single_apply_of_ne`, and `EquationalTheory.rep_restrict`; from `RankedLists.lean`, `RankedItem`
with `head` and `arg`, and `RankedList` with `positions`, `item`, `vars` with `mem_vars`, `subst`
with `positions_subst`, `sdiff` with `positions_sdiff`, `glue` with `positions_glue`,
`item_glue_of_mem` and `item_glue_of_not_mem`, `Apart`, and `Ranked` with `Ranked.subst`,
`Ranked.sdiff` and `Ranked.glue`; from `Configurations.lean`, `RankedConfiguration` with `ind`,
`mk`, `mk_eq_mk_of_eqOn`, `mk_mul_mk_of_apart`, `positions_mk`, `typ_mk_of_mem`, `sdiff`, and
`inst` with `positions_inst` and `typ_inst`; from `Unifiers.lean`, in `LinearContractionSystem`,
`OnRankedLists` with `OnRankedLists.positions_eq`, `OnRankedLists.typ_eq`, `OnRankedLists.mul_eq`
and `OnRankedLists.isPair`, `ContractsByUnifiers`, `EliminatesRanked` and `DeletesRanked`; from
`Pins.lean`, `subst_of_vars_eq_empty`, and, in `LinearContractionSystem`, `IsMatching.mono`,
`contract_pin` and `contract_sdiff_halfPin`.

From Mathlib, the main notions only: `Infinite`, `Function.invFun`, `Sym2`, `Finset.induction_on`,
`Finsupp.mapDomain` and `Finsupp.sum_mapDomain_index`.
-/

namespace Contraction

open TranscendentalSyntax TranscendentalSyntax.RankedTerm RankedConfiguration

universe u v

variable {k : Type*} [Field k] {Symbol : Type u} {ar : Symbol → ℕ}
  {E : EquationalTheory Symbol ar} {Pos : Type v}

/-! ## Places for half-pins and pins -/

/-- With infinitely many positions, an injective map of the variables to positions outside a
finite set. -/
theorem exists_injective_notMem [Infinite Pos] (S : Finset Pos) :
    ∃ r : ℕ → Pos, Function.Injective r ∧ ∀ x, r x ∉ S := by
  let e := Set.Infinite.natEmbedding _ S.finite_toSet.infinite_compl
  exact ⟨fun x => e x, fun x y h => e.injective (Subtype.ext h), fun x => (e x).2⟩

/-- Places for half-pins and pins on the variables of `V`, outside a finite set `S` of positions:
injective maps `r` and `r'` from the variables to positions, which take `V` outside `S` and to
disjoint sets. -/
structure PinPlaces (S : Finset Pos) (V : Finset ℕ) (r r' : ℕ → Pos) : Prop where
  /-- The places of the half-pins are distinct. -/
  injective_left : Function.Injective r
  /-- The places of the pins are distinct. -/
  injective_right : Function.Injective r'
  /-- The half-pins lie outside `S`. -/
  left_notMem : ∀ x ∈ V, r x ∉ S
  /-- The pins lie outside `S`. -/
  right_notMem : ∀ x ∈ V, r' x ∉ S
  /-- No half-pin and pin share a place. -/
  left_ne_right : ∀ x ∈ V, ∀ y ∈ V, r x ≠ r' y

/-- With infinitely many positions, places for half-pins at given places have places for pins. -/
theorem exists_pinPlaces [Infinite Pos] (S : Finset Pos) (V : Finset ℕ)
    {r : ℕ → Pos} (hr : Function.Injective r) (hrS : ∀ x ∈ V, r x ∉ S) :
    ∃ r' : ℕ → Pos, PinPlaces S V r r' := by
  classical
  obtain ⟨r', hr', hr'S⟩ := exists_injective_notMem (S ∪ V.image r)
  exact ⟨r', ⟨hr, hr', hrS, fun x _ h => hr'S x (Finset.mem_union_left _ h),
    fun x hx y _ h => hr'S y (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem r hx))⟩⟩

/-! ## Half-pins and pins -/

namespace RankedList

variable [DecidableEq Pos]

/-- The literals `f^s(g x)` at the positions `r x`, for the variables `x ∈ V`. -/
noncomputable def literals (s : Sign) (f : Symbol) (r : ℕ → Pos) (V : Finset ℕ)
    (g : ℕ → RankedTerm Symbol) : RankedList Symbol Pos :=
  ⟨V.image r, fun o => ⟨some (s, f), g (Function.invFun r o)⟩⟩

/-- The half-pins `f^+(x)` at the positions `r x`, for the variables `x ∈ V`. -/
noncomputable abbrev halfPins (f : Symbol) (r : ℕ → Pos) (V : Finset ℕ) : RankedList Symbol Pos :=
  literals .pos f r V .var

/-- The pins `f^-(g x)` at the positions `r' x`, for the variables `x ∈ V`. -/
noncomputable abbrev pins (f : Symbol) (r' : ℕ → Pos) (V : Finset ℕ)
    (g : ℕ → RankedTerm Symbol) : RankedList Symbol Pos :=
  literals .neg f r' V g

/-- The positions of the literals are the places `r x`, for `x ∈ V`. -/
@[simp] theorem positions_literals (s : Sign) (f : Symbol) (r : ℕ → Pos) (V : Finset ℕ)
    (g : ℕ → RankedTerm Symbol) : (literals s f r V g).positions = V.image r :=
  rfl

/-- At the place `r x`, for injective places `r`, the literal is `f^s(g x)`. -/
theorem item_literals {r : ℕ → Pos} (hr : Function.Injective r) (s : Sign) (f : Symbol)
    (V : Finset ℕ) (g : ℕ → RankedTerm Symbol) (x : ℕ) :
    (literals s f r V g).item (r x) = ⟨some (s, f), g x⟩ := by
  simp only [literals, Function.leftInverse_invFun hr x]

/-- Literals whose arguments respect the arities make a ranked list. -/
theorem ranked_literals (s : Sign) (f : Symbol) (r : ℕ → Pos) (V : Finset ℕ)
    {g : ℕ → RankedTerm Symbol} (hg : ∀ x, RespectsArity ar (g x)) :
    (literals s f r V g).Ranked ar :=
  fun _ _ => hg _

/-- The variables of literals: those of their arguments. -/
theorem mem_vars_literals {r : ℕ → Pos} (hr : Function.Injective r) {s : Sign} {f : Symbol}
    {V : Finset ℕ} {g : ℕ → RankedTerm Symbol} {z : ℕ} :
    z ∈ (literals s f r V g).vars ↔ ∃ x ∈ V, z ∈ RankedTerm.vars (g x) := by
  simp only [mem_vars, positions_literals, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    rw [item_literals hr] at hz
    exact ⟨x, hx, hz⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨r x, ⟨x, hx, rfl⟩, by rw [item_literals hr]; exact hz⟩

/-- The variables of the half-pins on `V` are those of `V`. -/
theorem vars_halfPins {r : ℕ → Pos} (hr : Function.Injective r) (f : Symbol) (V : Finset ℕ) :
    (halfPins f r V).vars = V := by
  ext z
  rw [mem_vars_literals hr]
  simp

/-- Pins with ground arguments have no variable. -/
theorem vars_pins {r' : ℕ → Pos} (hr' : Function.Injective r') (f : Symbol) (V : Finset ℕ)
    {g : ℕ → RankedTerm Symbol} (hg : ∀ x ∈ V, RankedTerm.vars (g x) = ∅) :
    (pins f r' V g).vars = ∅ := by
  ext z
  rw [mem_vars_literals hr']
  simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
  intro x hx hz
  rw [hg x hx] at hz
  exact Finset.notMem_empty z hz

end RankedList

/-- The pairs of the pins at `r' x` and the half-pins at `r x`, for the variables `x ∈ V`. -/
def pinPairs [DecidableEq Pos] (r r' : ℕ → Pos) (V : Finset ℕ) : Finset (Sym2 Pos) :=
  V.image fun x => s(r' x, r x)

/-! ## Matchings -/

namespace LinearContractionSystem

section Matchings

variable {Sym Ty Conf : Type*} [DecidableEq Pos] [MulAction (Equiv.Perm Pos) Conf]
  {K : LinearContractionSystem k Sym Ty Pos Conf}

/-- Two matchings whose pairs are disjoint make one matching. -/
theorem IsMatching.union {C : Conf} {N N' : Finset (Sym2 Pos)} (h : K.IsMatching C N)
    (h' : K.IsMatching C N') (hd : ∀ P ∈ N, ∀ Q ∈ N', Disjoint P.toFinset Q.toFinset) :
    K.IsMatching C (N ∪ N') := by
  refine ⟨fun P hP => ?_, fun P hP Q hQ hne => ?_⟩
  · rcases Finset.mem_union.1 hP with hP | hP
    · exact h.1 P hP
    · exact h'.1 P hP
  · rcases Finset.mem_union.1 hP with hP | hP <;> rcases Finset.mem_union.1 hQ with hQ | hQ
    · exact h.2 P hP Q hQ hne
    · exact hd P hP Q hQ
    · exact (hd Q hQ P hP).symm
    · exact h'.2 P hP Q hQ hne

/-- Two sets of pairs whose pairs are disjoint have no pair in common. -/
theorem disjoint_of_forall_disjoint {N N' : Finset (Sym2 Pos)}
    (hd : ∀ P ∈ N, ∀ Q ∈ N', Disjoint P.toFinset Q.toFinset) : Disjoint N N' := by
  refine Finset.disjoint_left.2 fun P hP hP' => ?_
  induction P using Sym2.inductionOn with
  | mk p q =>
    exact Finset.disjoint_left.1 (hd _ hP _ hP') (Sym2.mem_toFinset.2 (Sym2.mem_mk_left p q))
      (Sym2.mem_toFinset.2 (Sym2.mem_mk_left p q))

/-- A pair of a matching lies outside the other pairs. -/
theorem notMem_pairSupport_of_isMatching {C : Conf} {N : Finset (Sym2 Pos)} {P : Sym2 Pos}
    (hP : P ∉ N) (hN : K.IsMatching C (N ∪ {P})) : ∀ r ∈ P, r ∉ pairSupport N := by
  intro r hr hr'
  obtain ⟨Q, hQ, hrQ⟩ := mem_pairSupport.1 hr'
  have hne : P ≠ Q := fun h => hP (h ▸ hQ)
  exact Finset.disjoint_left.1
    (hN.2 _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Q
      (Finset.mem_union_left _ hQ) hne)
    (Sym2.mem_toFinset.2 hr) (Sym2.mem_toFinset.2 hrQ)

end Matchings

variable [DecidableEq Pos]
  {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos (RankedConfiguration E Pos)}

/-- A matching of `[C]` is a matching of the configuration of `C` with a list `L'` after it: the
list keeps the items of `C` at its positions. -/
theorem OnRankedLists.isMatching_glue (hK : K.OnRankedLists) {C : RankedList Symbol Pos}
    {hC : C.Ranked ar} {N : Finset (Sym2 Pos)} (hN : K.IsMatching (RankedConfiguration.mk C hC) N)
    {L' : RankedList Symbol Pos} (hL' : L'.Ranked ar) :
    K.IsMatching (RankedConfiguration.mk (C.glue L') (hC.glue hL')) N :=
  hN.mono (by
      rw [hK.positions_eq, hK.positions_eq, positions_mk, positions_mk, RankedList.positions_glue]
      exact Finset.subset_union_left)
    fun o ho => by
      rw [hK.positions_eq, positions_mk] at ho
      have ho' : o ∈ (C.glue L').positions := Finset.mem_union_left _ ho
      rw [hK.typ_eq _ _ ho', hK.typ_eq _ _ ho, typ_mk_of_mem ho', typ_mk_of_mem ho,
        RankedList.item_glue_of_mem ho]

/-- A matching of `[C]` whose pairs avoid the positions of `T` is a matching of the list of the
positions of `C` outside `T`. -/
theorem OnRankedLists.isMatching_sdiff (hK : K.OnRankedLists) {C : RankedList Symbol Pos}
    {hC : C.Ranked ar} {N : Finset (Sym2 Pos)} (hN : K.IsMatching (RankedConfiguration.mk C hC) N)
    {T : Finset Pos} (hT : ∀ P ∈ N, ∀ o ∈ P, o ∉ T) :
    K.IsMatching (RankedConfiguration.mk (C.sdiff T) (hC.sdiff T)) N := by
  refine ⟨fun P hP => ?_, hN.2⟩
  obtain ⟨hd, hm, hc⟩ := hN.1 P hP
  have hmem : ∀ o ∈ P, o ∈ C.positions := fun o ho => by
    have h := hm o ho
    rwa [hK.positions_eq, positions_mk] at h
  have hmem' : ∀ o ∈ P, o ∈ (C.sdiff T).positions := fun o ho =>
    Finset.mem_sdiff.2 ⟨hmem o ho, hT P hP o ho⟩
  have htyp : ∀ o ∈ P, K.typ (RankedConfiguration.mk (C.sdiff T) (hC.sdiff T)) o =
      K.typ (RankedConfiguration.mk C hC) o := fun o ho => by
    rw [hK.typ_eq _ _ (hmem' o ho), hK.typ_eq _ _ (hmem o ho), typ_mk_of_mem (hmem' o ho),
      typ_mk_of_mem (hmem o ho)]
    rfl
  refine ⟨hd, fun o ho => ?_, fun o ho o' ho' hne => ?_⟩
  · rw [hK.positions_eq, positions_mk]
    exact hmem' o ho
  · rw [htyp o ho, htyp o' ho']
    exact hc o ho o' ho' hne

/-- A matching of `[C]` is a matching of every `[Cθ]`: an instance keeps the positions and the
heads. -/
theorem OnRankedLists.isMatching_inst (hK : K.OnRankedLists) {C : RankedList Symbol Pos}
    {hC : C.Ranked ar} {N : Finset (Sym2 Pos)} (hN : K.IsMatching (RankedConfiguration.mk C hC) N)
    (θ : RankedSubst ar) : K.IsMatching (inst C hC θ) N :=
  hN.mono (by rw [hK.positions_eq, hK.positions_eq, positions_inst, positions_mk]) fun o ho => by
    rw [hK.positions_eq, positions_mk] at ho
    rw [hK.typ_eq _ _ ho, hK.typ_eq _ _ ho, typ_inst]

/-- The pairs of pins and half-pins are a matching of a list that holds them. -/
theorem OnRankedLists.isMatching_pinPairs (hK : K.OnRankedLists) {Z : RankedList Symbol Pos}
    {hZ : Z.Ranked ar} {V : Finset ℕ} {r r' : ℕ → Pos} (hr : Function.Injective r)
    (hr' : Function.Injective r') (hrr' : ∀ x ∈ V, ∀ y ∈ V, r x ≠ r' y) {f : Symbol}
    (hhalf : ∀ x ∈ V, r x ∈ Z.positions ∧ (Z.item (r x)).head = some (.pos, f))
    (hpin : ∀ x ∈ V, r' x ∈ Z.positions ∧ (Z.item (r' x)).head = some (.neg, f)) :
    K.IsMatching (RankedConfiguration.mk Z hZ) (pinPairs r r' V) := by
  refine ⟨fun P hP => ?_, fun P hP Q hQ hne => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
    exact hK.isPair (hpin x hx).1 (hhalf x hx).1 (fun h => hrr' x hx x hx h.symm) (hpin x hx).2
      (hhalf x hx).2
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hQ
    have hxy : x ≠ y := fun h => hne (by rw [h])
    refine Finset.disjoint_left.2 fun o ho ho' => ?_
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at ho ho'
    rcases ho with rfl | rfl <;> rcases ho' with h | h
    · exact hxy (hr' h)
    · exact hrr' y hy x hx h.symm
    · exact hrr' x hx y hy h
    · exact hxy (hr h)

/-! ## Lemma A.13(1) along a set of half-pins -/

/-- **Deleting half-pins** (Paper II at main c21fa109, Lemma A.13(1), ALG-203, once for each
half-pin): for a ranked list `Z` with half-pins `f^+(u)` at the positions of a set `T` outside the
pairs of a matching `N`, `[Z without T]/N = δ([Z]/N)`, for the deletion `δ` of `T`, extended
linearly. -/
theorem contract_sdiff_halfPins [Infinite Pos] (hK : K.OnRankedLists)
    (hU : K.ContractsByUnifiers) (h3 : K.Local) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    {Z : RankedList Symbol Pos} (hZ : Z.Ranked ar) {N : Finset (Sym2 Pos)}
    (hN : K.IsMatching (RankedConfiguration.mk Z hZ) N) {T : Finset Pos} (hT : T ⊆ Z.positions)
    (hTN : ∀ P ∈ N, ∀ o ∈ P, o ∉ T) (hf : ∀ o ∈ T, ∃ f, (Z.item o).head = some (.pos, f)) :
    K.contract (RankedConfiguration.mk (Z.sdiff T) (hZ.sdiff T)) N =
      Finsupp.mapDomain (fun D => D.sdiff T) (K.contract (RankedConfiguration.mk Z hZ) N) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h₁ : (RankedConfiguration.mk (Z.sdiff ∅) (hZ.sdiff ∅) : RankedConfiguration E Pos) =
        RankedConfiguration.mk Z hZ :=
      mk_eq_mk_of_eqOn (by simp) fun _ _ => rfl
    have h₂ : (fun D : RankedConfiguration E Pos => D.sdiff ∅) = id := by
      funext D
      induction D using RankedConfiguration.ind with
      | h L hL => exact mk_eq_mk_of_eqOn (by simp) fun _ _ => rfl
    rw [h₁, h₂, Finsupp.mapDomain_id]
  | insert o T₀ ho ih =>
    have hoZ : o ∈ Z.positions := hT (Finset.mem_insert_self o T₀)
    have hT₀ : T₀ ⊆ Z.positions := fun o' h => hT (Finset.mem_insert_of_mem h)
    have hTN₀ : ∀ P ∈ N, ∀ o' ∈ P, o' ∉ T₀ := fun P hP o' ho' h =>
      hTN P hP o' ho' (Finset.mem_insert_of_mem h)
    have hf₀ : ∀ o' ∈ T₀, ∃ f, (Z.item o').head = some (.pos, f) := fun o' h =>
      hf o' (Finset.mem_insert_of_mem h)
    obtain ⟨f, hfo⟩ := hf o (Finset.mem_insert_self o T₀)
    have hstep := contract_sdiff_halfPin hK hU h3 h4 hH1 (hZ.sdiff T₀)
      (hK.isMatching_sdiff hN hTN₀) (r := o) (Finset.mem_sdiff.2 ⟨hoZ, ho⟩)
      (fun P hP h => hTN P hP o h (Finset.mem_insert_self o T₀)) (f := f) hfo
    have hpos : ∀ L : RankedList Symbol Pos,
        (L.sdiff (insert o T₀)).positions = ((L.sdiff T₀).sdiff {o}).positions := fun L => by
      ext o'
      simp only [RankedList.positions_sdiff, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    have hlist : (RankedConfiguration.mk (Z.sdiff (insert o T₀)) (hZ.sdiff _) :
        RankedConfiguration E Pos) =
        RankedConfiguration.mk ((Z.sdiff T₀).sdiff {o}) ((hZ.sdiff T₀).sdiff {o}) :=
      mk_eq_mk_of_eqOn (hpos Z) fun _ _ => rfl
    rw [hlist, hstep, ih hT₀ hTN₀ hf₀, ← Finsupp.mapDomain_comp]
    congr 1
    funext D
    induction D using RankedConfiguration.ind with
    | h L hL => exact (mk_eq_mk_of_eqOn (hpos L) fun _ _ => rfl).symm

/-! ## Lemma A.12 along a matching -/

/-- The pairs of `N` are pairs of literals of one symbol with opposite signs, with ground
arguments. -/
def GroundPairs (Z : RankedList Symbol Pos) (N : Finset (Sym2 Pos)) : Prop :=
  ∀ P ∈ N, ∃ (p q : Pos) (s : Sign) (a : Symbol), P = s(p, q) ∧
    (Z.item p).head = some (s, a) ∧ (Z.item q).head = some (s.flip, a) ∧
      RankedTerm.vars (Z.item p).arg = ∅ ∧ RankedTerm.vars (Z.item q).arg = ∅

open Classical in
/-- **Pinning along a matching** (Paper II at main c21fa109, Lemma A.12, ALG-199, once for each
pair, by (C4)): along a matching of pairs of literals with ground arguments, the configuration of a
ranked list contracts to the configuration of the positions outside the pairs if the arguments of
each pair are equal modulo `E`, and to `0` otherwise. -/
theorem contract_of_groundPairs [Infinite Pos] (hK : K.OnRankedLists)
    (hU : K.ContractsByUnifiers) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    (hH2 : K.DeletesRanked) {Z : RankedList Symbol Pos} (hZ : Z.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching (RankedConfiguration.mk Z hZ) N)
    (hg : GroundPairs Z N) :
    K.contract (RankedConfiguration.mk Z hZ) N =
      if ∀ P ∈ N, ∀ p ∈ P, ∀ q ∈ P, E.Eqv (Z.item p).arg (Z.item q).arg then
        Finsupp.single (RankedConfiguration.mk (Z.sdiff (pairSupport N)) (hZ.sdiff _)) 1
      else 0 := by
  induction N using Finset.induction_on with
  | empty =>
    rw [ite_eq_left fun P hP => absurd hP (Finset.notMem_empty P), h4.1]
    congr 1
    exact mk_eq_mk_of_eqOn (by simp [pairSupport]) fun _ _ => rfl
  | insert P N₀ hP ih =>
    have hNeq : insert P N₀ = N₀ ∪ {P} := by rw [Finset.insert_eq, Finset.union_comm]
    have hN' : K.IsMatching (RankedConfiguration.mk Z hZ) (N₀ ∪ {P}) := hNeq ▸ hN
    have hN₀ : K.IsMatching (RankedConfiguration.mk Z hZ) N₀ :=
      hN'.subset Finset.subset_union_left
    have hg₀ : GroundPairs Z N₀ := fun Q hQ => hg Q (Finset.mem_insert_of_mem hQ)
    have hapart := notMem_pairSupport_of_isMatching hP hN'
    obtain ⟨p, q, s, a, rfl, hip, hiq, hgp, hgq⟩ := hg _ (Finset.mem_insert_self _ _)
    rw [hNeq, h4.2 (Finset.disjoint_singleton_right.2 hP) hN', ih hN₀ hg₀]
    have hP' := hN'.1 _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have hpq : p ≠ q := fun h => hP'.1 (Sym2.mk_isDiag_iff.2 h)
    have hmem : ∀ o ∈ s(p, q), o ∈ Z.positions := fun o ho => by
      have h := hP'.2.1 o ho
      rwa [hK.positions_eq, positions_mk] at h
    have hpL : p ∈ (Z.sdiff (pairSupport N₀)).positions :=
      Finset.mem_sdiff.2 ⟨hmem p (Sym2.mem_mk_left p q), hapart p (Sym2.mem_mk_left p q)⟩
    have hqL : q ∈ (Z.sdiff (pairSupport N₀)).positions :=
      Finset.mem_sdiff.2 ⟨hmem q (Sym2.mem_mk_right p q), hapart q (Sym2.mem_mk_right p q)⟩
    have hip' : (Z.sdiff (pairSupport N₀)).item p = ⟨some (s, a), (Z.item p).arg⟩ := by
      show Z.item p = _
      rw [← hip]
    have hiq' : (Z.sdiff (pairSupport N₀)).item q = ⟨some (s.flip, a), (Z.item q).arg⟩ := by
      show Z.item q = _
      rw [← hiq]
    have hsupp : (RankedConfiguration.mk ((Z.sdiff (pairSupport N₀)).sdiff {p, q})
        ((hZ.sdiff _).sdiff _) : RankedConfiguration E Pos) =
        RankedConfiguration.mk (Z.sdiff (pairSupport (N₀ ∪ {s(p, q)}))) (hZ.sdiff _) := by
      refine mk_eq_mk_of_eqOn ?_ fun _ _ => rfl
      ext o
      simp only [RankedList.positions_sdiff, Finset.mem_sdiff, mem_pairSupport, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        refine ⟨h₁, ?_⟩
        rintro ⟨Q, hQ | rfl, hoQ⟩
        · exact h₂ ⟨Q, hQ, hoQ⟩
        · exact h₃ (Sym2.mem_iff.1 hoQ)
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨h₁, fun ⟨Q, hQ, hoQ⟩ => h₂ ⟨Q, Or.inl hQ, hoQ⟩⟩,
          fun h => h₂ ⟨s(p, q), Or.inr rfl, Sym2.mem_iff.2 h⟩⟩
    by_cases hc₀ : ∀ Q ∈ N₀, ∀ p ∈ Q, ∀ q ∈ Q, E.Eqv (Z.item p).arg (Z.item q).arg
    · rw [ite_eq_left hc₀, Finsupp.sum_single_index (by simp), one_smul,
        contract_pin hK hU h4 hH1 hH2 (hZ.sdiff _) hpL hqL hpq hip' hiq' hgp hgq]
      by_cases hpq' : E.Eqv (Z.item p).arg (Z.item q).arg
      · rw [ite_eq_left hpq', ite_eq_left, hsupp]
        intro Q hQ
        rcases Finset.mem_union.1 hQ with hQ | hQ
        · exact hc₀ Q hQ
        · rw [Finset.mem_singleton.1 hQ]
          intro o ho o' ho'
          rcases Sym2.mem_iff.1 ho with rfl | rfl <;> rcases Sym2.mem_iff.1 ho' with rfl | rfl
          · exact EquationalTheory.Eqv.refl _
          · exact hpq'
          · exact hpq'.symm
          · exact EquationalTheory.Eqv.refl _
      · rw [ite_eq_right hpq', ite_eq_right]
        intro hc
        exact hpq' (hc _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) p
          (Sym2.mem_mk_left p q) q (Sym2.mem_mk_right p q))
    · rw [ite_eq_right hc₀, Finsupp.sum_zero_index, ite_eq_right]
      intro hc
      exact hc₀ fun Q hQ => hc Q (Finset.mem_union_left _ hQ)

/-! ## The pins first -/

/-- **Contracting the pins** (Paper II at main c21fa109, the proof of Theorem 3.42, ALG-192): along
the pairs of the half-pins `f^+(x)` at `r x` and the pins `f^-(xη)` at `r' x`, for `x ∈ V`, the
configuration of a ranked list contracts to the configuration of its other positions with `xη` put
for each `x ∈ V`, by (H1), once for each pair. -/
theorem contract_pinPairs (hK : K.OnRankedLists) (h4 : K.Staged) (hH1 : K.EliminatesRanked)
    {Z : RankedList Symbol Pos} (hZ : Z.Ranked ar) {V : Finset ℕ} {r r' : ℕ → Pos}
    (hr : Function.Injective r) (hr' : Function.Injective r')
    (hrr' : ∀ x ∈ V, ∀ y ∈ V, r x ≠ r' y) {f : Symbol} (η : V → E.Ground)
    (hhalf : ∀ x ∈ V, r x ∈ Z.positions ∧ Z.item (r x) = ⟨some (.pos, f), .var x⟩)
    (hpin : ∀ x ∈ V, r' x ∈ Z.positions ∧ Z.item (r' x) = ⟨some (.neg, f), E.rep η x⟩) :
    K.contract (RankedConfiguration.mk Z hZ) (pinPairs r r' V) =
      Finsupp.single (inst (Z.sdiff (V.image r ∪ V.image r')) (hZ.sdiff _) (E.rep η)) 1 := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    rw [show pinPairs r r' (∅ : Finset ℕ) = ∅ from rfl, h4.1]
    congr 1
    refine mk_eq_mk_of_eqOn (by simp) fun o _ => ?_
    show (⟨(Z.item o).head, subst (E.rep η) (Z.item o).arg⟩ : RankedItem Symbol) = Z.item o
    rw [subst_congr (τ := RankedTerm.var) fun z _ =>
      EquationalTheory.rep_of_not_mem η (Finset.notMem_empty z), subst_var_self]
  | insert x V₀ hx ih =>
    have hV₀ : V₀ ⊆ insert x V₀ := Finset.subset_insert x V₀
    have hxV : x ∈ insert x V₀ := Finset.mem_insert_self x V₀
    set η₀ : V₀ → E.Ground := Finset.restrict₂ (π := fun _ => E.Ground) hV₀ η with hη₀
    have hrep₀ : ∀ y ∈ V₀, E.rep η₀ y = E.rep η y := fun y hy =>
      EquationalTheory.rep_restrict hV₀ η hy
    have ih' := ih (fun y hy y' hy' => hrr' y (hV₀ hy) y' (hV₀ hy')) η₀
      (fun y hy => hhalf y (hV₀ hy)) fun y hy => by
        rw [hrep₀ y hy]
        exact hpin y (hV₀ hy)
    have hQ : pinPairs r r' (insert x V₀) = pinPairs r r' V₀ ∪ {s(r' x, r x)} := by
      rw [pinPairs, pinPairs, Finset.image_insert, Finset.insert_eq, Finset.union_comm]
    have hmatch : K.IsMatching (RankedConfiguration.mk Z hZ) (pinPairs r r' (insert x V₀)) :=
      hK.isMatching_pinPairs hr hr' hrr' (fun y hy => ⟨(hhalf y hy).1, by rw [(hhalf y hy).2]⟩)
        fun y hy => ⟨(hpin y hy).1, by rw [(hpin y hy).2]⟩
    have hnot : s(r' x, r x) ∉ pinPairs r r' V₀ := fun h => by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
      rcases Sym2.eq_iff.1 hyx with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact hx (hr' h₁ ▸ hy)
      · exact hrr' y (hV₀ hy) x hxV h₂
    rw [hQ] at hmatch ⊢
    rw [h4.2 (Finset.disjoint_singleton_right.2 hnot) hmatch, ih', Finsupp.sum_single_index
      (by simp), one_smul]
    -- the list after the pins of `V₀`
    set W := (Z.sdiff (V₀.image r ∪ V₀.image r')).subst (E.rep η₀) with hWdef
    have hW : W.Ranked ar := (hZ.sdiff _).subst (E.rep η₀).respectsArity
    have hxV₀r : r x ∉ V₀.image r ∪ V₀.image r' := by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun y hy h => hx (hr h ▸ hy), fun y hy h => hrr' x hxV y (hV₀ hy) h.symm⟩
    have hxV₀r' : r' x ∉ V₀.image r ∪ V₀.image r' := by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun y hy h => hrr' y (hV₀ hy) x hxV h, fun y hy h => hx (hr' h ▸ hy)⟩
    have hpW : r x ∈ W.positions := Finset.mem_sdiff.2 ⟨(hhalf x hxV).1, hxV₀r⟩
    have hqW : r' x ∈ W.positions := Finset.mem_sdiff.2 ⟨(hpin x hxV).1, hxV₀r'⟩
    have hgx : RankedTerm.vars (E.rep η x) = ∅ := EquationalTheory.vars_rep η hxV
    have hipW : W.item (r x) = ⟨some (.pos, f), .var x⟩ := by
      show (⟨(Z.item (r x)).head, subst (E.rep η₀) (Z.item (r x)).arg⟩ : RankedItem Symbol) = _
      rw [(hhalf x hxV).2, subst_var, EquationalTheory.rep_of_not_mem η₀ hx]
    have hiqW : W.item (r' x) = ⟨some (Sign.pos.flip, f), E.rep η x⟩ := by
      show (⟨(Z.item (r' x)).head, subst (E.rep η₀) (Z.item (r' x)).arg⟩ :
        RankedItem Symbol) = _
      rw [(hpin x hxV).2, subst_of_vars_eq_empty hgx]
      rfl
    show K.contract (RankedConfiguration.mk W hW) {s(r' x, r x)} = _
    rw [Sym2.eq_swap, hH1 hW ((E.rep η).respectsArity x) hpW hqW (hrr' x hxV x hxV) hipW hiqW
      (by rw [hgx]; exact Finset.notMem_empty x)]
    congr 1
    refine mk_eq_mk_of_eqOn ?_ fun o _ => ?_
    · ext o
      simp only [hWdef, RankedList.positions_subst, RankedList.positions_sdiff, Finset.mem_sdiff,
        Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        refine ⟨h₁, ?_⟩
        rintro (⟨y, rfl | hy, rfl⟩ | ⟨y, rfl | hy, rfl⟩)
        · exact h₃ (Or.inl rfl)
        · exact h₂ (Or.inl ⟨y, hy, rfl⟩)
        · exact h₃ (Or.inr rfl)
        · exact h₂ (Or.inr ⟨y, hy, rfl⟩)
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨h₁, ?_⟩, ?_⟩
        · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact h₂ (Or.inl ⟨y, Or.inr hy, rfl⟩)
          · exact h₂ (Or.inr ⟨y, Or.inr hy, rfl⟩)
        · rintro (rfl | rfl)
          · exact h₂ (Or.inl ⟨x, Or.inl rfl, rfl⟩)
          · exact h₂ (Or.inr ⟨x, Or.inl rfl, rfl⟩)
    · show (⟨(Z.item o).head, subst (E.rep η) (Z.item o).arg⟩ : RankedItem Symbol) =
        ⟨(Z.item o).head, subst (RankedSubst.single x (E.rep η x) ((E.rep η).respectsArity x))
          (subst (E.rep η₀) (Z.item o).arg)⟩
      rw [subst_subst]
      congr 1
      refine subst_congr fun z _ => ?_
      by_cases hz₀ : z ∈ V₀
      · rw [subst_of_vars_eq_empty (EquationalTheory.vars_rep η₀ hz₀), hrep₀ z hz₀]
      · rw [EquationalTheory.rep_of_not_mem η₀ hz₀, subst_var]
        by_cases hzx : z = x
        · rw [hzx, RankedSubst.single_apply_self]
        · rw [RankedSubst.single_apply_of_ne _ hzx, EquationalTheory.rep_of_not_mem η
            fun h => (Finset.mem_insert.1 h).elim hzx hz₀]

/-! ## The identity -/

/-- **The pin identity** (Paper II at main c21fa109, the proof of Theorem 3.42, ALG-192): for a
ranked list `C` with a matching `N`, the list `C⁺` of `C` with the half-pins `f^+(z)` at `r z`, for
`z ∈ V`, the pins `f^-(zη)` at `r' z`, for a ground substitution `η` on `V`, and their pairs `Q`,

  `[Cη]/N = Σ_D (C⁺/N)(D) (D [pins])/Q`.

Contract `[C⁺] [pins]` along `N` and `Q`. Contracting `Q` first gives `[Cη]`
(`contract_pinPairs`), and then `[Cη]/N`. Contracting `N` first gives `(C⁺/N) [pins]`, by (C3),
and then the right side. By (C4) the two orders agree. -/
theorem contract_inst_eq_sum (hK : K.OnRankedLists) (h3 : K.Local) (h4 : K.Staged)
    (hH1 : K.EliminatesRanked) {C : RankedList Symbol Pos} (hC : C.Ranked ar)
    {N : Finset (Sym2 Pos)} (hN : K.IsMatching (RankedConfiguration.mk C hC) N)
    {V : Finset ℕ} (f : Symbol) {r r' : ℕ → Pos} (hrr : PinPlaces C.positions V r r')
    (η : V → E.Ground) :
    K.contract (inst C hC (E.rep η)) N =
      (K.contract (RankedConfiguration.mk (C.glue (RankedList.halfPins f r V))
          (hC.glue (RankedList.ranked_literals _ f r V fun _ => trivial))) N).sum fun D a =>
        a • K.contract (K.mul D (RankedConfiguration.mk (RankedList.pins f r' V (E.rep η))
          (RankedList.ranked_literals _ f r' V (E.rep η).respectsArity))) (pinPairs r r' V) := by
  classical
  set H := RankedList.halfPins f r V with hHdef
  set P := RankedList.pins f r' V (E.rep η) with hPdef
  have hH : H.Ranked ar := RankedList.ranked_literals _ f r V fun _ => trivial
  have hP : P.Ranked ar := RankedList.ranked_literals _ f r' V (E.rep η).respectsArity
  have hCH : (C.glue H).Ranked ar := hC.glue hH
  have hrC := hrr.left_notMem
  have hr'C := hrr.right_notMem
  have hr'H : ∀ x ∈ V, r' x ∉ H.positions := fun x hx h => by
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
    exact hrr.left_ne_right y hy x hx hyx
  have hdisj : Disjoint (C.glue H).positions P.positions := by
    refine Finset.disjoint_left.2 fun o ho ho' => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho'
    rcases Finset.mem_union.1 ho with h | h
    · exact hr'C y hy h
    · exact hr'H y hy h
  have hdisjK : Disjoint (K.positions (RankedConfiguration.mk (C.glue H) hCH))
      (K.positions (RankedConfiguration.mk P hP)) := by
    rw [hK.positions_eq, hK.positions_eq, positions_mk, positions_mk]
    exact hdisj
  have hPvars : P.vars = ∅ := RankedList.vars_pins hrr.injective_right f V fun x hx =>
    EquationalTheory.vars_rep η hx
  have hX : K.mul (RankedConfiguration.mk (C.glue H) hCH) (RankedConfiguration.mk P hP) =
      RankedConfiguration.mk ((C.glue H).glue P) (hCH.glue hP) := by
    rw [hK.mul_eq _ _ (by rw [positions_mk, positions_mk]; exact hdisj)]
    exact mk_mul_mk_of_apart (by
      rw [RankedList.Apart, hPvars]
      exact Finset.disjoint_empty_right _)
  set Z := (C.glue H).glue P with hZdef
  have hZ : Z.Ranked ar := hCH.glue hP
  have hhalf : ∀ x ∈ V, r x ∈ Z.positions ∧ Z.item (r x) = ⟨some (.pos, f), .var x⟩ :=
    fun x hx => by
      have h₁ : r x ∈ (C.glue H).positions :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem r hx)
      refine ⟨Finset.mem_union_left _ h₁, ?_⟩
      rw [hZdef, RankedList.item_glue_of_mem h₁, RankedList.item_glue_of_not_mem (hrC x hx),
        hHdef, RankedList.item_literals hrr.injective_left]
  have hpin : ∀ x ∈ V, r' x ∈ Z.positions ∧ Z.item (r' x) = ⟨some (.neg, f), E.rep η x⟩ :=
    fun x hx => by
      have h₁ : r' x ∉ (C.glue H).positions := fun h =>
        (Finset.mem_union.1 h).elim (hr'C x hx) (hr'H x hx)
      refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem r' hx), ?_⟩
      rw [hZdef, RankedList.item_glue_of_not_mem h₁, hPdef,
        RankedList.item_literals hrr.injective_right]
  have hNZ : K.IsMatching (RankedConfiguration.mk Z hZ) N :=
    hK.isMatching_glue (hK.isMatching_glue hN hH) hP
  have hQZ : K.IsMatching (RankedConfiguration.mk Z hZ) (pinPairs r r' V) :=
    hK.isMatching_pinPairs hrr.injective_left hrr.injective_right hrr.left_ne_right
      (fun x hx => ⟨(hhalf x hx).1, by rw [(hhalf x hx).2]⟩)
      fun x hx => ⟨(hpin x hx).1, by rw [(hpin x hx).2]⟩
  have hdNQ : ∀ R ∈ N, ∀ Q ∈ pinPairs r r' V, Disjoint R.toFinset Q.toFinset := by
    intro R hR Q hQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    refine Finset.disjoint_left.2 fun o ho ho' => ?_
    have hoC : o ∈ C.positions := by
      have h := (hN.1 R hR).2.1 o (Sym2.mem_toFinset.1 ho)
      rwa [hK.positions_eq, positions_mk] at h
    rcases Sym2.mem_iff.1 (Sym2.mem_toFinset.1 ho') with rfl | rfl
    · exact hr'C x hx hoC
    · exact hrC x hx hoC
  have hNQ := hNZ.union hQZ hdNQ
  have hd := disjoint_of_forall_disjoint hdNQ
  -- `N` first, by (C3) and (C4)
  have h₁ : K.contract (RankedConfiguration.mk Z hZ) (N ∪ pinPairs r r' V) =
      (K.contract (RankedConfiguration.mk (C.glue H) hCH) N).sum fun D a =>
        a • K.contract (K.mul D (RankedConfiguration.mk P hP)) (pinPairs r r' V) := by
    rw [h4.2 hd hNQ, ← hX, h3 hdisjK (hK.isMatching_glue hN hH),
      Finsupp.sum_mapDomain_index (h := fun D a => a • K.contract D (pinPairs r r' V))
        (fun _ => zero_smul k _) fun _ _ _ => add_smul _ _ _]
  -- the pins first, by (H1) and (C4)
  have h₂ : K.contract (RankedConfiguration.mk Z hZ) (pinPairs r r' V ∪ N) =
      K.contract (inst C hC (E.rep η)) N := by
    rw [h4.2 hd.symm (by rwa [Finset.union_comm]), contract_pinPairs hK h4 hH1 hZ
      hrr.injective_left hrr.injective_right hrr.left_ne_right η hhalf hpin,
      Finsupp.sum_single_index (by simp), one_smul]
    congr 1
    refine mk_eq_mk_of_eqOn ?_ fun o ho => ?_
    · ext o
      simp only [hZdef, RankedList.positions_subst, RankedList.positions_sdiff,
        RankedList.positions_glue, hHdef, hPdef, RankedList.positions_literals,
        Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨(h | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩, h₂⟩
        · exact h
        · exact absurd (Or.inl ⟨y, hy, rfl⟩) h₂
        · exact absurd (Or.inr ⟨y, hy, rfl⟩) h₂
      · intro h
        refine ⟨Or.inl (Or.inl h), ?_⟩
        rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact hrC y hy h
        · exact hr'C y hy h
    · have hoC : o ∈ C.positions := by
        have h := ho
        simp only [hZdef, RankedList.positions_subst, RankedList.positions_sdiff,
          RankedList.positions_glue, hHdef, hPdef, RankedList.positions_literals,
          Finset.mem_sdiff, Finset.mem_union, Finset.mem_image] at h
        obtain ⟨(h | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩, h₂⟩ := h
        · exact h
        · exact absurd (Or.inl ⟨y, hy, rfl⟩) h₂
        · exact absurd (Or.inr ⟨y, hy, rfl⟩) h₂
      show (⟨(C.item o).head, subst (E.rep η) (C.item o).arg⟩ : RankedItem Symbol) =
        ⟨(Z.item o).head, subst (E.rep η) (Z.item o).arg⟩
      rw [hZdef, RankedList.item_glue_of_mem (Finset.mem_union_left _ hoC),
        RankedList.item_glue_of_mem hoC]
  rw [← h₂, Finset.union_comm, h₁]

end LinearContractionSystem

end Contraction
