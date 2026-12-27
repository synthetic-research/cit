import TranscendentalSyntax.Terms.Unification.PrincipalRenaming
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.PlacedLabelledConfiguration

/-!
# Hidden parameters of a contraction

Paper II (Algebra) at main 53df42cb, Section 6.2, *Grounding*, the paragraph *Hidden parameters
as a weight of contraction*, before Theorem 6.14 (ALG-155), *Counting hidden parameters*: the
number `hid(C, N) = |Par(C, N) \ Par_res(C, N)|` of the hidden parameters of the contraction of a
labelled configuration `C` along a set of pairs `N`, which does not depend on the principal unifier
of the equations of `N` that reads it; and the identity of Theorem 6.14(1),
`hid(C, N ∪ N') = hid(C, N) + hid(C ⋆ N, N')`, with the three facts on transports, products and
the empty set of pairs that the paper's proof of (C1)-(C4) for `Confs_q` uses. The contraction
system `Confs_q`, its property (U), and items (2) and (3) of the theorem are not proved here.

Also Paper I (Structure) at main 53df42cb, Appendix A, Lemma A.1 (STR-178), *Variables outside the
equations*, its item (3) (`Principal.absent_of_unused`). Paper I's status names items (1) and (2)
as the core's `FiniteUnification.Principal.var_of_unused` and
`FiniteUnification.Principal.injective_unused`, and item (3) as by hand.

**Reading.** The labelled configurations, their transports, products and contraction `C ⋆ N` are
those of `PlacedLabelledConfiguration.lean`, whose values are the configurations on positions of
`PlacedConfiguration.lean`, lists on positions up to a renaming of their variables. On a
representing list `L`, with a principal unifier `θ` of the equations of `N`, `Par(C, N)` is the set
of the variables of the items of `L` after `θ`, which are those of the terms `y[θ]` for the
variables `y` of `L` (`PlacedList.mem_itemVars_subst`), and `Par_res(C, N)` that of the items of `L`
contracted along `N` with `θ` (`PlacedList.contractWith`), the values of `C ⋆ N`.

**Equality kinds.** `hid(C, N)` is a natural number, and each law below is an equality of natural
numbers.

**Departures in form.**
* `hid(C, N)` is defined for every set of pairs `N`, as `0` when `C` does not contract along `N`:
  when the pairs do not lie in the positions of `C`, or their equations have no unifier. The paper
  defines it for the solvable matchings of `C`, along which `C` contracts.
* The identity is proved for sets of pairs `N` and `N'` on disjoint positions along whose union `C`
  contracts, as the paper's disjoint sets of pairs whose union is a solvable matching of `C` are;
  `C ⋆ N` is the `D` with `C.contract N = some D`.
* The law for products is proved for configurations on disjoint positions, with the pairs in the
  positions of the first, without the hypothesis that the pairs form a solvable matching.

**Proof route.** The paper's proofs of the law for products and of the identity read the unifiers
as any principal unifiers, and use Paper I's Lemma A.1: a principal unifier sends the variables
outside its equations injectively to variables that occur in no image of a variable of the
equations. As `hid` does not depend on the unifier, those unifiers are chosen tidy here (`Tidy`,
`exists_tidy_principal`): a tidy unifier fixes the variables outside its equations and sends those
in them to terms in them, so the lemma's conclusions hold by construction, and the proofs do not
use `Principal.absent_of_unused`.

* `Principal.absent_of_unused`: **Paper I, Lemma A.1(3)**.
* `card_union_sdiff_sdiff`: the count of finite sets behind the identity.
* `PlacedList.itemVars`, `mem_itemVars`, `mem_itemVars_subst`, `itemVars_congr`,
  `itemVars_subst_of_rename` and `itemVars_transport`: the variables of a list, and `Par(C, N)`.
* `PlacedList.hiddenCountWith`, `hiddenCountWith_eq_of_principal` and `hiddenCountWith_of_variant`:
  `hid(C, N)` read with a substitution, which does not depend on the principal unifier.
* `PlacedList.hiddenCountWith_union`: the identity, on a list.
* `PlacedList.hiddenCountRep`, `hiddenCountRep_of_principal`, `hiddenCountRep_of_not_subset`,
  `hiddenCountRep_of_not_solvable` and `hiddenCountRep_eq_of_variant`: `hid(C, N)` on a
  representing list.
* `PlacedConfiguration.hiddenCount`, `hiddenCount_mk` and `hiddenCount_mk_of_principal`:
  **`hid(C, N)`**, read on any representing list with any principal unifier.
* `PlacedConfiguration.hiddenCount_smul`, `hiddenCount_mul`, `hiddenCount_empty` and
  `hiddenCount_union`: transports, products, the empty set of pairs and the identity.
* `PlacedLabelledConfiguration.hiddenCount`, `hiddenCount_smul`, `hiddenCount_mul` and
  `hiddenCount_empty`: the same for labelled configurations; and
  `PlacedLabelledConfiguration.hiddenCount_union`, **the identity of Theorem 6.14(1)**.

The package declarations used are, from `TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/`:
`principal_renameEquations` (`Matching.lean`); `PlacedList` with the fields `positions` and `item`,
and `subst`, `transport`, `glue` and `Variant`; `PlacedConfiguration` with `mk`, `ind`,
`positions`, `smul_mk`, `exists_apart` and `mk_mul_mk_of_apart` (`PlacedConfiguration.lean`);
`PlacedList.contractWith`, `equations`, `equations_congr`, `equations_empty`,
`equations_of_rename`, `equations_subst`, `exists_of_usedIn`, `mem_equations_union`,
`mem_vars_subst_of_tidy`, `unifier`, `principal_unifier` and `eq_of_contractRep_eq_some`;
`PlacedConfiguration.contract`, `contract_mk`, `pairSupport_image_map`, `pairSupport_union`,
`solves_equations_transport` and `subst_eq_self_of_apart`; and `principal_congr_solves`
(`PlacedContraction.lean`); `PlacedLabelledConfiguration` with the field `values`, and
`positions`, `contract`, `map_values_contract` and `eq_residual_of_contract_eq_some`
(`PlacedLabelledConfiguration.lean`); and `Tidy`, `UsedIn`, `absent_iff_not_mem_vars`,
`exists_perm_of_principal`, `exists_tidy_principal` and `subst_var_of_subst_eq_self`
(`Unifier.lean`). From `TranscendentalSyntaxMathlib/ContractionSystems/`: `pairSupport` and
`mem_pairSupport` (`ContractionSystem.lean`).
The core declarations used are `FiniteUnification.Equation`, `FiniteUnification.Principal`,
`FiniteUnification.Principal.compose_append`, `FiniteUnification.Principal.solvable_append_iff`,
`FiniteUnification.Solves`, `FiniteUnification.Unused`, `FiniteUnification.compose`,
`FiniteUnification.principal_congr_mem`, `FiniteUnification.principal_empty`,
`FiniteUnification.solves_congr_mem`, `FiniteUnification.solves_rename_iff`,
`FiniteUnification.transform`, `Item.mem_vars_subst`, `Item.rename`, `Item.subst`,
`Item.subst_comp`, `Item.subst_congr`, `Item.vars`, `Term`, `Term.Absent`, `Term.mem_vars_subst`,
`Term.pair`, `Term.rename`, `Term.subst`, `Term.subst_congr_of_absent`, `Term.subst_var`,
`Term.var` and `Term.vars`.
The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction

open TranscendentalSyntax FiniteUnification

universe u v

variable {Symbol : Type u}

/-! ## Variables outside the equations (Paper I, Lemma A.1) -/

/-- **Paper I, Lemma A.1(3)** (STR-178), *Variables outside the equations*: for a principal
unifier `θ` of `E`, a variable `y` that occurs in no equation of `E` and a variable `x` that occurs
in one, the variable `w = y[θ]` (a variable by item (1)) does not occur in the term `x[θ]`. Items
(1) and (2) are the core's
`FiniteUnification.Principal.var_of_unused` and `FiniteUnification.Principal.injective_unused`.
The proof is the paper's, with a pair in place of its large ground term: the substitution `τ`
that sends `y` to the pair `(y[θ], y[θ])` and agrees with `θ` elsewhere unifies `E`, so `τ = θσ`;
then `σ` fixes the variables of `x[θ] = x[τ] = x[θ][σ]`, and sends `y[θ]` to a pair. -/
theorem Principal.absent_of_unused {E : List (Equation Symbol)} {θ : ℕ → Term Symbol}
    (hθ : Principal E θ) {y x w : ℕ} (hy : Unused y E) (hx : ¬ Unused x E)
    (hw : θ y = .var w) : Term.Absent w (θ x) := by
  classical
  let τ : ℕ → Term Symbol := fun v => if v = y then .pair (θ y) (θ y) else θ v
  have hτθ : ∀ t : Term Symbol, Term.Absent y t → t.subst τ = t.subst θ := fun t ht =>
    Term.subst_congr_of_absent fun v hv => by
      have hvy : v ≠ y := fun h => hv (h ▸ ht)
      simp only [τ, hvy, ↓reduceIte]
  have hτ : Solves E τ := fun e he => by
    rw [hτθ e.1 (hy e he).1, hτθ e.2 (hy e he).2]
    exact hθ.1 e he
  obtain ⟨σ, hσ⟩ := hθ.2 τ hτ
  have hxy : x ≠ y := fun h => hx (h ▸ hy)
  have hx' : (θ x).subst σ = θ x := by
    have h := hσ x
    simp only [τ, hxy, ↓reduceIte] at h
    exact h.symm
  rw [absent_iff_not_mem_vars]
  intro hwx
  have hσw : σ w = .var w := subst_var_of_subst_eq_self hx' w hwx
  have h := hσ y
  simp only [τ, ↓reduceIte, hw, Term.subst_var, hσw] at h
  have hlen := congrArg (fun t : Term Symbol => t.vars.length) h
  simp only [Term.vars, List.length_append, List.length_singleton] at hlen
  omega

/-- A count on finite sets: when `P ⊆ B` and `R ⊆ P`, the set `(P ∪ (A \ B)) \ R` is the disjoint
union of `A \ B` and `P \ R`. -/
theorem card_union_sdiff_sdiff {A B P R : Finset ℕ} (hPB : P ⊆ B) (hRP : R ⊆ P) :
    ((P ∪ (A \ B)) \ R).card = (A \ B).card + (P \ R).card := by
  have h : (P ∪ (A \ B)) \ R = (A \ B) ∪ (P \ R) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hy | ⟨hyA, hyB⟩, hyR⟩
      · exact .inr ⟨hy, hyR⟩
      · exact .inl ⟨hyA, hyB⟩
    · rintro (⟨hyA, hyB⟩ | ⟨hy, hyR⟩)
      · exact ⟨.inr ⟨hyA, hyB⟩, fun hyR => hyB (hPB (hRP hyR))⟩
      · exact ⟨.inl hy, hyR⟩
  rw [h]
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ hy hy' => ?_)
  exact (Finset.mem_sdiff.1 hy).2 (hPB (Finset.mem_sdiff.1 hy').1)

/-! ## The variables of a list on positions -/

namespace PlacedList

variable {Pos : Type v}

/-- The variables of the items of a list on positions. Read on the list of a configuration `C`
after a principal unifier `θ` of the equations of `N`, they are `Par(C, N)` (`mem_itemVars_subst`);
read on the list of its contraction along `N`, `Par_res(C, N)` (Section 6.2). -/
def itemVars (L : PlacedList Symbol Pos) : Finset ℕ :=
  L.positions.biUnion fun p => (L.item p).vars.toFinset

/-- The variables of a list are those of its items. -/
theorem mem_itemVars {L : PlacedList Symbol Pos} {y : ℕ} :
    y ∈ L.itemVars ↔ ∃ p ∈ L.positions, y ∈ (L.item p).vars := by
  simp only [itemVars, Finset.mem_biUnion, List.mem_toFinset]

/-- **`Par(C, N)` as the paper defines it**: the variables of the items of `L` after a
substitution `θ` are those of the terms `y[θ]` for the variables `y` of `L`. -/
theorem mem_itemVars_subst {L : PlacedList Symbol Pos} {θ : ℕ → Term Symbol} {y : ℕ} :
    y ∈ (L.subst θ).itemVars ↔ ∃ x ∈ L.itemVars, y ∈ (θ x).vars := by
  simp only [mem_itemVars, PlacedList.subst, TranscendentalSyntax.Item.mem_vars_subst]
  constructor
  · rintro ⟨p, hp, x, hx, hy⟩
    exact ⟨x, ⟨p, hp, hx⟩, hy⟩
  · rintro ⟨x, ⟨p, hp, hx⟩, hy⟩
    exact ⟨p, hp, x, hx, hy⟩

/-- Two lists with the same positions and the same items there have the same variables. -/
theorem itemVars_congr {L L' : PlacedList Symbol Pos} (hpos : L.positions = L'.positions)
    (h : ∀ p ∈ L.positions, L'.item p = L.item p) : L'.itemVars = L.itemVars := by
  ext y
  simp only [mem_itemVars, ← hpos]
  constructor
  · rintro ⟨p, hp, hy⟩
    refine ⟨p, hp, ?_⟩
    rw [← h p hp]
    exact hy
  · rintro ⟨p, hp, hy⟩
    refine ⟨p, hp, ?_⟩
    rw [h p hp]
    exact hy

/-- Two substitutions that agree, up to a renaming `σ`, on the variables of `L` give lists whose
variables correspond under `σ`. -/
theorem itemVars_subst_of_rename {L : PlacedList Symbol Pos} {θ θ' : ℕ → Term Symbol}
    {σ : Equiv.Perm ℕ} (h : ∀ x ∈ L.itemVars, θ' x = (θ x).rename σ) :
    (L.subst θ').itemVars = (L.subst θ).itemVars.map σ.toEmbedding := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_itemVars_subst]
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [h x hx] at hy
    simp only [TranscendentalSyntax.Term.rename, Term.mem_vars_subst, Term.vars,
      List.mem_singleton] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨w, ⟨x, hx, hw⟩, rfl⟩
  · rintro ⟨w, ⟨x, hx, hw⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [h x hx]
    simp only [TranscendentalSyntax.Term.rename, Term.mem_vars_subst, Term.vars,
      List.mem_singleton]
    exact ⟨w, hw, rfl⟩

/-- Transport keeps the variables of the items. -/
theorem itemVars_transport (π : Equiv.Perm Pos) (L : PlacedList Symbol Pos) :
    (L.transport π).itemVars = L.itemVars := by
  ext y
  simp only [mem_itemVars, PlacedList.transport, Finset.mem_map_equiv]
  constructor
  · rintro ⟨p, hp, hy⟩
    exact ⟨_, hp, hy⟩
  · rintro ⟨p, hp, hy⟩
    refine ⟨π p, ?_, ?_⟩
    · rw [Equiv.symm_apply_apply]
      exact hp
    · rw [Equiv.symm_apply_apply]
      exact hy

/-! ## `hid(C, N)` on a list, read with a substitution -/

variable [DecidableEq Pos]

/-- **`hid(C, N)` read on a list `L` with a substitution `θ`** (Section 6.2): the number of the
variables of the items of `L` after `θ`, `Par(C, N)` when `θ` is a principal unifier of the
equations of `N`, that are not variables of the items of `L` contracted along `N` with `θ`,
`Par_res(C, N)`. -/
noncomputable def hiddenCountWith (L : PlacedList Symbol Pos) (N : Finset (Sym2 Pos))
    (θ : ℕ → Term Symbol) : ℕ :=
  ((L.subst θ).itemVars \ (L.contractWith N θ).itemVars).card

/-- **`hid(C, N)` does not depend on the principal unifier** (Section 6.2, by Paper I's Lemma
"Principal unifiers", `exists_perm_of_principal`): two principal unifiers of the equations of `N`
differ by a renaming on the variables of `L`, which carries `Par(C, N)` and `Par_res(C, N)` read
with one onto those read with the other. -/
theorem hiddenCountWith_eq_of_principal {L : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    {θ θ' : ℕ → Term Symbol} (hθ : Principal (L.equations N) θ)
    (hθ' : Principal (L.equations N) θ') : L.hiddenCountWith N θ' = L.hiddenCountWith N θ := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_principal hθ hθ' L.itemVars
  have hP := itemVars_subst_of_rename hσ
  have hR : (L.contractWith N θ').itemVars = (L.contractWith N θ).itemVars.map σ.toEmbedding :=
    itemVars_subst_of_rename (L := ⟨L.positions \ pairSupport N, L.item⟩) fun x hx => by
      obtain ⟨p, hp, hxp⟩ := mem_itemVars.1 hx
      exact hσ x (mem_itemVars.2 ⟨p, (Finset.mem_sdiff.1 hp).1, hxp⟩)
  rw [hiddenCountWith, hiddenCountWith, hP, hR, ← Finset.map_sdiff, Finset.card_map]

/-- A variant of `L`, read with the renamed substitution, has the same count. -/
theorem hiddenCountWith_of_variant {L L' : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hpos : L.positions = L'.positions) {σ : Equiv.Perm ℕ}
    (hσ : ∀ p ∈ L.positions, L'.item p = (L.item p).rename σ) (θ : ℕ → Term Symbol) :
    L'.hiddenCountWith N (fun x => θ (σ.symm x)) = L.hiddenCountWith N θ := by
  have hitem : ∀ p ∈ L.positions,
      (L'.item p).subst (fun x => θ (σ.symm x)) = (L.item p).subst θ := fun p hp => by
    rw [hσ p hp, TranscendentalSyntax.Item.rename, TranscendentalSyntax.Item.subst_comp]
    exact TranscendentalSyntax.Item.subst_congr fun x _ => by
      simp only [Term.subst_var, Equiv.symm_apply_apply]
  have hP : (L'.subst fun x => θ (σ.symm x)).itemVars = (L.subst θ).itemVars :=
    itemVars_congr (L := L.subst θ) (L' := L'.subst fun x => θ (σ.symm x)) hpos hitem
  have hR : (L'.contractWith N fun x => θ (σ.symm x)).itemVars = (L.contractWith N θ).itemVars :=
    itemVars_congr (L := L.contractWith N θ) (L' := L'.contractWith N fun x => θ (σ.symm x))
      (congrArg (· \ pairSupport N) hpos) fun p hp => hitem p (Finset.mem_sdiff.1 hp).1
  rw [hiddenCountWith, hiddenCountWith, hP, hR]

/-- **The identity of Theorem 6.14(1), on a list**, `hid(C, N ∪ N') = hid(C, N) + hid(C ⋆ N, N')`,
read with `θ`, `ρ` and `θρ` (the paper's proof), for any substitution `θ`, pairs of `N'` in the
positions of `L` contracted along `N` with `θ`, and a substitution `ρ` tidy for the equations of
`N'` there, which fixes the variables outside them and sends those in them to terms in them:
`V₁ = Par_res(C, N)` holds the variables of those equations, so `ρ` fixes the hidden parameters
`H₁ = Par(C, N) \ V₁` and keeps `Par(C ⋆ N, N')` inside `V₁`; then `Par(C, N ∪ N')` is the disjoint
union of `Par(C ⋆ N, N')` and `H₁`, and `Par_res(C, N ∪ N') = Par_res(C ⋆ N, N')`. -/
theorem hiddenCountWith_union {L : PlacedList Symbol Pos} {N N' : Finset (Sym2 Pos)}
    {θ ρ : ℕ → Term Symbol} (hN' : pairSupport N' ⊆ (L.contractWith N θ).positions)
    (ht : Tidy ((L.contractWith N θ).equations N') ρ) :
    L.hiddenCountWith (N ∪ N') (compose θ ρ) =
      L.hiddenCountWith N θ + (L.contractWith N θ).hiddenCountWith N' ρ := by
  have hused : ∀ v, UsedIn v ((L.contractWith N θ).equations N') →
      v ∈ (L.contractWith N θ).itemVars := fun v hv => by
    obtain ⟨P, hP, p, hp, hvp⟩ := exists_of_usedIn hv
    exact mem_itemVars.2 ⟨p, hN' (mem_pairSupport.2 ⟨P, hP, hp⟩), hvp⟩
  have hfix : ∀ v ∉ (L.contractWith N θ).itemVars, ρ v = .var v := fun v hv =>
    ht.1 v fun hu => hv (hused v hu)
  have hBA : (L.contractWith N θ).itemVars ⊆ (L.subst θ).itemVars := fun v hv => by
    obtain ⟨p, hp, hvp⟩ := mem_itemVars.1 hv
    exact mem_itemVars.2 ⟨p, (Finset.mem_sdiff.1 hp).1, hvp⟩
  have hPB : ((L.contractWith N θ).subst ρ).itemVars ⊆ (L.contractWith N θ).itemVars :=
    fun y hy => by
      obtain ⟨v, hv, hyv⟩ := mem_itemVars_subst.1 hy
      by_cases hu : UsedIn v ((L.contractWith N θ).equations N')
      · exact hused y (ht.2 v hu y hyv)
      · rw [ht.1 v hu] at hyv
        simp only [Term.vars, List.mem_singleton] at hyv
        exact hyv ▸ hv
  have hRP : ((L.contractWith N θ).contractWith N' ρ).itemVars ⊆
      ((L.contractWith N θ).subst ρ).itemVars := fun y hy => by
    obtain ⟨p, hp, hyp⟩ := mem_itemVars.1 hy
    exact mem_itemVars.2 ⟨p, (Finset.mem_sdiff.1 hp).1, hyp⟩
  have hP : (L.subst (compose θ ρ)).itemVars = ((L.contractWith N θ).subst ρ).itemVars ∪
      ((L.subst θ).itemVars \ (L.contractWith N θ).itemVars) := by
    ext y
    rw [Finset.mem_union, Finset.mem_sdiff, mem_itemVars_subst, mem_itemVars_subst]
    constructor
    · rintro ⟨x, hx, hy⟩
      obtain ⟨v, hv, hyv⟩ := Term.mem_vars_subst.1 hy
      by_cases hvB : v ∈ (L.contractWith N θ).itemVars
      · exact .inl ⟨v, hvB, hyv⟩
      · rw [hfix v hvB] at hyv
        simp only [Term.vars, List.mem_singleton] at hyv
        subst hyv
        exact .inr ⟨mem_itemVars_subst.2 ⟨x, hx, hv⟩, hvB⟩
    · rintro (⟨v, hvB, hyv⟩ | ⟨hyA, hyB⟩)
      · obtain ⟨x, hx, hv⟩ := mem_itemVars_subst.1 (hBA hvB)
        exact ⟨x, hx, Term.mem_vars_subst.2 ⟨v, hv, hyv⟩⟩
      · obtain ⟨x, hx, hy⟩ := mem_itemVars_subst.1 hyA
        refine ⟨x, hx, Term.mem_vars_subst.2 ⟨y, hy, ?_⟩⟩
        rw [hfix y hyB]
        simp only [Term.vars, List.mem_singleton]
  have hR : L.contractWith (N ∪ N') (compose θ ρ) = (L.contractWith N θ).contractWith N' ρ := by
    simp only [contractWith]
    congr 1
    · ext p
      simp only [PlacedConfiguration.pairSupport_union, Finset.mem_sdiff, Finset.mem_union]
      tauto
    · funext p
      rw [TranscendentalSyntax.Item.subst_comp]
      rfl
  rw [hiddenCountWith, hiddenCountWith, hiddenCountWith, hP, hR]
  exact card_union_sdiff_sdiff hPB hRP

/-! ## `hid(C, N)` on a representing list -/

open Classical in
/-- `hid(C, N)` on a representing list: read with Lean's principal unifier of the equations of `N`
(`PlacedList.unifier`) when `L` contracts along `N`, and `0` otherwise. -/
noncomputable def hiddenCountRep (N : Finset (Sym2 Pos)) (L : PlacedList Symbol Pos) : ℕ :=
  if pairSupport N ⊆ L.positions ∧ ∃ ρ, Solves (L.equations N) ρ then
    L.hiddenCountWith N (L.unifier N)
  else 0

/-- On a list that contracts along `N`, the count is read with any principal unifier. -/
theorem hiddenCountRep_of_principal {N : Finset (Sym2 Pos)} {L : PlacedList Symbol Pos}
    (hN : pairSupport N ⊆ L.positions) {θ : ℕ → Term Symbol}
    (hθ : Principal (L.equations N) θ) : hiddenCountRep N L = L.hiddenCountWith N θ := by
  have hs : ∃ ρ, Solves (L.equations N) ρ := ⟨θ, hθ.1⟩
  simp only [hiddenCountRep, hN, hs, and_self, ↓reduceIte]
  exact hiddenCountWith_eq_of_principal hθ (principal_unifier hs)

/-- The count is `0` when the pairs do not lie in the positions. -/
theorem hiddenCountRep_of_not_subset {N : Finset (Sym2 Pos)} {L : PlacedList Symbol Pos}
    (hN : ¬ pairSupport N ⊆ L.positions) : hiddenCountRep N L = 0 := by
  simp only [hiddenCountRep, hN, false_and, ↓reduceIte]

/-- The count is `0` when the equations of the pairs have no unifier. -/
theorem hiddenCountRep_of_not_solvable {N : Finset (Sym2 Pos)} {L : PlacedList Symbol Pos}
    (h : ¬ ∃ ρ, Solves (L.equations N) ρ) : hiddenCountRep N L = 0 := by
  simp only [hiddenCountRep, h, and_false, ↓reduceIte]

/-- The count does not depend on the representing list. -/
theorem hiddenCountRep_eq_of_variant {N : Finset (Sym2 Pos)} {L L' : PlacedList Symbol Pos}
    (h : Variant L L') : hiddenCountRep N L = hiddenCountRep N L' := by
  obtain ⟨hpos, σ, hσ⟩ := h
  by_cases hN : pairSupport N ⊆ L.positions
  · have hN' : pairSupport N ⊆ L'.positions := hpos ▸ hN
    have heq := equations_of_rename hσ (N := N) fun P hP p hp =>
      hN (mem_pairSupport.2 ⟨P, hP, hp⟩)
    by_cases hs : ∃ ρ, Solves (L.equations N) ρ
    · have hθ := principal_unifier hs
      have hθ' : Principal (L'.equations N) fun x => L.unifier N (σ.symm x) := by
        rw [heq]
        exact principal_renameEquations σ hθ
      rw [hiddenCountRep_of_principal hN hθ, hiddenCountRep_of_principal hN' hθ',
        hiddenCountWith_of_variant hpos hσ (L.unifier N)]
    · have hs' : ¬ ∃ ρ, Solves (L'.equations N) ρ := by
        rintro ⟨ρ, hρ⟩
        rw [heq, solves_rename_iff] at hρ
        exact hs ⟨_, hρ⟩
      rw [hiddenCountRep_of_not_solvable hs, hiddenCountRep_of_not_solvable hs']
  · have hN' : ¬ pairSupport N ⊆ L'.positions := hpos ▸ hN
    rw [hiddenCountRep_of_not_subset hN, hiddenCountRep_of_not_subset hN']

end PlacedList

/-! ## `hid(C, N)` for configurations on positions -/

namespace PlacedConfiguration

variable {Pos : Type v} [DecidableEq Pos]

/-- **`hid(C, N)`** (Section 6.2): the number `|Par(C, N) \ Par_res(C, N)|` of the hidden
parameters of the contraction of `C` along `N`, read on any representing list with any principal
unifier of the equations of `N` (`hiddenCount_mk_of_principal`); `0` when `C` does not contract
along `N`. -/
noncomputable def hiddenCount (C : PlacedConfiguration Symbol Pos) (N : Finset (Sym2 Pos)) : ℕ :=
  Quotient.liftOn C (PlacedList.hiddenCountRep N) fun _ _ h =>
    PlacedList.hiddenCountRep_eq_of_variant h

/-- `hid(C, N)` on a representing list. -/
theorem hiddenCount_mk (L : PlacedList Symbol Pos) (N : Finset (Sym2 Pos)) :
    (mk L).hiddenCount N = PlacedList.hiddenCountRep N L := rfl

/-- **`hid(C, N)` does not depend on `θ`** (Section 6.2): it is the count read on any representing
list with any principal unifier of the equations of `N`. -/
theorem hiddenCount_mk_of_principal {L : PlacedList Symbol Pos} {N : Finset (Sym2 Pos)}
    (hN : pairSupport N ⊆ L.positions) {θ : ℕ → Term Symbol}
    (hθ : Principal (L.equations N) θ) : (mk L).hiddenCount N = L.hiddenCountWith N θ :=
  PlacedList.hiddenCountRep_of_principal hN hθ

/-- **A transport keeps `hid`** (the proof of Theorem 6.14(1), for (C1) and (C2)):
`hid(πC, πN) = hid(C, N)`. -/
theorem hiddenCount_smul (π : Equiv.Perm Pos) (C : PlacedConfiguration Symbol Pos)
    (N : Finset (Sym2 Pos)) : (π • C).hiddenCount (N.image (Sym2.map π)) = C.hiddenCount N := by
  induction C using ind with
  | h L =>
    rw [smul_mk]
    have hsub : pairSupport (N.image (Sym2.map π)) ⊆ (L.transport π).positions ↔
        pairSupport N ⊆ L.positions := by
      rw [pairSupport_image_map]
      exact Finset.map_subset_map
    have hsolves := solves_equations_transport π L N
    by_cases hN : pairSupport N ⊆ L.positions
    · by_cases hs : ∃ ρ, Solves (L.equations N) ρ
      · have hθ := PlacedList.principal_unifier hs
        have hθ' : Principal ((L.transport π).equations (N.image (Sym2.map π)))
            (L.unifier N) := (principal_congr_solves hsolves _).2 hθ
        rw [hiddenCount_mk_of_principal (hsub.2 hN) hθ', hiddenCount_mk_of_principal hN hθ,
          PlacedList.hiddenCountWith, PlacedList.hiddenCountWith]
        have hcw : (L.transport π).contractWith (N.image (Sym2.map π)) (L.unifier N) =
            (L.contractWith N (L.unifier N)).transport π := by
          simp only [PlacedList.contractWith, PlacedList.transport, pairSupport_image_map,
            Finset.map_sdiff]
        rw [hcw, PlacedList.itemVars_transport,
          show (L.transport π).subst (L.unifier N) = (L.subst (L.unifier N)).transport π from rfl,
          PlacedList.itemVars_transport]
      · have hs' : ¬ ∃ ρ, Solves ((L.transport π).equations (N.image (Sym2.map π))) ρ :=
          fun ⟨ρ, hρ⟩ => hs ⟨ρ, (hsolves ρ).1 hρ⟩
        rw [hiddenCount_mk, hiddenCount_mk, PlacedList.hiddenCountRep_of_not_solvable hs',
          PlacedList.hiddenCountRep_of_not_solvable hs]
    · rw [hiddenCount_mk, hiddenCount_mk,
        PlacedList.hiddenCountRep_of_not_subset (fun h => hN (hsub.1 h)),
        PlacedList.hiddenCountRep_of_not_subset hN]

/-- **`hid(C C', N) = hid(C, N)`** (the proof of Theorem 6.14(1), for (C3)), when `C` and `C'`
have disjoint positions and the pairs of `N` lie in the positions of `C`: with `C'` renamed apart
and a tidy principal unifier `θ`, `θ` fixes the variables of `C'` and keeps those of `C` apart from
them, so the variables of `C'` lie in both `Par(C C', N)` and `Par_res(C C', N)`, and in neither
`Par(C, N)` nor `Par_res(C, N)`. -/
theorem hiddenCount_mul {C C' : PlacedConfiguration Symbol Pos} {N : Finset (Sym2 Pos)}
    (hd : Disjoint C.positions C'.positions) (hN : pairSupport N ⊆ C.positions) :
    (C * C').hiddenCount N = C.hiddenCount N := by
  induction C using ind with
  | h L =>
    induction C' using ind with
    | h L₀ =>
      obtain ⟨L', hL', hap⟩ := exists_apart L L₀
      rw [← hL'] at hd ⊢
      rw [mk_mul_mk_of_apart hap]
      have hN' : pairSupport N ⊆ (L.glue L').positions := hN.trans Finset.subset_union_left
      have heq : (L.glue L').equations N = L.equations N :=
        PlacedList.equations_congr fun P hP p hp => by
          have hpL : p ∈ L.positions := hN (mem_pairSupport.2 ⟨P, hP, hp⟩)
          simp only [PlacedList.glue, hpL, ↓reduceIte]
      by_cases hs : ∃ ρ, Solves (L.equations N) ρ
      · obtain ⟨θ, hθ, ht⟩ := exists_tidy_principal hs
        rw [hiddenCount_mk_of_principal hN' (heq ▸ hθ), hiddenCount_mk_of_principal hN hθ,
          PlacedList.hiddenCountWith, PlacedList.hiddenCountWith]
        have hfix : ∀ q ∈ L'.positions, (L'.item q).subst θ = L'.item q := fun q hq =>
          subst_eq_self_of_apart ht hN hap hq
        have hglue : ∀ Q ⊆ L.positions,
            (⟨Q ∪ L'.positions, fun p => ((L.glue L').item p).subst θ⟩ :
              PlacedList Symbol Pos).itemVars =
              (⟨Q, fun p => (L.item p).subst θ⟩ : PlacedList Symbol Pos).itemVars ∪
                L'.itemVars := fun Q hQ => by
          ext y
          simp only [PlacedList.mem_itemVars, Finset.mem_union]
          constructor
          · rintro ⟨p, hp | hp, hy⟩
            · have hpL : p ∈ L.positions := hQ hp
              simp only [PlacedList.glue, hpL, ↓reduceIte] at hy
              exact .inl ⟨p, hp, hy⟩
            · have hpL : p ∉ L.positions := Finset.disjoint_right.1 hd hp
              simp only [PlacedList.glue, hpL, ↓reduceIte, hfix p hp] at hy
              exact .inr ⟨p, hp, hy⟩
          · rintro (⟨p, hp, hy⟩ | ⟨p, hp, hy⟩)
            · have hpL : p ∈ L.positions := hQ hp
              refine ⟨p, .inl hp, ?_⟩
              simpa only [PlacedList.glue, hpL, ↓reduceIte] using hy
            · have hpL : p ∉ L.positions := Finset.disjoint_right.1 hd hp
              refine ⟨p, .inr hp, ?_⟩
              simpa only [PlacedList.glue, hpL, ↓reduceIte, hfix p hp] using hy
        have hP : ((L.glue L').subst θ).itemVars = (L.subst θ).itemVars ∪ L'.itemVars :=
          hglue L.positions subset_rfl
        have hpos : (L.glue L').positions \ pairSupport N =
            (L.positions \ pairSupport N) ∪ L'.positions := by
          ext p
          simp only [PlacedList.glue, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hp | hp, hpN⟩
            · exact .inl ⟨hp, hpN⟩
            · exact .inr hp
          · rintro (⟨hp, hpN⟩ | hp)
            · exact ⟨.inl hp, hpN⟩
            · exact ⟨.inr hp, fun hpN => Finset.disjoint_left.1 hd (hN hpN) hp⟩
        have hR : ((L.glue L').contractWith N θ).itemVars =
            (L.contractWith N θ).itemVars ∪ L'.itemVars := by
          have h := hglue (L.positions \ pairSupport N) Finset.sdiff_subset
          rw [← hpos] at h
          exact h
        have hdis : Disjoint (L.subst θ).itemVars L'.itemVars := by
          rw [Finset.disjoint_left]
          intro y hy hy'
          obtain ⟨p, hp, hyp⟩ := PlacedList.mem_itemVars.1 hy
          obtain ⟨q, hq, hyq⟩ := PlacedList.mem_itemVars.1 hy'
          rcases PlacedList.mem_vars_subst_of_tidy ht hyp with hyp | ⟨P, hP, r, hr, hyr⟩
          · exact hap p hp q hq y hyp hyq
          · exact hap r (hN (mem_pairSupport.2 ⟨P, hP, hr⟩)) q hq y hyr hyq
        rw [hP, hR]
        congr 1
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        constructor
        · rintro ⟨hy | hy, hyR, hyW⟩
          · exact ⟨hy, hyR⟩
          · exact absurd hy hyW
        · rintro ⟨hy, hyR⟩
          exact ⟨.inl hy, hyR, Finset.disjoint_left.1 hdis hy⟩
      · have hs' : ¬ ∃ ρ, Solves ((L.glue L').equations N) ρ := by
          rw [heq]
          exact hs
        rw [hiddenCount_mk, hiddenCount_mk, PlacedList.hiddenCountRep_of_not_solvable hs',
          PlacedList.hiddenCountRep_of_not_solvable hs]

/-- **`hid(C, ∅) = 0`** (the proof of Theorem 6.14(1), for (C4)): the identity is a principal
unifier of the empty set of equations. -/
theorem hiddenCount_empty (C : PlacedConfiguration Symbol Pos) : C.hiddenCount ∅ = 0 := by
  induction C using ind with
  | h L =>
    have hθ : Principal (L.equations ∅) Term.var := by
      rw [PlacedList.equations_empty]
      exact principal_empty
    have hS : pairSupport (∅ : Finset (Sym2 Pos)) = ∅ := Finset.biUnion_empty
    have hN : pairSupport (∅ : Finset (Sym2 Pos)) ⊆ L.positions := by
      rw [hS]
      exact Finset.empty_subset _
    have hC : L.contractWith ∅ Term.var = L.subst Term.var := by
      simp only [PlacedList.contractWith, PlacedList.subst, hS, Finset.sdiff_empty]
    rw [hiddenCount_mk_of_principal hN hθ, PlacedList.hiddenCountWith, hC, Finset.sdiff_self,
      Finset.card_empty]

/-- **Theorem 6.14(1), the identity** `hid(C, N ∪ N') = hid(C, N) + hid(C ⋆ N, N')`, for sets of
pairs `N` and `N'` on disjoint positions along whose union `C` contracts, with `C ⋆ N = D`: read
with a principal unifier `θ` of the equations of `N` and a tidy principal unifier `ρ` of those of
`N'` in `C ⋆ N`, whose composite `θρ` is a principal unifier of the equations of `N ∪ N'` (Paper I's
Fact "Staged unification"(2), `Principal.compose_append`), the identity is
`hiddenCountWith_union`. -/
theorem hiddenCount_union {C D : PlacedConfiguration Symbol Pos} {N N' : Finset (Sym2 Pos)}
    (h : Disjoint (pairSupport N) (pairSupport N')) (hD : C.contract N = some D)
    (hU : (C.contract (N ∪ N')).isSome) :
    C.hiddenCount (N ∪ N') = C.hiddenCount N + D.hiddenCount N' := by
  induction C using ind with
  | h L =>
    rw [contract_mk] at hD hU
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hU
    obtain ⟨hUsub, θU, hθU, -⟩ := PlacedList.eq_of_contractRep_eq_some hE
    have hsolves : ∀ ρ, Solves (L.equations (N ∪ N')) ρ ↔
        Solves (L.equations N ++ L.equations N') ρ :=
      solves_congr_mem fun _ => PlacedList.mem_equations_union
    have hN' : pairSupport N' ⊆ L.positions := fun p hp =>
      hUsub (by rw [pairSupport_union]; exact Finset.mem_union_right _ hp)
    obtain ⟨hN, θ, hθ, rfl⟩ := PlacedList.eq_of_contractRep_eq_some hD
    have heq : (L.contractWith N θ).equations N' = transform θ (L.equations N') :=
      L.equations_subst θ N'
    have hN'M : pairSupport N' ⊆ (L.contractWith N θ).positions := fun p hp =>
      Finset.mem_sdiff.2 ⟨hN' hp, Finset.disjoint_right.1 h hp⟩
    have hs' : ∃ ν, Solves ((L.contractWith N θ).equations N') ν := by
      rw [heq]
      exact hθ.solvable_append_iff.1 ⟨θU, (hsolves θU).1 hθU.1⟩
    obtain ⟨ρ, hρ, ht⟩ := exists_tidy_principal hs'
    have hρ' : Principal (transform θ (L.equations N')) ρ := by
      rw [← heq]
      exact hρ
    have hcomp : Principal (L.equations (N ∪ N')) (compose θ ρ) :=
      (principal_congr_mem (fun _ => PlacedList.mem_equations_union) _).2
        (hθ.compose_append hρ')
    rw [hiddenCount_mk_of_principal hUsub hcomp, hiddenCount_mk_of_principal hN hθ,
      hiddenCount_mk_of_principal hN'M hρ]
    exact PlacedList.hiddenCountWith_union hN'M ht

end PlacedConfiguration

/-! ## `hid(C, N)` for labelled configurations -/

namespace PlacedLabelledConfiguration

variable {Pos : Type v} [DecidableEq Pos]

/-- **`hid(C, N)`** for a labelled configuration (Section 6.2): that of its values. -/
noncomputable def hiddenCount (C : PlacedLabelledConfiguration Symbol Pos)
    (N : Finset (Sym2 Pos)) : ℕ :=
  C.values.hiddenCount N

/-- A transport keeps `hid`: `hid(πC, πN) = hid(C, N)`. -/
theorem hiddenCount_smul (π : Equiv.Perm Pos) (C : PlacedLabelledConfiguration Symbol Pos)
    (N : Finset (Sym2 Pos)) : (π • C).hiddenCount (N.image (Sym2.map π)) = C.hiddenCount N :=
  PlacedConfiguration.hiddenCount_smul π C.values N

/-- `hid(C C', N) = hid(C, N)` when `C` and `C'` have disjoint positions and the pairs of `N` lie
in the positions of `C`. -/
theorem hiddenCount_mul {C C' : PlacedLabelledConfiguration Symbol Pos} {N : Finset (Sym2 Pos)}
    (hd : Disjoint C.positions C'.positions) (hN : pairSupport N ⊆ C.positions) :
    (C * C').hiddenCount N = C.hiddenCount N :=
  PlacedConfiguration.hiddenCount_mul hd hN

/-- `hid(C, ∅) = 0`. -/
theorem hiddenCount_empty (C : PlacedLabelledConfiguration Symbol Pos) : C.hiddenCount ∅ = 0 :=
  PlacedConfiguration.hiddenCount_empty C.values

/-- **Theorem 6.14(1), the identity** `hid(C, N ∪ N') = hid(C, N) + hid(C ⋆ N, N')` for labelled
configurations, an equality of natural numbers: for sets of pairs `N` and `N'` on disjoint
positions along whose union `C` contracts, with `C ⋆ N = D`. -/
theorem hiddenCount_union {C D : PlacedLabelledConfiguration Symbol Pos}
    {N N' : Finset (Sym2 Pos)} (h : Disjoint (pairSupport N) (pairSupport N'))
    (hD : C.contract N = some D) (hU : (C.contract (N ∪ N')).isSome) :
    C.hiddenCount (N ∪ N') = C.hiddenCount N + D.hiddenCount N' := by
  obtain ⟨hE, -⟩ := eq_residual_of_contract_eq_some hD
  refine PlacedConfiguration.hiddenCount_union h hE ?_
  rw [← map_values_contract, Option.isSome_map]
  exact hU

end PlacedLabelledConfiguration

end Contraction
