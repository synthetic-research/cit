import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.Codes
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.TensorPlacements
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.WireFans
import TranscendentalSyntaxMathlib.Lists.AtOne.Cfg.WiresAlong

/-!
# The encoder and the averaged decoder of every interface without `b`

Paper III (Logic) at main 3bba7dd3: the codes of the size lists of Definition 7.9 (LOG-095), the
encoder `enc(R)` and the averaged decoder `adec(R)` of Section 8, before Theorem 8.7 (LOG-132),
for every interface `R` without the symbol `b`, and, for them, `adec(R) ∘ enc(R) = id_R`, the
first half of the first sentence of Theorem 8.7 (2), by Step 7 (a) of the proof. Here `{b}` is
the interface `InterfaceCfg.positive b`, with the sign `+`, and `nil` is the symbol of the empty
list. In diagrammatic order, `f ≫ g` is the paper's `g ∘ f`.

* **Size lists and their codes.** A size list `n` gives each symbol `a` of `R` a number `n a`;
  its places are the pairs `(a, j)` with `j < n a` (`CfgCodes.Place`), numbered from `0`
  (`CfgCodes.numbering`). The code `c_n(t) := lst(lst(t_{a,1}, …, t_{a,n_a}) : a)` lists the
  symbols in the order of `Finset.univ.toList` (`CfgCodes.sizeCode`). Two codes unify only if
  their size lists are equal (`CfgCodes.eq_of_subst_sizeCode_eq`), and then as their terms do
  (`CfgCodes.subst_sizeCode_eq_iff`); the code of `t` against the code of fresh variables `y` has
  the principal unifier `y_p ↦ t_p` (`CfgCodes.principal_sizeCode`).
* **The encoder and the averaged decoder** (`CfgCodes.enc`, `CfgCodes.adec`): read in `Sym`,
  `enc = ∑_n [a^∓(y_p) : p, b⁺(c_n(y))]` and `adec = ∑_n (1/|G_n|) [b⁻(c_n(y)), a^±(y_p) : p]`,
  summed over the size lists, with `|G_n| = ∏_a n_a!` and `a^±` the symbol `a` with its sign in
  `R` (`CfgCodes.encSum`, `CfgCodes.adecSum`, `CfgCodes.toSym_enc`, `CfgCodes.toSym_adec`).
* **Step 7 (a).** An encoder clause with the size list `n` against a decoder clause with the size
  list `m`, the decoder on a copy of `R`, gives on `b` the wires `W^n = ∏_a W_a^{n_a}` from `R`
  to the copy when `n = m`, and nothing otherwise
  (`CfgCodes.expectCount_encClause_mul_adecClause`). As `∏_a ∑_j x_{a,j} = ∑_n ∏_a x_{a,n_a}`
  (`CfgSeries.prod_tsum`), the identity `e^{w_R} = ∏_a e^{W_a}` is `∑_n W^n / ∏_a n_a!`, which
  is the composite: `enc ≫ adec = 𝟙`, for `Sym` infinite (`CfgCodes.enc_comp_adec`). The
  decoder is read on the copy through the extension of the copy to a map of the symbols
  (`InterfaceCfg.toSym_eq_relabel`).

Not here: Step 7 (b), `enc(R) ∘ adec(R) = symm(R)`, the second half of the first sentence of
Theorem 8.7 (2), for any interface (`Lists/AtOne/Cfg/Encoders.lean` proves it for at most one
symbol, for its own `encSingle`, `adecSingle`, `encEmpty` and `adecEmpty`, which are not
identified here with `CfgCodes.enc` and `CfgCodes.adec`); the interfaces that contain `b`; and
the second sentence of Theorem 8.7 (2), which needs `χ_1` and Kar(Cfg).

Package declarations used: `Logic.sumElimEmbedding` (from `ExecutionRules/Rules.lean`);
`CfgCodes.code`, `CfgCodes.code_inj`, `CfgCodes.eq_of_smul_single_ne_zero`,
`CfgCodes.expectCount_linkFamily`, `CfgCodes.expectCount_linkFamily_eq_zero`,
`CfgCodes.expect_tsum_tsum`, `CfgCodes.mem_vars_list`, `CfgCodes.ofFamily_rename_injective`,
`CfgCodes.relabel_tsum_smul_single`, `CfgCodes.subst_code` (from `Lists/AtOne/Cfg/Codes.lean`);
`CfgSeries.expect`, `CfgSeries.ofCount_single`, `expectCount`, `Configuration.heads_ofFamily` (from
`Lists/AtOne/Cfg/Expectation.lean`); `InterfaceCfg`, `InterfaceCfg.homEquiv`, `InterfaceCfg.of`,
`InterfaceCfg.positive`, `InterfaceCfg.toSym`, `InterfaceCfg.toSym_injective` (from
`Lists/AtOne/Cfg/Interfaces.lean`); `InterfaceCfg.toSym_comp_at` (from
`Lists/AtOne/Cfg/Placements.lean`); `CfgSeries`, `CfgSeries.exists_of_tsum_ne_zero`,
`CfgSeries.exp_single`, `CfgSeries.exp_sum`, `CfgSeries.mul_smul'`, `CfgSeries.mul_tsum`,
`CfgSeries.single`, `CfgSeries.single_mul_single`, `CfgSeries.single_one_one`,
`CfgSeries.smul_mul'`, `CfgSeries.toSeries`, `CfgSeries.tsum_mul`, `CfgSeries.tsum_prod` (from
`Lists/AtOne/Cfg/Product.lean`); `CfgSeries.relabel` (from `Lists/AtOne/Cfg/Relabelling.lean`);
`InterfaceCfg.extend_apply_of_ne`, `InterfaceCfg.extend_apply_placement`,
`InterfaceCfg.toSym_eq_relabel` (from `Lists/AtOne/Cfg/TensorPlacements.lean`);
`CfgWires.ofFamily_wireFamily`, `CfgWires.wireFamily` (from `Lists/AtOne/Cfg/WireFans.lean`);
`CfgWires.unifier`, `CfgWires.unifier_apply`, `CfgWires.unifier_apply_of_not_mem`,
`CfgWires.wireConfiguration`, `Configuration.relabel_ofFamily` (from `Lists/AtOne/Cfg/Wires.lean`);
`InterfaceCfg.toSym_id_at` (from `Lists/AtOne/Cfg/WiresAlong.lean`); `Interface`, `Interface.dual`,
`Interface.exists_embedding_avoid`, `Interface.place`, `Interface.range_subtype`, the field
`Interface.sign`, `Interface.signed`, the field `Interface.symbols` (from
`Lists/AtOne/Prog/Interfaces.lean`); `Configuration.relabel` (from `Lists/AtOne/Relabelling.lean`);
`Series.LiesOn` (from `Lists/AtOne/Series.lean`); `IsLiteralOn` (from
`Lists/ConfigurationAlgebra/Algebra.lean`); `Configuration`, `Configuration.FVarOf`,
`Configuration.ofFamily`, `Configuration.ofFamily_comp_equiv`, `Configuration.ofFamily_sum_elim`
(from `Lists/ConfigurationAlgebra/Configuration.lean`); `Item.head`, `Term.subst_eq_self` (from
`Lists/ConfigurationAlgebra/Matching.lean`).

Core declarations used: `FiniteUnification.Principal`, `Item`, `Item.literal`, `Item.vars`, `Sign`,
`Sign.flip`, `Sign.neg`, `Sign.pos`, `Term`, `Term.list`, `Term.rename`, `Term.subst`,
`Term.subst_var`, `Term.var`, `Term.vars`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne

open TranscendentalSyntax FiniteUnification CategoryTheory Contraction.Logic
open Function (Embedding)
open scoped ENNReal

universe u

namespace CfgSeries

/-! ## Products of sums of series -/

variable {S : Type u}

/-- The product of finitely many series of one configuration each, with weights: the product of
the weights times the series of the product of the configurations. -/
theorem prod_smul_single {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0∞) (K : κ → Configuration S) :
    ∏ x ∈ s, w x • CfgSeries.single (K x) 1 =
      (∏ x ∈ s, w x) • CfgSeries.single (∏ x ∈ s, K x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.prod_empty, one_smul,
      CfgSeries.single_one_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, ih,
      CfgSeries.smul_mul', CfgSeries.mul_smul', CfgSeries.single_mul_single, one_mul, smul_smul]

/-- A product of `k` sums of series is the sum, over the lists of `k` indices, of the products of
their terms. -/
theorem prod_tsum_fin : ∀ {k : ℕ} (f : Fin k → ℕ → CfgSeries S),
    ∏ i, ∑' j, f i j = ∑' n : Fin k → ℕ, ∏ i, f i (n i)
  | 0, f => by
    rw [tsum_eq_single (fun i : Fin 0 => i.elim0) fun n hn => (hn (funext fun i => i.elim0)).elim,
      Fin.prod_univ_zero, Fin.prod_univ_zero]
  | k + 1, f => by
    have h1 : ∑' n : Fin (k + 1) → ℕ, ∏ i, f i (n i) =
        ∑' p : ℕ × (Fin k → ℕ), f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := by
      refine ((Fin.consEquiv fun _ => ℕ).tsum_eq (fun n => ∏ i, f i (n i))).symm.trans
        (tsum_congr fun p => ?_)
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [h1, CfgSeries.tsum_prod, Fin.prod_univ_succ, prod_tsum_fin (fun i => f i.succ),
      CfgSeries.tsum_mul]
    exact tsum_congr fun j => CfgSeries.mul_tsum _ _

/-- **A product of finitely many sums of series** is the sum, over the families of indices, of
the products of their terms: `∏_a ∑_j x_{a,j} = ∑_n ∏_a x_{a,n_a}`. -/
theorem prod_tsum {κ : Type*} [Fintype κ] (f : κ → ℕ → CfgSeries S) :
    ∏ a, ∑' j, f a j = ∑' n : κ → ℕ, ∏ a, f a (n a) := by
  classical
  let e := Fintype.equivFin κ
  rw [← e.symm.prod_comp, prod_tsum_fin]
  refine Eq.trans (tsum_congr fun m => ?_)
    ((e.symm.arrowCongr (Equiv.refl ℕ)).tsum_eq fun n => ∏ a, f a (n a))
  rw [← e.prod_comp]
  simp [Equiv.arrowCongr_apply]

end CfgSeries

namespace CfgCodes

/-! ## Codes of size lists -/

section SizeCodes

variable {Sym : Type u} (nil : Sym) {ι : Type*} [Fintype ι]

/-- The places of a size list `n` over the symbols `ι`: a symbol `a` and an index `j < n a`. -/
abbrev Place (n : ι → ℕ) : Type _ :=
  Σ a : ι, Fin (n a)

/-- **The code of a size list** (Paper III at main 3bba7dd3, Definition 7.9, LOG-095):
`c_n(t) := lst(lst(t_{a,1}, …, t_{a,n_a}) : a)`, the symbols in the order of
`Finset.univ.toList`. -/
noncomputable def sizeCode {n : ι → ℕ} (t : Place n → Term Sym) : Term Sym :=
  code nil ((Finset.univ : Finset ι).toList.map fun a => List.ofFn fun j : Fin (n a) => t ⟨a, j⟩)

/-- A substitution acts on the code of a size list term by term. -/
theorem subst_sizeCode (θ : ℕ → Term Sym) {n : ι → ℕ} (t : Place n → Term Sym) :
    (sizeCode nil t).subst θ = sizeCode nil fun p => (t p).subst θ := by
  rw [sizeCode, subst_code, sizeCode, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, List.map_ofFn, Function.comp_def]

/-- Renaming the variables of the code of a size list renames its terms. -/
theorem rename_sizeCode (f : ℕ → ℕ) {n : ι → ℕ} (t : Place n → Term Sym) :
    (sizeCode nil t).rename f = sizeCode nil fun p => (t p).rename f :=
  subst_sizeCode nil _ t

/-- Codes of size lists unify only for equal size lists. -/
theorem eq_of_subst_sizeCode_eq {θ : ℕ → Term Sym} {n m : ι → ℕ} {t : Place n → Term Sym}
    {t' : Place m → Term Sym} (h : (sizeCode nil t).subst θ = (sizeCode nil t').subst θ) :
    n = m := by
  rw [subst_sizeCode, subst_sizeCode, sizeCode, sizeCode, code_inj, List.map_inj_left] at h
  funext a
  simpa using congrArg List.length (h a (Finset.mem_toList.2 (Finset.mem_univ a)))

/-- Codes of one size list unify as their terms do. -/
theorem subst_sizeCode_eq_iff {θ : ℕ → Term Sym} {n : ι → ℕ} {t t' : Place n → Term Sym} :
    (sizeCode nil t).subst θ = (sizeCode nil t').subst θ ↔
      ∀ p, (t p).subst θ = (t' p).subst θ := by
  rw [subst_sizeCode, subst_sizeCode, sizeCode, sizeCode, code_inj, List.map_inj_left]
  constructor
  · rintro h ⟨a, j⟩
    exact congrFun (List.ofFn_inj.1 (h a (Finset.mem_toList.2 (Finset.mem_univ a)))) j
  · intro h a _
    exact List.ofFn_inj.2 (funext fun j => h ⟨a, j⟩)

/-- The variables of the code of a size list are those of its terms. -/
theorem mem_vars_sizeCode {x : ℕ} {n : ι → ℕ} {t : Place n → Term Sym} :
    x ∈ (sizeCode nil t).vars ↔ ∃ p, x ∈ (t p).vars := by
  rw [sizeCode, code, mem_vars_list]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hs
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
    obtain ⟨u, hu, hxu⟩ := (mem_vars_list nil).1 hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    exact ⟨⟨a, j⟩, hxu⟩
  · rintro ⟨⟨a, j⟩, hx⟩
    refine ⟨Term.list nil (List.ofFn fun j : Fin (n a) => t ⟨a, j⟩),
      List.mem_map.2 ⟨_, List.mem_map.2 ⟨a, Finset.mem_toList.2 (Finset.mem_univ a), rfl⟩, rfl⟩,
      (mem_vars_list nil).2 ⟨t ⟨a, j⟩, List.mem_ofFn.2 ⟨j, rfl⟩, hx⟩⟩

/-- **The unifier of two codes of one size list**: the code of `t` against the code of fresh
variables `y_p = v p` has the principal unifier `y_p ↦ t p`. -/
theorem principal_sizeCode {n : ι → ℕ} (t : Place n → Term Sym) {v : Place n → ℕ}
    (hv : Function.Injective v) (ht : ∀ p, ∀ x ∈ (t p).vars, x ∉ Set.range v) :
    Principal [(sizeCode nil t, sizeCode nil fun p => .var (v p))]
      (CfgWires.unifier t v (Equiv.refl _)) := by
  have hfix : ∀ p, (t p).subst (CfgWires.unifier t v (Equiv.refl _)) = t p := fun p =>
    Contraction.Term.subst_eq_self fun x hx => CfgWires.unifier_apply_of_not_mem _ (ht p x hx)
  have hwire : ∀ p, CfgWires.unifier t v (Equiv.refl _) (v p) = t p :=
    CfgWires.unifier_apply hv _
  refine ⟨fun q hq => ?_, fun ρ hρ => ⟨ρ, fun x => ?_⟩⟩
  · rw [List.mem_singleton] at hq
    subst hq
    exact (subst_sizeCode_eq_iff nil (t := t) (t' := fun p => .var (v p))).2 fun p => by
      rw [hfix, Term.subst_var, hwire]
  · have h := (subst_sizeCode_eq_iff nil (t := t) (t' := fun p => .var (v p))).1
      (hρ _ (List.mem_singleton_self _))
    by_cases hx : x ∈ Set.range v
    · obtain ⟨p, rfl⟩ := hx
      rw [hwire]
      have hp := h p
      rw [Term.subst_var] at hp
      exact hp.symm
    · rw [CfgWires.unifier_apply_of_not_mem _ hx, Term.subst_var]

/-- The places of a size list, numbered from `0`. -/
noncomputable def placeEquiv (n : ι → ℕ) : Place n ≃ Fin (Fintype.card (Place n)) := by
  classical
  exact Fintype.equivFin _

/-- The variable `y_p` of the place `p` of a clause: its number. -/
noncomputable def numbering (n : ι → ℕ) (p : Place n) : ℕ :=
  placeEquiv n p

/-- Distinct places have distinct variables. -/
theorem numbering_injective (n : ι → ℕ) : Function.Injective (numbering n) :=
  fun _ _ h => (placeEquiv n).injective (Fin.ext h)

/-- The variables of the places are below the number of places. -/
theorem numbering_lt (n : ι → ℕ) (p : Place n) : numbering n p < Fintype.card (Place n) :=
  (placeEquiv n p).isLt

end SizeCodes

/-! ## The clauses of the encoder and of the averaged decoder -/

section Clauses

variable {Sym : Type u} (nil : Sym) {ι : Type*} [Fintype ι]

/-- **The clause of the encoder** for the size list `n`: `[a^∓(y_p) : p, b⁺(c_n(y))]`, a literal
of the symbol `sym a` with the opposite of its sign `sg a` at each place `p = (a, j)`, with the
variable `y_p = v p`. -/
noncomputable def encClause (b : Sym) (sym : ι → Sym) (sg : ι → Sign) {n : ι → ℕ}
    (v : Place n → ℕ) : Place n ⊕ Unit → Item Sym :=
  Sum.elim (fun p => .literal ⟨(sg p.1).flip, sym p.1, .var (v p)⟩)
    fun _ => .literal ⟨.pos, b, sizeCode nil fun p => .var (v p)⟩

/-- **The clause of the averaged decoder** for the size list `n`: `[b⁻(c_n(y)), a^±(y_p) : p]`. -/
noncomputable def adecClause (b : Sym) (sym : ι → Sym) (sg : ι → Sign) {n : ι → ℕ}
    (v : Place n → ℕ) : Place n ⊕ Unit → Item Sym :=
  Sum.elim (fun p => .literal ⟨sg p.1, sym p.1, .var (v p)⟩)
    fun _ => .literal ⟨.neg, b, sizeCode nil fun p => .var (v p)⟩

/-- Renaming the variables of an encoder clause injectively keeps its configuration. -/
theorem ofFamily_encClause_comp (b : Sym) (sym : ι → Sym) (sg : ι → Sign) {n : ι → ℕ}
    (v : Place n → ℕ) {f : ℕ → ℕ} (hf : Function.Injective f) :
    Configuration.ofFamily (encClause nil b sym sg fun p => f (v p)) =
      Configuration.ofFamily (encClause nil b sym sg v) := by
  rw [← ofFamily_rename_injective hf (encClause nil b sym sg v)]
  congr 1
  funext x
  rcases x with p | ⟨⟩
  · rfl
  · show _ = Item.literal ⟨.pos, b, (sizeCode nil fun p => .var (v p)).subst fun y => .var (f y)⟩
    rw [subst_sizeCode]
    rfl

/-- Renaming the variables of a decoder clause injectively keeps its configuration. -/
theorem ofFamily_adecClause_comp (b : Sym) (sym : ι → Sym) (sg : ι → Sign) {n : ι → ℕ}
    (v : Place n → ℕ) {f : ℕ → ℕ} (hf : Function.Injective f) :
    Configuration.ofFamily (adecClause nil b sym sg fun p => f (v p)) =
      Configuration.ofFamily (adecClause nil b sym sg v) := by
  rw [← ofFamily_rename_injective hf (adecClause nil b sym sg v)]
  congr 1
  funext x
  rcases x with p | ⟨⟩
  · rfl
  · show _ = Item.literal ⟨.neg, b, (sizeCode nil fun p => .var (v p)).subst fun y => .var (f y)⟩
    rw [subst_sizeCode]
    rfl

/-- Relabelling an encoder clause relabels `b` and the symbols. -/
theorem relabel_encClause (ρ : Sym → Sym) (b : Sym) (sym : ι → Sym) (sg : ι → Sign)
    {n : ι → ℕ} (v : Place n → ℕ) :
    (Configuration.ofFamily (encClause nil b sym sg v)).relabel ρ =
      Configuration.ofFamily (encClause nil (ρ b) (fun a => ρ (sym a)) sg v) := by
  rw [Configuration.relabel_ofFamily]
  congr 1
  funext x
  rcases x with p | ⟨⟩ <;> rfl

/-- Relabelling a decoder clause relabels `b` and the symbols. -/
theorem relabel_adecClause (ρ : Sym → Sym) (b : Sym) (sym : ι → Sym) (sg : ι → Sign)
    {n : ι → ℕ} (v : Place n → ℕ) :
    (Configuration.ofFamily (adecClause nil b sym sg v)).relabel ρ =
      Configuration.ofFamily (adecClause nil (ρ b) (fun a => ρ (sym a)) sg v) := by
  rw [Configuration.relabel_ofFamily]
  congr 1
  funext x
  rcases x with p | ⟨⟩ <;> rfl

/-- Every variable of an encoder clause is one of the `v p`. -/
theorem fVarOf_encClause {b : Sym} {sym : ι → Sym} {sg : ι → Sign} {n : ι → ℕ}
    {v : Place n → ℕ} {x : ℕ} (h : Configuration.FVarOf x (encClause nil b sym sg v)) :
    x ∈ Set.range v := by
  obtain ⟨i, hi⟩ := h
  rcases i with p | ⟨⟩
  · simp only [encClause, Sum.elim_inl, Item.vars, Term.vars, List.mem_singleton] at hi
    exact ⟨p, hi.symm⟩
  · simp only [encClause, Sum.elim_inr, Item.vars] at hi
    obtain ⟨p, hp⟩ := (mem_vars_sizeCode nil).1 hi
    simp only [Term.vars, List.mem_singleton] at hp
    exact ⟨p, hp.symm⟩

/-- Every variable of a decoder clause is one of the `v p`. -/
theorem fVarOf_adecClause {b : Sym} {sym : ι → Sym} {sg : ι → Sign} {n : ι → ℕ}
    {v : Place n → ℕ} {x : ℕ} (h : Configuration.FVarOf x (adecClause nil b sym sg v)) :
    x ∈ Set.range v := by
  obtain ⟨i, hi⟩ := h
  rcases i with p | ⟨⟩
  · simp only [adecClause, Sum.elim_inl, Item.vars, Term.vars, List.mem_singleton] at hi
    exact ⟨p, hi.symm⟩
  · simp only [adecClause, Sum.elim_inr, Item.vars] at hi
    obtain ⟨p, hp⟩ := (mem_vars_sizeCode nil).1 hi
    simp only [Term.vars, List.mem_singleton] at hp
    exact ⟨p, hp.symm⟩

/-- **The wires of a size list**: at each place `p = (a, j)`, the wire `[a^∓(y_p), a'^±(y_p)]`
from `sym a` to `sym' a`; with distinct variables, their configuration is
`W^n = ∏_a W_a^{n_a}`. -/
theorem ofFamily_placeWires (sg : ι → Sign) (sym sym' : ι → Sym) (n : ι → ℕ) :
    Configuration.ofFamily
        (Sum.elim (fun p : Place n => Item.literal ⟨(sg p.1).flip, sym p.1, .var (numbering n p)⟩)
          fun p => Item.literal ⟨sg p.1, sym' p.1, .var (numbering n p)⟩) =
      ∏ a, CfgWires.wireConfiguration (sg a) (sym a) (sym' a) ^ n a := by
  have he : (Sum.elim
      (fun p : Place n => Item.literal ⟨(sg p.1).flip, sym p.1, .var (numbering n p)⟩)
      fun p => Item.literal ⟨sg p.1, sym' p.1, .var (numbering n p)⟩) =
      CfgWires.wireFamily (fun l => sg ((placeEquiv n).symm l).1)
        (fun l => sym ((placeEquiv n).symm l).1) (fun l => sym' ((placeEquiv n).symm l).1) 0 ∘
        Equiv.sumCongr (placeEquiv n) (placeEquiv n) := by
    funext x
    rcases x with p | p <;> simp [CfgWires.wireFamily, numbering]
  rw [he, Configuration.ofFamily_comp_equiv, CfgWires.ofFamily_wireFamily,
    Equiv.prod_comp (placeEquiv n).symm (fun p : Place n =>
      CfgWires.wireConfiguration (sg p.1) (sym p.1) (sym' p.1)),
    Fintype.prod_sigma]
  simp

end Clauses

/-! ## Step 7 (a): one encoder clause against one decoder clause -/

section Count

variable {Sym : Type u} (nil : Sym) {ι : Type*} [Fintype ι]

/-- **Step 7 (a), one configuration** (Paper III at main 3bba7dd3, proof of Theorem 8.7,
LOG-132): an encoder clause with the size list `n` against a decoder clause with the size list
`m`, the decoder on a copy `sym'` of the symbols, gives on `b` the wires
`W^n = ∏_a [a^∓(y), a'^±(y)]^{n_a}` when `n = m`, and nothing otherwise. -/
theorem expectCount_encClause_mul_adecClause {b : Sym} {sym sym' : ι → Sym} (sg : ι → Sign)
    (hb : ∀ a, sym a ≠ b) (hb' : ∀ a, sym' a ≠ b) (n m : ι → ℕ) :
    expectCount {b} (Configuration.ofFamily (encClause nil b sym sg (numbering n)) *
        Configuration.ofFamily (adecClause nil b sym' sg (numbering m))) =
      if n = m then
        Finsupp.single (∏ a, CfgWires.wireConfiguration (sg a) (sym a) (sym' a) ^ n a) 1
      else 0 := by
  classical
  have hshift := ofFamily_adecClause_comp nil b sym' sg (numbering m)
    (f := fun x => Fintype.card (Place n) + x) fun x y h => by simpa using h
  have hap : ∀ x, Configuration.FVarOf x (encClause nil b sym sg (numbering n)) →
      ¬Configuration.FVarOf x
        (adecClause nil b sym' sg fun q => Fintype.card (Place n) + numbering m q) := by
    intro x hx hx'
    obtain ⟨p, rfl⟩ := fVarOf_encClause nil hx
    obtain ⟨q, hq⟩ := fVarOf_adecClause nil hx'
    have := numbering_lt n p
    simp only at hq
    omega
  rw [← hshift, ← Configuration.ofFamily_sum_elim hap]
  have hf : ∀ p : Place n,
      ¬IsLiteralOn {b} (Item.literal ⟨(sg p.1).flip, sym p.1, .var (numbering n p)⟩) :=
    fun p => hb p.1
  have hg : ∀ q : Place m, ¬IsLiteralOn {b}
      (Item.literal ⟨sg q.1, sym' q.1, .var (Fintype.card (Place n) + numbering m q)⟩) :=
    fun q => hb' q.1
  split_ifs with hnm
  · subst hnm
    have hinj : Function.Injective fun p : Place n => Fintype.card (Place n) + numbering n p :=
      fun p q h => numbering_injective n (by simpa using h)
    have hθ := principal_sizeCode nil (fun p : Place n => (.var (numbering n p) : Term Sym))
      hinj fun p x hx ⟨q, hq⟩ => by
        simp only [Term.vars, List.mem_singleton] at hx
        have := numbering_lt n p
        simp only at hq
        omega
    refine (expectCount_linkFamily hf hg hθ).trans ?_
    congr 1
    rw [← ofFamily_placeWires sg sym sym' n]
    congr 1
    funext x
    rcases x with p | p
    · show Item.literal ⟨(sg p.1).flip, sym p.1, CfgWires.unifier _ _ _ (numbering n p)⟩ =
        Item.literal ⟨(sg p.1).flip, sym p.1, .var (numbering n p)⟩
      rw [CfgWires.unifier_apply_of_not_mem _ fun ⟨q, hq⟩ => by
        have := numbering_lt n p
        simp only at hq
        omega]
    · show Item.literal ⟨sg p.1, sym' p.1,
          CfgWires.unifier _ _ _ (Fintype.card (Place n) + numbering n p)⟩ =
        Item.literal ⟨sg p.1, sym' p.1, .var (numbering n p)⟩
      rw [CfgWires.unifier_apply (t := fun p : Place n => (.var (numbering n p) : Term Sym))
        (v := fun p : Place n => Fintype.card (Place n) + numbering n p) hinj _ p]
      rfl
  · exact expectCount_linkFamily_eq_zero hf hg fun ρ h => hnm (eq_of_subst_sizeCode_eq nil h)

end Count

/-! ## The series and the morphisms -/

section Morphisms

variable {Sym : Type u} (nil : Sym) {ι : Type*} [Fintype ι]

/-- **The encoder** (Paper III at main 3bba7dd3, Section 8, before Theorem 8.7):
`enc = ∑_n [a^∓(y_p) : p, b⁺(c_n(y))]` over the size lists `n`, read in `Sym`. -/
noncomputable def encSum (b : Sym) (sym : ι → Sym) (sg : ι → Sign) : CfgSeries Sym :=
  ∑' n : ι → ℕ, CfgSeries.single
    (Configuration.ofFamily (encClause nil b sym sg (numbering n))) 1

/-- **The averaged decoder**: `adec = ∑_n (1/|G_n|) [b⁻(c_n(y)), a^±(y_p) : p]`, with
`|G_n| = ∏_a n_a!`, read in `Sym`. -/
noncomputable def adecSum (b : Sym) (sym : ι → Sym) (sg : ι → Sign) : CfgSeries Sym :=
  ∑' n : ι → ℕ, (∏ a, ((n a).factorial : ℝ≥0∞))⁻¹ • CfgSeries.single
    (Configuration.ofFamily (adecClause nil b sym sg (numbering n))) 1

/-- Relabelling the encoder relabels `b` and the symbols. -/
theorem relabel_encSum (ρ : Sym → Sym) (b : Sym) (sym : ι → Sym) (sg : ι → Sign) :
    CfgSeries.relabel ρ (encSum nil b sym sg) = encSum nil (ρ b) (fun a => ρ (sym a)) sg := by
  have h := relabel_tsum_smul_single ρ (fun _ : ι → ℕ => (1 : ℝ≥0∞))
    fun n => Configuration.ofFamily (encClause nil b sym sg (numbering n))
  simp only [one_smul] at h
  unfold encSum
  rw [h]
  exact tsum_congr fun n => by rw [relabel_encClause]

/-- Relabelling the averaged decoder relabels `b` and the symbols. -/
theorem relabel_adecSum (ρ : Sym → Sym) (b : Sym) (sym : ι → Sym) (sg : ι → Sign) :
    CfgSeries.relabel ρ (adecSum nil b sym sg) = adecSum nil (ρ b) (fun a => ρ (sym a)) sg := by
  unfold adecSum
  rw [relabel_tsum_smul_single]
  exact tsum_congr fun n => by rw [relabel_adecClause]

/-- `R` and `{b}` have no common symbol when `b ∉ R`. -/
theorem disjoint_positive {b : Sym} {R : Interface Sym} (hb : b ∉ R.symbols) :
    Disjoint R.symbols (InterfaceCfg.positive b).symbols :=
  Finset.disjoint_singleton_right.2 hb

/-- The encoder of `R` lies on `R* ⊗ {b}`. -/
theorem liesOn_encSum (b : Sym) (R : Interface Sym) :
    (CfgSeries.toSeries (encSum nil b (fun a : R.symbols => (a : Sym)) R.sign)).LiesOn
      (R.dual.signed ∪ (InterfaceCfg.positive b).signed) := by
  intro E hE p hp
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hE
  have hE' : E = _ := eq_of_smul_single_ne_zero (w := 1) (by rwa [one_smul])
  subst hE'
  rw [Configuration.heads_ofFamily] at hp
  obtain ⟨x, hx⟩ := hp
  rcases x with q | ⟨⟩
  · simp only [encClause, Sum.elim_inl, Item.head, Option.some.injEq] at hx
    subst hx
    exact .inl ⟨q.1.2, rfl⟩
  · simp only [encClause, Sum.elim_inr, Item.head, Option.some.injEq] at hx
    subst hx
    exact .inr ⟨Finset.mem_singleton_self b, rfl⟩

/-- The averaged decoder of `R` lies on `{b}* ⊗ R`. -/
theorem liesOn_adecSum (b : Sym) (R : Interface Sym) :
    (CfgSeries.toSeries (adecSum nil b (fun a : R.symbols => (a : Sym)) R.sign)).LiesOn
      ((InterfaceCfg.positive b).dual.signed ∪ R.signed) := by
  intro E hE p hp
  obtain ⟨n, hn⟩ := CfgSeries.exists_of_tsum_ne_zero hE
  have hE' := eq_of_smul_single_ne_zero hn
  subst hE'
  rw [Configuration.heads_ofFamily] at hp
  obtain ⟨x, hx⟩ := hp
  rcases x with q | ⟨⟩
  · simp only [adecClause, Sum.elim_inl, Item.head, Option.some.injEq] at hx
    subst hx
    exact .inr ⟨q.1.2, rfl⟩
  · simp only [adecClause, Sum.elim_inr, Item.head, Option.some.injEq] at hx
    subst hx
    exact .inl ⟨Finset.mem_singleton_self b, rfl⟩

/-- **The encoder** `enc(R) : R → {b}` of an interface `R` without `b` (Paper III at main
3bba7dd3, Section 8, before Theorem 8.7). -/
noncomputable def enc (b : Sym) (R : Interface Sym) (hb : b ∉ R.symbols) :
    InterfaceCfg.of R ⟶ InterfaceCfg.of (InterfaceCfg.positive b) :=
  (InterfaceCfg.homEquiv _ _ (disjoint_positive hb)).symm
    ⟨encSum nil b (fun a : R.symbols => (a : Sym)) R.sign, liesOn_encSum nil b R⟩

/-- **The averaged decoder** `adec(R) : {b} → R` of an interface `R` without `b`. -/
noncomputable def adec (b : Sym) (R : Interface Sym) (hb : b ∉ R.symbols) :
    InterfaceCfg.of (InterfaceCfg.positive b) ⟶ InterfaceCfg.of R :=
  (InterfaceCfg.homEquiv _ _ (disjoint_positive hb).symm).symm
    ⟨adecSum nil b (fun a : R.symbols => (a : Sym)) R.sign, liesOn_adecSum nil b R⟩

/-- Read along the symbols themselves, the encoder is `encSum`. -/
theorem toSym_enc (b : Sym) (R : Interface Sym) (hb : b ∉ R.symbols) :
    InterfaceCfg.toSym (Interface.place _ _ (disjoint_positive hb)) (enc nil b R hb) =
      encSum nil b (fun a : R.symbols => (a : Sym)) R.sign :=
  congrArg Subtype.val ((InterfaceCfg.homEquiv _ _ _).apply_symm_apply _)

/-- Read along the symbols themselves, the averaged decoder is `adecSum`. -/
theorem toSym_adec (b : Sym) (R : Interface Sym) (hb : b ∉ R.symbols) :
    InterfaceCfg.toSym (Interface.place _ _ (disjoint_positive hb).symm) (adec nil b R hb) =
      adecSum nil b (fun a : R.symbols => (a : Sym)) R.sign :=
  congrArg Subtype.val ((InterfaceCfg.homEquiv _ _ _).apply_symm_apply _)

/-- **Theorem 8.7 (2), first half of the first sentence, for every interface without `b`**
(Paper III at main 3bba7dd3, LOG-132, by Step 7 (a) of the proof): for `Sym` infinite,
`adec(R) ∘ enc(R) = id_R`, that is `enc ≫ adec = 𝟙 R` in diagrammatic order. -/
theorem enc_comp_adec [Infinite Sym] (b : Sym) (R : Interface Sym) (hb : b ∉ R.symbols) :
    enc nil b R hb ≫ adec nil b R hb = 𝟙 (InterfaceCfg.of R) := by
  classical
  obtain ⟨c, hc⟩ := Interface.exists_embedding_avoid R.symbols (insert b R.symbols)
  have hcR : ∀ x y, Embedding.subtype (· ∈ R.symbols) x ≠ c y := fun x y h =>
    hc y (by rw [← h]; exact Finset.mem_insert_of_mem x.2)
  have hcb : ∀ y, c y ≠ b := fun y h => hc y (by rw [h]; exact Finset.mem_insert_self b _)
  have hRS : ∀ x y, Embedding.subtype (· ∈ R.symbols) x ≠
      Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) y := fun x y h =>
    hb (by rw [← h.trans (Finset.mem_singleton.1 y.2)]; exact x.2)
  have hSQ : ∀ x y, Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols) x ≠ c y :=
    fun x y h => hcb y (h.symm.trans (Finset.mem_singleton.1 x.2))
  have hbR : ∀ a : R.symbols, (a : Sym) ≠ b := fun a h => hb (by rw [← h]; exact a.2)
  apply InterfaceCfg.toSym_injective (sumElimEmbedding _ _ hcR)
  have henc : InterfaceCfg.toSym (sumElimEmbedding _ _ hRS) (enc nil b R hb) =
      encSum nil b (fun a : R.symbols => (a : Sym)) R.sign := toSym_enc nil b R hb
  have hpl : ∀ x, sumElimEmbedding _ _ hSQ x =
      Function.extend (Embedding.subtype (· ∈ R.symbols)) (fun a => c a) id
        (Interface.place _ _ (disjoint_positive hb).symm x) := by
    rintro (x | x)
    · exact (InterfaceCfg.extend_apply_of_ne (Embedding.subtype (· ∈ R.symbols)) (fun a => c a)
        id (Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols)) hRS x).symm
    · exact (InterfaceCfg.extend_apply_placement (Embedding.subtype (· ∈ R.symbols))
        (fun a => c a) id x).symm
  have hadec : InterfaceCfg.toSym (sumElimEmbedding _ _ hSQ) (adec nil b R hb) =
      adecSum nil b (fun a => c a) R.sign := by
    rw [InterfaceCfg.toSym_eq_relabel (Function.extend (Embedding.subtype (· ∈ R.symbols))
      (fun a => c a) id) hpl, toSym_adec, relabel_adecSum]
    congr 1
    · exact InterfaceCfg.extend_apply_of_ne (Embedding.subtype (· ∈ R.symbols)) (fun a => c a) id
        (Embedding.subtype (· ∈ (InterfaceCfg.positive b).symbols)) hRS
        ⟨b, Finset.mem_singleton_self b⟩
    · funext a
      exact InterfaceCfg.extend_apply_placement (Embedding.subtype (· ∈ R.symbols))
        (fun a => c a) id a
  have hinv : ∀ n : R.symbols → ℕ, (∏ a, ((n a).factorial : ℝ≥0∞))⁻¹ =
      ∏ a, ((n a).factorial : ℝ≥0∞)⁻¹ := fun n =>
    ENNReal.prod_inv_distrib fun i _ j _ _ =>
      Or.inl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  have hid : InterfaceCfg.toSym (sumElimEmbedding _ _ hcR) (𝟙 (InterfaceCfg.of R)) =
      ∑' n : R.symbols → ℕ, (∏ a, ((n a).factorial : ℝ≥0∞))⁻¹ •
        CfgSeries.single (∏ a, CfgWires.wireConfiguration (R.sign a) (a : Sym) (c a) ^ n a) 1 := by
    rw [InterfaceCfg.toSym_id_at, CfgSeries.exp_sum]
    simp_rw [CfgSeries.exp_single]
    rw [CfgSeries.prod_tsum]
    simp_rw [CfgSeries.prod_smul_single, hinv]
    rfl
  rw [InterfaceCfg.toSym_comp_at _ _ _ hRS hcR hSQ, henc, hadec, hid, Interface.range_subtype]
  show CfgSeries.expect ((({b} : Finset Sym)) : Set Sym) _ = _
  rw [Finset.coe_singleton]
  unfold encSum adecSum
  rw [CfgSeries.tsum_mul]
  simp_rw [CfgSeries.mul_tsum, CfgSeries.mul_smul', CfgSeries.single_mul_single, one_mul]
  rw [expect_tsum_tsum]
  refine tsum_congr fun n => ?_
  simp_rw [expectCount_encClause_mul_adecClause nil (sym := fun a : R.symbols => (a : Sym))
    (sym' := fun a => c a) R.sign hbR hcb]
  rw [tsum_eq_single n fun m hm => by rw [ite_eq_right (Ne.symm hm), map_zero, smul_zero],
    ite_eq_left rfl, CfgSeries.ofCount_single, Nat.cast_one]

end Morphisms

end CfgCodes

end Contraction.AtOne
