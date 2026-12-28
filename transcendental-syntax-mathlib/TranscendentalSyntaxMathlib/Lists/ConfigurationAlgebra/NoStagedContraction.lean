import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TranscendentalSyntaxMathlib.ContractionSystems.ContractionSystem
import TranscendentalSyntaxMathlib.Lists.ConfigurationAlgebra.CommutativeConfiguration

/-!
# No staged contraction on lists under the two-unifier rule (H1–H3)

Paper II (Algebra) at main c21fa109, Remark 3.21 (ALG-124), *No staged contraction on lists under
the two-unifier rule (H1–H3)*: a linear contraction system (Definition 3.1, ALG-013) with the types
and the configurations of commutative contraction (Section 3.6) is not staged once it agrees with
unification, up to weights on the two minimal unifiers, on three kinds of pair. This is the answer
"Lists" to the question of Section 3.6, "Is commutativity to blame, or lists?".

The three kinds of pair, for a ranked list `M`, a pair `{p, q}` of it and the list `L` of the other
positions (`PlacedList.rest`), are:
* **(H1)** `Eliminates`: literals with the arguments `x` and `t`, a variable and a ranked term
  without `x`, contract to `[L{x ↦ t}]`;
* **(H2)** `Deletes`: literals with the same variable `x` as argument contract to `[L]`;
* **(H3)** `Decomposes w₁ w₂`: literals with the arguments `f(x, y)` and `f(u, v)`, four distinct
  variables, contract to `w₁ [Lθ₁] + w₂ [Lθ₂]` with `θ₁ = {x ↦ u, y ↦ v}` and
  `θ₂ = {x ↦ v, y ↦ u}`. The weights may depend on the configuration and on the pair, not on the
  list that represents the configuration. Paper II's constants `α` and `β` are `DecomposesWith α β`.

The proof follows the remark, in the namespace `ListObstruction`:
* `eq_of_decomposes` (**`α = β`**): the configuration `C₂` is also that of the list with `f(y, x)` in
  place of `f(x, y)` (`mk_C₂'_eq`), for which (H3) exchanges the two unifiers, and `T₁ ≠ T₂`
  (`mk_T₁_ne_mk_T₂`). This uses (H3) only.
* `contract_C₀_of_stagedAt`: staging at `C₁ = [e⁺(x), e⁻(f(u, v)), a⁺(x), a⁻(x), r⁺(g(u, v))]`
  forces the pair of `C₀ = [a⁺(f(u, v)), a⁻(f(u, v)), r⁺(g(u, v))]` to give the identity outcome
  `[r⁺(g(u, v))]` only.
* `weights_of_stagedAt`: staging at
  `C₂ = [a⁺(f(x, y)), a⁻(f(u, v)), b⁺(x), b⁻(u), c⁺(y), c⁻(v), r⁺(g(u, v))]` then forces the
  weights `1` and `0`, since `[r⁺(g(u, v))] ≠ [r⁺(g(u, u))]` (`mk_R_ne_mk_R'`).
* `false_of_stagedAt`: so (C4) fails at `C₁` or at `C₂`.

In the namespace `LinearContractionSystem.OnCommutativeLists`, **`not_staged`** is Remark 3.21:
no such system is staged. `not_staged_of_decomposes` allows weights that depend on the
configuration and the pair, and `not_staged_of_unifiers` and `not_staged_of_mean` are the two
instances named in the remark: the weights `1, 1` of commutative contraction and `1/2, 1/2` of the
mean over its unifiers. That commutative contraction and the mean over its unifiers satisfy
(H1)–(H3) is the remark's claim and is not proved here.

Proposition 3.20 (ALG-026), *Commutative unification fails staging*, is treated by the same means,
with a fourth kind of pair (`Identifies γ`: literals with the arguments `f(x, y)` and `f(v, v)`
contract to `γ` times the one minimal unifier). On the proposition's configuration
`C = [a⁺(f(x, y)), r⁺(g(x, y))] [a⁻(f(u, v)), b⁺(u), b⁻(v)]`, the pair on `a` and then the pair on
`b` give `(α + β) [r⁺(g(v, v))]`, and the other order gives `γ [r⁺(g(v, v))]`
(`ListObstruction.contract_C₃_orders`). So (C4) at `C` forces `α + β = γ` and nothing more
(`ListObstruction.add_eq_of_stagedAt_C₃`). Commutative unification, with `α = β = γ = 1`, fails it
(`OnCommutativeLists.not_stagedAt_of_unifiers`). The mean over the unifiers, with `α = β = 1/2` and
`γ = 1`, passes it, and Remark 3.21 is what rules it out. The global contraction `C/{P, Q}` and the
series values of Proposition 3.20 are not proved here.

The proof is linear algebra in any linear contraction system (`contract_eq_of_stagedAt`,
`weights_of_stagedAt'`, `eq_of_two_readings`), with (C4) at one configuration (`StagedAt`). It
uses (C4) at `C₁` and `C₂` only; it uses neither (C1)–(C3) nor the products and transports of the
system, and of the types only that the pairs of the witnesses are pairs (`OnCommutativeLists`).
The symbols `a, b, c, e, r` and `g` of the witnesses may be any symbols, `g` of arity two, and
need not differ from each other or from `f`: `not_staged_of_decomposes` takes them all equal to
`f`. The rules are applied to lists given by families through `Eliminates.ofEmbedding`,
`Deletes.ofEmbedding` and `Decomposes.ofEmbedding`, and the matchings are built by
`isMatching_pair` and `isMatching_triple`.

The positions of the witnesses are seven positions `ι 0, …, ι 6` of `Pos`: `a⁺` and `a⁻` at `ι 0`
and `ι 1`, `r⁺` at `ι 2`, the pair on `e` or on `b` at `ι 3` and `ι 4`, and the pair on `c` at
`ι 5` and `ι 6`. So `C₀` sits on the same positions in `C₁` and in `C₂`, which the remark leaves
implicit. The variables `x, y, u, v` are `0, 1, 2, 3`.

The package declarations used are `LinearContractionSystem`, `IsPair`, `IsMatching`,
`IsMatching.subset`, `Staged`, `contractLinear` and `contractLinear_single`
(`TranscendentalSyntaxMathlib/ContractionSystems/ContractionSystem.lean`); `PlacedList`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/PlacedConfiguration.lean`); `Item.arg`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/Matching.lean`); and `Term.binary`,
`Term.mem_vars_binary`, `Term.EqModComm`, `Term.Ranked`, `Term.Ranked.subst`,
`Term.Ranked.update`, `Term.ranked_binary`, `Item.EqModComm`, `PlacedList.Ranked`,
`PlacedList.Ranked.subst`, `PlacedList.Ranked.rest`, `PlacedList.rest`, `PlacedList.ofEmbedding`
and its lemmas, `CommutativeConfiguration`, `CommutativeConfiguration.mk`, `mk_eq_mk`, `typ_mk_of_mem`,
`mk_rest_subst_ofEmbedding`, `mk_rest_ofEmbedding` and `mk_ofEmbedding_ne`
(`TranscendentalSyntaxMathlib/Lists/ConfigurationAlgebra/CommutativeConfiguration.lean`). The core
declarations used are `Term`, `Term.vars`, `Literal`, `Item`, `Item.subst`, `Item.vars`, `Sign` and
`Sign.flip`.
-/

namespace Contraction

open TranscendentalSyntax

universe u v w

/-! ## Staging at one configuration -/

namespace LinearContractionSystem

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] (K : LinearContractionSystem k Sym Ty Pos Conf)

/-- **(C4) at one configuration** (Definition 3.1, ALG-013): `C/(N ∪ N') = (C/N)/N'` for every
matching `N ∪ N'` of `C` that is the union of disjoint sets of pairs `N` and `N'`. -/
def StagedAt (C : Conf) : Prop :=
  ∀ ⦃N N' : Finset (Sym2 Pos)⦄, Disjoint N N' → K.IsMatching C (N ∪ N') →
    K.contract C (N ∪ N') = (K.contract C N).sum fun D a => a • K.contract D N'

variable {K}

theorem Staged.stagedAt (h : K.Staged) (C : Conf) : K.StagedAt C :=
  fun _ _ hd hm => h.2 hd hm

theorem StagedAt.contract_union {C : Conf} (h : K.StagedAt C) {N N' : Finset (Sym2 Pos)}
    (hd : Disjoint N N') (hm : K.IsMatching C (N ∪ N')) :
    K.contract C (N ∪ N') = K.contractLinear N' (K.contract C N) := by
  rw [h hd hm, contractLinear, Finsupp.linearCombination_apply]

/-! ## The linear algebra of the proof -/

/-- **Staging decides a pair from two orders** (Remark 3.21, ALG-124, its first step): if `C₁`
contracts along `P` to `C₀` and along `Q` to `D`, and `D` contracts along `P` to `R`, then (C4) at
`C₁` makes `C₀` contract along `Q` to `R`. -/
theorem contract_eq_of_stagedAt {C₁ C₀ D R : Conf} {P Q : Sym2 Pos} (hPQ : P ≠ Q)
    (hm : K.IsMatching C₁ {P, Q}) (hs : K.StagedAt C₁)
    (hP : K.contract C₁ {P} = Finsupp.single C₀ 1) (hQ : K.contract C₁ {Q} = Finsupp.single D 1)
    (hDP : K.contract D {P} = Finsupp.single R 1) : K.contract C₀ {Q} = Finsupp.single R 1 := by
  have hd : Disjoint ({P} : Finset (Sym2 Pos)) {Q} := Finset.disjoint_singleton.2 hPQ
  have hm' : K.IsMatching C₁ ({P} ∪ {Q}) := by rwa [← Finset.insert_eq]
  have h₁ := hs.contract_union hd hm'
  have h₂ := hs.contract_union hd.symm (by rwa [Finset.union_comm])
  rw [hP, contractLinear_single] at h₁
  rw [hQ, contractLinear_single, hDP, Finset.union_comm] at h₂
  rw [← h₁, h₂]

/-- **Staging decides the weights** (Remark 3.21, ALG-124, its second step): if `C₂` contracts
along `P₂` and then `P₃` to `C₀`, which contracts along `P₁` to `R`, and along `P₁` to
`α T₁ + β T₂`, where `T₁` contracts along `P₂` and `P₃` to `R` and `T₂` to `R' ≠ R`, then (C4) at
`C₂` forces `α = 1` and `β = 0`. -/
theorem weights_of_stagedAt' {C₂ C₀ B T₁ T₂ T₁' T₂' R R' : Conf} {P₁ P₂ P₃ : Sym2 Pos} {α β : k}
    (h₁₂ : P₁ ≠ P₂) (h₁₃ : P₁ ≠ P₃) (h₂₃ : P₂ ≠ P₃) (hm : K.IsMatching C₂ {P₁, P₂, P₃})
    (hs : K.StagedAt C₂) (h₂ : K.contract C₂ {P₂} = Finsupp.single B 1)
    (hB : K.contract B {P₃} = Finsupp.single C₀ 1) (hC₀ : K.contract C₀ {P₁} = Finsupp.single R 1)
    (h₁ : K.contract C₂ {P₁} = α • Finsupp.single T₁ 1 + β • Finsupp.single T₂ 1)
    (hT₁ : K.contract T₁ {P₂} = Finsupp.single T₁' 1)
    (hT₁' : K.contract T₁' {P₃} = Finsupp.single R 1)
    (hT₂ : K.contract T₂ {P₂} = Finsupp.single T₂' 1)
    (hT₂' : K.contract T₂' {P₃} = Finsupp.single R' 1) (hR : R ≠ R') : α = 1 ∧ β = 0 := by
  have hsub : ∀ N ⊆ ({P₁, P₂, P₃} : Finset (Sym2 Pos)), K.IsMatching C₂ N :=
    fun N h => hm.subset h
  have e₁ : K.contract C₂ ({P₂} ∪ {P₃}) = Finsupp.single C₀ 1 := by
    rw [hs.contract_union (Finset.disjoint_singleton.2 h₂₃) (hsub _ fun x hx => by
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
        tauto),
      h₂, contractLinear_single, hB]
  have e₂ : K.contract C₂ (({P₂} ∪ {P₃}) ∪ {P₁}) = Finsupp.single R 1 := by
    rw [hs.contract_union (Finset.disjoint_singleton_right.2 (by
          simp only [Finset.mem_union, Finset.mem_singleton, not_or]
          exact ⟨h₁₂, h₁₃⟩))
        (hsub _ fun x hx => by
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
          tauto),
      e₁, contractLinear_single, hC₀]
  have e₃ : K.contract C₂ ({P₁} ∪ {P₂}) =
      α • Finsupp.single T₁' 1 + β • Finsupp.single T₂' 1 := by
    rw [hs.contract_union (Finset.disjoint_singleton.2 h₁₂) (hsub _ fun x hx => by
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
        tauto),
      h₁, map_add, map_smul, map_smul, contractLinear_single, contractLinear_single, hT₁, hT₂]
  have e₄ : K.contract C₂ (({P₁} ∪ {P₂}) ∪ {P₃}) =
      α • Finsupp.single R 1 + β • Finsupp.single R' 1 := by
    rw [hs.contract_union (Finset.disjoint_singleton_right.2 (by
          simp only [Finset.mem_union, Finset.mem_singleton, not_or]
          exact ⟨h₁₃.symm, h₂₃.symm⟩))
        (hsub _ fun x hx => by
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
          tauto),
      e₃, map_add, map_smul, map_smul, contractLinear_single, contractLinear_single, hT₁', hT₂']
  have hunion : ({P₁} ∪ {P₂}) ∪ {P₃} = ({P₂} ∪ {P₃}) ∪ ({P₁} : Finset (Sym2 Pos)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton]
    tauto
  rw [hunion, e₂] at e₄
  have hα := congrArg (fun w => w R) e₄
  have hβ := congrArg (fun w => w R') e₄
  simp only [add_apply, smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hR,
    smul_eq_mul, mul_one, mul_zero, add_zero] at hα
  simp only [add_apply, smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hR),
    smul_eq_mul, mul_one, mul_zero, zero_add] at hβ
  exact ⟨hα.symm, hβ.symm⟩

end LinearContractionSystem

/-- **Two readings of one contraction**: if `α T₁ + β T₂ = α T₂ + β T₁` with `T₁ ≠ T₂`, then
`α = β`. -/
theorem eq_of_two_readings {k X : Type*} [Field k] {T₁ T₂ : X} {α β : k} (hT : T₁ ≠ T₂)
    (h : α • Finsupp.single T₁ (1 : k) + β • Finsupp.single T₂ 1 =
      α • Finsupp.single T₂ 1 + β • Finsupp.single T₁ 1) : α = β := by
  have h₁ := congrArg (fun w => w T₁) h
  simp only [add_apply, smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hT,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h₁
  exact h₁

/-! ## The normalisations of Remark 3.21 -/

section Normalisations

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {ar : Symbol → ℕ} {f nil : Symbol}
  (K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
    (CommutativeConfiguration ar f nil Pos))

namespace LinearContractionSystem

/-- `K` has the types and the configurations of commutative contraction (Paper II at main c21fa109,
Section 3.6, the setting of Remark 3.21, ALG-124), as far as the remark uses them. Its
configurations are those of `CommutativeConfiguration`, with their transports; the positions and
the types of a configuration are those of its lists; and the heads `a^s` and `a^{s̄}` of two
literals of one symbol with opposite signs are complementary. Its products are not constrained. -/
structure OnCommutativeLists : Prop where
  positions_eq : ∀ C, K.positions C = C.positions
  typ_eq : ∀ C, ∀ p ∈ C.positions, K.typ C p = C.typ p
  compl_heads : ∀ (s : Sign) (a : Symbol), K.Compl (some (s, a)) (some (s.flip, a))

/-- **(H1)** of Remark 3.21 (Paper II at main c21fa109, ALG-124): the configuration of a ranked
list contracts along a pair whose literals have the arguments `x` and `t`, a variable and a ranked
term without `x`, to the configuration of the list of the other positions with `x` replaced by `t`.
The list `[L{x ↦ t}]` is ranked whenever `M` is; the hypothesis `hL` asks nothing more. -/
def Eliminates : Prop :=
  ∀ ⦃M : PlacedList Symbol Pos⦄ ⦃p q : Pos⦄ ⦃s : Sign⦄ ⦃a : Symbol⦄ ⦃x : ℕ⦄ ⦃t : Term Symbol⦄
    (hM : M.Ranked ar nil)
    (hL : ((M.rest p q).subst (Function.update Term.var x t)).Ranked ar nil),
    p ∈ M.positions → q ∈ M.positions → p ≠ q →
    M.item p = .literal ⟨s, a, .var x⟩ → M.item q = .literal ⟨s.flip, a, t⟩ → x ∉ t.vars →
    K.contract (.mk f M hM) {s(p, q)} =
      Finsupp.single
        (CommutativeConfiguration.mk f ((M.rest p q).subst (Function.update Term.var x t)) hL) 1

/-- **(H2)** of Remark 3.21 (Paper II at main c21fa109, ALG-124): the configuration of a ranked
list contracts along a pair whose literals both have the argument `x`, a variable, to the
configuration of the list of the other positions. -/
def Deletes : Prop :=
  ∀ ⦃M : PlacedList Symbol Pos⦄ ⦃p q : Pos⦄ ⦃s : Sign⦄ ⦃a : Symbol⦄ ⦃x : ℕ⦄
    (hM : M.Ranked ar nil) (hL : (M.rest p q).Ranked ar nil),
    p ∈ M.positions → q ∈ M.positions → p ≠ q →
    M.item p = .literal ⟨s, a, .var x⟩ → M.item q = .literal ⟨s.flip, a, .var x⟩ →
    K.contract (.mk f M hM) {s(p, q)} =
      Finsupp.single (CommutativeConfiguration.mk f (M.rest p q) hL) 1

/-- **(H3)** of Remark 3.21 (Paper II at main c21fa109, ALG-124), with weights that may read the
configuration and the pair: the configuration `C` of a ranked list contracts along a pair `P` whose
literals have the arguments `f(x, y)` and `f(u, v)`, with four distinct variables, to
`w₁ C P [Lθ₁] + w₂ C P [Lθ₂]`, where `L` is the list of the other positions,
`θ₁ = {x ↦ u, y ↦ v}` and `θ₂ = {x ↦ v, y ↦ u}`. The weights do not depend on the list that
represents `C`. -/
def Decomposes (w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k) : Prop :=
  ∀ ⦃M : PlacedList Symbol Pos⦄ ⦃p q : Pos⦄ ⦃s : Sign⦄ ⦃a : Symbol⦄ ⦃x y u v : ℕ⦄
    (hM : M.Ranked ar nil)
    (h₁ : ((M.rest p q).subst
      (Function.update (Function.update Term.var x (.var u)) y (.var v))).Ranked ar nil)
    (h₂ : ((M.rest p q).subst
      (Function.update (Function.update Term.var x (.var v)) y (.var u))).Ranked ar nil),
    p ∈ M.positions → q ∈ M.positions → p ≠ q → [x, y, u, v].Nodup →
    M.item p = .literal ⟨s, a, Term.binary f nil (.var x) (.var y)⟩ →
    M.item q = .literal ⟨s.flip, a, Term.binary f nil (.var u) (.var v)⟩ →
    K.contract (.mk f M hM) {s(p, q)} =
      w₁ (.mk f M hM) s(p, q) • Finsupp.single (CommutativeConfiguration.mk f _ h₁) 1 +
        w₂ (.mk f M hM) s(p, q) • Finsupp.single (CommutativeConfiguration.mk f _ h₂) 1

/-- **(H3)** of Remark 3.21 (Paper II at main c21fa109, ALG-124), as printed: constant weights `α`
and `β`. -/
def DecomposesWith (α β : k) : Prop :=
  K.Decomposes (fun _ _ => α) (fun _ _ => β)

/-- A fourth kind of pair, for Proposition 3.20 (Paper II at main c21fa109, ALG-026): the
configuration of a ranked list contracts along a pair whose literals have the arguments `f(x, y)`
and `f(v, v)`, with three distinct variables, to `γ [Lθ]`, where `L` is the list of the other
positions and `θ = {x ↦ v, y ↦ v}` is the one minimal unifier. Commutative contraction has
`γ = 1`. -/
def Identifies (γ : k) : Prop :=
  ∀ ⦃M : PlacedList Symbol Pos⦄ ⦃p q : Pos⦄ ⦃s : Sign⦄ ⦃a : Symbol⦄ ⦃x y v : ℕ⦄
    (hM : M.Ranked ar nil)
    (hL : ((M.rest p q).subst
      (Function.update (Function.update Term.var x (.var v)) y (.var v))).Ranked ar nil),
    p ∈ M.positions → q ∈ M.positions → p ≠ q → [x, y, v].Nodup →
    M.item p = .literal ⟨s, a, Term.binary f nil (.var x) (.var y)⟩ →
    M.item q = .literal ⟨s.flip, a, Term.binary f nil (.var v) (.var v)⟩ →
    K.contract (.mk f M hM) {s(p, q)} = γ • Finsupp.single (CommutativeConfiguration.mk f _ hL) 1

variable {K}

/-- Two literals of one symbol with opposite signs, at two positions of a ranked list, are a pair of
its configuration. -/
theorem OnCommutativeLists.isPair (hK : K.OnCommutativeLists) {L : PlacedList Symbol Pos}
    {hL : L.Ranked ar nil} {p q : Pos} {s : Sign} {a : Symbol} {t t' : Term Symbol}
    (hp : p ∈ L.positions) (hq : q ∈ L.positions) (hpq : p ≠ q)
    (hip : L.item p = .literal ⟨s, a, t⟩) (hiq : L.item q = .literal ⟨s.flip, a, t'⟩) :
    K.IsPair (CommutativeConfiguration.mk f L hL) s(p, q) := by
  have htp : K.typ (.mk f L hL) p = some (s, a) := by
    rw [hK.typ_eq _ _ hp, CommutativeConfiguration.typ_mk_of_mem hp, hip]
    rfl
  have htq : K.typ (.mk f L hL) q = some (s.flip, a) := by
    rw [hK.typ_eq _ _ hq, CommutativeConfiguration.typ_mk_of_mem hq, hiq]
    rfl
  refine ⟨Sym2.mk_isDiag_iff.not.2 hpq, fun r hr => ?_, fun r hr r' hr' hrr' => ?_⟩
  · rw [hK.positions_eq, CommutativeConfiguration.positions_mk]
    rcases Sym2.mem_iff.1 hr with rfl | rfl <;> assumption
  · rcases Sym2.mem_iff.1 hr with rfl | rfl <;> rcases Sym2.mem_iff.1 hr' with rfl | rfl
    · exact absurd rfl hrr'
    · rw [htp, htq]
      exact hK.compl_heads s a
    · rw [htq, htp]
      simpa using hK.compl_heads s.flip a
    · exact absurd rfl hrr'

end LinearContractionSystem

end Normalisations

/-! ## The rules on lists given by families -/

section Rules

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {ar : Symbol → ℕ} {f nil : Symbol}
  {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
    (CommutativeConfiguration ar f nil Pos)}
  {I : Type w} [DecidableEq I] {ι : I ↪ Pos} {S S' : Finset I} {F G : I → Item Symbol} {i j : I}

open CommutativeConfiguration PlacedList

namespace LinearContractionSystem

omit [DecidableEq I] in
/-- Two literals of one symbol with opposite signs, at two indices of a ranked list given by a
family, are a pair of its configuration. -/
theorem OnCommutativeLists.isPair_ofEmbedding (hK : K.OnCommutativeLists) {s : Sign}
    {a : Symbol} {t t' : Term Symbol} (hM : (ofEmbedding ι S F).Ranked ar nil) (hi : i ∈ S)
    (hj : j ∈ S) (hij : i ≠ j) (hFi : F i = .literal ⟨s, a, t⟩)
    (hFj : F j = .literal ⟨s.flip, a, t'⟩) :
    K.IsPair (CommutativeConfiguration.mk f (ofEmbedding ι S F) hM) s(ι i, ι j) :=
  hK.isPair ((mem_positions_ofEmbedding ι S F).2 hi) ((mem_positions_ofEmbedding ι S F).2 hj)
    (ι.injective.ne hij) ((item_ofEmbedding ι S F i).trans hFi)
    ((item_ofEmbedding ι S F j).trans hFj)

/-- (H1) on a ranked list given by a family. -/
theorem Eliminates.ofEmbedding (h : K.Eliminates) {s : Sign} {a : Symbol} {x : ℕ}
    {t : Term Symbol} (hM : (ofEmbedding ι S F).Ranked ar nil)
    (hL : (ofEmbedding ι S' G).Ranked ar nil) (ht : Term.Ranked ar nil t) (hi : i ∈ S)
    (hj : j ∈ S) (hij : i ≠ j) (hFi : F i = .literal ⟨s, a, .var x⟩)
    (hFj : F j = .literal ⟨s.flip, a, t⟩) (hx : x ∉ t.vars) (hS : S \ {i, j} = S')
    (hG : ∀ l ∈ S', G l = (F l).subst (Function.update Term.var x t)) :
    K.contract (CommutativeConfiguration.mk f (ofEmbedding ι S F) hM) {s(ι i, ι j)} =
      Finsupp.single (CommutativeConfiguration.mk f (ofEmbedding ι S' G) hL) 1 := by
  rw [h hM ((hM.rest _ _).subst (Term.Ranked.update Term.Ranked.var x ht))
    ((mem_positions_ofEmbedding ι S F).2 hi) ((mem_positions_ofEmbedding ι S F).2 hj)
    (ι.injective.ne hij) ((item_ofEmbedding ι S F i).trans hFi)
    ((item_ofEmbedding ι S F j).trans hFj) hx, mk_rest_subst_ofEmbedding (hL' := hL) hS hG]

/-- (H2) on a ranked list given by a family. -/
theorem Deletes.ofEmbedding (h : K.Deletes) {s : Sign} {a : Symbol} {x : ℕ}
    (hM : (ofEmbedding ι S F).Ranked ar nil) (hL : (ofEmbedding ι S' G).Ranked ar nil)
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hFi : F i = .literal ⟨s, a, .var x⟩)
    (hFj : F j = .literal ⟨s.flip, a, .var x⟩) (hS : S \ {i, j} = S')
    (hG : ∀ l ∈ S', G l = F l) :
    K.contract (CommutativeConfiguration.mk f (ofEmbedding ι S F) hM) {s(ι i, ι j)} =
      Finsupp.single (CommutativeConfiguration.mk f (ofEmbedding ι S' G) hL) 1 := by
  rw [h hM (hM.rest _ _) ((mem_positions_ofEmbedding ι S F).2 hi)
    ((mem_positions_ofEmbedding ι S F).2 hj) (ι.injective.ne hij)
    ((item_ofEmbedding ι S F i).trans hFi) ((item_ofEmbedding ι S F j).trans hFj),
    mk_rest_ofEmbedding (hL' := hL) hS hG]

/-- (H3) on a ranked list given by a family. -/
theorem Decomposes.ofEmbedding {w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k}
    (h : K.Decomposes w₁ w₂) {s : Sign} {a : Symbol} {x y u v : ℕ} {G₁ G₂ : I → Item Symbol}
    (hM : (ofEmbedding ι S F).Ranked ar nil) (hL₁ : (ofEmbedding ι S' G₁).Ranked ar nil)
    (hL₂ : (ofEmbedding ι S' G₂).Ranked ar nil) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hxyuv : [x, y, u, v].Nodup)
    (hFi : F i = .literal ⟨s, a, Term.binary f nil (.var x) (.var y)⟩)
    (hFj : F j = .literal ⟨s.flip, a, Term.binary f nil (.var u) (.var v)⟩)
    (hS : S \ {i, j} = S')
    (hG₁ : ∀ l ∈ S', G₁ l =
      (F l).subst (Function.update (Function.update Term.var x (.var u)) y (.var v)))
    (hG₂ : ∀ l ∈ S', G₂ l =
      (F l).subst (Function.update (Function.update Term.var x (.var v)) y (.var u))) :
    K.contract (CommutativeConfiguration.mk f (ofEmbedding ι S F) hM) {s(ι i, ι j)} =
      w₁ (CommutativeConfiguration.mk f (ofEmbedding ι S F) hM) s(ι i, ι j) •
          Finsupp.single (CommutativeConfiguration.mk f (ofEmbedding ι S' G₁) hL₁) 1 +
        w₂ (CommutativeConfiguration.mk f (ofEmbedding ι S F) hM) s(ι i, ι j) •
          Finsupp.single (CommutativeConfiguration.mk f (ofEmbedding ι S' G₂) hL₂) 1 := by
  have hθ : ∀ p q : ℕ, ∀ z, Term.Ranked ar nil
      (Function.update (Function.update Term.var x (.var p)) y (.var q) z) := fun p q =>
    Term.Ranked.update (Term.Ranked.update Term.Ranked.var x (.var p)) y (.var q)
  rw [h hM ((hM.rest _ _).subst (hθ u v)) ((hM.rest _ _).subst (hθ v u))
    ((mem_positions_ofEmbedding ι S F).2 hi) ((mem_positions_ofEmbedding ι S F).2 hj)
    (ι.injective.ne hij) hxyuv ((item_ofEmbedding ι S F i).trans hFi)
    ((item_ofEmbedding ι S F j).trans hFj), mk_rest_subst_ofEmbedding (hL' := hL₁) hS hG₁,
    mk_rest_subst_ofEmbedding (hL' := hL₂) hS hG₂]

/-- The fourth kind of pair on a ranked list given by a family. -/
theorem Identifies.ofEmbedding {γ : k} (h : K.Identifies γ) {s : Sign} {a : Symbol} {x y v : ℕ}
    (hM : (ofEmbedding ι S F).Ranked ar nil) (hL : (ofEmbedding ι S' G).Ranked ar nil)
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hxyv : [x, y, v].Nodup)
    (hFi : F i = .literal ⟨s, a, Term.binary f nil (.var x) (.var y)⟩)
    (hFj : F j = .literal ⟨s.flip, a, Term.binary f nil (.var v) (.var v)⟩)
    (hS : S \ {i, j} = S')
    (hG : ∀ l ∈ S', G l =
      (F l).subst (Function.update (Function.update Term.var x (.var v)) y (.var v))) :
    K.contract (CommutativeConfiguration.mk f (ofEmbedding ι S F) hM) {s(ι i, ι j)} =
      γ • Finsupp.single (CommutativeConfiguration.mk f (ofEmbedding ι S' G) hL) 1 := by
  rw [h hM ((hM.rest _ _).subst
      (Term.Ranked.update (Term.Ranked.update Term.Ranked.var x (.var v)) y (.var v)))
    ((mem_positions_ofEmbedding ι S F).2 hi) ((mem_positions_ofEmbedding ι S F).2 hj)
    (ι.injective.ne hij) hxyv ((item_ofEmbedding ι S F i).trans hFi)
    ((item_ofEmbedding ι S F j).trans hFj), mk_rest_subst_ofEmbedding (hL' := hL) hS hG]

end LinearContractionSystem

end Rules

/-! ## Pairs and matchings of positions -/

section Matchings

variable {k : Type*} [Field k] {Sym Ty Pos Conf : Type*} [DecidableEq Pos]
  [MulAction (Equiv.Perm Pos) Conf] {K : LinearContractionSystem k Sym Ty Pos Conf}

/-- The pairs of the images of two pairs of indices with four distinct indices are disjoint. -/
theorem disjoint_toFinset_embedding {I : Type w} (ι : I ↪ Pos) {i j i' j' : I} (h₁ : i ≠ i')
    (h₂ : i ≠ j') (h₃ : j ≠ i') (h₄ : j ≠ j') :
    Disjoint (s(ι i, ι j)).toFinset (s(ι i', ι j')).toFinset := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  rw [Sym2.mem_toFinset, Sym2.mem_iff] at hp hp'
  rcases hp with rfl | rfl <;> rcases hp' with hp' | hp'
  · exact h₁ (ι.injective hp')
  · exact h₂ (ι.injective hp')
  · exact h₃ (ι.injective hp')
  · exact h₄ (ι.injective hp')

/-- Pairs with disjoint positions are different. -/
theorem ne_of_disjoint_toFinset {P Q : Sym2 Pos} (h : Disjoint P.toFinset Q.toFinset) : P ≠ Q := by
  rintro rfl
  have hp : P.out.1 ∈ P.toFinset := Sym2.mem_toFinset.2 (Sym2.out_fst_mem P)
  exact Finset.disjoint_left.1 h hp hp

namespace LinearContractionSystem

/-- Two pairs of a configuration on disjoint positions are a matching of it. -/
theorem isMatching_pair {C : Conf} {P Q : Sym2 Pos} (hP : K.IsPair C P) (hQ : K.IsPair C Q)
    (hPQ : Disjoint P.toFinset Q.toFinset) : K.IsMatching C {P, Q} := by
  refine ⟨fun X hX => ?_, fun X hX Y hY hXY => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> assumption
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
      first | exact absurd rfl hXY | assumption | exact Disjoint.symm (by assumption)

/-- Three pairs of a configuration on pairwise disjoint positions are a matching of it. -/
theorem isMatching_triple {C : Conf} {P Q R : Sym2 Pos} (hP : K.IsPair C P) (hQ : K.IsPair C Q)
    (hR : K.IsPair C R) (hPQ : Disjoint P.toFinset Q.toFinset)
    (hPR : Disjoint P.toFinset R.toFinset) (hQR : Disjoint Q.toFinset R.toFinset) :
    K.IsMatching C {P, Q, R} := by
  refine ⟨fun X hX => ?_, fun X hX Y hY hXY => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> assumption
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      first | exact absurd rfl hXY | assumption | exact Disjoint.symm (by assumption)

end LinearContractionSystem

end Matchings

/-! ## The witnesses -/

namespace ListObstruction

section Lists

variable {Symbol : Type u} {Pos : Type v} (ι : Fin 7 ↪ Pos) (f nil g a b c e r : Symbol)

/-- The item `r⁺(g(u, v))` of the identity outcome. -/
def itemR : Item Symbol := .literal ⟨.pos, r, Term.binary g nil (.var 2) (.var 3)⟩

/-- The item `r⁺(g(u, u))` of the other outcome. -/
def itemR' : Item Symbol := .literal ⟨.pos, r, Term.binary g nil (.var 2) (.var 2)⟩

/-- The items of `C₁ = [e⁺(x), e⁻(f(u, v)), a⁺(x), a⁻(x), r⁺(g(u, v))]` (Remark 3.21), at the
indices `3, 4, 0, 1, 2`. -/
def itemsC₁ : Fin 7 → Item Symbol :=
  ![.literal ⟨.pos, a, .var 0⟩, .literal ⟨.neg, a, .var 0⟩, itemR nil g r,
    .literal ⟨.pos, e, .var 0⟩, .literal ⟨.neg, e, Term.binary f nil (.var 2) (.var 3)⟩,
    .term (.var 0), .term (.var 0)]

/-- The items of `C₀ = [a⁺(f(u, v)), a⁻(f(u, v)), r⁺(g(u, v))]` (Remark 3.21), at the indices
`0, 1, 2`. -/
def itemsC₀ : Fin 7 → Item Symbol :=
  ![.literal ⟨.pos, a, Term.binary f nil (.var 2) (.var 3)⟩,
    .literal ⟨.neg, a, Term.binary f nil (.var 2) (.var 3)⟩, itemR nil g r, .term (.var 0),
    .term (.var 0), .term (.var 0), .term (.var 0)]

/-- The items of `C₂ = [a⁺(f(x, y)), a⁻(f(u, v)), b⁺(x), b⁻(u), c⁺(y), c⁻(v), r⁺(g(u, v))]`
(Remark 3.21), at the indices `0, 1, 3, 4, 5, 6, 2`. -/
def itemsC₂ : Fin 7 → Item Symbol :=
  ![.literal ⟨.pos, a, Term.binary f nil (.var 0) (.var 1)⟩,
    .literal ⟨.neg, a, Term.binary f nil (.var 2) (.var 3)⟩, itemR nil g r,
    .literal ⟨.pos, b, .var 0⟩, .literal ⟨.neg, b, .var 2⟩, .literal ⟨.pos, c, .var 1⟩,
    .literal ⟨.neg, c, .var 3⟩]

/-- The items of `C₂` with `f(y, x)` in place of `f(x, y)`. -/
def itemsC₂' : Fin 7 → Item Symbol :=
  ![.literal ⟨.pos, a, Term.binary f nil (.var 1) (.var 0)⟩,
    .literal ⟨.neg, a, Term.binary f nil (.var 2) (.var 3)⟩, itemR nil g r,
    .literal ⟨.pos, b, .var 0⟩, .literal ⟨.neg, b, .var 2⟩, .literal ⟨.pos, c, .var 1⟩,
    .literal ⟨.neg, c, .var 3⟩]

/-- The items of `[a⁺(f(u, y)), a⁻(f(u, v)), c⁺(y), c⁻(v), r⁺(g(u, v))]`, `C₂` after its pair on
`b`, at the indices `0, 1, 5, 6, 2`. -/
def itemsB : Fin 7 → Item Symbol :=
  ![.literal ⟨.pos, a, Term.binary f nil (.var 2) (.var 1)⟩,
    .literal ⟨.neg, a, Term.binary f nil (.var 2) (.var 3)⟩, itemR nil g r, .term (.var 0),
    .term (.var 0), .literal ⟨.pos, c, .var 1⟩, .literal ⟨.neg, c, .var 3⟩]

/-- The items of `T₁ = [b⁺(u), b⁻(u), c⁺(v), c⁻(v), r⁺(g(u, v))]` (Remark 3.21), at the indices
`3, 4, 5, 6, 2`. -/
def itemsT₁ : Fin 7 → Item Symbol :=
  ![.term (.var 0), .term (.var 0), itemR nil g r, .literal ⟨.pos, b, .var 2⟩,
    .literal ⟨.neg, b, .var 2⟩, .literal ⟨.pos, c, .var 3⟩, .literal ⟨.neg, c, .var 3⟩]

/-- The items of `T₂ = [b⁺(v), b⁻(u), c⁺(u), c⁻(v), r⁺(g(u, v))]` (Remark 3.21), at the indices
`3, 4, 5, 6, 2`. -/
def itemsT₂ : Fin 7 → Item Symbol :=
  ![.term (.var 0), .term (.var 0), itemR nil g r, .literal ⟨.pos, b, .var 3⟩,
    .literal ⟨.neg, b, .var 2⟩, .literal ⟨.pos, c, .var 2⟩, .literal ⟨.neg, c, .var 3⟩]

/-- The items of `[c⁺(u), c⁻(u), r⁺(g(u, u))]`, `T₂` after its pair on `b`, at the indices
`5, 6, 2`. -/
def itemsT₂' : Fin 7 → Item Symbol :=
  ![.term (.var 0), .term (.var 0), itemR' nil g r, .term (.var 0), .term (.var 0),
    .literal ⟨.pos, c, .var 2⟩, .literal ⟨.neg, c, .var 2⟩]

/-- `C₁` on the positions `ι 0, …, ι 4`. -/
noncomputable def C₁ : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {0, 1, 2, 3, 4} (itemsC₁ f nil g a e r)

/-- `C₀` on the positions `ι 0, ι 1, ι 2`. -/
noncomputable def C₀ : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {0, 1, 2} (itemsC₀ f nil g a r)

/-- `C₁` after its pair on `a`: `[e⁺(x), e⁻(f(u, v)), r⁺(g(u, v))]`, on `ι 2, ι 3, ι 4`. -/
noncomputable def D : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {2, 3, 4} (itemsC₁ f nil g a e r)

/-- The identity outcome `[r⁺(g(u, v))]`, on the position `ι 2`. -/
noncomputable def R : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {2} fun _ => itemR nil g r

/-- The other outcome `[r⁺(g(u, u))]`, on the position `ι 2`. -/
noncomputable def R' : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {2} fun _ => itemR' nil g r

/-- `C₂` on the positions `ι 0, …, ι 6`. -/
noncomputable def C₂ : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι Finset.univ (itemsC₂ f nil g a b c r)

/-- `C₂` with `f(y, x)` in place of `f(x, y)`. -/
noncomputable def C₂' : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι Finset.univ (itemsC₂' f nil g a b c r)

/-- `C₂` after its pair on `b`, on the positions `ι 0, ι 1, ι 2, ι 5, ι 6`. -/
noncomputable def B : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {0, 1, 2, 5, 6} (itemsB f nil g a c r)

/-- `T₁` on the positions `ι 2, …, ι 6`. -/
noncomputable def T₁ : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {2, 3, 4, 5, 6} (itemsT₁ nil g b c r)

/-- `T₂` on the positions `ι 2, …, ι 6`. -/
noncomputable def T₂ : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {2, 3, 4, 5, 6} (itemsT₂ nil g b c r)

/-- `T₁` after its pair on `b`: `[c⁺(v), c⁻(v), r⁺(g(u, v))]`, on `ι 2, ι 5, ι 6`. -/
noncomputable def T₁' : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {2, 5, 6} (itemsT₁ nil g b c r)

/-- `T₂` after its pair on `b`, on `ι 2, ι 5, ι 6`. -/
noncomputable def T₂' : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {2, 5, 6} (itemsT₂' nil g c r)

end Lists

section Ranked

variable {Symbol : Type u} {Pos : Type v} (ι : Fin 7 ↪ Pos) {ar : Symbol → ℕ}
  {f nil g a b c e r : Symbol}

theorem ranked_itemR (hg : ar g = 2) : Term.Ranked ar nil (Item.arg (itemR nil g r)) :=
  Term.ranked_binary hg (.var _) (.var _)

theorem ranked_itemR' (hg : ar g = 2) : Term.Ranked ar nil (Item.arg (itemR' nil g r)) :=
  Term.ranked_binary hg (.var _) (.var _)

theorem ranked_C₁ (hf : ar f = 2) (hg : ar g = 2) : (C₁ ι f nil g a e r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact Term.ranked_binary hf (.var _) (.var _)
      | exact ranked_itemR hg

theorem ranked_C₀ (hf : ar f = 2) (hg : ar g = 2) : (C₀ ι f nil g a r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact Term.ranked_binary hf (.var _) (.var _)
      | exact ranked_itemR hg

theorem ranked_D (hf : ar f = 2) (hg : ar g = 2) : (D ι f nil g a e r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact Term.ranked_binary hf (.var _) (.var _)
      | exact ranked_itemR hg

theorem ranked_R (hg : ar g = 2) : (R ι nil g r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun _ _ => ranked_itemR hg

theorem ranked_R' (hg : ar g = 2) : (R' ι nil g r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun _ _ => ranked_itemR' hg

theorem ranked_C₂ (hf : ar f = 2) (hg : ar g = 2) : (C₂ ι f nil g a b c r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact Term.ranked_binary hf (.var _) (.var _)
      | exact ranked_itemR hg

theorem ranked_C₂' (hf : ar f = 2) (hg : ar g = 2) : (C₂' ι f nil g a b c r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact Term.ranked_binary hf (.var _) (.var _)
      | exact ranked_itemR hg

theorem ranked_B (hf : ar f = 2) (hg : ar g = 2) : (B ι f nil g a c r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact Term.ranked_binary hf (.var _) (.var _)
      | exact ranked_itemR hg

theorem ranked_T₁ (hg : ar g = 2) : (T₁ ι nil g b c r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact ranked_itemR hg

theorem ranked_T₂ (hg : ar g = 2) : (T₂ ι nil g b c r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact ranked_itemR hg

theorem ranked_T₁' (hg : ar g = 2) : (T₁' ι nil g b c r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact ranked_itemR hg

theorem ranked_T₂' (hg : ar g = 2) : (T₂' ι nil g c r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact ranked_itemR' hg

end Ranked

/-! ## The contractions of the witnesses -/

section Contractions

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {ar : Symbol → ℕ} {f nil g a b c e r : Symbol}
  {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
    (CommutativeConfiguration ar f nil Pos)} (ι : Fin 7 ↪ Pos)

open LinearContractionSystem CommutativeConfiguration

/-- In `C₁`, the pair on `e` gives `C₀`, by (H1). -/
theorem contract_C₁_e (h₁ : K.Eliminates) (hf : ar f = 2) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (C₁ ι f nil g a e r) (ranked_C₁ ι hf hg))
        {s(ι 3, ι 4)} =
      Finsupp.single (CommutativeConfiguration.mk f (C₀ ι f nil g a r) (ranked_C₀ ι hf hg)) 1 :=
  h₁.ofEmbedding _ _ (Term.ranked_binary hf (.var 2) (.var 3)) (by decide) (by decide)
    (by decide) rfl rfl (by simp [Term.mem_vars_binary, Term.vars]) (by decide)
    (by intro l hl; fin_cases hl <;> rfl)

/-- In `C₁`, the pair on `a` gives `[e⁺(x), e⁻(f(u, v)), r⁺(g(u, v))]`, by (H2). -/
theorem contract_C₁_a (h₂ : K.Deletes) (hf : ar f = 2) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (C₁ ι f nil g a e r) (ranked_C₁ ι hf hg))
        {s(ι 0, ι 1)} =
      Finsupp.single (CommutativeConfiguration.mk f (D ι f nil g a e r) (ranked_D ι hf hg)) 1 :=
  h₂.ofEmbedding _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) fun _ _ => rfl

/-- `[e⁺(x), e⁻(f(u, v)), r⁺(g(u, v))]` then gives `[r⁺(g(u, v))]`, by (H1). -/
theorem contract_D_e (h₁ : K.Eliminates) (hf : ar f = 2) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (D ι f nil g a e r) (ranked_D ι hf hg))
        {s(ι 3, ι 4)} =
      Finsupp.single (CommutativeConfiguration.mk f (R ι nil g r) (ranked_R ι hg)) 1 :=
  h₁.ofEmbedding _ _ (Term.ranked_binary hf (.var 2) (.var 3)) (by decide) (by decide)
    (by decide) rfl rfl (by simp [Term.mem_vars_binary, Term.vars]) (by decide)
    (by intro l hl; fin_cases hl; rfl)

/-- The pairs on `e` and on `a` are a matching of `C₁`. -/
theorem isMatching_C₁ (hK : K.OnCommutativeLists) (hf : ar f = 2) (hg : ar g = 2) :
    K.IsMatching (CommutativeConfiguration.mk f (C₁ ι f nil g a e r) (ranked_C₁ ι hf hg))
      {s(ι 3, ι 4), s(ι 0, ι 1)} :=
  isMatching_pair (hK.isPair_ofEmbedding _ (by decide) (by decide) (by decide) rfl rfl)
    (hK.isPair_ofEmbedding _ (by decide) (by decide) (by decide) rfl rfl)
    (disjoint_toFinset_embedding ι (by decide) (by decide) (by decide) (by decide))

/-- **Staging at `C₁` decides the pair of `C₀`** (Paper II at main c21fa109, Remark 3.21,
ALG-124): with (H1) and (H2), (C4) at
`C₁ = [e⁺(x), e⁻(f(u, v)), a⁺(x), a⁻(x), r⁺(g(u, v))]` makes
`C₀ = [a⁺(f(u, v)), a⁻(f(u, v)), r⁺(g(u, v))]` contract along its pair to the identity outcome
`[r⁺(g(u, v))]` only. -/
theorem contract_C₀_of_stagedAt (hK : K.OnCommutativeLists) (hf : ar f = 2) (hg : ar g = 2)
    (h₁ : K.Eliminates) (h₂ : K.Deletes)
    (hs : K.StagedAt (CommutativeConfiguration.mk f (C₁ ι f nil g a e r) (ranked_C₁ ι hf hg))) :
    K.contract (CommutativeConfiguration.mk f (C₀ ι f nil g a r) (ranked_C₀ ι hf hg))
        {s(ι 0, ι 1)} =
      Finsupp.single (CommutativeConfiguration.mk f (R ι nil g r) (ranked_R ι hg)) 1 :=
  contract_eq_of_stagedAt
    (ne_of_disjoint_toFinset
      (disjoint_toFinset_embedding ι (by decide) (by decide) (by decide) (by decide)))
    (isMatching_C₁ ι hK hf hg) hs (contract_C₁_e ι h₁ hf hg) (contract_C₁_a ι h₂ hf hg)
    (contract_D_e ι h₁ hf hg)

/-- In `C₂`, the pair on `b` gives `[a⁺(f(u, y)), a⁻(f(u, v)), c⁺(y), c⁻(v), r⁺(g(u, v))]`, by
(H1). -/
theorem contract_C₂_b (h₁ : K.Eliminates) (hf : ar f = 2) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg))
        {s(ι 3, ι 4)} =
      Finsupp.single (CommutativeConfiguration.mk f (B ι f nil g a c r) (ranked_B ι hf hg)) 1 :=
  h₁.ofEmbedding _ _ (.var 2) (Finset.mem_univ _) (Finset.mem_univ _) (by decide) rfl rfl
    (by simp [Term.vars]) (by decide) (by intro l hl; fin_cases hl <;> rfl)

/-- The pair on `c` then gives `C₀`, by (H1). -/
theorem contract_B_c (h₁ : K.Eliminates) (hf : ar f = 2) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (B ι f nil g a c r) (ranked_B ι hf hg))
        {s(ι 5, ι 6)} =
      Finsupp.single (CommutativeConfiguration.mk f (C₀ ι f nil g a r) (ranked_C₀ ι hf hg)) 1 :=
  h₁.ofEmbedding _ _ (.var 3) (by decide) (by decide) (by decide) rfl rfl (by simp [Term.vars])
    (by decide) (by intro l hl; fin_cases hl <;> rfl)

/-- In `C₂`, the pair on `a` gives `α T₁ + β T₂`, by (H3). -/
theorem contract_C₂_a {w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k}
    (h₃ : K.Decomposes w₁ w₂) (hf : ar f = 2) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg))
        {s(ι 0, ι 1)} =
      w₁ (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg)) s(ι 0, ι 1) •
          Finsupp.single (CommutativeConfiguration.mk f (T₁ ι nil g b c r) (ranked_T₁ ι hg)) 1 +
        w₂ (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg))
            s(ι 0, ι 1) •
          Finsupp.single (CommutativeConfiguration.mk f (T₂ ι nil g b c r) (ranked_T₂ ι hg)) 1 :=
  h₃.ofEmbedding _ _ _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide) (by decide) rfl rfl
    (by decide) (by intro l hl; fin_cases hl <;> rfl) (by intro l hl; fin_cases hl <;> rfl)

/-- With `f(y, x)` in place of `f(x, y)`, (H3) exchanges the two unifiers: the pair on `a` gives
`α T₂ + β T₁`. -/
theorem contract_C₂'_a {w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k}
    (h₃ : K.Decomposes w₁ w₂) (hf : ar f = 2) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (C₂' ι f nil g a b c r) (ranked_C₂' ι hf hg))
        {s(ι 0, ι 1)} =
      w₁ (CommutativeConfiguration.mk f (C₂' ι f nil g a b c r) (ranked_C₂' ι hf hg))
            s(ι 0, ι 1) •
          Finsupp.single (CommutativeConfiguration.mk f (T₂ ι nil g b c r) (ranked_T₂ ι hg)) 1 +
        w₂ (CommutativeConfiguration.mk f (C₂' ι f nil g a b c r) (ranked_C₂' ι hf hg))
            s(ι 0, ι 1) •
          Finsupp.single (CommutativeConfiguration.mk f (T₁ ι nil g b c r) (ranked_T₁ ι hg)) 1 :=
  h₃.ofEmbedding _ _ _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide) (by decide) rfl rfl
    (by decide) (by intro l hl; fin_cases hl <;> rfl) (by intro l hl; fin_cases hl <;> rfl)

omit [DecidableEq Pos] in
/-- `C₂` is also the configuration of the list with `f(y, x)` in place of `f(x, y)`. -/
theorem mk_C₂'_eq (hf : ar f = 2) (hg : ar g = 2) :
    CommutativeConfiguration.mk f (C₂' ι f nil g a b c r) (ranked_C₂' ι hf hg) =
      CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg) :=
  mk_eq_mk.2 (PlacedList.commVariant_ofEmbedding_of_eqModComm fun l _ => by
    fin_cases l
    · exact ⟨rfl, .swap _ _⟩
    all_goals exact Item.EqModComm.refl _)

omit [DecidableEq Pos] in
/-- `T₁ ≠ T₂`: the pair on `b` has one variable in `T₁` and two in `T₂`. -/
theorem mk_T₁_ne_mk_T₂ (hg : ar g = 2) :
    CommutativeConfiguration.mk f (T₁ ι nil g b c r) (ranked_T₁ ι hg) ≠
      CommutativeConfiguration.mk f (T₂ ι nil g b c r) (ranked_T₂ ι hg) :=
  mk_ofEmbedding_ne {3, 4} (by
    rw [show ({3, 4} ∩ {2, 3, 4, 5, 6} : Finset (Fin 7)) = {3, 4} from by decide]
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion]
    show (([2] : List ℕ).toFinset ∪ ([2] : List ℕ).toFinset).card ≠
      (([3] : List ℕ).toFinset ∪ ([2] : List ℕ).toFinset).card
    decide)

/-- The pairs on `a`, on `b` and on `c` are a matching of `C₂`. -/
theorem isMatching_C₂ (hK : K.OnCommutativeLists) (hf : ar f = 2) (hg : ar g = 2) :
    K.IsMatching (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg))
      {s(ι 0, ι 1), s(ι 3, ι 4), s(ι 5, ι 6)} :=
  isMatching_triple
    (hK.isPair_ofEmbedding _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide) rfl rfl)
    (hK.isPair_ofEmbedding _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide) rfl rfl)
    (hK.isPair_ofEmbedding _ (Finset.mem_univ _) (Finset.mem_univ _) (by decide) rfl rfl)
    (disjoint_toFinset_embedding ι (by decide) (by decide) (by decide) (by decide))
    (disjoint_toFinset_embedding ι (by decide) (by decide) (by decide) (by decide))
    (disjoint_toFinset_embedding ι (by decide) (by decide) (by decide) (by decide))

/-- In `T₁`, the pair on `b` gives `[c⁺(v), c⁻(v), r⁺(g(u, v))]`, by (H2). -/
theorem contract_T₁_b (h₂ : K.Deletes) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (T₁ ι nil g b c r) (ranked_T₁ ι hg)) {s(ι 3, ι 4)} =
      Finsupp.single (CommutativeConfiguration.mk f (T₁' ι nil g b c r) (ranked_T₁' ι hg)) 1 :=
  h₂.ofEmbedding _ _ (by decide) (by decide) (by decide) rfl rfl (by decide) fun _ _ => rfl

/-- The pair on `c` then gives `[r⁺(g(u, v))]`, by (H2). -/
theorem contract_T₁'_c (h₂ : K.Deletes) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (T₁' ι nil g b c r) (ranked_T₁' ι hg))
        {s(ι 5, ι 6)} =
      Finsupp.single (CommutativeConfiguration.mk f (R ι nil g r) (ranked_R ι hg)) 1 :=
  h₂.ofEmbedding _ _ (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by intro l hl; fin_cases hl; rfl)

/-- In `T₂`, the pair on `b` gives `[c⁺(u), c⁻(u), r⁺(g(u, u))]`, by (H1). -/
theorem contract_T₂_b (h₁ : K.Eliminates) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (T₂ ι nil g b c r) (ranked_T₂ ι hg)) {s(ι 3, ι 4)} =
      Finsupp.single (CommutativeConfiguration.mk f (T₂' ι nil g c r) (ranked_T₂' ι hg)) 1 :=
  h₁.ofEmbedding _ _ (.var 2) (by decide) (by decide) (by decide) rfl rfl (by simp [Term.vars])
    (by decide) (by intro l hl; fin_cases hl <;> rfl)

/-- The pair on `c` then gives `[r⁺(g(u, u))]`, by (H2). -/
theorem contract_T₂'_c (h₂ : K.Deletes) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (T₂' ι nil g c r) (ranked_T₂' ι hg))
        {s(ι 5, ι 6)} =
      Finsupp.single (CommutativeConfiguration.mk f (R' ι nil g r) (ranked_R' ι hg)) 1 :=
  h₂.ofEmbedding _ _ (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by intro l hl; fin_cases hl; rfl)

omit [DecidableEq Pos] in
/-- `[r⁺(g(u, v))] ≠ [r⁺(g(u, u))]`: two variables against one. -/
theorem mk_R_ne_mk_R' (hg : ar g = 2) :
    CommutativeConfiguration.mk f (R ι nil g r) (ranked_R ι hg) ≠
      CommutativeConfiguration.mk f (R' ι nil g r) (ranked_R' ι hg) :=
  mk_ofEmbedding_ne {2} (by
    simp only [Finset.inter_self, Finset.singleton_biUnion]
    show ([2, 3] : List ℕ).toFinset.card ≠ ([2, 2] : List ℕ).toFinset.card
    decide)

end Contractions

/-! ## Remark 3.21 -/

section Remark

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {ar : Symbol → ℕ} {f nil g a b c e r : Symbol}
  {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
    (CommutativeConfiguration ar f nil Pos)} (ι : Fin 7 ↪ Pos)

open LinearContractionSystem

/-- **`α = β`** (Paper II at main c21fa109, Remark 3.21, ALG-124): under (H3), the two weights at
the pair on `a` of `C₂ = [a⁺(f(x, y)), a⁻(f(u, v)), b⁺(x), b⁻(u), c⁺(y), c⁻(v), r⁺(g(u, v))]` are
equal, since `C₂` is also the configuration of the list with `f(y, x)` in place of `f(x, y)`, for
which (H3) exchanges the two unifiers, and `T₁ ≠ T₂`. This uses neither (H1), (H2) nor (C4). -/
theorem eq_of_decomposes (hf : ar f = 2) (hg : ar g = 2)
    {w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k} (h₃ : K.Decomposes w₁ w₂) :
    w₁ (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg)) s(ι 0, ι 1) =
      w₂ (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg)) s(ι 0, ι 1) := by
  have h := contract_C₂'_a (a := a) (b := b) (c := c) (r := r) ι h₃ hf hg
  rw [mk_C₂'_eq ι hf hg, contract_C₂_a ι h₃ hf hg] at h
  exact eq_of_two_readings (mk_T₁_ne_mk_T₂ ι hg) h

/-- **Staging forces the weights `1` and `0`** (Paper II at main c21fa109, Remark 3.21, ALG-124):
under (H1), (H2) and (H3), (C4) at `C₁` and at `C₂` forces the weight `1` on `θ₁` and `0` on `θ₂` at
the pair on `a` of `C₂`. In `C₂`, the pairs on `b` and on `c` give `C₀` and then
`[r⁺(g(u, v))]`; the pair on `a` first gives `α T₁ + β T₂`, and then
`α [r⁺(g(u, v))] + β [r⁺(g(u, u))]`. -/
theorem weights_of_stagedAt (hK : K.OnCommutativeLists) (hf : ar f = 2) (hg : ar g = 2)
    (h₁ : K.Eliminates) (h₂ : K.Deletes)
    {w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k} (h₃ : K.Decomposes w₁ w₂)
    (hs₁ : K.StagedAt (CommutativeConfiguration.mk f (C₁ ι f nil g a e r) (ranked_C₁ ι hf hg)))
    (hs₂ : K.StagedAt (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg))) :
    w₁ (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg)) s(ι 0, ι 1) = 1 ∧
      w₂ (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg))
        s(ι 0, ι 1) = 0 :=
  weights_of_stagedAt'
    (ne_of_disjoint_toFinset
      (disjoint_toFinset_embedding ι (by decide) (by decide) (by decide) (by decide)))
    (ne_of_disjoint_toFinset
      (disjoint_toFinset_embedding ι (by decide) (by decide) (by decide) (by decide)))
    (ne_of_disjoint_toFinset
      (disjoint_toFinset_embedding ι (by decide) (by decide) (by decide) (by decide)))
    (isMatching_C₂ ι hK hf hg) hs₂ (contract_C₂_b ι h₁ hf hg) (contract_B_c ι h₁ hf hg)
    (contract_C₀_of_stagedAt ι hK hf hg h₁ h₂ hs₁) (contract_C₂_a ι h₃ hf hg)
    (contract_T₁_b ι h₂ hg) (contract_T₁'_c ι h₂ hg) (contract_T₂_b ι h₁ hg)
    (contract_T₂'_c ι h₂ hg) (mk_R_ne_mk_R' ι hg)

/-- **No staging at the two witnesses** (Paper II at main c21fa109, Remark 3.21, ALG-124), in its
strongest form here: under (H1), (H2) and (H3) with weights that may depend on the configuration
and the pair, (C4) fails at `C₁` or at `C₂`, for any symbols `a, b, c, e, r` and `g` with `g` of
arity two. -/
theorem false_of_stagedAt (hK : K.OnCommutativeLists) (hf : ar f = 2) (hg : ar g = 2)
    (h₁ : K.Eliminates) (h₂ : K.Deletes)
    {w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k} (h₃ : K.Decomposes w₁ w₂)
    (hs₁ : K.StagedAt (CommutativeConfiguration.mk f (C₁ ι f nil g a e r) (ranked_C₁ ι hf hg)))
    (hs₂ : K.StagedAt (CommutativeConfiguration.mk f (C₂ ι f nil g a b c r) (ranked_C₂ ι hf hg))) :
    False := by
  obtain ⟨h1, h0⟩ := weights_of_stagedAt ι hK hf hg h₁ h₂ h₃ hs₁ hs₂
  have h := eq_of_decomposes (a := a) (b := b) (c := c) (r := r) ι hf hg h₃
  rw [h1, h0] at h
  exact one_ne_zero h

end Remark

/-! ## Proposition 3.20 -/

section Proposition

variable {Symbol : Type u} {Pos : Type v} (ι : Fin 7 ↪ Pos) (f nil g a b r : Symbol)

/-- The items of Proposition 3.20's `C = [a⁺(f(x, y)), r⁺(g(x, y))] [a⁻(f(u, v)), b⁺(u), b⁻(v)]`,
at the indices `0, 2, 1, 3, 4`. -/
def itemsC₃ : Fin 7 → Item Symbol :=
  ![.literal ⟨.pos, a, Term.binary f nil (.var 0) (.var 1)⟩,
    .literal ⟨.neg, a, Term.binary f nil (.var 2) (.var 3)⟩,
    .literal ⟨.pos, r, Term.binary g nil (.var 0) (.var 1)⟩, .literal ⟨.pos, b, .var 2⟩,
    .literal ⟨.neg, b, .var 3⟩, .term (.var 0), .term (.var 0)]

/-- The items of `[r⁺(g(u, v)), b⁺(u), b⁻(v)]` and `[r⁺(g(v, u)), b⁺(u), b⁻(v)]`, the two terms of
the contraction of `C` along its pair on `a`, at the indices `2, 3, 4`. -/
def itemsU (t t' : Term Symbol) : Fin 7 → Item Symbol :=
  ![.term (.var 0), .term (.var 0), .literal ⟨.pos, r, Term.binary g nil t t'⟩,
    .literal ⟨.pos, b, .var 2⟩, .literal ⟨.neg, b, .var 3⟩, .term (.var 0), .term (.var 0)]

/-- The items of `[a⁺(f(x, y)), a⁻(f(v, v)), r⁺(g(x, y))]`, `C` after its pair on `b`, at the
indices `0, 1, 2`. -/
def itemsV : Fin 7 → Item Symbol :=
  ![.literal ⟨.pos, a, Term.binary f nil (.var 0) (.var 1)⟩,
    .literal ⟨.neg, a, Term.binary f nil (.var 3) (.var 3)⟩,
    .literal ⟨.pos, r, Term.binary g nil (.var 0) (.var 1)⟩, .term (.var 0), .term (.var 0),
    .term (.var 0), .term (.var 0)]

/-- The item `r⁺(g(v, v))` of the outcome. -/
def itemRvv : Item Symbol := .literal ⟨.pos, r, Term.binary g nil (.var 3) (.var 3)⟩

/-- Proposition 3.20's `C` on the positions `ι 0, …, ι 4`. -/
noncomputable def C₃ : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {0, 1, 2, 3, 4} (itemsC₃ f nil g a b r)

/-- `[r⁺(g(u, v)), b⁺(u), b⁻(v)]` on `ι 2, ι 3, ι 4`. -/
noncomputable def U₁ : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {2, 3, 4} (itemsU nil g b r (.var 2) (.var 3))

/-- `[r⁺(g(v, u)), b⁺(u), b⁻(v)]` on `ι 2, ι 3, ι 4`. -/
noncomputable def U₂ : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {2, 3, 4} (itemsU nil g b r (.var 3) (.var 2))

/-- `[a⁺(f(x, y)), a⁻(f(v, v)), r⁺(g(x, y))]` on `ι 0, ι 1, ι 2`. -/
noncomputable def V : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {0, 1, 2} (itemsV f nil g a r)

/-- The outcome `[r⁺(g(v, v))]`, on the position `ι 2`. -/
noncomputable def Rvv : PlacedList Symbol Pos :=
  PlacedList.ofEmbedding ι {2} fun _ => itemRvv nil g r

end Proposition

section PropositionContractions

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {ar : Symbol → ℕ} {f nil g a b r : Symbol}
  {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
    (CommutativeConfiguration ar f nil Pos)} (ι : Fin 7 ↪ Pos)

open LinearContractionSystem CommutativeConfiguration

omit [DecidableEq Pos] in
theorem ranked_C₃ (hf : ar f = 2) (hg : ar g = 2) : (C₃ ι f nil g a b r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact Term.ranked_binary hf (.var _) (.var _)
      | exact Term.ranked_binary hg (.var _) (.var _)

omit [DecidableEq Pos] in
theorem ranked_U₁ (hg : ar g = 2) : (U₁ ι nil g b r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact Term.ranked_binary hg (.var _) (.var _)

omit [DecidableEq Pos] in
theorem ranked_U₂ (hg : ar g = 2) : (U₂ ι nil g b r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact Term.ranked_binary hg (.var _) (.var _)

omit [DecidableEq Pos] in
theorem ranked_V (hf : ar f = 2) (hg : ar g = 2) : (V ι f nil g a r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun l _ => by
    fin_cases l
    all_goals first
      | exact .var _
      | exact Term.ranked_binary hf (.var _) (.var _)
      | exact Term.ranked_binary hg (.var _) (.var _)

omit [DecidableEq Pos] in
theorem ranked_Rvv (hg : ar g = 2) : (Rvv ι nil g r).Ranked ar nil :=
  PlacedList.ranked_ofEmbedding fun _ _ => Term.ranked_binary hg (.var _) (.var _)

/-- In `C`, the pair on `a` gives `α [r⁺(g(u, v)), b⁺(u), b⁻(v)] + β [r⁺(g(v, u)), b⁺(u), b⁻(v)]`,
by (H3). -/
theorem contract_C₃_a {w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k}
    (h₃ : K.Decomposes w₁ w₂) (hf : ar f = 2) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg))
        {s(ι 0, ι 1)} =
      w₁ (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg)) s(ι 0, ι 1) •
          Finsupp.single (CommutativeConfiguration.mk f (U₁ ι nil g b r) (ranked_U₁ ι hg)) 1 +
        w₂ (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg))
            s(ι 0, ι 1) •
          Finsupp.single (CommutativeConfiguration.mk f (U₂ ι nil g b r) (ranked_U₂ ι hg)) 1 :=
  h₃.ofEmbedding _ _ _ (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by intro l hl; fin_cases hl <;> rfl) (by intro l hl; fin_cases hl <;> rfl)

/-- The pair on `b` then gives `[r⁺(g(v, v))]` from `[r⁺(g(u, v)), b⁺(u), b⁻(v)]`, by (H1). -/
theorem contract_U₁_b (h₁ : K.Eliminates) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (U₁ ι nil g b r) (ranked_U₁ ι hg)) {s(ι 3, ι 4)} =
      Finsupp.single (CommutativeConfiguration.mk f (Rvv ι nil g r) (ranked_Rvv ι hg)) 1 :=
  h₁.ofEmbedding _ _ (.var 3) (by decide) (by decide) (by decide) rfl rfl (by simp [Term.vars])
    (by decide) (by intro l hl; fin_cases hl; rfl)

/-- And `[r⁺(g(v, v))]` from `[r⁺(g(v, u)), b⁺(u), b⁻(v)]`, by (H1). -/
theorem contract_U₂_b (h₁ : K.Eliminates) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (U₂ ι nil g b r) (ranked_U₂ ι hg)) {s(ι 3, ι 4)} =
      Finsupp.single (CommutativeConfiguration.mk f (Rvv ι nil g r) (ranked_Rvv ι hg)) 1 :=
  h₁.ofEmbedding _ _ (.var 3) (by decide) (by decide) (by decide) rfl rfl (by simp [Term.vars])
    (by decide) (by intro l hl; fin_cases hl; rfl)

/-- In `C`, the pair on `b` gives `[a⁺(f(x, y)), a⁻(f(v, v)), r⁺(g(x, y))]`, by (H1). -/
theorem contract_C₃_b (h₁ : K.Eliminates) (hf : ar f = 2) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg))
        {s(ι 3, ι 4)} =
      Finsupp.single (CommutativeConfiguration.mk f (V ι f nil g a r) (ranked_V ι hf hg)) 1 :=
  h₁.ofEmbedding _ _ (.var 3) (by decide) (by decide) (by decide) rfl rfl (by simp [Term.vars])
    (by decide) (by intro l hl; fin_cases hl <;> rfl)

/-- The pair on `a` then gives `γ [r⁺(g(v, v))]`, by the fourth kind of pair. -/
theorem contract_V_a {γ : k} (h₄ : K.Identifies γ) (hf : ar f = 2) (hg : ar g = 2) :
    K.contract (CommutativeConfiguration.mk f (V ι f nil g a r) (ranked_V ι hf hg))
        {s(ι 0, ι 1)} =
      γ • Finsupp.single (CommutativeConfiguration.mk f (Rvv ι nil g r) (ranked_Rvv ι hg)) 1 :=
  h₄.ofEmbedding _ _ (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by intro l hl; fin_cases hl; rfl)

/-- **The two orders of Proposition 3.20** (Paper II at main c21fa109, ALG-026): under (H1),
(H3) and the fourth kind of pair, the pair on `a` and then the pair on `b` give
`(α + β) [r⁺(g(v, v))]`, and the other order gives `γ [r⁺(g(v, v))]`. With the weights
`α = β = γ = 1` of commutative contraction these are the paper's `2 [r⁺(g(u, u))]` and
`[r⁺(g(u, u))]`. -/
theorem contract_C₃_orders {w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k}
    {γ : k} (h₁ : K.Eliminates) (h₃ : K.Decomposes w₁ w₂) (h₄ : K.Identifies γ)
    (hf : ar f = 2) (hg : ar g = 2) :
    K.contractLinear {s(ι 3, ι 4)}
        (K.contract (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg))
          {s(ι 0, ι 1)}) =
      (w₁ (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg)) s(ι 0, ι 1) +
          w₂ (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg))
            s(ι 0, ι 1)) •
        Finsupp.single (CommutativeConfiguration.mk f (Rvv ι nil g r) (ranked_Rvv ι hg)) 1 ∧
    K.contractLinear {s(ι 0, ι 1)}
        (K.contract (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg))
          {s(ι 3, ι 4)}) =
      γ • Finsupp.single (CommutativeConfiguration.mk f (Rvv ι nil g r) (ranked_Rvv ι hg)) 1 := by
  constructor
  · rw [contract_C₃_a ι h₃ hf hg, map_add, map_smul, map_smul, contractLinear_single,
      contractLinear_single, contract_U₁_b ι h₁ hg, contract_U₂_b ι h₁ hg, add_smul]
  · rw [contract_C₃_b ι h₁ hf hg, contractLinear_single, contract_V_a ι h₄ hf hg]

/-- **Staging at Proposition 3.20's configuration** (Paper II at main c21fa109, ALG-026): (C4) at
`C` forces `α + β = γ` only. Commutative contraction (`α = β = γ = 1`) fails it, as the proposition
states, but the mean over the unifiers (`α = β = 1/2`, `γ = 1`) does not: Remark 3.21 is what rules
the mean out. -/
theorem add_eq_of_stagedAt_C₃ (hK : K.OnCommutativeLists)
    {w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k} {γ : k} (h₁ : K.Eliminates)
    (h₃ : K.Decomposes w₁ w₂) (h₄ : K.Identifies γ) (hf : ar f = 2) (hg : ar g = 2)
    (hs : K.StagedAt (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg))) :
    w₁ (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg)) s(ι 0, ι 1) +
      w₂ (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg)) s(ι 0, ι 1) =
      γ := by
  obtain ⟨hPQ, hQP⟩ := contract_C₃_orders ι h₁ h₃ h₄ hf hg
  have hm : K.IsMatching (CommutativeConfiguration.mk f (C₃ ι f nil g a b r) (ranked_C₃ ι hf hg))
      ({s(ι 0, ι 1)} ∪ {s(ι 3, ι 4)}) := by
    rw [← Finset.insert_eq]
    exact isMatching_pair (hK.isPair_ofEmbedding _ (by decide) (by decide) (by decide) rfl rfl)
      (hK.isPair_ofEmbedding _ (by decide) (by decide) (by decide) rfl rfl)
      (disjoint_toFinset_embedding ι (by decide) (by decide) (by decide) (by decide))
  have hd : Disjoint ({s(ι 0, ι 1)} : Finset (Sym2 Pos)) {s(ι 3, ι 4)} :=
    Finset.disjoint_singleton.2 (ne_of_disjoint_toFinset
      (disjoint_toFinset_embedding ι (by decide) (by decide) (by decide) (by decide)))
  have e₁ := hs.contract_union hd hm
  have e₂ := hs.contract_union hd.symm (by rwa [Finset.union_comm])
  rw [Finset.union_comm, e₂, hQP] at e₁
  rw [hPQ] at e₁
  have h := congrArg (fun w => w (CommutativeConfiguration.mk f (Rvv ι nil g r) (ranked_Rvv ι hg)))
    e₁
  simp only [smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
  exact h.symm

end PropositionContractions

end ListObstruction

namespace LinearContractionSystem.OnCommutativeLists

variable {k : Type*} [Field k] {Symbol : Type u} {Pos : Type v} [DecidableEq Pos]
  {ar : Symbol → ℕ} {f nil : Symbol}
  {K : LinearContractionSystem k Symbol (Option (Sign × Symbol)) Pos
    (CommutativeConfiguration ar f nil Pos)}

/-- **No staged contraction on lists, with weights read from the configuration** (Paper II at main
c21fa109, Remark 3.21, ALG-124): a linear contraction system on the ranked lists modulo a
commutative binary symbol `f`, with seven positions, that satisfies (H1), (H2) and (H3) with
weights that may depend on the configuration and the pair is not staged. -/
theorem not_staged_of_decomposes (hK : K.OnCommutativeLists) (hf : ar f = 2) (ι : Fin 7 ↪ Pos)
    (h₁ : K.Eliminates) (h₂ : K.Deletes)
    {w₁ w₂ : CommutativeConfiguration ar f nil Pos → Sym2 Pos → k} (h₃ : K.Decomposes w₁ w₂) :
    ¬ K.Staged := fun hs =>
  ListObstruction.false_of_stagedAt (g := f) (a := f) (b := f) (c := f) (e := f) (r := f) ι hK hf
    hf h₁ h₂ h₃ (hs.stagedAt _) (hs.stagedAt _)

/-- **No staged contraction on lists** (Paper II at main c21fa109, Remark 3.21, ALG-124): take a
linear contraction system with the types and configurations of commutative contraction, on
positions with at least seven elements, and suppose that it satisfies (H1), (H2) and (H3) with
constants `α` and `β`. Then (C4) fails. -/
theorem not_staged (hK : K.OnCommutativeLists) (hf : ar f = 2) (hPos : Nonempty (Fin 7 ↪ Pos))
    (h₁ : K.Eliminates) (h₂ : K.Deletes) {α β : k} (h₃ : K.DecomposesWith α β) : ¬ K.Staged :=
  hK.not_staged_of_decomposes hf hPos.some h₁ h₂ h₃

/-- **The weights of commutative contraction** (Paper II at main c21fa109, Remark 3.21, ALG-124,
and the conclusion "(C4) fails" of Proposition 3.20, ALG-026): a system that agrees with
commutative unification on (H1)–(H3), with `α = β = 1`, is not staged. That commutative
contraction itself satisfies (H1)–(H3) is the remark's claim; it is not proved here. -/
theorem not_staged_of_unifiers (hK : K.OnCommutativeLists) (hf : ar f = 2)
    (hPos : Nonempty (Fin 7 ↪ Pos)) (h₁ : K.Eliminates) (h₂ : K.Deletes)
    (h₃ : K.DecomposesWith 1 1) : ¬ K.Staged :=
  hK.not_staged hf hPos h₁ h₂ h₃

/-- **The mean over the unifiers** (Paper II at main c21fa109, Remark 3.21, ALG-124): a system that
satisfies (H1)–(H3) with `α = β = 1/2` is not staged. That the mean over the unifiers of
commutative contraction satisfies (H1)–(H3) is the remark's claim; it is not proved here. -/
theorem not_staged_of_mean (hK : K.OnCommutativeLists) (hf : ar f = 2)
    (hPos : Nonempty (Fin 7 ↪ Pos)) (h₁ : K.Eliminates) (h₂ : K.Deletes)
    (h₃ : K.DecomposesWith (1 / 2) (1 / 2)) : ¬ K.Staged :=
  hK.not_staged hf hPos h₁ h₂ h₃

/-- **Commutative unification fails staging** (Paper II at main c21fa109, Proposition 3.20,
ALG-026, its first claim "(C4) fails"): a system with the types and configurations of commutative
contraction that agrees with commutative unification on (H1), (H3) with `α = β = 1` and the
fourth kind of pair with `γ = 1` is not staged at Proposition 3.20's configuration, for any symbols
`a, b, r` and `g` with `g` of arity two. That commutative contraction is such a system, and the
proposition's other values, are not proved here. -/
theorem not_stagedAt_of_unifiers (hK : K.OnCommutativeLists) (hf : ar f = 2) (ι : Fin 7 ↪ Pos)
    {g a b r : Symbol} (hg : ar g = 2) (h₁ : K.Eliminates) (h₃ : K.DecomposesWith 1 1)
    (h₄ : K.Identifies 1) :
    ¬ K.StagedAt (CommutativeConfiguration.mk f (ListObstruction.C₃ ι f nil g a b r)
      (ListObstruction.ranked_C₃ ι hf hg)) := fun hs => by
  have h := ListObstruction.add_eq_of_stagedAt_C₃ ι hK h₁ h₃ h₄ hf hg hs
  rw [add_eq_right] at h
  exact one_ne_zero h

end LinearContractionSystem.OnCommutativeLists

end Contraction
