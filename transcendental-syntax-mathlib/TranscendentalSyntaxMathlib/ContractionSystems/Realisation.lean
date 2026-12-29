import TranscendentalSyntaxMathlib.ContractionSystems.StagingTheorem

/-!
# Realisation in contraction systems

Paper I (Structure) at main 63647c06, Sections 4.1, 4.3 and 4.4: Definition 4.4 (*Realisation*,
`def:realisation`, STR-047) for contraction systems, and the converses it gives: the last sentence
of Proposition 4.20(3) (*Comparing selections*, `staging:prop:compare`, STR-402), and condition (b)
for the map `Θ` of Theorem 4.24 (*The staging theorem*, `thm:staging`, STR-066).

* `RealisedZeroOn L` and `RealisedOn L`: the conditions (R0_L) and (R_L) on a set of types `L`;
  (R0) and (R) are `RealisedZeroOn Set.univ` and `RealisedOn Set.univ`.
* `isMatching_singleton`: a pair of a configuration is a matching of it.
* `toLoneFamily`: the isomorphism `r ↦ (1, r)` of `R_k` from the configuration of an object `y` to
  that of the family `(y)_{v ∈ {1}}` of one instance.
* `pairExecution`: **the one instance with its pair linked**: for an object `y` over a
  configuration on two positions `r` and `q` that form a pair with `C_y/{{r, q}}` defined, and a
  mark `m` between `1` and the marks of the pair, the execution
  `((y)_{v ∈ {1}}, {{(1, r), (1, q)}}, m)`, solvable by (C2), complete and connected.
* `marks_le_one_of_marksAtMostOne`: if `σ` gives every link of every object of `Int_{|σ|}(X)` at
  most one mark, it gives the types of such a pair at most one mark.
* `simpleOn_of_marksAtMostOne_genericOver`: **Proposition 4.20(3)**, its last sentence: under
  (R_L), `U_σ` is an isomorphism at `R_k^L` only if `σ` is simple on `L`.
  `forgetMarks_genericOver_tfae`: (3) at `R_k^L` under (R_L) as one statement.
* `coveringOn_of_stagingTheta_isEquivalence`: under (R_L), `Θ` is an equivalence at `R_k^L` only
  if (b) holds; `stagingTheta_genericOver_tfae`: under (R_L), `Θ` is an equivalence at `R_k^L`,
  exactly when it is one at every groupoid over `R_k^L`, exactly when (b) holds.

Readings of the paper's text, besides those of `ComparingSelections.lean` and
`StagingTheorem.lean` in this folder:
* A configuration on one position, or on two positions `r` and `q`, is an object of `R_k` whose
  positions are `r`, or `r` and `q` with `r ≠ q`. "`C/{{r, q}}` defined" is
  `K.contract C {s(r, q)} = some D` for some `D`.
* "At every groupoid over `R_k^L`" is read in the universes of `R_k^L`, the
  `GroupoidOver.{u, v, w, w', max (u + 1) v, u} K`, so that `R_k^L` is one of them; simple
  selections, and (b) for `Θ`, give equivalences at groupoids over `R_k^L` in every universe
  (`marksAtMostOne_of_simpleOn`, `stagingTheta_isEquivalence_of_coveringOn`).

The proof is the paper's (Appendix, proof of Proposition 4.20(3)): for complementary `ℓ, ℓ' ∈ L`,
(R_L) gives a configuration `D` on two positions, of types `ℓ` and `ℓ'`, that contracts along its
pair; it is an object of `R_k^L`, and its one instance with the pair linked is an object of
`Int_{|σ|}(R_k^L)` whose link has the types `{ℓ, ℓ'}`, so that `σ` gives `{ℓ, ℓ'}` at most one mark
when `U_σ` is an isomorphism at `R_k^L`. For `Θ`, expansion and the identification
`|σ| = (A ∪ B, Q'')` are equivalences, so `Θ` is one only if `U_σ` is, and `σ = (A, R₁) · (B, R₂)`
is simple on `L` exactly when (b) holds.

The package declarations used are `Selection` with its field `marks`
(`TranscendentalSyntaxMathlib/Algebra/Selections.lean`); `GroupoidOver` with its field `proj`,
and `GroupoidOver.Bundled` with its fields `Obj` and `over`
(`TranscendentalSyntaxMathlib/Algebra/GroupoidsOver.lean`); `ContractionSystem` with its fields
`Compl`, `typ`, `transport` and `contract`, `Unmatched`, `Unmatched.mapEquiv`, `sym2Equiv`,
`IsPair`, `IsMatching`, `Natural`, `TypesKept`, `Local`, `Staged`, `Configurations` with its fields
`S` and `C`, `ConfigurationHom` with its fields `toEquiv` and `transport_eq`, and
`ContractionSystem.GroupoidOver`
(`TranscendentalSyntaxMathlib/ContractionSystems/PartialSystems.lean`); `prod_unique`
(`TranscendentalSyntaxMathlib/ContractionSystems/ProductsOfFamilies.lean`); `Marked` with its
fields `y`, `N`, `c`, `res`, `isMatching`, `contract_eq`, `complete`, `one_le`, `le_marks` and
`eq_zero`, `pairTypes`, `pairTypes_toEquiv` and `isMatching_map`
(`TranscendentalSyntaxMathlib/ContractionSystems/MarkedMatchings.lean`); `fam`, and `Execution`
with its fields `toMarked` and `connected`
(`TranscendentalSyntaxMathlib/ContractionSystems/Families.lean`); `loneFamily`
(`TranscendentalSyntaxMathlib/ContractionSystems/Multiplicities.lean`); `Selection.support`,
`Selection.support_marks`, `SimpleOn`, `simpleOn_iff`, `OverTypes`, `forgetMarks`,
`forgetMarks_tfae`, `forgetMarks_isEquivalence`, `MarksAtMostOne`, `marksAtMostOne_of_simpleOn`,
`TypesIn`, `genericOver` and `overTypes_genericOver`
(`TranscendentalSyntaxMathlib/ContractionSystems/ComparingSelections.lean`); and `CoveringOn`,
`stagingTheta`, `simpleOn_symbolSelection_mul_iff`, `stagingTheta_isEquivalence_of_coveringOn`,
`stagingTheta_isEquivalence_genericOver_iff` and `marksAtMostOne_of_stagingTheta_isEquivalence`
(`TranscendentalSyntaxMathlib/ContractionSystems/StagingTheorem.lean`).
No core declaration is used.
-/

open CategoryTheory

universe u v w w' x x'

namespace Contraction

namespace ContractionSystem

variable {Sym : Type w} {Ty : Type w'} {Conf : Type u → Type v}
  (K : ContractionSystem Sym Ty Conf)

/-! ## Definition 4.4: realisation -/

/-- **(R0_L)** (Paper I, Definition 4.4, `def:realisation`, STR-047): every type in `L` is the type
of a configuration on one position, and every two complementary types `ℓ` and `ℓ'` in `L`,
possibly equal, are the types of a configuration on two positions. (R0) is
`RealisedZeroOn Set.univ`. -/
def RealisedZeroOn (L : Set Ty) : Prop :=
  (∀ a ∈ L, ∃ (C : K.Configurations) (r : C.S), (∀ r' : C.S, r' = r) ∧ K.typ C.C r = a) ∧
    ∀ a ∈ L, ∀ b ∈ L, K.Compl a b → ∃ (C : K.Configurations) (r q : C.S), r ≠ q ∧
      (∀ r' : C.S, r' = r ∨ r' = q) ∧ K.typ C.C r = a ∧ K.typ C.C q = b

/-- **(R_L)** (Paper I, Definition 4.4): (R0_L), and moreover such a configuration `C` on two
positions `r` and `q` can be chosen with `C/{{r, q}}` defined. (R) is `RealisedOn Set.univ`. -/
def RealisedOn (L : Set Ty) : Prop :=
  K.RealisedZeroOn L ∧ ∀ a ∈ L, ∀ b ∈ L, K.Compl a b → ∃ (C : K.Configurations) (r q : C.S),
    r ≠ q ∧ (∀ r' : C.S, r' = r ∨ r' = q) ∧ K.typ C.C r = a ∧ K.typ C.C q = b ∧
      ∃ D, K.contract C.C {s(r, q)} = some D

variable {K}

/-! ## The one instance with its pair linked -/

/-- A pair of `C` is a matching of `C`. -/
theorem isMatching_singleton {S : Type u} {C : Conf S} {t : Sym2 S} (h : K.IsPair C t) :
    K.IsMatching C {t} :=
  ⟨fun t' ht' => by rw [Finset.mem_singleton.1 ht']; exact h, fun _ ht _ ht' hne =>
    absurd ((Finset.mem_singleton.1 ht).trans (Finset.mem_singleton.1 ht').symm) hne⟩

section Forget

variable (h2 : K.Natural) {σ : Selection ℕ Ty} {X : GroupoidOver.{u, v, w, w', x, x'} K}

/-- The isomorphism `r ↦ (1, r)` of `R_k` from the configuration `C_y` of `y` to that of the family
`(y)_{v ∈ {1}}` of one instance, `∏_{v ∈ {1}} C_y`, by the right unit law (`prod_unique`). -/
noncomputable def toLoneFamily (y : X.Obj) :
    X.over.proj.obj y ⟶ (fam X).over.proj.obj (loneFamily y) :=
  ⟨(Equiv.uniqueSigma fun _ : PUnit => (X.over.proj.obj y).S).symm,
    (K.prod_unique (fun _ : PUnit => (X.over.proj.obj y).S) fun _ => (X.over.proj.obj y).C).symm⟩

/-- **The one instance of `y` with its pair linked** (Paper I, Appendix, the proofs of Proposition
4.20(3) and (4)): for an object `y` of `X` over a configuration `C_y` on two positions `r` and `q`
that form a pair, with `C_y/{{r, q}}` defined, and a mark `m` between `1` and the marks that the
selection `σ` gives the pair, the execution `((y)_{v ∈ {1}}, {{(1, r), (1, q)}}, m)`: solvable by
(C2), complete, as its pair covers every position, and connected, as it has one instance. -/
noncomputable def pairExecution (y : X.Obj) {r q : (X.over.proj.obj y).S}
    (hp : K.IsPair (X.over.proj.obj y).C s(r, q)) (hrq : ∀ r', r' = r ∨ r' = q)
    {D : Conf (Unmatched ({s(r, q)} : Finset (Sym2 (X.over.proj.obj y).S)))}
    (hD : K.contract (X.over.proj.obj y).C {s(r, q)} = some D)
    {m : ℕ} (hm : 1 ≤ m) (hσ : m ≤ σ.marks (K.pairTypes (X.over.proj.obj y).C s(r, q))) :
    Execution σ X where
  toMarked :=
    { y := loneFamily y
      N := ({s(r, q)} : Finset _).map (sym2Equiv (toLoneFamily y).toEquiv).toEmbedding
      c := Set.indicator
        ↑(({s(r, q)} : Finset _).map (sym2Equiv (toLoneFamily y).toEquiv).toEmbedding) fun _ => m
      res := K.transport (Unmatched.mapEquiv (toLoneFamily y).toEquiv {s(r, q)}) D
      isMatching := isMatching_map (toLoneFamily y) (isMatching_singleton hp)
      contract_eq := by
        rw [← (toLoneFamily y).transport_eq, h2 _ (isMatching_singleton hp), hD]
        rfl
      complete := fun p _ => ⟨_, Finset.mem_map_of_mem _ (Finset.mem_singleton_self _), by
        obtain ⟨⟨⟩, p⟩ := p
        rcases hrq p with h | h
        · exact Sym2.mem_map.2 ⟨r, Sym2.mem_mk_left _ _, by rw [h]; rfl⟩
        · exact Sym2.mem_map.2 ⟨q, Sym2.mem_mk_right _ _, by rw [h]; rfl⟩⟩
      one_le := fun _ ht => by
        rw [Set.indicator_of_mem (Finset.mem_coe.2 ht)]
        exact hm
      le_marks := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.1 ht
        obtain rfl := Finset.mem_singleton.1 ht₀
        rw [Set.indicator_of_mem (Finset.mem_coe.2 ht)]
        show m ≤ σ.marks (K.pairTypes _ (Sym2.map (toLoneFamily y).toEquiv s(r, q)))
        rw [pairTypes_toEquiv]
        exact hσ
      eq_zero := fun _ ht => Set.indicator_of_notMem (fun h => ht (Finset.mem_coe.1 h)) _ }
  connected := ⟨⟨PUnit.unit⟩, fun v w => by cases v; cases w; exact Relation.EqvGen.refl _⟩

include h2 in
/-- If `σ` gives at most one mark to every link of every object of `Int_{|σ|}(X)`, it gives at
most one mark to the types of the pair `{r, q}` of the configuration `C_y` of an object `y` of `X`
on the two positions `r` and `q`, with `C_y/{{r, q}}` defined: when `σ` marks the pair, the
execution of one instance of `y` with its pair linked is an object of `Int_{|σ|}(X)`
(`pairExecution`). -/
theorem marks_le_one_of_marksAtMostOne (hm : MarksAtMostOne σ X) (y : X.Obj)
    {r q : (X.over.proj.obj y).S} (hp : K.IsPair (X.over.proj.obj y).C s(r, q))
    (hrq : ∀ r', r' = r ∨ r' = q)
    {D : Conf (Unmatched ({s(r, q)} : Finset (Sym2 (X.over.proj.obj y).S)))}
    (hD : K.contract (X.over.proj.obj y).C {s(r, q)} = some D) :
    σ.marks (K.pairTypes (X.over.proj.obj y).C s(r, q)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos (σ.marks (K.pairTypes (X.over.proj.obj y).C s(r, q))) with h0 | h0
  · omega
  · have hσ : 1 ≤ σ.support.marks (K.pairTypes (X.over.proj.obj y).C s(r, q)) := by
      rw [Selection.support_marks]
      omega
    have h : σ.marks (K.pairTypes ((fam X).over.proj.obj (loneFamily y)).C
        (Sym2.map (toLoneFamily y).toEquiv s(r, q))) ≤ 1 :=
      hm (pairExecution h2 y hp hrq hD le_rfl hσ) _
        (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _))
    rwa [pairTypes_toEquiv] at h

include h2 in
/-- **Proposition 4.20(3)**, its last sentence (Paper I, `staging:prop:compare`, STR-402): under
(R_L), if `σ` gives at most one mark to every link of every object of `Int_{|σ|}(R_k^L)`, then `σ`
is simple on `L`: for complementary `ℓ, ℓ' ∈ L`, a configuration on two positions, of types `ℓ` and
`ℓ'`, that contracts along its pair is an object of `R_k^L`. -/
theorem simpleOn_of_marksAtMostOne_genericOver {L : Set Ty} (hR : K.RealisedOn L)
    (h : MarksAtMostOne σ (genericOver K L)) : K.SimpleOn L σ := by
  refine simpleOn_iff.2 fun a ha b hb hab => ?_
  obtain ⟨C, r, q, hne, hrq, hr, hq, D, hD⟩ := hR.2 a ha b hb hab
  have hC : K.TypesIn L C := fun r' => by
    rcases hrq r' with h' | h'
    · rw [h', hr]
      exact ha
    · rw [h', hq]
      exact hb
  have e : σ.marks (K.pairTypes C.C s(r, q)) ≤ 1 :=
    marks_le_one_of_marksAtMostOne h2 h
      ((⟨C, hC⟩ : {C : K.Configurations // K.TypesIn L C}) : (genericOver K L).Obj) (r := r)
      (q := q) ⟨r, q, hne, rfl, by
        show K.Compl (K.typ C.C r) (K.typ C.C q)
        rw [hr, hq]
        exact hab⟩ hrq hD
  rwa [pairTypes, Sym2.map_mk, hr, hq] at e

/-- **Proposition 4.20(3)** at `R_k^L` under (R_L), as one statement: `U_σ` is an equivalence at
`R_k^L`, exactly when it is an isomorphism there, bijective on objects and full; exactly when `σ`
gives at most one mark to every link of every object of `Int_{|σ|}(R_k^L)`; exactly when `σ` is
simple on `L`; exactly when `U_σ` is an equivalence at every groupoid over `R_k^L`. -/
theorem forgetMarks_genericOver_tfae {L : Set Ty} (hR : K.RealisedOn L) :
    [(forgetMarks h2 (σ := σ) (X := genericOver K L)).functor.IsEquivalence,
      Function.Bijective (forgetMarks h2 (σ := σ) (X := genericOver K L)).functor.obj ∧
        (forgetMarks h2 (σ := σ) (X := genericOver K L)).functor.Full,
      MarksAtMostOne σ (genericOver K L),
      K.SimpleOn L σ,
      ∀ X : GroupoidOver.{u, v, w, w', max (u + 1) v, u} K, OverTypes L X →
        (forgetMarks h2 (σ := σ) (X := X)).functor.IsEquivalence].TFAE := by
  tfae_have 1 ↔ 3 := (forgetMarks_tfae h2 (σ := σ) (X := genericOver K L)).out 1 3
  tfae_have 2 ↔ 3 := (forgetMarks_tfae h2 (σ := σ) (X := genericOver K L)).out 2 3
  tfae_have 3 → 4 := simpleOn_of_marksAtMostOne_genericOver h2 hR
  tfae_have 4 → 5 := fun hσ X hX =>
    forgetMarks_isEquivalence h2 (marksAtMostOne_of_simpleOn hX hσ)
  tfae_have 5 → 1 := fun h => h _ (overTypes_genericOver L)
  tfae_finish

end Forget

/-! ## The staging theorem: (b) for `Θ` -/

section Staging

variable (K) (h1 : K.TypesKept) (h2 : K.Natural) (h3 : K.Local) (h4 : K.Staged)
  {L R₁ R₂ : Set Ty} {A B : Set Sym}

/-- **The staging theorem, (b) for `Θ`** (Paper I, Theorem 4.24, `thm:staging`, STR-066): under
(R_L), if `Θ` is an equivalence at the generic groupoid `R_k^L`, then `L` is covering on `A ∩ B`
relative to `R₁`, as `σ = (A, R₁) · (B, R₂)` is then simple on `L` by Proposition 4.20(3). -/
theorem coveringOn_of_stagingTheta_isEquivalence (hR : K.RealisedOn L)
    (h : (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B (genericOver K L)).functor.IsEquivalence) :
    K.CoveringOn L (A ∩ B) R₁ :=
  K.simpleOn_symbolSelection_mul_iff.1 (simpleOn_of_marksAtMostOne_genericOver h2 hR
    (K.marksAtMostOne_of_stagingTheta_isEquivalence h1 h2 h3 h4 h))

/-- **The staging theorem at `R_k^L`** under (R_L), as one statement: `Θ` is an equivalence at the
generic groupoid `R_k^L`, exactly when it is one at every groupoid over `R_k^L`, exactly when (b)
holds: `L` is covering on `A ∩ B` relative to `R₁`. -/
theorem stagingTheta_genericOver_tfae (hR : K.RealisedOn L) :
    [(K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B (genericOver K L)).functor.IsEquivalence,
      ∀ X : GroupoidOver.{u, v, w, w', max (u + 1) v, u} K, OverTypes L X →
        (K.stagingTheta h1 h2 h3 h4 R₁ R₂ A B X).functor.IsEquivalence,
      K.CoveringOn L (A ∩ B) R₁].TFAE := by
  tfae_have 1 ↔ 2 := K.stagingTheta_isEquivalence_genericOver_iff h1 h2 h3 h4
  tfae_have 1 → 3 := K.coveringOn_of_stagingTheta_isEquivalence h1 h2 h3 h4 hR
  tfae_have 3 → 1 :=
    K.stagingTheta_isEquivalence_of_coveringOn h1 h2 h3 h4 (overTypes_genericOver L)
  tfae_finish

end Staging

end ContractionSystem

end Contraction
