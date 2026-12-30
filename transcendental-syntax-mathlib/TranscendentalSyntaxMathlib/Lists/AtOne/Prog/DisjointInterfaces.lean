import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Interfaces

/-!
# The structure isomorphisms on interfaces with no common symbol

Paper III (Logic) at main 34894def, Definition 2.7 (LOG-007): for interfaces with no common
symbol, the tensor product is their union (`Interface.signed_tensor_of_disjoint`), and an
interface is determined by its signed symbols (`Interface.eq_of_signed_eq`). So for interfaces
with pairwise no common symbol `(R ⊗ S) ⊗ Q = R ⊗ (S ⊗ Q)` and `R ⊗ S = S ⊗ R`, and `R ⊗ I = R`
(`InterfaceProg.tensorObj_assoc_of_disjoint`, `InterfaceProg.tensorObj_comm_of_disjoint`,
`InterfaceProg.tensorObj_tensorUnit`), and the associator, the symmetry and the right unitor of
`Prog` are identities (`InterfaceProg.associator_hom_eq_eqToHom`,
`InterfaceProg.braiding_hom_eq_eqToHom`, `InterfaceProg.rightUnitor_hom_eq_eqToHom`): wires of
relabellings that keep every symbol (`Interface.val_assoc`, `Interface.val_swap`,
`Interface.val_rightUnit`, `InterfaceProg.eq_eqToHom_of_hom_eq_wires`). So the equalities of
Paper III between predicates on these interfaces, as in Proposition 3.11(2) (LOG-019), are literal
equalities of predicates on one interface.

Package declarations used: `Logic.Prog`, `Logic.Prog.Relabelling`, `Logic.Prog.Relabelling.symm`,
the field `Logic.Prog.Relabelling.toEquiv`, `Logic.Prog.id_eq_wires`, `Logic.Prog.wires` (from
`ExecutionRules/Category.lean`); `Logic.Prog.Relabelling.swap`, `Logic.Prog.associator_hom_def`,
`Logic.Prog.rightUnitor_hom_def`, `Logic.Prog.tensorHom_def'`, `Logic.Prog.tensorHom_id_wires`,
`Logic.Prog.tensorHom_wires_id`, `Logic.Prog.wiresIso_hom`, `Logic.Prog.wiresIso_inv`,
`Logic.Prog.wires_comp_wires`, `Logic.Prog.wires_congr` (from `ExecutionRules/Monoidal.lean`);
`Interface`, `Interface.copy_of_disjoint`, `Interface.disjoint_empty_right`, `Interface.empty`,
`Interface.emptyRelabelling`, the field `Interface.sign`, `Interface.signed`,
`Interface.signed_tensor_of_disjoint`, the field `Interface.symbols`, `Interface.tensor`,
`Interface.tensorRelabelling`, `Interface.toProg`, `InterfaceProg`, `InterfaceProg.inducingData`,
`InterfaceProg.toCalculus`, `InterfaceProg.εIso`, `InterfaceProg.μIso` (from
`Lists/AtOne/Prog/Interfaces.lean`).

No core declarations are used.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.AtOne

open CategoryTheory MonoidalCategory Contraction.Logic

universe u

namespace Interface

variable {Sym : Type u}

/-- A symbol of an interface is one of its signed symbols, with some sign. -/
theorem mem_symbols_iff_signed {R : Interface Sym} {x : Sym} :
    x ∈ R.symbols ↔ ∃ s, (s, x) ∈ R.signed :=
  ⟨fun h => ⟨R.sign ⟨x, h⟩, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

/-- An interface is determined by its signed symbols. -/
theorem eq_of_signed_eq {R S : Interface Sym} (h : R.signed = S.signed) : R = S := by
  have hs : R.symbols = S.symbols := Finset.ext fun x => by
    rw [mem_symbols_iff_signed, mem_symbols_iff_signed, h]
  rcases R with ⟨A, sA⟩
  rcases S with ⟨B, sB⟩
  dsimp only at hs
  subst hs
  congr 1
  funext a
  have ha : (sA a, (a : Sym)) ∈ Interface.signed ⟨A, sA⟩ := ⟨a.2, rfl⟩
  rw [h] at ha
  exact ha.2

variable [Infinite Sym]

/-- For interfaces with no common symbol, a symbol of `R ⊗ S` is a symbol of `R` or of `S`. -/
theorem mem_tensor_of_disjoint {R S : Interface Sym} (h : Disjoint R.symbols S.symbols)
    {x : Sym} : x ∈ (R.tensor S).symbols ↔ x ∈ R.symbols ∨ x ∈ S.symbols := by
  simp only [mem_symbols_iff_signed, signed_tensor_of_disjoint h, Set.mem_union, exists_or]

/-- For interfaces with pairwise no common symbol, `R ⊗ S` and `Q` have no common symbol. -/
theorem disjoint_tensor_left {R S Q : Interface Sym} (hRS : Disjoint R.symbols S.symbols)
    (hRQ : Disjoint R.symbols Q.symbols) (hSQ : Disjoint S.symbols Q.symbols) :
    Disjoint (R.tensor S).symbols Q.symbols :=
  Finset.disjoint_left.2 fun _ hx => ((mem_tensor_of_disjoint hRS).1 hx).elim
    (fun h => Finset.disjoint_left.1 hRQ h) (fun h => Finset.disjoint_left.1 hSQ h)

/-- For interfaces with pairwise no common symbol, `R` and `S ⊗ Q` have no common symbol. -/
theorem disjoint_tensor_right {R S Q : Interface Sym} (hRS : Disjoint R.symbols S.symbols)
    (hRQ : Disjoint R.symbols Q.symbols) (hSQ : Disjoint S.symbols Q.symbols) :
    Disjoint R.symbols (S.tensor Q).symbols :=
  Finset.disjoint_right.2 fun _ hx => ((mem_tensor_of_disjoint hSQ).1 hx).elim
    (fun h => Finset.disjoint_right.1 hRS h) (fun h => Finset.disjoint_right.1 hRQ h)

/-- For interfaces with pairwise no common symbol, `(R ⊗ S) ⊗ Q = R ⊗ (S ⊗ Q)`. -/
theorem tensor_assoc_of_disjoint {R S Q : Interface Sym} (hRS : Disjoint R.symbols S.symbols)
    (hRQ : Disjoint R.symbols Q.symbols) (hSQ : Disjoint S.symbols Q.symbols) :
    (R.tensor S).tensor Q = R.tensor (S.tensor Q) :=
  eq_of_signed_eq (by
    rw [signed_tensor_of_disjoint (disjoint_tensor_left hRS hRQ hSQ),
      signed_tensor_of_disjoint hRS, signed_tensor_of_disjoint (disjoint_tensor_right hRS hRQ hSQ),
      signed_tensor_of_disjoint hSQ, Set.union_assoc])

/-- For interfaces with no common symbol, `R ⊗ S = S ⊗ R`. -/
theorem tensor_comm_of_disjoint {R S : Interface Sym} (h : Disjoint R.symbols S.symbols) :
    R.tensor S = S.tensor R :=
  eq_of_signed_eq (by
    rw [signed_tensor_of_disjoint h, signed_tensor_of_disjoint h.symm, Set.union_comm])

/-- `R ⊗ ∅ = R`. -/
theorem tensor_empty (R : Interface Sym) : R.tensor Interface.empty = R :=
  eq_of_signed_eq (by
    rw [signed_tensor_of_disjoint (disjoint_empty_right R)]
    exact Set.union_eq_left.2 fun _ ha => absurd ha.1 (Finset.notMem_empty _))

/-- The relabellings of the associator keep every symbol, for interfaces with pairwise no
common symbol. -/
theorem val_assoc {R S Q : Interface Sym} (hRS : Disjoint R.symbols S.symbols)
    (hRQ : Disjoint R.symbols Q.symbols) (hSQ : Disjoint S.symbols Q.symbols)
    (a : ((R.tensor S).tensor Q).symbols) :
    Subtype.val ((R.tensorRelabelling (S.tensor Q)).toEquiv.symm
      (Sum.map id (S.tensorRelabelling Q).toEquiv.symm
        (Equiv.sumAssoc _ _ _ (Sum.map (R.tensorRelabelling S).toEquiv id
          (((R.tensor S).tensorRelabelling Q).toEquiv a))))) = Subtype.val a := by
  obtain ⟨y, rfl⟩ := ((R.tensor S).tensorRelabelling Q).toEquiv.symm.surjective a
  rw [Equiv.apply_symm_apply]
  rcases y with b | c
  · obtain ⟨z, rfl⟩ := (R.tensorRelabelling S).toEquiv.symm.surjective b
    simp only [Sum.map_inl, Equiv.apply_symm_apply]
    rcases z with r | s
    · rfl
    · exact (copy_of_disjoint (disjoint_tensor_right hRS hRQ hSQ)
        ((S.tensorRelabelling Q).toEquiv.symm (Sum.inl s))).trans (copy_of_disjoint hRS s).symm
  · exact ((copy_of_disjoint (disjoint_tensor_right hRS hRQ hSQ)
      ((S.tensorRelabelling Q).toEquiv.symm (Sum.inr c))).trans (copy_of_disjoint hSQ c)).trans
      (copy_of_disjoint (disjoint_tensor_left hRS hRQ hSQ) c).symm

/-- The relabellings of the right unitor keep every symbol. -/
theorem val_rightUnit (R : Interface Sym) (a : (R.tensor Interface.empty).symbols) :
    Subtype.val (Equiv.sumEmpty _ _ (Sum.map id emptyRelabelling.toEquiv.symm
      ((R.tensorRelabelling Interface.empty).toEquiv a))) = Subtype.val a := by
  obtain ⟨y, rfl⟩ := (R.tensorRelabelling Interface.empty).toEquiv.symm.surjective a
  rw [Equiv.apply_symm_apply]
  rcases y with r | ⟨x, hx⟩
  · rfl
  · exact absurd hx (Finset.notMem_empty x)

/-- The relabellings of the symmetry keep every symbol, for interfaces with no common
symbol. -/
theorem val_swap {R S : Interface Sym} (h : Disjoint R.symbols S.symbols)
    (a : (R.tensor S).symbols) :
    Subtype.val ((S.tensorRelabelling R).toEquiv.symm
      (Sum.swap ((R.tensorRelabelling S).toEquiv a))) = Subtype.val a := by
  obtain ⟨y, rfl⟩ := (R.tensorRelabelling S).toEquiv.symm.surjective a
  rw [Equiv.apply_symm_apply]
  rcases y with r | s
  · exact copy_of_disjoint h.symm r
  · exact (copy_of_disjoint h s).symm

end Interface

namespace InterfaceProg

variable {Sym : Type u}

/-- The wires of a relabelling that keeps every symbol are an identity. -/
theorem eq_eqToHom_of_hom_eq_wires {R S : InterfaceProg Sym} (h : R = S) {f : R ⟶ S}
    {e : Prog.Relabelling (Interface.toProg R) (Interface.toProg S)} (hf : f.hom = Prog.wires e)
    (he : ∀ a, Subtype.val (e.toEquiv a) = Subtype.val a) : f = eqToHom h := by
  subst h
  ext1
  rw [hf, eqToHom_refl, InducedCategory.id_hom, Prog.id_eq_wires]
  exact Prog.wires_congr fun a => Subtype.ext (he a)

variable [Infinite Sym]

/-- For interfaces with pairwise no common symbol, `(R ⊗ S) ⊗ Q = R ⊗ (S ⊗ Q)`. -/
theorem tensorObj_assoc_of_disjoint {R S Q : InterfaceProg Sym}
    (hRS : Disjoint R.symbols S.symbols) (hRQ : Disjoint R.symbols Q.symbols)
    (hSQ : Disjoint S.symbols Q.symbols) : (R ⊗ S) ⊗ Q = R ⊗ (S ⊗ Q) :=
  Interface.tensor_assoc_of_disjoint hRS hRQ hSQ

/-- For interfaces with no common symbol, `R ⊗ S = S ⊗ R`. -/
theorem tensorObj_comm_of_disjoint {R S : InterfaceProg Sym}
    (h : Disjoint R.symbols S.symbols) : R ⊗ S = S ⊗ R :=
  Interface.tensor_comm_of_disjoint h

/-- `R ⊗ I = R`. -/
theorem tensorObj_tensorUnit (R : InterfaceProg Sym) : R ⊗ 𝟙_ (InterfaceProg Sym) = R :=
  Interface.tensor_empty R

/-- **The associator is an identity** on interfaces with pairwise no common symbol. -/
theorem associator_hom_eq_eqToHom {R S Q : InterfaceProg Sym}
    (hRS : Disjoint R.symbols S.symbols) (hRQ : Disjoint R.symbols Q.symbols)
    (hSQ : Disjoint S.symbols Q.symbols) :
    (α_ R S Q).hom = eqToHom (tensorObj_assoc_of_disjoint hRS hRQ hSQ) := by
  have hP := (inducingData (Sym := Sym)).associator_eq R S Q
  simp only [inducedFunctor_map, inducingData, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Iso.refl_hom, μIso, Prog.wiresIso_hom, Prog.wiresIso_inv, Prog.tensorHom_def',
    Prog.associator_hom_def, Prog.tensorHom_wires_id, Prog.tensorHom_id_wires,
    Prog.wires_comp_wires] at hP
  exact eq_eqToHom_of_hom_eq_wires _ hP (Interface.val_assoc hRS hRQ hSQ)

/-- **The symmetry is an identity** on interfaces with no common symbol. -/
theorem braiding_hom_eq_eqToHom {R S : InterfaceProg Sym} (h : Disjoint R.symbols S.symbols) :
    (β_ R S).hom = eqToHom (tensorObj_comm_of_disjoint h) := by
  have hP : (β_ R S).hom.hom = Prog.wires (Interface.tensorRelabelling R S).symm.symm ≫
      (Prog.wires (Prog.Relabelling.swap (Interface.toProg R) (Interface.toProg S)) ≫
        Prog.wires (Interface.tensorRelabelling S R).symm) :=
    toCalculus.map_preimage _
  rw [Prog.wires_comp_wires, Prog.wires_comp_wires] at hP
  exact eq_eqToHom_of_hom_eq_wires _ hP (Interface.val_swap h)

/-- **The right unitor is an identity**. -/
theorem rightUnitor_hom_eq_eqToHom (R : InterfaceProg Sym) :
    (ρ_ R).hom = eqToHom (tensorObj_tensorUnit R) := by
  have hP := (inducingData (Sym := Sym)).rightUnitor_eq R
  simp only [inducedFunctor_map, inducingData, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Iso.refl_hom, μIso, εIso, Prog.wiresIso_inv, Prog.tensorHom_def', Prog.rightUnitor_hom_def,
    Prog.tensorHom_id_wires, Prog.wires_comp_wires] at hP
  exact eq_eqToHom_of_hom_eq_wires _ hP (Interface.val_rightUnit R)

end InterfaceProg

end Contraction.AtOne
