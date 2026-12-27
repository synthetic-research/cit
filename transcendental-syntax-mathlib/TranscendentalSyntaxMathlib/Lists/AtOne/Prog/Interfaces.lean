import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Transport
import TranscendentalSyntaxMathlib.Lists.AtOne.Identity
import TranscendentalSyntaxMathlib.Lists.AtOne.Prog.Calculus
import TranscendentalSyntaxMathlib.Lists.AtOne.Scalars
import TranscendentalSyntaxMathlib.Lists.AtOne.Staging

/-!
# Prog on interfaces in one set of symbols

Paper III (Logic) at main 0e8f3800, Definition 2.7 (LOG-007), the category `Prog`, and
Theorem 2.8 (LOG-008), `Prog` is compact closed, for the paper's own objects: interfaces that
are finite sets of symbols of the one set `Sym`, each with a sign.

`InterfaceProg Sym` has the interfaces as objects and, between two interfaces, the morphisms
of Prog of the calculus, `CalculusProg Sym`, between their finite types of symbols. Read in
`Sym` along a placement of the symbols (`toSym`), a morphism `R → S` is a series at 1 over
`Sym`: for interfaces with no common symbol, exactly a series that lies on `R* ⊗ S`
(`homEquiv`). The composite is `(f + g)_S` (`toSym_comp`), the identity is made of wires
(`toSym_id`), and the morphisms `I → I` are the scalars, which compose by addition, with
`id_I = 0` (`scalarEquiv`, `scalarEquiv_comp`, `scalarEquiv_id`).

For `Sym` infinite, the tensor product of interfaces is the union of `R` and of a relabelled
copy of `S` with no symbol of `R`, which is `S` itself when they have no common symbol
(`Interface.copy`, `Interface.tensor`, `Interface.signed_tensor_of_disjoint`). Through the
wires between `R ⊗ S` and the sum of the finite types of symbols, Prog of the calculus induces
the monoidal structure (`monoidalCategory`), the symmetry (`symmetricCategory`) and the duals
`R*` (`rigidCategory`); the functor to Prog of the calculus is monoidal and an equivalence
(`toCalculusMonoidal`, `equivalence`). Read in `Sym`, `f ⊗ g = f + g`, along any placement of
the symbols (`toSym_tensorHom`) and for interfaces with pairwise no common symbol along theirs
(`toSym_tensorHom_of_disjoint`), and cup and cap are the wires of `id_R` (`toSym_cup`,
`toSym_cap`); `compactClosed` collects the statements of Theorem 2.8. Its left duals make it
monoidal closed (`monoidalClosed`), with the internal hom `R* ⊗ S` (`ihom_obj`).

Definition 2.7 leaves implicit which relabelled copies replace interfaces that share symbols;
here one copy is chosen for each pair of interfaces, by `Interface.copy`.
-/

namespace Contraction.AtOne

open TranscendentalSyntax CategoryTheory MonoidalCategory Contraction.Logic
open Function (Embedding)

universe u

/-! ## Interfaces -/

/-- **An interface** (Paper III at main 0e8f3800, Definition 2.7, LOG-007): a finite set of
symbols of the one set `Sym`, each with a sign. -/
structure Interface (Sym : Type u) where
  /-- The symbols of the interface. -/
  symbols : Finset Sym
  /-- The sign of each symbol. -/
  sign : symbols → Sign

namespace Interface

variable {Sym : Type u}

/-- An interface as an object of Prog of the calculus: its symbols are its ports. -/
def toProg (R : Interface Sym) : CalculusProg Sym where
  ports := R.symbols
  sign := R.sign

/-- The dual `R*` of an interface: the same symbols with the opposite signs. -/
def dual (R : Interface Sym) : Interface Sym :=
  ⟨R.symbols, fun a => (R.sign a).flip⟩

theorem toProg_dual (R : Interface Sym) : R.dual.toProg = Prog.dual R.toProg :=
  rfl

/-- The signed symbols of an interface, as pairs of a sign and a symbol. -/
def signed (R : Interface Sym) : Set (Sign × Sym) :=
  {p | ∃ h : p.2 ∈ R.symbols, p.1 = R.sign ⟨p.2, h⟩}

/-- The empty interface, Paper III's unit `I := ∅`. -/
def empty : Interface Sym :=
  ⟨∅, fun a => absurd a.2 (Finset.notMem_empty _)⟩

/-- Two interfaces with no common symbol, placed in `Sym` by their own symbols. -/
def place (R S : Interface Sym) (h : Disjoint R.symbols S.symbols) :
    R.symbols ⊕ S.symbols ↪ Sym :=
  sumElimEmbedding (Embedding.subtype _) (Embedding.subtype _) fun a b hab =>
    Finset.disjoint_left.1 h a.2 (by rw [show (a : Sym) = (b : Sym) from hab]; exact b.2)

theorem range_subtype (R : Interface Sym) :
    Set.range (Embedding.subtype (· ∈ R.symbols)) = (R.symbols : Set Sym) :=
  Set.ext fun x => ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- Placed by their own symbols, `R* ⊗ S` has the signed symbols of `R*` and of `S`. -/
theorem homHeads_place (R S : Interface Sym) (h : Disjoint R.symbols S.symbols) :
    CalculusProg.homHeads (R := R.toProg) (S := S.toProg) (R.place S h) =
      R.dual.signed ∪ S.signed := by
  ext ⟨s, x⟩
  constructor
  · rintro ⟨a | b, hx, hs⟩
    · subst hx
      exact Or.inl ⟨a.2, hs⟩
    · subst hx
      exact Or.inr ⟨b.2, hs⟩
  · rintro (⟨hx, hs⟩ | ⟨hx, hs⟩)
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl, hs⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl, hs⟩

end Interface

/-! ## Morphisms of Prog of the calculus read in `Sym` -/

namespace CalculusProg

variable {Sym : Type u}

/-- **The wire** `[a^∓(y), b^±(y)]` of the sign `±` from `a` to `b`, with the weight `1`, a
series at 1 over `Sym` (Paper III at main 0e8f3800, Definition 2.7, LOG-007). -/
noncomputable def wireSeries (s : Sign) (a b : Sym) : Series Sym :=
  Series.single (Configuration.mk [.literal ⟨s.flip, a, .var 0⟩, .literal ⟨s, b, .var 0⟩]) 1

/-- The wire of the sorted series, read in `Sym`, is Paper III's wire. -/
theorem sortSeries_symm_signedWire (s : Sign) (a b : Sym) :
    sortSeries.symm (signedWire (SortedSeries.wire (Γ := Sym)) s a b) = wireSeries s a b := by
  have key : ∀ a b : Sym, sortSeries.symm (SortedSeries.wire (Γ := Sym) a b) =
      Series.single (Configuration.mk [.literal ⟨.neg, a, .var 0⟩, .literal ⟨.pos, b, .var 0⟩])
        1 := by
    intro a b
    have hw : SortedSeries.wireConfiguration (Γ := Sym) a b =
        (Configuration.mk [.literal ⟨.neg, a, .var 0⟩, .literal ⟨.pos, b, .var 0⟩]).sort := by
      rw [Configuration.sort, Configuration.mapSymbols_mk]
      rfl
    funext E
    rw [sortSeries_symm_apply, SortedSeries.wire_val, hw]
    unfold Series.single
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Configuration.sort_injective h1) h2
    · exact absurd (congrArg Configuration.sort h2) h1
    · rfl
  cases s with
  | pos => exact key a b
  | neg =>
    show sortSeries.symm (SortedSeries.wire (Γ := Sym) b a) = _
    rw [key, wireSeries]
    congr 1
    exact mk_eq_mk_of_perm (List.Perm.swap _ _ _)

/-- **The wires of a relabelling, read in `Sym`**: for each port `a`, the wire of its sign from
the place of `a` to the place of its image. -/
theorem toSym_wires {R S : CalculusProg Sym} (i : R.ports ⊕ S.ports ↪ Sym)
    (e : Prog.Relabelling R S) :
    CalculusProg.toSym i (Prog.wires e) =
      ∑ a, wireSeries (R.sign a) (i (Sum.inl a)) (i (Sum.inr (e.toEquiv a))) := by
  unfold CalculusProg.toSym
  rw [show (Prog.wires e).series = Prog.wireSeries e from rfl, Prog.wireSeries, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ExecutionRules.relabel_signedWire]
  exact sortSeries_symm_signedWire _ _ _

/-- **The tensor of morphisms is their sum** (Paper III at main 0e8f3800, Theorem 2.8, LOG-008,
`f ⊗ g := f + g`), read in `Sym` along a placement of `R ⊗ R'` and `S ⊗ S'`. -/
theorem toSym_tensorHom {R S R' S' : CalculusProg Sym}
    (i : (R.ports ⊕ R'.ports) ⊕ (S.ports ⊕ S'.ports) ↪ Sym) (f : R ⟶ S) (g : R' ⟶ S') :
    CalculusProg.toSym (R := R ⊗ R') (S := S ⊗ S') i (f ⊗ₘ g) =
      CalculusProg.toSym ((Embedding.sumMap Embedding.inl Embedding.inl).trans i) f +
        CalculusProg.toSym ((Embedding.sumMap Embedding.inr Embedding.inr).trans i) g := by
  unfold CalculusProg.toSym
  rw [Prog.tensorHom_def', Prog.tensorHom_series, map_add, ← ExecutionRules.relabel_trans,
    ← ExecutionRules.relabel_trans, map_add]

/-- Composing with wires first moves the placement of the domain along them. -/
theorem toSym_wires_comp {R S Q : CalculusProg Sym} (i : R.ports ⊕ Q.ports ↪ Sym)
    (e : Prog.Relabelling R S) (f : S ⟶ Q) :
    toSym i (Prog.wires e ≫ f) =
      toSym ((Embedding.sumMap e.toEquiv.symm.toEmbedding (Embedding.refl _)).trans i) f := by
  unfold toSym
  rw [Prog.wires_comp_series, ← ExecutionRules.relabel_trans]

/-- Composing with wires last moves the placement of the codomain along them. -/
theorem toSym_comp_wires {Q R S : CalculusProg Sym} (i : Q.ports ⊕ S.ports ↪ Sym)
    (f : Q ⟶ R) (e : Prog.Relabelling R S) :
    toSym i (f ≫ Prog.wires e) =
      toSym ((Embedding.sumMap (Embedding.refl _) e.toEquiv.toEmbedding).trans i) f := by
  unfold toSym
  rw [Prog.comp_wires_series, ← ExecutionRules.relabel_trans]

/-- A morphism read along two placements that agree. -/
theorem toSym_congr {R S : CalculusProg Sym} {i j : R.ports ⊕ S.ports ↪ Sym}
    (h : ∀ x, i x = j x) (f : R ⟶ S) : toSym i f = toSym j f := by
  rw [show i = j from DFunLike.ext _ _ h]

/-- The unit `I → R* ⊗ R` of Prog of the calculus, read in `Sym`, is the identity of `R`. -/
theorem toSym_coevaluation_ofDual (R : CalculusProg Sym)
    (j : (Prog.unit : CalculusProg Sym).ports ⊕ (Prog.tensorObj (Prog.dual R) R).ports ↪ Sym) :
    toSym j (Prog.coevaluation (Prog.Pairing.ofDual R)) =
      toSym (R := R) (S := R) (Embedding.inr.trans j) (𝟙 R) := by
  unfold toSym
  rw [Prog.coevaluation_ofDual_series]
  exact congrArg sortSeries.symm (ExecutionRules.relabel_trans _ j _).symm

/-- The counit `R ⊗ R* → I` of Prog of the calculus, read in `Sym`, is the identity of `R`. -/
theorem toSym_evaluation_ofDual (R : CalculusProg Sym)
    (j : (Prog.tensorObj R (Prog.dual R)).ports ⊕ (Prog.unit : CalculusProg Sym).ports ↪ Sym) :
    toSym j (Prog.evaluation (Prog.Pairing.ofDual R)) =
      toSym (R := R) (S := R) (Embedding.inl.trans j) (𝟙 R) := by
  unfold toSym
  rw [Prog.evaluation_ofDual_series]
  exact congrArg sortSeries.symm (ExecutionRules.relabel_trans _ j _).symm

end CalculusProg

/-! ## The category -/

/-- **Paper III's `Prog`** (Paper III at main 0e8f3800, Definition 2.7, LOG-007): its objects
are the interfaces, finite sets of symbols of `Sym` with a sign each, and its morphisms `R → S`
those of Prog of the calculus between their finite types of symbols. Read in `Sym`, they are the
series at 1 that lie on `R* ⊗ S` (`homEquiv`), the composite is `(f + g)_S` (`toSym_comp`) and
the identity is made of wires (`toSym_id`). -/
abbrev InterfaceProg (Sym : Type u) : Type u :=
  InducedCategory (CalculusProg Sym) (Interface.toProg (Sym := Sym))

namespace InterfaceProg

variable {Sym : Type u}

/-- The functor to Prog of the calculus: an interface goes to its finite type of symbols, a
morphism to itself. It is full and faithful. -/
noncomputable abbrev toCalculus : InterfaceProg Sym ⥤ CalculusProg Sym :=
  inducedFunctor _

/-- A morphism `R → S` read in `Sym`, along a placement of the symbols of `R` and of `S`. -/
noncomputable def toSym {R S : InterfaceProg Sym} (i : R.symbols ⊕ S.symbols ↪ Sym)
    (f : R ⟶ S) : Series Sym :=
  CalculusProg.toSym (R := R.toProg) (S := S.toProg) i f.hom

/-- **The morphisms `R → S` are Paper III's** (Paper III at main 0e8f3800, Definition 2.7,
LOG-007): for interfaces with no common symbol, the series at 1 over `Sym` that lie on
`R* ⊗ S`, with the signs of `R*` and of `S`. -/
noncomputable def homEquiv (R S : InterfaceProg Sym) (h : Disjoint R.symbols S.symbols) :
    (R ⟶ S) ≃ {σ : Series Sym // σ.LiesOn (R.dual.signed ∪ S.signed)} :=
  InducedCategory.homEquiv.trans ((CalculusProg.homEquiv (R.place S h)).trans
    (Equiv.subtypeEquivProp (by rw [Interface.homHeads_place])))

theorem homEquiv_apply (R S : InterfaceProg Sym) (h : Disjoint R.symbols S.symbols)
    (f : R ⟶ S) : (homEquiv R S h f).1 = toSym (R.place S h) f :=
  rfl

/-- **The composite is Paper III's `g ∘ f := (f + g)_S`** (Paper III at main 0e8f3800,
Definition 2.7, LOG-007): for interfaces with pairwise no common symbol, read in `Sym`. -/
theorem toSym_comp [DecidableEq Sym] {R S Q : InterfaceProg Sym}
    (hRS : Disjoint R.symbols S.symbols) (hRQ : Disjoint R.symbols Q.symbols)
    (hSQ : Disjoint S.symbols Q.symbols) (f : R ⟶ S) (g : S ⟶ Q) :
    toSym (R.place Q hRQ) (f ≫ g) =
      (toSym (R.place S hRS) f + toSym (S.place Q hSQ) g).execution S.symbols := by
  have h := CalculusProg.toSym_comp (R := R.toProg) (S := S.toProg) (Q := Q.toProg)
    (Embedding.subtype (· ∈ R.symbols)) (Embedding.subtype (· ∈ S.symbols))
    (Embedding.subtype (· ∈ Q.symbols)) (fun a b => (R.place S hRS).injective.ne Sum.inl_ne_inr)
    (fun a b => (R.place Q hRQ).injective.ne Sum.inl_ne_inr)
    (fun a b => (S.place Q hSQ).injective.ne Sum.inl_ne_inr) f.hom g.hom
  rw [← Interface.range_subtype S]
  exact h

/-! ## Identities -/

/-- **The identity is made of wires** (Paper III at main 0e8f3800, Definition 2.7, LOG-007):
`id_R = ∑_{a ∈ R} [a^∓(y), a'^±(y)]`, read in `Sym` with the codomain placed on a relabelled
copy `a ↦ a'` of `R` with no symbol of `R`. -/
theorem toSym_id (R : InterfaceProg Sym) (c : R.symbols ↪ Sym)
    (hc : ∀ a b, Embedding.subtype (· ∈ R.symbols) a ≠ c b) :
    toSym (sumElimEmbedding (Embedding.subtype _) c hc) (𝟙 R) =
      ∑ a : R.symbols, CalculusProg.wireSeries (R.sign a) (a : Sym) (c a) :=
  CalculusProg.toSym_wires (R := R.toProg) _ (Prog.Relabelling.refl _)

/-! ## Scalars -/

/-- The empty interface, as an object of `InterfaceProg`. -/
abbrev empty : InterfaceProg Sym :=
  Interface.empty

theorem disjoint_empty_empty : Disjoint (empty : InterfaceProg Sym).symbols
    (empty : InterfaceProg Sym).symbols :=
  Finset.disjoint_empty_left _

theorem liesOn_empty_iff_isScalar (σ : Series Sym) :
    σ.LiesOn ((empty : InterfaceProg Sym).dual.signed ∪ (empty : InterfaceProg Sym).signed) ↔
      σ.IsScalar := by
  have hE : (empty : InterfaceProg Sym).dual.signed ∪ (empty : InterfaceProg Sym).signed = ∅ := by
    ext ⟨s, x⟩
    simp only [Set.mem_union, Set.mem_empty_iff_false, iff_false, not_or]
    exact ⟨fun ⟨h, _⟩ => Finset.notMem_empty x h, fun ⟨h, _⟩ => Finset.notMem_empty x h⟩
  rw [hE]
  refine forall₂_congr fun E _ => ?_
  rw [Configuration.free_iff_heads, Set.subset_empty_iff, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun p => ⟨fun h hp => absurd hp h, fun h hp => h hp (Set.mem_univ _)⟩

/-- **The scalars of Prog are Paper III's scalars** (Paper III at main 0e8f3800, Theorem 2.8,
LOG-008, and Definition 2.5, LOG-005): the morphisms `I → I` are the series at 1 over `Sym`
without literals. -/
noncomputable def scalarEquiv :
    ((empty : InterfaceProg Sym) ⟶ empty) ≃ {σ : Series Sym // σ.IsScalar} :=
  (homEquiv _ _ disjoint_empty_empty).trans
    (Equiv.subtypeEquivRight fun σ => liesOn_empty_iff_isScalar σ)

theorem scalarEquiv_apply (s : (empty : InterfaceProg Sym) ⟶ empty) :
    (scalarEquiv s).1 = toSym (Interface.place empty empty disjoint_empty_empty) s :=
  rfl

/-- **Scalars compose by addition** (Paper III at main 0e8f3800, Theorem 2.8, LOG-008):
`s' ∘ s = (s + s')_∅ = s + s'`. -/
theorem scalarEquiv_comp (s t : (empty : InterfaceProg Sym) ⟶ empty) :
    (scalarEquiv (s ≫ t)).1 = (scalarEquiv s).1 + (scalarEquiv t).1 := by
  classical
  rw [scalarEquiv_apply, scalarEquiv_apply, scalarEquiv_apply,
    toSym_comp disjoint_empty_empty disjoint_empty_empty disjoint_empty_empty,
    show ((empty : InterfaceProg Sym).symbols : Set Sym) = ∅ from Finset.coe_empty,
    Series.execution_empty]

/-- **The identity of `I` is the empty series** (Paper III at main 0e8f3800, Theorem 2.8,
LOG-008): `id_I = 0`. -/
theorem scalarEquiv_id : (scalarEquiv (𝟙 (empty : InterfaceProg Sym))).1 = 0 := by
  rw [scalarEquiv_apply]
  exact (toSym_id (R := (empty : InterfaceProg Sym)) (Embedding.subtype _)
    fun a => absurd a.2 (Finset.notMem_empty _)).trans
    (Finset.sum_eq_zero fun a _ => absurd a.2 (Finset.notMem_empty _))

end InterfaceProg

/-! ## Interfaces from embeddings, copies and the tensor product -/

namespace Interface

variable {Sym : Type u}

/-- A finite type, placed in `Sym` by an embedding, as its image. -/
noncomputable def ofEmbeddingEquiv {α : Type u} [Fintype α] (e : α ↪ Sym) :
    α ≃ (Finset.univ.map e : Finset Sym) :=
  Equiv.ofBijective (fun a => ⟨e a, Finset.mem_map_of_mem e (Finset.mem_univ a)⟩)
    ⟨fun a b h => e.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨a, rfl⟩⟩

theorem ofEmbeddingEquiv_symm_apply {α : Type u} [Fintype α] (e : α ↪ Sym) (a : α) :
    (ofEmbeddingEquiv e).symm ⟨e a, Finset.mem_map_of_mem e (Finset.mem_univ a)⟩ = a :=
  (Equiv.symm_apply_eq _).2 rfl

/-- The interface of a finite type of signed ports placed in `Sym` by an embedding: the image,
with the signs carried along. -/
noncomputable def ofEmbedding {α : Type u} [Fintype α] (e : α ↪ Sym) (s : α → Sign) :
    Interface Sym where
  symbols := Finset.univ.map e
  sign x := s ((ofEmbeddingEquiv e).symm x)

/-- The interface of a placement relabels the finite type of signed ports it places. -/
noncomputable def ofEmbeddingRelabelling {α : Type u} [Fintype α] (e : α ↪ Sym) (s : α → Sign) :
    Prog.Relabelling (ofEmbedding e s).toProg (⟨α, s⟩ : CalculusProg Sym) :=
  ⟨(ofEmbeddingEquiv e).symm, fun _ => rfl⟩

/-- The signed symbols of the interface of a placement: the places of the ports, with their
signs. -/
theorem signed_ofEmbedding {α : Type u} [Fintype α] (e : α ↪ Sym) (s : α → Sign) :
    (ofEmbedding e s).signed = {p | ∃ a, e a = p.2 ∧ p.1 = s a} := by
  ext ⟨t, x⟩
  constructor
  · rintro ⟨hx, ht⟩
    exact ⟨(ofEmbeddingEquiv e).symm ⟨x, hx⟩,
      congrArg Subtype.val ((ofEmbeddingEquiv e).apply_symm_apply ⟨x, hx⟩), ht⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨Finset.mem_map_of_mem e (Finset.mem_univ a),
      (congrArg s (ofEmbeddingEquiv_symm_apply e a)).symm⟩

/-- A finite type embeds in `Sym` with no symbol of a finite set, for `Sym` infinite. -/
theorem exists_embedding_avoid [Infinite Sym] (α : Type u) [Fintype α] (T : Finset Sym) :
    ∃ e : α ↪ Sym, ∀ a, e a ∉ T := by
  have : Infinite {x // x ∉ T} :=
    (Set.infinite_coe_iff.2 (Set.Finite.infinite_compl T.finite_toSet) :
      Infinite ((T : Set Sym)ᶜ : Set Sym))
  exact ⟨((Fintype.equivFin α).toEmbedding.trans (Fin.valEmbedding.trans
    (Infinite.natEmbedding {x // x ∉ T}))).trans (Embedding.subtype _),
    fun a => (Infinite.natEmbedding {x // x ∉ T} (Fintype.equivFin α a)).2⟩

open Classical in
/-- **A relabelled copy of `S` with no symbol of `R`** (Paper III at main 0e8f3800,
Definition 2.7, LOG-007: "all but one of them are replaced by relabelled copies"): `S` itself
when `R` and `S` have no common symbol, and otherwise a chosen one. -/
noncomputable def copy [Infinite Sym] (R S : Interface Sym) : S.symbols ↪ Sym :=
  if Disjoint R.symbols S.symbols then Embedding.subtype _
  else (exists_embedding_avoid S.symbols R.symbols).choose

theorem copy_notMem [Infinite Sym] (R S : Interface Sym) (b : S.symbols) :
    R.copy S b ∉ R.symbols := by
  unfold copy
  split_ifs with h
  · exact fun hb => Finset.disjoint_left.1 h hb b.2
  · exact (exists_embedding_avoid _ _).choose_spec b

theorem copy_of_disjoint [Infinite Sym] {R S : Interface Sym}
    (h : Disjoint R.symbols S.symbols) (b : S.symbols) : R.copy S b = b := by
  unfold copy
  rw [ite_eq_left h]
  rfl

/-- The placement of `R ⊕ S` in `Sym`: `R` by its own symbols and `S` by its copy. -/
noncomputable def tensorPlace [Infinite Sym] (R S : Interface Sym) :
    R.symbols ⊕ S.symbols ↪ Sym :=
  sumElimEmbedding (Embedding.subtype _) (R.copy S) fun a b hab =>
    R.copy_notMem S b (hab ▸ a.2)

/-- **The tensor product of interfaces** (Paper III at main 0e8f3800, Definition 2.7, LOG-007):
the union of `R` and of a relabelled copy of `S` with no symbol of `R`, with their signs; for
interfaces with no common symbol, the union of `R` and `S` (`signed_tensor_of_disjoint`). -/
noncomputable def tensor [Infinite Sym] (R S : Interface Sym) : Interface Sym :=
  ofEmbedding (R.tensorPlace S) (Sum.elim R.sign S.sign)

theorem symbols_tensor [Infinite Sym] [DecidableEq Sym] (R S : Interface Sym) :
    (R.tensor S).symbols = R.symbols ∪ Finset.univ.map (R.copy S) := by
  ext x
  simp only [tensor, ofEmbedding, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨a | b, rfl⟩
    · exact Or.inl a.2
    · exact Or.inr ⟨b, rfl⟩
  · rintro (hx | ⟨b, rfl⟩)
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩

/-- **For interfaces with no common symbol, `R ⊗ S` is their union** (Paper III at main
0e8f3800, Definition 2.7, LOG-007), with the signs of `R` and of `S`. -/
theorem signed_tensor_of_disjoint [Infinite Sym] {R S : Interface Sym}
    (h : Disjoint R.symbols S.symbols) : (R.tensor S).signed = R.signed ∪ S.signed := by
  rw [tensor, signed_ofEmbedding]
  ext ⟨t, x⟩
  constructor
  · rintro ⟨a | b, hx, ht⟩
    · subst hx
      exact Or.inl ⟨a.2, ht⟩
    · have hb : R.tensorPlace S (Sum.inr b) = b := copy_of_disjoint h b
      rw [hb] at hx
      subst hx
      exact Or.inr ⟨b.2, ht⟩
  · rintro (⟨hx, ht⟩ | ⟨hx, ht⟩)
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl, ht⟩
    · exact ⟨Sum.inr ⟨x, hx⟩, copy_of_disjoint h _, ht⟩

/-- The relabelling of `R ⊗ S` onto the sum of the finite types of symbols of `R` and `S`. -/
noncomputable def tensorRelabelling [Infinite Sym] (R S : Interface Sym) :
    Prog.Relabelling (R.tensor S).toProg (R.toProg ⊗ S.toProg) :=
  ofEmbeddingRelabelling _ _

theorem disjoint_empty_left (R : Interface Sym) :
    Disjoint (Interface.empty : Interface Sym).symbols R.symbols :=
  Finset.disjoint_empty_left _

theorem disjoint_empty_right (R : Interface Sym) :
    Disjoint R.symbols (Interface.empty : Interface Sym).symbols :=
  Finset.disjoint_empty_right _

instance : IsEmpty (Interface.empty : Interface Sym).symbols :=
  ⟨fun a => Finset.notMem_empty _ a.2⟩

/-- The relabelling of the unit of Prog of the calculus onto the empty interface. -/
noncomputable def emptyRelabelling :
    Prog.Relabelling (Prog.unit : CalculusProg Sym) (Interface.empty : Interface Sym).toProg :=
  ⟨@Equiv.equivOfIsEmpty _ _ (inferInstanceAs (IsEmpty PEmpty))
    (inferInstanceAs (IsEmpty (Interface.empty : Interface Sym).symbols)), fun a => PEmpty.elim a⟩

end Interface

/-! ## The symmetric monoidal structure and the duals -/

namespace InterfaceProg

variable {Sym : Type u} [Infinite Sym]

/-- The wires `toProg R ⊗ toProg S ≅ toProg (R ⊗ S)`. -/
noncomputable def μIso (R S : InterfaceProg Sym) :
    toCalculus.obj R ⊗ toCalculus.obj S ≅ (Interface.tensor R S).toProg :=
  Prog.wiresIso (Interface.tensorRelabelling R S).symm

/-- The wires from the unit of Prog of the calculus to the empty interface. -/
noncomputable def εIso : 𝟙_ (CalculusProg Sym) ≅ (Interface.empty : Interface Sym).toProg :=
  Prog.wiresIso Interface.emptyRelabelling

/-- The monoidal data of Paper III's `Prog`: the tensor product of interfaces, the empty
interface, and on morphisms the tensor product of Prog of the calculus, read through the wires
`μIso`. -/
noncomputable instance monoidalStruct : MonoidalCategoryStruct (InterfaceProg Sym) where
  tensorObj R S := Interface.tensor R S
  whiskerLeft R _ _ g :=
    InducedCategory.homMk ((μIso _ _).inv ≫ (toCalculus.obj R ◁ g.hom) ≫ (μIso _ _).hom)
  whiskerRight f S :=
    InducedCategory.homMk ((μIso _ _).inv ≫ (f.hom ▷ toCalculus.obj S) ≫ (μIso _ _).hom)
  tensorHom f g := InducedCategory.homMk ((μIso _ _).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (μIso _ _).hom)
  tensorUnit := Interface.empty
  associator _ _ _ := InducedCategory.isoMk ((((μIso _ _).symm ≪≫
    ((μIso _ _).symm ⊗ᵢ Iso.refl _)) ≪≫ α_ _ _ _ ≪≫ ((Iso.refl _ ⊗ᵢ μIso _ _) ≪≫ μIso _ _)))
  leftUnitor R := InducedCategory.isoMk (((μIso _ _).symm ≪≫ (εIso.symm ⊗ᵢ Iso.refl _)) ≪≫
    λ_ (toCalculus.obj R))
  rightUnitor R := InducedCategory.isoMk (((μIso _ _).symm ≪≫ (Iso.refl _ ⊗ᵢ εIso.symm)) ≪≫
    ρ_ (toCalculus.obj R))

/-- The functor to Prog of the calculus carries the monoidal data. -/
noncomputable def inducingData : Monoidal.InducingFunctorData (toCalculus (Sym := Sym)) where
  μIso := μIso
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := εIso
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

/-- **Paper III's `Prog` is monoidal** (Paper III at main 0e8f3800, Theorem 2.8, LOG-008), with
the tensor product of interfaces, `f ⊗ g := f + g` and the unit `I := ∅`. -/
noncomputable instance monoidalCategory : MonoidalCategory (InterfaceProg Sym) :=
  Monoidal.induced toCalculus inducingData

/-- The functor to Prog of the calculus is monoidal. -/
noncomputable instance toCalculusMonoidal : (toCalculus (Sym := Sym)).Monoidal :=
  Monoidal.fromInducedMonoidal toCalculus inducingData

/-- **Paper III's `Prog` is symmetric monoidal** (Paper III at main 0e8f3800, Theorem 2.8,
LOG-008): its symmetry is that of Prog of the calculus, made of wires. -/
noncomputable instance symmetricCategory : SymmetricCategory (InterfaceProg Sym) :=
  SymmetricCategory.ofFullyFaithful toCalculus

/-- The dual `R*` of an interface, as an object of `InterfaceProg`. -/
abbrev dual (R : InterfaceProg Sym) : InterfaceProg Sym :=
  Interface.dual R

noncomputable instance exactPairingDual (R : InterfaceProg Sym) : ExactPairing R R.dual :=
  haveI : ExactPairing (toCalculus.obj R) (toCalculus.obj R.dual) :=
    Prog.exactPairingDual (Interface.toProg R)
  ExactPairing.ofFullyFaithful toCalculus R R.dual

noncomputable instance exactPairingOfDual (R : InterfaceProg Sym) : ExactPairing R.dual R :=
  haveI : ExactPairing (toCalculus.obj R.dual) (toCalculus.obj R) :=
    Prog.exactPairingOfDual (Interface.toProg R)
  ExactPairing.ofFullyFaithful toCalculus R.dual R

noncomputable instance (R : InterfaceProg Sym) : HasRightDual R :=
  ⟨R.dual⟩

noncomputable instance (R : InterfaceProg Sym) : HasLeftDual R :=
  ⟨R.dual⟩

/-- **Paper III's `Prog` is compact closed** (Paper III at main 0e8f3800, Theorem 2.8,
LOG-008): every interface `R` has its dual `R*` on both sides, with cup and cap the wires of
Prog of the calculus. With `symmetricCategory`, this is Theorem 2.8 for the paper's own
interfaces. -/
noncomputable instance rigidCategory : RigidCategory (InterfaceProg Sym) := {}

theorem rightDual_eq (R : InterfaceProg Sym) : HasRightDual.rightDual R = R.dual :=
  rfl

theorem leftDual_eq (R : InterfaceProg Sym) : HasLeftDual.leftDual R = R.dual :=
  rfl

/-- **Paper III's `Prog` is monoidal closed**, by its left duals (Paper III at main 0e8f3800,
Section 4): the internal hom from `R` to `S` is `R* ⊗ S` (`ihom_obj`), the par of `R*` and `S`,
as the par of interfaces is their tensor. So the theorems of `Types/` on slack, interval and
tight types over a monoidal closed category with a focus hold for the paper's own `Prog`, with
the par of `A*` and `B` read as the internal hom. -/
noncomputable instance monoidalClosed : MonoidalClosed (InterfaceProg Sym) :=
  monoidalClosedOfLeftRigidCategory _

theorem ihom_obj (R S : InterfaceProg Sym) : (ihom R).obj S = R.dual ⊗ S :=
  rfl

/-! ## The equivalence with Prog of the calculus -/

/-- Every finite type of signed ports is, up to wires, an interface in `Sym`, for `Sym`
infinite. -/
instance toCalculus_essSurj : (toCalculus (Sym := Sym)).EssSurj where
  mem_essImage P := by
    obtain ⟨e, -⟩ := Interface.exists_embedding_avoid P.ports (∅ : Finset Sym)
    exact ⟨Interface.ofEmbedding e P.sign,
      ⟨Prog.wiresIso (Interface.ofEmbeddingRelabelling e P.sign)⟩⟩

instance toCalculus_isEquivalence : (toCalculus (Sym := Sym)).IsEquivalence where

/-- **Paper III's `Prog` is equivalent to Prog of the calculus** (Paper III at main 0e8f3800,
Definition 2.7, LOG-007), for `Sym` infinite, by a monoidal functor: an interface in `Sym` is a
finite type of signed ports, and every finite type of signed ports is placed in `Sym` by
relabelled copies. -/
noncomputable def equivalence : InterfaceProg Sym ≌ CalculusProg Sym :=
  (toCalculus (Sym := Sym)).asEquivalence

/-! ## Theorem 2.8 for the paper's own interfaces -/

theorem tensorObj_eq (R S : InterfaceProg Sym) : R ⊗ S = Interface.tensor R S :=
  rfl

theorem tensorUnit_eq : 𝟙_ (InterfaceProg Sym) = empty :=
  rfl

/-- **The tensor of morphisms is their sum, along any placement** (Paper III at main 53df42cb,
Theorem 2.8, LOG-008, `f ⊗ g := f + g`), for the tensor product of interfaces, read in `Sym`
along any placement `i` of `R ⊗ S` and `R' ⊗ S'`: `f` and `g` are read along the placements
that `i` gives their symbols through the relabellings of `R ⊗ S` and `R' ⊗ S'` onto the sums of
their symbols (`Interface.tensorRelabelling`). The interfaces may share symbols, as `R` and `R'`
do for a morphism `φ : R → R`. -/
theorem toSym_tensorHom {R S R' S' : InterfaceProg Sym}
    (i : (R ⊗ S).symbols ⊕ (R' ⊗ S').symbols ↪ Sym) (f : R ⟶ R') (g : S ⟶ S') :
    toSym i (f ⊗ₘ g) =
      toSym ((Embedding.sumMap Embedding.inl Embedding.inl).trans
          ((Embedding.sumMap (Interface.tensorRelabelling R S).toEquiv.symm.toEmbedding
            (Interface.tensorRelabelling R' S').toEquiv.symm.toEmbedding).trans i)) f +
        toSym ((Embedding.sumMap Embedding.inr Embedding.inr).trans
          ((Embedding.sumMap (Interface.tensorRelabelling R S).toEquiv.symm.toEmbedding
            (Interface.tensorRelabelling R' S').toEquiv.symm.toEmbedding).trans i)) g := by
  have hfg : (f ⊗ₘ g).hom = (Prog.wires (Interface.tensorRelabelling R S).symm.symm ≫
      (f.hom ⊗ₘ g.hom) ≫ Prog.wires (Interface.tensorRelabelling R' S').symm :
        (Interface.tensor R S).toProg ⟶ (Interface.tensor R' S').toProg) :=
    rfl
  unfold toSym
  refine (congrArg (CalculusProg.toSym _) hfg).trans ?_
  refine (CalculusProg.toSym_wires_comp _ _ _).trans ?_
  refine (CalculusProg.toSym_comp_wires _ _ _).trans ?_
  refine (CalculusProg.toSym_tensorHom _ f.hom g.hom).trans ?_
  congr 1
  · refine CalculusProg.toSym_congr (fun x => ?_) _
    rcases x with a | a <;> rfl
  · refine CalculusProg.toSym_congr (fun x => ?_) _
    rcases x with c | c <;> rfl

/-- **The tensor of morphisms is their sum** (Paper III at main 0e8f3800, Theorem 2.8, LOG-008,
`f ⊗ g := f + g`), for the tensor product of interfaces, with `R`, `S`, `R'` and `S'` with
pairwise no common symbol, read in `Sym`. -/
theorem toSym_tensorHom_of_disjoint {R S R' S' : InterfaceProg Sym}
    (hRS : Disjoint R.symbols S.symbols) (hRS' : Disjoint R'.symbols S'.symbols)
    (hRR' : Disjoint R.symbols R'.symbols) (hSS' : Disjoint S.symbols S'.symbols)
    (h : Disjoint (Interface.tensor R S).symbols (Interface.tensor R' S').symbols)
    (f : R ⟶ R') (g : S ⟶ S') :
    toSym (Interface.place (Interface.tensor R S) (Interface.tensor R' S') h) (f ⊗ₘ g) =
      toSym (R.place R' hRR') f + toSym (S.place S' hSS') g := by
  have hfg : (f ⊗ₘ g).hom = (Prog.wires (Interface.tensorRelabelling R S).symm.symm ≫
      (f.hom ⊗ₘ g.hom) ≫ Prog.wires (Interface.tensorRelabelling R' S').symm :
        (Interface.tensor R S).toProg ⟶ (Interface.tensor R' S').toProg) :=
    rfl
  unfold toSym
  refine (congrArg (CalculusProg.toSym _) hfg).trans ?_
  refine (CalculusProg.toSym_wires_comp _ _ _).trans ?_
  refine (CalculusProg.toSym_comp_wires _ _ _).trans ?_
  refine (CalculusProg.toSym_tensorHom _ f.hom g.hom).trans ?_
  congr 1
  · refine CalculusProg.toSym_congr (fun x => ?_) _
    rcases x with a | a <;> rfl
  · refine CalculusProg.toSym_congr (fun x => ?_) _
    rcases x with c | c
    · exact Interface.copy_of_disjoint hRS c
    · exact Interface.copy_of_disjoint hRS' c

/-- **The unit of the duality is made of the wires of `id_R`** (Paper III at main 0e8f3800,
Theorem 2.8, LOG-008): `cup_R : I → R* ⊗ R`, read in `Sym`, is `id_R` read with its codomain
on the copy of `R` in `R* ⊗ R`. -/
theorem toSym_cup (R : InterfaceProg Sym) :
    toSym (Interface.place Interface.empty (Interface.tensor R.dual R)
        (Interface.disjoint_empty_left _)) (η_ R.dual R) =
      toSym (sumElimEmbedding (Embedding.subtype (· ∈ R.symbols)) (Interface.copy R.dual R)
        fun a b hab => Interface.copy_notMem R.dual R b (hab ▸ a.2)) (𝟙 R) := by
  have hη : (η_ R.dual R).hom = (Prog.wires Interface.emptyRelabelling.symm ≫
      Prog.coevaluation (Prog.Pairing.ofDual (Interface.toProg R)) ≫
      Prog.wires (Interface.tensorRelabelling R.dual R).symm :
        (Interface.empty : Interface Sym).toProg ⟶ (Interface.tensor R.dual R).toProg) :=
    toCalculus.map_preimage _
  unfold toSym
  refine (congrArg (CalculusProg.toSym _) hη).trans ?_
  refine (CalculusProg.toSym_wires_comp _ _ _).trans ?_
  refine (CalculusProg.toSym_comp_wires _ _ _).trans ?_
  refine (CalculusProg.toSym_coevaluation_ofDual _ _).trans ?_
  refine CalculusProg.toSym_congr (fun x => ?_) _
  rcases x with a | a <;> rfl

/-- **The counit of the duality is made of the wires of `id_R`** (Paper III at main 0e8f3800,
Theorem 2.8, LOG-008): `cap_R : R ⊗ R* → I`, read in `Sym`, is `id_R` read with its codomain
on the copy of `R*` in `R ⊗ R*`. -/
theorem toSym_cap (R : InterfaceProg Sym) :
    toSym (Interface.place (Interface.tensor R R.dual) Interface.empty
        (Interface.disjoint_empty_right _)) (ε_ R.dual R) =
      toSym (R := R) (S := R) (sumElimEmbedding (Embedding.subtype (· ∈ R.symbols))
        (Interface.copy R R.dual) fun a b hab => Interface.copy_notMem R R.dual b (hab ▸ a.2))
        (𝟙 R) := by
  have hε : (ε_ R.dual R).hom = (Prog.wires (Interface.tensorRelabelling R R.dual).symm.symm ≫
      Prog.evaluation (Prog.Pairing.ofDual (Interface.toProg R)) ≫
      Prog.wires Interface.emptyRelabelling :
        (Interface.tensor R R.dual).toProg ⟶ (Interface.empty : Interface Sym).toProg) :=
    toCalculus.map_preimage _
  unfold toSym
  refine (congrArg (CalculusProg.toSym _) hε).trans ?_
  refine (CalculusProg.toSym_wires_comp _ _ _).trans ?_
  refine (CalculusProg.toSym_comp_wires _ _ _).trans ?_
  refine (CalculusProg.toSym_evaluation_ofDual _ _).trans ?_
  refine CalculusProg.toSym_congr (fun x => ?_) _
  rcases x with a | a <;> rfl

/-- **Theorem 2.8 for Paper III's own `Prog`** (Paper III at main 0e8f3800, Theorem 2.8,
LOG-008): with the instances `symmetricCategory` and `rigidCategory`, `Prog` on the interfaces
in `Sym` is compact closed, with the tensor product of interfaces, the unit `I := ∅` and the dual
`R*`; read in `Sym`, `f ⊗ g = f + g`, cup and cap are the wires of `id_R`, the scalars are the
series without literals, they compose by addition, and `id_I = 0`. -/
theorem compactClosed :
    (∀ R S : InterfaceProg Sym, R ⊗ S = Interface.tensor R S) ∧
    (∀ R S : InterfaceProg Sym, Disjoint R.symbols S.symbols →
      (Interface.tensor R S).signed = R.signed ∪ S.signed) ∧
    𝟙_ (InterfaceProg Sym) = empty ∧
    (∀ R : InterfaceProg Sym, HasRightDual.rightDual R = R.dual ∧
      HasLeftDual.leftDual R = R.dual) ∧
    (∀ (R S R' S' : InterfaceProg Sym), Disjoint R.symbols S.symbols →
      Disjoint R'.symbols S'.symbols → ∀ (hRR' : Disjoint R.symbols R'.symbols)
      (hSS' : Disjoint S.symbols S'.symbols)
      (h : Disjoint (Interface.tensor R S).symbols (Interface.tensor R' S').symbols)
      (f : R ⟶ R') (g : S ⟶ S'),
        toSym (Interface.place (Interface.tensor R S) (Interface.tensor R' S') h) (f ⊗ₘ g) =
          toSym (R.place R' hRR') f + toSym (S.place S' hSS') g) ∧
    (∀ R : InterfaceProg Sym,
      toSym (Interface.place Interface.empty (Interface.tensor R.dual R)
          (Interface.disjoint_empty_left _)) (η_ R.dual R) =
        ∑ a : R.symbols, CalculusProg.wireSeries (R.sign a) (a : Sym) (Interface.copy R.dual R a) ∧
      toSym (Interface.place (Interface.tensor R R.dual) Interface.empty
          (Interface.disjoint_empty_right _)) (ε_ R.dual R) =
        ∑ a : R.symbols, CalculusProg.wireSeries (R.sign a) (a : Sym) (Interface.copy R R.dual a)) ∧
    (∀ s t : (empty : InterfaceProg Sym) ⟶ empty,
      (scalarEquiv (s ≫ t)).1 = (scalarEquiv s).1 + (scalarEquiv t).1) ∧
    (scalarEquiv (𝟙 (empty : InterfaceProg Sym))).1 = 0 :=
  ⟨tensorObj_eq, fun _ _ h => Interface.signed_tensor_of_disjoint h, tensorUnit_eq,
    fun R => ⟨rightDual_eq R, leftDual_eq R⟩,
    fun _ _ _ _ hRS hRS' hRR' hSS' h f g => toSym_tensorHom_of_disjoint hRS hRS' hRR' hSS' h f g,
    fun R => ⟨(toSym_cup R).trans (toSym_id R _ _), (toSym_cap R).trans (toSym_id R _ _)⟩,
    scalarEquiv_comp, scalarEquiv_id⟩

end InterfaceProg

end Contraction.AtOne
