import Mathlib.CategoryTheory.Iso
import Mathlib.Data.Fintype.Sum
import TranscendentalSyntaxMathlib.ExecutionRules.Rules

/-!
# The category Prog

Paper III (Logic) at 964c2c6a, Definition 2.7 (LOG-007) and the steps *Composition*,
*Associativity* and *Identities* of the proof of Theorem 2.8 (LOG-008), over any family of
series with the rules of `ExecutionRules` (`TranscendentalSyntaxMathlib/ExecutionRules/Rules.lean`).

**Interfaces.** An interface is a finite type of ports, each with a sign (`Prog`). Paper III takes
a finite set of symbols of its one set `Sym`; here the ports are the symbols, as a type of their
own.

**Morphisms.** A morphism `R → S` (`Prog.Hom`) is a series over `R.ports ⊕ S.ports` that lies on
`R* ⊗ S`: each of its literals has the sign that `R*` or `S` gives its symbol. The disjoint union
is Paper III's convention that interfaces sharing symbols are replaced by relabelled copies, with
one canonical copy: there is nothing left to identify.

**Composition.** For `f : R → S` and `g : S → Q`, `f ≫ g` places `f` and `g` in
`(R ⊕ Q) ⊕ S`, executes the copy of `S`, and restricts the result to `R ⊕ Q`, which it lies on by
support (`Prog.comp`). This is Paper III's `g ∘ f := (f + g)_S`; `Prog.relabel_comp` computes it
in any type of symbols with disjoint copies of `R`, `S` and `Q`.

**Identities.** A relabelling `e : R → S` (`Prog.Relabelling`) is a bijection of ports that keeps
signs, and its wires (`Prog.wires`) are, for each port `a` of `R`, the wire of the sign of `a` from
`a` to `e a`. The identity of `R` is the wires of the identity relabelling, as in Definition 2.7.
The identity law gives `f ≫ wires e = f` relabelled along `e` (`Prog.comp_wires`) and
`wires e ≫ f = f` relabelled along `e⁻¹` (`Prog.wires_comp`); this is the paragraph *Identities*
for any relabelling, not only the identity.

It uses the core's `TranscendentalSyntax.Sign` and `TranscendentalSyntax.Sign.flip`.
-/

namespace Contraction.Logic

open TranscendentalSyntax (Sign)
open Function (Embedding)
open CategoryTheory ExecutionRules

universe u v

/-- **An interface** of Paper III's Definition 2.7 (LOG-007), at 964c2c6a: a finite type of
ports, the symbols of the interface, each with a sign. It is an object of the category `Prog`
whose morphisms are made of the series `Series`. -/
structure Prog (Series : Type u → Type v) where
  /-- The symbols of the interface. -/
  ports : Type u
  [fintype : Fintype ports]
  /-- The sign of each symbol. -/
  sign : ports → Sign

attribute [instance] Prog.fintype

namespace Prog

variable {Series : Type u → Type v}

/-- The signs of `R* ⊗ S` on the symbols `R.ports ⊕ S.ports`: the opposite of those of `R`, and
those of `S`. -/
def homSign (R S : Prog Series) : R.ports ⊕ S.ports → Sign :=
  Sum.elim (fun a => (R.sign a).flip) S.sign

@[simp] theorem homSign_inl (R S : Prog Series) (a : R.ports) :
    homSign R S (Sum.inl a) = (R.sign a).flip := rfl

@[simp] theorem homSign_inr (R S : Prog Series) (b : S.ports) :
    homSign R S (Sum.inr b) = S.sign b := rfl

variable [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]

/-- **A morphism `R → S` of `Prog`** (Definition 2.7, LOG-007): a series that lies on `R* ⊗ S`,
over the symbols `R.ports ⊕ S.ports`. -/
@[ext]
structure Hom (R S : Prog Series) where
  /-- The series. -/
  series : Series (R.ports ⊕ S.ports)
  /-- It lies on `R* ⊗ S`. -/
  liesOn : LiesOn series (homSign R S)

variable {R S Q P : Prog Series}

/-! ### Composition -/

/-- `R ⊕ S` inside `(R ⊕ Q) ⊕ S`. -/
def leftIn (R S Q : Prog Series) : R.ports ⊕ S.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports :=
  Embedding.sumMap Embedding.inl (Embedding.refl _)

/-- `S ⊕ Q` inside `(R ⊕ Q) ⊕ S`. -/
def rightIn (R S Q : Prog Series) : S.ports ⊕ Q.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports :=
  sumElimEmbedding Embedding.inr (Embedding.inr.trans Embedding.inl) fun _ _ h => by
    cases h

/-- The execution that composes `f` and `g`: both placed in `(R ⊕ Q) ⊕ S`, and `S` executed. -/
noncomputable def compSeries (f : Hom R S) (g : Hom S Q) :
    Series ((R.ports ⊕ Q.ports) ⊕ S.ports) :=
  execute (Set.range Sum.inr) (relabel (leftIn R S Q) f.series + relabel (rightIn R S Q) g.series)

/-- The literals of `compSeries f g` are on `R ⊕ Q`, with the signs of `R* ⊗ Q`. -/
theorem hasLiteral_compSeries {f : Hom R S} {g : Hom S Q} {x : (R.ports ⊕ Q.ports) ⊕ S.ports}
    {s : Sign} (h : HasLiteral (compSeries f g) x s) :
    ∃ y, x = Sum.inl y ∧ s = homSign R Q y := by
  obtain ⟨hx, h⟩ := hasLiteral_execute h
  rcases hasLiteral_add h with h | h
  · obtain ⟨y, rfl, hy⟩ := (hasLiteral_relabel _).1 h
    rcases y with a | b
    · exact ⟨.inl a, rfl, f.liesOn _ _ hy⟩
    · exact absurd ⟨b, rfl⟩ hx
  · obtain ⟨y, rfl, hy⟩ := (hasLiteral_relabel _).1 h
    rcases y with b | c
    · exact absurd ⟨b, rfl⟩ hx
    · exact ⟨.inr c, rfl, g.liesOn _ _ hy⟩

theorem relabel_restrict_compSeries (f : Hom R S) (g : Hom S Q) :
    relabel Embedding.inl (restrict Embedding.inl (compSeries f g)) = compSeries f g :=
  relabel_restrict _ fun _ _ h => by
    obtain ⟨y, rfl, -⟩ := hasLiteral_compSeries h
    exact ⟨y, rfl⟩

/-- **Composition** in `Prog`, Paper III's `g ∘ f := (f + g)_S` (Definition 2.7, LOG-007). By
support, the execution has no literal on `S` and lies on `R* ⊗ Q`, the step *Composition* of the
proof of Theorem 2.8 (LOG-008). -/
noncomputable def comp (f : Hom R S) (g : Hom S Q) : Hom R Q where
  series := restrict Embedding.inl (compSeries f g)
  liesOn y s h := by
    have h' : HasLiteral (compSeries f g) (Sum.inl y) s := by
      rw [← relabel_restrict_compSeries]
      exact (hasLiteral_relabel _).2 ⟨y, rfl, h⟩
    obtain ⟨y', hy', hs⟩ := hasLiteral_compSeries h'
    cases Sum.inl_injective hy'
    exact hs

theorem relabel_inl_comp (f : Hom R S) (g : Hom S Q) :
    relabel Embedding.inl (comp f g).series = compSeries f g :=
  relabel_restrict_compSeries f g

/-- **The composite computed in any type of symbols** `Ω` with disjoint copies of `R`, `S` and
`Q`: relabelled into `Ω`, `f ≫ g` is the execution of the copy of `S` on `f` and `g` placed in
`Ω`. -/
theorem relabel_comp {Ω : Type u} (iR : R.ports ↪ Ω) (iS : S.ports ↪ Ω) (iQ : Q.ports ↪ Ω)
    (hRS : ∀ a b, iR a ≠ iS b) (hRQ : ∀ a b, iR a ≠ iQ b) (hSQ : ∀ a b, iS a ≠ iQ b)
    (f : Hom R S) (g : Hom S Q) :
    relabel (sumElimEmbedding iR iQ hRQ) (comp f g).series =
      execute (Set.range iS)
        (relabel (sumElimEmbedding iR iS hRS) f.series +
          relabel (sumElimEmbedding iS iQ hSQ) g.series) := by
  have hj : ∀ x b, sumElimEmbedding iR iQ hRQ x ≠ iS b := by
    rintro (a | c) b h
    · exact hRS a b h
    · exact hSQ b c h.symm
  set j := sumElimEmbedding (sumElimEmbedding iR iQ hRQ) iS hj
  have e₀ : Embedding.inl.trans j = sumElimEmbedding iR iQ hRQ := by
    ext x
    rfl
  have e₁ : (leftIn R S Q).trans j = sumElimEmbedding iR iS hRS := by
    ext x
    rcases x with a | b <;> rfl
  have e₂ : (rightIn R S Q).trans j = sumElimEmbedding iS iQ hSQ := by
    ext x
    rcases x with b | c <;> rfl
  rw [← e₀, ← relabel_relabel, relabel_inl_comp, compSeries, relabel_execute, map_add,
    relabel_relabel, relabel_relabel, e₁, e₂, ← Set.range_comp]
  rfl

/-- `relabel_comp` in the type `(R ⊕ S) ⊕ Q`. -/
theorem relabel_comp_sum (f : Hom R S) (g : Hom S Q) :
    relabel (sumElimEmbedding (Embedding.inl.trans Embedding.inl) Embedding.inr
        fun _ _ h => by cases h) (comp f g).series =
      execute (Set.range fun b => Sum.inl (Sum.inr b))
        (relabel Embedding.inl f.series +
          relabel (sumElimEmbedding (Embedding.inr.trans Embedding.inl) Embedding.inr
            fun _ _ h => by cases h) g.series) := by
  rw [relabel_comp (Embedding.inl.trans Embedding.inl) (Embedding.inr.trans Embedding.inl)
    Embedding.inr (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
  congr 2
  exact relabel_congr (by rintro (a | b) <;> rfl) _

/-! ### Relabellings and their wires -/

/-- **A relabelling** of the interface `R` onto `S`: a bijection of their ports that keeps signs.
Paper III's relabelled copies (Definition 2.7, LOG-007) are relabellings. -/
@[ext]
structure Relabelling (R S : Prog Series) where
  /-- The bijection of ports. -/
  toEquiv : R.ports ≃ S.ports
  /-- It keeps signs. -/
  sign_apply : ∀ a, S.sign (toEquiv a) = R.sign a

/-- The identity relabelling. -/
@[simps toEquiv]
def Relabelling.refl (R : Prog Series) : Relabelling R R :=
  ⟨Equiv.refl _, fun _ => rfl⟩

/-- The inverse relabelling. -/
@[simps toEquiv]
def Relabelling.symm (e : Relabelling R S) : Relabelling S R :=
  ⟨e.toEquiv.symm, fun b => by rw [← e.sign_apply, Equiv.apply_symm_apply]⟩

/-- The composite relabelling. -/
@[simps toEquiv]
def Relabelling.trans (e : Relabelling R S) (e' : Relabelling S Q) : Relabelling R Q :=
  ⟨e.toEquiv.trans e'.toEquiv, fun a => by simp [e.sign_apply, e'.sign_apply]⟩

/-- The series of the wires of a relabelling `e`: for each port `a` of `R`, the wire of the sign
of `a` from `a` to `e a`. -/
def wireSeries (e : Relabelling R S) : Series (R.ports ⊕ S.ports) :=
  ∑ a, signedWire wire (R.sign a) (Sum.inl a) (Sum.inr (e.toEquiv a))

theorem liesOn_signedWire {α : Type u} {a b : α} {s : Sign} {sign : α → Sign}
    (ha : sign a = s.flip) (hb : sign b = s) :
    LiesOn (signedWire wire s a b : Series α) sign := fun c s' h => by
  rcases hasLiteral_signedWire h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha.symm
  · exact hb.symm

/-- **The wires of a relabelling** `e : R → S`, a morphism `R → S`. The identity of Definition 2.7
(LOG-007) is the wires of the identity relabelling. -/
def wires (e : Relabelling R S) : Hom R S where
  series := wireSeries e
  liesOn := LiesOn.sum _ fun a _ => liesOn_signedWire rfl (e.sign_apply a)

/-- The identity of `R`: Paper III's `id_R = ∑_{a ∈ R} [a^∓(y), a'^±(y)]` (Definition 2.7,
LOG-007). -/
def id (R : Prog Series) : Hom R R := wires (Relabelling.refl R)

/-- Relabel a morphism along relabellings of its domain and codomain. -/
def Hom.relabelBy {R' S' : Prog Series} (e₁ : Relabelling R' R) (e₂ : Relabelling S S')
    (f : Hom R S) : Hom R' S' where
  series := relabel (Embedding.sumMap e₁.toEquiv.symm.toEmbedding e₂.toEquiv.toEmbedding) f.series
  liesOn := f.liesOn.relabel fun x => by
    rcases x with a | b
    · simp only [Embedding.coe_sumMap, Sum.map_inl, Equiv.coe_toEmbedding, homSign_inl]
      rw [← e₁.sign_apply (e₁.toEquiv.symm a), Equiv.apply_symm_apply]
    · simp only [Embedding.coe_sumMap, Sum.map_inr, Equiv.coe_toEmbedding, homSign_inr]
      exact e₂.sign_apply b

/-- **Composing with wires relabels the codomain** (the paragraph *Identities* of the proof of
Theorem 2.8, LOG-008, for any relabelling): `f ≫ wires e` is `f` relabelled along `e`. -/
theorem comp_wires (f : Hom Q R) (e : Relabelling R S) :
    (comp f (wires e)).series =
      relabel (Embedding.sumMap (Embedding.refl _) e.toEquiv.toEmbedding) f.series := by
  set iQ : Q.ports ↪ (Q.ports ⊕ S.ports) ⊕ R.ports := Embedding.inl.trans Embedding.inl
  set iS : S.ports ↪ (Q.ports ⊕ S.ports) ⊕ R.ports := Embedding.inr.trans Embedding.inl
  set iR : R.ports ↪ (Q.ports ⊕ S.ports) ⊕ R.ports := Embedding.inr
  have hQR : ∀ a b, iQ a ≠ iR b := fun _ _ h => by cases h
  have hQS : ∀ a b, iQ a ≠ iS b := fun _ _ h => by cases h
  have hRS : ∀ a b, iR a ≠ iS b := fun _ _ h => by cases h
  have key := relabel_comp iQ iR iS hQR hQS hRS f (wires e)
  have hk : ∀ x t, sumElimEmbedding iQ iR hQR x ≠ (e.toEquiv.toEmbedding.trans iS) t := by
    rintro (a | b) t h <;> cases h
  have law := execute_relabel_add_wires f.series R.sign (fun t s h => f.liesOn _ _ h)
    (sumElimEmbedding iQ iR hQR) (e.toEquiv.toEmbedding.trans iS) hk
  have hw : relabel (sumElimEmbedding iR iS hRS) (wires e).series =
      ∑ t, signedWire wire (R.sign t) (sumElimEmbedding iQ iR hQR (Sum.inr t))
        ((e.toEquiv.toEmbedding.trans iS) t) := by
    simp only [wires, wireSeries, map_sum, relabel_signedWire]
    rfl
  rw [hw] at key
  have h := key.trans law
  apply relabel_injective (sumElimEmbedding iQ iS hQS)
  rw [h, relabel_relabel]
  exact relabel_congr (by rintro (a | b) <;> rfl) _

/-- **Composing with wires relabels the domain**: `wires e ≫ f` is `f` relabelled along `e⁻¹`. -/
theorem wires_comp (e : Relabelling R S) (f : Hom S Q) :
    (comp (wires e) f).series =
      relabel (Embedding.sumMap e.toEquiv.symm.toEmbedding (Embedding.refl _)) f.series := by
  set iR : R.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inl.trans Embedding.inl
  set iQ : Q.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inr.trans Embedding.inl
  set iS : S.ports ↪ (R.ports ⊕ Q.ports) ⊕ S.ports := Embedding.inr
  have hRS : ∀ a b, iR a ≠ iS b := fun _ _ h => by cases h
  have hRQ : ∀ a b, iR a ≠ iQ b := fun _ _ h => by cases h
  have hSQ : ∀ a b, iS a ≠ iQ b := fun _ _ h => by cases h
  have hQS : ∀ a b, iQ a ≠ iS b := fun _ _ h => by cases h
  have key := relabel_comp iR iS iQ hRS hRQ hSQ (wires e) f
  -- `f` over `Q ⊕ S`, with its literals on `S` of the signs opposite to those of `S`.
  set g : Series (Q.ports ⊕ S.ports) := relabel (Equiv.sumComm _ _).toEmbedding f.series
  have hg : ∀ t s', HasLiteral g (Sum.inr t) s' → s' = (S.sign t).flip := fun t s' h => by
    obtain ⟨y, hy, h⟩ := (hasLiteral_relabel _).1 h
    rcases y with b | c
    · cases hy
      exact f.liesOn _ _ h
    · cases hy
  have hk : ∀ x t, sumElimEmbedding iQ iS hQS x ≠ (e.toEquiv.symm.toEmbedding.trans iR) t := by
    rintro (a | b) t h <;> cases h
  have law := execute_relabel_add_wires g (fun t => (S.sign t).flip) hg
    (sumElimEmbedding iQ iS hQS) (e.toEquiv.symm.toEmbedding.trans iR) hk
  have hf : relabel (sumElimEmbedding iS iQ hSQ) f.series =
      relabel (sumElimEmbedding iQ iS hQS) g := by
    rw [relabel_relabel]
    exact relabel_congr (by rintro (b | c) <;> rfl) _
  have hw : relabel (sumElimEmbedding iR iS hRS) (wires e).series =
      ∑ t, signedWire wire ((S.sign t).flip) (sumElimEmbedding iQ iS hQS (Sum.inr t))
        ((e.toEquiv.symm.toEmbedding.trans iR) t) := by
    simp only [wires, wireSeries, map_sum, relabel_signedWire]
    conv_rhs => rw [← e.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      e.sign_apply]
    exact (signedWire_flip wire (R.sign a) _ _).symm
  rw [hw, hf, add_comm] at key
  have h := key.trans law
  apply relabel_injective (sumElimEmbedding iR iQ hRQ)
  rw [h, relabel_relabel, relabel_relabel]
  exact relabel_congr (by rintro (b | c) <;> rfl) _

/-! ### The category -/

theorem id_series (R : Prog Series) :
    (id R).series = ∑ a, signedWire wire (R.sign a) (Sum.inl a) (Sum.inr a) := rfl

theorem comp_id (f : Hom R S) : comp f (id S) = f := by
  ext1
  rw [id, comp_wires]
  exact (relabel_congr (by rintro (a | b) <;> rfl) _).trans (relabel_refl _)

theorem id_comp (f : Hom R S) : comp (id R) f = f := by
  ext1
  rw [id, wires_comp]
  exact (relabel_congr (by rintro (a | b) <;> rfl) _).trans (relabel_refl _)

/-- **Associativity**, the step *Associativity* of the proof of Theorem 2.8 (LOG-008): both
composites of `f`, `g` and `h` execute `S ∪ Q` on `f + g + h`, by staging (X2). -/
theorem comp_assoc (f : Hom R S) (g : Hom S Q) (h : Hom Q P) :
    comp (comp f g) h = comp f (comp g h) := by
  ext1
  -- The type of symbols `((R ⊕ S) ⊕ Q) ⊕ P`, with a copy of each interface.
  set iR : R.ports ↪ ((R.ports ⊕ S.ports) ⊕ Q.ports) ⊕ P.ports :=
    (Embedding.inl.trans Embedding.inl).trans Embedding.inl
  set iS : S.ports ↪ ((R.ports ⊕ S.ports) ⊕ Q.ports) ⊕ P.ports :=
    (Embedding.inr.trans Embedding.inl).trans Embedding.inl
  set iQ : Q.ports ↪ ((R.ports ⊕ S.ports) ⊕ Q.ports) ⊕ P.ports :=
    Embedding.inr.trans Embedding.inl
  set iP : P.ports ↪ ((R.ports ⊕ S.ports) ⊕ Q.ports) ⊕ P.ports := Embedding.inr
  have hRS : ∀ a b, iR a ≠ iS b := fun _ _ h => by cases h
  have hRQ : ∀ a b, iR a ≠ iQ b := fun _ _ h => by cases h
  have hRP : ∀ a b, iR a ≠ iP b := fun _ _ h => by cases h
  have hSQ : ∀ a b, iS a ≠ iQ b := fun _ _ h => by cases h
  have hSP : ∀ a b, iS a ≠ iP b := fun _ _ h => by cases h
  have hQP : ∀ a b, iQ a ≠ iP b := fun _ _ h => by cases h
  apply relabel_injective (sumElimEmbedding iR iP hRP)
  rw [relabel_comp iR iQ iP hRQ hRP hQP, relabel_comp iR iS iQ hRS hRQ hSQ,
    relabel_comp iR iS iP hRS hRP hSP, relabel_comp iS iQ iP hSQ hSP hQP]
  set F := relabel (sumElimEmbedding iR iS hRS) f.series
  set G := relabel (sumElimEmbedding iS iQ hSQ) g.series
  set H := relabel (sumElimEmbedding iQ iP hQP) h.series
  have hH : NoLiteralOn H (Set.range iS) := noLiteralOn_relabel <| by
    rintro (c | d) s - ⟨b, hb⟩ <;> cases hb
  have hF : NoLiteralOn F (Set.range iQ) := noLiteralOn_relabel <| by
    rintro (a | b) s - ⟨c, hc⟩ <;> cases hc
  rw [execute_add_execute _ _ _ _ hH, add_comm F (execute _ _), execute_add_execute _ _ _ _ hF,
    Set.union_comm (Set.range iS), add_comm (G + H) F, add_assoc]

noncomputable instance : Category (Prog Series) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := id_comp
  comp_id := comp_id
  assoc := comp_assoc

theorem comp_def (f : R ⟶ S) (g : S ⟶ Q) : f ≫ g = comp f g := rfl

theorem id_def (R : Prog Series) : 𝟙 R = id R := rfl

/-- Morphisms of `Prog` are equal when their series are. -/
@[ext] theorem hom_ext {f g : R ⟶ S} (h : f.series = g.series) : f = g := Hom.ext h

theorem id_eq_wires (R : Prog Series) : 𝟙 R = (wires (Relabelling.refl R) : R ⟶ R) := rfl

/-- `comp_wires` in the notation of categories. -/
theorem comp_wires_series (f : Q ⟶ R) (e : Relabelling R S) :
    (f ≫ (wires e : R ⟶ S)).series =
      relabel (Embedding.sumMap (Embedding.refl _) e.toEquiv.toEmbedding) f.series :=
  comp_wires f e

/-- `wires_comp` in the notation of categories. -/
theorem wires_comp_series (e : Relabelling R S) (f : S ⟶ Q) :
    ((wires e : R ⟶ S) ≫ f).series =
      relabel (Embedding.sumMap e.toEquiv.symm.toEmbedding (Embedding.refl _)) f.series :=
  wires_comp e f


end Prog

end Contraction.Logic
