import TranscendentalSyntaxMathlib.Lists.AtOne.Scalars

/-!
# Polars on interfaces in one set of symbols

Paper III (Logic) at main 1bc4e5e9, Lemma 3.4 (LOG-017, polars), item (2), Lemma 3.5 (LOG-018,
transfer) and Proposition 3.6 (LOG-019), item (1) (stability), read on the series at 1
(Definition 2.5, LOG-005) in the paper's one set of symbols, at any focus. An interface is a
set `R` of symbols with a sign at each (`signedOn t R`, for a function `t` from symbols to
signs); its points are the series on it with the signs `t`, and its tests those with the
opposite signs (`flipSigns t`). A test `x` meets a point `u` in the scalar `(u + x)_R`. There
are no ports and no relabelling: a morphism from `P` to `B` is a series `Ψ`, and it sends a
point `r` of `P` to `(r + Ψ)_A`, for the symbols `A` that it executes. This is the reading
under which the lemma "Recorded block tests", being placed in Paper III Section 5.6, says
"executing the leaves outside `b`".

* **Heads** (`Configuration.heads_mul`, `Configuration.heads_one`,
  `Configuration.heads_prod_subset`, `Configuration.Free.mono`): the heads of a product are those
  of its factors.
* **Supports** (`Series.LiesOn.add`, `Series.liesOn_sum`, `Series.liesOn_single`,
  `Series.LiesOn.execution_of`, `noLiteralOn_of_liesOn`): sums, single configurations and
  executions of series on an interface; an execution keeps the heads off the executed symbols.
* **Polars and closure** (`polarOn`, `closureOn`, `polarOn_anti`, `subset_closureOn`,
  `polarOn_closureOn`, `closureOn_mono`, `closureOn_closureOn`): the polar of `U` among the series
  on `R` with the signs `t`; Lemma 3.4(2) for points on the interface.
* **Transfer** (`execution_transpose`, `polarOn_transfer`): for `r` on `P` and `w` on `B`,
  staging gives `(w + (r + Ψ)_A)_B = ((w + Ψ)_{(A ∪ B) \ P} + r)_P` when `P ⊆ A ∪ B` and `A`,
  `B` are disjoint: both are `(r + Ψ + w)_{A ∪ B}`. So a series `Ψ` that sends the predicate `V`
  into a polar sends `cl(V)` into it too, Lemma 3.5's last sentence. The executed symbols `A` may
  leave part of `P` unexecuted (`P ⊆ A ∪ B`), as in "execute the leaves outside `b`".
* **Stability** (`add_mem_closureOn`): `cl(U) + cl(U') ≤ cl(U + U')` on disjoint interfaces,
  which is Proposition 3.6(1) by Lemma 3.4(2). As in the paper, it is transfer along the series
  `u`, which sends a point `v` to `u + v`, applied twice.

These are the polars and closures of Prog: on a finite interface, read through
`CalculusProg.homEquiv`, `polarOn` and `closureOn` are `Focus.polar` and `Focus.closure` of
`CalculusProg Sym` at the focus `scalarFocus q`, and the sums on disjoint interfaces give the
tensor and the par of `Types/` (`ProgPolars`: `image_polar`, `image_closure`,
`closureOn_eq_image`, `image_tensor`, `image_par`).

Core declarations used: `Sign`, `Sign.flip`, `Sign.flip_flip`. Package declarations used:
`Configuration.heads`, `Configuration.heads_mk`, `listHeads`, `Configuration.free_iff_heads`,
`Configuration.ind`, `Configuration.exists_apart`, `Configuration.mk_mul_mk_of_apart`,
`Configuration.one_def` (from `ConfigurationAlgebra` and `AtOne.Series`); `Series.LiesOn`,
`Series.NoLiteralOn`, `Series.single`, `Series.execution`, `Series.execution_staging`,
`Series.execution_empty`, `Series.heads_execution`, `Series.execution_noLiteralOn`.
-/

namespace Contraction

universe u

open TranscendentalSyntax

namespace Configuration

variable {Sym : Type u}

/-- The heads of a product are those of its two factors. -/
theorem heads_mul (C D : Configuration Sym) : (C * D).heads = C.heads ∪ D.heads := by
  induction C using ind with | h L => ?_
  induction D using ind with | h L' => ?_
  obtain ⟨L'', hL'', hap⟩ := exists_apart L' L
  rw [← hL'', mk_mul_mk_of_apart hap, heads_mk, heads_mk, heads_mk]
  ext p
  simp only [listHeads, Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · rintro ⟨x, hx | hx, hp⟩
    · exact Or.inl ⟨x, hx, hp⟩
    · exact Or.inr ⟨x, hx, hp⟩
  · rintro (⟨x, hx, hp⟩ | ⟨x, hx, hp⟩)
    · exact ⟨x, Or.inl hx, hp⟩
    · exact ⟨x, Or.inr hx, hp⟩

/-- The empty configuration has no heads. -/
theorem heads_one : (1 : Configuration Sym).heads = ∅ := by
  rw [one_def, heads_mk]
  ext p
  simp [listHeads]

/-- A configuration without literals has no heads. -/
theorem heads_subset_of_free_univ {E : Configuration Sym} (h : E.Free Set.univ)
    (H : Set (Sign × Sym)) : E.heads ⊆ H := fun p hp =>
  absurd (Set.mem_univ p.2) (free_iff_heads.1 h p hp)

/-- A configuration without literals on `A` has none on a part of `A`. -/
theorem Free.mono {A B : Set Sym} {E : Configuration Sym} (h : E.Free A) (hBA : B ⊆ A) :
    E.Free B :=
  free_iff_heads.2 fun p hp hpB => free_iff_heads.1 h p hp (hBA hpB)

/-- The heads of a finite product lie among those of its factors. -/
theorem heads_prod_subset {ι : Type*} (b : Finset ι) (f : ι → Configuration Sym)
    {H : Set (Sign × Sym)} (h : ∀ i ∈ b, (f i).heads ⊆ H) : (∏ i ∈ b, f i).heads ⊆ H := by
  classical
  induction b using Finset.induction_on with
  | empty => simp [heads_one]
  | insert j b hj ih =>
    rw [Finset.prod_insert hj, heads_mul]
    exact Set.union_subset (h j (Finset.mem_insert_self j b))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Configuration

namespace AtOne

variable {Sym : Type u}

/-! ## Supports -/

namespace Series

theorem liesOn_zero (H : Set (Sign × Sym)) : (0 : Series Sym).LiesOn H :=
  fun _ h => absurd rfl h

theorem LiesOn.add {σ τ : Series Sym} {H : Set (Sign × Sym)} (hσ : σ.LiesOn H)
    (hτ : τ.LiesOn H) : (σ + τ).LiesOn H := by
  intro E hE
  by_cases h : σ E = 0
  · exact hτ E fun h' => hE (by simp [h, h'])
  · exact hσ E h

theorem LiesOn.mono {σ : Series Sym} {H H' : Set (Sign × Sym)} (h : σ.LiesOn H) (hH : H ⊆ H') :
    σ.LiesOn H' :=
  fun E hE => (h E hE).trans hH

theorem liesOn_sum {ι : Type*} (b : Finset ι) (f : ι → Series Sym) {H : Set (Sign × Sym)}
    (h : ∀ i ∈ b, (f i).LiesOn H) : (∑ i ∈ b, f i).LiesOn H := by
  classical
  induction b using Finset.induction_on with
  | empty => simpa using liesOn_zero H
  | insert j b hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j b)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem liesOn_single {E : Configuration Sym} (w : ENNReal) {H : Set (Sign × Sym)}
    (h : E.heads ⊆ H) : (single E w).LiesOn H := by
  intro D hD
  classical
  by_cases hDE : D = E
  · subst hDE
    exact h
  · exact absurd (by simp [single, hDE]) hD

/-- A series without literals lies on every set of signed symbols. -/
theorem NoLiteralOn.liesOn {σ : Series Sym} (h : σ.NoLiteralOn Set.univ) (H : Set (Sign × Sym)) :
    σ.LiesOn H :=
  fun E hE => Configuration.heads_subset_of_free_univ (h E hE) H

theorem LiesOn.noLiteralOn {σ : Series Sym} {H : Set (Sign × Sym)} {R : Set Sym}
    (h : σ.LiesOn H) (hR : ∀ p ∈ H, p.2 ∉ R) : σ.NoLiteralOn R :=
  fun E hE => Configuration.free_iff_heads.2 fun p hp => hR p (h E hE hp)

variable [DecidableEq Sym]

/-- Execution keeps the heads off the executed symbols. -/
theorem LiesOn.execution_diff {σ : Series Sym} {H : Set (Sign × Sym)} (h : σ.LiesOn H)
    (A : Set Sym) : (σ.execution A).LiesOn {p | p ∈ H ∧ p.2 ∉ A} := by
  intro D hD p hp
  obtain ⟨E, hE, hpE⟩ := heads_execution hD hp
  exact ⟨h E hE hpE, Configuration.free_iff_heads.1 (execution_noLiteralOn σ A D hD) p hp⟩

/-- Where an execution lies: the heads of the series that are off the executed symbols. -/
theorem LiesOn.execution_of {σ : Series Sym} {H H' : Set (Sign × Sym)} {A : Set Sym}
    (h : σ.LiesOn H) (hH : ∀ p ∈ H, p.2 ∉ A → p ∈ H') : (σ.execution A).LiesOn H' :=
  (h.execution_diff A).mono fun p hp => hH p hp.1 hp.2

end Series

open scoped Pointwise

/-! ## Interfaces with signs -/

/-- The signed symbols of the interface `R` with the signs `t`. -/
def signedOn (t : Sym → Sign) (R : Set Sym) : Set (Sign × Sym) :=
  {p | p.2 ∈ R ∧ p.1 = t p.2}

theorem signedOn_mono (t : Sym → Sign) {R R' : Set Sym} (h : R ⊆ R') :
    signedOn t R ⊆ signedOn t R' :=
  fun _ hp => ⟨h hp.1, hp.2⟩

/-- The opposite signs: those of the tests when `t` gives those of the points. -/
def flipSigns (t : Sym → Sign) : Sym → Sign := fun a => (t a).flip

@[simp] theorem flipSigns_flipSigns (t : Sym → Sign) : flipSigns (flipSigns t) = t :=
  funext fun a => Sign.flip_flip (t a)

/-- A series on `R` has no literal on a set disjoint from `R`. -/
theorem noLiteralOn_of_liesOn {σ : Series Sym} {t : Sym → Sign} {R A : Set Sym}
    (h : σ.LiesOn (signedOn t R)) (hRA : Disjoint R A) : σ.NoLiteralOn A :=
  h.noLiteralOn fun _ hp hpA => Set.disjoint_left.1 hRA hp.1 hpA

theorem liesOn_of_mem_add {U U' : Set (Series Sym)} {H : Set (Sign × Sym)}
    (hU : ∀ u ∈ U, u.LiesOn H) (hU' : ∀ u ∈ U', u.LiesOn H) : ∀ x ∈ U + U', x.LiesOn H := by
  rintro x ⟨u, hu, u', hu', rfl⟩
  exact (hU u hu).add (hU' u' hu')

theorem liesOn_of_mem_sum {ι : Type*} (b : Finset ι) (V : ι → Set (Series Sym))
    {H : Set (Sign × Sym)} (hV : ∀ i ∈ b, ∀ v ∈ V i, v.LiesOn H) :
    ∀ x ∈ ∑ i ∈ b, V i, x.LiesOn H := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum b V x).1 hx
  exact Series.liesOn_sum b g fun i hi => hV i hi (g i) (hg hi)

/-! ## Polars and closure on an interface -/

variable [DecidableEq Sym] (q : Series Sym → Prop)

/-- The polar of `U` on the interface `R`, among the series on `R` with the signs `t`: those `x`
such that the focus `q` accepts `(u + x)_R` for every `u` in `U` (Paper III at main 1bc4e5e9,
Section 3.2, before Lemma 3.4 (LOG-017)). With `t` the signs of the tests, it is the polar of a
predicate on points; with `t` those of the points, the polar of a predicate on tests. -/
def polarOn (t : Sym → Sign) (R : Set Sym) (U : Set (Series Sym)) : Set (Series Sym) :=
  {x | x.LiesOn (signedOn t R) ∧ ∀ u ∈ U, q ((u + x).execution R)}

/-- The closure of `U` on the interface `R` with the signs `t`: the polar of its polar. -/
def closureOn (t : Sym → Sign) (R : Set Sym) (U : Set (Series Sym)) : Set (Series Sym) :=
  polarOn q t R (polarOn q (flipSigns t) R U)

variable {q}

/-- **Polars reverse the order** (Paper III at main 1bc4e5e9, Lemma 3.4 (LOG-017), item (2)). -/
theorem polarOn_anti {t : Sym → Sign} {R : Set Sym} {U U' : Set (Series Sym)} (h : U ⊆ U') :
    polarOn q t R U' ⊆ polarOn q t R U :=
  fun _ hx => ⟨hx.1, fun u hu => hx.2 u (h hu)⟩

/-- **`U ≤ cl(U)`** (Paper III at main 1bc4e5e9, Lemma 3.4 (LOG-017), item (2)), for `U` on the
interface. -/
theorem subset_closureOn {t : Sym → Sign} {R : Set Sym} {U : Set (Series Sym)}
    (hU : ∀ u ∈ U, u.LiesOn (signedOn t R)) : U ⊆ closureOn q t R U :=
  fun u hu => ⟨hU u hu, fun x hx => by rw [add_comm]; exact hx.2 u hu⟩

/-- **`pol(cl(U)) = pol(U)`** (Paper III at main 1bc4e5e9, Lemma 3.4 (LOG-017), item (2)), for
`U` on the interface. -/
theorem polarOn_closureOn {t : Sym → Sign} {R : Set Sym} {U : Set (Series Sym)}
    (hU : ∀ u ∈ U, u.LiesOn (signedOn t R)) :
    polarOn q (flipSigns t) R (closureOn q t R U) = polarOn q (flipSigns t) R U := by
  refine Set.Subset.antisymm (polarOn_anti (subset_closureOn hU)) fun x hx => ⟨hx.1, ?_⟩
  intro c hc
  rw [add_comm]
  exact hc.2 x hx

theorem closureOn_mono {t : Sym → Sign} {R : Set Sym} {U U' : Set (Series Sym)} (h : U ⊆ U') :
    closureOn q t R U ⊆ closureOn q t R U' :=
  polarOn_anti (polarOn_anti h)

/-- The closure is idempotent. -/
theorem closureOn_closureOn {t : Sym → Sign} {R : Set Sym} {U : Set (Series Sym)}
    (hU : ∀ u ∈ U, u.LiesOn (signedOn t R)) :
    closureOn q t R (closureOn q t R U) = closureOn q t R U := by
  show polarOn q t R (polarOn q (flipSigns t) R (closureOn q t R U)) = closureOn q t R U
  rw [polarOn_closureOn hU]
  rfl

/-! ## Transfer and stability -/

/-- **The identity of transfer** (Paper III at main 1bc4e5e9, Lemma 3.5 (LOG-018), first
sentence): applying `Ψ` to `r` and meeting `w` is meeting `r` with `w` applied to `Ψ`, as both
are `(r + Ψ + w)_{A ∪ B}` by staging. -/
theorem execution_transpose {P A B : Set Sym} (hP : P ⊆ A ∪ B) {r w Ψ : Series Sym}
    (hr : r.NoLiteralOn ((A ∪ B) \ P)) (hw : w.NoLiteralOn A) :
    (w + (r + Ψ).execution A).execution B =
      ((w + Ψ).execution ((A ∪ B) \ P) + r).execution P := by
  rw [add_comm w, Series.execution_staging _ _ hw, Series.execution_staging _ _ hr,
    Set.sdiff_union_of_subset hP]
  congr 1
  abel

/-- **Transfer** (Paper III at main 1bc4e5e9, Lemma 3.5 (LOG-018), last sentence): if the series
`Ψ` sends each point `v` of `P` in `V` to `(v + Ψ)_A` in the polar of `W` on `B`, it sends every
point of `cl(V)` there too. The two support conditions say that `Ψ` is a morphism from `P` to
`B`: it sends points of `P` to points of `B`, and the members of `W` back to tests of `P`. -/
theorem polarOn_transfer {P A B : Set Sym} {tP tB : Sym → Sign} {V W : Set (Series Sym)}
    {Ψ : Series Sym} (hAB : Disjoint A B) (hP : P ⊆ A ∪ B)
    (hV : ∀ v ∈ V, v.LiesOn (signedOn tP P))
    (hW : ∀ w ∈ W, w.LiesOn (signedOn (flipSigns tB) B))
    (hout : ∀ r : Series Sym, r.LiesOn (signedOn tP P) →
      ((r + Ψ).execution A).LiesOn (signedOn tB B))
    (hback : ∀ w ∈ W,
      ((w + Ψ).execution ((A ∪ B) \ P)).LiesOn (signedOn (flipSigns tP) P))
    (hmap : ∀ v ∈ V, (v + Ψ).execution A ∈ polarOn q tB B W)
    {r : Series Sym} (hr : r ∈ closureOn q tP P V) :
    (r + Ψ).execution A ∈ polarOn q tB B W := by
  have hnoP : ∀ x : Series Sym, x.LiesOn (signedOn tP P) → x.NoLiteralOn ((A ∪ B) \ P) :=
    fun x hx => noLiteralOn_of_liesOn hx Set.disjoint_sdiff_right
  refine ⟨hout r hr.1, fun w hw => ?_⟩
  have hwA : w.NoLiteralOn A := noLiteralOn_of_liesOn (hW w hw) hAB.symm
  rw [execution_transpose hP (hnoP r hr.1) hwA]
  refine hr.2 _ ⟨hback w hw, fun v hv => ?_⟩
  rw [add_comm v, ← execution_transpose hP (hnoP v (hV v hv)) hwA]
  exact (hmap v hv).2 w hw

/-- **Stability** (Paper III at main 1bc4e5e9, Proposition 3.6 (LOG-019), item (1), in the form
`cl(E) + cl(F) ≤ cl(E + F)`, which gives `pol(E + F) = pol(cl(E) + cl(F))` by Lemma 3.4(2)): on
disjoint interfaces `P` and `Q`, a sum of a point of `cl(U)` and one of `cl(U')` lies in
`cl(U + U')`. As in the paper, this is transfer along the series `u`, which sends a point `v` to
`u + v`, once on each side. -/
theorem add_mem_closureOn {t : Sym → Sign} {P Q : Set Sym} (hPQ : Disjoint P Q)
    {U U' : Set (Series Sym)} (hU : ∀ u ∈ U, u.LiesOn (signedOn t P))
    (hU' : ∀ u ∈ U', u.LiesOn (signedOn t Q)) {x y : Series Sym}
    (hx : x ∈ closureOn q t P U) (hy : y ∈ closureOn q t Q U') :
    x + y ∈ closureOn q t (P ∪ Q) (U + U') := by
  have hUU' : ∀ z ∈ U + U', z.LiesOn (signedOn t (P ∪ Q)) :=
    liesOn_of_mem_add (fun u hu => (hU u hu).mono (signedOn_mono t Set.subset_union_left))
      (fun u hu => (hU' u hu).mono (signedOn_mono t Set.subset_union_right))
  -- a member of the polar of the sums, with a series on one side, executed on the other side
  have hback : ∀ {S S' : Set Sym} {z : Series Sym}, Disjoint S S' → S ∪ S' = P ∪ Q →
      z.LiesOn (signedOn t S) → ∀ w ∈ polarOn q (flipSigns t) (P ∪ Q) (U + U'),
      ((w + z).execution ((∅ ∪ (P ∪ Q)) \ S')).LiesOn (signedOn (flipSigns t) S') := by
    intro S S' z hSS' hun hz w hw
    have h0 : (w + z).LiesOn (signedOn (flipSigns t) (P ∪ Q) ∪ signedOn t S) :=
      (hw.1.mono Set.subset_union_left).add (hz.mono Set.subset_union_right)
    refine h0.execution_of ?_
    rintro p (⟨hp, hps⟩ | ⟨hp, -⟩) hpX
    · refine ⟨?_, hps⟩
      by_contra hpS'
      exact hpX ⟨Or.inr hp, hpS'⟩
    · have hpPQ : p.2 ∈ P ∪ Q := hun ▸ Set.mem_union_left S' hp
      exact absurd ⟨Or.inr hpPQ, Set.disjoint_left.1 hSS' hp⟩ hpX
  have step : ∀ u ∈ U, y + u ∈ closureOn q t (P ∪ Q) (U + U') := by
    intro u hu
    have := polarOn_transfer (q := q) (P := Q) (A := ∅) (B := P ∪ Q) (tP := t) (tB := t)
      (V := U') (W := polarOn q (flipSigns t) (P ∪ Q) (U + U')) (Ψ := u)
      (Set.empty_disjoint _) (fun _ ha => Or.inr (Or.inr ha)) hU' (fun w hw => hw.1)
      (fun r hr => by
        rw [Series.execution_empty]
        exact (hr.mono (signedOn_mono t Set.subset_union_right)).add
          ((hU u hu).mono (signedOn_mono t Set.subset_union_left)))
      (fun w hw => hback hPQ rfl (hU u hu) w hw)
      (fun v hv => by
        rw [Series.execution_empty]
        exact subset_closureOn hUU' ⟨u, hu, v, hv, add_comm u v⟩)
      hy
    rwa [Series.execution_empty] at this
  have := polarOn_transfer (q := q) (P := P) (A := ∅) (B := P ∪ Q) (tP := t) (tB := t) (V := U)
    (W := polarOn q (flipSigns t) (P ∪ Q) (U + U')) (Ψ := y)
    (Set.empty_disjoint _) (fun _ ha => Or.inr (Or.inl ha)) hU (fun w hw => hw.1)
    (fun r hr => by
      rw [Series.execution_empty]
      exact (hr.mono (signedOn_mono t Set.subset_union_left)).add
        (hy.1.mono (signedOn_mono t Set.subset_union_right)))
    (fun w hw => hback hPQ.symm (Set.union_comm Q P) hy.1 w hw)
    (fun u hu => by
      rw [Series.execution_empty, add_comm u y]
      exact step u hu)
    hx
  rwa [Series.execution_empty] at this

end AtOne

end Contraction
