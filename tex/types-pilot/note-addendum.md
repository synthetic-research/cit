# Addendum to the types-pilot note (2026-12-14)

All items are checked by hand. This addendum uses the pilot's notation, not that of `note.md`:

- `U^⊥` is the polar of a set and `U^⊥⊥` its closure;
- `⟨U, U′⟩` is the interval with guaranteed points `U` and allowed points `U′`;
- `X`, `Y`, `Z` are sets of tests;
- `F` is the focus.

Section and result numbers are those of the pilot at 9ad83ad3. The addendum writes `Tight` and "tight types" for the pilot's `Type` and "types", the names proposed for the revised pilot.

## 1. Corrections

**C1. Currying (note N1.4(c); pilot Prop 4.15(3) and App. A.8).**
- The proofs quantify the three conditions together: "for all u, v, z: (i), (ii), (iii)". If `U`, `V` or `Z` is empty, that statement says nothing, but the conditions it stands for still constrain `f`.
- Correct form: `f` is a map `A ⊗⁺ₛ B → C` exactly when
  - (i) `(u+v+f)_{R∪S} ∈ W` for all `u ∈ U` and `v ∈ V`;
  - (ii) `(u+f+z)_{R∪Q} ∈ Y` for all `u ∈ U` and `z ∈ Z`;
  - (iii) `(v+f+z)_{S∪Q} ∈ X` for all `v ∈ V` and `z ∈ Z`.
- The other side of currying unfolds to the same three conditions, each with its own quantifiers. Currying itself is unaffected.

**C2. A component with a cycle (Paper III constructions.tex:264; pilot App. A.17).**
- Both say such a component "contributes Σ_d 1/d = ∞". The sum is only a lower bound: it counts one connected covering of each degree `d`, of weight at least `1/d`.
- A component can have several connected coverings of one degree. Take two blocks joined by three edges, `p = q = {{1,2,3}}`. It has three classes of connected 2-fold coverings, each with two automorphisms, so degree 2 alone contributes `3/2`.
- Correct form: "contributes at least Σ_d 1/d = ∞". The conclusion is unchanged.

## 2. The lattice of closed sets

For an interface `R`, let `C(R)` be the set of closed sets of points of `R`, ordered by inclusion. It is a complete lattice (Lemma 3.8(5)):

- the meet is the intersection;
- the join is `K ∨ K′ := (K ∪ K′)^⊥⊥`;
- the bottom is `∅^⊥⊥`, which is `∅` at the five foci (Lemma 3.12).

For `K ∈ C(R)` and `K′ ∈ C(S)`, put:

- `K ⊗⁺ K′ := (K + K′)^⊥⊥ ∈ C(R ⊗ S)`. These are the points of the tight tensor `⟨K,K⟩ ⊗⁺ ⟨K′,K′⟩` (Thm 4.17).
- `K ⊗⁻ K′ := (K^⊥ + K′^⊥)^⊥ ∈ C(R ⊗ S)`. These are the points of the tight par `⟨K,K⟩ ⊗⁻ ⟨K′,K′⟩`, since `⟨K,K⟩^* = (R^*, K^⊥, K)`.

**L1.** Both operations are monotone in each variable, and:

- `⊗⁺` preserves all joins in each variable, the empty join included;
- `⊗⁻` preserves all meets in each variable.

*Proof.* Stability (Cor 3.10(1)) gives

`((∪_i K_i)^⊥⊥ + K′)^⊥⊥ = ((∪_i K_i) + K′)^⊥⊥ = (∪_i (K_i + K′))^⊥⊥`.

This is also `∨_i (K_i + K′)^⊥⊥`, since the closure of a union of closures is the closure of the union. With no `K_i`, it reads `∅^⊥⊥ ⊗⁺ K′ = ∅^⊥⊥`.

For `⊗⁻`: `(∩_i K_i)^⊥ = (∪_i K_i^⊥)^⊥⊥` for closed `K_i`, and stability again gives

`(∧_i K_i) ⊗⁻ K′ = ((∪_i K_i^⊥) + K′^⊥)^⊥ = ∩_i (K_i^⊥ + K′^⊥)^⊥`. ∎

**L2.** Taking polars is an order-reversing bijection from `C(R)` onto `C(R^*)`, the closed sets of tests of `R` (Lemma 3.8(5)). It exchanges `∨` and `∧`, and `(K ⊗⁺ K′)^⊥ = K^⊥ ⊗⁻ K′^⊥`, since both sides are `(K + K′)^⊥`.

**L3.** The closed set `1 := F^⊥ = {0}^⊥⊥` of points of `I` is a unit: `K ⊗⁺ 1 = (K + {0})^⊥⊥ = K`, by stability.

## 3. The interval formulas, stated in the lattice

**P1.** Let `A = ⟨U, U′⟩` on `R` and `B = ⟨V, V′⟩` on `S` be interval types (slack types with closed sides). Then:

- `A ⊗⁺ B = ⟨U ⊗⁺ V, (U ⊗⁺ V′) ∨ (U′ ⊗⁺ V)⟩`;
- `A ⊗⁻ B = ⟨(U ⊗⁻ V′) ∧ (U′ ⊗⁻ V), U′ ⊗⁻ V′⟩`;
- `A^* = ⟨U′^⊥, U^⊥⟩`;
- `1⁺ = ⟨1, 1⟩` and `1⁻ = ⟨F, F⟩`;
- as closed sets of points of `R^* ⊗ S`, the maps of interval types are

  `Interval(A, B) = (U^⊥ ⊗⁻ V) ∧ (U′^⊥ ⊗⁻ V′) = Tight(⟨U,U⟩, ⟨V,V⟩) ∩ Tight(⟨U′,U′⟩, ⟨V′,V′⟩)`.

*Proof.*
- **Tensor.** Prop 4.20 gives the upper end `((U + V′) ∪ (U′ + V))^⊥⊥`. This is `(U ⊗⁺ V′) ∨ (U′ ⊗⁺ V)`, since the closure of a union is the closure of the union of the closures.
- **Par.** Prop 4.20 gives the ends `(U′^⊥ + V^⊥)^⊥ ∩ (U^⊥ + V′^⊥)^⊥` and `(U′^⊥ + V′^⊥)^⊥`. By definition of `⊗⁻`, these are the stated meet and `U′ ⊗⁻ V′`.
- **Maps.** By staging, `U^⊥ ⊗⁻ V = (U + V^⊥)^⊥ = {f : f∘U ⊆ V}`, which is `Tight(⟨U,U⟩, ⟨V,V⟩)`, as the point condition suffices between tight types. The same holds for the upper ends, and Prop 4.9(2) concludes. ∎

**Consequence (Prop 4.21 at a glance).**
- `low(A ⊗⁺ B) = U ⊗⁺ V = low A ⊗⁺ low B`.
- `up(A ⊗⁻ B) = U′ ⊗⁻ V′ = up A ⊗⁻ up B`.
- By monotonicity (L1), `up(A ⊗⁺ B) = (U ⊗⁺ V′) ∨ (U′ ⊗⁺ V) ⊆ U′ ⊗⁺ V′ = up A ⊗⁺ up B`.
- Likewise, `low A ⊗⁻ low B = U ⊗⁻ V ⊆ (U ⊗⁻ V′) ∧ (U′ ⊗⁻ V) = low(A ⊗⁻ B)`.
- Example 4.22 shows that both inclusions can be strict.

## 4. The arrow picture

Let `Tight^→` be the arrow category of `Tight`:

- its objects are the maps `g : A₀ → A₁` of tight types;
- a morphism from `g` to `h` is a pair `(f₀, f₁)` of maps with `f₁ ∘ g = h ∘ f₀`.

Let `E` be its full subcategory on the arrows whose series is the identity of an interface.

**P2.**
1. The assignments `⟨U, U′⟩ ↦ (id_R : ⟨U,U⟩ → ⟨U′,U′⟩)` and `f ↦ (f, f)` form an isomorphism of categories `Interval ≅ E`.
2. Under this isomorphism, `low` and `up` are the domain and codomain functors, and `ι` is `A ↦ id_A`.
3. So `up ⊣ ι ⊣ low` (Thm 4.13) is the restriction to `E` of the adjunctions `cod ⊣ id ⊣ dom`, which hold in every arrow category.

*Proof.*
- **Objects.** `id_R` is a map `⟨U,U⟩ → ⟨U′,U′⟩` exactly when `U ⊆ U′`: between tight types the point condition suffices (Prop 4.3(2)), and `id_R ∘ U = U`. So the objects of `E` on `R` are the intervals on `R` (Prop 4.9(1)).
- **Morphisms.** A morphism from `id_R` to `id_S` in `Tight^→` is a pair `(f₀, f₁)` with `f₁ ∘ id_R = id_S ∘ f₀`, that is, `f₀ = f₁ =: f` as series. Such an `f` is a map at both ends. By Prop 4.9(2), these are exactly the maps of the intervals. Composition and identities agree.
- **Adjunctions.** In any category `C`, take `g : a → b`.
  - A morphism `g → id_c` is a pair `(f₀, f₁)` with `f₁ ∘ g = f₀`. It is determined by `f₁ ∈ C(b, c)`, so `cod ⊣ id`.
  - A morphism `id_c → g` is a pair `(f₀, f₁)` with `f₁ = g ∘ f₀`. It is determined by `f₀ ∈ C(c, a)`, so `id ⊣ dom`.

  Both bijections are natural. `E` contains every `id_A` with `A` tight, and the domain and codomain of an object of `E` are tight. So both adjunctions restrict to `E`. ∎

**Duality.** `A ↦ A^*` reverses arrows, so it exchanges domain and codomain: `low(A^*) = (up A)^*`.

## 5. Which tensor the interval tensor is

**R1.** The interval tensor is not the pointwise tensor of arrows. That tensor would give `⟨U ⊗⁺ V, U′ ⊗⁺ V′⟩`, and in Example 4.22(2), `(U ⊗⁺ V′) ∨ (U′ ⊗⁺ V) ≠ U′ ⊗⁺ V′`.

It is the tensor of two-step filtrations `F₀ = U ⊆ F₁ = U′`, truncated after step 1:

- `(F ⊗ G)₀ = F₀ ⊗⁺ G₀`;
- `(F ⊗ G)₁ = ∨_{i+j ≤ 1} F_i ⊗⁺ G_j = (F₀ ⊗⁺ G₁) ∨ (F₁ ⊗⁺ G₀)`.

The term `F₁ ⊗⁺ G₁` is dropped.

In other words, it is Day convolution over the poset `0 < 1`, for the promonoidal structure `P(i, j; n) = [i + j ≤ n]`, with values in the lattices `C(R)` and the join-preserving `⊗⁺` of L1. The unit is the constant filtration `1 ⊆ 1`.

**Analogy, not used in any proof.** In the Rees picture of filtered modules, two-step filtrations correspond to graded modules over the dual numbers `k[ε]/(ε²)`. Their product keeps the first-order terms (a product rule) and drops `ε²`. The formulas of Section 3 have the same shape:

- the lower end is the degree-0 part, and `low` is strict for `⊗⁺`;
- the upper end is the first-order part, and `up` is only oplax for `⊗⁺`.

## 6. Paper III errata added by this addendum

- constructions.tex:264: `Σ_d 1/d` is a lower bound (C2).
- The currying slip C1 is in the note and the pilot, not in Paper III. Paper III gets currying from its fact on slack types (constructions.tex:301), which cites Hyland and Schalk, Props 4.17 and 5.3.
