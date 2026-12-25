import TranscendentalSyntax.Width.Scanner.Sizes

/-!
# Nodes, symbols and bits of the scanner

Paper IV, Theorem 3.3(3) (*The scanner*, RES-013): the scanner `σ_D` has
`Θ(D³)` nodes; written with identifiers of a fixed width for its `3D + 9`
symbols, it has `n_D = Θ(D³ log D)` bits; so the rank `2^D` of its residual
is `2^{Θ((n_D / log n_D)^{1/3})}`, which grows faster than every polynomial
in `n_D`.

Exact counts, for every `D`:

* the arguments of the scanner have `16D³ + 76D² + 112D + 42` nodes in all
  (`scannerNodes_eq`), `8D³ + 38D² + 60D + 24` leaves (`scannerLeaves_eq`),
  `24D + 8` occurrences of variables (`scannerHoles_eq`) and
  `8D³ + 38D² + 36D + 16` occurrences of symbols (`scannerSymbolCount_eq`);
* the symbols of the scanner are the `3D + 9` symbols of `scannerSymbols`
  (`scannerSymbols_length`, `scannerSymbols_nodup`, `source_symbols`), and
  all of them occur when `D ≥ 1` (`scannerSymbols_occur`);
* written with identifiers of `w` bits, the scanner has
  `16D³ + 76D² + 116D + 45 + w (8D³ + 38D² + 68D + 30)` bits (`bits_eq`).

The bits follow the size of an instance in Paper IV, Definition 6.1 (*The
problems*): a bit for each node of an argument, written as an explicit tree,
an identifier of `w` bits for each symbol and each variable at a leaf of an
argument, and here also for the symbol of each literal, and a bit for each
weight `1`. The least width that names the `3D + 9` symbols is
`width D = ⌈log₂ (3D + 9)⌉`.

The asymptotic statements are proved in the form of explicit inequalities
between natural numbers, with `Nat.log2` for `log`: `scannerNodes_bounds`,
`bits_bounds` and `bits_log_bounds` (`Θ(D³)` nodes and `Θ(D³ log D)` bits),
`bits_cube_bounds` (`D³ = Θ(n_D / log n_D)`, which is
`D = Θ((n_D / log n_D)^{1/3})` after taking cube roots), and
`bits_pow_lt_two_pow` (`2^D` eventually exceeds every power of `n_D`).
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourceOverlay ResourceInteraction

/-! ## Sums over the flows -/

/-- The four flows of level `i`: down left, up left, down right, up right. -/
def levelFlows (D i : Nat) : List (Flow Sym) := [downL D i,upL D i,downR D i,upR D i]

theorem source_levels (D : Nat) :
    source D = (List.range D).flatMap (levelFlows D) ++ [leaf D,entry D,exit D] := rfl

/-- A sum over flows. -/
def flowSum (g : Flow Sym → Nat) (L : List (Flow Sym)) : Nat := (L.map g).sum

theorem flowSum_append (g : Flow Sym → Nat) (L L' : List (Flow Sym)) :
    flowSum g (L ++ L') = flowSum g L + flowSum g L' := by
  simp only [flowSum,List.map_append,List.sum_append]

theorem flowSum_range_succ (g : Flow Sym → Nat) (D k : Nat) :
    flowSum g ((List.range (k+1)).flatMap (levelFlows D)) =
      flowSum g ((List.range k).flatMap (levelFlows D)) + flowSum g (levelFlows D k) := by
  rw [List.range_succ,List.flatMap_append,flowSum_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- The size of the arguments of a flow. -/
def argumentNodes (f : Flow Sym) : Nat := nodes f.left + nodes f.right

/-- The nodes of the arguments of the scanner, in all. -/
def scannerNodes (D : Nat) : Nat := flowSum argumentNodes (source D)

theorem level_nodes (D i : Nat) (hi : i < D) :
    flowSum argumentNodes (levelFlows D i) + 8*(3*i*i+i) = 8*argumentBound D := by
  have h₁ : nodes (downL D i).left + 3*i*i + i = argumentBound D :=
    nodes_splitSource D i (Nat.le_of_lt hi) .enter
  have h₂ : nodes (downL D i).right + 3*i*i + i = argumentBound D := nodes_leftTarget D i hi .enter
  have h₃ : nodes (upL D i).left + 3*i*i + i = argumentBound D := nodes_leftTarget D i hi .done
  have h₄ : nodes (upL D i).right + 3*i*i + i = argumentBound D :=
    nodes_splitSource D i (Nat.le_of_lt hi) .turn
  have h₅ : nodes (downR D i).left + 3*i*i + i = argumentBound D :=
    nodes_splitSource D i (Nat.le_of_lt hi) .turn
  have h₆ : nodes (downR D i).right + 3*i*i + i = argumentBound D :=
    nodes_rightTarget D i hi .enter
  have h₇ : nodes (upR D i).left + 3*i*i + i = argumentBound D := nodes_rightTarget D i hi .done
  have h₈ : nodes (upR D i).right + 3*i*i + i = argumentBound D :=
    nodes_splitSource D i (Nat.le_of_lt hi) .done
  simp only [flowSum,levelFlows,argumentNodes,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil]
  omega

theorem cube_succ (k : Nat) : (k+1)*(k+1)*(k+1) = k*k*k + 3*(k*k) + 3*k + 1 := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  omega

theorem square_succ (k : Nat) : (k+1)*(k+1) = k*k + 2*k + 1 := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  omega

/-- The levels below `k` sum `8 k ξ - 8 (k³ - k²)`, by
`Σ_{i<k} (3i² + i) = k³ - k²`. -/
theorem levels_nodes (D k : Nat) (hk : k ≤ D) :
    flowSum argumentNodes ((List.range k).flatMap (levelFlows D)) + 8*(k*k*k) =
      8*(k*argumentBound D) + 8*(k*k) := by
  induction k with
  | zero => simp [flowSum]
  | succ k ih =>
    rw [flowSum_range_succ]
    have h := ih (by omega)
    have hl := level_nodes D k (by omega)
    have e₁ := cube_succ k
    have e₂ := square_succ k
    have e₃ : (k+1)*argumentBound D = k*argumentBound D + argumentBound D := by
      rw [Nat.add_mul,Nat.one_mul]
    have e₄ : 3*k*k = 3*(k*k) := Nat.mul_assoc 3 k k
    rw [e₁,e₂,e₃]
    omega

theorem cube_eq_mul (D : Nat) : D^3 = D*D*D := by
  simp [Nat.pow_succ]

theorem square_eq_mul (D : Nat) : D^2 = D*D := by
  simp [Nat.pow_succ]

/-- **The scanner has `16D³ + 76D² + 112D + 42` nodes.** -/
theorem scannerNodes_eq (D : Nat) :
    scannerNodes D = 16*D^3 + 76*D^2 + 112*D + 42 := by
  have h := levels_nodes D D (Nat.le_refl _)
  have h₁ : nodes (leaf D).left = 6*D+7 := nodes_leaf_record D .enter
  have h₂ : nodes (leaf D).right = 6*D+7 := nodes_leaf_record D .done
  have h₃ : nodes (entry D).left = 3*D*D+7*D+7 := nodes_boundary_record D .enter
  have h₄ : nodes (entry D).right = 3*D*D+7*D+7 := nodes_boundary_record D .enter
  have h₅ : nodes (exit D).left = 3*D*D+7*D+7 := nodes_boundary_record D .done
  have h₆ : nodes (exit D).right = 3*D*D+7*D+7 := nodes_boundary_record D .done
  have e : D*argumentBound D = 3*(D*D*D) + 7*(D*D) + 9*D := by
    unfold argumentBound
    simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_assoc]
  have e' : 3*D*D = 3*(D*D) := Nat.mul_assoc 3 D D
  unfold scannerNodes
  rw [source_levels,flowSum_append,cube_eq_mul,square_eq_mul]
  simp only [flowSum,argumentNodes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h ⊢
  omega

/-- **`Θ(D³)` nodes**: for `D ≥ 1`, between `16 D³` and `246 D³`. -/
theorem scannerNodes_bounds (D : Nat) (hD : 1 ≤ D) :
    16*D^3 ≤ scannerNodes D ∧ scannerNodes D ≤ 246*D^3 := by
  rw [scannerNodes_eq,cube_eq_mul,square_eq_mul]
  have h₁ : D*D ≤ D*D*D := Nat.le_mul_of_pos_right _ hD
  have h₂ : D ≤ D*D := Nat.le_mul_of_pos_right _ hD
  have h₃ : 1 ≤ D*D*D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hD hD) hD
    simpa using this
  omega

/-! ## Leaves, variables and symbols -/

/-- The number of leaves of a term: its variables and its symbols, with
multiplicity. -/
def leafCount : T → Nat
  | .var _ => 1
  | .symbol _ => 1
  | .pair a b => leafCount a + leafCount b

/-- The symbols of a term, in order, with multiplicity. -/
def symbolList : T → List Sym
  | .var _ => []
  | .symbol s => [s]
  | .pair a b => symbolList a ++ symbolList b

/-- At least half the nodes of a term are leaves: a term with `n` nodes has
`(n + 1)/2` leaves. -/
theorem nodes_leaves (t : T) : nodes t + 1 = 2*leafCount t := by
  induction t with
  | var => rfl
  | symbol => rfl
  | pair a b iha ihb =>
    simp only [nodes,leafCount]
    omega

theorem leafCount_split (t : T) : leafCount t = holes t + (symbolList t).length := by
  induction t with
  | var => rfl
  | symbol => rfl
  | pair a b iha ihb =>
    simp only [leafCount,holes,symbolList,List.length_append]
    omega

def argumentLeaves (f : Flow Sym) : Nat := leafCount f.left + leafCount f.right
def argumentHoles (f : Flow Sym) : Nat := holes f.left + holes f.right
def argumentSymbols (f : Flow Sym) : Nat := (symbolList f.left).length + (symbolList f.right).length

/-- The leaves of the arguments of the scanner, in all. -/
def scannerLeaves (D : Nat) : Nat := flowSum argumentLeaves (source D)

/-- The occurrences of variables in the arguments of the scanner, in all. -/
def scannerHoles (D : Nat) : Nat := flowSum argumentHoles (source D)

/-- The occurrences of symbols in the arguments of the scanner, in all. -/
def scannerSymbolCount (D : Nat) : Nat := flowSum argumentSymbols (source D)

theorem flowSum_leaves (L : List (Flow Sym)) :
    2*flowSum argumentLeaves L = flowSum argumentNodes L + 2*L.length := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    have h₁ := nodes_leaves f.left
    have h₂ := nodes_leaves f.right
    simp only [flowSum,argumentLeaves,argumentNodes,List.map_cons,List.sum_cons,
      List.length_cons] at ih ⊢
    omega

theorem flowSum_split (L : List (Flow Sym)) :
    flowSum argumentLeaves L = flowSum argumentHoles L + flowSum argumentSymbols L := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    have h₁ := leafCount_split f.left
    have h₂ := leafCount_split f.right
    simp only [flowSum,argumentLeaves,argumentHoles,argumentSymbols,List.map_cons,
      List.sum_cons] at ih ⊢
    omega

/-- The arguments of the scanner have `8D³ + 38D² + 60D + 24` leaves. -/
theorem scannerLeaves_eq (D : Nat) :
    scannerLeaves D = 8*D^3 + 38*D^2 + 60*D + 24 := by
  have h := flowSum_leaves (source D)
  have hn := scannerNodes_eq D
  have hl := source_length D
  unfold scannerLeaves
  unfold scannerNodes at hn
  omega

theorem flowSum_holes (D : Nat) (f : Flow Sym) (hf : f ∈ source D) :
    argumentHoles f = 2*flowRank f := by
  have h := source_ranks D f hf
  unfold argumentHoles
  omega

theorem levels_holes (D k : Nat) :
    flowSum argumentHoles ((List.range k).flatMap (levelFlows D)) = 24*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [flowSum_range_succ,ih]
    simp only [flowSum,levelFlows,argumentHoles,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,downL,upL,downR,upR,splitSource,leftTarget,rightTarget,frameL,frameR,
      holes_record,holes_pad,holes]
    omega

/-- The arguments of the scanner have `24D + 8` occurrences of variables. -/
theorem scannerHoles_eq (D : Nat) : scannerHoles D = 24*D + 8 := by
  unfold scannerHoles
  rw [source_levels,flowSum_append,levels_holes]
  simp only [flowSum,argumentHoles,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    leaf,entry,exit,holes_record,holes]
  omega

/-- **`Θ(D³)` of the nodes are occurrences of symbols**: the arguments of
the scanner have `8D³ + 38D² + 36D + 16` occurrences of symbols. -/
theorem scannerSymbolCount_eq (D : Nat) :
    scannerSymbolCount D = 8*D^3 + 38*D^2 + 36*D + 16 := by
  have h := flowSum_split (source D)
  have hl := scannerLeaves_eq D
  have hh := scannerHoles_eq D
  unfold scannerLeaves at hl
  unfold scannerHoles at hh
  unfold scannerSymbolCount
  omega

/-! ## The `3D + 9` symbols -/

/-- The symbols of a flow: those of its two literals and of its two
arguments. -/
def flowSymbols (f : Flow Sym) : List Sym :=
  f.input :: f.output :: (symbolList f.left ++ symbolList f.right)

/-- The `3D + 9` symbols of the scanner: the phase symbols `enter_i` and
`done_i` for each level `i ≤ D` and `turn_i` for each `i < D`, the public
symbols `a` and `b`, the hidden symbol (`p` here, `e` in Paper IV), and
`pad`, `left`, `right` and `stop`. -/
def scannerSymbols (D : Nat) : List Sym :=
  (List.range (D+1)).map (.tag .enter) ++ (List.range (D+1)).map (.tag .done) ++
    (List.range D).map (.tag .turn) ++ [.a,.b,.p,.pad,.left,.right,.stop]

/-- Which symbols are symbols of the scanner `σ_D`. -/
def ScannerSymbol (D : Nat) : Sym → Prop
  | .tag .enter i => i ≤ D
  | .tag .done i => i ≤ D
  | .tag .turn i => i < D
  | .p' => False
  | _ => True

theorem mem_scannerSymbols (D : Nat) (s : Sym) : s ∈ scannerSymbols D ↔ ScannerSymbol D s := by
  cases s with
  | tag q i =>
    cases q <;> simp [scannerSymbols,ScannerSymbol] <;> omega
  | _ => simp [scannerSymbols,ScannerSymbol]

/-- There are `3D + 9` of them. -/
theorem scannerSymbols_length (D : Nat) : (scannerSymbols D).length = 3*D+9 := by
  simp only [scannerSymbols,List.length_append,List.length_map,List.length_range,
    List.length_cons,List.length_nil]
  omega

theorem nodup_map_tag (q : Phase) (n : Nat) : ((List.range n).map (Sym.tag q)).Nodup := by
  change List.Pairwise _ _
  rw [List.pairwise_map]
  exact List.nodup_range.imp fun h e => h (Sym.tag.inj e).2

/-- They are distinct. -/
theorem scannerSymbols_nodup (D : Nat) : (scannerSymbols D).Nodup := by
  unfold scannerSymbols
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨nodup_map_tag _ _,nodup_map_tag _ _,?_⟩,nodup_map_tag _ _,?_⟩,by decide,?_⟩
  · intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_,_,rfl⟩ := hx
    obtain ⟨_,_,rfl⟩ := hy
    simp
  · intro x hx y hy
    simp only [List.mem_append,List.mem_map] at hx hy
    obtain ⟨_,_,rfl⟩ := hy
    rcases hx with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp
  · intro x hx y hy
    simp only [List.mem_append,List.mem_map] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hx with (⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) | ⟨_,_,rfl⟩ <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem symbolList_pad (n : Nat) (t : T) (s : Sym) :
    s ∈ symbolList (padN n t) ↔ (s = .pad ∧ 0 < n) ∨ s ∈ symbolList t := by
  induction n with
  | zero => simp [padN]
  | succ n ih =>
    simp only [padN,symbolList,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (h | ⟨h,_⟩ | h)
      · exact Or.inl ⟨h,Nat.succ_pos _⟩
      · exact Or.inl ⟨h,Nat.succ_pos _⟩
      · exact Or.inr h
    · rintro (⟨h,_⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem symbolList_record (D i : Nat) (q : Phase) (F C : T) (s : Sym) :
    s ∈ symbolList (record D i q F C) ↔
      s = .tag q i ∨ s = .pad ∨ s ∈ symbolList F ∨ s ∈ symbolList C := by
  simp only [record,ballast,symbolList,List.mem_append,List.mem_singleton,symbolList_pad]
  constructor
  · rintro (h | ((⟨h,_⟩ | h) | (⟨h,_⟩ | h) | (⟨h,_⟩ | h)))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem symbolList_frameL (i : Nat) (Y Z : T) (s : Sym) :
    s ∈ symbolList (frameL i Y Z) ↔
      s = .left ∨ s ∈ symbolList Z ∨ s = .pad ∨ s ∈ symbolList Y := by
  simp only [frameL,symbolList,List.mem_append,List.mem_singleton,symbolList_pad]
  constructor
  · rintro (h | h | ⟨h,_⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h,Nat.succ_pos _⟩))
    · exact Or.inr (Or.inr (Or.inr h))

theorem symbolList_frameR (i : Nat) (X Z : T) (s : Sym) :
    s ∈ symbolList (frameR i X Z) ↔
      s = .right ∨ s ∈ symbolList Z ∨ s = .pad ∨ s ∈ symbolList X := by
  simp only [frameR,symbolList,List.mem_append,List.mem_singleton,symbolList_pad]
  constructor
  · rintro (h | h | ⟨h,_⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h,Nat.succ_pos _⟩))
    · exact Or.inr (Or.inr (Or.inr h))

theorem forall_symbolList_var {P : Sym → Prop} (x : Nat) : ∀ s ∈ symbolList (.var x), P s := by
  intro s hs
  simp [symbolList] at hs

theorem forall_symbolList_symbol {P : Sym → Prop} {c : Sym} (hc : P c) :
    ∀ s ∈ symbolList (.symbol c), P s := by
  intro s hs
  simp only [symbolList,List.mem_singleton] at hs
  subst hs
  exact hc

theorem forall_symbolList_pair {P : Sym → Prop} {t t' : T} (ht : ∀ s ∈ symbolList t, P s)
    (ht' : ∀ s ∈ symbolList t', P s) : ∀ s ∈ symbolList (.pair t t'), P s := by
  intro s hs
  simp only [symbolList,List.mem_append] at hs
  rcases hs with hs | hs
  · exact ht s hs
  · exact ht' s hs

theorem forall_symbolList_pad {P : Sym → Prop} (hp : P .pad) {t : T}
    (ht : ∀ s ∈ symbolList t, P s) (n : Nat) : ∀ s ∈ symbolList (padN n t), P s := by
  induction n with
  | zero => exact ht
  | succ n ih => exact forall_symbolList_pair (forall_symbolList_symbol hp) ih

theorem forall_symbolList_record {P : Sym → Prop} {D i : Nat} {q : Phase} {F C : T}
    (hq : P (.tag q i)) (hp : P .pad) (hF : ∀ s ∈ symbolList F, P s)
    (hC : ∀ s ∈ symbolList C, P s) : ∀ s ∈ symbolList (record D i q F C), P s :=
  forall_symbolList_pair (forall_symbolList_symbol hq)
    (forall_symbolList_pair (forall_symbolList_pad hp (forall_symbolList_symbol hp) _)
      (forall_symbolList_pair (forall_symbolList_pad hp hF _) (forall_symbolList_pad hp hC _)))

theorem forall_flowSymbols {P : Sym → Prop} {f : Flow Sym} (hi : P f.input) (ho : P f.output)
    (hl : ∀ s ∈ symbolList f.left, P s) (hr : ∀ s ∈ symbolList f.right, P s) :
    ∀ s ∈ flowSymbols f, P s := by
  intro s hs
  simp only [flowSymbols,List.mem_cons,List.mem_append] at hs
  rcases hs with rfl | rfl | hs | hs
  · exact hi
  · exact ho
  · exact hl s hs
  · exact hr s hs

/-- **Every symbol of the scanner is one of the `3D + 9` symbols.** -/
theorem source_symbols (D : Nat) (f : Flow Sym) (hf : f ∈ source D) (s : Sym)
    (hs : s ∈ flowSymbols f) : s ∈ scannerSymbols D := by
  rw [mem_scannerSymbols]
  revert s
  have hpad : ScannerSymbol D .pad := trivial
  have hpair : ∀ s ∈ symbolList (.pair (.var 0) (.var 1) : T), ScannerSymbol D s :=
    forall_symbolList_pair (forall_symbolList_var 0) (forall_symbolList_var 1)
  rw [source,List.mem_append] at hf
  rcases hf with hf | hf
  · obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
    have hi' := List.mem_range.mp hi
    have he : ScannerSymbol D (.tag .enter i) := Nat.le_of_lt hi'
    have he' : ScannerSymbol D (.tag .enter (i+1)) := hi'
    have ht : ScannerSymbol D (.tag .turn i) := hi'
    have hd : ScannerSymbol D (.tag .done i) := Nat.le_of_lt hi'
    have hd' : ScannerSymbol D (.tag .done (i+1)) := hi'
    have hL : ∀ s ∈ symbolList (frameL i (.var 1) (.var 2)), ScannerSymbol D s :=
      forall_symbolList_pair (forall_symbolList_symbol trivial)
        (forall_symbolList_pair (forall_symbolList_var 2)
          (forall_symbolList_pad hpad (forall_symbolList_var 1) _))
    have hR : ∀ s ∈ symbolList (frameR i (.var 0) (.var 2)), ScannerSymbol D s :=
      forall_symbolList_pair (forall_symbolList_symbol trivial)
        (forall_symbolList_pair (forall_symbolList_var 2)
          (forall_symbolList_pad hpad (forall_symbolList_var 0) _))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact forall_flowSymbols trivial trivial
        (forall_symbolList_record he hpad hpair (forall_symbolList_var 2))
        (forall_symbolList_record he' hpad (forall_symbolList_var 0) hL)
    · exact forall_flowSymbols trivial trivial
        (forall_symbolList_record hd' hpad (forall_symbolList_var 0) hL)
        (forall_symbolList_record ht hpad hpair (forall_symbolList_var 2))
    · exact forall_flowSymbols trivial trivial
        (forall_symbolList_record ht hpad hpair (forall_symbolList_var 2))
        (forall_symbolList_record he' hpad (forall_symbolList_var 1) hR)
    · exact forall_flowSymbols trivial trivial
        (forall_symbolList_record hd' hpad (forall_symbolList_var 1) hR)
        (forall_symbolList_record hd hpad hpair (forall_symbolList_var 2))
  · have he : ScannerSymbol D (.tag .enter D) := Nat.le_refl D
    have hd : ScannerSymbol D (.tag .done D) := Nat.le_refl D
    have he₀ : ScannerSymbol D (.tag .enter 0) := Nat.zero_le D
    have hd₀ : ScannerSymbol D (.tag .done 0) := Nat.zero_le D
    have hstop : ∀ s ∈ symbolList (.symbol .stop : T), ScannerSymbol D s :=
      forall_symbolList_symbol trivial
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact forall_flowSymbols trivial trivial
        (forall_symbolList_record he hpad (forall_symbolList_var 0) (forall_symbolList_var 1))
        (forall_symbolList_record hd hpad (forall_symbolList_var 0) (forall_symbolList_var 1))
    · exact forall_flowSymbols trivial trivial
        (forall_symbolList_record he₀ hpad (forall_symbolList_var 0) hstop)
        (forall_symbolList_record he₀ hpad (forall_symbolList_var 0) hstop)
    · exact forall_flowSymbols trivial trivial
        (forall_symbolList_record hd₀ hpad (forall_symbolList_var 0) hstop)
        (forall_symbolList_record hd₀ hpad (forall_symbolList_var 0) hstop)

/-- **All `3D + 9` symbols occur when `D ≥ 1`.** -/
theorem scannerSymbols_occur (D : Nat) (hD : 1 ≤ D) (s : Sym) (hs : s ∈ scannerSymbols D) :
    ∃ f ∈ source D, s ∈ flowSymbols f := by
  rw [mem_scannerSymbols] at hs
  have hdown : ∀ i, i < D → downL D i ∈ source D ∧ upL D i ∈ source D ∧
      downR D i ∈ source D ∧ upR D i ∈ source D := by
    intro i hi
    simp only [source,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_cons,
      List.not_mem_nil,or_false]
    exact ⟨Or.inl ⟨i,hi,Or.inl rfl⟩,Or.inl ⟨i,hi,Or.inr (Or.inl rfl)⟩,
      Or.inl ⟨i,hi,Or.inr (Or.inr (Or.inl rfl))⟩,Or.inl ⟨i,hi,Or.inr (Or.inr (Or.inr rfl))⟩⟩
  have hleaf : leaf D ∈ source D := by simp [source]
  have hentry : entry D ∈ source D := by simp [source]
  have hexit : exit D ∈ source D := by simp [source]
  have h0 := hdown 0 hD
  cases s with
  | tag q i =>
    cases q with
    | enter =>
      change i ≤ D at hs
      rcases Nat.lt_or_ge i D with hi | hi
      · exact ⟨downL D i,(hdown i hi).1,by
          simp [flowSymbols,downL,splitSource,symbolList_record]⟩
      · have he : i = D := by omega
        subst i
        exact ⟨leaf D,hleaf,by simp [flowSymbols,leaf,symbolList_record]⟩
    | turn =>
      change i < D at hs
      exact ⟨upL D i,(hdown i hs).2.1,by
        simp [flowSymbols,upL,splitSource,symbolList_record]⟩
    | done =>
      change i ≤ D at hs
      rcases Nat.lt_or_ge i D with hi | hi
      · exact ⟨upR D i,(hdown i hi).2.2.2,by
          simp [flowSymbols,upR,splitSource,symbolList_record]⟩
      · have he : i = D := by omega
        subst i
        exact ⟨leaf D,hleaf,by simp [flowSymbols,leaf,symbolList_record]⟩
  | pad => exact ⟨leaf D,hleaf,by simp [flowSymbols,leaf,symbolList_record]⟩
  | left => exact ⟨downL D 0,h0.1,by
      simp [flowSymbols,downL,leftTarget,symbolList_record,symbolList_frameL]⟩
  | right => exact ⟨downR D 0,h0.2.2.1,by
      simp [flowSymbols,downR,rightTarget,symbolList_record,symbolList_frameR]⟩
  | stop => exact ⟨entry D,hentry,by simp [flowSymbols,entry,symbolList_record,symbolList]⟩
  | a => exact ⟨entry D,hentry,by simp [flowSymbols,entry]⟩
  | p => exact ⟨leaf D,hleaf,by simp [flowSymbols,leaf]⟩
  | p' => simp [ScannerSymbol] at hs
  | b => exact ⟨exit D,hexit,by simp [flowSymbols,exit]⟩

/-! ## Bits -/

/-- The bits of the scanner written with identifiers of `w` bits: a bit for
each node of an argument, an identifier for each leaf of an argument and for
the symbol of each literal, and a bit for each weight `1`. -/
def bits (D w : Nat) : Nat :=
  scannerNodes D + w*(scannerLeaves D + 2*(source D).length) + (source D).length

/-- **The bits, exactly.** -/
theorem bits_eq (D w : Nat) :
    bits D w = 16*D^3 + 76*D^2 + 116*D + 45 + w*(8*D^3 + 38*D^2 + 68*D + 30) := by
  unfold bits
  rw [scannerNodes_eq,scannerLeaves_eq,source_length]
  have e : 8*D^3 + 38*D^2 + 60*D + 24 + 2*(4*D+3) = 8*D^3 + 38*D^2 + 68*D + 30 := by omega
  rw [e]
  omega

/-- The least width of identifiers that names the `3D + 9` symbols:
`⌈log₂ (3D + 9)⌉`. -/
def width (D : Nat) : Nat := Nat.log2 (3*D+8) + 1

theorem width_spec (D : Nat) : 3*D+9 ≤ 2^width D := Nat.lt_log2_self

theorem width_least (D w : Nat) (h : 3*D+9 ≤ 2^w) : width D ≤ w := by
  have := (Nat.log2_lt (n := 3*D+8) (k := w) (by omega)).mpr (by omega)
  unfold width
  omega

theorem log2_lt_width (D w : Nat) (hD : 1 ≤ D) (h : 3*D+9 ≤ 2^w) : Nat.log2 D < w :=
  (Nat.log2_lt (by omega)).mpr (by omega)

theorem width_le_log2 (D : Nat) (hD : 1 ≤ D) : width D ≤ Nat.log2 D + 5 := by
  apply width_least
  have h := Nat.lt_log2_self (n := D)
  rw [Nat.pow_succ] at h
  rw [show Nat.log2 D + 5 = Nat.log2 D + 1 + 4 by omega,Nat.pow_add,Nat.pow_succ]
  simp only [Nat.pow_succ,Nat.pow_zero] at h ⊢
  omega

theorem expand_bits (D w : Nat) :
    bits D w = 16*(D*D*D) + 76*(D*D) + 116*D + 45 +
      (8*(w*(D*D*D)) + 38*(w*(D*D)) + 68*(w*D) + 30*w) := by
  rw [bits_eq,cube_eq_mul,square_eq_mul,Nat.mul_add w,Nat.mul_add w,Nat.mul_add w,
    Nat.mul_left_comm w 8,Nat.mul_left_comm w 38,Nat.mul_left_comm w 68,Nat.mul_comm w 30]

/-- **`Θ(D³ w)` bits with identifiers of `w` bits**: for `D ≥ 1` and
`w ≥ 1`, between `8 w D³` and `397 w D³`. -/
theorem bits_bounds (D w : Nat) (hD : 1 ≤ D) (hw : 1 ≤ w) :
    8*w*D^3 ≤ bits D w ∧ bits D w ≤ 397*w*D^3 := by
  rw [expand_bits,cube_eq_mul]
  have h₁ : D*D ≤ D*D*D := Nat.le_mul_of_pos_right _ hD
  have h₂ : D ≤ D*D := Nat.le_mul_of_pos_right _ hD
  have h₃ : 1 ≤ D*D*D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hD hD) hD
    simpa using this
  have h₄ : w*(D*D) ≤ w*(D*D*D) := Nat.mul_le_mul_left _ h₁
  have h₅ : w*D ≤ w*(D*D*D) := Nat.mul_le_mul_left _ (Nat.le_trans h₂ h₁)
  have h₆ : w ≤ w*(D*D*D) := Nat.le_mul_of_pos_right _ h₃
  have h₇ : D*D*D ≤ w*(D*D*D) := Nat.le_mul_of_pos_left _ hw
  have e₁ : 8*w*(D*D*D) = 8*(w*(D*D*D)) := Nat.mul_assoc 8 w _
  have e₂ : 397*w*(D*D*D) = 397*(w*(D*D*D)) := Nat.mul_assoc 397 w _
  omega

theorem one_le_log2 (D : Nat) (hD : 2 ≤ D) : 1 ≤ Nat.log2 D := by
  apply Nat.le_of_not_lt
  intro h
  have := (Nat.log2_lt (n := D) (k := 1) (by omega)).mp h
  simp only [Nat.pow_one] at this
  omega

/-- **`n_D = Θ(D³ log D)`** (Paper IV, Theorem 3.3(3)): with identifiers of
any width that names the `3D + 9` symbols, the scanner has at least
`D³ log₂ D` bits; with the least such width, at most `2382 D³ log₂ D`
bits, for `D ≥ 2`. -/
theorem bits_log_bounds (D : Nat) (hD : 2 ≤ D) :
    (∀ w, 3*D+9 ≤ 2^w → D^3*Nat.log2 D ≤ bits D w) ∧
      bits D (width D) ≤ 2382*D^3*Nat.log2 D := by
  have hl := one_le_log2 D hD
  constructor
  · intro w hw
    have hlw := log2_lt_width D w (by omega) hw
    have hb := (bits_bounds D w (by omega) (by omega)).1
    calc D^3*Nat.log2 D ≤ D^3*w := Nat.mul_le_mul_left _ (Nat.le_of_lt hlw)
      _ ≤ 8*w*D^3 := by
          rw [Nat.mul_comm (D^3) w,Nat.mul_assoc 8]
          exact Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ bits D w := hb
  · have hw := width_le_log2 D (by omega)
    have hb := (bits_bounds D (width D) (by omega) (by unfold width; omega)).2
    have h6 : width D ≤ 6*Nat.log2 D := by omega
    have h₁ : width D*D^3 ≤ 6*(Nat.log2 D*D^3) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ h6
    have e₁ : 397*width D*D^3 = 397*(width D*D^3) := Nat.mul_assoc _ _ _
    have e₂ : 2382*D^3*Nat.log2 D = 2382*(Nat.log2 D*D^3) := by
      rw [Nat.mul_assoc,Nat.mul_comm (D^3)]
    omega

/-- **`D³ = Θ(n_D / log n_D)`** (Paper IV, Theorem 3.3(3)): for `D ≥ 2`,
`D³ log₂ n_D ≤ 20 n_D` and `3 n_D ≤ 2382 D³ log₂ n_D`, where `n_D` is the
number of bits of the scanner with the least width of identifiers for its
symbols. Taking cube roots, `D = Θ((n_D / log n_D)^{1/3})`, so the rank
`2^D` of the residual is `2^{Θ((n_D / log n_D)^{1/3})}`. -/
theorem bits_cube_bounds (D : Nat) (hD : 2 ≤ D) :
    D^3*Nat.log2 (bits D (width D)) ≤ 20*bits D (width D) ∧
      3*bits D (width D) ≤ 2382*D^3*Nat.log2 (bits D (width D)) := by
  obtain ⟨hlow,hup⟩ := bits_log_bounds D hD
  have hlo := hlow (width D) (width_spec D)
  have hl := one_le_log2 D hD
  have hw1 : 1 ≤ width D := by unfold width; omega
  have hX : D^3 ≤ bits D (width D) := by
    have hb := (bits_bounds D (width D) (by omega) hw1).1
    have : D^3 ≤ 8*width D*D^3 := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hw1)
    omega
  have hn0 : bits D (width D) ≠ 0 := by
    have : 1 ≤ D^3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hM₁ : 3*Nat.log2 D ≤ Nat.log2 (bits D (width D)) := by
    apply Nat.le_of_not_lt
    intro h
    have h₁ := (Nat.log2_lt hn0).mp h
    have h₂ : (2^Nat.log2 D)^3 ≤ D^3 := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) 3
    rw [← Nat.pow_mul,Nat.mul_comm (Nat.log2 D) 3] at h₂
    omega
  have hM₂ : Nat.log2 (bits D (width D)) ≤ 20*Nat.log2 D := by
    have hD4 : D^4 < 2^(4*(Nat.log2 D+1)) := by
      have := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := D)) (show 4 ≠ 0 by decide)
      rwa [← Nat.pow_mul,Nat.mul_comm (Nat.log2 D+1) 4] at this
    have h₁ : 2382*D^3*Nat.log2 D ≤ 2382*D^4 := by
      rw [Nat.mul_assoc,show D^4 = D^3*D from Nat.pow_succ D 3]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.log2_le_self D))
    have h₂ : bits D (width D) < 2^(4*(Nat.log2 D+1)+12) := by
      rw [Nat.pow_add,show (2:Nat)^12 = 4096 from rfl]
      omega
    have h₃ := (Nat.log2_lt hn0).mpr h₂
    omega
  constructor
  · calc D^3*Nat.log2 (bits D (width D)) ≤ D^3*(20*Nat.log2 D) := Nat.mul_le_mul_left _ hM₂
      _ = 20*(D^3*Nat.log2 D) := Nat.mul_left_comm _ _ _
      _ ≤ 20*bits D (width D) := Nat.mul_le_mul_left _ hlo
  · calc 3*bits D (width D) ≤ 3*(2382*D^3*Nat.log2 D) := Nat.mul_le_mul_left _ hup
      _ = 2382*D^3*(3*Nat.log2 D) := Nat.mul_left_comm _ _ _
      _ ≤ 2382*D^3*Nat.log2 (bits D (width D)) := Nat.mul_le_mul_left _ hM₁

/-! ## Growth -/

/-- The step of `pow_lt_two_pow_eventually`: with `q = 2(m + 1)`, `c ≥ 1`
and `j ≥ c q + 1`, `c (q (j + 1))^m ≤ 2^j (2^j)^m (2^j)^m < 2^{q j}`. -/
theorem pow_bound_step (m c q j : Nat) (hq : q = 2*(m+1)) (hc : 1 ≤ c) (hj : c*q+1 ≤ j) :
    c*(q*(j+1))^m < 2^(q*j) := by
  have hcq : c ≤ c*q := Nat.le_mul_of_pos_right _ (by omega)
  have hqq : q ≤ c*q := Nat.le_mul_of_pos_left _ hc
  have h2j : j < 2^j := Nat.lt_two_pow_self
  have hc' : c ≤ 2^j := by omega
  have hq' : q ≤ 2^j := by omega
  have hj' : j+1 ≤ 2^j := h2j
  have h₁ : c*(q*(j+1))^m ≤ 2^j*((2^j)^m*(2^j)^m) := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul hc' (Nat.mul_le_mul (Nat.pow_le_pow_left hq' _)
      (Nat.pow_le_pow_left hj' _))
  have h₂ : 2^j*((2^j)^m*(2^j)^m) = 2^(j + (j*m + j*m)) := by
    rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
  have h₃ : j + (j*m + j*m) < q*j := by
    have e : q*j = 2*(j*m) + 2*j := by
      rw [hq]
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_comm,Nat.mul_assoc,
        Nat.mul_left_comm]
    omega
  have h₄ : 2^(j + (j*m + j*m)) < 2^(q*j) := Nat.pow_lt_pow_right (by decide) h₃
  omega

/-- Every polynomial is eventually below `2^n`: for all `m` and `c` there is
an `N` with `c n^m < 2^n` for every `n ≥ N`. -/
theorem pow_lt_two_pow_eventually (m c : Nat) : ∃ N, ∀ n, N ≤ n → c*n^m < 2^n := by
  refine ⟨2*(m+1)*(c*(2*(m+1))+1),fun n hn => ?_⟩
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    rw [Nat.zero_mul]
    exact Nat.two_pow_pos n
  obtain ⟨q,hq⟩ : ∃ q, q = 2*(m+1) := ⟨_,rfl⟩
  rw [← hq] at hn
  have hq0 : 0 < q := by omega
  obtain ⟨j,hj⟩ : ∃ j, j = n / q := ⟨_,rfl⟩
  have hdm : q*j + n % q = n := by rw [hj]; exact Nat.div_add_mod n q
  have hr : n % q < q := Nat.mod_lt n hq0
  have hnj : n < q*(j+1) := by
    rw [Nat.mul_succ]
    omega
  have hqj : q*j ≤ n := by omega
  have hjc : c*q+1 ≤ j := by
    rw [hj]
    exact (Nat.le_div_iff_mul_le hq0).mpr (by rw [Nat.mul_comm]; exact hn)
  have h₁ : c*n^m ≤ c*(q*(j+1))^m :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_of_lt hnj) m)
  have h₂ := pow_bound_step m c q j hq hc hjc
  have h₃ : 2^(q*j) ≤ 2^n := Nat.pow_le_pow_right (by decide) hqj
  omega

/-- **The rank `2^D` eventually exceeds every power of `n_D`** (Paper IV,
Theorem 3.3(3)): for every `k` there is an `N` with `n_D^k < 2^D` for every
`D ≥ N`, where `n_D` is the number of bits of the scanner with the least
width of identifiers for its symbols. -/
theorem bits_pow_lt_two_pow (k : Nat) :
    ∃ N, ∀ D, N ≤ D → (bits D (width D))^k < 2^D := by
  obtain ⟨N,hN⟩ := pow_lt_two_pow_eventually (4*k) (397^k)
  refine ⟨N+5,fun D hD => ?_⟩
  have hwD : width D ≤ D := by
    apply width_least
    have h5 : 32 ≤ 2^D := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 5 ≤ D by omega)
      simpa using this
    have : 3*D+9 ≤ 2^D := by
      -- `2^D ≥ 32` and `2^D ≥ 8 D`, as `2^D = 2^5 2^(D-5) ≥ 32 (D - 4)`.
      have hd := Nat.lt_two_pow_self (n := D-5)
      have : 2^D = 32*2^(D-5) := by
        rw [show D = 5+(D-5) by omega,Nat.pow_add]
        simp
      omega
    exact this
  have hb := (bits_bounds D (width D) (by omega) (by unfold width; omega)).2
  have h₁ : bits D (width D) ≤ 397*D^4 := by
    calc bits D (width D) ≤ 397*width D*D^3 := hb
      _ ≤ 397*D*D^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwD)
      _ = 397*D^4 := by rw [Nat.mul_assoc,show D^4 = D*D^3 by simp [Nat.pow_succ]; ac_rfl]
  have h₂ : (bits D (width D))^k ≤ 397^k*D^(4*k) := by
    calc (bits D (width D))^k ≤ (397*D^4)^k := Nat.pow_le_pow_left h₁ _
      _ = 397^k*D^(4*k) := by rw [Nat.mul_pow,← Nat.pow_mul]
  exact Nat.lt_of_le_of_lt h₂ (hN D (by omega))

/-- **Theorem 3.3(3) of Paper IV** (*The scanner*, RES-013), with `Nat.log2`
for `log` and explicit constants for `Θ`. The scanner has `Θ(D³)` nodes. Its
symbols are the `3D + 9` symbols of `scannerSymbols`, all of which occur
when `D ≥ 1`. Written with identifiers of the least width that names them,
it has `n_D = Θ(D³ log D)` bits, and `D³ = Θ(n_D / log n_D)`; and the rank
`2^D` of its residual eventually exceeds every power of `n_D`. The exact
counts are `scannerNodes_eq` and `bits_eq`. -/
theorem scanner_size :
    (∀ D, 1 ≤ D → 16*D^3 ≤ scannerNodes D ∧ scannerNodes D ≤ 246*D^3) ∧
    (∀ D, (scannerSymbols D).length = 3*D+9 ∧ (scannerSymbols D).Nodup ∧
      (∀ f ∈ source D, ∀ s ∈ flowSymbols f, s ∈ scannerSymbols D) ∧
      (1 ≤ D → ∀ s ∈ scannerSymbols D, ∃ f ∈ source D, s ∈ flowSymbols f)) ∧
    (∀ D, 2 ≤ D → D^3*Nat.log2 D ≤ bits D (width D) ∧
      bits D (width D) ≤ 2382*D^3*Nat.log2 D) ∧
    (∀ D, 2 ≤ D → D^3*Nat.log2 (bits D (width D)) ≤ 20*bits D (width D) ∧
      3*bits D (width D) ≤ 2382*D^3*Nat.log2 (bits D (width D))) ∧
    (∀ k, ∃ N, ∀ D, N ≤ D → (bits D (width D))^k < 2^D) :=
  ⟨scannerNodes_bounds,
    fun D => ⟨scannerSymbols_length D,scannerSymbols_nodup D,source_symbols D,
      scannerSymbols_occur D⟩,
    fun D hD => ⟨(bits_log_bounds D hD).1 _ (width_spec D),(bits_log_bounds D hD).2⟩,
    bits_cube_bounds,bits_pow_lt_two_pow⟩

end ResourceScanner
end TranscendentalSyntax
