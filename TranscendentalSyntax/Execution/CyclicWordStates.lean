import TranscendentalSyntax.Execution.CyclicWordTruncation
import TranscendentalSyntax.Interactions.Renaming

/-!
# Finite ground states of balanced cyclic words

The finite alphabet and height bound enumerate the bounded ground terms.
Edges are existential instances of indexed source rules, not witnesses
counted with substitution multiplicity. The closed paths preserve the
original indexed words exactly.
-/

namespace TranscendentalSyntax
namespace CyclicWord
namespace Truncation

universe u v
variable {ι : Type u} {Symbol : Type v}

/-- A finite enumeration, possibly with repetitions if the alphabet has
repetitions. No decidability of symbol equality is required. -/
def enumerate (alphabet : List Symbol) : Nat → List (Term Symbol)
  | 0 => alphabet.map Term.symbol
  | h + 1 => alphabet.map Term.symbol ++
      (enumerate alphabet h).flatMap fun l => (enumerate alphabet h).map (Term.pair l)

theorem mem_enumerate (alphabet : List Symbol) (h : Nat) (t : Term Symbol) :
    t ∈ enumerate alphabet h ↔ BoundedGround (· ∈ alphabet) h t := by
  induction h generalizing t with
  | zero =>
    constructor
    · intro ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      exact .symbol 0 a ha
    · intro ht
      cases ht with
      | symbol _ a ha => exact List.mem_map.mpr ⟨a, ha, rfl⟩
  | succ h ih =>
    constructor
    · intro ht
      change t ∈ alphabet.map Term.symbol ++
        (enumerate alphabet h).flatMap (fun l => (enumerate alphabet h).map (Term.pair l)) at ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        exact .symbol (h + 1) a ha
      · obtain ⟨l, hl, hr⟩ := List.mem_flatMap.mp ht
        obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
        exact .pair ((ih l).mp hl) ((ih r).mp hr')
    · intro ht
      change t ∈ alphabet.map Term.symbol ++
        (enumerate alphabet h).flatMap (fun l => (enumerate alphabet h).map (Term.pair l))
      cases ht with
      | symbol _ a ha =>
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩))
      | pair hl hr =>
        exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨_, (ih _).mpr hl, List.mem_map.mpr ⟨_, (ih _).mpr hr, rfl⟩⟩))

/-- The state carrier, independent of any chosen enumeration. -/
def State (S : Symbol → Prop) (H : Nat) :=
  {t : Term Symbol // BoundedGround S H t}

/-- An indexed edge exists when one local substitution instantiates
the input and output to the two given ground states. -/
def Step (R : ι → Term Symbol × Term Symbol) (S : Symbol → Prop) (H : Nat)
    (i : ι) (s t : State S H) : Prop :=
  ∃ σ : Nat → Term Symbol, (R i).1.subst σ = s.val ∧ (R i).2.subst σ = t.val

/-- A rooted closed path. The state at j is the input of letter j,
and the state at its cyclic successor is its output. Out-of-range
values of q are irrelevant and are never counted as separate paths. -/
def ClosedPath (R : ι → Term Symbol × Term Symbol) (S : Symbol → Prop)
    (H : Nat) (w : List ι) (q : Nat → State S H) : Prop :=
  ∀ j < w.length, ∀ i : ι, w[j]? = some i →
    Step R S H i (q j) (q ((j + 1) % w.length))

/-- A bounded simultaneous solution provides a closed ground path. -/
theorem path_of_bounded (R : ι → Term Symbol × Term Symbol)
    (S : Symbol → Prop) (H : Nat) (c : Symbol) (hc : S c)
    (w : List ι) (τ : Nat → Nat → Term Symbol) (hs : LocalSolves R w τ)
    (hb : ∀ j i, w[j]? = some i →
      BoundedGround S H ((R i).1.subst (τ j)) ∧
      BoundedGround S H ((R i).2.subst (τ j))) :
    ∃ q, ClosedPath R S H w q := by
  let q : Nat → State S H := fun j =>
    if hj : j < w.length then
      ⟨(R w[j]).1.subst (τ j), (hb j w[j] (List.getElem?_eq_getElem hj)).1⟩
    else ⟨.symbol c, .symbol H c hc⟩
  have hq : ∀ j i, w[j]? = some i → (q j).val = (R i).1.subst (τ j) := by
    intro j i hi
    have hj := (List.getElem?_eq_some_iff.mp hi).1
    have he : w[j] = i :=
      Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hi)
    simp [q, hj, he]
  refine ⟨q, ?_⟩
  intro j hj i hi
  have hk' : (j + 1) % w.length < w.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hj)
  let k := w[(j + 1) % w.length]
  have hk : w[(j + 1) % w.length]? = some k := List.getElem?_eq_getElem hk'
  exact ⟨τ j, (hq j i hi).symm,
    (hs j hj i k hi hk).trans (hq _ k hk).symm⟩

/-- A closed ground path provides simultaneous local substitutions.
Choice is only used to extract one witness from each edge. -/
theorem local_of_path (R : ι → Term Symbol × Term Symbol)
    (S : Symbol → Prop) (H : Nat) (w : List ι) (q : Nat → State S H)
    (hq : ClosedPath R S H w q) :
    ∃ σ, LocalSolves R w σ := by
  classical
  have hex : ∀ j : Nat, ∃ τ : Nat → Term Symbol, ∀ i : ι, w[j]? = some i →
      (R i).1.subst τ = (q j).val ∧
      (R i).2.subst τ = (q ((j + 1) % w.length)).val := by
    intro j
    by_cases hj : j < w.length
    · let i := w[j]
      have hi : w[j]? = some i := List.getElem?_eq_getElem hj
      obtain ⟨τ, h₁, h₂⟩ := hq j hj i hi
      refine ⟨τ, ?_⟩
      intro k hk
      have he : k = i := Option.some.inj (hk.symm.trans hi)
      subst k
      exact ⟨h₁, h₂⟩
    · refine ⟨Term.var, ?_⟩
      intro i hi
      exact False.elim (hj (List.getElem?_eq_some_iff.mp hi).1)
  let σ := fun j => Classical.choose (hex j)
  refine ⟨σ, ?_⟩
  intro j _ i k hi hk
  exact ((Classical.choose_spec (hex j)) i hi).2.trans
    ((Classical.choose_spec (hex ((j + 1) % w.length))) k hk).1.symm

/-- Word-level exactness of the finite-state representation. -/
theorem localSolves_iff_closedPath (R : ι → Term Symbol × Term Symbol)
    (w : List ι) (H : Nat) (f : Symbol → Symbol) (c : Symbol)
    (S : Symbol → Prop) (hc : S c) (hf : ∀ a, S (f a))
    (b : ι → Nat → Nat)
    (hfit : ∀ i, Fits f (b i) H (R i).1 ∧ Fits f (b i) H (R i).2) :
    (∃ σ, LocalSolves R w σ) ↔ ∃ q, ClosedPath R S H w q := by
  constructor
  · intro hs
    obtain ⟨τ, ht, hb⟩ :=
      (localSolves_iff_bounded R w H f c S hc hf b hfit).mp hs
    exact path_of_bounded R S H c hc w τ ht hb
  · rintro ⟨q, hq⟩
    exact local_of_path R S H w q hq

/-- Restrict a closed path to actual word positions. This is the type
of witnesses to be counted, never the unconstrained total Nat maps. -/
def FiniteClosedPath (R : ι → Term Symbol × Term Symbol) (S : Symbol → Prop)
    (H : Nat) (w : List ι) (q : Fin w.length → State S H) : Prop :=
  ∀ (j : Fin w.length) (i : ι), w[j.val]? = some i →
    Step R S H i (q j)
      (q ⟨(j.val + 1) % w.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩)

theorem closedPath_iff_finite (R : ι → Term Symbol × Term Symbol)
    (S : Symbol → Prop) (H : Nat) (c : Symbol) (hc : S c) (w : List ι) :
    (∃ q, ClosedPath R S H w q) ↔ ∃ q, FiniteClosedPath R S H w q := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨fun j => q j.val, fun j i hi => hq j.val j.isLt i hi⟩
  · rintro ⟨q, hq⟩
    by_cases hn : 0 < w.length
    · let Q : Nat → State S H := fun j => q ⟨j % w.length, Nat.mod_lt _ hn⟩
      refine ⟨Q, ?_⟩
      intro j hj i hi
      change Step R S H i (Q j) (Q ((j + 1) % w.length))
      have he : ∀ k (hk : k < w.length), Q k = q ⟨k, hk⟩ := by
        intro k hk
        apply congrArg q
        exact Fin.ext (Nat.mod_eq_of_lt hk)
      rw [he j hj, he _ (Nat.mod_lt _ hn)]
      exact hq ⟨j, hj⟩ i hi
    · refine ⟨fun _ => ⟨.symbol c, .symbol H c hc⟩, ?_⟩
      intro j hj
      exact False.elim (hn (Nat.zero_lt_of_lt hj))

/-- Substitutions agreeing on an instantiated pattern agree on every
variable of that pattern, by injectivity of the term constructors. -/
private theorem agree_of_subst_eq (ρ σ : Nat → Term Symbol) (t : Term Symbol)
    (h : t.subst ρ = t.subst σ) : ∀ x ∈ t.vars, ρ x = σ x := by
  induction t with
  | var y =>
    intro x hx
    have he : x = y := by simpa [Term.vars] using hx
    subst x
    exact h
  | symbol a => simp [Term.vars]
  | pair l r ihl ihr =>
    have he := Term.pair.inj h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ihl he.1 x hx
    · exact ihr he.2 x hx

/-- No fresh output variables: each indexed edge is a partial function
on ground states, even if the pattern repeats variables. -/
theorem step_functional (R : ι → Term Symbol × Term Symbol)
    (S : Symbol → Prop) (H : Nat) (i : ι)
    (hr : ∀ x ∈ (R i).2.vars, x ∈ (R i).1.vars)
    {s t u : State S H} (ht : Step R S H i s t) (hu : Step R S H i s u) :
    t = u := by
  obtain ⟨ρ, hρ, hρ'⟩ := ht
  obtain ⟨σ, hσ, hσ'⟩ := hu
  have ha := agree_of_subst_eq ρ σ (R i).1 (hρ.trans hσ.symm)
  have he : (R i).2.subst ρ = (R i).2.subst σ :=
    Term.subst_congr fun x hx => ha x (hr x hx)
  exact Subtype.ext (hρ'.symm.trans (he.trans hσ'))

/-- Closed paths of a nonempty word in a partial-function graph are
determined by their initial state. -/
theorem finitePath_eq_of_root (R : ι → Term Symbol × Term Symbol)
    (S : Symbol → Prop) (H : Nat) (w : List ι) (hn : 0 < w.length)
    (hr : ∀ i, ∀ x ∈ (R i).2.vars, x ∈ (R i).1.vars)
    {q q' : Fin w.length → State S H}
    (hq : FiniteClosedPath R S H w q) (hq' : FiniteClosedPath R S H w q')
    (hroot : q ⟨0, hn⟩ = q' ⟨0, hn⟩) : q = q' := by
  have he : ∀ n (h : n < w.length), q ⟨n, h⟩ = q' ⟨n, h⟩ := by
    intro n
    induction n with
    | zero => intro _; exact hroot
    | succ n ih =>
      intro hs
      have hp : n < w.length := by omega
      let i := w[n]
      have hi : w[n]? = some i := List.getElem?_eq_getElem hp
      have ha := hq ⟨n, hp⟩ i hi
      have hb := hq' ⟨n, hp⟩ i hi
      have hk : (⟨(n + 1) % w.length, Nat.mod_lt _ hn⟩ : Fin w.length) =
          ⟨n + 1, hs⟩ := Fin.ext (Nat.mod_eq_of_lt hs)
      change Step R S H i (q ⟨n, hp⟩)
        (q ⟨(n + 1) % w.length, Nat.mod_lt _ hn⟩) at ha
      change Step R S H i (q' ⟨n, hp⟩)
        (q' ⟨(n + 1) % w.length, Nat.mod_lt _ hn⟩) at hb
      rw [hk, ih hp] at ha
      rw [hk] at hb
      exact step_functional R S H i (hr i) ha hb
  funext j
  exact he j.val j.isLt

/-- Exact correspondence using only the finite position domain. -/
theorem localSolves_iff_finitePath (R : ι → Term Symbol × Term Symbol)
    (w : List ι) (H : Nat) (f : Symbol → Symbol) (c : Symbol)
    (S : Symbol → Prop) (hc : S c) (hf : ∀ a, S (f a))
    (b : ι → Nat → Nat)
    (hfit : ∀ i, Fits f (b i) H (R i).1 ∧ Fits f (b i) H (R i).2) :
    (∃ σ, LocalSolves R w σ) ↔ ∃ q, FiniteClosedPath R S H w q :=
  (localSolves_iff_closedPath R w H f c S hc hf b hfit).trans
    (closedPath_iff_finite R S H c hc w)

end Truncation
end CyclicWord
end TranscendentalSyntax
