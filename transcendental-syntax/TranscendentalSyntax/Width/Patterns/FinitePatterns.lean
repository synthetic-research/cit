import TranscendentalSyntax.Ground.Basis
import TranscendentalSyntax.Width.Patterns.Alphabet
import TranscendentalSyntax.Width.BinaryClauses.Size

/-!
# Finite names for bounded patterns

Normalize variables jointly, using their first occurrence in the
entire term. This preserves repetitions and sharing; no bound on
the original variable names is needed.
-/
namespace TranscendentalSyntax
namespace ResourceAlphabet

open GroundBasis ResourceOverlay ResourceInteraction ProtectedFork
universe v
variable {Symbol : Type v}

def code (L : List Nat) (x : Nat) : Nat :=
  match L with
  | [] => 0
  | a::as => if x = a then 0 else 1 + code as x

theorem code_bound (L : List Nat) (x : Nat) (hx : x ∈ L) : code L x < L.length := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    unfold code
    by_cases he : x = a
    · simp [he]
    · have ht := (List.mem_cons.mp hx).resolve_left he
      rw [ite_eq_right he]
      simp only [List.length_cons]
      have h := ih ht
      omega

theorem code_lookup (L : List Nat) (x : Nat) (hx : x ∈ L) :
    L[code L x]? = some x := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    by_cases he : x = a
    · subst x
      simp [code]
    · have ht := (List.mem_cons.mp hx).resolve_left he
      have hh := ih ht
      rw [code,ite_eq_right he,Nat.add_comm 1]
      exact hh

theorem rename_inverse_on (L : List Nat) (t : Term Symbol)
    (h : ∀ x ∈ occurrences t, x ∈ L) :
    (t.rename (code L)).rename (fun n => (L[n]?).getD 0) = t := by
  induction t with
  | var x =>
    change Term.var ((L[code L x]?).getD 0) = Term.var x
    rw [code_lookup L x (h x (by simp [occurrences]))]
    rfl
  | symbol a => rfl
  | pair a b ih₁ ih₂ =>
    change Term.pair ((a.rename (code L)).rename _) ((b.rename (code L)).rename _) = _
    rw [ih₁ (fun x hx => h x (List.mem_append_left _ hx)),
      ih₂ (fun x hx => h x (List.mem_append_right _ hx))]

theorem symbols_rename (f : Nat → Nat) (t : Term Symbol) :
    symbols (t.rename f) = symbols t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ =>
    change symbols (a.rename f) ++ symbols (b.rename f) = symbols a ++ symbols b
    rw [ih₁,ih₂]

theorem occurrences_length (t : Term Symbol) : (occurrences t).length = holes t := by
  induction t with
  | var _ => rfl
  | symbol _ => rfl
  | pair a b ih₁ ih₂ => simp only [occurrences,List.length_append,holes,ih₁,ih₂]

theorem holes_le_nodes (t : Term Symbol) : holes t ≤ nodes t := by
  induction t with
  | var _ => exact Nat.le_refl 1
  | symbol _ => exact Nat.zero_le 1
  | pair a b ih₁ ih₂ =>
    change holes a + holes b ≤ 1 + nodes a + nodes b
    omega

theorem height_le_nodes (t : Term Symbol) : height t ≤ nodes t := by
  induction t with
  | var _ => exact Nat.zero_le 1
  | symbol _ => exact Nat.zero_le 1
  | pair a b ih₁ ih₂ =>
    change 1 + max (height a) (height b) ≤ 1 + nodes a + nodes b
    omega

def leaves (S : List Symbol) (N : Nat) : List (Term Symbol) :=
  (List.range N).map Term.var ++ S.map Term.symbol

def enumerate (S : List Symbol) (N : Nat) : Nat → List (Term Symbol)
  | 0 => leaves S N
  | h+1 => leaves S N ++
    (enumerate S N h).flatMap fun a => (enumerate S N h).map (Term.pair a)

theorem enumerate_complete (S : List Symbol) (N H : Nat) (t : Term Symbol)
    (hs : Over S t) (hv : ∀ x ∈ occurrences t, x < N) (hh : height t ≤ H) :
    t ∈ enumerate S N H := by
  induction H generalizing t with
  | zero =>
    cases t with
    | var x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_range.mpr (hv x (by simp [occurrences])),rfl⟩)
    | symbol a => exact List.mem_append_right _ (List.mem_map.mpr ⟨a,hs a (by simp [symbols]),rfl⟩)
    | pair a b => change 1 + max (height a) (height b) ≤ 0 at hh; omega
  | succ H ih =>
    cases t with
    | var x => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_range.mpr (hv x (by simp [occurrences])),rfl⟩))
    | symbol a => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a,hs a (by simp [symbols]),rfl⟩))
    | pair a b =>
      change 1 + max (height a) (height b) ≤ H+1 at hh
      have ha := ih a (fun z hz => hs z (List.mem_append_left _ hz))
        (fun z hz => hv z (List.mem_append_left _ hz)) (by omega)
      have hb := ih b (fun z hz => hs z (List.mem_append_right _ hz))
        (fun z hz => hv z (List.mem_append_right _ hz)) (by omega)
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)

/-- A finite list covers all bounded terms over a finite alphabet,
up to mutual instantiation, including nonlinear patterns. -/
theorem finite_variants (S : List Symbol) (B : Nat) (t : Term Symbol)
    (hs : Over S t) (hb : nodes t ≤ B) :
    ∃ u ∈ enumerate S B B, GroundBasis.Variant t u := by
  let L := occurrences t
  let u := t.rename (code L)
  have hu : u ∈ enumerate S B B := by
    apply enumerate_complete
    · change Over S (t.rename (code L))
      intro a ha
      rw [symbols_rename] at ha
      exact hs a ha
    · intro x hx
      change x ∈ occurrences (t.rename (code L)) at hx
      rw [occurrences_rename] at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have he := code_bound L y hy
      change code L y < (occurrences t).length at he
      rw [occurrences_length] at he
      exact Nat.lt_of_lt_of_le he (Nat.le_trans (holes_le_nodes t) hb)
    · change height (t.rename (code L)) ≤ B
      rw [height_rename]
      exact Nat.le_trans (height_le_nodes t) hb
  refine ⟨u,hu,⟨fun n => .var ((L[n]?).getD 0),?_⟩,⟨fun n => .var (code L n),rfl⟩⟩
  exact rename_inverse_on L t (fun _ hx => hx)

end ResourceAlphabet
end TranscendentalSyntax
