import TranscendentalSyntax.Execution.ResourceScannerPrincipal
import TranscendentalSyntax.Execution.ResourcePathReading

/-!
# Reading finite words with actual instance-slot scoping

The independent substitution relation is unaffected by injective
renaming. A path read from a nonempty word is freshly scoped and
realizes exactly the original word relation.
-/
namespace TranscendentalSyntax
namespace ResourceScanner

open ResourcePath ResourceInteraction ResourceOverlay ResourceClosure FiniteUnification

def wordPath (n : Nat) (f : Flow Sym) : List (Flow Sym) → Path Sym
  | [] => .one (f.left.rename (slot n)) (f.right.rename (slot n))
  | g::gs => .cons (f.left.rename (slot n)) (f.right.rename (slot n)) (wordPath (n+1) g gs)

theorem step_rename (n : Nat) (f : Flow Sym) (x y : T) :
    Step f x y ↔ ∃ ρ : Nat → T,
      (f.left.rename (slot n)).subst ρ = x ∧ (f.right.rename (slot n)).subst ρ = y := by
  constructor
  · rintro ⟨ρ,hx,hy⟩
    let σ : Nat → T := fun z => ρ ((unslot z).map Prod.snd |>.getD 0)
    refine ⟨σ,?_,?_⟩
    · rw [Term.subst_rename]
      simpa [σ] using hx
    · rw [Term.subst_rename]
      simpa [σ] using hy
  · rintro ⟨ρ,hx,hy⟩
    exact ⟨fun z => ρ (slot n z),by rwa [Term.subst_rename] at hx,
      by rwa [Term.subst_rename] at hy⟩

theorem wordPath_realizes (n : Nat) (f : Flow Sym) (fs : List (Flow Sym)) (x y : T) :
    (wordPath n f fs).realizes x y ↔ Run (f::fs) x y := by
  induction fs generalizing n f x y with
  | nil =>
    rw [run_single,step_rename n]
    rfl
  | cons g gs ih =>
    change (∃ ρ : Nat → T, (f.left.rename (slot n)).subst ρ = x ∧
      (wordPath (n+1) g gs).realizes ((f.right.rename (slot n)).subst ρ) y) ↔
      ∃ z, Step f x z ∧ Run (g::gs) z y
    constructor
    · rintro ⟨ρ,hx,hr⟩
      exact ⟨_,(step_rename n f _ _).mpr ⟨ρ,hx,rfl⟩,(ih _ _ _ _).mp hr⟩
    · rintro ⟨z,he,hr⟩
      obtain ⟨ρ,hx,hz⟩ := (step_rename n f x z).mp he
      exact ⟨ρ,hx,by rw [hz]; exact (ih _ _ _ _).mpr hr⟩

private theorem absent_before (n m z : Nat) (hn : n < m) (t : T) (hz : ∃ x, z = slot n x) :
    Term.Absent z (t.rename (slot m)) := by
  obtain ⟨x,rfl⟩ := hz
  exact Term.absent_subst_var (fun k _ he => by have h := (slot_injective he).1; omega)

private theorem occurs_at (n z : Nat) (t : T) (h : ¬ Term.Absent z (t.rename (slot n))) :
    ∃ x, z = slot n x :=
  Classical.byContradiction fun hn => h (Term.absent_subst_var (fun k _ he => hn ⟨k,he.symm⟩))

theorem wordPath_absent (n m z : Nat) (f : Flow Sym) (fs : List (Flow Sym))
    (hn : n < m) (hz : ∃ x, z = slot n x) : (wordPath m f fs).allAbsent z := by
  induction fs generalizing m f with
  | nil => exact ⟨absent_before n m z hn _ hz,absent_before n m z hn _ hz⟩
  | cons g gs ih =>
    exact ⟨absent_before n m z hn _ hz,absent_before n m z hn _ hz,
      ih (m+1) g (by omega)⟩

theorem wordPath_fresh (n : Nat) (f : Flow Sym) (fs : List (Flow Sym)) :
    (wordPath n f fs).freshScopes := by
  induction fs generalizing n f with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨?_,ih (n+1) g⟩
    intro z hz
    have hslot : ∃ x, z = slot n x := by
      by_cases ha : Term.Absent z (f.left.rename (slot n))
      · exact occurs_at n z _ (fun hb => hz ⟨ha,hb⟩)
      · exact occurs_at n z _ ha
    exact wordPath_absent n (n+1) z g gs (by omega) hslot

def publicPath (D : Nat) : Path Sym :=
  wordPath 0 (entry D) (scanWord D 0 D ++ [exit D])

theorem publicPath_realizes (D : Nat) (x y : T) :
    (publicPath D).realizes x y ↔ Run (publicWord D) x y :=
  wordPath_realizes 0 (entry D) (scanWord D 0 D ++ [exit D]) x y

theorem publicPath_fresh (D : Nat) : (publicPath D).freshScopes :=
  wordPath_fresh 0 (entry D) _

/-- For the actual scoped public word, every principal unifier has
exactly 2^D independent variables on each endpoint. -/
theorem publicPath_principal (D : Nat) :
    ∃ μ : Nat → T, Principal (publicPath D).equations μ ∧
      holes ((publicPath D).first.subst μ) = 2^D ∧
      holes ((publicPath D).last.subst μ) = 2^D ∧
      Linear ((publicPath D).first.subst μ) ∧ Linear ((publicPath D).last.subst μ) := by
  have h := (publicPath_realizes D _ _).mpr (public_symbolic D)
  obtain ⟨ρ,hρ,_,_⟩ := (publicPath D).solves_of_realizes (publicPath_fresh D) h
  obtain ⟨μ,hμ⟩ := principal_exists ⟨ρ,hρ⟩
  exact ⟨μ,hμ,principal_template_counts D _ (publicPath_fresh D) (publicPath_realizes D) hμ⟩

end ResourceScanner
end TranscendentalSyntax
