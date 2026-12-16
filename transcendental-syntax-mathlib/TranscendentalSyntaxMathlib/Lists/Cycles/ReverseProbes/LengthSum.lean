import TranscendentalSyntaxMathlib.Lists.Cycles.ReverseProbes.WordOrbits
import TranscendentalSyntaxMathlib.Analysis.FibreSum
import TranscendentalSyntax.Cycles.ReverseProbes.WordClasses
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Quantitative reverse-probe coefficient at a fixed length

Sum the genuine groupoid weights over the image of the canonical
forward-word map. Repeated source indices and periodic words are
handled by the finite orbit cardinal equation.
-/
namespace Contraction
namespace QuantitativeCycle

open TranscendentalSyntax
open TranscendentalSyntax.QuantitativeCycle
open scoped ENNReal BigOperators

universe u v
variable {ι : Type u} {Symbol : Type v}

theorem wordWeight_prod {n : ℕ} (f : Fin n → ι) (w : ι → ℝ≥0∞) (q : ℝ≥0∞) :
    interactionWeight (fun i => i.elim q w) (cycle (word f)) =
      ∏ j, q * w (f j) := by
  change ((word f).map (fun i => i.elim q w)).prod = _
  rw [← Fin.prod_univ_fun_getElem]
  let e : Fin n × Fin 2 ≃ Fin (word f).length :=
    finProdFinEquiv.trans (finCongr (by rw [word_length]; omega))
  have he (j : Fin n) (b : Fin 2) : (e (j,b)).val = b.val+2*j.val := rfl
  let v : Fin (word f).length → ℝ≥0∞ := fun i => (word f)[i.val].elim q w
  change (∏ i, v i) = _
  rw [← Fintype.prod_equiv e (fun x => v (e x)) v (fun _ => rfl)]
  rw [← Finset.univ_product_univ,Finset.prod_product]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two]
  have h₀ := word_even f j
  have h₁ := word_odd f j
  have hb₀ : 2*j.val < (word f).length := by rw [word_length]; omega
  have hb₁ : 2*j.val+1 < (word f).length := by rw [word_length]; omega
  rw [List.getElem?_eq_getElem hb₀] at h₀
  rw [List.getElem?_eq_getElem hb₁] at h₁
  have hv₀ : v (e (j,0)) = w (f j) := by
    change (word f)[(e (j,0)).val].elim q w = _
    have h : (e (j,0)).val = 2*j.val := by rw [he]; change 0+2*j.val=2*j.val; omega
    simp only [h,Option.some.inj h₀,Option.elim_some]
  have hv₁ : v (e (j,1)) = q := by
    change (word f)[(e (j,1)).val].elim q w = _
    have h : (e (j,1)).val = 2*j.val+1 := by rw [he]; change 1+2*j.val=2*j.val+1; omega
    simp only [h,Option.some.inj h₁,Option.elim_none]
  rw [hv₀,hv₁,mul_comm]

variable {a b : Symbol} {P : ι → Term Symbol × Term Symbol} {s t : Term Symbol}
open GroundSemantics

abbrev ProbeClass (a b : Symbol) (P : ι → Term Symbol × Term Symbol) (s t : Term Symbol) :=
  Execution (ResourceInteraction.programme (reverseFamily a b P s t)) (probeSelection a b) .closed

noncomputable def probeWeight (a b : Symbol) (P : ι → Term Symbol × Term Symbol) (s t : Term Symbol)
    (w : ι → ℝ≥0∞) (q : ℝ≥0∞) (c : ProbeClass a b P s t) : ℝ≥0∞ :=
  interactionWeight (fun i => i.elim q w) (Execution.rep _ _ _ c)

noncomputable def probeAut (a b : Symbol) (P : ι → Term Symbol × Term Symbol) (s t : Term Symbol)
    (c : ProbeClass a b P s t) : ℕ :=
  InstanceIso.autCard (Execution.rep _ _ _ c)

theorem probeAut_word (hs : GroundTerm s) (ht : GroundTerm t)
    {n : ℕ} (hn : 0<n) (f : Fin n → Matching P s t) :
    probeAut a b P s t (wordClass a b hs ht hn f) =
      InstanceIso.autCard (cycle (word (fun j => (f j).val))) := by
  exact InstanceIso.autCard_eq_of_isomorphic
    (linksAtInstances_cycle _) (linksAtInstances_of_admissible (Execution.rep_accepted _ _ _ _).admissible)
    (Execution.isomorphic_rep _ _ _ _ (matching_word_accepted a b hs ht hn f))

theorem probeWeight_word (hs : GroundTerm s) (ht : GroundTerm t)
    {n : ℕ} (hn : 0<n) (f : Fin n → Matching P s t)
    (w : ι → ℝ≥0∞) (q : ℝ≥0∞) :
    probeWeight a b P s t w q (wordClass a b hs ht hn f) = ∏ j, q * w (f j).val := by
  obtain ⟨e⟩ := (isomorphic_iff_nonempty_instanceIso
    (linksAtInstances_cycle _) (linksAtInstances_of_admissible (Execution.rep_accepted _ _ _ _).admissible)).mp
    (Execution.isomorphic_rep _ _ _ _ (matching_word_accepted a b hs ht hn f))
  rw [probeWeight,wordClass,interactionWeight_eq e,wordWeight_prod]

/-- Each positive length contributes exactly the power divided by
the number of forward positions. The sum is over the actual
execution quotient, not over a separately defined word quotient. -/
theorem reverse_length_sum [Fintype (Matching P s t)]
    (hs : GroundTerm s) (ht : GroundTerm t) (n : ℕ) (hn : 0<n)
    (w : ι → ℝ≥0∞) (q : ℝ≥0∞) :
    letI := Classical.decEq (ProbeClass a b P s t)
    ∑ c ∈ Finset.univ.image (wordClass (P := P) a b hs ht hn),
      groupoidWeight (fun i => i.elim q w) (Execution.rep _ _ _ c) =
      (q * ∑ i : Matching P s t, w i.val)^n / (n : ℝ≥0∞) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let c : (Fin n → Matching P s t) → ProbeClass a b P s t := wordClass a b hs ht hn
  let W := probeWeight a b P s t w q
  let A := probeAut a b P s t
  have hcard : ∀ y ∈ Finset.univ.image c,
      (Finset.univ.filter fun x => c x=y).card * A y = n := by
    intro y hy
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hy
    change _ * probeAut a b P s t (wordClass a b hs ht hn f) = n
    rw [probeAut_word hs ht hn f]
    exact word_fibre_card c (wordClass_eq_iff a b hs ht hn) Subtype.val Subtype.val_injective f
  have he := weighted_fibre_sum c W A n hcard
  have hp : (∑ f, W (c f)) = (q * ∑ i : Matching P s t,w i.val)^n := by
    calc (∑ f, W (c f)) = ∑ f : Fin n → Matching P s t, ∏ j, q * w (f j).val :=
      Finset.sum_congr rfl fun f _ => probeWeight_word hs ht hn f w q
    _ = ∏ _j : Fin n, ∑ i : Matching P s t, q*w i.val :=
      (Fintype.prod_sum (fun (_j : Fin n) (i : Matching P s t) => q*w i.val)).symm
    _ = _ := by simp [Finset.mul_sum]
  rw [hp] at he
  exact he.symm

end QuantitativeCycle
end Contraction
