import TranscendentalSyntaxMathlib.ExecutionRules.Category

/-!
# Wires along a map of the ports

Paper III (Logic) at main c21fa109, Section 8.2, the paragraph before Theorem 8.7 (LOG-132),
`s8-configurations.tex`: the diagonal `Δ_R := w_R' + w_R''` of an interface `R`, the sum of its
wires to two relabelled copies, and the sum of the wires from the two copies back to `R`, whose
exponential is the morphism `μ_R^{(2)}` there. Both are sums of wires along a map of the ports that
keeps the signs; this module defines them in every model of the rules of execution.

* **Along a map** (`Prog.wiresAlong`): for `φ : R → S`, the wire from each port `a` of `R` to `φ a`.
  For the map `R ⊗ R → R` that is the identity on each copy, the wires from the two copies to `R`.
* **Against a map** (`Prog.cowiresAlong`): for `ψ : S → R`, the wire from `ψ b` to each port `b` of
  `S`. For the same map, `Δ_R`.

Package declarations used: `Logic.Prog`, `Logic.Prog.Hom`, `Logic.Prog.homSign_inl`,
`Logic.Prog.liesOn_signedWire`, the field `Logic.Prog.ports`, the field `Logic.Prog.sign` (from
`ExecutionRules/Category.lean`); `Logic.ExecutionRules`, `Logic.ExecutionRules.LiesOn.sum`,
`Logic.ExecutionRules.wire`, `Logic.signedWire` (from `ExecutionRules/Rules.lean`).

Core declarations used: `Sign`.

The lists give the declarations that the code writes; the module's terms also contain others, which
are not listed: instances, fields and constructors that Lean fills in, and declarations in the
statements of those listed or in the definitions that Lean unfolds.
-/

namespace Contraction.Logic

open TranscendentalSyntax (Sign)
open CategoryTheory ExecutionRules

universe u v

namespace Prog

variable {Series : Type u → Type v} [∀ α, AddCommMonoid (Series α)] [ExecutionRules Series]
variable {R S : Prog Series}

/-- **The wires along a map of the ports** `φ : R → S` that keeps the signs: for each port `a`
of `R`, the wire of its sign from `a` to `φ a`. For a bijection these are the wires of a
relabelling; for the map `R ⊗ R → R` that is the identity on each copy, Paper III's sum of the
wires of the two copies to `R`. -/
def wiresAlong (φ : R.ports → S.ports) (hφ : ∀ a, S.sign (φ a) = R.sign a) : Hom R S where
  series := ∑ a, signedWire wire (R.sign a) (Sum.inl a) (Sum.inr (φ a))
  liesOn := LiesOn.sum _ fun a _ => liesOn_signedWire rfl (hφ a)

/-- **The wires against a map of the ports** `ψ : S → R` that keeps the signs: for each port `b`
of `S`, the wire of its sign from `ψ b` to `b`. For the map `R ⊗ R → R` that is the identity on
each copy, Paper III's diagonal `Δ_R := w_R' + w_R''`. -/
def cowiresAlong (ψ : S.ports → R.ports) (hψ : ∀ b, R.sign (ψ b) = S.sign b) : Hom R S where
  series := ∑ b, signedWire wire (S.sign b) (Sum.inl (ψ b)) (Sum.inr b)
  liesOn := LiesOn.sum _ fun b _ => liesOn_signedWire (by rw [homSign_inl, hψ]) rfl

end Prog

end Contraction.Logic
