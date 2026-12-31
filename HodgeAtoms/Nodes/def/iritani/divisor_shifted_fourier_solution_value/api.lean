module

public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
import all HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

open scoped Classical in
/-- Unfold `DivisorShiftedFourierSolutionValue`: require `τ 0 0 = shift`, so
the shifted parameter `τ0` (ordinary evaluation of `τ - shift` at the origin,
`τ` elsewhere) has zero constant term, then ordinary evaluation of `τ0` with
Novikov character `exp(pairing d)`, followed by left multiplication by
`exp(shift/z)`, with finite support required before the convolution sum. -/
theorem divisorShiftedFourierSolutionValue_def (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (shift : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (pairing : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    DivisorShiftedFourierSolutionValue Y bulkDegree exponent shift pairing τ v out ↔
      τ 0 0 = shift ∧ ∃ mid : L → (J →₀ ℕ) → ℤ → H,
        OrdinaryFourierSolutionValue Y bulkDegree exponent
          (fun d => Complex.exp (pairing d))
          (fun l m => if l = 0 ∧ m = 0 then τ l m - shift else τ l m) v mid ∧
        ∀ l m p,
          (Function.support fun k : ℕ =>
            ((k.factorial : ℂ)⁻¹ • shift ^ k) * mid l m (p + (k : ℤ))).Finite ∧
          out l m p = ∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ • shift ^ k) * mid l m (p + (k : ℤ)) := by
  rfl

end HodgeAtoms
