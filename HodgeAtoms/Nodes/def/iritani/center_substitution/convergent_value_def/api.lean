module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

open scoped Classical in
/-- Unfolding equivalence for `OrdinaryFourierSolutionConvergentValue`. -/
theorem ordinaryFourierSolutionConvergentValue_iff (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    OrdinaryFourierSolutionConvergentValue Y bulkDegree exponent τ v out ↔
    ∃ parts : L × ℕ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
      OrdinaryFourierSolutionValue Y bulkDegree (fun d => (exponent d, (0 : ℕ))) (fun _ => 1)
        (fun l m => if l.2 = (if l.1 = 0 ∧ m = 0 then 1 else 0) then τ l.1 m else 0)
        (fun l m => if l.2 = 0 then v l.1 m else 0) parts ∧
      ∀ l m z (coordinate : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ),
        HasSum (fun n : ℕ => coordinate (parts (l, n) m z)) (coordinate (out l m z)) := by
  rfl

end HodgeAtoms
