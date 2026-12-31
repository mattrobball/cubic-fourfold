module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical

namespace HodgeAtoms

/-- Unfolding equation for `bulkProdOrd`. -/
theorem bulkProdOrd_def
    (Y : SmoothProjectiveComplexVariety)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (odd : Fin N → Bool)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (xOdd : Bool)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (dd : effectiveNumericalCurveClasses Y.structureMap) (mm : Fin N →₀ ℕ) :
    bulkProdOrd Y b odd B cor x xOdd y dd mm =
  (((-1 : ℤ) ^ (if xOdd then TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm
    else 0)) •
    B.symm (descendantBulkCoefficient odd mm (fun word =>
      cor dd 0 (x :: (gradedSign
          (fun k => Odd k ∧ Odd (TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm))
          y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑b))))) := by
  rfl

end HodgeAtoms
