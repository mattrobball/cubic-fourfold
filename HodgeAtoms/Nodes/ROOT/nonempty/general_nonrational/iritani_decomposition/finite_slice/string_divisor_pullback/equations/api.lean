module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.equations
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.equations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.primary_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

/-- The correlator equations of the String and Divisor statement: the primary unit-insertion
vanishing in the stable range on `X` and on the center, its translated unit consequence, and the
genus-zero primary Divisor equation on the center. -/
theorem finiteSliceStringDivisorEquations_holds
    (X Zvar : SmoothProjectiveComplexVariety) (r : ℕ) (hr : 2 ≤ r) :
    finiteSliceStringDivisorEquations X Zvar r hr := by
  unfold finiteSliceStringDivisorEquations
  refine ⟨?_, ?_, ?_⟩
  · intro Y _ n β hStable ins
    exact primaryCorrelator_first_unit Y n β hStable ins
  · intro j n β hStable ins k
    dsimp only
    set c : OrdinaryCohomologyRing (ComplexPoint Zvar.over) ℂ :=
      (((-HahnSeries.C (((r - 1 : ℕ) : ℂ)) *
        (HahnSeries.C (lambdaPhase r j.val) *
          (HahnSeries.single (1 : ℤ) (1 : ℂ))⁻¹)).coeff k) •
        (1 : OrdinaryCohomologyRing (ComplexPoint Zvar.over) ℂ))
    change primaryCorrelator Zvar (n + 1) β (Fin.cases c ins) = 0
    have hupd :
        Fin.cases (motive := fun _ => OrdinaryCohomologyRing (ComplexPoint Zvar.over) ℂ) c ins =
          Function.update
            (Fin.cases (motive := fun _ => OrdinaryCohomologyRing (ComplexPoint Zvar.over) ℂ) 1 ins)
            0 c := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cases_zero, Function.update_self]
      · intro l
        simp only [Fin.cases_succ, Function.update_of_ne (Fin.succ_ne_zero l)]
    have hupd1 :
        Function.update
            (Fin.cases (motive := fun _ => OrdinaryCohomologyRing (ComplexPoint Zvar.over) ℂ) 1 ins)
            0 1 =
          Fin.cases (motive := fun _ => OrdinaryCohomologyRing (ComplexPoint Zvar.over) ℂ) 1 ins := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp only [Function.update_self, Fin.cases_zero]
      · intro l
        simp only [Function.update_of_ne (Fin.succ_ne_zero l), Fin.cases_succ]
    rw [hupd, MultilinearMap.map_update_smul, hupd1,
      primaryCorrelator_first_unit Zvar n β hStable ins, smul_zero]
  · intro n β hβ
    exact divisorEquation Zvar n β hβ

end HodgeAtoms
