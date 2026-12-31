module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- For every parameter series, the zero input has the zero ordinary Fourier solution value. -/
theorem ordinaryFourierSolutionValue_zero (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommMonoid L] [LinearOrder J] (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun _ _ => 0) (fun _ _ _ => 0) := by
  obtain ⟨B, cor, hin⟩ := ordinaryFSInputsExist Y
  refine (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ _ _).mpr
    ⟨B, cor, hin, fun N b deg _ l m z => ?_⟩
  have h0 : ordinaryFourierSolutionRawTerm bulkDegree exponent character b deg B cor τ
      (fun _ _ => 0) l m z = fun _ => 0 := by
    funext t
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    split_ifs
    · rfl
    · simp only [Polynomial.coeff_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul,
        mul_zero, zero_smul]
  dsimp only
  rw [h0]
  exact ⟨by simp, by simp⟩

end HodgeAtoms
