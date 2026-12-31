module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_fixed_borel_integral.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.complexify_mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.complexify_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.complexify_kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops

public noncomputable section

open scoped TensorProduct
namespace HodgeAtoms
local notation "A" => HomogeneousParameterLocalization ℂ

/-- Changing the ordinary coefficients to complex numbers preserves the localized trace. -/
theorem localizedComplexBorelIntegral_complexify
    (F : Type) [TopologicalSpace F] [T2Space F]
    (b : ℕ) [ChartedSpace (Fin b → ℝ) F] [CompactSpace F]
    (o : TauCeti.HomologicalOrientation F (Fin b → ℝ) b)
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (fixed : ∀ (t : ℂˣ) (x : F), t • x = x)
    (x : A ⊗[ℚ] OrdinaryCohomologyRing F ℚ) :
    localizedComplexBorelIntegral F b o fixed (complexifyFixedBorelCoefficients F fixed x) =
      localizedFixedBorelIntegral F b o x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a y =>
    rw [complexifyFixedBorelCoefficients_tmul, localizedComplexBorelIntegral_trivialAction,
      ordinaryComplexIntegral_complexify_of_top F b o (complexifyKronecker_fundamental F b o),
      localizedFixedBorelIntegral_tmul, ← IsScalarTower.algebraMap_apply ℚ ℂ A]

end HodgeAtoms
