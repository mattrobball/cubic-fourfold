module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- Unfolding equation for `superPolySeriesCoeffMap`. -/
theorem superPolySeriesCoeffMap_def (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V]
    [Module R V] {ι : Type*} (w : ι → ℤ) (k : ℕ) (e : {α : ι // Even (w α)} →₀ ℕ) :
    superPolySeriesCoeffMap R V w k e =
      LinearMap.lTensor V
        ((TensorProduct.lid R (ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R))).toLinearMap.comp
          (((Polynomial.lcoeff R k).comp
            ((MvPowerSeries.coeff e).restrictScalars R)).rTensor
              (ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)))) := by
  rfl

/-- Evaluation of `superPolySeriesCoeffMap` on a pure tensor. -/
theorem superPolySeriesCoeffMap_tmul (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V]
    [Module R V] {ι : Type*} (w : ι → ℤ) (k : ℕ) (e : {α : ι // Even (w α)} →₀ ℕ)
    (v : V) (f : MvPowerSeries {α : ι // Even (w α)} (Polynomial R))
    (ω : ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)) :
    superPolySeriesCoeffMap R V w k e (v ⊗ₜ[R] (f ⊗ₜ[R] ω)) =
      v ⊗ₜ[R] (((MvPowerSeries.coeff e f).coeff k) • ω) := by
  rw [superPolySeriesCoeffMap_def]
  simp

end HodgeAtoms
