module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api

/-!
Linearity of the finite slice restriction coefficient in the coefficient family.
-/

public noncomputable section

namespace HodgeAtoms

/-- Applying a linear functional to the restricted coefficient family equals restricting the
coefficient family after applying the functional termwise. -/
theorem kirwanColumn_restriction_values
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommGroup M] [Module ℂ M]
    (p : K → ZMod 2) (coords : K → J →₀ ℂ) (f : (J →₀ ℕ) → M)
    (n : K →₀ ℕ) (L : M →ₗ[ℂ] ℂ) :
    L (finiteSliceRestrictionCoefficient p coords f n) =
      finiteSliceRestrictionCoefficient p coords (fun m => L (f m)) n := by
  rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul]

end HodgeAtoms
