module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public section
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject
namespace HodgeAtoms.Stack

/-- An invertible difference selects the zero object. -/
theorem bigJFixed_spectral_zero {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    {X : C} (d : X ⟶ X) (hd : IsIso d) :
    ∃ P : Retract (0 : C) X, bigJFixed_spectral_retract d P := by
  refine ⟨⟨0, 0, (isZero_zero C).eq_of_src _ _⟩, (bigJFixed_spectral_retract_iff ..).mpr ?_⟩
  change (0 : (0 : C) ⟶ X) ≫ d = 0 ∧ d ≫ (0 : X ⟶ 0) = 0 ∧
    IsIso (d + (0 : X ⟶ 0) ≫ (0 : (0 : C) ⟶ X))
  simp only [zero_comp, comp_zero, add_zero, hd, and_self]

end HodgeAtoms.Stack
