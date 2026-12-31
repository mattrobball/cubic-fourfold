module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form
import all HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form

public section

open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

/-- The normalized Fubini-Study form is the Fubini-Study form divided by `π`. -/
theorem normalizedFubiniStudyForm_def (n : ℕ) :
    normalizedFubiniStudyForm n = (Real.pi)⁻¹ • SymplecticGeometry.fubiniStudyForm n := by
  rw [normalizedFubiniStudyForm]

end HodgeAtoms
