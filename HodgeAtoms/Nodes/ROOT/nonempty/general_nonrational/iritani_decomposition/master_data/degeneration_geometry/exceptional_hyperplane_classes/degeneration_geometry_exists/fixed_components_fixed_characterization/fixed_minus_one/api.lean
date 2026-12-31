module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_minus_one
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.fixed_minus_one

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open _root_.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The specialized action at `-1` on a `T`-object is Tau Ceti's translation by
`torusPointNegOne`. -/
theorem actMinusOne_eq_translation (Y : Over S) (actY : ModObj T Y) :
    actMinusOne Y actY =
      (letI := actY; (TauCeti.translation Y torusPointNegOne).hom) := by
  rfl

/-- The torus point `-1` is the inverse point of the torus identity. -/
theorem torusPointNegOne_def :
    torusPointNegOne = ClosedPointAction.pointsEquiv.symm (-1) := by
  rfl

end HodgeAtoms
