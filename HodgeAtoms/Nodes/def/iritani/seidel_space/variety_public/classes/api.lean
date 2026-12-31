module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

section

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
  [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)

/-- The class map of a Seidel variety is the torus Borel pullback along the identification of
its complex points with the Seidel space. -/
theorem SeidelVariety.classes_apply
    (x : torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))) :
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    letI := seidelSpaceAction_continuousSMul k (ComplexPoint Y.over)
    E.classes x =
      torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id
        ⟨E.points.symm, E.points.symm.continuous⟩
        (fun t x => E.points.symm_apply_apply (t • E.points.symm x)) x := by
  rfl

end

end HodgeAtoms
