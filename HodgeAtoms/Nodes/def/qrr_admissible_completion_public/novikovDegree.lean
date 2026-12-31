module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.PolyIndex
public import Mathlib.CategoryTheory.Action.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
  (actualNovikovGrading)


/-- The degree `2 c₁(F) · d` of the Novikov variable `Q^d`. -/
def novikovDegree (F : SmoothProjectiveComplexVariety) :
    effectiveNumericalCurveClasses F.over.hom →+ ℤ :=
  let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
  letI : SmoothOfRelativeDimension hd.choose F.over.hom := hd.choose_spec
  actualNovikovGrading F.over hd.choose

end HodgeAtoms.QRR

namespace HodgeAtoms



end HodgeAtoms
