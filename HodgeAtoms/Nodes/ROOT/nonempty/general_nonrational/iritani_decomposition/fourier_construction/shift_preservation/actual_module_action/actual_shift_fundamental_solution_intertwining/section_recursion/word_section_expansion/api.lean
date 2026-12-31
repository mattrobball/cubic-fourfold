module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

open scoped Classical in
/-- The section correlator written out as the finite sum over section classes. -/
theorem SeidelVariety.sectionCorrelator_finsum_expansion {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (sec : EquivariantNumericalCurveGroup Y.over)
    (v : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over)))) :
    letI := E.action
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    E.sectionCorrelator sec v = ∑ᶠ ε : effectiveNumericalCurveClasses E.variety.structureMap,
      if E.IsSectionClass ε sec then
        torusGromovWitten E.variety E.isLoopTorusAction v.length ε (fun i => E.classes (v.get i))
      else 0 := by
  let := E.action
  let := E.pointsAction
  let := E.pointsAction_continuousSMul
  rfl

end HodgeAtoms
