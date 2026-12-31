module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.action_restrict
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.empty_descendant

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- The zero polynomial represents the rank-two invariant on an empty numerical fibre. -/
theorem isTorusGromovWittenValue_zero_of_empty_fiber
    (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (empty : IsEmpty (representedStableMapNumericalFiber V δ))
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over)) :
    IsTorusGromovWittenValue V n δ v 0 := by
  rw [isTorusGromovWittenValue_iff]
  intro a b
  let := Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom V.over
  let := loopCocharacterAction a b (ComplexPoint V.over)
  let := loopCocharacterAction_continuousSMul a b (ComplexPoint V.over)
  rw [map_zero]
  exact geometricBorelDescendantValue_of_empty_fiber V (isLoopTorusAction_restrict V action a b)
    n δ empty _ _

end HodgeAtoms
