module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
import all HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- The chosen rank-two equivariant genus-zero primary integral satisfies the value condition for
its insertion family. -/
theorem isTorusGromovWittenValue_torusGromovWitten (V : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X V.over] [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over)) :
    IsTorusGromovWittenValue V n δ v (torusGromovWitten V action n δ v) :=
  (torusGromovWitten_existsUnique V action n δ v).choose_spec.1

/-- Any two polynomials satisfying the value condition for the same insertion family agree. -/
theorem torusGromovWitten_eq_of_value (V : SmoothProjectiveComplexVariety)
    [ModObj (T₂).X V.over] [MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over))
    (p : MvPolynomial Bool ℂ) (hp : IsTorusGromovWittenValue V n δ v p) :
    torusGromovWitten V action n δ v = p :=
  (torusGromovWitten_existsUnique V action n δ v).unique
    (torusGromovWitten_existsUnique V action n δ v).choose_spec.1 hp

end HodgeAtoms
