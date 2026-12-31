module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Identify the perfect pairing by degree-zero three-point integration with
the unit, and every last-mark covector by its actual descendant integrals. -/
@[blueprint "geometric_borel_fundamental_solution_inputs"]
def GeometricBorelFundamentalSolutionInputs
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :=
  let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  fun (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
    (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H → Module.Dual (Polynomial ℂ) H) =>
    (∀ x y : H, IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (pairing x y)) ∧
    ∀ d k (xs : List H) (b : H),
      let marks := xs ++ [b]
      IsGeometricBorelDescendantValue Y marks.length d marks.get
        (fun i => if i.val = xs.length then k else 0) (correlator d k xs b)

end HodgeAtoms
