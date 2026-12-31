module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.virtual_class_unique
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.coefficient_eq_of_mixed_unique

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Geometric values of descendant integrals scale when one insertion slot is multiplied by a
polynomial in the equivariant parameter. -/
@[blueprint "geometric_borel_descendant_value_smul"]
theorem geometricBorelDescendantValue_smul
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (v : Fin n → H)
      (a : Fin n → ℕ) (i : Fin n) (r p : Polynomial ℂ),
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y n d (Function.update v i (r • v i)) a (r * p) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro n d v a i r p hp
  exact geometricBorelDescendantValue_smul_of_mixed_virtualClass_unique Y n d v a i r p
    (mixedStableMapVirtualClass_unique Y n) hp

end HodgeAtoms
