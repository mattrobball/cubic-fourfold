module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.virtual_class_unique
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_add.mixed

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Geometric values of descendant integrals add when one insertion slot is a sum. -/
@[blueprint "geometric_borel_descendant_value_add"]
theorem geometricBorelDescendantValue_add
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (v w : Fin n → H)
      (a : Fin n → ℕ) (i : Fin n) (p q : Polynomial ℂ),
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y n d w a q →
      (∀ j, j ≠ i → w j = v j) →
      IsGeometricBorelDescendantValue Y n d (Function.update v i (v i + w i)) a (p + q) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro n d v w a i p q hp hq hw
  exact geometricBorelDescendantValue_add_of_mixed_virtualClass_unique Y n d v w a i p q
    (fun s c => mixedStableMapVirtualClass_unique Y n s c.val.2) hp hq hw

end HodgeAtoms
