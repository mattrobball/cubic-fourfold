module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A family of last-mark geometric Borel descendant covectors has graded symmetry in the
bulk slots for every effective curve class, keeping distinguished insertions fixed, when
swapping two adjacent homogeneous insertions (with all other insertions fixed) multiplies
the covector by the Koszul sign `(-1) ^ (r * s)`. -/
@[blueprint "geometric_borel_bulk_symmetry"]
def GeometricBorelBulkSymmetry
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :=
  let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  fun (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
      Module.Dual (Polynomial ℂ) H) =>
    ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (pre : List H)
      (x y : H) (rest : List H) (r s : ℕ),
      (∀ q, q ≠ r → x q = 0) → (∀ q, q ≠ s → y q = 0) →
      correlator d k (pre ++ x :: y :: rest) =
        ((-1 : Polynomial ℂ) ^ (r * s)) • correlator d k (pre ++ y :: x :: rest)

end HodgeAtoms
