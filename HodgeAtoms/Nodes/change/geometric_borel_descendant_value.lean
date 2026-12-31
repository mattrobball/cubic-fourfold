module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A polynomial has the geometric value if it evaluates at the weight-one
parameter to the stable integral, on a nonempty collection of marked stages
and independently of their presentations. -/
@[blueprint "geometric_borel_descendant_value"]
def IsGeometricBorelDescendantValue
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (insertions : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ) (p : Polynomial ℂ) : Prop :=
  let integrate := geometricBorelDescendantIntegral Y n d insertions a
  let value := Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) p
  (∃ stages mark compat, value = integrate stages mark compat) ∧
  ∀ stages mark compat, value = integrate stages mark compat

end HodgeAtoms
