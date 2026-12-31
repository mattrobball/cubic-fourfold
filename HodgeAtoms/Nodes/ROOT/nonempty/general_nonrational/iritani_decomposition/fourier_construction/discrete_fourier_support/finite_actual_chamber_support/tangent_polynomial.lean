module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_tangent_coefficient
public import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors
import HodgeAtoms.Nodes.change.geometric_borel_tangent_coefficient.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.poly_loop_expansion

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

/-- Absorb a polynomial in the equivariant parameter into the positive loop input. -/
theorem geometricBorelTangentCoefficient_aeval_mul
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (P : Polynomial ℂ) (f : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ)
    (hf : GeometricBorelTangentCoefficient Y d f) :
    GeometricBorelTangentCoefficient Y d
      (Polynomial.aeval (localizedLambda (ComplexPoint Y.over)) P * f) := by
  classical
  let Z := ComplexPoint Y.over
  let H := BorelCohomologyRing Z ℂ
  let : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
  obtain ⟨ω, N, b, degree, B, cor, hu, hdeg, hgeo, p, m, hp⟩ :=
    (geometricBorelTangentCoefficient_iff Y d f).mp hf
  let := effectiveCurveAntidiagonal Y.structureMap ω
  refine (geometricBorelTangentCoefficient_iff Y d _).mpr
    ⟨ω, N, b, degree, B, cor, hu, hdeg, hgeo, P • p, m, ?_⟩
  have h := borelLoopExpansionAtInfinity_aeval_localizedLambda Z P hp
  convert h using 1
  funext i
  rw [fundamentalSolutionTangentCoefficient_smul]
  rfl

end HodgeAtoms
