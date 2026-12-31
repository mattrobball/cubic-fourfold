module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "ScalarPolynomial" => Polynomial ℂ

variable (Y : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

variable {J : Type} [LinearOrder J] (degree : J → ℕ) (bulk : J → (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
  (d : (effectiveNumericalCurveClasses Y.structureMap)) (m : J →₀ ℕ)

/-- The localized coefficient, specified on constant loops of homogeneous unlocalized
Borel classes by its Laurent expansion at infinity in unlocalized coefficients (no
inversion of the equivariant parameter), extended by localized scalar linearity.
Geometrically specified pairing and descendant inputs are required to exist. Parities
are cohomological degrees reduced modulo two, with the left-coordinate Koszul sign of
`genusZeroFundamentalSolution`. -/
@[blueprint "equivariant_fundamental_solution_coefficient_spec"]
def EquivariantFundamentalSolutionCoefficientSpec
    (K : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ →ₗ[HomogeneousParameterLocalization ℂ]
      LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) : Prop :=
  let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
  letI : Module ScalarPolynomial H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  (∃ (B : H ≃ₗ[ScalarPolynomial] Module.Dual ScalarPolynomial H)
      (cor : (effectiveNumericalCurveClasses Y.structureMap) → ℕ → List H → Module.Dual ScalarPolynomial H),
    GeometricBorelFundamentalSolutionInputs Y B cor) ∧
  ∀ (B : H ≃ₗ[ScalarPolynomial] Module.Dual ScalarPolynomial H) (cor : (effectiveNumericalCurveClasses Y.structureMap) → ℕ → List H → Module.Dual ScalarPolynomial H),
    GeometricBorelFundamentalSolutionInputs Y B cor →
    ∀ (a : H) (n : ℕ), (∀ q ≠ n, a q = 0) →
      BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ
        (K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a))
        (fun i : ℤ => if i ≤ 0 then
          genusZeroFundamentalSolution B bulk (fun j => decide (degree j % 2 = 1)) cor
            a (decide (n % 2 = 1)) d m (-i).toNat
          else 0)

end HodgeAtoms
