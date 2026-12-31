module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.spec
import all HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.spec

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "ScalarPolynomial" => Polynomial ℂ

variable (Y : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : (ComplexPoint Y.over)),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)

variable {J : Type} [LinearOrder J] (degree : J → ℕ)
  (bulk : J → (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
  (d : (effectiveNumericalCurveClasses Y.structureMap)) (m : J →₀ ℕ)

/-- Unfold `EquivariantFundamentalSolutionCoefficientSpec` into its geometric
inputs and its expansion-at-infinity formula on homogeneous constant loops. -/
theorem equivariantFundamentalSolutionCoefficientSpec_def
    (K : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ →ₗ[HomogeneousParameterLocalization ℂ]
      LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) :
    letI : Module ScalarPolynomial (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    EquivariantFundamentalSolutionCoefficientSpec Y degree bulk d m K ↔
      (∃ (B : BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ScalarPolynomial]
            Module.Dual ScalarPolynomial (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
          (cor : (effectiveNumericalCurveClasses Y.structureMap) → ℕ →
            List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) →
            Module.Dual ScalarPolynomial (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
        GeometricBorelFundamentalSolutionInputs Y B cor) ∧
      ∀ (B : BorelCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ScalarPolynomial]
            Module.Dual ScalarPolynomial (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
        (cor : (effectiveNumericalCurveClasses Y.structureMap) → ℕ →
          List (BorelCohomologyRing (ComplexPoint Y.over) ℂ) →
          Module.Dual ScalarPolynomial (BorelCohomologyRing (ComplexPoint Y.over) ℂ)),
        GeometricBorelFundamentalSolutionInputs Y B cor →
        ∀ (a : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (n : ℕ), (∀ q ≠ n, a q = 0) →
          BorelLoopExpansionAtInfinity (ComplexPoint Y.over) ℂ
            (K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a))
            (fun i : ℤ => if i ≤ 0 then
              genusZeroFundamentalSolution B bulk (fun j => decide (degree j % 2 = 1)) cor
                a (decide (n % 2 = 1)) d m (-i).toNat
              else 0) := by
  rfl

end HodgeAtoms
