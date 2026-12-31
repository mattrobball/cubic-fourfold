module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.parity

public section
open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open EquivariantConnection

/-- The coefficient operators for a fixed Borel insertion are polynomial-linear. -/
theorem borelProductCoefficient_linear
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {J : Type} [LinearOrder J] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    let D := ↥(effectiveNumericalCurveClasses Y.structureMap)
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : D → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      ∀ (o : J → Bool) (bulk : J → H) (odd : Bool) (a : H),
        ∃ L : D → (J →₀ ℕ) → H →ₗ[Polynomial ℂ] H,
          ∀ d m c, L d m c = gradedProductCoefficient B o bulk cor odd a c d m := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro D B cor h o bulk odd a
  obtain ⟨ha,hs⟩ := geometricBorelCorrelator_slot_linear Y B cor h
  have add (d : D) (n : ℕ) (x y : H) (l : List H) :
      cor d n (a :: (x+y) :: l) = cor d n (a :: x :: l) + cor d n (a :: y :: l) :=
    ha d n [a] x y l
  have hz (d : D) (n : ℕ) (l : List H) : cor d n (a :: 0 :: l) = 0 := by
    simpa only [zero_smul, List.singleton_append] using hs d n [a] 0 0 l
  refine ⟨fun d m => {
    toFun := fun c => gradedProductCoefficient B o bulk cor odd a c d m
    map_add' := fun x y => gradedProductCoefficient_add B o bulk cor odd a add x y d m
    map_smul' := fun p c => gradedProductCoefficient_smul B o bulk cor odd a p add
      (fun e n x l => hs e n [a] p x l) hz (borelPolynomial_parity _ p) c d m
  }, fun _ _ _ => rfl⟩

end HodgeAtoms
