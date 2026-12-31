module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- In numerical class zero, at cotangent power zero, the geometric Borel descendant
covector with the unit inserted as the first of the marks is the Poincaré pairing of
the remaining insertion: the geometric three-point value of `![1, x, t]` agrees with the
value of `![x, t, 1]` defining the pairing, by the unit-rotation lemma for class-zero
geometric stages, and a polynomial with a geometric value is unique. -/
@[blueprint "geometric_borel_cor_zero_unit_pairing"]
theorem geometricBorel_cor_zero_unit_pairing
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ))) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y pairing correlator →
      ∀ (x : H), correlator 0 0 (1 :: x :: []) = pairing x := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro pairing correlator hinputs x
  apply LinearMap.ext
  intro t
  have hgeom1 := hinputs.1 x t
  have hrot := IsGeometricBorelDescendantValue.unit_rotate Y x t (fun _ => 0)
    (pairing x t) hgeom1
  have hgeom2 := hinputs.2 0 0 [1, x] t
  dsimp only at hgeom2
  have hget : ([1, x] ++ [t]).get = ![1, x, t] := by
    funext i
    fin_cases i <;> rfl
  simp only [hget, ite_self] at hgeom2
  obtain ⟨⟨st, mk, compat, hEq⟩, -⟩ := hgeom2
  have hval : Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (correlator 0 0 [1, x] t) =
      Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (pairing x t) :=
    hEq.trans (hrot.2 st mk compat).symm
  exact inj hval

end HodgeAtoms
