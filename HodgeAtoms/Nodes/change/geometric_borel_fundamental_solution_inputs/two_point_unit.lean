module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit

/-!
# The class-zero covector of the unit is the equivariant pairing
-/

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- In class zero and without cotangent classes, the last-marking covector of the two insertions
`1` and `x` is the equivariant Poincaré pairing with `x`. -/
theorem GeometricBorelFundamentalSolutionInputs.correlator_zero_unit
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ))) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (c : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B c → ∀ x y : H, c 0 0 [1, x] y = B x y := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B c h x y
  have h1 := (h.1 x y).unit_rotate Y x y _ _
  have h2 := h.2 0 0 [1, x] y
  have hins : ([1, x] ++ [y] : List H).get = (![1, x, y] : Fin 3 → H) := by
    funext i
    fin_cases i <;> rfl
  have ha : (fun i : Fin 3 => if i.val = [1, x].length then 0 else 0) = fun _ => (0 : ℕ) := by
    funext i
    split_ifs <;> rfl
  have h3 : IsGeometricBorelDescendantValue Y 3 0 ![1, x, y] (fun _ => 0) (c 0 0 [1, x] y) := by
    rw [← ha]
    exact Eq.mp (congrArg (fun v : Fin 3 → H => IsGeometricBorelDescendantValue Y 3 0 v
      (fun i : Fin 3 => if i.val = [1, x].length then 0 else 0) (c 0 0 [1, x] y)) hins) h2
  obtain ⟨⟨s, m, k, hk⟩, -⟩ := h3
  exact inj (hk.trans (h1.2 s m k).symm)

end HodgeAtoms
