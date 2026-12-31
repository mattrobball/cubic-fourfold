module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.geometric_borel_zero_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- In class zero the primary insertions can all be moved onto the final mark
in their original order, without changing its cotangent power. -/
@[blueprint "geometric_borel_zero_last"]
theorem geometricBorel_zero_last
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs Y B cor →
        ∀ (k n : ℕ) (l : List H), l.length = n → ∀ y : H,
          IsGeometricBorelDescendantValue Y (n + 1) 0
            (fun i => if i.val = n then l.prod * y else 1)
            (fun i => if i.val = n then k else 0) (cor 0 k l y) := by
  classical
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B cor hg k n
  let a : Fin (n + 1) → ℕ := fun i => if i.val = n then k else 0
  let v (y : H) : Fin (n + 1) → H := fun i => if i.val = n then y else 1
  have prod (y : H) : (List.ofFn (v y)).prod = y := by
    rw [List.ofFn_succ', List.concat_eq_append]
    have hv : (fun i : Fin n => v y i.castSucc) = fun _ => (1 : H) := by
      funext i
      simp [v, i.isLt.ne]
    rw [hv, List.ofFn_const, List.prod_append, List.prod_replicate]
    simp [v]
  have geom (l : List H) (hl : l.length = n) (y : H) :
      IsGeometricBorelDescendantValue Y (n + 1) 0 (v (l.prod * y)) a (cor 0 k l y) := by
    have hlen : (l ++ [y]).length = n + 1 := by simp [hl]
    have hv := IsGeometricBorelDescendantValue.cast_fin Y hlen 0 _ _ _ (hg.2 0 k l y)
    simp only [Fin.val_cast, hl] at hv
    refine IsGeometricBorelDescendantValue.zero_product Y _ _ a _ hv ?_
    have he : (List.ofFn fun i : Fin (n + 1) => (l ++ [y]).get (Fin.cast hlen.symm i)) =
        l ++ [y] := by
      apply List.ext_getElem
      · rw [List.length_ofFn, hlen]
      · intro i hi hi'
        rw [List.getElem_ofFn hi]
        rfl
    rw [he, prod, List.prod_append, List.prod_singleton]
  exact geom

end HodgeAtoms
