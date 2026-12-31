module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.mixed_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms.api

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped Classical in
/-- Graded symmetry of the geometric Borel descendant covectors: swapping two
neighbouring homogeneous primary insertions multiplies the covector by the Koszul
sign of their parities. -/
@[blueprint "HodgeAtoms.geometricBorelCorrelator_symmetry_nonzero"]
theorem geometricBorelCorrelator_symmetry_nonzero
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y pairing correlator →
      ∀ (d : effectiveNumericalCurveClasses Y.structureMap), d ≠ 0 → ∀ (k : ℕ) (pre : List H)
        (x y : H) (rest : List H) (r s : ℕ),
        (∀ q, q ≠ r → x q = 0) → (∀ q, q ≠ s → y q = 0) →
        correlator d k (pre ++ x :: y :: rest) =
          ((-1 : Polynomial ℂ) ^ (if Odd r ∧ Odd s then 1 else 0)) •
            correlator d k (pre ++ y :: x :: rest) := by
  intro H
  let _ : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro pairing correlator h d _ k pre x y rest r s hx hy
  have sign : (-1 : Polynomial ℂ) ^ (r * s) =
      (-1 : Polynomial ℂ) ^ (if Odd r ∧ Odd s then 1 else 0) := by
    by_cases hodd : Odd r ∧ Odd s
    · rw [ite_eq_left hodd, pow_one, (Nat.odd_mul.mpr hodd).neg_one_pow]
    · rw [ite_eq_right hodd, pow_zero,
        (Nat.not_odd_iff_even.mp (mt Nat.odd_mul.mp hodd)).neg_one_pow]
  rw [← sign]
  exact correlator_adjacent_of_mixed_swap Y (exists_mixed_stage_marking_swap Y)
    pairing correlator h d k pre rest x y r s (pureDegree_of_ne hx) (pureDegree_of_ne hy)

end HodgeAtoms
