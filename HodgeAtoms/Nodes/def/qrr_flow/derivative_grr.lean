module

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
import HodgeAtoms.Nodes.«def».qrr_flow.api
import HodgeAtoms.Nodes.«def».qrr_flow.derivative_grr.api
public import HodgeAtoms.Nodes.«def».coeffwise_u_derivative
import HodgeAtoms.Nodes.«def».coeffwise_u_derivative.api
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Differentiating the flow twist (step of qrr_correlator_flow)

The `u`-derivative of the flow twist total operation: the degree-`j` part of
`∏_{α ∈ W} exp (U · X · s_α)` differentiates to `∑_{α} X · s_α · (the degree-`(j - k)` parts)`,
where the derivative is taken coefficientwise on the outer `λ⁻¹`-variable
(`coeffwiseUDerivative`). This is the start of the `u`-derivative computation in the
`qrr_correlator_flow` proof.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

open HodgeAtoms.Stack

variable {F : SmoothProjectiveComplexVariety}

/-- The coefficientwise `u`-derivative of a power series with constant coefficients is `0`. -/
theorem coeffwiseUDerivative_map_C {A : Type*} [CommRing A] (s : PowerSeries A) :
    coeffwiseUDerivative (PowerSeries.map (Polynomial.C : A →+* Polynomial A) s) = 0 := by
  ext k
  rw [coeffwiseUDerivative_coeff]
  simp [PowerSeries.coeff_map]

/-- The coefficientwise `u`-derivative distributes over a finset product. -/
theorem coeffwiseUDerivative_prod {A : Type*} [CommRing A] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → PowerSeries (Polynomial A)) :
    coeffwiseUDerivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, coeffwiseUDerivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction with
  | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      refine PowerSeries.ext fun k => ?_
      rw [coeffwiseUDerivative_coeff, PowerSeries.coeff_one]
      by_cases hk : k = 0 <;> simp [hk, Polynomial.derivative_zero]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, coeffwiseUDerivative_mul, ih, Finset.sum_insert ha,
        Finset.erase_insert ha]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia,
        Finset.prod_insert (by simp [Finset.mem_erase, ha] : a ∉ s.erase i)]
      ring

/-- The `u`-derivative of the degree-`j` part of the flow twist total operation. -/
theorem derivative_flowTwistTFlow
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) (j : ℕ) :
    Polynomial.derivative (Stack.qrrFlowTwistingOperationTotal n β W hW V j) =
      ∑ α : W, ∑ k ∈ Finset.Icc 1 j,
        Polynomial.C (PowerSeries.coeff k (Stack.flowTwistSeries n β W V α)) *
          Stack.qrrFlowTwistingOperationTotal n β W hW V (j - k) := by
  classical
  have hF : ∀ α : W, coeffwiseUDerivative
      ((PowerSeries.exp (Polynomial (Stack.flowTwistAlgebra n β W V))).subst
        (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
          PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
            Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α))) =
      PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
          Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α) *
        ((PowerSeries.exp (Polynomial (Stack.flowTwistAlgebra n β W V))).subst
          (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
            PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
              Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α))) := by
    intro α
    rw [coeffwiseUDerivative_subst_exp _ (flowTwistSFlow_constantCoeff n β W V α)]
    congr 1
    rw [coeffwiseUDerivative_mul, coeffwiseUDerivative_C, Polynomial.derivative_X,
      map_one, one_mul, coeffwiseUDerivative_map_C, mul_zero, add_zero]
  rw [qrrFlowTwistingOperationTotal_eq_coeff n β W hW V j, ← coeffwiseUDerivative_coeff,
    flowTwistTFlow_eq_prod n β W V, coeffwiseUDerivative_prod, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hnat : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero : PowerSeries.coeff 0 (Stack.flowTwistSeries n β W V α) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, flowTwistSeries_constantCoeff n β W V α]
  rw [hF α, mul_assoc,
    Finset.mul_prod_erase Finset.univ
      (fun x : W =>
        (PowerSeries.exp (Polynomial (Stack.flowTwistAlgebra n β W V))).subst
          (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
            PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
              Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V x)))
      (Finset.mem_univ α),
    ← flowTwistTFlow_eq_prod n β W V,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hnat,
    Finset.sum_insert (by simp)]
  rw [PowerSeries.coeff_map, hzero, map_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_map, ← qrrFlowTwistingOperationTotal_eq_coeff n β W hW V (j - k)]

end HodgeAtoms


