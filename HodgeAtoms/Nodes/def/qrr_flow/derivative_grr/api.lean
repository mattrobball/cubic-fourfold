module

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import Mathlib.RingTheory.PowerSeries.Exp
import all HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

/-!
# API for the flow twist total operation

Unfolding equations for `Stack.flowTwistTFlow` and `Stack.qrrFlowTwistingOperationTotal`:
the flow twist series is the product of the exponential substitutions of the individual
weight series, and the total operation is its `X^j`-coefficient.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

variable {Y : SmoothProjectiveComplexVariety}

/-- The flow twist series is the product of the exponential substitutions of the individual
weight series. -/
theorem flowTwistTFlow_eq_prod
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf Y.scheme) :
    Stack.flowTwistTFlow n β W V = ∏ α : W,
      (PowerSeries.exp (Polynomial (Stack.flowTwistAlgebra n β W V))).subst
        (PowerSeries.C (Polynomial.X : Polynomial (Stack.flowTwistAlgebra n β W V)) *
          PowerSeries.map (Polynomial.C : Stack.flowTwistAlgebra n β W V →+*
            Polynomial (Stack.flowTwistAlgebra n β W V)) (Stack.flowTwistSeries n β W V α)) := by
  rw [Stack.flowTwistTFlow]

/-- The flow-twist total operation of degree `j` is the `X^j`-coefficient of the flow twist
series. -/
theorem qrrFlowTwistingOperationTotal_eq_coeff
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) (j : ℕ) :
    Stack.qrrFlowTwistingOperationTotal n β W hW V j =
      PowerSeries.coeff j (Stack.flowTwistTFlow n β W V) := by
  rw [Stack.qrrFlowTwistingOperationTotal]

end HodgeAtoms

