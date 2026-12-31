module

public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- The twisted evaluation cycle is unchanged when the bundles are replaced by ones with the
same twisting operation. -/
theorem qrrTwistedEvaluationCycle_congr
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V V' : W → FiniteLocallyFreeSheaf F.scheme)
    (h : ∀ (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint F.over)) (j : ℕ) (m : ℤ),
      qrrTwistingOperation n β W hW V j m = qrrTwistingOperation n β W hW V' j m)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (j : ℕ) :
    qrrTwistedEvaluationCycle F W hW V n β b j =
      qrrTwistedEvaluationCycle F W hW V' n β b j := by
  simp only [qrrTwistedEvaluationCycle, h]

end HodgeAtoms
