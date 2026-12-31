module

public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
import all HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- The twisted correlator is unchanged when the twisted evaluation cycles used in its
construction are unchanged. -/
theorem qrrTwistedCorrelator_congr
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V V' : W → FiniteLocallyFreeSheaf F.scheme)
    (h : ∀ (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint F.over)) (b : Fin n → ℕ) (j : ℕ),
      qrrTwistedEvaluationCycle F W hW V n β b j =
        qrrTwistedEvaluationCycle F W hW V' n β b j)
    (n : ℕ) (b : Fin n → ℕ) :
    qrrTwistedCorrelator F W hW V n b = qrrTwistedCorrelator F W hW V' n b := by
  simp only [qrrTwistedCorrelator, h]

end HodgeAtoms
