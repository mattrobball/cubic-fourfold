module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The twisting operation is the component of the total twisting operation. -/
@[blueprint "qrr_twisting_operation_def"]
theorem qrrTwistingOperation_def {Y : SmoothProjectiveComplexVariety} (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) (j : ℕ) (m : ℤ) :
    qrrTwistingOperation n β W hW V j m =
      (DirectSum.component ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
        (m - (j : ℤ))).comp ((qrrTwistingOperationTotal n β W hW V j).comp
          (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d) m)) := by
  rfl

end HodgeAtoms.Stack
