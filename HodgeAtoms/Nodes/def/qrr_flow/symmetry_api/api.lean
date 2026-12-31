module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
import all HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators DirectSum

namespace HodgeAtoms.Stack

/-- The flow twisting operation in degree `j` and flow coefficient `r` is the component of the
coefficient endomorphism applied to the `m`-summand. -/
theorem qrrFlowTwistingOperation_apply
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme)
    (j r : ℕ) (m : ℤ)
    (x : rationalChowGroup (stableMapDMRealization Y n β).X m) :
    qrrFlowTwistingOperation n β W hW V j r m x =
      DirectSum.component ℚ ℤ
          (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d) (m - (j : ℤ))
        ((((qrrFlowTwistingOperationTotal n β W hW V j).coeff r :
            flowTwistAlgebra n β W V) : Module.End ℚ
              (DirectSum ℤ fun d => rationalChowGroup (stableMapDMRealization Y n β).X d))
          (DirectSum.lof ℚ ℤ
            (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d) m x)) := by
  rw [qrrFlowTwistingOperation]
  rfl

end HodgeAtoms.Stack
