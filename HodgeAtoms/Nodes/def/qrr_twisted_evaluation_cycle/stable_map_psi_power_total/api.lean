module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.Stack

/-- On each homogeneous summand, the total psi-power operation acts by the psi-power cap
product. -/
theorem stableMapPsiPowerTotal_lof
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (e : ℕ) (m : ℤ)
    (γ : rationalChowGroup (stableMapDMRealization Y n β).X m) :
    stableMapPsiPowerTotal Y n β i e
        (DirectSum.lof ℚ ℤ
          (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d) m γ) =
      DirectSum.lof ℚ ℤ
        (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
        (m - (e : ℤ)) (stableMapPsiPower Y n β i e m γ) := by
  unfold stableMapPsiPowerTotal
  exact DirectSum.toModule_lof ℚ m γ

end HodgeAtoms.Stack
