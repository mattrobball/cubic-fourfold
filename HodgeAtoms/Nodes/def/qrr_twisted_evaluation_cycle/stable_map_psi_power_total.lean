module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import Mathlib.Algebra.DirectSum.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import Mathlib.Analysis.CStarAlgebra.Classes

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The power `ψ_i^e ∩ -` of the `i`-th cotangent class as an endomorphism of `⨁_m CH_m(M)_ℚ`, for
`M = M_{0,n}(Y, β)`: on the summand `CH_m(M)_ℚ` it is `ψ_i^e ∩ -` followed by the inclusion of
`CH_{m - e}(M)_ℚ`. -/
@[blueprint "stable_map_psi_power_total"]
def stableMapPsiPowerTotal (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) (e : ℕ) :
    Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m) :=
  DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
      (m - (e : ℤ))).comp (stableMapPsiPower Y n β i e m)

end HodgeAtoms.Stack
