module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

variable {Y : SmoothProjectiveComplexVariety}

/-- The twisting operation `c_j(Rπ_* f^* V) : CH_m(M)_ℚ ⟶ CH_{m - j}(M)_ℚ`. -/
@[blueprint "qrr_twisting_operation"]
def qrrTwistingOperation (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) (j : ℕ) (m : ℤ) :
    rationalChowGroup (stableMapDMRealization Y n β).X m →ₗ[ℚ]
      rationalChowGroup (stableMapDMRealization Y n β).X (m - (j : ℤ)) :=
  (DirectSum.component ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
    (m - (j : ℤ))).comp ((qrrTwistingOperationTotal n β W hW V j).comp
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d) m))

end HodgeAtoms.Stack
