module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- Membership in the `z`-free part: every coefficient of `z^j a^k` with `j > 0` vanishes. -/
@[blueprint "HodgeAtoms.BlowupCoefficientRings.mem_blowupLaurentZFree_iff"]
theorem mem_blowupLaurentZFree_iff (R : Type) [CommRing R] (r : ℤ) (x : (blowupLaurent R r).1) :
    x ∈ blowupLaurentZFree R r ↔
      ∀ j : ℕ, 0 < j → ∀ k : ℤ, (blowupLaurent R r).2.2.2.2.1.2.2 j k x = 0 := by
  simp only [blowupLaurentZFree, Submodule.mem_iInf, LinearMap.mem_ker]

end HodgeAtoms.BlowupCoefficientRings
