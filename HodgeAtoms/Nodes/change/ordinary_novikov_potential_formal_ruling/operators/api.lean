module

public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.operators
import all HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.operators

public section

namespace HodgeAtoms.FormalRuling

/-- `loopShift` shifts the power index: `(loopShift v) n b = v (n - 1) b`. -/
theorem loopShift_apply {I B : Type*} (v : ℤ → I → B) (n : ℤ) (b : I) :
    loopShift v n b = v (n - 1) b := by
  rfl

end HodgeAtoms.FormalRuling
