module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle

public section

namespace HodgeAtoms

/-- The trivializing sets of the weight-one line bundle are the standard affine opens. -/
theorem weightOneLineBundle_baseSet (n : ℕ) (k : Fin (n + 1)) :
    (weightOneLineBundle n).baseSet k = TauCeti.ComplexProjectiveSpace.affineOpen k := by rfl

/-- Coordinate change from chart `j` to chart `k` is multiplication by the homogeneous ratio
`X_j / X_k`. -/
theorem weightOneLineBundle_coordChange (n : ℕ) (j k : Fin (n + 1))
    (p : TauCeti.ComplexProjectiveSpace n) :
    (weightOneLineBundle n).coordChange j k p =
      TauCeti.ComplexProjectiveSpace.ratio k j p • ContinuousLinearMap.id ℂ ℂ := by rfl

end HodgeAtoms
