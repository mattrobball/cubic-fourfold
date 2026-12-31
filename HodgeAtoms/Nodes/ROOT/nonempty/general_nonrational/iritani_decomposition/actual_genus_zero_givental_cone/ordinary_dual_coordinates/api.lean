module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone

public section

namespace HodgeAtoms

/-- Unfolding equation for `ordinaryDualCoordinates`: the `(a, b)` entry is the `b`-th
coordinate of the `a`-th right-dual basis vector `φ^a` in the basis `φ`. -/
theorem ordinaryDualCoordinates_def {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [DecidableEq ι] [Finite ι] (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (φ : Module.Basis ι K V) (a b : ι) :
    ordinaryDualCoordinates B hB φ a b =
      φ.repr (LinearMap.BilinForm.dualBasis (LinearMap.flip B) hB.flip φ a) b := by
  rfl

end HodgeAtoms
