module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The marking section line bundle as a definition: the dual of the ideal sheaf of the
marking. -/
@[simp] theorem markingSectionLineBundle_def {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (i : Fin n) :
    markingSectionLineBundle P i =
      (P.isRelativeEffectiveCartier_ker_marking i).isEffectiveCartier.toInvertibleSheaf.dual := by
  rfl

end HodgeAtoms
