module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.reindex_curve_equivalence.api

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- Reindexing the markings on the universal curve is a fibrewise equivalence. -/
theorem curvePseudofunctorReindex_app_isEquivalence (n : ℕ) (σ : Equiv.Perm (Fin n))
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((curvePseudofunctorReindex n σ).app b).toFunctor.IsEquivalence := by
  rw [curvePseudofunctorReindex_app]
  exact MarkedCurveSections.reindexCurveFunctor_isEquivalence σ b.as.unop

end HodgeAtoms.Stack
