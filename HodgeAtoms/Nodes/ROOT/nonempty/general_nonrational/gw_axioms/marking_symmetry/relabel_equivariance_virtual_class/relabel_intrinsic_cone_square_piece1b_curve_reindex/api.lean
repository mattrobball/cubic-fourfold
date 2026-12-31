module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- The component of `curvePseudofunctorReindex` on the fibre over a scheme. -/
theorem curvePseudofunctorReindex_app (n : ℕ) (σ : Equiv.Perm (Fin n))
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (curvePseudofunctorReindex n σ).app b =
      (MarkedCurveSections.reindexCurveFunctor σ b.as.unop).toCatHom := by
  unfold curvePseudofunctorReindex
  rfl

end HodgeAtoms.Stack
