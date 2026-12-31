module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

theorem markingFunctor_reindex (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (T : Scheme.{0}) (Z : (markedCurveFamilies.{0} n).obj ⟨op T⟩) :
    let shr := ShrinkHoms.functor.{0} ((markedCurveFamilies.{0} n).obj ⟨op T⟩)
    let mark := fun i => MarkedCurveSections.markingFunctor n i T
    ((curvePseudofunctorReindex n σ).app ⟨op T⟩).toFunctor.obj
      ((mark (σ j)).obj (shr.obj Z)) =
        (mark j).obj (shr.obj (((markedCurveFamiliesReindex n σ).app ⟨op T⟩).toFunctor.obj Z)) := by
  rfl

end HodgeAtoms.Stack
