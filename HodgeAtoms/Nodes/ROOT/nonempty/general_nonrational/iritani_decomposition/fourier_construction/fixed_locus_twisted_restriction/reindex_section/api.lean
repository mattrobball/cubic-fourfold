module

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamilies
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
import all HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.projection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.projection.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.universal_curve_relabel.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

/-- A morphism to the relabelled universal curve carries its extra section
to the original section after the canonical comparison of total spaces. -/
theorem bigJFixed_reindex_section {n : ℕ} (σ : Equiv.Perm (Fin n)) {T : Scheme.{0}}
    (y x : Curve n T)
    (f : y ⟶ ((curvePseudofunctorReindex n σ).app ⟨op T⟩).toFunctor.obj x)
    {z : Family n T} (k : ((projection n).app ⟨op T⟩).toFunctor.obj x ⟶ z) :
    y.val.section_.hom ≫
      (familyHom (((projection n).app ⟨op T⟩).toFunctor.map f ≫
        ((curveReindex_projection_iso n σ).hom.as.app ⟨op T⟩).toNatTrans.app x ≫
        ((markedCurveStackReindex n σ).app ⟨op T⟩).toFunctor.map k)).left.hom ≫
      eqToHom (congrArg (fun O => O.left.obj) (familyOf_markedCurveStackReindex_space σ z)) =
    x.val.section_.hom ≫ (familyHom k).left.hom := by
  have hs : y.val.section_.hom ≫ (familyHom f.hom).left.hom = x.val.section_.hom :=
    congrArg (fun s => s.section_.hom) f.map_val
  have hp : ((curveReindex_projection_iso n σ).hom.as.app ⟨op T⟩).toNatTrans.app x = 𝟙 _ := rfl
  erw [hp, Category.id_comp, familyHom_comp_left_hom_aux, familyHom_markedCurveStackReindex_map]
  simp only
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun v => v ≫ (familyHom k).left.hom) hs)

end HodgeAtoms.Stack
