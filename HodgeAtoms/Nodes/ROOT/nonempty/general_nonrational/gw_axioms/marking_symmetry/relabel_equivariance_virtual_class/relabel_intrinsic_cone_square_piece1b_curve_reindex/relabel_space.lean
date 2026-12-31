module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- Reindexing the markings of a curve morphism does not change its underlying total-space
map. -/
lemma reindexCurveFunctor_map_familyHom_left_hom (n : ℕ) (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) {X Y : MarkedCurveSections.Curve n T}
    (φ : X ⟶ Y) :
    (MarkedCurveSections.familyHom
      (((MarkedCurveSections.reindexCurveFunctor σ T).map φ).hom)).left.hom =
      eqToHom ((congrArg (fun Z : MarkedCurveSections.Family n T =>
            (MarkedCurveSections.familyOf Z).space.left.obj)
          (MarkedCurveSections.reindexCurveFunctor_obj_obj σ T X)).trans
        (congrArg (fun S => S.left.obj)
          (MarkedCurveSections.reindexFamilyFunctor_obj_space σ T X.obj))) ≫
      (MarkedCurveSections.familyHom φ.hom).left.hom ≫
      eqToHom ((congrArg (fun Z : MarkedCurveSections.Family n T =>
            (MarkedCurveSections.familyOf Z).space.left.obj)
          (MarkedCurveSections.reindexCurveFunctor_obj_obj σ T Y)).trans
        (congrArg (fun S => S.left.obj)
          (MarkedCurveSections.reindexFamilyFunctor_obj_space σ T Y.obj))).symm := by
  rw [MarkedCurveSections.reindexCurveFunctor_map_hom]
  rw [familyHom_comp_left_hom_aux, familyHom_comp_left_hom_aux]
  rw [familyHom_eqToHom_aux, familyHom_eqToHom_aux]
  rw [reindexFamilyFunctor_map_familyHom_left_hom_aux]
  simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Category.assoc]

end HodgeAtoms.Stack
