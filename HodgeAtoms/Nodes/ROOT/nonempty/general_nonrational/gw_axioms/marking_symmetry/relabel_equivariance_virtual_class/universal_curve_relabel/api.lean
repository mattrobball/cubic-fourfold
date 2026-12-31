module

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamilies
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
import all HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.projection.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.universal_curve_relabel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.universal_curve_relabel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- On the inverse component of the relabelling projection isomorphism for the universal
prestable curve, the underlying map of total spaces is the canonical comparison between the
reindexed family and the original family. -/
theorem universalPrestableCurveRelabel_projection_iso_symm_app_inv_familyHom
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (S T : Scheme.{0}) (g : T ⟶ S)
    (c : MarkedCurveSections.Curve n T) :
    let a : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
    let d0c := (((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (universalPrestableCurveRelabel_projection_iso n σ S) a)).symm).app c)
    (MarkedCurveSections.familyHom d0c.inv).left.hom =
      eqToHom (by
        rfl :
        (MarkedCurveSections.familyOf
          ((((Over.forget S).op.toPseudofunctor.whiskerLeft (curvePseudofunctorReindex n σ) ≫
            (universalPrestableCurve n).projectionOver S).app a).toFunctor.obj c)).space.left.obj =
        (MarkedCurveSections.familyOf
          ((((universalPrestableCurve n).projectionOver S ≫
            (Over.forget S).op.toPseudofunctor.whiskerLeft (markedCurveStackReindex n σ)).app a).toFunctor.obj c)).space.left.obj) := by
  dsimp only
  have hcurve_hom (b : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      (curveReindex_projection_iso n σ).hom.as.app b = 𝟙 _ := by
    rfl
  have hd0_hom :
      (universalPrestableCurveRelabel_projection_iso n σ S).hom.as.app
        ⟨op (Over.mk g)⟩ = 𝟙 _ := by
    dsimp only [universalPrestableCurveRelabel_projection_iso]
    simp only [Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.whiskerLeftComp_hom_as_app,
      Pseudofunctor.whiskerLeftComp_inv_as_app,
      Pseudofunctor.whiskerLeft₂_as_app,
      hcurve_hom, Category.comp_id]
    exact Category.id_comp _
  have hd0c_inv :
      ((((CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (universalPrestableCurveRelabel_projection_iso n σ S)
        ⟨op (Over.mk g)⟩)).symm).app c).inv) = 𝟙 _ := by
    simp only [Iso.app_inv, Iso.symm_inv,
      CategoryTheory.Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, hd0_hom]
    rfl
  rw [hd0c_inv, familyHom_id_left_hom_aux]
  simp only [eqToHom_refl]

/-- Reindexing a large marked curve family by `σ` preserves its underlying total space. -/
theorem markedCurveFamiliesReindex_obj_space_left_obj
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : Scheme.{0})
    (x : (markedCurveFamilies n).obj ⟨op T⟩) :
    (((markedCurveFamiliesReindex n σ).app ⟨op T⟩).toFunctor.obj x).obj.of.space.left.obj =
      x.obj.of.space.left.obj := by
  rw [markedCurveFamiliesReindex_app, Functor.toCatHom_toFunctor,
    MarkedCurveSections.reindexFibreFunctor_obj]

/-- On a morphism of large marked curve families, reindexing the markings does not change the
underlying total-space map, up to the object comparisons. -/
theorem markedCurveFamiliesReindex_map_left_hom
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : Scheme.{0})
    {x y : (markedCurveFamilies n).obj ⟨op T⟩} (φ : x ⟶ y) :
    (((markedCurveFamiliesReindex n σ).app ⟨op T⟩).toFunctor.map φ).hom.iso.hom.1.left.hom =
      eqToHom (markedCurveFamiliesReindex_obj_space_left_obj n σ T x) ≫
        φ.hom.iso.hom.1.left.hom ≫
      eqToHom (markedCurveFamiliesReindex_obj_space_left_obj n σ T y).symm := by
  change ((MarkedCurveSections.reindexFibreFunctor σ T).map φ).hom.iso.hom.1.left.hom = _
  rw [MarkedCurveSections.reindexFibreFunctor_map_left_hom]

/-- On a morphism of marked curve families, reindexing the markings on the marked curve stack
does not change the underlying total-space map, up to the object comparisons. -/
theorem familyHom_markedCurveStackReindex_map
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (T : Scheme.{0})
    {x y : MarkedCurveSections.Family n T} (φ : x ⟶ y) :
    (MarkedCurveSections.familyHom
      (((markedCurveStackReindex n σ).app ⟨op T⟩).toFunctor.map φ)).left.hom =
      eqToHom (congrArg (fun S' => S'.left.obj)
        (familyOf_markedCurveStackReindex_space σ x)) ≫
        (MarkedCurveSections.familyHom φ).left.hom ≫
      eqToHom (congrArg (fun S' => S'.left.obj)
        (familyOf_markedCurveStackReindex_space σ y)).symm := by
  rw [familyHom_left_hom_aux, markedCurveStackReindex_app_map,
    shrinkHoms_inverse_map_functor_map]
  rw [markedCurveFamiliesReindex_map_left_hom, ← familyHom_left_hom_aux]

end HodgeAtoms.Stack
