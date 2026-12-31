module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_omega_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePushforwardChartRestriction

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

theorem qrrCover_pointLine {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {C : Scheme.{0}} (L : StackInGroupoids.Hom (schemeStack C) X)
    (E : StackFiniteLocallyFreeModule X) (N : InvertibleSheaf C)
    (M : SheafOfModules.{1} (structureSheaf X.toSchPseudofunctor))
    (e : stackFiniteLocallyFree_toEtale E ≅ M)
    (h : Nonempty (rationalSectionPullbackTarget L (schemeStack_isDeligneMumford C) hX M ≅
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack C)).inv).obj
        ((normalChartEtaleModule C).obj N.obj))) :
    Nonempty ((E.pullback (schemePointObject L)).obj ≅ N.obj) := by
  let hC := schemeStack_isDeligneMumford C
  have b := (stackFiniteLocallyFree_toEtale_pullback_iso L hX hC E).some.symm ≪≫
    rationalSectionPullbackTarget_mapIso L hC hX e ≪≫ h.some
  have hN := N.property
  have hcomp : SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack C)).inv ⋙
      SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack C)).hom = 𝟭 _ := by
    rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.hom_inv_id]
    rfl
  have a := (SheafOfModules.restrictScalars.{1}
    (structureSheafComparison (schemeStack C)).hom).mapIso b
  rw [← Functor.comp_obj, hcomp, Functor.id_obj] at a
  exact stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule C hC
    (stackFiniteLocallyFree_pullback L E) N.obj ⟨inferInstance, inferInstance⟩ a

end HodgeAtoms
