module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_to_stack_module.point_pentagon.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

unseal dmModulePullback in
/-- Test transport is composition of DM pullbacks followed by the inverse
of the pullback comparison for the specified arrow of test points. -/
theorem dmPointPullbackIso_comp_eq {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {z w : Y.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ w)
    (M : SheafOfModules.{u+1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor))) :
    (dmPointPullbackIso hY a M).hom =
      (dmModulePullbackComp (schemeStackMap a.base) (projectiveBundlePoint w)
        (schemeStack_isDeligneMumford z.base) (schemeStack_isDeligneMumford w.base) hY).hom.app M ≫
      (etalePullbackTwoIso hY (schemeStack_isDeligneMumford z.base)
        (projectiveBundlePointIso a)).inv.app M := by
  have ht := Sheaf.modulePullbackTwoIso_trans
    (etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford z.base)
      (projectiveBundlePointIso a))
    (etaleRingedToposCompositionIso (projectiveBundlePoint w) (schemeStackMap a.base)
      hY (schemeStack_isDeligneMumford w.base) (schemeStack_isDeligneMumford z.base))
  rw [dmPointPullbackIso_hom, dmPointEtaleIso_def, ht,
    dmModulePullbackComp_eq_etaleModuleCompIso, etaleModuleCompIso_eq, etalePullbackTwoIso_eq]
  simp only [Iso.trans_inv, Iso.symm_hom, NatIso.trans_app, NatTrans.comp_app, Category.assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end HodgeAtoms.Stack
