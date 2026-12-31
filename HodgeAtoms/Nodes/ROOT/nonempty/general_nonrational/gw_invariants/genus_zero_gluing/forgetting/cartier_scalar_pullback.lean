module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_chart_site
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Identify the two actions of chart functions. -/
theorem forgettingCartier_chart_ring {X : StackInGroupoids.{u}}
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (e : W.object.V.obj ≅ yoneda.obj W.U) (he : e.hom = W.chart.hom.hom)
    (r : Γ(W.U, ⊤)) :
    chartRingSection X W.object ((globalFunctionsEquivOfIso e).symm r) = dmChartFunction W r := by
  rw [chartRingSection_eq, dmChartFunction_def, ← he]
  refine congrArg _ ((globalFunctionsEquivOfIso e).injective ?_)
  rw [RingEquiv.apply_symm_apply, globalFunctionsEquivOfIso_apply]
  change r = representedGlobalSectionsEvaluation W.U (globalFunctionsMap e.inv
    (globalFunctionsMap e.hom ((representedGlobalSectionsEvaluation W.U).symm r)))
  rw [globalFunctionsMap_comp_apply, e.inv_hom_id, globalFunctionsMap_id_apply,
    RingEquiv.apply_symm_apply]

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling the line map through a marking or a further base change pulls
the multiplier back by the associated map of scheme charts. -/
theorem forgettingCartier_scalar_pullback {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (V : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op V.object))
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (f : M ⟶ N) (m : M.val.obj (op W.object)) (n : N.val.obj (op W.object))
    (r : Γ(W.U, ⊤)) (h : f.val.app (op W.object) m = dmChartFunction W r • n) :
    ((dmModulePullback i hX hF).map f).val.app (op V.object)
        (etaleSectionPullbackPub i hX hF M W.object V.object a m) =
      dmChartFunction V ((relativeChartMap i hF hX V W a).appTop r) •
        etaleSectionPullbackPub i hX hF N W.object V.object a n := by
  let eV : V.object.V.obj ≅ yoneda.obj V.U :=
    ⟨V.chart.hom.hom, V.chart.inv.hom, congrArg InducedCategory.Hom.hom V.chart.hom_inv_id,
      by exact congrArg (fun φ : AlgSpace.ofScheme.obj V.U ⟶ AlgSpace.ofScheme.obj V.U => φ.hom) V.chart.inv_hom_id⟩
  let eW : W.object.V.obj ≅ yoneda.obj W.U :=
    ⟨W.chart.hom.hom, W.chart.inv.hom, congrArg InducedCategory.Hom.hom W.chart.hom_inv_id,
      by exact congrArg (fun φ : AlgSpace.ofScheme.obj W.U ⟶ AlgSpace.ofScheme.obj W.U => φ.hom) W.chart.inv_hom_id⟩
  have hs : globalFunctionsMap a.1.hom ((globalFunctionsEquivOfIso eW).symm r) =
      (globalFunctionsEquivOfIso eV).symm ((relativeChartMap i hF hX V W a).appTop r) := by
    apply (globalFunctionsEquivOfIso eV).injective
    refine (globalFunctionsEquivOfIso_naturality eV eW a.1.hom _
      (relativeChartMap_yonedaMap i hF hX V W a) _).trans ?_
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  refine (etaleSectionPullbackPub_naturality_pub i hX hF f W.object V.object a m).symm.trans ?_
  rw [h, ← forgettingCartier_chart_ring W eW rfl, etaleSectionPullbackPub_smul, hs,
    forgettingCartier_chart_ring V eV rfl]

end HodgeAtoms.Stack
