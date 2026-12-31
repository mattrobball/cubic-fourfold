module

public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import all HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.etale_to_carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Restriction to the small étale site detects equality of Cartesian maps.
Pull back to each scheme point and evaluate on its identity chart. -/
theorem stackFiniteLocallyFree_toEtaleMap_injective {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (M N : StackFiniteLocallyFreeModule X) :
    Function.Injective (stackFiniteLocallyFree_toEtaleMap (M₀ := M) (M₁ := N)) := by
  intro f g h
  have pull {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) X) :
      stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap t f) =
      stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap t g) := by
    have hT := schemeStack_isDeligneMumford T
    haveI := stackFiniteLocallyFree_etalePullbackComparison_iso t hX hT M
    apply (sheafRestrictEquiv.{u+1} (structureSheafComparison (schemeStack T))).functor.map_injective
    apply (cancel_epi (stackFiniteLocallyFree_etalePullbackComparison t hX hT M)).mp
    exact (stackFiniteLocallyFree_etalePullbackComparison_naturality t hX hT f).symm.trans
      (by rw [h]; exact stackFiniteLocallyFree_etalePullbackComparison_naturality t hX hT g)
  have chart {Y : StackInGroupoids.{u}} {A B : StackFiniteLocallyFreeModule Y}
      (d e : A.carrier ⟶ B.carrier)
      (he : stackFiniteLocallyFree_toEtaleMap d = stackFiniteLocallyFree_toEtaleMap e)
      (c : SchemeChartEtaleObjectData Y.toSchPseudofunctor) :
      d.val.app (op (etaleElemToCoGroth c.object (schemeChartElement c))) =
      e.val.app (op (etaleElemToCoGroth c.object (schemeChartElement c))) := by
    let V := op c.object
    apply ModuleCat.hom_ext
    ext x
    obtain ⟨s, rfl⟩ := (evalAtSchemeChartAddEquiv A.carrier c).surjective x
    have ev (a : A.carrier ⟶ B.carrier) :
        ((stackFiniteLocallyFree_toEtaleMap a).val.app V).hom
          (stackFiniteLocallyFree_toEtaleSection A V s) =
        stackFiniteLocallyFree_toEtaleSection B V
          ((stackFiniteLocallyFree_toEtalePresheafMap a).app V s) := by
      apply stackFiniteLocallyFree_toEtaleMap_section a V s
      exact fun j => (stackFiniteLocallyFree_toEtalePresheafMap_app_apply a V s j).symm
    have hd := ev d
    rw [he] at hd
    have eq := (stackFiniteLocallyFree_toEtaleSection_bijective B V).1 (hd.symm.trans (ev e))
    rw [evalAtSchemeChartAddEquiv_apply]
    exact (stackFiniteLocallyFree_toEtalePresheafMap_app_apply d V s (schemeChartElement c)).symm.trans
      ((congrArg (fun z : ModuleCat.sectionsSubmodule (etaleSectionsFunctor B.carrier c.object) =>
        z.1 (schemeChartElement c)) eq).trans
          (stackFiniteLocallyFree_toEtalePresheafMap_app_apply e V s (schemeChartElement c)))
  have pt {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) X) :
      f.val.app (op (schemePointObject t)) = g.val.app (op (schemePointObject t)) := by
    let c : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor :=
      (schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))
    let y := etaleElemToCoGroth c.object (schemeChartElement c)
    have hy : (Pseudofunctor.CoGrothendieck.map t).obj y = schemePointObject t := by
      dsimp only [y]
      rw [schemeChartElement_eq]
      change (⟨T, (t.app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T ≫ 𝟙 T)))⟩ : X.toSchPseudofunctor.CoGrothendieck) = _
      rw [Category.id_comp]
      rfl
    rw [← hy]
    exact chart _ _ (pull t) c
  apply SheafOfModules.hom_ext
  apply (PresheafOfModules.toPresheaf _).map_injective
  apply NatTrans.ext
  funext x
  obtain ⟨t, m, n, _, _, hmn, hnm⟩ := exists_schemePointObject_of_point x.unop
  let i := (⟨m, n, hmn, hnm⟩ : x.unop ≅ schemePointObject t).op
  let α := (PresheafOfModules.toPresheaf _).map f.val
  let β := (PresheafOfModules.toPresheaf _).map g.val
  have hi : α.app (op (schemePointObject t)) = β.app (op (schemePointObject t)) := by
    ext z
    change (f.val.app _).hom z = (g.val.app _).hom z
    rw [pt t]
  apply (cancel_epi (M.carrier.val.presheaf.map i.hom)).mp
  exact (α.naturality i.hom).trans (by rw [hi]; exact (β.naturality i.hom).symm)

end HodgeAtoms.Stack
