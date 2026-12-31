module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_bundle_pullback
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.isZero_ihom_of_isZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
import StacksFrontier.Deformation.ToposThickening.TrivializedThickeningComparison
import StacksFrontier.Cotangent.SheavesOfRings.RingedToposTransitivityTriangleDerived
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flf_dual_pullback
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_realization
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.def.qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.Stack

set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
open scoped MonoidalCategory ZeroObject



set_option backward.isDefEq.respectTransparency false
/-- Evaluation via a power projection gives exactly the dual of the pulled cotangent module. -/
theorem bigJFixed_node_evaluation {F : Scheme.{0}} {U T : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hT : IsDeligneMumford T)
    (p : StackInGroupoids.Hom U T) (q : StackInGroupoids.Hom T (schemeStack F))
    (ev : StackInGroupoids.Hom U (schemeStack F))
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor)
      (G := (schemeStack F).toSchPseudofunctor)) (p.vcomp q) ev)
    (V : FiniteLocallyFreeSheaf F) (E : StackFiniteLocallyFreeModule (schemeStack F))
    (he : Nonempty (EtaleOf E ≅ (normalChartEtaleModule F).obj V.obj)) :
    let P := (normalChartEtaleModule F).obj V.dual.obj
    let N := stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback q E)
    FLF[P] ∧ Nonempty (EtaleOf N ≅ ((dmModulePullback ev (schemeStack_isDeligneMumford F) hU).obj P).dual) := by
  have eq := hom_schemeStack_eq_of_iso c
  subst ev
  intro P N
  have hp := SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F V.dual
  refine ⟨hp,?_⟩
  let hF := schemeStack_isDeligneMumford F
  obtain ⟨a⟩ := bigJFixed_etale_bundle_pullback p hT hU (stackFiniteLocallyFree_pullback q E)
  obtain ⟨b⟩ := bigJFixed_etale_bundle_pullback q hF hT E
  obtain ⟨d⟩ := bigJFixed_dual_realization F V.dual
  obtain ⟨e⟩ := bigJFixed_flf_dual_pullback (p.vcomp q) hF hU P hp
  let j : V.obj ≅ V.dual.dual.obj :=
    { hom := (FiniteLocallyFreeSheaf.evalIso V).hom.hom
      inv := (FiniteLocallyFreeSheaf.evalIso V).inv.hom
      hom_inv_id := by
        have h := congrArg (fun f => f.hom) (FiniteLocallyFreeSheaf.evalIso V).hom_inv_id
        rw [ObjectProperty.FullSubcategory.comp_hom] at h
        exact h
      inv_hom_id := by
        have h := congrArg (fun f => f.hom) (FiniteLocallyFreeSheaf.evalIso V).inv_hom_id
        rw [ObjectProperty.FullSubcategory.comp_hom] at h
        exact h }
  let u : EtaleOf E ≅ P.dual := he.some ≪≫ (normalChartEtaleModule F).mapIso j ≪≫ d
  exact ⟨a.symm ≪≫ (dmModulePullback p hT hU).mapIso b.symm ≪≫
    (dmModulePullbackComp p q hU hT hF).app _ ≪≫
    (dmModulePullback (p.vcomp q) hF hU).mapIso u ≪≫ e⟩
end HodgeAtoms.Stack
