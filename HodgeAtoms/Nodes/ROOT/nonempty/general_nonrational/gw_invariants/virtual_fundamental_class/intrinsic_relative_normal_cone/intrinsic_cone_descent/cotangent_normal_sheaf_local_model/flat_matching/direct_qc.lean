module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.liftQC
public section
open HodgeAtoms.SchemeEtaleZariski
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartFlatZariskiQc (U : Scheme.{0}) (N : QuasicoherentSheaf U)
    (E : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj N.obj.val ≅
      schemeEtaleZariskiModulePresheaf U E) :
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).obj E).IsQuasicoherent := by
  let dir := Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)
  let A := ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} U).1
  let op' (W : (AsSmall.{1} U.Opens)ᵒᵖ) : U.Opensᵒᵖ := op (AsSmall.equiv.inverse.obj W.unop)
  let L (W : (AsSmall.{1} U.Opens)ᵒᵖ) :
      ((nativeZariskiPresheafLift U).obj N.obj).obj W ≃ₗ[A.obj.obj W]
        ((PresheafOfModules.restrictScalars (𝟙 A.obj)).obj (dir.obj E).val).obj W :=
    { toFun := fun x => r.hom.app (op' W) x
      invFun := fun y => r.inv.app (op' W) y
      left_inv := fun x => by
        have h := congrArg (fun f => f.app (op' W)) r.hom_inv_id
        exact ConcreteCategory.congr_hom h x
      right_inv := fun x => by
        have h := congrArg (fun f => f.app (op' W)) r.inv_hom_id
        exact ConcreteCategory.congr_hom h x
      map_add' := fun x y => (r.hom.app (op' W)).hom.map_add x y
      map_smul' := fun a x => (r.hom.app (op' W)).hom.map_smul a.down x }
  let α : (nativeZariskiPresheafLift U).obj N.obj ≅
      (PresheafOfModules.restrictScalars (𝟙 A.obj)).obj (dir.obj E).val :=
    PresheafOfModules.isoMk (fun W => (L W).toModuleIso) (by
      intro W V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact PresheafOfModules.naturality_apply r.hom (AsSmall.equiv.inverse.map i.unop).op x)
  let i : (nativeZariskiModuleLift U).obj N.obj ≅ dir.obj E :=
    (PresheafOfModules.sheafification (𝟙 A.obj)).mapIso α ≪≫
      (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 A.obj)).counit).app (dir.obj E)
  obtain ⟨⟨q⟩⟩ := nativeZariskiLift_qc_of_qc U N.obj N.property
  exact (q.ofIsIso i.hom).isQuasicoherent

end HodgeAtoms.Stack.CotangentLocal
