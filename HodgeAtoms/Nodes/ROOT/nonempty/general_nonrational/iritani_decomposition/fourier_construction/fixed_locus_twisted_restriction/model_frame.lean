module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.terminal_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- A scheme frame can be realized as a frame of the étale line with
its prescribed value through the given Zariski model. -/
theorem bigJFixed_model_frame (U : Scheme.{0}) (N : U.Modules)
    (x : Γ(N, ⊤)) (hx : IsIso (N.unitHomEquivTop.symm x))
    (M : DifferentialStackModules (schemeStack U))
    (model : uliftModulePresheaf.{1} U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf U M)
    (θ : (normalChartEtaleModule U).obj N ≅ M) :
    let F := (schemeStack U).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let T := (zariskiRestrictionSiteFunctor F U chart.v chart.isEtale).obj ⊤
    let A := (structureSheafCommRing F).obj.obj (op T)
    IsTerminal T → ∃ e : 𝟙_ (DifferentialStackModules (schemeStack U)) ≅ M,
      e.hom.val.app (op T) (1 : A) = cast (etaleZariskiDirectImage_obj_eq_top U M ⊤)
        (model.hom.app (op ⊤) (ULift.up x)) := by
  intro F chart T A ht
  let H := normalChartEtaleModule U
  have : (nativeZariskiModuleLift U).Monoidal := (nativeZariskiModuleLift_monoidal_exists U).choose
  have : (Sheaf.modulePullback.{1} _ _ (etaleZariskiRingedToposMorphism U)).Monoidal :=
    Sheaf.modulePullbackMonoidal.{1} _ _ (etaleZariskiRingedToposMorphism U)
  let b := Functor.Monoidal.εIso H ≪≫ H.mapIso (asIso (N.unitHomEquivTop.symm x)) ≪≫ θ
  let y : M.val.obj (op T) := model.hom.app (op ⊤) (ULift.up x)
  refine bigJFixed_terminal_frame (structureSheafCommRing F) ht M b y ?_
  intro z
  let V := schemeEtaleZariskiModulePresheaf U M
  let z' : V.obj (op ⊤) := z
  let w := (model.inv.app (op ⊤) z').down
  let f := N.unitHomEquivTop.symm x
  let r : Γ(U, ⊤) := (inv f).val.app (op ⊤) w
  have hw : r • x = w := by
    have h := Scheme.Modules.unitHomEquivTop_symm_val_app N x ⊤ r
    rw [show (⊤ : U.Opens).leTop = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id] at h
    refine h.symm.trans ?_
    change (inv f ≫ f).val.app (op ⊤) w = w
    rw [IsIso.inv_hom_id]
    rfl
  let a : (ringCatSheaf (structureSheafCommRing F)).obj.obj (op T) :=
    (toSheafify (etaleTopology F) (structurePresheaf F)).app (op T)
      ((representedGlobalSectionsEvaluation (⊤ : U.Opens).toScheme).symm ((⊤ : U.Opens).ι.appTop r))
  refine ⟨a, ?_⟩
  have he : a • y = (show M.val.obj (op T) from
      (show U.ringCatSheaf.obj.obj (op ⊤) from r) • (show V.obj (op ⊤) from y)) :=
    (etaleZariskiDirectImage_smul U M (op (AsSmall.up.obj ⊤)) (ULift.up r) y).symm
  refine he.trans ?_
  change (show U.ringCatSheaf.obj.obj (op ⊤) from r) • (model.hom.app (op ⊤) (ULift.up x)) = z'
  rw [← map_smul]
  change model.hom.app (op ⊤) (ULift.up (r • x)) = z'
  rw [hw]
  change (model.inv ≫ model.hom).app (op ⊤) z' = z'
  rw [model.inv_hom_id]
  rfl

end HodgeAtoms
