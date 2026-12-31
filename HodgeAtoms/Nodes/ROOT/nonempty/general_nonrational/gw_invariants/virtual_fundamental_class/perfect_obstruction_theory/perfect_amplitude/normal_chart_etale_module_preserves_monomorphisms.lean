module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_is_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_pullback_preserves_monomorphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- Realizing native scheme modules on the small étale site of the scheme preserves
monomorphisms. -/
@[blueprint "normal_chart_etale_module_preserves_monomorphisms"]
theorem normalChartEtaleModule_preservesMonomorphisms (X : Scheme.{u}) :
    (normalChartEtaleModule X).PreservesMonomorphisms := by
  let Z := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let E := structureSheafCommRing (schemeStack X).toSchPseudofunctor
  let φ := etaleZariskiRingedToposMorphism X
  let eZ : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X) ≌
      SheafOfModules.{u + 1} (ringCatSheaf Z) :=
    sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} X).2
  let eE : SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor) ≌
      SheafOfModules.{u + 1} (ringCatSheaf E) :=
    sheafRestrictEquiv (structureSheafComparison (schemeStack X))
  have isoR : eE.inverse ⋙ (etaleZariskiModuleAdjunction X).2.1 ≅
      Sheaf.moduleDirectImage φ ⋙ eZ.inverse :=
    Classical.choice (etaleZariskiModuleAdjunction_unit_aux_right X)
  have isoL : (etaleZariskiModuleAdjunction X).1 ⋙ eE.functor ≅
      eZ.functor ⋙ Sheaf.modulePullback.{u + 1} Z E φ :=
    Adjunction.leftAdjointUniq
      (((etaleZariskiModuleAdjunction X).2.2.comp eE.toAdjunction).ofNatIsoRight isoR)
      (eZ.toAdjunction.comp (modulePullbackDirectImageAdjunction Z E φ))
  have isoP : eZ.inverse ⋙ (etaleZariskiModuleAdjunction X).1 ⋙ eE.functor ≅
      Sheaf.modulePullback.{u + 1} Z E φ :=
    Functor.isoWhiskerLeft eZ.inverse isoL ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eZ.counitIso _ ≪≫ Functor.leftUnitor _
  have := etaleZariskiPullback_preservesMonomorphisms X
  have : (Sheaf.modulePullback.{u + 1} Z E φ).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms.of_iso isoP
  have : (nativeZariskiModuleLift X).PreservesMonomorphisms := by
    have := (nativeZariskiModuleLift_exact X).2.1
    infer_instance
  exact inferInstanceAs
    (nativeZariskiModuleLift X ⋙ Sheaf.modulePullback.{u + 1} Z E φ).PreservesMonomorphisms

end HodgeAtoms.Stack
