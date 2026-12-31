module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

/-- Descend a direct-image isomorphism between étale realizations to the native
Zariski modules by applying the change-of-topology direct image on the base. -/
theorem nativePushforwardIso_of_etaleDirectImageIso {X S : Scheme.{0}} (f : X ⟶ S)
    (E : FiniteLocallyFreeSheaf X) (N : FiniteLocallyFreeSheaf S)
    (e : (normalChartEtaleModule S).obj N.obj ≅
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X))).obj
        ((normalChartEtaleModule X).obj E.obj)) :
    Nonempty (N.obj ≅ (Scheme.Modules.pushforward f).obj E.obj) := by
  let εS := etaleZariskiRingedToposMorphism S
  let εX := etaleZariskiRingedToposMorphism X
  let fZ := zariskiLiftedRingedToposMorphism.{0,1} f
  let fE := inducedEtaleRingedToposMorphism (schemeStackMap f)
    (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
  let A := (normalChartEtaleModule X).obj E.obj
  have unitIso (T : Scheme.{0}) (B : FiniteLocallyFreeSheaf T) :
      Nonempty ((nativeZariskiModuleLift T).obj B.obj ≅
        (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj
          ((normalChartEtaleModule T).obj B.obj)) := by
    have h := etaleZariskiQcUnitIsIso T ((nativeZariskiModuleLift T).obj B.obj)
      (nativeZariskiModuleLift_isQuasicoherent B.obj B.property)
    exact ⟨@asIso _ _ _ _ _ h⟩
  obtain ⟨uS⟩ := unitIso S N
  obtain ⟨uX⟩ := unitIso X E
  let sq := (Sheaf.moduleDirectImageCompIso εS fE).app A ≪≫
    (Sheaf.moduleDirectImageTwoIso (schemeEtaleZariskiRingedSquare f).choose).app A ≪≫
    (Sheaf.moduleDirectImageCompIso fZ εX).symm.app A
  let c := (nativeZariskiModuleLift_pushforward f).choose.app E.obj
  haveI := (nativeZariskiModuleLift_full_and_faithful S).1
  haveI := (nativeZariskiModuleLift_full_and_faithful S).2
  exact ⟨(nativeZariskiModuleLift S).preimageIso (uS ≪≫
    (Sheaf.moduleDirectImage εS).mapIso e ≪≫ sq ≪≫
    (Sheaf.moduleDirectImage fZ).mapIso uX.symm ≪≫ c.symm)⟩

end HodgeAtoms.Stack
