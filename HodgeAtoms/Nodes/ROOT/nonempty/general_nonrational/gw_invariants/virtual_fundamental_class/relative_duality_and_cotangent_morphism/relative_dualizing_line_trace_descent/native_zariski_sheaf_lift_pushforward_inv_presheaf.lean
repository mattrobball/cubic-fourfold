module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift_pushforward_inv_component

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The pointwise reverse comparisons assemble into an isomorphism of underlying
module presheaves between the ringed-topos direct image (along the lifted ringed
Zariski topos morphism of `f`) of the lifted sheaf and the lifted sheaf of the
scheme-theoretic direct image, preserving each section. -/
@[blueprint "native_zariski_sheaf_lift_pushforward_inv_presheaf"]
theorem nativeZariskiSheafLift_pushforward_inv_presheaf {X S : Scheme.{u}} (f : X ⟶ S) :
    ∃ β : ∀ (M : X.Modules),
        Iso ((nativeZariskiSheafLift X ⋙
            moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val
          ((Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S).obj M).val,
      ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
        (s : ((nativeZariskiSheafLift X ⋙
          moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U),
        HEq ((β M).hom.app U s) s := by
  have hComponent := nativeZariskiSheafLift_pushforward_inv_component f
  refine ⟨fun M => PresheafOfModules.isoMk (fun U => (hComponent M U).choose) ?_,
    fun M U s => (hComponent M U).choose_spec s⟩
  intro V W g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [CategoryTheory.ConcreteCategory.comp_apply, ModuleCat.restrictScalars.map_apply]
  rw [eq_of_heq ((hComponent M W).choose_spec
    (((nativeZariskiSheafLift X ⋙ moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.map g x))]
  rw [eq_of_heq ((hComponent M V).choose_spec x)]
  rfl

end HodgeAtoms.SchemeEtaleZariski
