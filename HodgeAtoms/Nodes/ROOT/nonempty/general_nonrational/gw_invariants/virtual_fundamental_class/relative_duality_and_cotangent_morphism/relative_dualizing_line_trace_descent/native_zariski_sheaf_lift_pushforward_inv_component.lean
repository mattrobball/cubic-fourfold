module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_pointwise_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_sectionwise_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_target_sectionwise_smul
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- On each lifted open, the reverse comparison identifies the direct-image module
with the native module of the scheme-theoretic direct image by the identity on sections. -/
@[blueprint "native_zariski_sheaf_lift_pushforward_inv_component"]
theorem nativeZariskiSheafLift_pushforward_inv_component {X S : Scheme.{u}} (f : X ⟶ S) :
    ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ),
      ∃ e :
          Iso (((nativeZariskiSheafLift X ⋙
              moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U)
            (((Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S).obj M).val.obj U),
        ∀ s, HEq (e.hom s) s := by
  intro M U
  obtain ⟨e, he⟩ := zariskiLiftedModuleDirectImage_pointwise_iso f M U
  have hsmul := zariskiLiftedModuleDirectImage_sectionwise_smul f M U
  let A := (((nativeZariskiSheafLift X ⋙
    moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U)
  let B := (((Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S).obj M).val.obj U)
  let φ := e.toAddCommGrpIso
  refine ⟨ModuleCat.isoMk φ ?_, ?_⟩
  · intro r
    apply AddCommGrpCat.ext
    intro x
    change (B.smul r).asHom (e x) = e ((A.smul r).asHom x)
    have hx : e x = x := eq_of_heq (he x)
    have hxdn := congrArg ULift.down hx
    have hxsmul : e ((A.smul r).asHom x) = (A.smul r).asHom x :=
      eq_of_heq (he ((A.smul r).asHom x))
    rw [hxsmul]
    have htarget := zariskiLiftedModuleDirectImage_target_sectionwise_smul f M U r (e x)
    rw [hxdn] at htarget
    have hpush := TauCeti.AlgebraicGeometry.pushforward_obj_smul f M
      (U := AsSmall.down.obj U.unop)
      ((r : ULift.{u+1} ((S.ringCatSheaf.obj.obj
        (Opposite.op (AsSmall.down.obj U.unop))) : Type u)).down)
      ((e x : ULift.{u+1} ((((Scheme.Modules.pushforward f).obj M).val.obj
        (Opposite.op (AsSmall.down.obj U.unop))) : Type u)).down)
    have hpushLift := congrArg ULift.up hpush
    rw [hxdn] at hpushLift
    exact htarget.trans (hpushLift.trans ((hsmul r x).symm))
  · intro s
    change HEq (e s) s
    exact he s

end HodgeAtoms.SchemeEtaleZariski
