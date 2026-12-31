module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_sectionwise_smul.api

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Read on the native section type, the scalar action of the lifted ringed-topos
direct image of the lifted sheaf is the universe lift of the native action of the
structure-sheaf map of `f`. -/
@[blueprint "zariski_lifted_module_direct_image_sectionwise_smul"]
theorem zariskiLiftedModuleDirectImage_sectionwise_smul {X S : Scheme.{u}} (f : X ⟶ S) :
    ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
      (r : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1).obj.obj U)
      (x : ((nativeZariskiSheafLift X ⋙
          moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U),
      (((r • x : ((nativeZariskiSheafLift X ⋙
          moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U) :
        ULift.{u+1} ((M.val.obj (Opposite.op
          ((Opens.map f.base).obj (AsSmall.down.obj U.unop))) : Type u))) =
        ULift.up
          (((M.val.obj (Opposite.op
              ((Opens.map f.base).obj (AsSmall.down.obj U.unop)))).smul
            ((f.toLRSHom.c.app (Opposite.op (AsSmall.down.obj U.unop))).hom
              ((r : ULift.{u+1} ((S.ringCatSheaf.obj.obj (Opposite.op
                (AsSmall.down.obj U.unop))) : Type u))).down)).asHom
            ((x : ULift.{u+1} ((M.val.obj (Opposite.op
              ((Opens.map f.base).obj (AsSmall.down.obj U.unop))) : Type u))).down))) :=
  zariskiLiftedModuleDirectImage_sectionwise_smul_aux f

end HodgeAtoms.SchemeEtaleZariski
