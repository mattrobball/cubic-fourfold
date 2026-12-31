module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift_pushforward_inv_presheaf

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The reverse sheaf direct-image comparison, characterized on sections. -/
@[blueprint "native_zariski_sheaf_lift_pushforward_inv"]
theorem nativeZariskiSheafLift_pushforward_inv {X S : Scheme.{u}} (f : X ⟶ S) :
    ∃ δ :
        nativeZariskiSheafLift X ⋙
            moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f) ⟶
          Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S,
      ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
        (s : ((nativeZariskiSheafLift X ⋙
          moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).obj M).val.obj U),
        HEq ((δ.app M).val.app U s) s := by
  dsimp only
  obtain ⟨β, hβ⟩ := nativeZariskiSheafLift_pushforward_inv_presheaf f
  refine ⟨
    { app := fun M => { val := (β M).hom }
      naturality := by
        intro M N g
        apply SheafOfModules.hom_ext
        ext U s
        change (β N).hom.app U
            (((nativeZariskiSheafLift X ⋙
              moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map g).val.app U s) =
          ((Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S).map g).val.app U
            ((β M).hom.app U s)
        rw [eq_of_heq (hβ N U
          (((nativeZariskiSheafLift X ⋙
            moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f)).map g).val.app U s))]
        rw [eq_of_heq (hβ M U s)]
        rfl }, ?_⟩
  intro M U s
  exact hβ M U s

end HodgeAtoms.SchemeEtaleZariski
