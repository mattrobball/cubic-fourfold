module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3.api


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.sheafificationUnit_tensor_tmul_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_pushforward_tensor_left_tmul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_pushforward_tensor_right_tmul
public section
open CategoryTheory MonoidalCategory AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
universe u

attribute [local irreducible] zariskiLiftedRingedToposMorphism
  CategoryTheory.Sheaf.modulePullback CategoryTheory.Sheaf.moduleDirectImage
  CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction
set_option backward.isDefEq.respectTransparency false

/-- Compatibility of the ordinary coefficient lift with the tensorator
of direct image on the two Zariski sites. -/
theorem nativeZariskiModuleLift_pushforward_tensor {C T : Scheme.{u}} (g : C ⟶ T)
    (M N : C.Modules) :
      let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} g
      nativeZariskiModuleLiftTensor T ((Scheme.Modules.pushforward g).obj M)
          ((Scheme.Modules.pushforward g).obj N) ≫
        (nativeZariskiModuleLift T).map
          (Functor.LaxMonoidal.μ (Scheme.Modules.pushforward g) M N) ≫
        (nativeZariskiModuleLift_pushforward g).choose.hom.app (M ⊗ N) =
      ((nativeZariskiModuleLift_pushforward g).choose.hom.app M ⊗ₘ
          (nativeZariskiModuleLift_pushforward g).choose.hom.app N) ≫
        moduleDirectImageLaxMonoidalMu φ
          ((nativeZariskiModuleLift C).obj M) ((nativeZariskiModuleLift C).obj N) ≫
        (moduleDirectImage φ).map (nativeZariskiModuleLiftTensor C M N) := by
  let J := nativeZariskiPresheafLift T
  let push := Scheme.Modules.pushforward g
  refine sheafificationUnit_tensor_tmul_ext
    (R := (zariskiLiftedCommRingSheaf.{u,u+1} T).1)
    (P := J.obj (push.obj M)) (Q := J.obj (push.obj N)) ?_
  intro U x y
  have hl := nativeZariskiModuleLift_pushforward_tensor_left_tmul g M N U x.down y.down
  have hr := nativeZariskiModuleLift_pushforward_tensor_right_tmul g M N U x.down y.down
  with_unfolding_all exact hl.trans hr.symm

end HodgeAtoms
