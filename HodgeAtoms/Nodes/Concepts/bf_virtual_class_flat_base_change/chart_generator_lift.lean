module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.ulift_module_presheaf

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

variable {X : Scheme.{u}} {N : X.Modules}
  {A : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))}

theorem exists_chartModuleLift_inv
    (r : schemeEtaleZariskiModulePresheaf X A ⟶ uliftModulePresheaf.{u+1} X.ringCatSheaf.obj N.val) :
    ∃ δ : (moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj A ⟶ (nativeZariskiSheafLift X).obj N,
      ∀ (W : X.Opens) (s : (schemeEtaleZariskiModulePresheaf X A).obj (op W)),
        δ.val.app (op (AsSmall.equiv.functor.obj W)) s = r.app (op W) s := by
  let e : X.Opens ≌ AsSmall.{u+1} X.Opens := AsSmall.equiv
  let k := Functor.whiskerLeft e.inverse.op ((PresheafOfModules.toPresheaf _).map r)
  refine ⟨⟨PresheafOfModules.homMk k ?_⟩, fun _ _ => rfl⟩
  intro W a s
  exact (r.app (e.inverse.op.obj W)).hom.map_smul a.down s

theorem exists_chartModuleLift_hom
    (r : uliftModulePresheaf.{u+1} X.ringCatSheaf.obj N.val ⟶ schemeEtaleZariskiModulePresheaf X A) :
    ∃ δ : (nativeZariskiSheafLift X).obj N ⟶ (moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj A,
      ∀ (W : X.Opens) (s : N.val.obj (op W)),
        δ.val.app (op (AsSmall.equiv.functor.obj W)) (ULift.up s) = r.app (op W) (ULift.up s) := by
  let e : X.Opens ≌ AsSmall.{u+1} X.Opens := AsSmall.equiv
  let k := Functor.whiskerLeft e.inverse.op ((PresheafOfModules.toPresheaf _).map r)
  refine ⟨⟨PresheafOfModules.homMk k ?_⟩, fun _ _ => rfl⟩
  intro W a s
  exact (r.app (e.inverse.op.obj W)).hom.map_smul a.down s

end HodgeAtoms.Stack
