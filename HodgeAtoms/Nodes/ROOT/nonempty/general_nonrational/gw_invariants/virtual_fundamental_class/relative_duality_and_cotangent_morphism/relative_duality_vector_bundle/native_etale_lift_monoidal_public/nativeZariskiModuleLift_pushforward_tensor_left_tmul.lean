module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLiftTensor_tmul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiModuleLift_pushforward_map_app
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- On sections, the left side of the pushforward comparison for the native Zariski
module lift sends the tensor of sheafification units of sections of two pushed-forward
modules to the sheafification unit on the source scheme of the lifted forgetful tensor
comparison of those sections. -/
theorem nativeZariskiModuleLift_pushforward_tensor_left_tmul
    {C T : Scheme.{u}} (g : C ⟶ T) (M N : C.Modules)
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (x : ((Scheme.Modules.pushforward g).obj M).val.presheaf.obj
      (AsSmall.equiv.inverse.op.obj U))
    (y : ((Scheme.Modules.pushforward g).obj N).val.presheaf.obj
      (AsSmall.equiv.inverse.op.obj U)) :
    (((nativeZariskiModuleLiftTensor T ((Scheme.Modules.pushforward g).obj M)
        ((Scheme.Modules.pushforward g).obj N) ≫
      (nativeZariskiModuleLift T).map
        (Functor.LaxMonoidal.μ (Scheme.Modules.pushforward g) M N) ≫
      (nativeZariskiModuleLift_pushforward g).choose.hom.app (M ⊗ N)).val.app U)
      ((Functor.LaxMonoidal.μ
        (SheafOfModules.forget
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))
        ((nativeZariskiModuleLift T).obj ((Scheme.Modules.pushforward g).obj M))
        ((nativeZariskiModuleLift T).obj ((Scheme.Modules.pushforward g).obj N))).app U
        (((TauCeti.SheafOfModules.sheafificationForgetAdjunction
            (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).unit.app
            ((nativeZariskiPresheafLift T).obj ((Scheme.Modules.pushforward g).obj M))).app U
            (ULift.up x) ⊗ₜ[(zariskiLiftedCommRingSheaf.{u, u + 1} T).1.obj.obj U]
          ((TauCeti.SheafOfModules.sheafificationForgetAdjunction
            (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).unit.app
            ((nativeZariskiPresheafLift T).obj ((Scheme.Modules.pushforward g).obj N))).app U
            (ULift.up y)))) =
    ((TauCeti.SheafOfModules.sheafificationForgetAdjunction
        (zariskiLiftedCommRingSheaf.{u, u + 1} C).1).unit.app
        ((nativeZariskiPresheafLift C).obj (M ⊗ N))).app
      (((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse ⋙
        Opens.map g.base ⋙
        (AsSmall.equiv : C.Opens ≌ AsSmall.{u + 1} C.Opens).functor).op.obj U)
      (ULift.up ((Functor.LaxMonoidal.μ (SheafOfModules.forget C.ringCatSheaf) M N).app
        ((AsSmall.equiv : C.Opens ≌ AsSmall.{u + 1} C.Opens).inverse.op.obj
          (((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse ⋙
            Opens.map g.base ⋙
            (AsSmall.equiv : C.Opens ≌ AsSmall.{u + 1} C.Opens).functor).op.obj U))
        (x ⊗ₜ[C.sheaf.obj.obj
          ((AsSmall.equiv : C.Opens ≌ AsSmall.{u + 1} C.Opens).inverse.op.obj
            (((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse ⋙
              Opens.map g.base ⋙
              (AsSmall.equiv : C.Opens ≌ AsSmall.{u + 1} C.Opens).functor).op.obj U))] y))) := by
  let eC : C.Opens ≌ AsSmall.{u + 1} C.Opens := AsSmall.equiv
  let eT : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let F := eT.inverse ⋙ Opens.map g.base ⋙ eC.functor
  let RT := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let RC := (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
  let β := (nativeZariskiModuleLift_pushforward g).choose
  let μpush := Functor.LaxMonoidal.μ (Scheme.Modules.pushforward g) M N
  let JT := nativeZariskiPresheafLift T
  let JC := nativeZariskiPresheafLift C
  let MT := (Scheme.Modules.pushforward g).obj M
  let NT := (Scheme.Modules.pushforward g).obj N
  let ηT := (TauCeti.SheafOfModules.sheafificationForgetAdjunction RT).unit
  let ηC := (TauCeti.SheafOfModules.sheafificationForgetAdjunction RC).unit
  let W : T.Opensᵒᵖ := eT.inverse.op.obj U
  let z := (Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) MT NT).app W
    (x ⊗ₜ[T.sheaf.obj.obj W] y)
  let I := (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf RT))
      ((nativeZariskiModuleLift T).obj MT)
      ((nativeZariskiModuleLift T).obj NT)).app U
    ((ηT.app (JT.obj MT)).app U (ULift.up x) ⊗ₜ[RT.obj.obj U]
      (ηT.app (JT.obj NT)).app U (ULift.up y))
  have h1 := nativeZariskiModuleLiftTensor_tmul (T := T) MT NT U x y
  have hmap := nativeZariskiModuleLift_pushforward_map_app
    (X := C) (S := T) (f := g) (A := MT ⊗ NT) (M := M ⊗ N)
    (c := μpush) U (ULift.up z)
  have hηT_eq :
      ηT.app (JT.obj (MT ⊗ NT)) =
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf RT).obj)).unit.app (JT.obj (MT ⊗ NT)) :=
    TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app (R := RT)
      (P := JT.obj (MT ⊗ NT))
  have hηC_eq :
      ηC.app (JC.obj (M ⊗ N)) =
        (PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf RC).obj)).unit.app (JC.obj (M ⊗ N)) :=
    TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app (R := RC)
      (P := JC.obj (M ⊗ N))
  have hcomp :
      (((nativeZariskiModuleLiftTensor T MT NT ≫
          (nativeZariskiModuleLift T).map μpush ≫
          β.hom.app (M ⊗ N)).val.app U) I) =
        ((((nativeZariskiModuleLift T).map μpush ≫
            β.hom.app (M ⊗ N)).val.app U)
          (((nativeZariskiModuleLiftTensor T MT NT).val.app U) I)) := by
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app]
    rfl
  have hJmap :
      (JT.map μpush).app U (ULift.up z) =
        ULift.up (μpush.val.app W z) := rfl
  have hpush :
      μpush.val.app W z =
        (Functor.LaxMonoidal.μ (SheafOfModules.forget C.ringCatSheaf) M N).app
          (eC.inverse.op.obj (F.op.obj U))
          (x ⊗ₜ[C.sheaf.obj.obj (eC.inverse.op.obj (F.op.obj U))] y) := by
    have hp := SheafOfModules.pushforward_μ_app_tmul (F := Opens.map g.base)
      g.toRingCatSheafHom M N W x y
    exact hp
  calc
    (((nativeZariskiModuleLiftTensor T MT NT ≫
        (nativeZariskiModuleLift T).map μpush ≫
        β.hom.app (M ⊗ N)).val.app U) I)
        = ((((nativeZariskiModuleLift T).map μpush ≫
            β.hom.app (M ⊗ N)).val.app U)
          (((nativeZariskiModuleLiftTensor T MT NT).val.app U) I)) := hcomp
    _ = ((((nativeZariskiModuleLift T).map μpush ≫
            β.hom.app (M ⊗ N)).val.app U)
          ((ηT.app (JT.obj (MT ⊗ NT))).app U (ULift.up z))) := by rw [h1]
    _ = (ηC.app (JC.obj (M ⊗ N))).app (F.op.obj U)
          ((JT.map μpush).app U (ULift.up z)) := by
          rw [hηT_eq, hηC_eq]
          exact hmap
    _ = (ηC.app (JC.obj (M ⊗ N))).app (F.op.obj U)
          (ULift.up (μpush.val.app W z)) := by rw [hJmap]
    _ = (ηC.app (JC.obj (M ⊗ N))).app (F.op.obj U)
          (ULift.up ((Functor.LaxMonoidal.μ (SheafOfModules.forget C.ringCatSheaf) M N).app
            (eC.inverse.op.obj (F.op.obj U))
            (x ⊗ₜ[C.sheaf.obj.obj (eC.inverse.op.obj (F.op.obj U))] y))) := by
          rw [hpush]

end HodgeAtoms
