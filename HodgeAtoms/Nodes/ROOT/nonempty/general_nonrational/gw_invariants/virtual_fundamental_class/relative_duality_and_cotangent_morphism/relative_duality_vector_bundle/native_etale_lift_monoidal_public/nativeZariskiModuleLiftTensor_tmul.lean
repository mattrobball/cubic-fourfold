module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.sheafificationUnit_tensor_map

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- On sections, the tensorator of the native Zariski module lift sends the tensor product of the
sheafification units of `ULift.up x` and `ULift.up y` to the sheafification unit of the lifted
forgetful tensor comparison. -/
theorem nativeZariskiModuleLiftTensor_tmul {T : Scheme.{u}} (M N : T.Modules)
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (x : M.val.presheaf.obj (AsSmall.equiv.inverse.op.obj U))
    (y : N.val.presheaf.obj (AsSmall.equiv.inverse.op.obj U)) :
    ((nativeZariskiModuleLiftTensor T M N).val.app U)
        ((Functor.LaxMonoidal.μ
          (SheafOfModules.forget
            (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))
          ((nativeZariskiModuleLift T).obj M) ((nativeZariskiModuleLift T).obj N)).app U
          (((TauCeti.SheafOfModules.sheafificationForgetAdjunction
              (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).unit.app
                ((nativeZariskiPresheafLift T).obj M)).app U (ULift.up x) ⊗ₜ[
                  (zariskiLiftedCommRingSheaf.{u, u + 1} T).1.obj.obj U]
            ((TauCeti.SheafOfModules.sheafificationForgetAdjunction
              (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).unit.app
                ((nativeZariskiPresheafLift T).obj N)).app U (ULift.up y))) =
      ((TauCeti.SheafOfModules.sheafificationForgetAdjunction
          (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).unit.app
            ((nativeZariskiPresheafLift T).obj (M ⊗ N))).app U
        (ULift.up ((Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) M N).app
          (AsSmall.equiv.inverse.op.obj U)
            (x ⊗ₜ[T.sheaf.obj.obj (AsSmall.equiv.inverse.op.obj U)] y))) := by
  let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let J := nativeZariskiPresheafLift T
  let η := (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit
  let U₀ := AsSmall.equiv.inverse.op.obj U
  let Sh := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
  let h := nativeZariskiPresheafLiftTensor T M N
  have key := sheafificationUnit_tensor_map (R := R) (J.obj M) (J.obj N) (J.obj (M ⊗ N)) h
  have hU := congrArg (fun φ => (φ.app U)
    (ULift.up x ⊗ₜ[R.obj.obj U] ULift.up y)) key
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply] at hU
  have htmul :
      ((η.app (J.obj M) ⊗ₘ η.app (J.obj N)).app U)
        (ULift.up x ⊗ₜ[R.obj.obj U] ULift.up y) =
      (η.app (J.obj M)).app U (ULift.up x) ⊗ₜ[R.obj.obj U]
        (η.app (J.obj N)).app U (ULift.up y) := by
    rfl
  rw [htmul] at hU
  dsimp only [R, J, η, U₀, h] at hU
  have h_rhs :
      (ConcreteCategory.hom ((nativeZariskiPresheafLiftTensor T M N).app U))
        (ULift.up x ⊗ₜ[(zariskiLiftedCommRingSheaf.{u, u + 1} T).1.obj.obj U] ULift.up y) =
      ULift.up ((Functor.LaxMonoidal.μ (SheafOfModules.forget T.ringCatSheaf) M N).app
        (AsSmall.equiv.inverse.op.obj U)
        (x ⊗ₜ[T.sheaf.obj.obj (AsSmall.equiv.inverse.op.obj U)] y)) :=
    nativeZariskiPresheafLiftTensor_app (T := T) M N U x y
  rw [nativeZariskiModuleLiftTensor_eq (T := T) M N]
  refine hU.trans ?_
  exact congrArg (fun z => (ConcreteCategory.hom
    (((TauCeti.SheafOfModules.sheafificationForgetAdjunction
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).unit.app
        ((nativeZariskiPresheafLift T).obj (M ⊗ N))).app U)) z) h_rhs

end HodgeAtoms
