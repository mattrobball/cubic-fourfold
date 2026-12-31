module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

/-- On any scheme, the pure tensor of sections formed with the lax monoidal
tensorator of the forgetful functor from sheaves of modules agrees, under the
tensor underlying isomorphism and its inverse, with the pure tensor formed
with `tmulRight`. -/
@[blueprint "scheme_tensor_mu_tmul_right"]
theorem schemeTensorMu_tmulRight (X : Scheme) (Q S' : X.Modules) (W : X.Opens)
    (x : Γ(Q, W)) (y : Γ(S', W)) :
    (((Q.tensorUnderlyingIso S').hom ≫
        (TauCeti.SheafOfModules.tensorProductIso X.sheaf Q S').inv).val.app
      (op W)).hom
      (((Functor.LaxMonoidal.μ
          (SheafOfModules.forget
            (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) Q S').app
        (op W)).hom (x ⊗ₜ y)) =
    (((Q.tensorUnderlyingIso S').hom ≫
        (TauCeti.SheafOfModules.tensorProductIso X.sheaf Q S').inv).val.app
      (op W)).hom
      (AlgebraicGeometry.Scheme.Modules.tmulRight Q y x) := by
  have hcomp := congrArg (fun m => (m.app (op W)).hom (x ⊗ₜ y))
    (TauCeti.SheafOfModules.forget_μ_comp_tensorUnderlyingIso_hom X.sheaf Q S')
  rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app] at hcomp
  have hcomp2 : ((Q.tensorUnderlyingIso S').hom.val.app (op W)).hom
        (((Functor.LaxMonoidal.μ
            (SheafOfModules.forget
              (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) Q S').app
          (op W)).hom (x ⊗ₜ y)) =
      (((PresheafOfModules.sheafificationAdjunction
          (𝟙 X.ringCatSheaf.obj)).unit.app (Q.val ⊗ S'.val)).app (op W)).hom
        (x ⊗ₜ y) := hcomp
  calc (((Q.tensorUnderlyingIso S').hom ≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf Q S').inv).val.app
        (op W)).hom
        (((Functor.LaxMonoidal.μ
            (SheafOfModules.forget
              (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) Q S').app
          (op W)).hom (x ⊗ₜ y))
      = ((TauCeti.SheafOfModules.tensorProductIso X.sheaf Q S').inv.val.app
          (op W)).hom
          (((Q.tensorUnderlyingIso S').hom.val.app (op W)).hom
            (((Functor.LaxMonoidal.μ
                (SheafOfModules.forget
                  (TauCeti.SheafOfModules.ringCatSheaf X.sheaf)) Q S').app
              (op W)).hom (x ⊗ₜ y))) := rfl
      _ = ((TauCeti.SheafOfModules.tensorProductIso X.sheaf Q S').inv.val.app
            (op W)).hom
            ((((PresheafOfModules.sheafificationAdjunction
                (𝟙 X.ringCatSheaf.obj)).unit.app (Q.val ⊗ S'.val)).app (op W)).hom
              (x ⊗ₜ y)) := by rw [hcomp2]
      _ = (((Q.tensorUnderlyingIso S').hom ≫
            (TauCeti.SheafOfModules.tensorProductIso X.sheaf Q S').inv).val.app
          (op W)).hom
          (AlgebraicGeometry.Scheme.Modules.tmulRight Q y x) := by
        symm
        exact Scheme.Modules.tensorUnderlyingIso_hom_comp_app_tmulRight Q
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf Q S').inv y x

end HodgeAtoms
