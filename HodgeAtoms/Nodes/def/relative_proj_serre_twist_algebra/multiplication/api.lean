module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.multiplication
import all HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra.multiplication
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Scheme.Modules

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- The canonical multiplication of relative twisting sheaves is the tensorUnderlyingIso
followed by the sheafification of the presheaf multiplication of sections and the
sheafification identification. -/
theorem relativeProjTwistingSheafMultiplication_def
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (m n : ℤ) :
    relativeProjTwistingSheafMultiplication A m n =
      (SheafOfModules.tensorUnderlyingIso
          (A.obj.relativeProjTwistingSheaf m) (A.obj.relativeProjTwistingSheaf n)).hom ≫
        (PresheafOfModules.sheafification (R := A.obj.relativeProj.ringCatSheaf)
          (𝟙 A.obj.relativeProj.ringCatSheaf.obj)).map
            (A.obj.relativeProjTwistingSheafTensorPresheafHom m n) ≫
        (TauCeti.SheafOfModules.sheafificationIso A.obj.relativeProj.ringCatSheaf
          (A.obj.relativeProjTwistingSheaf (m + n))).hom := by rfl

/-- On a pure tensor of sections, the canonical relative twisting-sheaf multiplication is
multiplication of sections. -/
theorem relativeProjTwistingSheafMultiplication_pureTensor
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (m n : ℤ) (W : (A.obj.relativeProj).Opens)
    (s : Γ(A.obj.relativeProjTwistingSheaf m, W)) (t : Γ(A.obj.relativeProjTwistingSheaf n, W)) :
    (relativeProjTwistingSheafMultiplication A m n).app W
        (tmulRight (A.obj.relativeProjTwistingSheaf m) t s) =
      A.obj.relativeProjTwistingSheafMul W m n s t := by
  have hunit : (PresheafOfModules.sheafificationAdjunction
        (𝟙 A.obj.relativeProj.ringCatSheaf.obj)).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := A.obj.relativeProj.sheaf.obj)
          (A.obj.relativeProjTwistingSheaf m).val (A.obj.relativeProjTwistingSheaf n).val) ≫
      (((PresheafOfModules.sheafification (R := A.obj.relativeProj.ringCatSheaf)
          (𝟙 A.obj.relativeProj.ringCatSheaf.obj)).map
            (A.obj.relativeProjTwistingSheafTensorPresheafHom m n) ≫
        (TauCeti.SheafOfModules.sheafificationIso A.obj.relativeProj.ringCatSheaf _).hom).val) =
      A.obj.relativeProjTwistingSheafTensorPresheafHom m n :=
    TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (R := A.obj.relativeProj.ringCatSheaf)
      (P := PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := A.obj.relativeProj.sheaf.obj)
        (A.obj.relativeProjTwistingSheaf m).val (A.obj.relativeProjTwistingSheaf n).val)
      (M := A.obj.relativeProjTwistingSheaf (m + n))
      (A.obj.relativeProjTwistingSheafTensorPresheafHom m n)
  have happ := congrArg (fun φ ↦ φ.app (op W) (s ⊗ₜ[Γ(A.obj.relativeProj, W)] t)) hunit
  simp only [A.obj.relativeProjTwistingSheafTensorPresheafHom_app] at happ
  have h1 := Scheme.Modules.tensorUnderlyingIso_hom_comp_app_tmulRight
    (F := A.obj.relativeProjTwistingSheaf m)
    (p := (PresheafOfModules.sheafification (R := A.obj.relativeProj.ringCatSheaf)
          (𝟙 A.obj.relativeProj.ringCatSheaf.obj)).map
            (A.obj.relativeProjTwistingSheafTensorPresheafHom m n) ≫
        (TauCeti.SheafOfModules.sheafificationIso A.obj.relativeProj.ringCatSheaf _).hom)
    t s
  exact h1.trans happ

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
