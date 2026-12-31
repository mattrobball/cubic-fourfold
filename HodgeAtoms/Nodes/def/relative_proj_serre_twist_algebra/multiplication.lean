module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- The library's multiplication of sections of relative twisting sheaves, sheafified to a
morphism between module sheaves. -/
noncomputable def relativeProjTwistingSheafMultiplication
    {S : Scheme.{u}}
    (A : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.QuasiCoherentGradedAlgebra S)
    (m n : ℤ) :
    A.obj.relativeProjTwistingSheaf m ⊗ A.obj.relativeProjTwistingSheaf n ⟶
      A.obj.relativeProjTwistingSheaf (m + n) :=
  (SheafOfModules.tensorUnderlyingIso
      (A.obj.relativeProjTwistingSheaf m) (A.obj.relativeProjTwistingSheaf n)).hom ≫
    (PresheafOfModules.sheafification (R := A.obj.relativeProj.ringCatSheaf)
      (𝟙 A.obj.relativeProj.ringCatSheaf.obj)).map
        (A.obj.relativeProjTwistingSheafTensorPresheafHom m n) ≫
    (TauCeti.SheafOfModules.sheafificationIso A.obj.relativeProj.ringCatSheaf
      (A.obj.relativeProjTwistingSheaf (m + n))).hom

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
