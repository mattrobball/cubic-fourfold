module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.strict_transform_ideal
import all HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.strict_transform_ideal

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Unfolding equation for the parameter ideal of the deformation space. -/
theorem deformationSpaceParamIdeal_eq {X : Scheme.{u}} (I : X.IdealSheafData) :
    deformationSpaceParamIdeal I =
      Scheme.IdealSheafData.principal (deformationSpaceParam I) := by
  rfl

/-- Unfolding equation for the strict transform ideal in the deformation space. -/
theorem strictTransformIdeal_eq {X : Scheme.{u}} (I V : X.IdealSheafData) :
    strictTransformIdeal I V =
      (V.comap ((Scheme.IdealSheafData.deformationSpace I).hom ≫
        (𝔸(PUnit.{u + 1}; X) ↘ X))).saturate (deformationSpaceParamIdeal I) := by
  rfl

end HodgeAtoms
