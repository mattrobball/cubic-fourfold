module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_to_stack_module.point_pentagon
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_to_stack_module.point_pentagon

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

private theorem dmPointEtaleIso_def_aux {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {y' y : Y.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y) :
    dmPointEtaleIso hY γ =
      (etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford y'.base)
        (projectiveBundlePointIso γ)).trans
      (etaleRingedToposCompositionIso (projectiveBundlePoint y) (schemeStackMap γ.base) hY
        (schemeStack_isDeligneMumford y.base)
        (schemeStack_isDeligneMumford y'.base)) := rfl

/-- The pointwise étale comparison along a test arrow is the composite of the two-cell
comparison of the point modification and the composition comparison of induced étale ringed
topoi. -/
theorem dmPointEtaleIso_def {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {y' y : Y.toSchPseudofunctor.CoGrothendieck} (γ : y' ⟶ y) :
    dmPointEtaleIso hY γ =
      (etaleRingedToposTwoCellIso hY (schemeStack_isDeligneMumford y'.base)
        (projectiveBundlePointIso γ)).trans
      (etaleRingedToposCompositionIso (projectiveBundlePoint y) (schemeStackMap γ.base) hY
        (schemeStack_isDeligneMumford y.base)
        (schemeStack_isDeligneMumford y'.base)) :=
  dmPointEtaleIso_def_aux hY γ

end HodgeAtoms.Stack
