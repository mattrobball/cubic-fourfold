module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

variable {r : ℕ} (hF : EtaleModuleHasRank F r)





/-- The section of `P_T → T` carried by a test-scheme object `y` of `P_Y(F)`, where `T → Y` is
the image of `y` under the projection. -/
def stackProjectiveBundleSection {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    (y : (stackProjectiveBundleStack Y hY F hF).X.toSchPseudofunctor.CoGrothendieck) :
    (stackProjectiveBundleSections hY F hF).obj
      (op ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F hF).left).obj y)) :=
  y.fiber.fiber.down.as





end HodgeAtoms.Stack
