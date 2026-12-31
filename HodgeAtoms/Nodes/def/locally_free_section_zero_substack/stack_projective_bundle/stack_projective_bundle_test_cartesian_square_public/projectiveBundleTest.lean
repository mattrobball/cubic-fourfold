module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square_public.projectiveBundleTestMap_isPullback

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



/-- The scheme structure projections from the test scheme projectivizations. -/
def projectiveBundleTestπ :
    projectiveBundleTestFun hY F hF ⟶ Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor where
  app x := (projectiveBundleTestDual hY F hF x).obj.projectiveBundleπ
  naturality _ _ a := (projectiveBundleTestMap_isPullback hY F hF a).w

end HodgeAtoms.Stack
