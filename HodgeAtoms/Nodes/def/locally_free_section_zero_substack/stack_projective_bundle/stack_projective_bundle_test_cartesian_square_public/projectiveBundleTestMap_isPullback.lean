module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square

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


/-- The scheme projective-bundle square for a test arrow is cartesian. -/
@[blueprint "stack_projective_bundle_test_cartesian_square"]
theorem projectiveBundleTestMap_isPullback {x' x : Y.toSchPseudofunctor.CoGrothendieck}
    (a : x' ⟶ x) :
    IsPullback (projectiveBundleTestMap hY F hF a)
      (projectiveBundleTestDual hY F hF x').obj.projectiveBundleπ
      (projectiveBundleTestDual hY F hF x).obj.projectiveBundleπ a.base := by
  simpa [projectiveBundleTestMap] using
    projectiveBundleMap_ofIso_isPullback a.base
      (projectiveBundleTestDual hY F hF x).obj
      (projectiveBundleTestDual hY F hF x').obj
      (projectiveBundleTestDualIso hY F hF a)


end HodgeAtoms.Stack
