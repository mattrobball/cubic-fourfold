module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module

/-!
Characterizing API for `projectiveBundleTestModule`, whose body is not exposed: it is the module
of the chosen native model, so it has constant rank `r` and its universe-lifted underlying
presheaf is isomorphic to that of the large test module.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- The chosen test module has constant rank `r`. -/
theorem projectiveBundleTestModule_isConstantRank {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y) :
    FiniteLocallyFreeSheaf.isConstantRank T r (projectiveBundleTestModule hY F hF x) :=
  (projectiveBundleTestModuleModel hY F hF x).rank

/-- The universe-lifted underlying presheaf of the chosen test module is that of the large
test module. -/
theorem projectiveBundleTestModule_restriction {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y) :
    Nonempty (uliftModulePresheaf.{u + 1} _ (projectiveBundleTestModule hY F hF x).obj.val ≅
      (projectiveBundleTestModuleLarge hY F x).val) :=
  (projectiveBundleTestModuleModel hY F hF x).restriction

end HodgeAtoms.Stack
