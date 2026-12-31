module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_model
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native

/-!
The chosen projective-bundle test module and its comparison; the existence of the native model
is the theorem of the private part.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

variable {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- The chosen native model, with the comparison to the lifted Zariski site. -/
def projectiveBundleTestModuleModel {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    ProjectiveBundleTestModuleModel hY F r x :=
  (projectiveBundleTestModule_native_exists hY F r hF x).some

/-- The finite locally free module on a test scheme, in the universe of its scheme. -/
def projectiveBundleTestModule {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    FiniteLocallyFreeSheaf T :=
  (projectiveBundleTestModuleModel hY F hF x).model

/-- The comparison isomorphism carried by one chosen witness of the projective-bundle
test-module model: from the native Zariski coefficient lift of the witness module to the
module direct image, along the small étale to lifted Zariski ringed-topos morphism, of the
ordinary étale pullback of `F` along `x`. -/
def projectiveBundleTestModule_liftIso {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    (nativeZariskiModuleLift T).obj (projectiveBundleTestModule hY F hF x).obj ≅
      (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj
        (projectiveBundleTestEtalePullback hY F x) :=
  (projectiveBundleTestModuleModel hY F hF x).comparison

end HodgeAtoms.Stack
