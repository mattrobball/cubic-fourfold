module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_large
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_large
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

/-!
Characterizing API for `projectiveBundleTestModuleLarge`, whose body is not exposed: it is the Zariski
restriction, along the identity étale chart, of the étale pullback with scalars transported back
along the structure-sheaf comparison of the test scheme. This is the parent definition's own
unfolding equation, stated as an equality; users transport structure along it with `eqToIso`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- Unfolding equation for the large test module: it is the Zariski restriction along the
identity étale chart of the étale pullback with scalars transported back along the
structure-sheaf comparison of the test scheme. -/
theorem projectiveBundleTestModuleLarge_eq {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y) :
    projectiveBundleTestModuleLarge hY F x =
      (zariskiRestriction (schemeStack T).toSchPseudofunctor T
        (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v)
        (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale)).obj
        ((SheafOfModules.restrictScalars
          (structureSheafComparison (schemeStack T)).inv).obj
          (projectiveBundleTestEtalePullback hY F x)) := by
  rfl

end HodgeAtoms.Stack
