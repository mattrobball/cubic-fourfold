module

public import Mathlib.AlgebraicGeometry.Modules.Presheaf
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
The large test module: the Zariski restriction of the étale pullback to the identity chart.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- The module on the Zariski site of a test scheme used in the projective bundle. -/
def projectiveBundleTestModuleLarge {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y) :
    SheafOfModules.{u + 1} T.ringCatSheaf := by
  let hT := private_decl% (schemeStack_isDeligneMumford T)
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  exact (zariskiRestriction (schemeStack T).toSchPseudofunctor T
    chart.v chart.isEtale).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).inv).obj
        (projectiveBundleTestEtalePullback hY F x))

end HodgeAtoms.Stack
