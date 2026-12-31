module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- The native model's identity-chart comparison composes with the chart restriction comparison. -/
@[blueprint "stack_projective_bundle_etale_chart_module_from_pullback_restriction"]
theorem projectiveBundleTestModule_chart_from_largeRestriction {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (hLarge : Nonempty ((projectiveBundleTestModuleLarge hY F x).val ≅
      ((zariskiRestriction Y.toSchPseudofunctor T x hx).obj F).val)) :
    Nonempty (uliftModulePresheaf.{u + 1} _
      (projectiveBundleTestModule hY F hF x).obj.val ≅
      ((zariskiRestriction Y.toSchPseudofunctor T x hx).obj F).val) := by
  obtain ⟨hNative⟩ := projectiveBundleTestModule_restriction hY F hF x
  obtain ⟨hChart⟩ := hLarge
  exact ⟨hNative.trans hChart⟩

end HodgeAtoms.Stack
