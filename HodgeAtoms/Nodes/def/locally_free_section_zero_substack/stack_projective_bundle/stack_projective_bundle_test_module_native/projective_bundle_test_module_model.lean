module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_large
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-!
A native model of the Zariski restriction of the étale pullback, with its comparisons.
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

/-- A native model of the Zariski restriction and its coefficient comparison. -/
@[blueprint "HodgeAtoms.Stack.ProjectiveBundleTestModuleModel"]
structure ProjectiveBundleTestModuleModel (r : ℕ) {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y) where
  model : FiniteLocallyFreeSheaf T
  comparison : (nativeZariskiModuleLift T).obj model.obj ≅
    (Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj
      (projectiveBundleTestEtalePullback hY F x)
  rank : FiniteLocallyFreeSheaf.isConstantRank T r model
  restriction : Nonempty (uliftModulePresheaf.{u + 1} _ model.obj.val ≅
    (projectiveBundleTestModuleLarge hY F x).val)

end HodgeAtoms.Stack
