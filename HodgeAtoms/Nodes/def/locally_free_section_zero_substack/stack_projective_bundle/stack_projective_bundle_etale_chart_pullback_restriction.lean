module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_large
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_slice_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_large.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- Restricting the étale pullback along a representable étale chart to the identity chart of its
source gives the direct Zariski restriction along the original chart. -/
@[blueprint "stack_projective_bundle_etale_chart_pullback_restriction"]
theorem projectiveBundleTestModuleLarge_chartRestriction {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    Nonempty ((projectiveBundleTestModuleLarge hY F x).val ≅
      ((zariskiRestriction Y.toSchPseudofunctor T x hx).obj F).val) := by
  let hT := schemeStack_isDeligneMumford T
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  obtain ⟨hSlice⟩ := projectiveBundleTestEtalePullback_sliceComparison hY F x hx
  obtain ⟨hZariski, _hZariskiVal⟩ := projectiveBundleTestEtalePullback_identityRestriction hY F x hx
  let hScalar := (SheafOfModules.restrictScalars
    (structureSheafComparison (schemeStack T)).inv).mapIso hSlice
  let hLarge := (zariskiRestriction (schemeStack T).toSchPseudofunctor T
    chart.v chart.isEtale).mapIso hScalar
  let hLarge' := (SheafOfModules.forget (T.ringCatSheaf)).mapIso hLarge
  exact ⟨(SheafOfModules.forget (T.ringCatSheaf)).mapIso
      (eqToIso (projectiveBundleTestModuleLarge_eq hY F x)) ≪≫
    hLarge' ≪≫ hZariski⟩

end HodgeAtoms.Stack
