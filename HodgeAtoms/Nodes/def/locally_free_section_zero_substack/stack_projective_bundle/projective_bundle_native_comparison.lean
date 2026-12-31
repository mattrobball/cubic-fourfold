module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- The native comparison of projective-bundle test modules along an arrow `a : x' ⟶ x` of test
objects: the preimage, under the full and faithful native Zariski module lift, of the lifted
comparison formed with the 2-cell of the Zariski–étale square of `a.base`. That 2-cell is unique
(`zariskiEtaleSquare_subsingleton`), so the value does not depend on a choice of square. -/
@[blueprint "projective_bundle_native_comparison"]
def projectiveBundleNativeComparison {x' x : Y.toSchPseudofunctor.CoGrothendieck}
    (a : x' ⟶ x) :
    (Scheme.Modules.pullback a.base).obj
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj ≅
      (projectiveBundleTestModule hY F hF (projectiveBundlePoint x')).obj :=
  let sq := (schemeEtaleZariskiRingedSquare a.base).choose
  haveI := (nativeZariskiModuleLift_full_and_faithful x'.base).1
  haveI := (nativeZariskiModuleLift_full_and_faithful x'.base).2
  haveI := projectiveBundleLiftedComparison_isIso hY F hF a sq
  (nativeZariskiModuleLift x'.base).preimageIso
    (asIso (projectiveBundleLiftedComparison hY F hF a sq))

end HodgeAtoms.Stack
