module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- For each arrow between test objects, the pullback of the native test module is isomorphic to
the native test module at the source. Its map after the native Zariski module lift is the
composite built by `liftedZariskiComparison`: inverse native pullback comparison, pullback of the
native-lift isomorphism, the ordinary-module mate of the étale–Zariski square, the direct image
of the inverse étale pullback comparison, and inverse native-lift isomorphism at the source. -/
@[blueprint "stack_projective_bundle_native_base_change"]
theorem projectiveBundleNativeComparison_exists {x' x : Y.toSchPseudofunctor.CoGrothendieck}
    (a : x' ⟶ x) :
    ∃ (sq : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp
          (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)
          (etaleZariskiRingedToposMorphism x'.base))
        (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x.base)
          (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
            (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)))),
      ∃ c : (Scheme.Modules.pullback a.base).obj
          (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj ≅
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x')).obj,
        (nativeZariskiModuleLift x'.base).map c.hom =
          projectiveBundleLiftedComparison hY F hF a sq := by
  let sq := (schemeEtaleZariskiRingedSquare a.base).choose
  haveI := projectiveBundleLiftedComparison_isIso hY F hF a sq
  haveI := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful
    x'.base).1
  haveI := (HodgeAtoms.SchemeEtaleZariski.nativeZariskiModuleLift_full_and_faithful
    x'.base).2
  refine ⟨sq, (nativeZariskiModuleLift x'.base).preimageIso
    (asIso (projectiveBundleLiftedComparison hY F hF a sq)), ?_⟩
  exact Functor.map_preimage _ _

end HodgeAtoms.Stack
