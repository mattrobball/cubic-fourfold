module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_native_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_etale_square_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_is_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- For every 2-cell of the Zariski–étale square, the native Zariski lift of the native
comparison is the lifted comparison. -/
theorem projectiveBundleNativeComparison_map
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)
        (etaleZariskiRingedToposMorphism x'.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
          (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)))) :
    (nativeZariskiModuleLift x'.base).map (projectiveBundleNativeComparison hY F hF a).hom =
      projectiveBundleLiftedComparison hY F hF a sq := by
  have := (nativeZariskiModuleLift_full_and_faithful x'.base).1
  obtain rfl : (schemeEtaleZariskiRingedSquare a.base).choose = sq :=
    (zariskiEtaleSquare_subsingleton a.base).elim _ _
  exact Functor.map_preimage _ _

/-- A morphism whose native Zariski lift is the lifted comparison is the native comparison. -/
theorem projectiveBundleNativeComparison_unique
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)
        (etaleZariskiRingedToposMorphism x'.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
          (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base))))
    (c : (Scheme.Modules.pullback a.base).obj
        (projectiveBundleTestModule hY F hF (projectiveBundlePoint x)).obj ⟶
      (projectiveBundleTestModule hY F hF (projectiveBundlePoint x')).obj)
    (hc : (nativeZariskiModuleLift x'.base).map c =
      projectiveBundleLiftedComparison hY F hF a sq) :
    c = (projectiveBundleNativeComparison hY F hF a).hom := by
  have := (nativeZariskiModuleLift_full_and_faithful x'.base).2
  exact (nativeZariskiModuleLift x'.base).map_injective
    (hc.trans (projectiveBundleNativeComparison_map hY F hF a sq).symm)

end HodgeAtoms.Stack
