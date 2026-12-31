module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

/-- The lifted comparison of projective-bundle test modules is invertible, for every choice of
the 2-cell of the Zariski–étale square. -/
@[blueprint "projective_bundle_lifted_comparison_is_iso"]
theorem projectiveBundleLiftedComparison_isIso
    {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x)
    (sq : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} a.base)
        (etaleZariskiRingedToposMorphism x'.base))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism x.base)
        (inducedEtaleRingedToposMorphism (schemeStackMap a.base)
          (schemeStack_isDeligneMumford x.base) (schemeStack_isDeligneMumford x'.base)))) :
    IsIso (projectiveBundleLiftedComparison hY F hF a sq) := by
  rw [projectiveBundleLiftedComparison_eq hY F hF a sq]
  refine CategoryTheory.IsIso.comp_isIso' ?_
    (CategoryTheory.IsIso.comp_isIso' ?_
      (CategoryTheory.IsIso.comp_isIso' ?_
        (CategoryTheory.IsIso.comp_isIso' ?_ ?_)))
  · have h1 : IsIso (asIso (nativeZariskiLift_pullback a.base)).inv :=
      CategoryTheory.Iso.isIso_hom (asIso (nativeZariskiLift_pullback a.base)).symm
    letI := h1
    infer_instance
  · infer_instance
  · have h3 : IsIso ((projectiveBundleZariskiBaseChange a.base sq).app
        (projectiveBundleTestEtalePullback hY F (projectiveBundlePoint x))) :=
      projectiveBundleZariskiBaseChange_isIso hY F hF a.base (projectiveBundlePoint x) sq
    letI := h3
    infer_instance
  · infer_instance
  · infer_instance

end HodgeAtoms.Stack
