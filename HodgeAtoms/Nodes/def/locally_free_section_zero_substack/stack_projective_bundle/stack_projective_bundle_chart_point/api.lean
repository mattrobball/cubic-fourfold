module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_point
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_test_arrow
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_point

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `stackProjectiveBundleChartPoint`. -/
theorem stackProjectiveBundleChartPoint_def {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    {b : Scheme.{u}ᵒᵖ}
    (z : CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) :
    stackProjectiveBundleChartPoint Y hY F hF x z =
      (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).1 ≫
        projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z) := by
  rfl

end HodgeAtoms.Stack
