module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.direct_sum_bundle.biprod_section
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.direct_sum_bundle.retraction

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The first projection retracts the first summand inclusion on total stacks. -/
theorem directSumIsoZeroOne {X : StackInGroupoids.{u}}
    (E₁ E₂ : StackFiniteLocallyFreeModule X) :
    Nonempty ((totalStackPresheafMap (biprodSectionInl E₁ E₂) ≫
      totalStackPresheafMap (biprodSectionFst E₁ E₂)) ≅
      𝟙 (totalStack (Pseudofunctor.ofPresheaf.{u + 1}
        ((bundleSectionSheaf X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat)))) := by
  apply totalStackPresheafMap_retraction
  intro y s
  rw [biprodSectionInl_app_apply]
  exact biprodSection_fst_inl E₁ E₂ y s

end HodgeAtoms.Stack
