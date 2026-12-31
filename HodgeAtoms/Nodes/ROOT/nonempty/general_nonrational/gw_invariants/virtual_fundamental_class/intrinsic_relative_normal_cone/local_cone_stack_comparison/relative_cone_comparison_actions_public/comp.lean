module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.compTotalIdentification_overBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal














/-- Composite of two fixed equivariant comparison data, using the composite
equivariant morphism and the prescribed total-category identification pasted
through `CoGrothendieck.mapCompIso`. -/
def RelativeConeEquivariantComparisonData.comp {T : Scheme.{0}}
    {F₀ F₁ F₂ : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {A₀ : RelativeConePointedActionData F₀}
    {A₁ : RelativeConePointedActionData F₁}
    {A₂ : RelativeConePointedActionData F₂}
    {f₀₁ : F₀ ⟶ F₁} {f₁₂ : F₁ ⟶ F₂}
    (data₀₁ : RelativeConeEquivariantComparisonData F₀ F₁ A₀ A₁ f₀₁)
    (data₁₂ : RelativeConeEquivariantComparisonData F₁ F₂ A₁ A₂ f₁₂) :
    RelativeConeEquivariantComparisonData F₀ F₂ A₀ A₂ (f₀₁ ≫ f₁₂) where
  equivariantMap := data₀₁.equivariantMap.comp data₁₂.equivariantMap
  totalIdentification := compTotalIdentification data₀₁ data₁₂
  totalIdentificationOverBase := compTotalIdentification_overBase data₀₁ data₁₂




end HodgeAtoms.Stack
