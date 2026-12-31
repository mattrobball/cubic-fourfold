module


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.compTotalIdentification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
import Mathlib.Algebra.Homology.ComplexShape

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal













theorem RelativeConeEquivariantComparisonData.compTotalIdentification_overBase {T : Scheme.{0}}
    {F₀ F₁ F₂ : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {A₀ : RelativeConePointedActionData F₀}
    {A₁ : RelativeConePointedActionData F₁}
    {A₂ : RelativeConePointedActionData F₂}
    {f₀₁ : F₀ ⟶ F₁} {f₁₂ : F₁ ⟶ F₂}
    (data₀₁ : RelativeConeEquivariantComparisonData F₀ F₁ A₀ A₁ f₀₁)
    (data₁₂ : RelativeConeEquivariantComparisonData F₁ F₂ A₁ A₂ f₁₂)
    (x : letI : ∀ U, LocallySmall.{0} (F₀.obj U) := A₀.locallySmall
      (Nodes.def.stack_layer.slice_extension.sliceExtension
        (Pseudofunctor.shrinkHoms F₀)).CoGrothendieck) :
    Functor.IsHomLift (Over.forget T) (𝟙 x.base)
      ((compTotalIdentification data₀₁ data₁₂).hom.app x).base :=
  letI : ∀ U, LocallySmall.{0} (F₀.obj U) := A₀.locallySmall
  letI : ∀ U, LocallySmall.{0} (F₁.obj U) := A₁.locallySmall
  letI : ∀ U, LocallySmall.{0} (F₂.obj U) := A₂.locallySmall
  let c₀ := sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms F₀) ⋙
    shrinkHomsTotalComparison F₀
  let c₁ := sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms F₁) ⋙
    shrinkHomsTotalComparison F₁
  let c₂ := sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms F₂) ⋙
    shrinkHomsTotalComparison F₂
  totalIdComp_overBase f₀₁ f₁₂ data₀₁.equivariantMap.φ data₁₂.equivariantMap.φ c₀ c₁ c₂
    data₀₁.totalIdentification data₁₂.totalIdentification
    data₀₁.totalIdentificationOverBase data₁₂.totalIdentificationOverBase
    (fun a => a.fiber.2) (fun a => a.fiber.2) x





end HodgeAtoms.Stack
