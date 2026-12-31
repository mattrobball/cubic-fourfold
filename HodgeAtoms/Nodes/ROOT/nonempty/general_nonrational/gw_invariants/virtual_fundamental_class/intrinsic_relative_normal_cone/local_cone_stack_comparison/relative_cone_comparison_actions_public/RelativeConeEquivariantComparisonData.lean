module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.shrink_homs_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.RelativeConePointedActionData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal








set_option genInjectivity false in
set_option genSizeOf false in
/-- Equivariant comparison data for the total-category comparison obtained by first
extending the hom-shrunk pseudofunctor to the slice and then comparing its total
category with that of the original pseudofunctor. -/
structure RelativeConeEquivariantComparisonData {T : Scheme.{0}}
    (F₀ F₁ : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (sourceAction : RelativeConePointedActionData F₀)
    (targetAction : RelativeConePointedActionData F₁)
    (comparison : F₀ ⟶ F₁) where
  equivariantMap : Cones.EquivariantMorphism sourceAction.action targetAction.action
  /-- The total-category identification is fixed as part of the comparison data.
  Cell predicates below reuse this identification; they cannot choose a new one
  to make a tested modification commute. -/
  totalIdentification :
    letI : ∀ U, LocallySmall.{0} (F₀.obj U) := sourceAction.locallySmall
    letI : ∀ U, LocallySmall.{0} (F₁.obj U) := targetAction.locallySmall
    let sourceTotalComparison :=
      sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms F₀) ⋙
        shrinkHomsTotalComparison F₀
    let targetTotalComparison :=
      sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms F₁) ⋙
        shrinkHomsTotalComparison F₁
    sourceTotalComparison ⋙ Pseudofunctor.CoGrothendieck.map comparison ≅
      Pseudofunctor.CoGrothendieck.map equivariantMap.φ ⋙ targetTotalComparison
  totalIdentificationOverBase :
    letI : ∀ U, LocallySmall.{0} (F₀.obj U) := sourceAction.locallySmall
    letI : ∀ U, LocallySmall.{0} (F₁.obj U) := targetAction.locallySmall
    ∀ x, Functor.IsHomLift (Over.forget T) (𝟙 x.base)
      (totalIdentification.hom.app x).base










end HodgeAtoms.Stack
